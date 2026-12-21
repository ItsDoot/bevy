//! Cleanup of everything that refers to an unregistered component or a despawned pair target.
//!
//! When the entity of a component is despawned, or a pair target is despawned, the ids that
//! become invalid are marked: the component, `(R, *)` and the pairs of a relationship, `(*, T)`
//! and the pairs of a target. One pass then handles all of them, as flecs's `on_delete` does.
//!
//! # Policies
//!
//! What happens to the entities that hold a marked id depends on why it was marked:
//!
//! - The entity of a component or relationship was despawned: its [`OnDespawnComponent`]
//!   decides, for the component, `(R, *)` and every pair of the relationship.
//! - A target was despawned: the [`OnDespawnTarget`] of the relationship of each pair that
//!   targets it decides.
//!
//! Both have the same three actions: remove the id from the entities that hold it, despawn the
//! entities that hold it, or panic. An entity that holds several marked ids is despawned if any
//! of them says so. Despawning an entity first follows the despawns that its policies lead to,
//! and panics before anything changes if one of them reaches a panic.
//!
//! These are flecs's cleanup traits:
//!
//! | flecs | Bevy |
//! |---|---|
//! | `(OnDelete, Remove)` | [`OnDespawnComponent::Remove`] |
//! | `(OnDelete, Delete)` | [`OnDespawnComponent::Despawn`] |
//! | `(OnDelete, Panic)` | [`OnDespawnComponent::Panic`], the default |
//! | `(OnDeleteTarget, Remove)` | [`OnDespawnTarget::Remove`], the default |
//! | `(OnDeleteTarget, Delete)` | [`OnDespawnTarget::Despawn`] |
//! | `(OnDeleteTarget, Panic)` | [`OnDespawnTarget::Panic`] |
//!
//! `OnDespawnComponent` defaults to `Panic`, unlike flecs's `OnDelete`, because a Rust type can be
//! registered again at any time, so its id must stay valid.
//!
//! A pair inserted with [`EntityCommands::insert_pair`](crate::system::EntityCommands::insert_pair)
//! after its target was despawned follows the relationship's `OnDespawnTarget` too, so that the
//! order of the commands does not matter.
//!
//! # The pass
//!
//! 1. **Clear**: every entity that holds a marked id either is despawned, if a policy says so, or
//!    moves once to the archetype without any marked id. Hooks and observers run as usual, and
//!    may despawn more entities, which marks more ids, or insert marked ids again. This repeats
//!    until no entity holds a marked id.
//! 2. **Release**: the archetypes of the marked ids, which are all empty, are freed in one batch.
//!    Then the ids are retired, components before wildcards, and the entities of the pairs and
//!    wildcards are despawned.
//!
//! Ids that are marked while a pass runs join it: the pass repeats both steps until no marked id
//! is left. Ids that are marked outside a pass schedule one, as a command, so that the ids of an
//! entity that is both a component and a target are handled by the same pass.

use crate::{
    archetype::{ArchetypeEntity, ArchetypeId},
    component::{
        entity::assert_can_unregister, pair::assert_holders_can_lose, retire_component,
        ComponentId, ComponentInfo, ComponentKind, IsComponent, OnDespawnComponent,
        OnDespawnTarget, IS_COMPONENT, WILDCARD,
    },
    entity::{Entity, EntityHashSet},
    world::World,
};
use alloc::vec::Vec;
use bevy_platform::collections::HashSet;
use core::ops::{Deref, DerefMut};

/// The state of the cleanup pass of a [`World`].
#[derive(Default)]
pub(crate) struct Cleanup {
    /// The marked ids, in mark order. Ids marked while the pass runs are appended.
    marked: Vec<Marked>,
    /// The ids in `marked`.
    marked_ids: HashSet<ComponentId>,
    /// The number of ids in `marked` whose [`OnDespawnTarget::Panic`] holders were checked.
    checked: usize,
    /// A pass is running.
    running: bool,
    /// A pass is queued as a command.
    scheduled: bool,
}

#[derive(Clone, Copy)]
struct Marked {
    id: ComponentId,
    /// Despawn the entity of the id once it is retired. This is `false` for the id whose
    /// entity was despawned or lost [`IsComponent`], which started the cleanup.
    despawn_entity: bool,
    /// What happens to the entities that hold the id.
    policy: MarkPolicy,
}

/// What happens to the entities that hold a marked id.
#[derive(Clone, Copy, PartialEq, Eq)]
enum MarkPolicy {
    /// Remove the id. This is the policy of the pairs of a despawned target, of the ids of a
    /// component entity with [`OnDespawnComponent::Remove`], and of the ids of [`retire_now`].
    Remove,
    /// Despawn the entities. This is the policy of the component, `(R, *)` and the pairs of a
    /// component entity with [`OnDespawnComponent::Despawn`].
    Despawn,
    /// The id is `(*, T)` of a despawned target: the [`OnDespawnTarget`] of the relationship of
    /// each pair that matches it decides.
    Target,
}

/// What the clear step does with the entities of one archetype.
enum Action {
    Despawn,
    Remove(Vec<ComponentId>),
}

impl Cleanup {
    /// Returns `true` while a pass runs.
    #[inline]
    pub(crate) fn is_running(&self) -> bool {
        self.running
    }
}

impl World {
    fn mark_for_cleanup(&mut self, id: ComponentId, despawn_entity: bool, policy: MarkPolicy) {
        if self.cleanup.marked_ids.insert(id) {
            self.cleanup.marked.push(Marked {
                id,
                despawn_entity,
                policy,
            });
        }
    }

    /// Queues a pass for the marked ids, unless one runs or is queued already.
    fn schedule_cleanup(&mut self) {
        if self.cleanup.running || self.cleanup.scheduled {
            return;
        }
        self.cleanup.scheduled = true;
        self.commands().queue(run_cleanup);
    }
}

/// Unregisters the component `id`, whose entity was despawned or lost [`IsComponent`] with the
/// policy `policy`, which is not [`OnDespawnComponent::Panic`].
///
/// Unregistering a relationship also unregisters `(R, *)` and its pairs, and unregistering a
/// wildcard also unregisters the pairs it stands for. With [`OnDespawnComponent::Despawn`], the
/// entities that hold the component, or a pair of the relationship, are despawned. The policy of
/// a wildcard is always [`OnDespawnComponent::Remove`].
///
/// A pair or wildcard that a query holds a delete lock on becomes a tombstone: it is removed
/// from every entity and from the pair index, but its info and empty storage stay until the
/// last lock is released and [`World::flush`] frees them.
pub(crate) fn unregister_component(world: &mut World, id: ComponentId, policy: OnDespawnComponent) {
    let components = world.components();
    let Some(info) = components.get_info(id) else {
        return;
    };
    if info.is_dead() {
        return;
    }
    let mut policy = match policy {
        OnDespawnComponent::Despawn => MarkPolicy::Despawn,
        OnDespawnComponent::Remove | OnDespawnComponent::Panic => MarkPolicy::Remove,
    };
    let mut marks = Vec::new();
    match info.kind() {
        ComponentKind::Plain => {
            if let Some(wildcard) = components.relationship_wildcard(id) {
                marks.push(wildcard);
                marks.extend_from_slice(components.pairs_of_relationship(id));
            }
        }
        ComponentKind::Wildcard { .. } => {
            policy = MarkPolicy::Remove;
            let (relationship, target) = components.pair_parts(id).expect("a wildcard");
            marks.extend_from_slice(if relationship == WILDCARD {
                components.pairs_of_target(target)
            } else {
                components.pairs_of_relationship(relationship)
            });
        }
        ComponentKind::Pair { .. } => {}
    }
    world.mark_for_cleanup(id, false, policy);
    for mark in marks {
        world.mark_for_cleanup(mark, true, policy);
    }
    world.schedule_cleanup();
}

/// Handles the pairs that target `target`, which was despawned: despawns the entities that have
/// a pair whose relationship has [`OnDespawnTarget::Despawn`], then unregisters every pair that
/// targets `target`, and `(*, T)`.
///
/// This is called by the despawn itself, not by a command, so that the ids of a target that is
/// also a component are marked before the command that unregisters the component schedules the
/// pass.
pub(crate) fn despawn_target_pairs(world: &mut World, target: Entity) {
    let components = world.components();
    let Some(wildcard) = components.target_wildcard(target) else {
        return;
    };
    let pairs = components.pairs_of_target(target).to_vec();
    world.mark_for_cleanup(wildcard, true, MarkPolicy::Target);
    for pair in pairs {
        world.mark_for_cleanup(pair, true, MarkPolicy::Remove);
    }
    world.schedule_cleanup();
}

/// Marks the ids `ids`, which no entity stores anymore, without despawning their entities, and
/// runs the cleanup pass at once.
pub(crate) fn retire_now(world: &mut World, ids: &[ComponentId]) {
    for &id in ids {
        world.mark_for_cleanup(id, false, MarkPolicy::Remove);
    }
    run_cleanup(world);
}

/// Panics if despawning `root` panics: because `root`, or an entity that its policies despawn
/// in turn, is a component entity with [`OnDespawnComponent::Panic`] or that cannot be
/// unregistered, or is the target of a pair whose relationship has [`OnDespawnTarget::Panic`].
///
/// This follows [`OnDespawnComponent::Despawn`] and [`OnDespawnTarget::Despawn`] from `root`, so
/// that a despawn that would panic changes nothing.
pub(crate) fn assert_can_despawn(world: &World, root: Entity) {
    let components = world.components();
    let mut pending = alloc::vec![root];
    let mut visited = EntityHashSet::default();
    visited.insert(root);
    let mut despawned = Vec::new();
    while let Some(entity) = pending.pop() {
        if let Some((id, kind)) = component_entity_id(world, entity) {
            let policy = world
                .get::<OnDespawnComponent>(entity)
                .copied()
                .unwrap_or_default();
            if policy == OnDespawnComponent::Panic {
                panic!(
                    "component entity {entity} cannot be despawned and `IsComponent` cannot be removed from it"
                );
            }
            assert_can_unregister(components, id);
            match policy {
                OnDespawnComponent::Panic | OnDespawnComponent::Remove => {}
                // The policy of a wildcard is always `Remove`.
                OnDespawnComponent::Despawn if matches!(kind, ComponentKind::Wildcard { .. }) => {}
                OnDespawnComponent::Despawn => {
                    let index = world.archetypes().component_index();
                    let relationship_wildcard = components.relationship_wildcard(id);
                    for record in [Some(id), relationship_wildcard]
                        .into_iter()
                        .flatten()
                        .filter_map(|id| index.get(id))
                    {
                        for &archetype_id in record.archetypes() {
                            let archetype = &world.archetypes()[archetype_id];
                            despawned.extend(archetype.entities().iter().map(ArchetypeEntity::id));
                        }
                    }
                }
            }
        }
        if let Some(wildcard) = components.target_wildcard(entity) {
            assert_holders_can_lose(world, wildcard, |entity| despawned.push(entity));
        }
        for entity in despawned.drain(..) {
            if visited.insert(entity) {
                pending.push(entity);
            }
        }
    }
}

/// Returns the id and kind of the component whose entity is `entity`, if it is a spawned
/// component entity.
fn component_entity_id(world: &World, entity: Entity) -> Option<(ComponentId, ComponentKind)> {
    let location = world.entities().get_spawned(entity).ok()?;
    if !world.archetypes()[location.archetype_id].contains(IS_COMPONENT) {
        return None;
    }
    let components = world.components();
    let id = components.id_of(entity)?;
    Some((id, components.get_info(id)?.kind()))
}

/// Runs the cleanup pass for the marked ids. Does nothing if a pass runs already: that pass
/// handles the ids.
pub(crate) fn run_cleanup(world: &mut World) {
    world.cleanup.scheduled = false;
    if world.cleanup.running {
        return;
    }
    world.cleanup.running = true;
    let mut guard = PassGuard(world);
    let world = &mut *guard;
    let mut start = 0;
    while start < world.cleanup.marked.len() {
        clear(world, start);
        let end = world.cleanup.marked.len();
        release(world, start, end);
        start = end;
    }
}

/// Resets the cleanup state of the world when the pass ends, also when a hook, an observer or
/// an [`OnDespawnTarget::Panic`] check panics, so that the world can run later passes.
struct PassGuard<'w>(&'w mut World);

impl Drop for PassGuard<'_> {
    fn drop(&mut self) {
        self.0.cleanup = Cleanup::default();
    }
}

impl Deref for PassGuard<'_> {
    type Target = World;

    fn deref(&self) -> &World {
        self.0
    }
}

impl DerefMut for PassGuard<'_> {
    fn deref_mut(&mut self) -> &mut World {
        self.0
    }
}

/// Empties the archetypes of the marked ids from `start` on, until no entity holds one of them.
fn clear(world: &mut World, start: usize) {
    loop {
        check_holders(world);
        let work = collect_work(world, start);
        if work.is_empty() {
            return;
        }
        for (archetype_id, action, entities) in work {
            for entity in entities {
                // Hooks and observers may have despawned or moved the entity. A moved entity is
                // found again in its new archetype by the next round.
                let Ok(entity) = world.get_entity_mut(entity) else {
                    continue;
                };
                if entity.location().archetype_id != archetype_id {
                    continue;
                }
                match &action {
                    Action::Despawn => entity.despawn(),
                    Action::Remove(ids) => {
                        let mut entity = entity;
                        entity.remove_by_ids(ids);
                    }
                }
            }
        }
    }
}

/// Panics if an entity holds a pair of a newly marked target whose relationship has
/// [`OnDespawnTarget::Panic`].
///
/// Targets despawned outside a pass were checked, with the targets their despawn despawns in
/// turn, before the first was despawned. This catches the targets that hooks and observers
/// despawned during the pass.
fn check_holders(world: &mut World) {
    let checked = world.cleanup.checked;
    world.cleanup.checked = world.cleanup.marked.len();
    for index in checked..world.cleanup.marked.len() {
        let marked = world.cleanup.marked[index];
        if marked.policy == MarkPolicy::Target {
            assert_holders_can_lose(world, marked.id, |_| {});
        }
    }
}

/// Returns, for each non-empty archetype that holds a marked id from `start` on, what to do with
/// its entities, and the entities.
fn collect_work(world: &World, start: usize) -> Vec<(ArchetypeId, Action, Vec<Entity>)> {
    let marked = &world.cleanup.marked[start..];
    let archetypes = world.archetypes();
    let components = world.components();
    let index = archetypes.component_index();
    let mut ids: Vec<ArchetypeId> = marked
        .iter()
        .filter_map(|marked| index.get(marked.id))
        .flat_map(|record| record.archetypes().iter().copied())
        .filter(|&archetype| !archetypes[archetype].is_empty())
        .collect();
    ids.sort_unstable();
    ids.dedup();

    ids.into_iter()
        .map(|archetype_id| {
            let archetype = &archetypes[archetype_id];
            let despawn = marked.iter().any(|marked| match marked.policy {
                MarkPolicy::Remove => false,
                MarkPolicy::Despawn => {
                    archetype.contains(marked.id) || !archetype.wildcard_pairs(marked.id).is_empty()
                }
                MarkPolicy::Target => {
                    archetype
                        .wildcard_pair_records(marked.id)
                        .iter()
                        .any(|pair| {
                            components.on_despawn_target(pair.relationship)
                                == OnDespawnTarget::Despawn
                        })
                }
            });
            let action = if despawn {
                Action::Despawn
            } else {
                let mut removed: Vec<ComponentId> = Vec::new();
                for marked in marked {
                    if archetype.contains(marked.id) {
                        removed.push(marked.id);
                    } else {
                        removed.extend_from_slice(archetype.wildcard_pairs(marked.id));
                    }
                }
                removed.sort_unstable();
                removed.dedup();
                Action::Remove(removed)
            };
            let entities = archetype
                .entities()
                .iter()
                .map(ArchetypeEntity::id)
                .collect();
            (archetype_id, action, entities)
        })
        .collect()
}

/// Frees the archetypes of the marked ids `start..end`, which are all empty, retires the ids,
/// and despawns their entities.
fn release(world: &mut World, start: usize, end: usize) {
    let marked: Vec<Marked> = world.cleanup.marked[start..end].to_vec();
    let index = world.archetypes.component_index();
    let mut archetypes: Vec<ArchetypeId> = marked
        .iter()
        .filter_map(|marked| index.get(marked.id))
        .flat_map(|record| record.archetypes().iter().copied())
        .collect();
    archetypes.sort_unstable();
    archetypes.dedup();
    world
        .archetypes
        .free(&archetypes, &mut world.storages.tables);

    // Components and pairs before wildcards, as flecs does.
    let is_wildcard = |world: &World, id| {
        matches!(
            world.components().get_info(id).map(ComponentInfo::kind),
            Some(ComponentKind::Wildcard { .. })
        )
    };
    let (wildcards, ids): (Vec<Marked>, Vec<Marked>) = marked
        .iter()
        .partition(|marked| is_wildcard(world, marked.id));
    for marked in ids.iter().chain(&wildcards) {
        if world.components().is_id_valid(marked.id) {
            retire_component(world, marked.id);
        }
    }
    // Every id is retired before any entity is despawned, so that the commands that the
    // despawns flush cannot store a marked id again.
    for marked in marked.iter().filter(|marked| marked.despawn_entity) {
        let entity = marked.id.entity();
        // `IsComponent::on_remove` finds the component unregistered and does nothing.
        if world
            .get_entity(entity)
            .is_ok_and(|entity| entity.contains::<IsComponent>())
        {
            world.despawn(entity);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        component::{
            ComponentCloneBehavior, ComponentDefinition, ComponentDescriptor, StorageType,
        },
        error::BevyError,
        lifecycle::{Despawn, HookContext},
        prelude::*,
        ptr::OwningPtr,
        system::entity_command,
        world::{CommandQueue, DeferredWorld, FilteredEntityRef},
    };
    use alloc::string::{String, ToString};
    use bevy_platform::sync::{Arc, Mutex};
    use core::alloc::Layout;

    #[derive(Component)]
    struct Position;

    #[derive(Component)]
    struct Eats;

    #[derive(Component)]
    struct Likes;

    #[derive(Component)]
    struct PartOf;

    #[derive(Component)]
    struct Blocks;

    /// Defines a relationship that is not a Rust type, so that it can be unregistered.
    fn define_component(world: &mut World) -> ComponentId {
        // SAFETY: `u32` needs no drop and is `Send + Sync`.
        let descriptor = unsafe {
            ComponentDescriptor::new_with_layout(
                "Dynamic",
                StorageType::Table,
                Layout::new::<u32>(),
                None,
                true,
                false,
                ComponentCloneBehavior::Default,
                None,
            )
        };
        let entity = world.spawn(ComponentDefinition::new(descriptor)).id();
        world.components().id_of(entity).unwrap()
    }

    fn insert_u32(world: &mut World, entity: Entity, id: ComponentId) {
        OwningPtr::make(1_u32, |ptr| {
            // SAFETY: `define_component` stores `u32`, and so do its pairs.
            unsafe { world.entity_mut(entity).insert_by_id(id, ptr) };
        });
    }

    fn set_policy<R: Component>(world: &mut World, policy: OnDespawnTarget) {
        let relationship = world.register_component::<R>();
        world.entity_mut(relationship.entity()).insert(policy);
    }

    /// Defines a component that is not a Rust type, with [`OnDespawnComponent::Despawn`].
    fn define_despawning_component(world: &mut World) -> ComponentId {
        let id = define_component(world);
        world
            .entity_mut(id.entity())
            .insert(OnDespawnComponent::Despawn);
        id
    }

    fn panic_message(result: std::thread::Result<()>) -> String {
        let payload = result.unwrap_err();
        payload
            .downcast_ref::<String>()
            .cloned()
            .or_else(|| payload.downcast_ref::<&str>().map(ToString::to_string))
            .unwrap()
    }

    /// Applies `insert_pair::<R>(target)` on `entity` and `despawn(target)` in one command queue,
    /// in the order `insert_first` says, and returns the errors of the commands.
    fn insert_and_despawn<R: Component>(
        world: &mut World,
        entity: Entity,
        target: Entity,
        value: R,
        insert_first: bool,
    ) -> Arc<Mutex<Vec<String>>> {
        let errors = Arc::new(Mutex::new(Vec::new()));
        let handler_errors = errors.clone();
        let handler = move |error: BevyError, _| {
            handler_errors.lock().unwrap().push(error.to_string());
        };
        let mut queue = CommandQueue::default();
        let mut commands = Commands::new(&mut queue, world);
        if insert_first {
            commands
                .entity(entity)
                .queue_handled(entity_command::insert_pair(target, value), handler);
            commands.entity(target).despawn();
        } else {
            commands.entity(target).despawn();
            commands
                .entity(entity)
                .queue_handled(entity_command::insert_pair(target, value), handler);
        }
        queue.apply(world);
        errors
    }

    #[test]
    fn despawning_a_target_moves_its_holders_and_frees_its_archetype() {
        let mut world = World::new();
        let apples = world.spawn_empty().id();
        let e = world.spawn(Position).insert_pair(apples, Eats).id();
        let old = world.entity(e).archetype().id();

        world.despawn(apples);

        assert_eq!(world.entity(e).archetype().component_count(), 1);
        assert!(world.entity(e).contains::<Position>());
        assert!(world.archetypes()[old].is_vacant());
        assert!(world
            .archetypes()
            .iter()
            .all(|archetype| archetype.pairs().is_empty()));
    }

    #[test]
    fn a_component_relationship_and_target_is_cleaned_up_in_one_pass() {
        let mut world = World::new();
        let a = world.register_component::<Position>();
        let x = define_component(&mut world);
        let t = world.spawn_empty().id();
        let x_t = world.register_pair(x, t);
        let likes_x = world.pair_id::<Likes>(x.entity());
        world.spawn(Position);
        let holders = [(); 4].map(|()| world.spawn(Position).id());
        insert_u32(&mut world, holders[0], x);
        insert_u32(&mut world, holders[1], x_t);
        // `(Likes, X)` stores the values of `X`.
        insert_u32(&mut world, holders[2], likes_x);
        for id in [x, x_t, likes_x] {
            insert_u32(&mut world, holders[3], id);
        }
        let any_x = world.components().target_wildcard(x.entity()).unwrap();
        let x_any = world.components().relationship_wildcard(x).unwrap();
        let generation = world.archetypes().generation();

        world.despawn(x.entity());

        for holder in holders {
            assert_eq!(world.entity(holder).archetype().components(), &[a]);
        }
        for id in [x, x_t, likes_x, any_x, x_any] {
            assert!(world.components().get_info(id).is_none());
        }
        // One batch of archetypes was freed, and no archetype was created: holders[3] would have
        // passed through `{Position, (Likes, X)}` if the component and the target were cleaned up
        // in two passes.
        assert_eq!(world.archetypes().generation().0, generation.0 + 1);
    }

    #[test]
    fn a_despawn_chain_is_one_pass() {
        let mut world = World::new();
        set_policy::<PartOf>(&mut world, OnDespawnTarget::Despawn);
        let a = world.spawn_empty().id();
        let b = world.spawn_empty().insert_pair(a, PartOf).id();
        let c = world.spawn_empty().insert_pair(b, PartOf).id();
        let d = world.spawn_empty().insert_pair(c, PartOf).id();
        let generation = world.archetypes().generation();

        world.despawn(a);

        for entity in [b, c, d] {
            assert!(world.get_entity(entity).is_err());
        }
        // The archetypes of `(PartOf, a)`, `(PartOf, b)` and `(PartOf, c)` were freed together.
        assert_eq!(world.archetypes().generation().0, generation.0 + 1);
        assert!(world
            .archetypes()
            .iter()
            .all(|archetype| archetype.pairs().is_empty()));
        assert!(!world.cleanup.running && world.cleanup.marked.is_empty());
    }

    #[test]
    fn a_hook_that_inserts_a_marked_pair_again() {
        #[derive(Resource, Default)]
        struct Removals(usize);

        fn on_remove(mut world: DeferredWorld, context: HookContext) {
            let mut removals = world.resource_mut::<Removals>();
            removals.0 += 1;
            if removals.0 == 1 {
                world.commands().queue(move |world: &mut World| {
                    insert_u32(world, context.entity, context.component_id);
                });
            }
        }

        let mut world = World::new();
        world.init_resource::<Removals>();
        let relationship = define_component(&mut world);
        world
            .register_component_hooks_by_id(relationship)
            .unwrap()
            .on_remove(on_remove);
        let t = world.spawn_empty().id();
        let pair = world.register_pair(relationship, t);
        let source = world.spawn(Position).id();
        insert_u32(&mut world, source, pair);

        world.despawn(t);

        assert_eq!(world.resource::<Removals>().0, 2);
        assert!(!world.entity(source).contains_id(pair));
        assert!(world.components().get_info(pair).is_none());
        assert!(world
            .archetypes()
            .iter()
            .all(|archetype| archetype.pairs().is_empty()));
    }

    #[test]
    fn panic_deep_in_a_despawn_chain_changes_nothing() {
        let mut world = World::new();
        set_policy::<PartOf>(&mut world, OnDespawnTarget::Despawn);
        set_policy::<Blocks>(&mut world, OnDespawnTarget::Panic);
        let a = world.spawn_empty().id();
        let b = world.spawn_empty().insert_pair(a, PartOf).id();
        let c = world.spawn_empty().insert_pair(b, PartOf).id();
        let blocker = world.spawn_empty().insert_pair(c, Blocks).id();

        let result = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| {
            world.despawn(a);
        }));

        let message = result.unwrap_err();
        let message = message.downcast_ref::<String>().unwrap();
        assert!(message.contains("`OnDespawnTarget::Panic`"), "{message}");
        assert!(
            message.contains(&alloc::format!("cannot despawn {c}")),
            "{message}"
        );
        for entity in [a, b, c, blocker] {
            assert!(world.get_entity(entity).is_ok());
        }
        let part_of = world.register_component::<PartOf>();
        for (entity, target) in [(b, a), (c, b)] {
            let pair = world.components().pair_id(part_of, target).unwrap();
            assert!(world.entity(entity).contains_id(pair));
        }
    }

    #[test]
    fn a_panic_during_a_pass_does_not_stop_later_passes() {
        #[derive(Resource, Default)]
        struct Removals(usize);

        fn on_remove(mut world: DeferredWorld, _: HookContext) {
            let mut removals = world.resource_mut::<Removals>();
            removals.0 += 1;
            assert!(removals.0 > 1, "the first removal panics");
        }

        let mut world = World::new();
        world.init_resource::<Removals>();
        let relationship = define_component(&mut world);
        world
            .register_component_hooks_by_id(relationship)
            .unwrap()
            .on_remove(on_remove);
        let [t1, t2] = [world.spawn_empty().id(), world.spawn_empty().id()];
        let pairs = [t1, t2].map(|t| world.register_pair(relationship, t));
        let sources = pairs.map(|pair| {
            let source = world.spawn(Position).id();
            insert_u32(&mut world, source, pair);
            source
        });

        let result = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| {
            world.despawn(t1);
        }));
        assert!(result.is_err());
        assert!(!world.cleanup.running && world.cleanup.marked.is_empty());

        world.despawn(t2);
        assert!(!world.entity(sources[1]).contains_id(pairs[1]));
        assert!(world.components().get_info(pairs[1]).is_none());
    }

    #[test]
    fn a_locked_pair_becomes_a_tombstone_and_its_archetypes_are_freed() {
        let mut world = World::new();
        let t = world.spawn_empty().id();
        let e = world.spawn(Position).insert_pair(t, Eats).id();
        let old = world.entity(e).archetype().id();
        let pair = world.pair_id::<Eats>(t);
        let query = QueryBuilder::<FilteredEntityRef>::new(&mut world)
            .ref_id(pair)
            .build();

        world.despawn(t);

        assert!(world.components().get_info(pair).unwrap().is_dead());
        assert!(world.archetypes()[old].is_vacant());
        assert!(world.archetypes().component_index().get(pair).is_none());
        assert!(world.archetypes().component_index().get(WILDCARD).is_some());
        drop(query);
    }

    #[test]
    fn despawning_a_component_with_despawn_despawns_its_holders() {
        let mut world = World::new();
        let c = define_despawning_component(&mut world);
        let only_c = world.spawn_empty().id();
        insert_u32(&mut world, only_c, c);
        let c_and_a = world.spawn(Position).id();
        insert_u32(&mut world, c_and_a, c);
        let only_a = world.spawn(Position).id();

        world.despawn(c.entity());

        assert!(world.get_entity(only_c).is_err());
        assert!(world.get_entity(c_and_a).is_err());
        assert!(world.entity(only_a).contains::<Position>());
        assert!(world.components().get_info(c).is_none());
    }

    #[test]
    fn despawning_a_relationship_with_despawn_despawns_the_holders_of_its_pairs() {
        let mut world = World::new();
        let r = define_despawning_component(&mut world);
        let [t1, t2] = [world.spawn_empty().id(), world.spawn_empty().id()];
        let pairs = [t1, t2].map(|t| world.register_pair(r, t));
        let holders = pairs.map(|pair| {
            let holder = world.spawn(Position).id();
            insert_u32(&mut world, holder, pair);
            holder
        });
        let r_any = world.components().relationship_wildcard(r).unwrap();

        world.despawn(r.entity());

        for holder in holders {
            assert!(world.get_entity(holder).is_err());
        }
        for id in [r, r_any, pairs[0], pairs[1]] {
            assert!(world.components().get_info(id).is_none());
        }
        for id in [r_any, pairs[0], pairs[1]] {
            assert!(world.get_entity(id.entity()).is_err());
        }
        assert!(world.get_entity(t1).is_ok() && world.get_entity(t2).is_ok());
    }

    #[test]
    fn despawn_takes_precedence_over_remove() {
        let mut world = World::new();
        set_policy::<PartOf>(&mut world, OnDespawnTarget::Despawn);
        let removed = define_component(&mut world);
        let despawned = define_despawning_component(&mut world);
        // `{Eats}` is not an archetype yet: moving the holder there would create it.
        let holder = world.spawn(Eats).id();
        insert_u32(&mut world, holder, removed);
        insert_u32(&mut world, holder, despawned);
        // Despawning `x` despawns both component entities in one pass.
        let x = world.spawn_empty().id();
        for id in [removed, despawned] {
            world.entity_mut(id.entity()).insert_pair(x, PartOf);
        }
        let generation = world.archetypes().generation();

        world.despawn(x);

        assert!(world.get_entity(holder).is_err());
        for id in [removed, despawned] {
            assert!(world.components().get_info(id).is_none());
        }
        assert_eq!(world.archetypes().generation().0, generation.0 + 1);
    }

    #[test]
    fn a_component_and_a_target_policy_chain_in_one_pass() {
        let mut world = World::new();
        set_policy::<PartOf>(&mut world, OnDespawnTarget::Despawn);
        let c = define_despawning_component(&mut world);
        let t = world.spawn_empty().id();
        insert_u32(&mut world, t, c);
        let parts = [(); 2].map(|()| world.spawn(Position).insert_pair(t, PartOf).id());
        let generation = world.archetypes().generation();

        world.despawn(c.entity());

        for entity in [t, parts[0], parts[1]] {
            assert!(world.get_entity(entity).is_err());
        }
        assert_eq!(world.archetypes().generation().0, generation.0 + 1);
        assert!(!world.cleanup.running && world.cleanup.marked.is_empty());
    }

    #[test]
    #[should_panic(expected = "is a Rust type, which cannot be unregistered")]
    fn a_rust_component_cannot_have_despawn() {
        let mut world = World::new();
        let position = world.register_component::<Position>();
        world
            .entity_mut(position.entity())
            .insert(OnDespawnComponent::Despawn);
    }

    #[test]
    fn removing_is_component_with_despawn_despawns_the_holders() {
        let mut world = World::new();
        let c = define_despawning_component(&mut world);
        let holder = world.spawn_empty().id();
        insert_u32(&mut world, holder, c);

        world.entity_mut(c.entity()).remove::<IsComponent>();

        assert!(world.get_entity(holder).is_err());
        assert!(world.components().get_info(c).is_none());
        assert!(world.get_entity(c.entity()).is_ok());
    }

    #[test]
    fn despawning_a_rust_component_panics_before_any_observer_runs() {
        #[derive(Resource, Default)]
        struct Despawns(usize);

        let mut world = World::new();
        world.init_resource::<Despawns>();
        world.add_observer(|_: On<Despawn<Name>>, mut despawns: ResMut<Despawns>| {
            despawns.0 += 1;
        });
        let position = world.register_component::<Position>();

        let result = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| {
            world.despawn(position.entity());
        }));

        let message = panic_message(result);
        assert!(message.contains("cannot be despawned"), "{message}");
        assert_eq!(world.resource::<Despawns>().0, 0);
        assert!(world.entity(position.entity()).contains::<IsComponent>());
    }

    #[test]
    fn a_component_despawn_that_reaches_a_target_panic_changes_nothing() {
        let mut world = World::new();
        set_policy::<Blocks>(&mut world, OnDespawnTarget::Panic);
        let c = define_despawning_component(&mut world);
        let x = world.spawn_empty().id();
        insert_u32(&mut world, x, c);
        let blocker = world.spawn_empty().insert_pair(x, Blocks).id();

        let result = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| {
            world.despawn(c.entity());
        }));

        let message = panic_message(result);
        assert!(message.contains("`OnDespawnTarget::Panic`"), "{message}");
        assert!(
            message.contains(&alloc::format!("cannot despawn {x}")),
            "{message}"
        );
        assert!(world.components().get_info(c).is_some());
        assert!(world.entity(x).contains_id(c));
        let blocks_x = world.pair_id::<Blocks>(x);
        assert!(world.entity(blocker).contains_id(blocks_x));
    }

    #[test]
    fn a_component_despawn_that_reaches_a_rust_component_changes_nothing() {
        let mut world = World::new();
        let c = define_despawning_component(&mut world);
        // The archetype of `holder` comes first, so a pass would despawn it before it reached
        // the component entity.
        let holder = world.spawn_empty().id();
        insert_u32(&mut world, holder, c);
        let position = world.register_component::<Position>();
        insert_u32(&mut world, position.entity(), c);

        let result = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| {
            world.despawn(c.entity());
        }));

        let message = panic_message(result);
        assert!(
            message.contains(&alloc::format!(
                "component entity {} cannot be despawned",
                position.entity()
            )),
            "{message}"
        );
        assert!(world.components().get_info(c).is_some());
        for entity in [position.entity(), holder] {
            assert!(world.entity(entity).contains_id(c));
        }
    }

    /// Despawns `C`, with [`OnDespawnComponent::Despawn`], which a plain entity and the entity
    /// of the dynamic component `D` hold, after `block` made `D` impossible to unregister. What
    /// `block` returns is kept until the end. Asserts that the despawn panics with `expected` and
    /// changes nothing.
    fn assert_despawn_blocked_by_unregister<G>(
        block: impl FnOnce(&mut World, ComponentId) -> G,
        expected: &str,
    ) {
        let mut world = World::new();
        let c = define_despawning_component(&mut world);
        // The archetype of `holder` comes first, so a pass would despawn it before it reached
        // the entity of `D`.
        let holder = world.spawn_empty().id();
        insert_u32(&mut world, holder, c);
        let d = define_component(&mut world);
        insert_u32(&mut world, d.entity(), c);
        let _guard = block(&mut world, d);

        let result = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| {
            world.despawn(c.entity());
        }));

        let message = panic_message(result);
        assert!(message.contains(expected), "{message}");
        for id in [c, d] {
            assert!(world.components().get_info(id).is_some());
        }
        for entity in [holder, d.entity()] {
            assert!(world.entity(entity).contains_id(c));
        }
    }

    #[test]
    fn a_component_despawn_that_reaches_a_component_a_query_accesses_changes_nothing() {
        assert_despawn_blocked_by_unregister(
            |world, d| {
                QueryBuilder::<FilteredEntityRef>::new(world)
                    .ref_id(d)
                    .build()
            },
            "a query accesses it",
        );
    }

    #[test]
    fn a_component_despawn_that_reaches_a_required_component_changes_nothing() {
        assert_despawn_blocked_by_unregister(
            |world, d| {
                let position = world.register_component::<Position>();
                world
                    .components
                    .get_required_by_mut(d)
                    .unwrap()
                    .insert(position);
            },
            "other components require it",
        );
    }

    #[test]
    fn a_pair_command_and_a_target_despawn_with_despawn_in_either_order() {
        for insert_first in [true, false] {
            let mut world = World::new();
            set_policy::<PartOf>(&mut world, OnDespawnTarget::Despawn);
            let target = world.spawn_empty().id();
            let entity = world.spawn(Position).id();

            let errors = insert_and_despawn(&mut world, entity, target, PartOf, insert_first);

            assert!(errors.lock().unwrap().is_empty());
            assert!(world.get_entity(entity).is_err(), "{insert_first}");
        }
    }

    #[test]
    fn a_pair_command_and_a_target_despawn_with_remove_in_either_order() {
        for insert_first in [true, false] {
            let mut world = World::new();
            let eats = world.register_component::<Eats>();
            let target = world.spawn_empty().id();
            let entity = world.spawn(Position).id();
            let archetype = world.entity(entity).archetype().id();

            let errors = insert_and_despawn(&mut world, entity, target, Eats, insert_first);

            assert!(errors.lock().unwrap().is_empty());
            assert_eq!(
                world.entity(entity).archetype().id(),
                archetype,
                "{insert_first}"
            );
            assert!(world.components().pair_id(eats, target).is_none());
        }
    }

    #[test]
    fn a_target_despawn_after_a_pair_command_with_panic_changes_nothing() {
        let mut world = World::new();
        set_policy::<Blocks>(&mut world, OnDespawnTarget::Panic);
        let target = world.spawn_empty().id();
        let entity = world.spawn_empty().id();

        let result = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| {
            insert_and_despawn(&mut world, entity, target, Blocks, true);
        }));

        let message = panic_message(result);
        assert!(message.contains("`OnDespawnTarget::Panic`"), "{message}");
        assert!(world.get_entity(target).is_ok());
        let pair = world.pair_id::<Blocks>(target);
        assert!(world.entity(entity).contains_id(pair));
    }

    #[test]
    fn a_pair_command_after_a_target_despawn_with_panic_fails() {
        let mut world = World::new();
        set_policy::<Blocks>(&mut world, OnDespawnTarget::Panic);
        let target = world.spawn_empty().id();
        let entity = world.spawn(Position).id();
        let archetype = world.entity(entity).archetype().id();

        let errors = insert_and_despawn(&mut world, entity, target, Blocks, false);

        let errors = errors.lock().unwrap();
        assert_eq!(errors.len(), 1);
        assert!(
            errors[0].contains("`OnDespawnTarget::Panic`"),
            "{}",
            errors[0]
        );
        assert!(world.get_entity(target).is_err());
        assert_eq!(world.entity(entity).archetype().id(), archetype);
    }

    #[test]
    fn a_pair_command_after_a_target_despawn_continues_a_despawn_chain() {
        let mut world = World::new();
        set_policy::<PartOf>(&mut world, OnDespawnTarget::Despawn);
        let a = world.spawn_empty().id();
        let b = world.spawn_empty().id();
        let c = world.spawn_empty().insert_pair(b, PartOf).id();

        let errors = insert_and_despawn(&mut world, b, a, PartOf, false);

        assert!(errors.lock().unwrap().is_empty());
        for entity in [a, b, c] {
            assert!(world.get_entity(entity).is_err());
        }
    }

    #[test]
    fn a_pair_command_with_a_target_that_is_not_spawned_yet_fails() {
        let mut world = World::new();
        set_policy::<PartOf>(&mut world, OnDespawnTarget::Despawn);
        let entity = world.spawn(Position).id();
        let errors = Arc::new(Mutex::new(Vec::new()));
        let handler_errors = errors.clone();

        let mut spawn_queue = CommandQueue::default();
        let target = Commands::new(&mut spawn_queue, &world).spawn_empty().id();
        let mut insert_queue = CommandQueue::default();
        Commands::new(&mut insert_queue, &world)
            .entity(entity)
            .queue_handled(
                entity_command::insert_pair(target, PartOf),
                move |error: BevyError, _| {
                    handler_errors.lock().unwrap().push(error.to_string());
                },
            );
        insert_queue.apply(&mut world);
        spawn_queue.apply(&mut world);

        assert_eq!(errors.lock().unwrap().len(), 1);
        assert!(world.entity(entity).contains::<Position>());
        assert!(world.get_entity(target).is_ok());
        let part_of = world.register_component::<PartOf>();
        assert!(world.components().pair_id(part_of, target).is_none());
    }

    #[test]
    fn a_pair_command_from_an_observer_during_a_pass_follows_the_policy() {
        let mut world = World::new();
        set_policy::<PartOf>(&mut world, OnDespawnTarget::Despawn);
        let target = world.spawn_empty().id();
        world.spawn(Position).insert_pair(target, PartOf);
        let late = world.spawn_empty().id();
        world.add_observer(move |_: On<Remove<Position>>, mut commands: Commands| {
            commands.entity(late).insert_pair(target, PartOf);
        });

        world.despawn(target);

        assert!(world.get_entity(late).is_err());
        assert!(!world.cleanup.running && world.cleanup.marked.is_empty());
    }

    #[test]
    fn inserting_a_retired_or_tombstoned_pair_by_id_panics() {
        let mut world = World::new();
        let [t1, t2] = [world.spawn_empty().id(), world.spawn_empty().id()];
        let retired = world.pair_id::<Eats>(t1);
        let tombstone = world.pair_id::<Eats>(t2);
        let _query = QueryBuilder::<FilteredEntityRef>::new(&mut world)
            .ref_id(tombstone)
            .build();
        world.despawn(t1);
        world.despawn(t2);
        assert!(world.components().get_info(tombstone).unwrap().is_dead());

        for pair in [retired, tombstone] {
            let entity = world.spawn_empty().id();
            let mut queue = CommandQueue::default();
            // SAFETY: `Eats` is zero-sized, so pairs of it are tags.
            unsafe {
                Commands::new(&mut queue, &world)
                    .entity(entity)
                    .insert_by_id(pair, Eats)
            };

            let result = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| {
                queue.apply(&mut world);
            }));

            let message = panic_message(result);
            assert!(message.contains("doesn't exist in this world"), "{message}");
            assert_eq!(world.entity(entity).archetype().component_count(), 0);
        }
    }
}
