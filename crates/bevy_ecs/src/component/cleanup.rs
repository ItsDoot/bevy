//! Cleanup of everything that refers to an unregistered component or a despawned pair target.
//!
//! When the entity of a component is despawned, or a pair target is despawned, the ids that
//! become invalid are marked: the component, `(R, *)` and the pairs of a relationship, `(*, T)`
//! and the pairs of a target. One pass then handles all of them, as flecs's `on_delete` does:
//!
//! 1. **Clear**: every entity that holds a marked id either is despawned, if it holds a pair of a
//!    despawned target whose relationship has [`OnDespawnTarget::Despawn`], or moves once to the
//!    archetype without any marked id. Hooks and observers run as usual, and may despawn more
//!    entities, which marks more ids, or insert marked ids again. This repeats until no entity
//!    holds a marked id.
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
        pair::assert_holders_can_lose, retire_component, ComponentId, ComponentInfo, ComponentKind,
        IsComponent, OnDespawnTarget, WILDCARD,
    },
    entity::Entity,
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
    /// The id is `(*, T)` of a despawned target, so the [`OnDespawnTarget`] of the
    /// relationships of its pairs applies.
    target: bool,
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
    fn mark_for_cleanup(&mut self, id: ComponentId, despawn_entity: bool, target: bool) {
        if self.cleanup.marked_ids.insert(id) {
            self.cleanup.marked.push(Marked {
                id,
                despawn_entity,
                target,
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

/// Unregisters the component `id`, whose entity was despawned or lost [`IsComponent`].
///
/// Unregistering a relationship also unregisters `(R, *)` and its pairs, and unregistering a
/// wildcard also unregisters the pairs it stands for.
///
/// A pair or wildcard that a query holds a delete lock on becomes a tombstone: it is removed
/// from every entity and from the pair index, but its info and empty storage stay until the
/// last lock is released and [`World::flush`] frees them.
pub(crate) fn unregister_component(world: &mut World, id: ComponentId) {
    let components = world.components();
    let Some(info) = components.get_info(id) else {
        return;
    };
    if info.is_dead() {
        return;
    }
    let mut marks = Vec::new();
    match info.kind() {
        ComponentKind::Plain => {
            if let Some(wildcard) = components.relationship_wildcard(id) {
                marks.push(wildcard);
                marks.extend_from_slice(components.pairs_of_relationship(id));
            }
        }
        ComponentKind::Wildcard { .. } => {
            let (relationship, target) = components.pair_parts(id).expect("a wildcard");
            marks.extend_from_slice(if relationship == WILDCARD {
                components.pairs_of_target(target)
            } else {
                components.pairs_of_relationship(relationship)
            });
        }
        ComponentKind::Pair { .. } => {}
    }
    world.mark_for_cleanup(id, false, false);
    for mark in marks {
        world.mark_for_cleanup(mark, true, false);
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
    world.mark_for_cleanup(wildcard, true, true);
    for pair in pairs {
        world.mark_for_cleanup(pair, true, false);
    }
    world.schedule_cleanup();
}

/// Marks the ids `ids`, which no entity stores anymore, without despawning their entities, and
/// runs the cleanup pass at once.
pub(crate) fn retire_now(world: &mut World, ids: &[ComponentId]) {
    for &id in ids {
        world.mark_for_cleanup(id, false, false);
    }
    run_cleanup(world);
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
        if marked.target {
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
            let despawn = marked.iter().filter(|marked| marked.target).any(|marked| {
                archetype
                    .wildcard_pair_records(marked.id)
                    .iter()
                    .any(|pair| {
                        components.on_despawn_target(pair.relationship) == OnDespawnTarget::Despawn
                    })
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
        lifecycle::HookContext,
        prelude::*,
        ptr::OwningPtr,
        world::{DeferredWorld, FilteredEntityRef},
    };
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
        let message = message.downcast_ref::<alloc::string::String>().unwrap();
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
}
