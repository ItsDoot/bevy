//! Components that describe a component entity.
//!
//! Every registered component is an entity of its [`World`](crate::world::World), and its
//! [`ComponentId`](crate::component::ComponentId) is that entity. The entity carries [`IsComponent`], a [`ComponentLayout`]
//! and a [`Name`](crate::name::Name).
//!
//! Inserting a [`ComponentDefinition`] on an entity defines a new component at that entity.

use crate::{
    archetype::{ArchetypeEntity, ArchetypeFlags, ArchetypeId},
    component::{
        Component, ComponentDescriptor, ComponentId, ComponentInfo, ComponentKind, StorageType,
        LOW_COMPONENT_IDS, WILDCARD,
    },
    entity::Entity,
    lifecycle::HookContext,
    name::Name,
    world::{DeferredWorld, World},
};
use alloc::vec::Vec;
use indexmap::IndexSet;
#[cfg(feature = "bevy_reflect")]
use {crate::reflect::ReflectComponent, bevy_reflect::Reflect};

/// Marks the entity of a registered component.
///
/// Every registered component's entity has this component. Entities with it are excluded from
/// queries by default (see [`DefaultQueryFilters`](crate::entity_disabling::DefaultQueryFilters));
/// add `With<IsComponent>` or `&IsComponent` to a query to include them.
///
/// What happens when a component entity is despawned, or this component is removed from it,
/// depends on its [`OnDespawnComponent`]: by default either panics.
#[derive(Component, Debug, Clone, Copy, PartialEq, Eq, Default)]
#[component(immutable, on_remove, clone_behavior = Ignore)]
#[cfg_attr(feature = "bevy_reflect", derive(Reflect), reflect(Component, Debug))]
pub struct IsComponent;

impl IsComponent {
    fn on_remove(mut world: DeferredWorld, context: HookContext) {
        let entity = context.entity;
        let components = world.components();
        let Some(id) = components.id_of(entity) else {
            // Not (or no longer) a registered component.
            return;
        };
        let policy = world
            .entity(entity)
            .get::<OnDespawnComponent>()
            .copied()
            .unwrap_or_default();
        if policy == OnDespawnComponent::Panic {
            panic!(
                "component entity {entity} cannot be despawned and `IsComponent` cannot be removed from it"
            );
        }
        let name = components.get_name(id).expect("registered");
        // A pair or wildcard that a query locks becomes a tombstone instead, so that despawning
        // a target never panics.
        let is_pair = components
            .get_info(id)
            .is_some_and(|info| info.kind().is_pair_or_wildcard());
        assert!(
            is_pair || !components.is_delete_locked(id),
            "cannot unregister component {name}: a query accesses it"
        );
        assert!(
            components
                .get_required_by(id)
                .is_none_or(IndexSet::is_empty),
            "cannot unregister component {name}: other components require it"
        );
        world
            .commands()
            .queue(move |world: &mut World| unregister_component(world, id));
    }
}

/// What happens when the entity of a component is despawned, or [`IsComponent`] is removed from it.
///
/// Insert this on a component entity to choose. A component entity without it behaves as
/// [`OnDespawnComponent::Panic`]. Components defined with a [`ComponentDefinition`] get
/// [`OnDespawnComponent::Remove`].
#[derive(Component, Debug, Clone, Copy, PartialEq, Eq, Default)]
#[component(immutable, on_insert, clone_behavior = Ignore)]
#[cfg_attr(
    feature = "bevy_reflect",
    derive(Reflect),
    reflect(Component, Debug, PartialEq)
)]
pub enum OnDespawnComponent {
    /// Panic.
    #[default]
    Panic,
    /// Unregister the component: remove it from every entity, running its hooks and observers,
    /// and drop its storage. The [`ComponentId`] is never valid again.
    ///
    /// Only components without a Rust type can be unregistered, since
    /// [`World::register_component`] can register a Rust type again at any time.
    /// Unregistering panics while a query accesses the component, or while another component
    /// requires it.
    Remove,
}

impl OnDespawnComponent {
    fn on_insert(world: DeferredWorld, context: HookContext) {
        let entity = context.entity;
        let components = world.components();
        let Some(info) = components
            .id_of(entity)
            .and_then(|id| components.get_info(id))
        else {
            panic!(
                "`OnDespawnComponent` can only be inserted on a component entity, and {entity} is not one"
            );
        };
        let policy = *world.entity(entity).get::<Self>().unwrap();
        assert!(
            policy != Self::Remove || info.type_id().is_none(),
            "component {} is a Rust type, which cannot be unregistered",
            info.name()
        );
    }
}

/// Unregisters the component `id`, whose entity was despawned or lost [`IsComponent`].
///
/// Unregistering a relationship first unregisters its pairs, and unregistering a wildcard
/// first unregisters the pairs it stands for.
///
/// A pair or wildcard that a query holds a delete lock on becomes a tombstone: it is removed
/// from every entity and from the pair index, but its info and empty storage stay until the
/// last lock is released and [`World::flush`] frees them.
pub(super) fn unregister_component(world: &mut World, id: ComponentId) {
    let Some(info) = world.components().get_info(id) else {
        return;
    };
    if info.is_dead() {
        return;
    }
    let kind = info.kind();
    match kind {
        ComponentKind::Plain => {
            if let Some(wildcard) = world.components().relationship_wildcard(id) {
                let pairs = world.components().pairs_of_relationship(id).to_vec();
                unregister_pairs(world, &pairs);
                retire_and_despawn(world, wildcard);
            }
        }
        ComponentKind::Wildcard { .. } => {
            let (relationship, target) = world.components().pair_parts(id).expect("a wildcard");
            let pairs = if relationship == WILDCARD {
                world.components().pairs_of_target(target).to_vec()
            } else {
                world
                    .components()
                    .pairs_of_relationship(relationship)
                    .to_vec()
            };
            unregister_pairs(world, &pairs);
        }
        ComponentKind::Pair { .. } => {}
    }
    // Wildcards are never stored on an entity, and the pairs they stand for are gone.
    if !matches!(kind, ComponentKind::Wildcard { .. }) {
        remove_from_every_entity(world, &[id]);
    }
    retire_component(world, id);
}

/// Unregisters the pairs `pairs`: removes them from every entity, with one move per entity, then
/// retires them and despawns their entities.
pub(super) fn unregister_pairs(world: &mut World, pairs: &[ComponentId]) {
    if pairs.is_empty() {
        return;
    }
    remove_from_every_entity(world, pairs);
    for &pair in pairs {
        retire_and_despawn(world, pair);
    }
}

/// Retires the component `id`, which no entity stores, and despawns its entity if it is spawned.
pub(super) fn retire_and_despawn(world: &mut World, id: ComponentId) {
    if !world.components().is_id_valid(id) {
        return;
    }
    retire_component(world, id);
    // `IsComponent::on_remove` finds the component unregistered and does nothing.
    if world
        .get_entity(id.entity())
        .is_ok_and(|entity| entity.contains::<IsComponent>())
    {
        world.despawn(id.entity());
    }
}

/// Removes the components `ids` from every entity that has any of them. Each entity moves once,
/// to the archetype without all of them.
///
/// Hooks and observers of the removal may insert the components again, so this repeats until
/// no entity has any of them.
fn remove_from_every_entity(world: &mut World, ids: &[ComponentId]) {
    loop {
        let mut archetype_ids: Vec<ArchetypeId> = ids
            .iter()
            .filter_map(|id| world.archetypes().component_index().get(id))
            .flat_map(|archetypes| archetypes.keys().copied())
            .collect();
        archetype_ids.sort_unstable();
        archetype_ids.dedup();
        let mut moves: Vec<(Vec<ComponentId>, Vec<Entity>)> = Vec::new();
        for archetype_id in archetype_ids {
            let archetype = &world.archetypes()[archetype_id];
            if archetype.is_empty() {
                continue;
            }
            let removed = ids
                .iter()
                .copied()
                .filter(|&id| archetype.contains(id))
                .collect();
            let entities = archetype
                .entities()
                .iter()
                .map(ArchetypeEntity::id)
                .collect();
            moves.push((removed, entities));
        }
        if moves.is_empty() {
            break;
        }
        for (removed, entities) in moves {
            for entity in entities {
                if let Ok(mut entity) = world.get_entity_mut(entity) {
                    entity.remove_by_ids(&removed);
                }
            }
        }
    }
}

/// Marks the archetypes of the component `id` dead, and frees it or, for a locked pair or
/// wildcard, makes it a tombstone. No entity may store `id` anymore.
pub(crate) fn retire_component(world: &mut World, id: ComponentId) {
    let kind = world.components().get_info(id).expect("registered").kind();
    if !matches!(kind, ComponentKind::Wildcard { .. }) {
        let dead: Vec<ArchetypeId> = world
            .archetypes()
            .component_index()
            .get(&id)
            .into_iter()
            .flat_map(|archetypes| archetypes.keys().copied())
            .collect();
        for archetype_id in dead {
            world.archetypes[archetype_id]
                .flags
                .insert(ArchetypeFlags::DEAD);
        }
    }
    if kind.is_pair_or_wildcard() {
        world.components.forget_pair(id);
        if world.components.delete_locks.tombstone_if_locked(id) {
            world.components.mark_dead(id);
            world.removed_components.remove(id);
            world.bundles.forget_component(id);
            return;
        }
    }
    free_component(world, id);
}

/// Frees the storage and registration of the unregistered component `id`.
pub(super) fn free_component(world: &mut World, id: ComponentId) {
    world.storages.sparse_sets.remove(id);
    world.storages.non_sends.remove(id);
    world.removed_components.remove(id);
    world.bundles.forget_component(id);
    world.components.unregister(id);
}

impl World {
    /// Frees the tombstones of components whose last delete lock was released.
    pub(crate) fn free_tombstones(&mut self) {
        for id in self.components.delete_locks.take_pending_free() {
            free_component(self, id);
        }
    }
}

/// The memory layout and storage of a registered component, stored on its entity.
///
/// This mirrors the component's [`ComponentInfo`], which remains the source of truth.
/// Inserting a layout that disagrees with the registered component panics.
#[derive(Component, Debug, Clone, Copy, PartialEq, Eq)]
#[component(immutable, on_insert, clone_behavior = Ignore)]
#[cfg_attr(feature = "bevy_reflect", derive(Reflect), reflect(Component, Debug))]
pub struct ComponentLayout {
    /// The size of the component in bytes.
    pub size: usize,
    /// The alignment of the component in bytes.
    pub align: usize,
    /// How the component is stored.
    pub storage: StorageType,
    /// Whether the component is `Send + Sync`.
    pub send_sync: bool,
    /// Whether the component is mutable.
    pub mutable: bool,
}

impl ComponentLayout {
    /// Returns the layout of a registered component.
    pub fn of(info: &ComponentInfo) -> Self {
        Self {
            size: info.layout().size(),
            align: info.layout().align(),
            storage: info.storage_type(),
            send_sync: info.is_send_and_sync(),
            mutable: info.mutable(),
        }
    }

    fn on_insert(world: DeferredWorld, context: HookContext) {
        let components = world.components();
        let Some(info) = components
            .id_of(context.entity)
            .and_then(|id| components.get_info(id))
        else {
            panic!(
                "`ComponentLayout` can only be inserted on a component entity, and {} is not one",
                context.entity
            );
        };
        let layout = world.entity(context.entity).get::<Self>().copied().unwrap();
        assert_eq!(
            layout,
            Self::of(info),
            "`ComponentLayout` of component entity {} does not match its registration",
            context.entity
        );
    }
}

/// Defines a component at the entity it is inserted on.
///
/// The entity becomes a component entity: its [`ComponentId`] is the entity itself, and it gains
/// [`IsComponent`], a [`ComponentLayout`], [`OnDespawnComponent::Remove`] and, if it has none,
/// a [`Name`]. Despawning the entity then unregisters the component. The registration
/// happens when the world applies commands, which [`World::spawn`] and
/// [`EntityWorldMut::insert`](crate::world::EntityWorldMut::insert) do before they return.
///
/// Only components without a Rust type can be defined this way, so that
/// [`World::register_component`] always returns the same id for a type.
/// To register a component from a descriptor at a newly allocated id instead, use
/// [`World::register_component_with_descriptor`].
///
/// # Panics
///
/// Inserting a definition panics if the entity is already a component entity, or if its index is
/// below [`LOW_COMPONENT_IDS`], which is reserved for ids that the world allocates.
///
/// ```
/// # use bevy_ecs::{component::{ComponentCloneBehavior, ComponentDefinition, ComponentDescriptor, StorageType}, prelude::*};
/// # use core::alloc::Layout;
/// let mut world = World::new();
/// // SAFETY: `u64` needs no drop function, and is `Send + Sync`.
/// let descriptor = unsafe {
///     ComponentDescriptor::new_with_layout(
///         "Health",
///         StorageType::Table,
///         Layout::new::<u64>(),
///         None,
///         true,
///         false,
///         ComponentCloneBehavior::Default,
///         None,
///     )
/// };
/// let entity = world.spawn(ComponentDefinition::new(descriptor)).id();
/// let health = world.components().id_of(entity).unwrap();
/// assert_eq!(health.entity(), entity);
/// ```
#[derive(Component, Debug, Clone)]
#[component(immutable, on_insert, clone_behavior = Ignore)]
pub struct ComponentDefinition(ComponentDescriptor);

impl ComponentDefinition {
    /// Wraps `descriptor` to define a component at an entity.
    ///
    /// # Panics
    ///
    /// Panics if `descriptor` has a [`TypeId`](core::any::TypeId).
    pub fn new(descriptor: ComponentDescriptor) -> Self {
        assert!(
            descriptor.type_id().is_none(),
            "a `ComponentDefinition` cannot define {}, which is a Rust type",
            descriptor.name()
        );
        Self(descriptor)
    }

    /// Returns the descriptor of the defined component.
    pub fn descriptor(&self) -> &ComponentDescriptor {
        &self.0
    }

    fn on_insert(mut world: DeferredWorld, context: HookContext) {
        let entity = context.entity;
        assert!(
            entity.index_u32() >= LOW_COMPONENT_IDS,
            "cannot define a component at entity {entity}: indices below {LOW_COMPONENT_IDS} are reserved for component ids the world allocates"
        );
        assert!(
            world.components().id_of(entity).is_none(),
            "cannot define a component at entity {entity}, which is already a component entity"
        );
        let layout = world
            .entity(entity)
            .get::<ComponentDefinition>()
            .unwrap()
            .0
            .layout();
        world.components().assert_can_define_at(entity, layout);
        world
            .commands()
            .queue(move |world: &mut World| define_component(world, entity));
    }
}

/// Registers the component of the [`ComponentDefinition`] on `entity`.
fn define_component(world: &mut World, entity: Entity) {
    let Ok(entity_ref) = world.get_entity(entity) else {
        // Despawned before the definition was applied.
        return;
    };
    let Some(definition) = entity_ref.get::<ComponentDefinition>() else {
        // Removed before the definition was applied.
        return;
    };
    if world.components().id_of(entity).is_some() {
        // A definition inserted twice before commands were applied is defined once.
        return;
    }
    let descriptor = definition.0.clone();
    // A pair targeting `entity` may have been registered by a command queued before this one.
    world
        .components()
        .assert_can_define_at(entity, descriptor.layout());
    let id = ComponentId::from_entity_unchecked(entity);
    // SAFETY: `id` is not registered. Its index is not a low index, which only the world
    // allocates, and the entity cannot be despawned once it has `IsComponent`, so the id is
    // not reused.
    unsafe { world.components.register_spawned_component(id, descriptor) };
    let info = world.components().get_info(id).expect("just registered");
    let layout = ComponentLayout::of(info);
    let name = Name::new(alloc::format!("{}", info.name()));
    world
        .entity_mut(entity)
        .insert((IsComponent, layout, OnDespawnComponent::Remove))
        .insert_if_new(name);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        component::{ComponentDescriptor, ComponentId, FIRST_USER_COMPONENT, LOW_COMPONENT_IDS},
        lifecycle::{Add, Remove},
        name::Name,
        observer::{Observer, On},
        prelude::*,
        world::FilteredEntityRef,
    };
    use alloc::{format, vec::Vec};
    use core::alloc::Layout;

    #[derive(Component)]
    struct A;

    #[derive(Component)]
    #[component(storage = "SparseSet")]
    struct B(#[expect(dead_code, reason = "gives the component a size")] u32);

    /// Asserts that every registered component of `world` has a matching component entity.
    fn assert_component_entities(world: &World) {
        let mut checked = 0;
        for (id, info) in world.components().iter_registered() {
            let entity = world
                .get_entity(id.entity())
                .unwrap_or_else(|_| panic!("component {:?} has no spawned entity", info.name()));
            assert!(entity.contains::<IsComponent>());
            assert_eq!(
                entity.get::<ComponentLayout>(),
                Some(&ComponentLayout::of(info))
            );
            assert_eq!(world.components().id_of(id.entity()), Some(id));
            checked += 1;
        }
        assert!(checked > 0);
    }

    fn dynamic_descriptor(index: usize) -> ComponentDescriptor {
        // SAFETY: `u8` is `Send + Sync` and needs no drop.
        unsafe {
            ComponentDescriptor::new_with_layout(
                format!("Dynamic{index}"),
                StorageType::Table,
                Layout::new::<u8>(),
                None,
                true,
                false,
                crate::component::ComponentCloneBehavior::Default,
                None,
            )
        }
    }

    #[test]
    fn every_component_has_an_entity() {
        let mut world = World::new();
        assert_component_entities(&world);

        let a = world.register_component::<A>();
        assert_eq!(
            world.entity(a.entity()).get::<Name>().unwrap().as_str(),
            format!("{}", world.components().get_info(a).unwrap().name())
        );

        world.spawn(B(1));
        world.flush();
        assert_component_entities(&world);
        let b = world.component_id::<B>().unwrap();
        assert_eq!(
            world
                .entity(b.entity())
                .get::<ComponentLayout>()
                .unwrap()
                .storage,
            StorageType::SparseSet
        );
    }

    #[test]
    fn queued_and_immediate_registration_agree() {
        let mut world = World::new();
        let queued = world.components_queue().queue_register_component::<A>();
        assert!(world.get_entity(queued.entity()).is_err());
        world.flush();
        assert_eq!(world.register_component::<A>(), queued);
        let immediate = world.register_component::<B>();
        assert_eq!(
            world.entity(queued.entity()).archetype().id(),
            world.entity(immediate.entity()).archetype().id()
        );
        assert_component_entities(&world);
    }

    #[test]
    #[should_panic(expected = "cannot be despawned")]
    fn despawning_a_component_entity_panics() {
        let mut world = World::new();
        let a = world.register_component::<A>();
        world.despawn(a.entity());
    }

    #[test]
    #[should_panic(expected = "cannot be despawned")]
    fn removing_is_component_panics() {
        let mut world = World::new();
        let a = world.register_component::<A>();
        world.entity_mut(a.entity()).remove::<IsComponent>();
    }

    #[test]
    fn queries_exclude_component_entities_by_default() {
        let mut world = World::new();
        let a = world.register_component::<A>();
        let e = world.spawn(A).id();

        let entities: Vec<Entity> = world.query::<Entity>().iter(&world).collect();
        assert!(entities.contains(&e));
        assert!(!entities.contains(&a.entity()));

        let component_entities: Vec<Entity> = world
            .query_filtered::<Entity, With<IsComponent>>()
            .iter(&world)
            .collect();
        assert!(component_entities.contains(&a.entity()));
        assert!(!component_entities.contains(&e));
        assert_eq!(
            component_entities.len(),
            world.components().num_registered()
        );
    }

    #[test]
    fn clear_all_keeps_component_entities() {
        let mut world = World::new();
        world.register_component::<A>();
        let e = world.spawn(B(3)).id();
        world.flush();
        let registered = world.components().num_registered();

        world.clear_all();

        assert!(world.get_entity(e).is_err());
        assert_eq!(world.components().num_registered(), registered);
        assert_component_entities(&world);
        // New entities do not reuse component ids.
        let new = world.spawn(A).id();
        assert!(world.components().id_of(new).is_none());
        assert_component_entities(&world);
    }

    #[test]
    fn high_ids_get_entities() {
        let mut world = World::new();
        let mut ids = Vec::new();
        for index in 0..LOW_COMPONENT_IDS as usize {
            ids.push(world.register_component_with_descriptor(dynamic_descriptor(index)));
        }
        let high: Vec<ComponentId> = ids
            .iter()
            .copied()
            .filter(|id| id.low_index().is_none())
            .collect();
        assert!(!high.is_empty());
        assert!(high
            .iter()
            .all(|id| id.entity().index_u32() >= LOW_COMPONENT_IDS));
        assert_component_entities(&world);

        // A high id can be stored and queried like a low id.
        let mut entity = world.spawn_empty();
        let id = high[0];
        crate::ptr::OwningPtr::make(7_u8, |ptr| {
            // SAFETY: `id` was registered with the layout of `u8`.
            unsafe { entity.insert_by_id(id, ptr) };
        });
        let entity = entity.id();
        assert_eq!(world.entity(entity).archetype().components().len(), 1);
        assert!(world.entity(entity).contains_id(id));
        world.clear_all();
        assert_component_entities(&world);
    }

    #[test]
    fn registering_while_spawning_a_component_entity() {
        #[derive(Component)]
        struct RegisteredByObserver;

        let mut world = World::new();
        world.add_observer(|_: On<Add<IsComponent>>, mut commands: Commands| {
            commands.queue(|world: &mut World| {
                world.register_component::<RegisteredByObserver>();
            });
        });
        world.register_component::<A>();
        world.flush();
        assert!(world.component_id::<RegisteredByObserver>().is_some());
        assert_component_entities(&world);
    }

    #[test]
    fn defining_a_component_at_an_entity() {
        let mut world = World::new();
        let entity = world
            .spawn(ComponentDefinition::new(dynamic_descriptor(0)))
            .id();
        let id = world.components().id_of(entity).unwrap();
        assert_eq!(id.entity(), entity);
        assert_eq!(id.low_index(), None);
        let name = format!("{}", world.components().get_name(id).unwrap());
        assert_eq!(world.get::<Name>(entity).unwrap().as_str(), name);
        assert_component_entities(&world);

        // The component works like any other dynamic component.
        let holder = world.spawn_empty().id();
        crate::ptr::OwningPtr::make(7_u8, |ptr| {
            // SAFETY: the component was defined with the layout of `u8`.
            unsafe { world.entity_mut(holder).insert_by_id(id, ptr) };
        });
        let value = world.entity(holder).get_by_id(id).unwrap();
        // SAFETY: the component was defined with the layout of `u8`.
        assert_eq!(unsafe { *value.deref::<u8>() }, 7);

        // `clear_all` keeps the definition's registration and entity.
        world.clear_all();
        assert_eq!(world.components().id_of(entity), Some(id));
        assert_component_entities(&world);
    }

    #[test]
    fn defining_keeps_an_existing_name() {
        let mut world = World::new();
        let entity = world
            .spawn((
                Name::new("Health"),
                ComponentDefinition::new(dynamic_descriptor(0)),
            ))
            .id();
        assert!(world.components().id_of(entity).is_some());
        assert_eq!(world.get::<Name>(entity).unwrap().as_str(), "Health");
    }

    #[test]
    #[should_panic(expected = "which is a Rust type")]
    fn defining_a_rust_type_panics() {
        ComponentDefinition::new(ComponentDescriptor::new::<A>());
    }

    #[test]
    #[should_panic(expected = "already a component entity")]
    fn redefining_a_component_panics() {
        let mut world = World::new();
        let entity = world
            .spawn(ComponentDefinition::new(dynamic_descriptor(0)))
            .id();
        world
            .entity_mut(entity)
            .insert(ComponentDefinition::new(dynamic_descriptor(1)));
    }

    #[test]
    #[should_panic(expected = "reserved for component ids")]
    fn defining_at_a_low_index_panics() {
        let mut world = World::new();
        // Reserved for builtin components, and never spawned.
        let entity = Entity::from_raw_u32(FIRST_USER_COMPONENT - 1).unwrap();
        world
            .spawn_at(entity, ComponentDefinition::new(dynamic_descriptor(0)))
            .unwrap();
    }

    /// Defines a dynamic `u8` component and inserts it on two new entities.
    fn define_with_holders(world: &mut World) -> (ComponentId, [Entity; 2]) {
        let entity = world
            .spawn(ComponentDefinition::new(dynamic_descriptor(0)))
            .id();
        let id = world.components().id_of(entity).unwrap();
        let holders = [world.spawn(A).id(), world.spawn_empty().id()];
        for holder in holders {
            crate::ptr::OwningPtr::make(1_u8, |ptr| {
                // SAFETY: the component was defined with the layout of `u8`.
                unsafe { world.entity_mut(holder).insert_by_id(id, ptr) };
            });
        }
        (id, holders)
    }

    #[test]
    fn despawning_a_defined_component_unregisters_it() {
        #[derive(Resource, Default)]
        struct Removed(usize);

        let mut world = World::new();
        world.init_resource::<Removed>();
        let (id, holders) = define_with_holders(&mut world);
        world.spawn(
            Observer::new(|_: On<Remove<()>>, mut removed: ResMut<Removed>| removed.0 += 1)
                .with_component(id),
        );
        let dead_archetype = world.entity(holders[0]).archetype().id();

        world.despawn(id.entity());

        assert_eq!(world.resource::<Removed>().0, 2);
        assert!(world.components().get_info(id).is_none());
        assert!(world.components().id_of(id.entity()).is_none());
        for holder in holders {
            assert!(!world.entity(holder).contains_id(id));
        }
        assert!(world.archetypes()[dead_archetype]
            .flags()
            .contains(ArchetypeFlags::DEAD));
        let mut query = world.query::<Entity>();
        query.update_archetypes(&world);
        assert!(!query.matched_archetypes.contains(dead_archetype.index()));

        // The index is freed with a new generation, so the old id stays dead.
        assert!(world.get_entity(id.entity()).is_err());
    }

    #[test]
    fn removing_is_component_unregisters_and_keeps_the_entity() {
        let mut world = World::new();
        let (id, holders) = define_with_holders(&mut world);
        world.entity_mut(id.entity()).remove::<IsComponent>();
        assert!(world.components().get_info(id).is_none());
        assert!(world.entities().contains_spawned(id.entity()));
        assert!(!world.entity(holders[0]).contains_id(id));
        // The entity is an ordinary entity now.
        world.despawn(id.entity());
    }

    #[test]
    #[cfg_attr(
        bevy_ecs_high_component_ids,
        ignore = "no low ids are left for user components"
    )]
    fn unregistering_a_low_id_retires_its_index() {
        let mut world = World::new();
        let id = world.register_component_with_descriptor(dynamic_descriptor(0));
        let index = id.low_index().unwrap();
        world
            .entity_mut(id.entity())
            .insert(OnDespawnComponent::Remove);
        world.despawn(id.entity());
        assert!(world.components().get_info(id).is_none());
        assert_ne!(world.spawn_empty().id().index_u32() as usize, index);
        let next = world.register_component_with_descriptor(dynamic_descriptor(1));
        assert_ne!(next.low_index(), Some(index));
    }

    #[test]
    #[should_panic(expected = "a query accesses it")]
    fn unregistering_while_a_query_accesses_it_panics() {
        let mut world = World::new();
        let (id, _) = define_with_holders(&mut world);
        let _query = QueryBuilder::<FilteredEntityRef>::new(&mut world)
            .ref_id(id)
            .build();
        world.despawn(id.entity());
    }

    #[test]
    fn dropping_the_query_releases_the_lock() {
        let mut world = World::new();
        let (id, _) = define_with_holders(&mut world);
        let query = QueryBuilder::<FilteredEntityRef>::new(&mut world)
            .ref_id(id)
            .build();
        let readonly = query.into_readonly();
        assert!(world.components().is_delete_locked(id));
        drop(readonly);
        assert!(!world.components().is_delete_locked(id));
        // Filtering on the component does not lock it.
        let _query = QueryBuilder::<Entity>::new(&mut world).with_id(id).build();
        world.despawn(id.entity());
        assert!(world.components().get_info(id).is_none());
    }

    #[test]
    #[should_panic(expected = "is a Rust type")]
    fn rust_types_cannot_be_unregistered() {
        let mut world = World::new();
        let id = world.register_component::<A>();
        world
            .entity_mut(id.entity())
            .insert(OnDespawnComponent::Remove);
    }
}
