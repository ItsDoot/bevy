//! Components that describe a component entity.
//!
//! Every registered component is an entity of its [`World`](crate::world::World), and its
//! [`ComponentId`](crate::component::ComponentId) is that entity. The entity carries [`IsComponent`].
//!
//! The component's name, layout and storage are read from its
//! [`ComponentInfo`](crate::component::ComponentInfo), through
//! [`World::components`](crate::world::World::components).

use crate::{
    archetype::ArchetypeEntity,
    component::{Component, ComponentId, FIRST_USER_COMPONENT},
    entity::Entity,
    entity_disabling::DefaultQueryFilters,
    lifecycle::HookContext,
    world::{DeferredWorld, World},
};
use alloc::vec::Vec;
use log::warn;
#[cfg(feature = "bevy_reflect")]
use {crate::reflect::ReflectComponent, bevy_reflect::Reflect};

/// Marks the entity of a registered component.
///
/// Every registered component's entity has this component. Entities with it are excluded from
/// queries by default (see [`DefaultQueryFilters`](crate::entity_disabling::DefaultQueryFilters));
/// add `With<IsComponent>` or `&IsComponent` to a query to include them.
///
/// What happens when a component entity is despawned, or this component is removed from it,
/// depends on its [`OnDespawnComponent`]: by default either panics. Under
/// [`OnDespawnComponent::Remove`], removing this component despawns the entity.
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
        #[cfg(debug_assertions)]
        if components.is_delete_locked(id) {
            warn!(
                "component {} was despawned while a query accesses it: the query will no longer match it",
                components.get_name(id).expect("registered")
            );
        }
        world
            .commands()
            .queue(move |world: &mut World| unregister_component(world, id));
    }
}

/// What happens when the entity of a component is despawned, or [`IsComponent`] is removed from it.
///
/// Insert this on a component entity to choose. A component entity without it behaves as
/// [`OnDespawnComponent::Panic`].
///
/// If this is inserted on an entity that is not a component entity, or as
/// [`OnDespawnComponent::Remove`] on the entity of a builtin component, it is removed again and
/// a warning is logged.
#[derive(Component, Debug, Clone, Copy, PartialEq, Eq, Default)]
#[component(immutable, on_insert, clone_behavior = Ignore)]
#[cfg_attr(
    feature = "bevy_reflect",
    derive(Reflect),
    reflect(Component, Debug, PartialEq)
)]
pub enum OnDespawnComponent {
    /// Panics when trying to despawn. This is the default despawn policy.
    #[default]
    Panic,
    /// Unregister the component: remove it from every entity, running its hooks and observers,
    /// and drop its storage. The [`ComponentId`] is never valid again: if [`IsComponent`] was
    /// removed from the entity, the entity is despawned too.
    ///
    /// The builtin components below [`FIRST_USER_COMPONENT`] cannot be unregistered.
    ///
    /// A hook or observer of the removal may insert the component again, on any entity, and it
    /// is then removed again. Unregistering panics if the component is still inserted again
    /// after it was removed from every entity 16 times.
    ///
    /// Components that require it stop requiring it, along with the components
    /// they required only through it. A query that accesses the component
    /// finds nothing for it from then on; debug builds log a warning when this
    /// happens.
    ///
    /// A Rust type can be registered again afterwards, and gets a new [`ComponentId`]. Whatever
    /// cached the old id keeps it: a [`QueryState`](crate::query::QueryState) or system built
    /// before keeps finding nothing, observers watching the type no longer run, and components
    /// that required the type do not require it again.
    Remove,
}

impl OnDespawnComponent {
    fn on_insert(mut world: DeferredWorld, context: HookContext) {
        let entity = context.entity;
        let components = world.components();
        let Some(id) = components.id_of(entity) else {
            warn!(
                "Tried inserting `OnDespawnComponent` on entity {entity}, which is not a \
                component entity, so it is removed."
            );
            world.commands().entity(entity).try_remove::<Self>();
            return;
        };
        let policy = *world.entity(entity).get::<Self>().unwrap();
        let builtin = id
            .low_index()
            .is_some_and(|index| index < FIRST_USER_COMPONENT as usize);
        if policy == Self::Remove && builtin {
            warn!(
                "Tried inserting `OnDespawnComponent::Remove` on the entity of component {}, \
                a builtin, which cannot be unregistered, so it is removed.",
                components.get_name(id).expect("registered")
            );
            world.commands().entity(entity).try_remove::<Self>();
        }
    }
}

/// How many times [`unregister_component`] removes the component from every entity that has it
/// before it panics, because hooks or observers keep inserting it again.
const MAX_UNREGISTER_PASSES: usize = 16;

/// Unregisters the component `id`, whose entity was despawned or lost [`IsComponent`].
///
/// The entity is despawned if it still exists, so that its id cannot be registered again.
fn unregister_component(world: &mut World, id: ComponentId) {
    if world.components().get_info(id).is_none() {
        return;
    }
    // Hooks and observers of the removal may insert the component again, so repeat until no
    // entity has it. The passes are bounded, since one that always inserts it again would
    // otherwise never let this return.
    for pass in 0.. {
        let entities: Vec<Entity> = world
            .archetypes()
            .component_index()
            .get(&id)
            .into_iter()
            .flat_map(|archetypes| archetypes.keys())
            .flat_map(|&archetype_id| world.archetypes()[archetype_id].entities())
            .map(ArchetypeEntity::id)
            .collect();
        if entities.is_empty() {
            break;
        }
        if pass == MAX_UNREGISTER_PASSES {
            panic!(
                "component {} cannot be unregistered: after it was removed from every entity \
                {MAX_UNREGISTER_PASSES} times, {} entities have it again. A hook or observer of \
                its removal keeps inserting it",
                world.components().get_name(id).expect("registered"),
                entities.len()
            );
        }
        for entity in entities {
            if let Ok(mut entity) = world.get_entity_mut(entity) {
                entity.remove_by_id(id);
            }
        }
    }
    // Nothing may find the archetypes and tables laid out for this component.
    world.archetypes.remove_component(id);
    world.storages.tables.remove_component(id);
    world.storages.sparse_sets.remove(id);
    world.storages.non_sends.remove(id);
    world.removed_components.remove(id);
    if let Some(mut filters) = world.get_resource_mut::<DefaultQueryFilters>()
        && filters.disabling_ids().any(|disabling| disabling == id)
    {
        filters.unregister_disabling_component(id);
    }
    world.bundles.forget_component(id);
    world.components.unregister(id);
    let rebuilt = world
        .bundles
        .rebuild_requiring(id, &mut world.storages, &world.components);
    world.archetypes.forget_bundle_inserts(&rebuilt);
    if let Ok(entity) = world.get_entity_mut(id.entity()) {
        entity.despawn();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        archetype::ArchetypeFlags,
        component::{
            ComponentDescriptor, ComponentId, StorageType, IS_RESOURCE, LOW_COMPONENT_ID_LIMIT,
        },
        entity_disabling::Disabled,
        lifecycle::{Add, HookContext, Remove},
        observer::{Observer, On},
        prelude::*,
        system::SystemState,
        world::{DeferredWorld, FilteredEntityRef},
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

        world.register_component::<A>();
        world.spawn(B(1));
        world.flush();
        assert_component_entities(&world);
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
        // Queries still exclude component entities.
        assert_eq!(world.query::<Entity>().iter(&world).count(), 0);
        // New entities do not reuse component ids.
        let new = world.spawn(A).id();
        assert!(world.components().id_of(new).is_none());
        assert_component_entities(&world);
    }

    #[test]
    fn high_ids_get_entities() {
        let mut world = World::new();
        let mut ids = Vec::new();
        for index in 0..LOW_COMPONENT_ID_LIMIT as usize {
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
            .all(|id| id.entity().index_u32() >= LOW_COMPONENT_ID_LIMIT));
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
    fn inserting_a_pending_resource_while_spawning_a_component_entity() {
        #[derive(Resource, Default)]
        struct X;
        #[derive(Resource, Default)]
        struct R;

        let mut world = World::new();
        world.commands().queue(|world: &mut World| {
            world.init_resource::<R>();
        });
        // Registers both without spawning their entities.
        SystemState::<(Option<Res<X>>, Option<Res<R>>)>::new(&mut world);
        world.flush();
        assert!(world.contains_resource::<R>());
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

    /// Registers a dynamic `u8` component that can be unregistered.
    fn register_removable(world: &mut World) -> ComponentId {
        let id = world.register_component_with_descriptor(dynamic_descriptor(0));
        world
            .entity_mut(id.entity())
            .insert(OnDespawnComponent::Remove);
        id
    }

    /// Registers a removable dynamic `u8` component and inserts it on two new entities.
    fn register_with_holders(world: &mut World) -> (ComponentId, [Entity; 2]) {
        let id = register_removable(world);
        let holders = [world.spawn(A).id(), world.spawn_empty().id()];
        for holder in holders {
            crate::ptr::OwningPtr::make(1_u8, |ptr| {
                // SAFETY: the component was registered with the layout of `u8`.
                unsafe { world.entity_mut(holder).insert_by_id(id, ptr) };
            });
        }
        (id, holders)
    }

    #[test]
    fn despawning_a_removable_component_unregisters_it() {
        #[derive(Resource, Default)]
        struct Removed(usize);

        let mut world = World::new();
        world.init_resource::<Removed>();
        let (id, holders) = register_with_holders(&mut world);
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
        let dead = &world.archetypes()[dead_archetype];
        assert!(dead.flags().contains(ArchetypeFlags::DEAD));
        assert_eq!(dead.capacity(), 0);
        assert_eq!(
            world.storages().tables[dead.table_id()].entity_capacity(),
            0
        );
        let mut query = world.query::<Entity>();
        query.update_archetypes(&world);
        assert!(!query.matched_archetypes.contains(dead_archetype.index()));

        // The index is freed with a new generation, so the old id stays dead.
        assert!(world.get_entity(id.entity()).is_err());
    }

    #[test]
    fn clear_all_despawns_entities_before_removing_resources() {
        #[derive(Resource)]
        struct Needed;

        #[derive(Component)]
        #[component(on_remove = read_needed)]
        struct Reads;

        fn read_needed(world: DeferredWorld, _: HookContext) {
            // Panics if the resource was removed before the entity was despawned.
            world.resource::<Needed>();
        }

        let mut world = World::new();
        world.insert_resource(Needed);
        world.spawn(Reads);

        world.clear_all();

        assert_eq!(world.query::<Entity>().iter(&world).count(), 0);
        assert!(!world.contains_resource::<Needed>());
        assert_component_entities(&world);
    }

    #[test]
    fn clearing_repeats_for_what_hooks_spawn_and_insert() {
        #[derive(Resource, Default)]
        struct Other;

        #[derive(Resource)]
        #[component(on_remove = insert_other)]
        struct Hooked;

        fn insert_other(mut world: DeferredWorld, _: HookContext) {
            world.commands().init_resource::<Other>();
        }

        #[derive(Component)]
        #[component(on_remove = spawn_b)]
        struct Respawns;

        fn spawn_b(mut world: DeferredWorld, _: HookContext) {
            world.commands().spawn(B(0));
        }

        let mut world = World::new();
        // `Other` is registered first, so it is removed before the hook of `Hooked` inserts it
        // again.
        world.init_resource::<Other>();
        world.insert_resource(Hooked);
        world.spawn(Respawns);

        world.clear_all();

        assert_eq!(world.query::<Entity>().iter(&world).count(), 0);
        assert!(!world.contains_resource::<Hooked>());
        assert!(!world.contains_resource::<Other>());
        assert_component_entities(&world);
    }

    #[test]
    #[should_panic(expected = "the world cannot be cleared")]
    fn clearing_panics_when_a_hook_always_spawns_again() {
        #[derive(Component)]
        #[component(on_remove = respawn)]
        struct Respawns;

        fn respawn(mut world: DeferredWorld, _: HookContext) {
            world.commands().spawn(Respawns);
        }

        let mut world = World::new();
        world.spawn(Respawns);
        world.clear_entities();
    }

    #[test]
    fn clearing_does_not_reuse_an_unregistered_id() {
        let mut world = World::new();
        // Registered first, so that no registered component has an index above the dynamic one.
        world.register_component::<OnDespawnComponent>();
        world.register_component::<A>();
        let (id, holders) = register_with_holders(&mut world);
        let dead_archetype = world.entity(holders[1]).archetype().id();
        world.despawn(id.entity());
        world.clear_all();
        let (new, holders) = register_with_holders(&mut world);
        assert_ne!(new, id);

        let archetype = &world.archetypes()[world.entity(holders[1]).archetype().id()];
        assert_ne!(archetype.id(), dead_archetype);
        assert!(!archetype.flags().contains(ArchetypeFlags::DEAD));
    }

    #[test]
    fn clearing_keeps_component_entities_as_they_are() {
        #[derive(Component, Debug, PartialEq)]
        struct Note(u32);

        let mut world = World::new();
        let id = register_removable(&mut world);
        let entity = id.entity();
        world.entity_mut(entity).insert(Note(7));

        world.clear_all();
        let kept = world.entity(entity);
        assert_eq!(
            kept.get::<OnDespawnComponent>(),
            Some(&OnDespawnComponent::Remove)
        );
        assert_eq!(kept.get::<Note>(), Some(&Note(7)));

        // Despawning still unregisters the component.
        world.despawn(entity);
        assert!(world.components().get_info(id).is_none());
    }

    #[test]
    fn clearing_despawns_an_entity_that_only_has_is_component() {
        let mut world = World::new();
        let stray = world.spawn(IsComponent).id();
        world.clear_all();
        assert!(world.get_entity(stray).is_err());
        assert_component_entities(&world);
    }

    #[test]
    fn removing_is_component_unregisters_and_despawns_the_entity() {
        let mut world = World::new();
        let (id, holders) = register_with_holders(&mut world);
        world.entity_mut(id.entity()).remove::<IsComponent>();
        assert!(world.components().get_info(id).is_none());
        assert!(!world.entity(holders[0]).contains_id(id));
        // The id cannot be registered again.
        assert!(world.get_entity(id.entity()).is_err());
    }

    #[test]
    fn unregistering_removes_a_component_that_removal_inserts_again() {
        #[derive(Resource)]
        struct Reinserts(usize);

        let mut world = World::new();
        world.insert_resource(Reinserts(3));
        world.add_observer(
            |remove: On<Remove<A>>, mut reinserts: ResMut<Reinserts>, mut commands: Commands| {
                if reinserts.0 > 0 {
                    reinserts.0 -= 1;
                    commands.entity(remove.entity).insert(A);
                }
            },
        );
        let holder = world.spawn(A).id();
        let id = world.component_id::<A>().unwrap();
        world.flush();
        world
            .entity_mut(id.entity())
            .insert(OnDespawnComponent::Remove);

        world.despawn(id.entity());

        assert_eq!(world.resource::<Reinserts>().0, 0);
        assert!(world.components().get_info(id).is_none());
        assert!(!world.entity(holder).contains_id(id));
    }

    #[test]
    #[should_panic(expected = "cannot be unregistered")]
    fn unregistering_panics_if_removal_always_inserts_the_component_again() {
        let mut world = World::new();
        world.add_observer(|remove: On<Remove<A>>, mut commands: Commands| {
            commands.entity(remove.entity).insert(A);
        });
        world.spawn(A);
        let id = world.component_id::<A>().unwrap();
        world.flush();
        world
            .entity_mut(id.entity())
            .insert(OnDespawnComponent::Remove);

        world.despawn(id.entity());
    }

    #[test]
    #[cfg_attr(
        bevy_ecs_force_high_component_ids,
        ignore = "no low ids are left for user components"
    )]
    fn unregistering_a_low_id_retires_its_index() {
        let mut world = World::new();
        let id = register_removable(&mut world);
        let index = id.low_index().unwrap();
        world.despawn(id.entity());
        assert!(world.components().get_info(id).is_none());
        assert_ne!(world.spawn_empty().id().index_u32() as usize, index);
        let next = world.register_component_with_descriptor(dynamic_descriptor(1));
        assert_ne!(next.low_index(), Some(index));
    }

    #[test]
    fn a_query_finds_nothing_for_an_unregistered_component() {
        let mut world = World::new();
        let (id, _) = register_with_holders(&mut world);
        let mut query = QueryBuilder::<FilteredEntityRef>::new(&mut world)
            .ref_id(id)
            .build();
        assert_eq!(query.iter(&world).count(), 2);
        world.despawn(id.entity());
        assert!(world.components().get_info(id).is_none());
        // The query requires the component, so it only matches the dead archetypes, which are empty.
        assert_eq!(query.iter(&world).count(), 0);
    }

    #[test]
    #[cfg(debug_assertions)]
    fn dropping_the_query_releases_the_lock() {
        let mut world = World::new();
        let (id, _) = register_with_holders(&mut world);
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
    fn unregistering_a_required_component_drops_the_requirement() {
        use crate::component::{
            Mutable, RequiredComponentConstructor, RequiredComponentsRegistrator,
        };
        use core::sync::atomic::{AtomicU64, Ordering};

        /// The entity bits of the dynamic component that `RequiresDynamic` requires.
        static REQUIRED: AtomicU64 = AtomicU64::new(0);

        /// Has the layout and storage of the dynamic component, to construct it.
        #[derive(Component)]
        struct Dynamic(#[expect(dead_code, reason = "gives the component a size")] u8);

        #[derive(Default)]
        struct RequiresDynamic;

        impl Component for RequiresDynamic {
            const STORAGE_TYPE: StorageType = StorageType::Table;
            type Mutability = Mutable;

            fn register_required_components(
                _: ComponentId,
                registrator: &mut RequiredComponentsRegistrator,
            ) {
                let entity = Entity::from_bits(REQUIRED.load(Ordering::Relaxed));
                let id = ComponentId::from_entity_unchecked(entity);
                // SAFETY: `id` is registered, with the layout of `u8`, table storage and no drop,
                // as `Dynamic`.
                unsafe {
                    registrator.register_required_dynamic_with(id, || {
                        RequiredComponentConstructor::new(id, || Dynamic(7))
                    });
                }
            }
        }

        #[derive(Component)]
        #[require(RequiresDynamic)]
        struct Outer;

        let mut world = World::new();
        let id = register_removable(&mut world);
        let entity = id.entity();
        REQUIRED.store(entity.to_bits(), Ordering::Relaxed);

        // Cache the bundles and insert edges of `Outer`, which require the dynamic component.
        let spawned = world.spawn(Outer).id();
        let inserted = world.spawn(A).insert(Outer).id();
        let removed = world.spawn((A, Outer)).id();
        world.entity_mut(removed).remove_with_requires::<Outer>();
        for holder in [spawned, inserted] {
            assert!(world.entity(holder).contains_id(id));
        }

        world.despawn(entity);

        assert!(world.components().get_info(id).is_none());
        let outer = world.component_id::<Outer>().unwrap();
        let requires_dynamic = world.component_id::<RequiresDynamic>().unwrap();
        for requiree in [outer, requires_dynamic] {
            let required = world
                .components()
                .get_required_components(requiree)
                .unwrap();
            assert!(required.iter_ids().all(|required| required != id));
        }
        // The requirements that do not go through the unregistered component stay.
        assert!(world
            .components()
            .get_required_by(requires_dynamic)
            .unwrap()
            .contains(&outer));

        let spawned = world.spawn(Outer).id();
        let inserted = world.spawn(A).insert(Outer).id();
        let removed = world.spawn((A, Outer)).id();
        world.entity_mut(removed).remove_with_requires::<Outer>();
        for holder in [spawned, inserted] {
            let holder = world.entity(holder);
            assert!(holder.contains::<RequiresDynamic>());
            assert!(!holder.contains_id(id));
            assert!(!holder.archetype().flags().contains(ArchetypeFlags::DEAD));
        }
        let removed = world.entity(removed);
        assert!(removed.contains::<A>());
        assert!(!removed.contains::<Outer>());
        assert!(!removed.contains::<RequiresDynamic>());
    }

    #[test]
    fn unregistering_a_required_component_after_a_runtime_requirement() {
        #[derive(Component, Default)]
        struct Required;

        #[derive(Component, Default)]
        #[require(Required)]
        struct Late;

        #[derive(Component)]
        #[require(Required)]
        struct Early;

        let mut world = World::new();
        let early = world.register_component::<Early>();
        let late = world.register_component::<Late>();
        world.register_required_components::<Early, Late>();
        let required = world.component_id::<Required>().unwrap();
        // `Early` requires `Late`, but comes first in `required_by`.
        assert_eq!(
            world
                .components()
                .get_required_by(required)
                .unwrap()
                .iter()
                .copied()
                .collect::<Vec<_>>(),
            [early, late]
        );

        world
            .entity_mut(required.entity())
            .insert(OnDespawnComponent::Remove);
        world.despawn(required.entity());

        for requiree in [early, late] {
            let required_components = world
                .components()
                .get_required_components(requiree)
                .unwrap();
            assert!(required_components.iter_ids().all(|id| id != required));
        }
        let entity = world.spawn(Early).id();
        assert!(world.entity(entity).contains::<Late>());
    }

    #[test]
    fn builtins_cannot_be_unregistered() {
        let mut world = World::new();
        world
            .entity_mut(IS_RESOURCE.entity())
            .insert(OnDespawnComponent::Remove);
        assert!(!world
            .entity(IS_RESOURCE.entity())
            .contains::<OnDespawnComponent>());
    }

    #[test]
    fn components_the_world_depends_on_are_builtins() {
        let mut world = World::new();
        for id in [
            world.component_id::<DefaultQueryFilters>().unwrap(),
            world.component_id::<Disabled>().unwrap(),
            world.component_id::<OnDespawnComponent>().unwrap(),
        ] {
            world
                .entity_mut(id.entity())
                .insert(OnDespawnComponent::Remove);
            assert!(!world.entity(id.entity()).contains::<OnDespawnComponent>());
        }
    }

    #[test]
    fn unregistering_a_disabling_component_removes_its_default_filter() {
        #[derive(Component)]
        struct CustomDisabled;

        let mut world = World::new();
        world.register_disabling_component::<CustomDisabled>();
        let id = world.component_id::<CustomDisabled>().unwrap();
        world
            .entity_mut(id.entity())
            .insert(OnDespawnComponent::Remove);
        world.despawn(id.entity());

        assert!(world
            .resource::<DefaultQueryFilters>()
            .disabling_ids()
            .all(|disabling| disabling != id));
        assert!(world
            .resource::<DefaultQueryFilters>()
            .is_dense(world.components()));
    }

    #[test]
    fn on_despawn_component_is_removed_from_other_entities() {
        let mut world = World::new();
        let entity = world.spawn(OnDespawnComponent::Remove).id();
        assert!(!world.entity(entity).contains::<OnDespawnComponent>());
    }

    #[test]
    fn unregistering_a_rust_type_lets_it_register_again() {
        let mut world = World::new();
        let holders = [world.spawn(A).id(), world.spawn((A, B(1))).id()];
        let old = world.component_id::<A>().unwrap();
        let mut old_query = world.query::<&A>();
        assert_eq!(old_query.iter(&world).count(), 2);
        world.flush();

        world
            .entity_mut(old.entity())
            .insert(OnDespawnComponent::Remove);
        world.despawn(old.entity());

        assert!(world.components().get_info(old).is_none());
        assert_eq!(world.component_id::<A>(), None);
        for holder in holders {
            assert!(!world.entity(holder).contains::<A>());
        }
        assert!(world.entity(holders[1]).contains::<B>());

        // The cached bundles of `A` and `(A, B)` were forgotten, so both use the new id.
        let single = world.spawn(A).id();
        let pair = world.spawn((A, B(2))).id();
        let new = world.component_id::<A>().unwrap();
        assert_ne!(new, old);
        for entity in [single, pair] {
            assert!(world.entity(entity).contains_id(new));
        }
        assert_eq!(world.query::<&A>().iter(&world).count(), 2);
        // The query built before keeps the old id.
        assert_eq!(old_query.iter(&world).count(), 0);
    }

    #[test]
    fn unregistering_a_resource_type_removes_the_resource() {
        #[derive(Resource, Default)]
        struct R;

        let mut world = World::new();
        world.init_resource::<R>();
        let old = world.component_id::<R>().unwrap();
        world
            .entity_mut(old.entity())
            .insert(OnDespawnComponent::Remove);
        world.despawn(old.entity());

        assert!(!world.contains_resource::<R>());
        world.init_resource::<R>();
        assert!(world.contains_resource::<R>());
        assert_ne!(world.component_id::<R>(), Some(old));
    }
}
