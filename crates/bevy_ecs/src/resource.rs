//! Resources are unique, singleton-like data types that can be accessed from systems and stored in the [`World`](crate::world::World).

use alloc::vec::Vec;
use log::warn;

use crate::{
    component::{Component, ComponentId},
    lifecycle::HookContext,
    world::DeferredWorld,
};
#[cfg(feature = "bevy_reflect")]
use {crate::reflect::ReflectComponent, bevy_reflect::Reflect};
// The derive macro for the `Resource` trait
pub use bevy_ecs_macros::Resource;

/// A type that can be inserted into a [`World`] as a singleton.
///
/// You can access resource data in systems using the [`Res`] and [`ResMut`] system parameters
///
/// Only one resource of each type can be stored in a [`World`] at any given time.
///
/// # Examples
///
/// ```
/// # let mut world = World::default();
/// # let mut schedule = Schedule::default();
/// # use bevy_ecs::prelude::*;
/// #[derive(Resource)]
/// struct MyResource { value: u32 }
///
/// world.insert_resource(MyResource { value: 42 });
///
/// fn read_resource_system(resource: Res<MyResource>) {
///     assert_eq!(resource.value, 42);
/// }
///
/// fn write_resource_system(mut resource: ResMut<MyResource>) {
///     assert_eq!(resource.value, 42);
///     resource.value = 0;
///     assert_eq!(resource.value, 0);
/// }
/// # schedule.add_systems((read_resource_system, write_resource_system).chain());
/// # schedule.run(&mut world);
/// ```
///
/// # `!Sync` Resources
/// A `!Sync` type cannot implement `Resource`. However, it is possible to wrap a `Send` but not `Sync`
/// type in [`SyncCell`] or the currently unstable [`Exclusive`] to make it `Sync`. This forces only
/// having mutable access (`&mut T` only, never `&T`), but makes it safe to reference across multiple
/// threads.
///
/// This will fail to compile since `RefCell` is `!Sync`.
/// ```compile_fail
/// # use std::cell::RefCell;
/// # use bevy_ecs::resource::Resource;
///
/// #[derive(Resource)]
/// struct NotSync {
///    counter: RefCell<usize>,
/// }
/// ```
///
/// This will compile since the `RefCell` is wrapped with `SyncCell`.
/// ```
/// # use std::cell::RefCell;
/// # use bevy_ecs::resource::Resource;
/// use bevy_platform::cell::SyncCell;
///
/// #[derive(Resource)]
/// struct ActuallySync {
///    counter: SyncCell<RefCell<usize>>,
/// }
/// ```
///
/// [`Exclusive`]: https://doc.rust-lang.org/nightly/std/sync/struct.Exclusive.html
/// [`World`]: crate::world::World
/// [`Res`]: crate::system::Res
/// [`ResMut`]: crate::system::ResMut
/// [`SyncCell`]: bevy_platform::cell::SyncCell
#[diagnostic::on_unimplemented(
    message = "`{Self}` is not a `Resource`",
    label = "invalid `Resource`",
    note = "consider annotating `{Self}` with `#[derive(Resource)]`"
)]
pub trait Resource: Component {}

/// A marker component for the entity of a resource.
///
/// A resource `R` is stored as component `R` on the entity of its own [`ComponentId`]
/// (see [`ComponentId::entity`]). Every resource requires this marker, so the entity gains
/// it when the resource is first inserted, and keeps it when the resource is removed.
///
/// Inserting a resource on any other entity is an error: the resource and this marker are
/// removed again, and a warning is logged.
#[cfg_attr(feature = "bevy_reflect", derive(Reflect), reflect(Component, Debug))]
#[derive(Component, Debug, Default, Clone, Copy)]
#[component(on_insert)]
pub struct IsResource;

impl IsResource {
    pub(crate) fn on_insert(mut world: DeferredWorld, context: HookContext) {
        let entity = world.entity(context.entity);
        let components = world.components();
        // A resource lives on the entity of its own component id.
        if components
            .id_of(context.entity)
            .is_some_and(|id| entity.contains_id(id))
        {
            return;
        }

        let resource_ids: Vec<ComponentId> = entity
            .archetype()
            .iter_components()
            .filter(|&id| {
                id != IS_RESOURCE
                    && components
                        .get_required_components(id)
                        .is_some_and(|required| required.all.contains_key(&IS_RESOURCE))
            })
            .collect();
        for &id in &resource_ids {
            let name = components.get_name(id).expect("resource is registered");
            warn!(
                "Tried inserting the resource {name} on entity {}. \
                Resources are stored on the entity of their component id, \
                so the value on this entity is removed.",
                context.entity
            );
        }
        let mut commands = world.commands();
        let mut entity_commands = commands.entity(context.entity);
        for id in resource_ids {
            entity_commands.remove_by_id(id);
        }
        entity_commands.remove_by_id(context.component_id);
    }
}

pub use crate::component::IS_RESOURCE;

#[cfg(test)]
mod tests {
    use core::sync::atomic::{AtomicBool, Ordering::Relaxed};

    use crate::{
        change_detection::MaybeLocation,
        component::{Components, IsComponent},
        lifecycle::HookContext,
        prelude::{Allow, EntityRef, Query, SystemParamBuilder},
        ptr::OwningPtr,
        resource::{IsResource, Resource},
        system::{ParamBuilder, QueryParamBuilder, RunSystemOnce},
        world::{DeferredWorld, FilteredEntityRef, World},
    };
    use bevy_ecs_macros::Component;
    use bevy_platform::prelude::String;

    #[test]
    fn resources_live_on_their_component_entity() {
        #[derive(Default, Resource)]
        struct TestResource1;

        #[derive(Resource)]
        #[expect(dead_code, reason = "field needed for testing")]
        struct TestResource2(String);

        #[derive(Resource)]
        #[expect(dead_code, reason = "field needed for testing")]
        struct TestResource3(u8);

        let mut world = World::new();
        // Registering a component spawns its component entity, so register before counting.
        world.register_component::<TestResource1>();
        world.register_component::<TestResource2>();
        let id3 = world.register_component::<TestResource3>();
        let start = world.entities().count_spawned();

        // Inserting a resource never spawns: the value goes on the component entity.
        let id1 = world.init_resource::<TestResource1>();
        world.insert_resource(TestResource2(String::from("Foo")));
        OwningPtr::make(20_u8, |ptr| {
            // SAFETY: id was just initialized and corresponds to a resource.
            unsafe {
                world.insert_resource_by_id(id3, ptr, MaybeLocation::caller());
            }
        });
        assert_eq!(world.entities().count_spawned(), start);
        assert_eq!(world.resource_entity_by_id(id1), Some(id1.entity()));
        assert_eq!(world.resource_entity_by_id(id3), Some(id3.entity()));

        // Removing a resource keeps its entity.
        assert!(world.remove_resource_by_id(id3));
        assert_eq!(world.entities().count_spawned(), start);
        assert!(world.entities().contains_spawned(id3.entity()));
        assert!(!world.contains_resource_by_id(id3));

        world.remove_resource::<TestResource1>();
        world.init_resource::<TestResource1>();
        assert_eq!(world.resource_entity_by_id(id1), Some(id1.entity()));
        assert_eq!(world.entities().count_spawned(), start);
    }

    #[test]
    fn is_resource_presence() {
        #[derive(Default, Resource)]
        struct TestResource;

        let mut world = World::new();
        let id = world.init_resource::<TestResource>();
        assert!(world.get_resource::<TestResource>().is_some());
        assert!(world.entity(id.entity()).contains::<IsResource>());

        // Without the marker the value is not a resource.
        world.entity_mut(id.entity()).remove::<IsResource>();
        assert!(world.get_resource::<TestResource>().is_none());
        world.insert_resource(TestResource);
        assert!(world.get_resource::<TestResource>().is_some());

        // A resource on any other entity is removed again.
        let other = world.spawn(TestResource).id();
        world.flush();
        assert!(world.entity(other).get::<TestResource>().is_none());
        assert!(world.entity(other).get::<IsResource>().is_none());
        assert!(world.entity(id.entity()).get::<TestResource>().is_some());
        assert!(world.entity(id.entity()).get::<IsResource>().is_some());
    }

    #[test]
    fn derive_resource_component_features() {
        static ON_ADD_CALLED: AtomicBool = AtomicBool::new(false);

        #[derive(Resource)]
        #[component(immutable, on_add)]
        struct TestResource;
        impl TestResource {
            fn on_add(_: DeferredWorld, _: HookContext) {
                ON_ADD_CALLED.store(true, Relaxed);
            }
        }

        let mut world = World::new();
        world.insert_resource(TestResource);

        assert!(ON_ADD_CALLED.load(Relaxed));
        assert!(world.get_resource::<TestResource>().is_some());
    }

    #[test]
    fn derive_resource_require_features() {
        #[derive(Component, Default)]
        struct RequiredComponent;

        #[derive(Resource)]
        #[require(RequiredComponent)]
        struct TestResource;

        let mut world = World::new();
        world.insert_resource(TestResource);

        assert_eq!(
            world
                .query_filtered::<(&TestResource, &RequiredComponent), Allow<IsComponent>>()
                .iter(&world)
                .count(),
            1
        );
    }

    #[test]
    fn get_multiple_dynamic_resources() {
        use std::any::TypeId;

        #[derive(Resource)]
        struct ResA(u8);

        #[derive(Resource)]
        struct ResB(u8);

        let mut world = World::default();
        world.insert_resource(ResA(12));
        world.insert_resource(ResB(34));

        let system = (
            QueryParamBuilder::new(|builder| {
                builder.data::<EntityRef>();
                builder.with::<IsResource>();
                builder.with::<IsComponent>();
                builder.or(|builder| {
                    builder.with::<ResA>();
                    builder.with::<ResB>();
                });
            }),
            ParamBuilder,
        )
            .build_state(&mut world)
            .build_system(resource_system);

        fn resource_system(query: Query<FilteredEntityRef>, components: &Components) {
            let entity_a = components.get_id(TypeId::of::<ResA>()).unwrap().entity();
            let entity_b = components.get_id(TypeId::of::<ResB>()).unwrap().entity();

            let entity_ref_a: FilteredEntityRef = query.get(entity_a).unwrap();
            assert_eq!(entity_ref_a.get::<ResA>().unwrap().0, 12);

            let entity_ref_b: FilteredEntityRef = query.get(entity_b).unwrap();
            assert_eq!(entity_ref_b.get::<ResB>().unwrap().0, 34);
        }

        let _ = world.run_system_once(system);
    }
}
