use core::ptr::NonNull;

use bevy_ptr::{ConstNonNull, MovingPtr};
use smallvec::SmallVec;

use crate::{
    archetype::{
        Archetype, ArchetypeAfterBundleInsert, ArchetypeCreated, ArchetypeId, SpawnBundleStatus,
        SpawnFragmentedBundleStatus, ARCHETYPE_CREATED,
    },
    bundle::{Bundle, BundleId, BundleInfo, DynamicBundle, InsertMode},
    change_detection::{MaybeLocation, Tick},
    component::ComponentId,
    entity::{Entity, EntityAllocator, EntityLocation},
    event::GlobalTrigger,
    relationship::RelationshipHookMode,
    storage::Table,
    world::{unsafe_world_cell::UnsafeWorldCell, World},
};

// SAFETY: We have exclusive world access so our pointers can't be invalidated externally
pub(crate) struct BundleSpawner<'w> {
    /// Has complete read+write permissions
    world: UnsafeWorldCell<'w>,
    bundle_info: ConstNonNull<BundleInfo>,
    table: NonNull<Table>,
    archetype: NonNull<Archetype>,
    change_tick: Tick,
    /// For bundles with fragmenting relationships, whose archetype depends on the relationships'
    /// targets: the pair ids that `archetype` and `table` were resolved for, if any.
    pairs: Option<SmallVec<[ComponentId; 2]>>,
}

impl<'w> BundleSpawner<'w> {
    #[inline]
    pub fn new<T: Bundle>(world: &'w mut World, change_tick: Tick) -> Self {
        let bundle_id = world.register_bundle_info::<T>();

        // SAFETY: we initialized this bundle_id in `init_info`
        unsafe { Self::new_with_id(world, bundle_id, change_tick) }
    }

    /// Creates a new [`BundleSpawner`].
    ///
    /// # Safety
    /// Caller must ensure that `bundle_id` exists in `world.bundles`
    #[inline]
    pub(crate) unsafe fn new_with_id(
        world: &'w mut World,
        bundle_id: BundleId,
        change_tick: Tick,
    ) -> Self {
        // SAFETY: bundle exists per precondition
        let bundle_info = unsafe { world.bundles.get_unchecked(bundle_id) };
        if bundle_info.is_fragmenting() {
            // The archetype depends on the targets of the bundle's fragmenting relationships,
            // so it is resolved for each spawned entity.
            let archetype = &mut world.archetypes[ArchetypeId::EMPTY];
            let table = &mut world.storages.tables[archetype.table_id()];
            return Self {
                bundle_info: bundle_info.into(),
                table: table.into(),
                archetype: archetype.into(),
                change_tick,
                world: world.as_unsafe_world_cell(),
                pairs: Some(SmallVec::new()),
            };
        }
        // SAFETY: retrieved from same world in previous line
        let (new_archetype_id, is_new_created) = unsafe {
            bundle_info.insert_bundle_into_archetype(
                &mut world.archetypes,
                &mut world.storages,
                &world.components,
                &world.observers,
                ArchetypeId::EMPTY,
                change_tick,
                &[],
            )
        };

        let archetype = &mut world.archetypes[new_archetype_id];
        let table = &mut world.storages.tables[archetype.table_id()];
        let spawner = Self {
            bundle_info: bundle_info.into(),
            table: table.into(),
            archetype: archetype.into(),
            change_tick,
            world: world.as_unsafe_world_cell(),
            pairs: None,
        };
        if is_new_created {
            // SAFETY:
            // - we have exclusive ownership of the world and hold no references to command queue or component data
            // - as this goes through `DeferredWorld`, our pointers will not be invalidated
            // SAFETY:
            // - we have exclusive ownership of the world and hold no references to command queue or component data
            // - as this goes through `DeferredWorld`, our pointers will not be invalidated
            let mut world = unsafe { spawner.world.into_deferred() };
            // SAFETY: the ARCHETYPE_CREATED event_key corresponds to the ArchetypeCreated event's type
            unsafe {
                world.trigger_raw(
                    ARCHETYPE_CREATED,
                    &mut ArchetypeCreated(new_archetype_id),
                    &mut GlobalTrigger,
                    MaybeLocation::caller(),
                );
            }
        }
        spawner
    }

    #[inline]
    pub fn reserve_storage(&mut self, additional: usize) {
        if self.pairs.is_some() {
            // The archetype is not known until the entities are spawned.
            return;
        }
        // SAFETY: There are no outstanding world references
        let (archetype, table) = unsafe { (self.archetype.as_mut(), self.table.as_mut()) };
        archetype.reserve(additional);
        table.reserve(additional);
    }

    /// For bundles with fragmenting relationships, points the spawner at the archetype for
    /// `bundle`'s targets, and returns the pair ids of those targets.
    ///
    /// # Safety
    /// There must be no outstanding references to the world, and `bundle` must match this
    /// spawner's bundle type.
    unsafe fn resolve_fragmented<T: DynamicBundle>(
        &mut self,
        bundle: &T,
    ) -> SmallVec<[ComponentId; 2]> {
        // SAFETY: There are no outstanding world references. Our pointers are refreshed below.
        let world = unsafe { self.world.world_mut() };
        // SAFETY: bundle_info is valid for the lifetime of the spawner.
        let bundle_info = unsafe { self.bundle_info.as_ref() };
        let targets = bundle_info.fragment_targets(bundle);
        let pairs = bundle_info.fragment_pairs(
            &mut world.components,
            &world.archetypes[ArchetypeId::EMPTY],
            InsertMode::Replace,
            &targets,
        );
        if self.pairs.as_ref() == Some(&pairs) {
            return pairs;
        }
        // SAFETY: the world and bundle info belong together.
        let (new_archetype_id, is_new_created) = unsafe {
            bundle_info.insert_bundle_into_archetype(
                &mut world.archetypes,
                &mut world.storages,
                &world.components,
                &world.observers,
                ArchetypeId::EMPTY,
                self.change_tick,
                &pairs,
            )
        };
        let archetype = &mut world.archetypes[new_archetype_id];
        self.table = (&mut world.storages.tables[archetype.table_id()]).into();
        self.archetype = archetype.into();
        self.pairs = Some(pairs.clone());
        if is_new_created {
            // SAFETY:
            // - we have exclusive ownership of the world and hold no references to command queue or component data
            // - as this goes through `DeferredWorld`, our pointers will not be invalidated
            let mut world = unsafe { self.world.into_deferred() };
            // SAFETY: the ARCHETYPE_CREATED event_key corresponds to the ArchetypeCreated event's type
            unsafe {
                world.trigger_raw(
                    ARCHETYPE_CREATED,
                    &mut ArchetypeCreated(new_archetype_id),
                    &mut GlobalTrigger,
                    MaybeLocation::caller(),
                );
            }
        }
        pairs
    }

    /// # Safety
    /// - `entity` must be allocated (but non-existent),
    /// - `T` must match this [`BundleSpawner`]'s type
    /// - If `T::Effect: !NoBundleEffect.`, then [`apply_effect`] must  be called exactly once on `bundle`
    ///   after this function returns before returning to safe code.
    /// - The value pointed to by `bundle` must not be accessed for anything other than [`apply_effect`]
    ///   or dropped.
    ///
    /// [`apply_effect`]: crate::bundle::DynamicBundle::apply_effect
    #[inline]
    #[track_caller]
    pub unsafe fn spawn_at<T: DynamicBundle>(
        &mut self,
        entity: Entity,
        bundle: MovingPtr<'_, T>,
        caller: MaybeLocation,
    ) -> EntityLocation {
        // SAFETY: There are no outstanding world references and `T` matches the bundle type.
        let pairs = self
            .pairs
            .is_some()
            .then(|| unsafe { self.resolve_fragmented(&*bundle) });
        // SAFETY: We do not make any structural changes to the archetype graph through self.world so these pointers always remain valid
        let bundle_info = unsafe { self.bundle_info.as_ref() };
        // For bundles with fragmenting relationships, the components the entity is spawned with,
        // which has pairs in place of the relationships.
        let archetype_after_insert: Option<ConstNonNull<ArchetypeAfterBundleInsert>> =
            pairs.as_ref().map(|pairs| {
                // SAFETY: the empty archetype is valid.
                let empty = &self.world.archetypes()[ArchetypeId::EMPTY];
                empty
                    .edges()
                    .get_archetype_after_fragmented_bundle_insert_internal(bundle_info.id(), pairs)
                    .expect("the edge was cached when resolving the archetype")
                    .into()
            });
        // SAFETY: The edges of the empty archetype are not modified while spawning.
        let archetype_after_insert = archetype_after_insert.map(|ptr| unsafe { ptr.as_ref() });
        let location = {
            // SAFETY: exclusive world access; reference does not outlife this block
            let table = unsafe { self.table.as_mut() };
            // SAFETY: exclusive world access; reference does not outlife this block
            let archetype = unsafe { self.archetype.as_mut() };

            let (sparse_sets, entities) = {
                // SAFETY: has read+write perms, not used to access tables or archetypes, will be dropped after this block
                let world = unsafe { self.world.world_mut() };
                (&mut world.storages.sparse_sets, &mut world.entities)
            };
            // SAFETY: Component data will be written
            let table_row = unsafe { table.allocate(entity) };
            // SAFETY: row was just allocated & component data will be written
            let location = unsafe { archetype.allocate(entity, table_row) };
            // SAFETY:
            // - bundle component status is always added, as entity previously didn't exist per precondition
            // - `apply_effect` called if needed per precondition
            // - table_row was just allocated, bundle matches
            unsafe {
                if let Some(archetype_after_insert) = archetype_after_insert {
                    bundle_info.write_components(
                        table,
                        sparse_sets,
                        &SpawnFragmentedBundleStatus(archetype_after_insert),
                        bundle_info.required_component_constructors.iter(),
                        entity,
                        table_row,
                        self.change_tick,
                        bundle,
                        InsertMode::Replace,
                        caller,
                    );
                } else {
                    bundle_info.write_components(
                        table,
                        sparse_sets,
                        &SpawnBundleStatus,
                        bundle_info.required_component_constructors.iter(),
                        entity,
                        table_row,
                        self.change_tick,
                        bundle,
                        InsertMode::Replace,
                        caller,
                    );
                }
            }
            // SAFETY: Entity was just spawned at this location
            unsafe {
                entities.set_location(entity.index(), Some(location));
                entities.mark_spawned_or_despawned(entity.index(), caller, self.change_tick);
            }

            location
        };

        // SAFETY: We have no outstanding mutable references to world as they were dropped
        let mut deferred_world = unsafe { self.world.into_deferred() };
        // SAFETY: `DeferredWorld` cannot provide mutable access to `Archetypes`.
        let archetype = unsafe { self.archetype.as_ref() };
        // Every component is added; fragmenting relationships are added as their pairs.
        let added = archetype_after_insert.map_or(
            bundle_info.contributed_components(),
            ArchetypeAfterBundleInsert::added,
        );
        // SAFETY: All components in the bundle are guaranteed to exist in the World
        // as they must be initialized before creating the BundleInfo.
        unsafe {
            deferred_world.trigger_on_add(None, archetype, entity, added, caller);
            deferred_world.trigger_on_insert(
                None,
                archetype,
                entity,
                added,
                caller,
                RelationshipHookMode::Run,
            );
        };

        location
    }

    /// # Safety
    /// - `T` must match this [`BundleSpawner`]'s type
    /// - If `T::Effect: !NoBundleEffect.`, then [`apply_effect`] must  be called exactly once on `bundle`
    ///   after this function returns before returning to safe code.
    /// - The value pointed to by `bundle` must not be accessed for anything other than [`apply_effect`]
    ///   or dropped.
    ///
    /// [`apply_effect`]: crate::bundle::DynamicBundle::apply_effect
    #[inline]
    pub unsafe fn spawn<T: Bundle>(
        &mut self,
        bundle: MovingPtr<'_, T>,
        caller: MaybeLocation,
    ) -> Entity {
        let entity = self.allocator().alloc();
        // SAFETY: entity is allocated (but non-existent), `T` matches this BundleInfo's type
        let _ = unsafe { self.spawn_at(entity, bundle, caller) };
        entity
    }

    #[inline]
    pub(crate) fn allocator(&mut self) -> &'w mut EntityAllocator {
        // SAFETY: No outstanding references to self.world, changes to entities cannot invalidate our internal pointers
        unsafe { &mut self.world.world_mut().entity_allocator }
    }

    /// # Safety
    /// - `Self` must be dropped immediately after running this function as it may invalidate internal pointers.
    #[inline]
    pub(crate) unsafe fn flush_commands(&mut self) {
        // SAFETY:
        // - we have complete read+write access
        // - pointers on self can be invalidated, but will not be used again per precondition
        unsafe { self.world.world_mut().flush() };
    }
}
