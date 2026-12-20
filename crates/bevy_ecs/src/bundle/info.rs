use alloc::{boxed::Box, vec, vec::Vec};
use bevy_platform::{
    collections::{HashMap, HashSet},
    hash::FixedHasher,
};
use bevy_ptr::{MovingPtr, OwningPtr, Ptr};
use bevy_utils::TypeIdHashMap;
use core::{any::TypeId, ptr::NonNull};
use indexmap::{IndexMap, IndexSet};
use smallvec::SmallVec;

use crate::{
    archetype::{Archetype, BundleComponentStatus, ComponentStatus},
    bundle::{Bundle, DynamicBundle},
    change_detection::{MaybeLocation, Tick},
    component::{
        ComponentId, Components, ComponentsRegistrator, RequiredComponentConstructor, StorageType,
    },
    entity::Entity,
    relationship::Fragmentation,
    storage::{SparseSetIndex, SparseSets, Storages, Table, TableRow},
};

/// For a specific [`World`], this stores a unique value identifying a type of a registered [`Bundle`].
///
/// [`World`]: crate::world::World
#[derive(Debug, Clone, Copy, Eq, PartialEq, Hash)]
pub struct BundleId(usize);

impl BundleId {
    /// Returns the index of the associated [`Bundle`] type.
    ///
    /// Note that this is unique per-world, and should not be reused across them.
    #[inline]
    pub fn index(self) -> usize {
        self.0
    }
}

impl SparseSetIndex for BundleId {
    #[inline]
    fn sparse_set_index(&self) -> usize {
        self.index()
    }

    #[inline]
    fn get_sparse_set_index(value: usize) -> Self {
        Self(value)
    }
}

/// What to do on insertion if a component already exists.
#[derive(Clone, Copy, Eq, PartialEq)]
pub enum InsertMode {
    /// Any existing components of a matching type will be overwritten.
    Replace,
    /// Any existing components of a matching type will be left unchanged.
    Keep,
}

/// Stores metadata associated with a specific type of [`Bundle`] for a given [`World`].
///
/// [`World`]: crate::world::World
pub struct BundleInfo {
    pub(super) id: BundleId,

    /// The list of all components contributed by the bundle (including Required Components). This is in
    /// the order `[EXPLICIT_COMPONENTS][REQUIRED_COMPONENTS]`
    ///
    /// # Safety
    /// Every ID in this list must be valid within the World that owns the [`BundleInfo`],
    /// must have its storage initialized (i.e. columns created in tables, sparse set created),
    /// and the range (0..`explicit_components_len`) must be in the same order as the source bundle
    /// type writes its components in.
    pub(super) contributed_component_ids: Box<[ComponentId]>,

    /// The list of constructors for all required components indirectly contributed by this bundle.
    pub(super) required_component_constructors: Box<[RequiredComponentConstructor]>,

    /// The explicit components that are fragmenting relationships, in bundle order.
    pub(super) fragmenting: Box<[FragmentingComponent]>,
}

/// An explicit component of a bundle that is a [fragmenting](crate::relationship::Fragmentation)
/// relationship.
#[derive(Clone, Copy, Debug)]
pub(crate) struct FragmentingComponent {
    /// The index of the component among the bundle's explicit components.
    pub index: usize,
    /// The id of the relationship component.
    pub id: ComponentId,
    /// The offset of the relationship's target field in the component.
    pub entity_field_offset: usize,
    /// `true` for [`Fragmentation::Exclusive`](crate::relationship::Fragmentation::Exclusive).
    pub exclusive: bool,
}

impl BundleInfo {
    /// Create a new [`BundleInfo`].
    ///
    /// # Safety
    ///
    /// Every ID in `component_ids` must be valid within the World that owns the `BundleInfo`
    /// and must be in the same order as the source bundle type writes its components in.
    unsafe fn new(
        bundle_type_name: &'static str,
        storages: &mut Storages,
        components: &Components,
        mut component_ids: Vec<ComponentId>,
        id: BundleId,
    ) -> BundleInfo {
        let explicit_component_ids = component_ids
            .iter()
            .copied()
            .collect::<IndexSet<_, FixedHasher>>();

        // check for duplicates
        if explicit_component_ids.len() != component_ids.len() {
            // TODO: Replace with `Vec::partition_dedup` once https://github.com/rust-lang/rust/issues/54279 is stabilized
            let mut seen = <HashSet<_>>::default();
            let mut dups = Vec::new();
            for id in component_ids {
                if !seen.insert(id) {
                    dups.push(id);
                }
            }

            let names = dups
                .into_iter()
                .map(|id| {
                    // SAFETY: the caller ensures component_id is valid.
                    unsafe { components.get_info_unchecked(id).name() }
                })
                .collect::<Vec<_>>();

            panic!("Bundle {bundle_type_name} has duplicate components: {names:?}");
        }

        let mut fragmenting = Vec::new();
        for (index, &component_id) in component_ids.iter().enumerate() {
            let fragmentation = components.fragmentation(component_id);
            if fragmentation.is_fragmenting() {
                // SAFETY: the caller ensures component_id is valid.
                let info = unsafe { components.get_info_unchecked(component_id) };
                fragmenting.push(FragmentingComponent {
                    index,
                    id: component_id,
                    entity_field_offset: info
                        .maybe_relationship_accessor()
                        .entity_field_offset()
                        .expect("fragmenting relationships have an entity field"),
                    exclusive: fragmentation == Fragmentation::Exclusive,
                });
            }
        }

        let mut depth_first_components = IndexMap::<_, _, FixedHasher>::default();
        for &component_id in &component_ids {
            // SAFETY: caller has verified that all ids are valid
            let info = unsafe { components.get_info_unchecked(component_id) };

            for (&required_id, required_component) in &info.required_components().all {
                depth_first_components
                    .entry(required_id)
                    .or_insert_with(|| required_component.clone());
            }

            storages.prepare_component(component_id, info);
        }

        let required_components = depth_first_components
            .into_iter()
            .filter(|&(required_id, _)| !explicit_component_ids.contains(&required_id))
            .inspect(|&(required_id, _)| {
                assert!(
                    !components.fragmentation(required_id).is_fragmenting(),
                    "Bundle {bundle_type_name} requires the fragmenting relationship {}, but fragmenting relationships cannot be required components",
                    // SAFETY: These ids came out of the passed `components`, so they must be valid.
                    unsafe { components.get_info_unchecked(required_id).name() }
                );
                // SAFETY: These ids came out of the passed `components`, so they must be valid.
                storages.prepare_component(required_id, unsafe {
                    components.get_info_unchecked(required_id)
                });
                component_ids.push(required_id);
            })
            .map(|(_, required_component)| required_component.constructor)
            .collect::<Box<_>>();

        // SAFETY: The caller ensures that component_ids:
        // - is valid for the associated world
        // - has had its storage initialized
        // - is in the same order as the source bundle type
        BundleInfo {
            id,
            contributed_component_ids: component_ids.into(),
            required_component_constructors: required_components,
            fragmenting: fragmenting.into(),
        }
    }

    /// Returns `true` if any explicit component of this bundle is a
    /// [fragmenting](crate::relationship::Fragmentation) relationship.
    ///
    /// Inserting such a bundle requires the pair ids from [`BundleInfo::fragment_pairs`].
    #[inline]
    pub(crate) fn is_fragmenting(&self) -> bool {
        !self.fragmenting.is_empty()
    }

    /// Reads the target of each fragmenting relationship in `bundle`, in bundle order.
    ///
    /// `bundle` must be of the type this [`BundleInfo`] was created for.
    pub(crate) fn fragment_targets<T: DynamicBundle>(&self, bundle: &T) -> SmallVec<[Entity; 2]> {
        let mut targets = SmallVec::new();
        if self.fragmenting.is_empty() {
            return targets;
        }
        let mut index = 0;
        let mut fragmenting = self.fragmenting.iter().peekable();
        bundle.component_ptrs(&mut |ptr| {
            if let Some(component) = fragmenting.next_if(|component| component.index == index) {
                // SAFETY: `ptr` points to the component at `index`, which is the relationship
                // `component.id`, whose entity field lies at `entity_field_offset`.
                targets.push(unsafe { read_target(ptr, component.entity_field_offset) });
            }
            index += 1;
        });
        assert_eq!(
            targets.len(),
            self.fragmenting.len(),
            "`DynamicBundle::component_ptrs` must visit every component of the bundle"
        );
        targets
    }

    /// Reads the target of each fragmenting relationship among `components`, which must point to
    /// the explicit components of this bundle, in order.
    ///
    /// # Safety
    /// Each pointer must point to a valid value of the corresponding explicit component.
    pub(crate) unsafe fn fragment_targets_from_ptrs(
        &self,
        components: &[OwningPtr<'_>],
    ) -> SmallVec<[Entity; 2]> {
        self.fragmenting
            .iter()
            .map(|component| {
                // SAFETY: the caller ensures the pointer points to the relationship component.
                unsafe {
                    read_target(
                        components[component.index].as_ref(),
                        component.entity_field_offset,
                    )
                }
            })
            .collect()
    }

    /// Returns the pair id to insert for each fragmenting relationship of this bundle, given the
    /// relationships' `targets` (in bundle order), registering pair ids as needed.
    ///
    /// With [`InsertMode::Keep`], an exclusive relationship the entity already has keeps its
    /// current pair.
    pub(crate) fn fragment_pairs(
        &self,
        components: &mut Components,
        archetype: &Archetype,
        insert_mode: InsertMode,
        targets: &[Entity],
    ) -> SmallVec<[ComponentId; 2]> {
        debug_assert_eq!(targets.len(), self.fragmenting.len());
        self.fragmenting
            .iter()
            .zip(targets)
            .map(|(component, &target)| {
                if insert_mode == InsertMode::Keep
                    && component.exclusive
                    && let Some(&existing) = archetype.pairs_of(component.id).first()
                {
                    existing
                } else {
                    components.register_pair(component.id, target)
                }
            })
            .collect()
    }

    /// Returns a value identifying the associated [`Bundle`] type.
    #[inline]
    pub const fn id(&self) -> BundleId {
        self.id
    }

    /// Returns the length of the explicit components part of the [`contributed_components`](Self::contributed_components) list.
    #[inline]
    pub(super) fn explicit_components_len(&self) -> usize {
        self.contributed_component_ids.len() - self.required_component_constructors.len()
    }

    /// Returns the [ID](ComponentId) of each component explicitly defined in this bundle (ex: Required Components are excluded).
    ///
    /// For all components contributed by this bundle (including Required Components), see [`BundleInfo::contributed_components`]
    #[inline]
    pub fn explicit_components(&self) -> &[ComponentId] {
        &self.contributed_component_ids[0..self.explicit_components_len()]
    }

    /// Returns the [ID](ComponentId) of each Required Component needed by this bundle. This _does not include_ Required Components that are
    /// explicitly provided by the bundle.
    #[inline]
    pub fn required_components(&self) -> &[ComponentId] {
        &self.contributed_component_ids[self.explicit_components_len()..]
    }

    /// Returns the [ID](ComponentId) of each component contributed by this bundle. This includes Required Components.
    ///
    /// For only components explicitly defined in this bundle, see [`BundleInfo::explicit_components`]
    #[inline]
    pub fn contributed_components(&self) -> &[ComponentId] {
        &self.contributed_component_ids
    }

    /// Returns an iterator over the [ID](ComponentId) of each component explicitly defined in this bundle (ex: this excludes Required Components).
    /// To iterate all components contributed by this bundle (including Required Components), see [`BundleInfo::iter_contributed_components`]
    #[inline]
    pub fn iter_explicit_components(&self) -> impl Iterator<Item = ComponentId> + Clone + '_ {
        self.explicit_components().iter().copied()
    }

    /// Returns an iterator over the [ID](ComponentId) of each component contributed by this bundle. This includes Required Components.
    ///
    /// To iterate only components explicitly defined in this bundle, see [`BundleInfo::iter_explicit_components`]
    #[inline]
    pub fn iter_contributed_components(&self) -> impl Iterator<Item = ComponentId> + Clone + '_ {
        self.contributed_components().iter().copied()
    }

    /// Returns an iterator over the [ID](ComponentId) of each Required Component needed by this bundle. This _does not include_ Required Components that are
    /// explicitly provided by the bundle.
    pub fn iter_required_components(&self) -> impl Iterator<Item = ComponentId> + '_ {
        self.required_components().iter().copied()
    }

    /// This writes components from a given [`Bundle`] to the given entity.
    ///
    /// # Safety
    ///
    /// `bundle_component_status` must return the "correct" [`ComponentStatus`] for each component
    /// in the [`Bundle`], with respect to the entity's original archetype (prior to the bundle being added).
    ///
    /// For example, if the original archetype already has `ComponentA` and `T` also has `ComponentA`, the status
    /// should be `Existing`. If the original archetype does not have `ComponentA`, the status should be `Added`.
    ///
    /// When "inserting" a bundle into an existing entity, [`ArchetypeAfterBundleInsert`](crate::archetype::SpawnBundleStatus)
    /// should be used, which will report `Added` vs `Existing` status based on the current archetype's structure.
    ///
    /// When spawning a bundle, [`SpawnBundleStatus`](crate::archetype::SpawnBundleStatus) can be used instead,
    /// which removes the need to look up the [`ArchetypeAfterBundleInsert`](crate::archetype::ArchetypeAfterBundleInsert)
    /// in the archetype graph, which requires ownership of the entity's current archetype.
    ///
    /// Regardless of how this is used, if `T::Effect: !NoBundleEffect` then [`apply_effect`] must be called
    /// exactly once on `bundle` after this function is called  before returning to user-space safe code.
    /// This is currently only doable via use of [`MovingPtr::partial_move`].
    ///
    /// `table` must be the "new" table for `entity`. `table_row` must have space allocated for the
    /// `entity`, `bundle` must match this [`BundleInfo`]'s type
    ///
    /// [`apply_effect`]: crate::bundle::DynamicBundle::apply_effect
    #[inline]
    pub(super) unsafe fn write_components<'a, T: DynamicBundle, S: BundleComponentStatus>(
        &self,
        table: &mut Table,
        sparse_sets: &mut SparseSets,
        bundle_component_status: &S,
        required_components: impl Iterator<Item = &'a RequiredComponentConstructor>,
        entity: Entity,
        table_row: TableRow,
        change_tick: Tick,
        bundle: MovingPtr<'_, T>,
        insert_mode: InsertMode,
        caller: MaybeLocation,
    ) {
        // NOTE: get_components calls `write_component` on each component in "bundle order".
        // bundle_info.component_ids are also in "bundle order"
        let mut bundle_component = 0;
        let mut write_component = bind_lifetime(|storage_type, component_ptr| {
            // SAFETY: bundle_component is a valid index per unsafe bundle impl
            let component_id = *unsafe {
                self.contributed_component_ids
                    .get_unchecked(bundle_component)
            };
            // SAFETY: bundle_component is a valid index per unsafe bundle impl
            let component_id =
                unsafe { bundle_component_status.storage_id(bundle_component, component_id) };
            // SAFETY: bundle_component is a valid index per unsafe bundle impl
            let status = unsafe { bundle_component_status.get_status(bundle_component) };
            match storage_type {
                StorageType::Table => {
                    let column =
                        // SAFETY: If component_id is in self.component_ids, BundleInfo::new ensures that
                        // the target table contains the component.
                        unsafe { table.get_column_mut(component_id).unwrap_unchecked() };
                    match (status, insert_mode) {
                        // SAFETY:
                        // - table_row valid per preconditions
                        // - component_ptr valid per unsafe bundle impl
                        (ComponentStatus::Added, _) => unsafe {
                            column.initialize(table_row, component_ptr, change_tick, caller);
                        },
                        // SAFETY:
                        // - table_row valid per preconditions
                        // - component_ptr valid per unsafe bundle impl
                        // - component exists per bundle_component_status requirements
                        (ComponentStatus::Existing, InsertMode::Replace) => unsafe {
                            column.replace(table_row, component_ptr, change_tick, caller);
                        },
                        (ComponentStatus::Existing, InsertMode::Keep) => {
                            if let Some(drop_fn) = table.get_drop_for(component_id) {
                                // SAFETY: component_ptr valid per unsafe bundle impl
                                unsafe { drop_fn(component_ptr) };
                            }
                        }
                    }
                }
                StorageType::SparseSet => {
                    let sparse_set =
                        // SAFETY: If component_id is in self.component_ids, BundleInfo::new ensures that
                        // a sparse set exists for the component.
                        unsafe { sparse_sets.get_mut(component_id).unwrap_unchecked() };
                    match (status, insert_mode) {
                        // SAFETY: component_ptr valid per unsafe bundle impl
                        (ComponentStatus::Added, _) | (_, InsertMode::Replace) => unsafe {
                            sparse_set.insert(entity, component_ptr, change_tick, caller);
                        },
                        (ComponentStatus::Existing, InsertMode::Keep) => {
                            if let Some(drop_fn) = sparse_set.get_drop() {
                                // SAFETY: component_ptr valid per unsafe bundle impl
                                unsafe { drop_fn(component_ptr) };
                            }
                        }
                    }
                }
            }
            bundle_component += 1;
        });
        // Remove this once closure_lifetime_binder is stable
        fn bind_lifetime<F: FnMut(StorageType, OwningPtr<'_>)>(func: F) -> F {
            func
        }
        // SAFETY:
        // - storage type correct per precondition
        // - `apply_effect` called if required per precondition
        unsafe { T::get_components(bundle, &mut write_component) };

        for required_component in required_components {
            // SAFETY: we're in write_components
            unsafe {
                required_component.initialize(
                    table,
                    sparse_sets,
                    change_tick,
                    table_row,
                    entity,
                    caller,
                );
            }
        }
    }

    /// Internal method to initialize a required component from an [`OwningPtr`]. This should ultimately be called
    /// in the context of [`BundleInfo::write_components`], via [`RequiredComponentConstructor::initialize`].
    ///
    /// # Safety
    ///
    /// `component_ptr` must point to a required component value that matches the given `component_id`. The `storage_type` must match
    /// the type associated with `component_id`. The `entity` and `table_row` must correspond to an entity with an uninitialized
    /// component matching `component_id`.
    ///
    /// This method _should not_ be called outside of [`BundleInfo::write_components`].
    /// For more information, read the [`BundleInfo::write_components`] safety docs.
    /// This function inherits the safety requirements defined there.
    pub(crate) unsafe fn initialize_required_component(
        table: &mut Table,
        sparse_sets: &mut SparseSets,
        change_tick: Tick,
        table_row: TableRow,
        entity: Entity,
        component_id: ComponentId,
        storage_type: StorageType,
        component_ptr: OwningPtr,
        caller: MaybeLocation,
    ) {
        // SAFETY:
        // - if component_id is in required_components, `BundleInfo::new` ensured that the storage exists
        // - caller ensures row and component_ptr are valid
        unsafe {
            match storage_type {
                StorageType::Table => {
                    let column = table.get_column_mut(component_id).unwrap_unchecked();
                    column.initialize(table_row, component_ptr, change_tick, caller);
                }
                StorageType::SparseSet => {
                    let sparse_set = sparse_sets.get_mut(component_id).unwrap_unchecked();
                    sparse_set.insert(entity, component_ptr, change_tick, caller);
                }
            }
        }
    }
}

/// Reads the target [`Entity`] of a relationship component.
///
/// # Safety
/// `ptr` must point to a valid relationship component whose entity field lies at
/// `entity_field_offset`.
#[inline]
unsafe fn read_target(ptr: Ptr<'_>, entity_field_offset: usize) -> Entity {
    // SAFETY: the caller ensures the field lies within the component, is aligned and holds a
    // valid `Entity`.
    unsafe { *ptr.byte_add(entity_field_offset).deref::<Entity>() }
}

/// The type of archetype move (or lack thereof) that will result from a bundle
/// being inserted into an entity.
pub(crate) enum ArchetypeMoveType {
    /// If the entity already has all of the components that are being inserted,
    /// its archetype won't change.
    SameArchetype,
    /// If only [`sparse set`](StorageType::SparseSet) components are being added,
    /// the entity's archetype will change while keeping the same table.
    NewArchetypeSameTable { new_archetype: NonNull<Archetype> },
    /// If any [`table-stored`](StorageType::Table) components are being added,
    /// both the entity's archetype and table will change.
    NewArchetypeNewTable { new_archetype: NonNull<Archetype> },
}

/// Metadata for bundles. Stores a [`BundleInfo`] for each type of [`Bundle`] in a given world.
#[derive(Default)]
pub struct Bundles {
    bundle_infos: Vec<BundleInfo>,
    /// Cache static [`BundleId`]
    bundle_ids: TypeIdHashMap<BundleId>,
    /// Cache bundles, which contains both explicit and required components of [`Bundle`]
    contributed_bundle_ids: TypeIdHashMap<BundleId>,
    /// Cache dynamic [`BundleId`] with multiple components
    dynamic_bundle_ids: HashMap<Box<[ComponentId]>, BundleId>,
    dynamic_bundle_storages: HashMap<BundleId, Vec<StorageType>>,
    /// Cache optimized dynamic [`BundleId`] with single component
    dynamic_component_bundle_ids: HashMap<ComponentId, BundleId>,
    dynamic_component_storages: HashMap<BundleId, StorageType>,
}

impl Bundles {
    /// The total number of [`Bundle`] registered in [`Storages`].
    pub fn len(&self) -> usize {
        self.bundle_infos.len()
    }

    /// Returns true if no [`Bundle`] registered in [`Storages`].
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Iterate over [`BundleInfo`].
    pub fn iter(&self) -> impl Iterator<Item = &BundleInfo> {
        self.bundle_infos.iter()
    }

    /// Gets the metadata associated with a specific type of bundle.
    /// Returns `None` if the bundle is not registered with the world.
    #[inline]
    pub fn get(&self, bundle_id: BundleId) -> Option<&BundleInfo> {
        self.bundle_infos.get(bundle_id.index())
    }

    /// Gets the value identifying a specific type of bundle.
    /// Returns `None` if the bundle does not exist in the world,
    /// or if `type_id` does not correspond to a type of bundle.
    #[inline]
    pub fn get_id(&self, type_id: TypeId) -> Option<BundleId> {
        self.bundle_ids.get(&type_id).copied()
    }

    /// Gets the value identifying a specific type of bundle
    /// that contains both explicit and required components for a statically known type.
    ///
    /// Returns `None` if the bundle does not exist in the world,
    /// or if `type_id` does not correspond to a type of bundle.
    pub fn get_contributed_bundle_id(&self, type_id: TypeId) -> Option<BundleId> {
        self.contributed_bundle_ids.get(&type_id).copied()
    }

    /// Registers a new [`BundleInfo`] for a statically known type.
    ///
    /// Also registers all the components in the bundle.
    ///
    /// # Safety
    ///
    /// `components` and `storages` must be from the same [`World`] as `self`.
    ///
    /// [`World`]: crate::world::World
    pub(crate) unsafe fn register_info<T: Bundle>(
        &mut self,
        components: &mut ComponentsRegistrator,
        storages: &mut Storages,
    ) -> BundleId {
        let bundle_infos = &mut self.bundle_infos;
        *self.bundle_ids.entry(TypeId::of::<T>()).or_insert_with(|| {
            let component_ids = T::component_ids(components).collect::<Vec<_>>();
            let id = BundleId(bundle_infos.len());
            let bundle_info =
                // SAFETY: T::component_id ensures:
                // - its info was created
                // - appropriate storage for it has been initialized.
                // - it was created in the same order as the components in T
                unsafe { BundleInfo::new(core::any::type_name::<T>(), storages, components, component_ids, id) };
            bundle_infos.push(bundle_info);
            id
        })
    }

    /// Registers a new [`BundleInfo`], which contains both explicit and required components for a statically known type.
    ///
    /// Also registers all the components in the bundle.
    ///
    /// # Safety
    ///
    /// `components` and `storages` must be from the same [`World`] as `self`.
    ///
    /// [`World`]: crate::world::World
    pub(crate) unsafe fn register_contributed_bundle_info<T: Bundle>(
        &mut self,
        components: &mut ComponentsRegistrator,
        storages: &mut Storages,
    ) -> BundleId {
        if let Some(id) = self.contributed_bundle_ids.get(&TypeId::of::<T>()).cloned() {
            id
        } else {
            // SAFETY: as per the guarantees of this function, components and
            // storages are from the same world as self
            let explicit_bundle_id = unsafe { self.register_info::<T>(components, storages) };

            // SAFETY: reading from `explicit_bundle_id` and creating new bundle in same time. Its valid because bundle hashmap allow this
            let id = unsafe {
                let (ptr, len) = {
                    // SAFETY: `explicit_bundle_id` is valid and defined above
                    let contributed = self
                        .get_unchecked(explicit_bundle_id)
                        .contributed_components();
                    (contributed.as_ptr(), contributed.len())
                };
                // SAFETY: this is sound because the contributed_components Vec for explicit_bundle_id will not be accessed mutably as
                // part of init_dynamic_info. No mutable references will be created and the allocation will remain valid.
                self.init_dynamic_info(storages, components, core::slice::from_raw_parts(ptr, len))
            };
            self.contributed_bundle_ids.insert(TypeId::of::<T>(), id);
            id
        }
    }

    /// # Safety
    /// A [`BundleInfo`] with the given [`BundleId`] must have been initialized for this instance of `Bundles`.
    pub(crate) unsafe fn get_unchecked(&self, id: BundleId) -> &BundleInfo {
        // SAFETY: Bundle exists per precondition
        unsafe { self.bundle_infos.get_unchecked(id.0) }
    }

    /// # Safety
    /// This [`BundleId`] must have been initialized with a single [`Component`](crate::component::Component)
    /// via [`init_component_info`](Self::init_dynamic_info)
    pub(crate) unsafe fn get_storage_unchecked(&self, id: BundleId) -> StorageType {
        // SAFETY: Added in `init_component_info`
        *unsafe { self.dynamic_component_storages.get(&id).unwrap_unchecked() }
    }

    /// # Safety
    /// This [`BundleId`] must have been initialized via [`init_dynamic_info`](Self::init_dynamic_info)
    pub(crate) unsafe fn get_storages_unchecked(&mut self, id: BundleId) -> &mut Vec<StorageType> {
        // SAFETY: Added in `init_dynamic_info`
        unsafe { self.dynamic_bundle_storages.get_mut(&id).unwrap_unchecked() }
    }

    /// Initializes a new [`BundleInfo`] for a dynamic [`Bundle`].
    ///
    /// # Panics
    ///
    /// Panics if any of the provided [`ComponentId`]s do not exist in the
    /// provided [`Components`].
    pub(crate) fn init_dynamic_info(
        &mut self,
        storages: &mut Storages,
        components: &Components,
        component_ids: &[ComponentId],
    ) -> BundleId {
        // Bundles never contain pair ids, which are reused once released: a pair id stands for its
        // relationship, whose pairs are found in the entity's archetype.
        if component_ids.iter().any(|id| id.is_pair()) {
            let mut normalized = Vec::with_capacity(component_ids.len());
            for &id in component_ids {
                let id = components.relationship_of(id);
                if !normalized.contains(&id) {
                    normalized.push(id);
                }
            }
            return self.init_dynamic_info(storages, components, &normalized);
        }
        let bundle_infos = &mut self.bundle_infos;

        // Use `raw_entry_mut` to avoid cloning `component_ids` to access `Entry`
        let (_, bundle_id) = self
            .dynamic_bundle_ids
            .raw_entry_mut()
            .from_key(component_ids)
            .or_insert_with(|| {
                let (id, storages) = initialize_dynamic_bundle(
                    bundle_infos,
                    storages,
                    components,
                    Vec::from(component_ids),
                );
                // SAFETY: The ID always increases when new bundles are added, and so, the ID is unique.
                unsafe {
                    self.dynamic_bundle_storages
                        .insert_unique_unchecked(id, storages);
                }
                (component_ids.into(), id)
            });
        *bundle_id
    }

    /// Initializes a new [`BundleInfo`] for a dynamic [`Bundle`] with single component.
    ///
    /// # Panics
    ///
    /// Panics if the provided [`ComponentId`] does not exist in the provided [`Components`].
    pub(crate) fn init_component_info(
        &mut self,
        storages: &mut Storages,
        components: &Components,
        component_id: ComponentId,
    ) -> BundleId {
        // Bundles never contain pair ids. See `init_dynamic_info`.
        let component_id = components.relationship_of(component_id);
        let bundle_infos = &mut self.bundle_infos;
        let bundle_id = self
            .dynamic_component_bundle_ids
            .entry(component_id)
            .or_insert_with(|| {
                let (id, storage_type) = initialize_dynamic_bundle(
                    bundle_infos,
                    storages,
                    components,
                    vec![component_id],
                );
                self.dynamic_component_storages.insert(id, storage_type[0]);
                id
            });
        *bundle_id
    }
}

/// Asserts that all components are part of [`Components`]
/// and initializes a [`BundleInfo`].
fn initialize_dynamic_bundle(
    bundle_infos: &mut Vec<BundleInfo>,
    storages: &mut Storages,
    components: &Components,
    component_ids: Vec<ComponentId>,
) -> (BundleId, Vec<StorageType>) {
    // Assert component existence
    let storage_types = component_ids.iter().map(|&id| {
        components.get_info(id).unwrap_or_else(|| {
            panic!(
                "init_dynamic_info called with component id {id:?} which doesn't exist in this world"
            )
        }).storage_type()
    }).collect();

    let id = BundleId(bundle_infos.len());
    let bundle_info =
        // SAFETY: `component_ids` are valid as they were just checked
        unsafe { BundleInfo::new("<dynamic bundle>", storages, components, component_ids, id) };
    bundle_infos.push(bundle_info);

    (id, storage_types)
}
