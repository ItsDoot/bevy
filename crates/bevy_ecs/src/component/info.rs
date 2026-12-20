use alloc::{borrow::Cow, vec::Vec};
use bevy_platform::{hash::FixedHasher, sync::PoisonError};
use bevy_ptr::OwningPtr;
#[cfg(feature = "bevy_reflect")]
use bevy_reflect::Reflect;
use bevy_utils::{prelude::DebugName, TypeIdHashMap};
use core::{
    alloc::Layout,
    any::{Any, TypeId},
    fmt::Debug,
    mem::needs_drop,
};
use indexmap::IndexSet;

use crate::{
    archetype::ArchetypeFlags,
    component::{
        Component, ComponentCloneBehavior, ComponentMutability, QueuedComponents,
        RequiredComponents, StorageType,
    },
    entity::{Entity, EntityHashMap},
    lifecycle::ComponentHooks,
    relationship::{
        Fragmentation, MaybeRelationshipAccessor, RelationshipAccessor,
        RelationshipAccessorInitializer,
    },
    storage::{SparseSetIndex, SPARSE_OVERFLOW_THRESHOLD},
};
use bevy_platform::collections::HashMap;

/// Stores metadata for a type of component or resource stored in a specific [`World`](crate::world::World).
#[derive(Debug, Clone)]
pub struct ComponentInfo {
    pub(super) descriptor: ComponentDescriptor,
    pub(super) hooks: ComponentHooks,
    pub(super) required_components: RequiredComponents,
    /// The set of components that require this components.
    /// Invariant: components in this set always appear after the components that they require.
    pub(super) required_by: IndexSet<ComponentId, FixedHasher>,
}

impl ComponentInfo {
    /// Returns the name of the current component.
    #[inline]
    pub fn name(&self) -> DebugName {
        self.descriptor.name.clone()
    }

    /// Returns `true` if the current component is mutable.
    #[inline]
    pub fn mutable(&self) -> bool {
        self.descriptor.mutable
    }

    /// Returns `true` if this component tracks a summary tick.
    ///
    /// Summary ticks are only supported for table components.
    #[inline]
    pub fn summary_tick(&self) -> bool {
        self.descriptor.summary_tick
    }

    /// Returns [`ComponentCloneBehavior`] of the current component.
    #[inline]
    pub fn clone_behavior(&self) -> &ComponentCloneBehavior {
        &self.descriptor.clone_behavior
    }

    /// Returns the [`TypeId`] of the underlying component type.
    /// Returns `None` if the component does not correspond to a Rust type.
    #[inline]
    pub fn type_id(&self) -> Option<TypeId> {
        self.descriptor.type_id
    }

    /// Returns the layout used to store values of this component in memory.
    #[inline]
    pub fn layout(&self) -> Layout {
        self.descriptor.layout
    }

    /// Get the function which should be called to clean up values of
    /// the underlying component type. This maps to the
    /// [`Drop`] implementation for 'normal' Rust components
    ///
    /// Returns `None` if values of the underlying component type don't
    /// need to be dropped, e.g. as reported by [`needs_drop`].
    #[inline]
    pub fn drop(&self) -> Option<unsafe fn(OwningPtr<'_>)> {
        self.descriptor.drop
    }

    /// Returns a value indicating the storage strategy for the current component.
    #[inline]
    pub fn storage_type(&self) -> StorageType {
        self.descriptor.storage_type
    }

    /// Returns `true` if the underlying component type can be freely shared between threads.
    /// If this returns `false`, then extra care must be taken to ensure that components
    /// are not accessed from the wrong thread.
    #[inline]
    pub fn is_send_and_sync(&self) -> bool {
        self.descriptor.is_send_and_sync
    }

    /// Create a new [`ComponentInfo`].
    pub(crate) fn new(descriptor: ComponentDescriptor) -> Self {
        ComponentInfo {
            descriptor,
            hooks: Default::default(),
            required_components: Default::default(),
            required_by: Default::default(),
        }
    }

    /// Update the given flags to include any [`ComponentHook`](crate::component::ComponentHook) registered to self
    #[inline]
    pub(crate) fn update_archetype_flags(&self, flags: &mut ArchetypeFlags) {
        if self.hooks().on_add.is_some() {
            flags.insert(ArchetypeFlags::ON_ADD_HOOK);
        }
        if self.hooks().on_insert.is_some() {
            flags.insert(ArchetypeFlags::ON_INSERT_HOOK);
        }
        if self.hooks().on_discard.is_some() {
            flags.insert(ArchetypeFlags::ON_DISCARD_HOOK);
        }
        if self.hooks().on_remove.is_some() {
            flags.insert(ArchetypeFlags::ON_REMOVE_HOOK);
        }
        if self.hooks().on_despawn.is_some() {
            flags.insert(ArchetypeFlags::ON_DESPAWN_HOOK);
        }
    }

    /// Provides a reference to the collection of hooks associated with this [`Component`]
    pub fn hooks(&self) -> &ComponentHooks {
        &self.hooks
    }

    /// Retrieves the [`RequiredComponents`] collection, which contains all required components (and their constructors)
    /// needed by this component. This includes _recursive_ required components.
    pub fn required_components(&self) -> &RequiredComponents {
        &self.required_components
    }

    /// Returns [`RelationshipAccessor`] for this component if it is a [`Relationship`](crate::relationship::Relationship) or [`RelationshipTarget`](crate::relationship::RelationshipTarget).
    /// This will also return `None` if the relationship isn't fully initialized yet, which requires both components to be registered and won't work for components queued for registration.
    pub fn relationship_accessor(&self) -> Option<&RelationshipAccessor> {
        self.descriptor.relationship_accessor.accessor()
    }

    /// Returns the relationship accessor of this component in its initialized or uninitialized state.
    pub(crate) fn maybe_relationship_accessor(&self) -> &MaybeRelationshipAccessor {
        &self.descriptor.relationship_accessor
    }
}

/// A value which uniquely identifies the type of a [`Component`] or [`Resource`](crate::resource::Resource) within a
/// [`World`](crate::world::World).
///
/// Each time a new `Component` type is registered within a `World` using
/// e.g. [`World::register_component`](crate::world::World::register_component) or
/// [`World::register_component_with_descriptor`](crate::world::World::register_component_with_descriptor)
/// or a Resource with e.g. [`World::init_resource`](crate::world::World::init_resource),
/// a corresponding `ComponentId` is created to track it.
///
/// While the distinction between `ComponentId` and [`TypeId`] may seem superficial, breaking them
/// into two separate but related concepts allows components to exist outside of Rust's type system.
/// Each Rust type registered as a `Component` will have a corresponding `ComponentId`, but additional
/// `ComponentId`s may exist in a `World` to track components which cannot be
/// represented as Rust types for scripting or other advanced use-cases.
///
/// A `ComponentId` is tightly coupled to its parent `World`. Attempting to use a `ComponentId` from
/// one `World` to access the metadata of a `Component` in a different `World` is undefined behavior
/// and must not be attempted.
///
/// Given a type `T` which implements [`Component`] (including [`Resource`](crate::resource::Resource)), the `ComponentId` for `T` can be retrieved
/// from a `World` using [`World::component_id()`](crate::world::World::component_id) or via [`Components::component_id()`].
#[derive(Debug, Copy, Clone, Hash, Ord, PartialOrd, Eq, PartialEq)]
#[cfg_attr(
    feature = "bevy_reflect",
    derive(Reflect),
    reflect(Debug, Hash, PartialEq, Clone)
)]
pub struct ComponentId(usize);

impl ComponentId {
    /// Creates a new [`ComponentId`].
    ///
    /// The `index` is a unique value associated with each type of component in a given world.
    /// Usually, this value is taken from a counter incremented for each type of component registered with the world.
    #[inline]
    pub const fn new(index: usize) -> ComponentId {
        ComponentId(index)
    }

    /// Returns the index of the current component.
    #[inline]
    pub fn index(self) -> usize {
        self.0
    }

    /// The bit set in the index of every pair id.
    const PAIR_FLAG: usize = SPARSE_OVERFLOW_THRESHOLD;

    /// Returns `true` if this id identifies a (relationship, target) pair of a
    /// [fragmenting](crate::relationship::Fragmentation) relationship, rather than a component type.
    ///
    /// Pair ids are created when an entity first relates to a target through a fragmenting
    /// relationship, and are released (and later reused) once the target is despawned and no
    /// entity relates to it anymore. A pair id shares the [`ComponentInfo`] of its relationship,
    /// and appears in the components of archetypes and tables in place of the relationship's own id.
    /// Use [`Components::get_pair`] to find its relationship and target.
    #[inline]
    pub const fn is_pair(self) -> bool {
        self.0 & Self::PAIR_FLAG != 0
    }

    #[inline]
    const fn from_pair_slot(slot: usize) -> Self {
        ComponentId(slot | Self::PAIR_FLAG)
    }

    #[inline]
    const fn pair_slot(self) -> usize {
        self.0 & !Self::PAIR_FLAG
    }
}

impl SparseSetIndex for ComponentId {
    #[inline]
    fn sparse_set_index(&self) -> usize {
        self.index()
    }

    #[inline]
    fn get_sparse_set_index(value: usize) -> Self {
        Self(value)
    }
}

/// A value describing a component or resource, which may or may not correspond to a Rust type.
#[derive(Clone)]
pub struct ComponentDescriptor {
    name: DebugName,
    // SAFETY: This must remain private. It must match the statically known StorageType of the
    // associated rust component type if one exists.
    storage_type: StorageType,
    // SAFETY: This must remain private. It must only be set to "true" if this component is
    // actually Send + Sync
    is_send_and_sync: bool,
    type_id: Option<TypeId>,
    // SAFETY: This must always have `size()` that is a multiple of `align()`.
    // `BlobArray` relies on that to calculate byte offsets as a multiple of `size()`.
    layout: Layout,
    // SAFETY: this function must be safe to call with pointers pointing to items of the type
    // this descriptor describes.
    // None if the underlying type doesn't need to be dropped
    drop: Option<for<'a> unsafe fn(OwningPtr<'a>)>,
    mutable: bool,
    summary_tick: bool,
    clone_behavior: ComponentCloneBehavior,
    relationship_accessor: MaybeRelationshipAccessor,
}

// We need to ignore the `drop` field in our `Debug` impl
impl Debug for ComponentDescriptor {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("ComponentDescriptor")
            .field("name", &self.name)
            .field("storage_type", &self.storage_type)
            .field("is_send_and_sync", &self.is_send_and_sync)
            .field("type_id", &self.type_id)
            .field("layout", &self.layout)
            .field("mutable", &self.mutable)
            .field("summary_tick", &self.summary_tick)
            .field("clone_behavior", &self.clone_behavior)
            .field("relationship_accessor", &self.relationship_accessor)
            .finish()
    }
}

impl ComponentDescriptor {
    /// # Safety
    ///
    /// `x` must point to a valid value of type `T`.
    unsafe fn drop_ptr<T>(x: OwningPtr<'_>) {
        // SAFETY: Contract is required to be upheld by the caller.
        unsafe {
            x.drop_as::<T>();
        }
    }

    /// Create a new `ComponentDescriptor` for the type `T`.
    pub fn new<T: Component>() -> Self {
        let summary_tick = T::HAS_SUMMARY_TICK;
        assert!(
            !summary_tick || matches!(T::STORAGE_TYPE, StorageType::Table),
            "Summary ticks are only supported for table components"
        );

        let relationship_accessor = T::relationship_accessor().map(|v| v.initializer);
        if let Some(accessor) = &relationship_accessor {
            debug_assert_relationship_field(Layout::new::<T>(), accessor);
            assert_valid_fragmentation(
                core::any::type_name::<T>(),
                T::STORAGE_TYPE,
                T::Mutability::MUTABLE,
                accessor,
            );
        }

        Self {
            name: DebugName::type_name::<T>(),
            storage_type: T::STORAGE_TYPE,
            is_send_and_sync: true,
            type_id: Some(TypeId::of::<T>()),
            // `T` is a rust type, so the layout will have `size()` as a multiple of `align()`
            layout: Layout::new::<T>(),
            drop: needs_drop::<T>().then_some(Self::drop_ptr::<T> as _),
            mutable: T::Mutability::MUTABLE,
            summary_tick,
            clone_behavior: T::clone_behavior(),
            relationship_accessor: relationship_accessor.into(),
        }
    }

    /// Create a new `ComponentDescriptor`.
    ///
    /// # Panics
    ///
    /// Panics if `layout` does not have a `size()` that is a multiple of its `alignment()`.
    ///
    /// # Safety
    /// - the `drop` fn must be usable on a pointer with a value of the layout `layout`
    /// - the component type must be safe to access from any thread (Send + Sync in rust terms)
    /// - `relationship_accessor` must be valid for this component type if not `None`:
    ///   - for [`RelationshipAccessorInitializer::Relationship`], `entity_field_offset` plus the
    ///     size of [`Entity`] must not exceed `layout.size()`, both
    ///     `entity_field_offset` and `layout.align()` must be multiples of the alignment of
    ///     [`Entity`], and every value of this component must hold a valid
    ///     [`Entity`] at that offset
    ///   - for [`RelationshipAccessorInitializer::RelationshipTarget`], `iter` must be safe to call
    ///     with a pointer to any value of this component
    pub unsafe fn new_with_layout(
        name: impl Into<Cow<'static, str>>,
        storage_type: StorageType,
        layout: Layout,
        drop: Option<for<'a> unsafe fn(OwningPtr<'a>)>,
        mutable: bool,
        summary_tick: bool,
        clone_behavior: ComponentCloneBehavior,
        relationship_accessor: Option<RelationshipAccessorInitializer>,
    ) -> Self {
        assert_eq!(
            layout.pad_to_align(),
            layout,
            "Layout size must be a multiple of its alignment.  Consider calling `pad_to_align()`."
        );
        assert!(
            !summary_tick || matches!(storage_type, StorageType::Table),
            "Summary ticks are only supported for table components"
        );
        let name: Cow<'static, str> = name.into();
        if let Some(accessor) = &relationship_accessor {
            debug_assert_relationship_field(layout, accessor);
            assert_valid_fragmentation(&name, storage_type, mutable, accessor);
        }

        Self {
            name: name.into(),
            storage_type,
            is_send_and_sync: true,
            type_id: None,
            layout,
            drop,
            mutable,
            summary_tick,
            clone_behavior,
            relationship_accessor: relationship_accessor.into(),
        }
    }

    pub(super) fn new_non_send<T: Any>(storage_type: StorageType) -> Self {
        Self {
            name: DebugName::type_name::<T>(),
            storage_type,
            is_send_and_sync: false,
            type_id: Some(TypeId::of::<T>()),
            // `T` is a rust type, so the layout will have `size()` as a multiple of `align()`
            layout: Layout::new::<T>(),
            drop: needs_drop::<T>().then_some(Self::drop_ptr::<T> as _),
            mutable: true,
            summary_tick: false,
            clone_behavior: ComponentCloneBehavior::Default,
            relationship_accessor: None.into(),
        }
    }

    /// Returns a value indicating the storage strategy for the current component.
    #[inline]
    pub fn storage_type(&self) -> StorageType {
        self.storage_type
    }

    /// Returns the [`TypeId`] of the underlying component type.
    /// Returns `None` if the component does not correspond to a Rust type.
    #[inline]
    pub fn type_id(&self) -> Option<TypeId> {
        self.type_id
    }

    /// Returns the name of the current component.
    #[inline]
    pub fn name(&self) -> DebugName {
        self.name.clone()
    }

    /// Returns whether this component is mutable.
    #[inline]
    pub fn mutable(&self) -> bool {
        self.mutable
    }

    /// Returns whether this component tracks a summary tick.
    ///
    /// Summary ticks are only supported for table components.
    #[inline]
    pub fn summary_tick(&self) -> bool {
        self.summary_tick
    }

    fn initialize(&mut self, id: ComponentId, components: &mut Components) {
        self.relationship_accessor.initialize(id, components);
    }
}

fn assert_valid_fragmentation(
    name: &str,
    storage_type: StorageType,
    mutable: bool,
    accessor: &RelationshipAccessorInitializer,
) {
    if let RelationshipAccessorInitializer::Relationship { fragmentation, .. } = accessor
        && fragmentation.is_fragmenting()
    {
        assert!(
            storage_type == StorageType::Table,
            "Fragmenting relationship {name} must use table storage"
        );
        assert!(
            !mutable,
            "Fragmenting relationship {name} must be immutable"
        );
    }
}

fn debug_assert_relationship_field(layout: Layout, accessor: &RelationshipAccessorInitializer) {
    if let RelationshipAccessorInitializer::Relationship {
        entity_field_offset,
        ..
    } = *accessor
    {
        debug_assert!(
            entity_field_offset
                .checked_add(size_of::<Entity>())
                .is_some_and(|end| end <= layout.size()),
            "Relationship entity field must lie within the component's layout"
        );
        debug_assert!(
            entity_field_offset.is_multiple_of(align_of::<Entity>())
                && layout.align() >= align_of::<Entity>(),
            "Relationship entity field must be aligned for `Entity`"
        );
    }
}

/// Stores metadata associated with each kind of [`Component`] in a given [`World`](crate::world::World).
#[derive(Debug, Default)]
pub struct Components {
    pub(super) components: Vec<Option<ComponentInfo>>,
    pub(super) indices: TypeIdHashMap<ComponentId>,
    // This is kept internal and local to verify that no deadlocks can occur.
    pub(super) queued: bevy_platform::sync::RwLock<QueuedComponents>,
    /// Registered pair ids, indexed by [`ComponentId::pair_slot`].
    pairs: Vec<Option<PairInfo>>,
    /// Slots in `pairs` that are free to reuse.
    free_pair_slots: Vec<usize>,
    /// The pair id of each registered (relationship, target) pair.
    pair_ids: HashMap<(ComponentId, Entity), ComponentId>,
    /// The pair ids of each target.
    pairs_by_target: EntityHashMap<Vec<ComponentId>>,
    /// Pairs that may need to be released: new pairs, whose target may not exist, and pairs whose
    /// target was despawned. See [`World::flush`](crate::world::World::flush).
    unchecked_pairs: Vec<ComponentId>,
}

/// A registered (relationship, target) pair.
#[derive(Debug)]
struct PairInfo {
    /// A copy of the relationship's info, with the pair's id.
    info: ComponentInfo,
    relationship: ComponentId,
    target: Entity,
}

impl Components {
    /// This registers any descriptor, component or resource.
    ///
    /// # Safety
    ///
    /// The id must have never been registered before. This must be a fresh registration.
    #[inline]
    pub(super) unsafe fn register_component_inner(
        &mut self,
        id: ComponentId,
        mut descriptor: ComponentDescriptor,
    ) {
        descriptor.initialize(id, self);
        let info = ComponentInfo::new(descriptor);
        let least_len = id.0 + 1;
        if self.components.len() < least_len {
            self.components.resize_with(least_len, || None);
        }
        // SAFETY: We just extended the vec to make this index valid.
        let slot = unsafe { self.components.get_mut(id.0).unwrap_unchecked() };
        // Caller ensures id is unique
        debug_assert!(slot.is_none());
        *slot = Some(info);
    }

    /// Returns the number of components registered or queued with this instance.
    #[inline]
    pub fn len(&self) -> usize {
        self.num_queued() + self.num_registered()
    }

    /// Returns `true` if there are no components registered or queued with this instance. Otherwise, this returns `false`.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Returns the number of components registered with this instance.
    #[inline]
    pub fn num_queued(&self) -> usize {
        let queued = self.queued.read().unwrap_or_else(PoisonError::into_inner);
        queued.components.len() + queued.dynamic_registrations.len()
    }

    /// Returns `true` if there are any components registered with this instance. Otherwise, this returns `false`.
    #[inline]
    pub fn any_queued(&self) -> bool {
        self.num_queued() > 0
    }

    /// A faster version of [`Self::num_queued`].
    #[inline]
    pub fn num_queued_mut(&mut self) -> usize {
        let queued = self
            .queued
            .get_mut()
            .unwrap_or_else(PoisonError::into_inner);
        queued.components.len() + queued.dynamic_registrations.len()
    }

    /// A faster version of [`Self::any_queued`].
    #[inline]
    pub fn any_queued_mut(&mut self) -> bool {
        self.num_queued_mut() > 0
    }

    /// Returns the number of components registered with this instance.
    #[inline]
    pub fn num_registered(&self) -> usize {
        self.components.len()
    }

    /// Returns `true` if there are any components registered with this instance. Otherwise, this returns `false`.
    #[inline]
    pub fn any_registered(&self) -> bool {
        self.num_registered() > 0
    }

    /// Gets the metadata associated with the given component, if it is registered.
    /// This will return `None` if the id is not registered or is queued.
    ///
    /// This will return an incorrect result if `id` did not come from the same world as `self`. It may return `None` or a garbage value.
    #[inline]
    pub fn get_info(&self, id: ComponentId) -> Option<&ComponentInfo> {
        if id.is_pair() {
            return self.get_pair_info(id).map(|pair| &pair.info);
        }
        self.components.get(id.0).and_then(|info| info.as_ref())
    }

    #[inline]
    fn get_pair_info(&self, id: ComponentId) -> Option<&PairInfo> {
        self.pairs.get(id.pair_slot()).and_then(Option::as_ref)
    }

    /// Gets the [`ComponentDescriptor`] of the component with this [`ComponentId`] if it is present.
    /// This will return `None` only if the id is neither registered nor queued to be registered.
    ///
    /// Currently, the [`Cow`] will be [`Cow::Owned`] if and only if the component is queued. It will be [`Cow::Borrowed`] otherwise.
    ///
    /// This will return an incorrect result if `id` did not come from the same world as `self`. It may return `None` or a garbage value.
    #[inline]
    pub fn get_descriptor<'a>(&'a self, id: ComponentId) -> Option<Cow<'a, ComponentDescriptor>> {
        if id.is_pair() {
            return self
                .get_pair_info(id)
                .map(|pair| Cow::Borrowed(&pair.info.descriptor));
        }
        self.components
            .get(id.0)
            .and_then(|info| info.as_ref().map(|info| Cow::Borrowed(&info.descriptor)))
            .or_else(|| {
                let queued = self.queued.read().unwrap_or_else(PoisonError::into_inner);
                // first check components, then resources, then dynamic
                queued
                    .components
                    .values()
                    .chain(queued.dynamic_registrations.iter())
                    .find(|queued| queued.id == id)
                    .map(|queued| Cow::Owned(queued.descriptor.clone()))
            })
    }

    /// Gets the name of the component with this [`ComponentId`] if it is present.
    /// This will return `None` only if the id is neither registered nor queued to be registered.
    ///
    /// This will return an incorrect result if `id` did not come from the same world as `self`. It may return `None` or a garbage value.
    #[inline]
    pub fn get_name<'a>(&'a self, id: ComponentId) -> Option<DebugName> {
        if id.is_pair() {
            return self.get_pair_info(id).map(|pair| pair.info.name());
        }
        self.components
            .get(id.0)
            .and_then(|info| info.as_ref().map(|info| info.descriptor.name()))
            .or_else(|| {
                let queued = self.queued.read().unwrap_or_else(PoisonError::into_inner);
                // first check components, then resources, then dynamic
                queued
                    .components
                    .values()
                    .chain(queued.dynamic_registrations.iter())
                    .find(|queued| queued.id == id)
                    .map(|queued| queued.descriptor.name.clone())
            })
    }

    /// Gets the metadata associated with the given component.
    /// # Safety
    ///
    /// `id` must be a valid and fully registered [`ComponentId`].
    #[inline]
    pub unsafe fn get_info_unchecked(&self, id: ComponentId) -> &ComponentInfo {
        if id.is_pair() {
            // SAFETY: The caller ensures `id` is valid.
            return unsafe {
                &self
                    .pairs
                    .get(id.pair_slot())
                    .unwrap_unchecked()
                    .as_ref()
                    .unwrap_unchecked()
                    .info
            };
        }
        // SAFETY: The caller ensures `id` is valid.
        unsafe {
            self.components
                .get(id.0)
                .unwrap_unchecked()
                .as_ref()
                .unwrap_unchecked()
        }
    }

    #[inline]
    pub(crate) fn get_hooks_mut(&mut self, id: ComponentId) -> Option<&mut ComponentHooks> {
        // Pairs copy their relationship's hooks when they are created, so the hooks of a
        // relationship with pairs cannot change.
        if id.is_pair() || self.pairs_of(id).next().is_some() {
            return None;
        }
        self.components
            .get_mut(id.0)
            .and_then(|info| info.as_mut().map(|info| &mut info.hooks))
    }

    #[inline]
    pub(crate) fn get_required_components(&self, id: ComponentId) -> Option<&RequiredComponents> {
        self.components
            .get(id.0)
            .and_then(|info| info.as_ref().map(|info| &info.required_components))
    }

    #[inline]
    pub(crate) fn get_required_components_mut(
        &mut self,
        id: ComponentId,
    ) -> Option<&mut RequiredComponents> {
        self.components
            .get_mut(id.0)
            .and_then(|info| info.as_mut().map(|info| &mut info.required_components))
    }

    #[inline]
    pub(crate) fn get_required_by(
        &self,
        id: ComponentId,
    ) -> Option<&IndexSet<ComponentId, FixedHasher>> {
        self.components
            .get(id.0)
            .and_then(|info| info.as_ref().map(|info| &info.required_by))
    }

    #[inline]
    pub(crate) fn get_required_by_mut(
        &mut self,
        id: ComponentId,
    ) -> Option<&mut IndexSet<ComponentId, FixedHasher>> {
        self.components
            .get_mut(id.0)
            .and_then(|info| info.as_mut().map(|info| &mut info.required_by))
    }

    /// Returns true if the [`ComponentId`] is fully registered and valid.
    /// Ids may be invalid if they are still queued to be registered.
    /// Those ids are still correct, but they are not usable in every context yet.
    #[inline]
    pub fn is_id_valid(&self, id: ComponentId) -> bool {
        if id.is_pair() {
            return self.get_pair_info(id).is_some();
        }
        self.components.get(id.0).is_some_and(Option::is_some)
    }

    /// Type-erased equivalent of [`Components::valid_component_id()`].
    #[inline]
    pub fn get_valid_id(&self, type_id: TypeId) -> Option<ComponentId> {
        self.indices.get(&type_id).copied()
    }

    /// Returns the [`ComponentId`] of the given [`Component`] type `T` if it is fully registered.
    /// If you want to include queued registration, see [`Components::component_id()`].
    ///
    /// ```
    /// use bevy_ecs::prelude::*;
    ///
    /// let mut world = World::new();
    ///
    /// #[derive(Component)]
    /// struct ComponentA;
    ///
    /// let component_a_id = world.register_component::<ComponentA>();
    ///
    /// assert_eq!(component_a_id, world.components().valid_component_id::<ComponentA>().unwrap())
    /// ```
    ///
    /// # See also
    ///
    /// * [`Components::get_valid_id()`]
    /// * [`World::component_id()`](crate::world::World::component_id)
    #[inline]
    pub fn valid_component_id<T: Component>(&self) -> Option<ComponentId> {
        self.get_valid_id(TypeId::of::<T>())
    }

    /// Type-erased equivalent of [`Components::component_id()`].
    #[inline]
    pub fn get_id(&self, type_id: TypeId) -> Option<ComponentId> {
        self.indices.get(&type_id).copied().or_else(|| {
            self.queued
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .components
                .get(&type_id)
                .map(|queued| queued.id)
        })
    }

    /// Returns the [`ComponentId`] of the given [`Component`] type `T`.
    ///
    /// The returned `ComponentId` is specific to the `Components` instance
    /// it was retrieved from and should not be used with another `Components`
    /// instance.
    ///
    /// Returns [`None`] if the `Component` type has not yet been initialized using
    /// [`ComponentsRegistrator::register_component()`](super::ComponentsRegistrator::register_component) or
    /// [`ComponentsQueuedRegistrator::queue_register_component()`](super::ComponentsQueuedRegistrator::queue_register_component).
    ///
    /// ```
    /// use bevy_ecs::prelude::*;
    ///
    /// let mut world = World::new();
    ///
    /// #[derive(Component)]
    /// struct ComponentA;
    ///
    /// let component_a_id = world.register_component::<ComponentA>();
    ///
    /// assert_eq!(component_a_id, world.components().component_id::<ComponentA>().unwrap())
    /// ```
    ///
    /// # See also
    ///
    /// * [`ComponentIdFor`](super::ComponentIdFor)
    /// * [`Components::get_id()`]
    /// * [`World::component_id()`](crate::world::World::component_id)
    #[inline]
    pub fn component_id<T: Component>(&self) -> Option<ComponentId> {
        self.get_id(TypeId::of::<T>())
    }

    /// # Safety
    ///
    /// The [`ComponentDescriptor`] must match the [`TypeId`].
    /// The [`ComponentId`] must be unique.
    /// The [`TypeId`] and [`ComponentId`] must not be registered or queued.
    #[inline]
    pub(super) unsafe fn register_non_send_unchecked(
        &mut self,
        type_id: TypeId,
        component_id: ComponentId,
        descriptor: ComponentDescriptor,
    ) {
        // SAFETY: ensured by caller
        unsafe {
            self.register_component_inner(component_id, descriptor);
        }
        let prev = self.indices.insert(type_id, component_id);
        debug_assert!(prev.is_none());
    }

    /// Gets an iterator over all components fully registered with this instance.
    pub fn iter_registered(&self) -> impl Iterator<Item = (ComponentId, &ComponentInfo)> + '_ {
        self.components
            .iter()
            .enumerate()
            .filter_map(|(index, info)| info.as_ref().map(|info| (ComponentId::new(index), info)))
    }

    pub(crate) fn get_relationship_accessor_mut(
        &mut self,
        component_id: ComponentId,
    ) -> Option<&mut MaybeRelationshipAccessor> {
        if component_id.is_pair() {
            return None;
        }
        self.components
            .get_mut(component_id.index())
            .and_then(|info| {
                info.as_mut()
                    .map(|info| &mut info.descriptor.relationship_accessor)
            })
    }

    /// Returns the [`Fragmentation`] of a component: whether it is a fragmenting
    /// [`Relationship`](crate::relationship::Relationship). Returns
    /// [`Fragmentation::NonFragmenting`] for components that are not relationships, for pair ids,
    /// and for ids that are not registered.
    #[inline]
    pub fn fragmentation(&self, id: ComponentId) -> Fragmentation {
        if id.is_pair() {
            return Fragmentation::NonFragmenting;
        }
        self.components
            .get(id.0)
            .and_then(Option::as_ref)
            .map_or(Fragmentation::NonFragmenting, |info| {
                info.descriptor.relationship_accessor.fragmentation()
            })
    }

    /// Returns the relationship and target of a pair id, or `None` if `id` is not a registered
    /// pair id.
    ///
    /// See [`ComponentId::is_pair`].
    #[inline]
    pub fn get_pair(&self, id: ComponentId) -> Option<(ComponentId, Entity)> {
        if !id.is_pair() {
            return None;
        }
        self.get_pair_info(id)
            .map(|pair| (pair.relationship, pair.target))
    }

    /// Returns the relationship of a pair id, or `id` itself if it is not a pair id.
    #[inline]
    pub fn relationship_of(&self, id: ComponentId) -> ComponentId {
        self.get_pair(id)
            .map_or(id, |(relationship, _)| relationship)
    }

    /// Returns the pair id of `relationship` and `target`, or `None` if no entity has related to
    /// `target` through `relationship` since `target` was last cleaned up.
    #[inline]
    pub fn get_pair_id(&self, relationship: ComponentId, target: Entity) -> Option<ComponentId> {
        self.pair_ids.get(&(relationship, target)).copied()
    }

    /// Returns the pair ids that have `target` as their target.
    #[inline]
    pub fn pairs_with_target(&self, target: Entity) -> &[ComponentId] {
        self.pairs_by_target.get(&target).map_or(&[], Vec::as_slice)
    }

    /// Returns the registered pair ids of `relationship`.
    ///
    /// This visits every registered pair.
    pub fn pairs_of(&self, relationship: ComponentId) -> impl Iterator<Item = ComponentId> + '_ {
        self.pairs
            .iter()
            .enumerate()
            .filter_map(move |(slot, pair)| {
                pair.as_ref()
                    .filter(|pair| pair.relationship == relationship)
                    .map(|_| ComponentId::from_pair_slot(slot))
            })
    }

    /// Returns the number of registered pair ids.
    #[inline]
    pub fn pair_count(&self) -> usize {
        self.pair_ids.len()
    }

    /// Returns the pair id of `relationship` and `target`, registering it if needed.
    ///
    /// # Panics
    /// Panics if `relationship` is not a registered fragmenting relationship.
    pub(crate) fn register_pair(
        &mut self,
        relationship: ComponentId,
        target: Entity,
    ) -> ComponentId {
        if let Some(&id) = self.pair_ids.get(&(relationship, target)) {
            return id;
        }
        let info = self
            .get_info(relationship)
            .expect("the relationship of a pair must be registered");
        assert!(
            self.fragmentation(relationship).is_fragmenting(),
            "{} is not a fragmenting relationship",
            info.name()
        );
        let info = ComponentInfo {
            descriptor: info.descriptor.clone(),
            hooks: info.hooks.clone(),
            required_components: Default::default(),
            required_by: Default::default(),
        };
        let slot = self.free_pair_slots.pop().unwrap_or(self.pairs.len());
        let id = ComponentId::from_pair_slot(slot);
        let pair = Some(PairInfo {
            info,
            relationship,
            target,
        });
        if slot == self.pairs.len() {
            self.pairs.push(pair);
        } else {
            self.pairs[slot] = pair;
        }
        self.pair_ids.insert((relationship, target), id);
        self.pairs_by_target.entry(target).or_default().push(id);
        self.unchecked_pairs.push(id);
        id
    }

    /// Marks the pairs that have `target` as their target to be released once no entity has them.
    #[inline]
    pub(crate) fn target_despawned(&mut self, target: Entity) {
        if let Some(pairs) = self.pairs_by_target.get(&target) {
            self.unchecked_pairs.extend_from_slice(pairs);
        }
    }

    /// Returns `true` if some pairs may need to be released.
    #[inline]
    pub(crate) fn has_unchecked_pairs(&self) -> bool {
        !self.unchecked_pairs.is_empty()
    }

    /// Takes the pairs that may need to be released.
    pub(crate) fn take_unchecked_pairs(&mut self) -> Vec<ComponentId> {
        core::mem::take(&mut self.unchecked_pairs)
    }

    /// Returns pairs taken with [`Self::take_unchecked_pairs`] that still need to be checked.
    pub(crate) fn return_unchecked_pairs(&mut self, pairs: Vec<ComponentId>) {
        if self.unchecked_pairs.is_empty() {
            self.unchecked_pairs = pairs;
        } else {
            self.unchecked_pairs.extend(pairs);
        }
    }

    /// Releases a pair id so that its slot can be reused.
    ///
    /// The caller must ensure that no archetype contains the pair.
    pub(crate) fn remove_pair(&mut self, id: ComponentId) {
        let Some(pair) = self.pairs.get_mut(id.pair_slot()).and_then(Option::take) else {
            return;
        };
        self.free_pair_slots.push(id.pair_slot());
        self.pair_ids.remove(&(pair.relationship, pair.target));
        if let Some(pairs) = self.pairs_by_target.get_mut(&pair.target) {
            pairs.retain(|&pair_id| pair_id != id);
            if pairs.is_empty() {
                self.pairs_by_target.remove(&pair.target);
            }
        }
    }
}
