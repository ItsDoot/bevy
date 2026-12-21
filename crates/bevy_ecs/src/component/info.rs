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
        Component, ComponentCloneBehavior, ComponentKind, ComponentMap, ComponentMutability,
        QueuedComponents, RequiredComponents, StorageType, LOW_COMPONENT_IDS,
    },
    entity::{Entity, EntityGeneration, EntityIndex},
    lifecycle::ComponentHooks,
    relationship::{
        MaybeRelationshipAccessor, RelationshipAccessor, RelationshipAccessorInitializer,
    },
};

/// Stores metadata for a type of component or resource stored in a specific [`World`](crate::world::World).
#[derive(Debug, Clone)]
pub struct ComponentInfo {
    pub(super) descriptor: ComponentDescriptor,
    pub(super) hooks: ComponentHooks,
    pub(super) required_components: RequiredComponents,
    /// The set of components that require this components.
    /// Invariant: components in this set always appear after the components that they require.
    pub(super) required_by: IndexSet<ComponentId, FixedHasher>,
    pub(super) kind: ComponentKind,
    /// Unregistered, but kept because a query still holds a delete lock on it.
    pub(super) dead: bool,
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
            kind: ComponentKind::Plain,
            dead: false,
        }
    }

    /// Returns whether this is a plain component, a relationship pair or a wildcard.
    #[inline]
    pub fn kind(&self) -> ComponentKind {
        self.kind
    }

    /// Returns `true` if this component was unregistered while a query held a delete lock on
    /// it. Its info stays available until the lock is released, but nothing stores it and it
    /// cannot be inserted.
    #[inline]
    pub fn is_dead(&self) -> bool {
        self.dead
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
///
/// # Components are entities
///
/// A `ComponentId` *is* an [`Entity`] of its `World`, with the same bits:
/// [`ComponentId::entity`] returns it, and [`Components::id_of`] converts an entity back
/// into a `ComponentId` if it is a registered component.
///
/// Ids whose entity index is below [`LOW_COMPONENT_IDS`] are in the low range. Their
/// generation is always [`EntityGeneration::FIRST`] and their index is never reused, which
/// lets dense structures store them by index.
///
/// With the `serialize` feature, a `ComponentId` serializes as its [`Entity`]. A deserialized
/// id is only meaningful in the world it was serialized from.
#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
#[cfg_attr(
    feature = "bevy_reflect",
    derive(Reflect),
    reflect(Debug, Hash, PartialEq, Clone)
)]
#[cfg_attr(
    feature = "serialize",
    derive(serde::Serialize, serde::Deserialize),
    serde(transparent)
)]
#[repr(transparent)]
pub struct ComponentId(Entity);

impl ComponentId {
    /// Wraps an entity that was allocated as a component id.
    ///
    /// The entity must have come from
    /// [`EntityAllocator::alloc_component_id`](crate::entity::EntityAllocator::alloc_component_id)
    /// (or be one of the builtin constants), so that low ids always have generation
    /// [`EntityGeneration::FIRST`].
    #[inline]
    pub(crate) const fn from_entity_unchecked(entity: Entity) -> Self {
        Self(entity)
    }

    /// Returns the entity of this component.
    #[inline]
    pub const fn entity(self) -> Entity {
        self.0
    }

    /// Returns `Some(index)` if this id is in the low range (see [`LOW_COMPONENT_IDS`]).
    ///
    /// Dense structures use this index to store low ids in arrays and bitsets.
    #[inline]
    pub const fn low_index(self) -> Option<usize> {
        let index = self.0.index_u32();
        if self.0.generation().to_bits() == EntityGeneration::FIRST.to_bits()
            && index < LOW_COMPONENT_IDS
        {
            Some(index as usize)
        } else {
            None
        }
    }

    /// Rebuilds a low id from its [`low_index`](Self::low_index).
    ///
    /// `index` must be below [`LOW_COMPONENT_IDS`].
    #[inline]
    pub(crate) const fn from_low_index(index: usize) -> Self {
        debug_assert!(index < LOW_COMPONENT_IDS as usize);
        match EntityIndex::from_raw_u32(index as u32) {
            Some(index) => Self(Entity::from_index_and_generation(
                index,
                EntityGeneration::FIRST,
            )),
            None => panic!("low component index out of range"),
        }
    }

    /// The key used to order component ids: generation first, then index.
    ///
    /// This puts every low id before every other id, and orders low ids by index,
    /// which matches the iteration order of [`ComponentIdSet`](crate::query::ComponentIdSet).
    #[inline]
    const fn sort_key(self) -> u64 {
        ((self.0.generation().to_bits() as u64) << 32) | self.0.index_u32() as u64
    }
}

impl PartialOrd for ComponentId {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for ComponentId {
    #[inline]
    fn cmp(&self, other: &Self) -> core::cmp::Ordering {
        self.sort_key().cmp(&other.sort_key())
    }
}

impl From<ComponentId> for Entity {
    #[inline]
    fn from(id: ComponentId) -> Self {
        id.0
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
            relationship_accessor: T::relationship_accessor()
                .map(|v| v.initializer)
                .inspect(|v| debug_assert_relationship_field(Layout::new::<T>(), v))
                .into(),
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
        if let Some(accessor) = &relationship_accessor {
            debug_assert_relationship_field(layout, accessor);
        }

        Self {
            name: name.into().into(),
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

    /// Returns the layout of the component's values.
    #[inline]
    pub fn layout(&self) -> Layout {
        self.layout
    }

    /// Returns whether this component tracks a summary tick.
    ///
    /// Summary ticks are only supported for table components.
    #[inline]
    pub fn summary_tick(&self) -> bool {
        self.summary_tick
    }

    /// Returns the descriptor of the pair of this relationship with some target.
    ///
    /// The pair stores values of the relationship, so it keeps its layout, drop function,
    /// storage, mutability and clone behavior. It has no [`TypeId`], and is not a
    /// [`Relationship`](crate::relationship::Relationship) even if the relationship is.
    pub(super) fn for_pair(&self, name: alloc::string::String) -> Self {
        Self {
            name: Cow::<'static, str>::Owned(name).into(),
            type_id: None,
            relationship_accessor: None.into(),
            ..self.clone()
        }
    }

    fn initialize(&mut self, id: ComponentId, components: &mut Components) {
        self.relationship_accessor.initialize(id, components);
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
    pub(super) components: ComponentMap<ComponentInfo>,
    pub(super) indices: TypeIdHashMap<ComponentId>,
    /// Registered components whose entities have not been spawned yet.
    /// [`World::flush`](crate::world::World::flush) spawns them.
    pub(super) pending_spawns: Vec<ComponentId>,
    /// Relationship pairs and wildcards, by their parts.
    pub(super) pairs: super::pair::PairIndex,
    /// The number of dead components (see [`ComponentInfo::is_dead`]) in `components`.
    pub(super) dead: usize,
    /// Delete locks held by queries on components that can be unregistered.
    pub(super) delete_locks: bevy_platform::sync::Arc<super::delete_lock::DeleteLocks>,
    // This is kept internal and local to verify that no deadlocks can occur.
    pub(super) queued: bevy_platform::sync::RwLock<QueuedComponents>,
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
        let previous = self.components.insert(id, info);
        // Caller ensures id is unique
        debug_assert!(previous.is_none());
        self.pending_spawns.push(id);
    }

    /// Registers a component at the id of an entity that is already spawned.
    ///
    /// # Safety
    ///
    /// The id must have never been registered before, and its entity must stay spawned.
    pub(crate) unsafe fn register_spawned_component(
        &mut self,
        id: ComponentId,
        descriptor: ComponentDescriptor,
    ) {
        // SAFETY: the caller ensures the id is fresh.
        unsafe { self.register_component_inner(id, descriptor) };
        let spawned = self.pending_spawns.pop();
        debug_assert_eq!(spawned, Some(id));
    }

    /// Returns `true` if a query holds a delete lock on `id`, so it cannot be unregistered.
    pub(crate) fn is_delete_locked(&self, id: ComponentId) -> bool {
        self.delete_locks.is_locked(id)
    }

    /// Removes the registration of `id` and returns its info.
    ///
    /// The components that `id` requires forget that `id` requires them. The caller must ensure
    /// that no component requires `id`, and that nothing stores a value of `id`.
    pub(crate) fn unregister(&mut self, id: ComponentId) -> Option<ComponentInfo> {
        let info = self.components.remove(id)?;
        if info.dead {
            self.dead -= 1;
        }
        self.pairs.forget_relationship(id);
        debug_assert!(info.required_by.is_empty());
        debug_assert!(info.type_id().is_none());
        for required in info.required_components.all.keys() {
            if let Some(required_by) = self.get_required_by_mut(*required) {
                required_by.shift_remove(&id);
            }
        }
        Some(info)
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
        self.components.len() - self.dead
    }

    /// Returns `true` if there are any components registered with this instance. Otherwise, this returns `false`.
    #[inline]
    pub fn any_registered(&self) -> bool {
        self.num_registered() > 0
    }

    /// Gets the metadata associated with the given component, if it is registered.
    /// This will return `None` if the id is not registered or is queued.
    ///
    /// This also returns the info of a [dead](ComponentInfo::is_dead) component.
    ///
    /// This will return an incorrect result if `id` did not come from the same world as `self`. It may return `None` or a garbage value.
    #[inline]
    pub fn get_info(&self, id: ComponentId) -> Option<&ComponentInfo> {
        self.components.get(id)
    }

    /// Gets the [`ComponentDescriptor`] of the component with this [`ComponentId`] if it is present.
    /// This will return `None` only if the id is neither registered nor queued to be registered.
    ///
    /// Currently, the [`Cow`] will be [`Cow::Owned`] if and only if the component is queued. It will be [`Cow::Borrowed`] otherwise.
    ///
    /// This will return an incorrect result if `id` did not come from the same world as `self`. It may return `None` or a garbage value.
    #[inline]
    pub fn get_descriptor<'a>(&'a self, id: ComponentId) -> Option<Cow<'a, ComponentDescriptor>> {
        self.components
            .get(id)
            .map(|info| Cow::Borrowed(&info.descriptor))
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
        self.components
            .get(id)
            .map(|info| info.descriptor.name())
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
        // SAFETY: The caller ensures `id` is valid.
        unsafe { self.components.get(id).unwrap_unchecked() }
    }

    #[inline]
    pub(crate) fn get_hooks_mut(&mut self, id: ComponentId) -> Option<&mut ComponentHooks> {
        self.components.get_mut(id).map(|info| &mut info.hooks)
    }

    #[inline]
    pub(crate) fn get_required_components(&self, id: ComponentId) -> Option<&RequiredComponents> {
        self.components
            .get(id)
            .map(|info| &info.required_components)
    }

    #[inline]
    pub(crate) fn get_required_components_mut(
        &mut self,
        id: ComponentId,
    ) -> Option<&mut RequiredComponents> {
        self.components
            .get_mut(id)
            .map(|info| &mut info.required_components)
    }

    #[inline]
    pub(crate) fn get_required_by(
        &self,
        id: ComponentId,
    ) -> Option<&IndexSet<ComponentId, FixedHasher>> {
        self.components.get(id).map(|info| &info.required_by)
    }

    #[inline]
    pub(crate) fn get_required_by_mut(
        &mut self,
        id: ComponentId,
    ) -> Option<&mut IndexSet<ComponentId, FixedHasher>> {
        self.components
            .get_mut(id)
            .map(|info| &mut info.required_by)
    }

    /// Returns true if the [`ComponentId`] is fully registered and valid.
    /// Ids may be invalid if they are still queued to be registered.
    /// Those ids are still correct, but they are not usable in every context yet.
    #[inline]
    pub fn is_id_valid(&self, id: ComponentId) -> bool {
        self.components.get(id).is_some_and(|info| !info.dead)
    }

    /// Marks the entity of every registered component as not spawned yet.
    pub(crate) fn queue_all_spawns(&mut self) {
        self.pending_spawns = self.iter_registered().map(|(id, _)| id).collect();
    }

    /// Takes the registered components whose entities have not been spawned yet.
    #[inline]
    pub(crate) fn take_pending_spawns(&mut self) -> Vec<ComponentId> {
        core::mem::take(&mut self.pending_spawns)
    }

    /// Returns the [`ComponentId`] whose entity is `entity`, if `entity` is a fully registered
    /// component of this world.
    #[inline]
    pub fn id_of(&self, entity: Entity) -> Option<ComponentId> {
        let id = ComponentId(entity);
        self.is_id_valid(id).then_some(id)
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
        self.components.iter().filter(|(_, info)| !info.dead)
    }

    /// Iterates over the [dead](ComponentInfo::is_dead) components.
    pub(crate) fn iter_dead(&self) -> impl Iterator<Item = ComponentId> + '_ {
        self.components
            .iter()
            .filter(|(_, info)| info.dead)
            .map(|(id, _)| id)
    }

    /// Marks `id` as [dead](ComponentInfo::is_dead).
    pub(crate) fn mark_dead(&mut self, id: ComponentId) {
        if let Some(info) = self.components.get_mut(id)
            && !info.dead
        {
            info.dead = true;
            self.dead += 1;
        }
    }

    pub(crate) fn get_relationship_accessor_mut(
        &mut self,
        component_id: ComponentId,
    ) -> Option<&mut MaybeRelationshipAccessor> {
        self.components
            .get_mut(component_id)
            .map(|info| &mut info.descriptor.relationship_accessor)
    }
}
