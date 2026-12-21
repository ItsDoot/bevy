//! Types for defining [`Archetype`]s, collections of entities that have the same set of
//! components.
//!
//! An archetype uniquely describes a group of entities that share the same components:
//! a world only has one archetype for each unique combination of components, and all
//! entities that have those components and only those components belong to that
//! archetype.
//!
//! Archetypes are not to be confused with [`Table`]s. Each archetype stores its table
//! components in one table, and each archetype uniquely points to one table, but multiple
//! archetypes may store their table components in the same table. These archetypes
//! differ only by the [`SparseSet`] components.
//!
//! Like tables, archetypes can be created but are never cleaned up. Empty archetypes are
//! not removed, and persist until the world is dropped.
//!
//! Archetypes can be fetched from [`Archetypes`], which is accessible via [`World::archetypes`].
//!
//! [`Table`]: crate::storage::Table
//! [`World::archetypes`]: crate::world::World::archetypes

use crate::{
    bundle::BundleId,
    component::{
        ComponentId, ComponentKind, ComponentMap, Components, DenseComponentMap,
        ImmutableDenseComponentMap, RequiredComponentConstructor, StorageType, WILDCARD,
        WILDCARD_PAIR,
    },
    entity::{Entity, EntityLocation},
    event::{Event, EventKey},
    observer::Observers,
    storage::{SparseArray, TableId, TableRow},
};
use alloc::{boxed::Box, vec::Vec};
use bevy_platform::collections::{hash_map::Entry, HashMap};
use core::{
    hash::Hash,
    ops::{Index, IndexMut, RangeFrom},
};
use nonmax::NonMaxU32;

#[derive(Event)]
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "Prepare for the upcoming Query as Entities")
)]
pub(crate) struct ArchetypeCreated(pub ArchetypeId);

pub(crate) const ARCHETYPE_CREATED: EventKey = EventKey(crate::component::ARCHETYPE_CREATED);

/// An opaque location within a [`Archetype`].
///
/// This can be used in conjunction with [`ArchetypeId`] to find the exact location
/// of an [`Entity`] within a [`World`]. An entity's archetype and index can be
/// retrieved via [`Entities::get`].
///
/// [`World`]: crate::world::World
/// [`Entities::get`]: crate::entity::Entities
#[derive(Debug, Copy, Clone, Eq, PartialEq)]
// SAFETY: Must be repr(transparent) due to the safety requirements on EntityLocation
#[repr(transparent)]
pub struct ArchetypeRow(NonMaxU32);

impl ArchetypeRow {
    /// Creates a `ArchetypeRow`.
    #[inline]
    pub const fn new(index: NonMaxU32) -> Self {
        Self(index)
    }

    /// Gets the index of the row.
    #[inline]
    pub const fn index(self) -> usize {
        self.0.get() as usize
    }

    /// Gets the index of the row.
    #[inline]
    pub const fn index_u32(self) -> u32 {
        self.0.get()
    }
}

/// An opaque unique ID for a single [`Archetype`] within a [`World`].
///
/// Archetype IDs are only valid for a given World, and are not globally unique.
/// Attempting to use an archetype ID on a world that it wasn't sourced from will
/// not return the archetype with the same components. The only exception to this is
/// [`EMPTY`] which is guaranteed to be identical for all Worlds.
///
/// [`World`]: crate::world::World
/// [`EMPTY`]: ArchetypeId::EMPTY
#[derive(Debug, Copy, Clone, Eq, PartialEq, Hash, PartialOrd, Ord)]
// SAFETY: Must be repr(transparent) due to the safety requirements on EntityLocation
#[repr(transparent)]
pub struct ArchetypeId(u32);

impl ArchetypeId {
    /// The ID for the [`Archetype`] without any components.
    pub const EMPTY: ArchetypeId = ArchetypeId(0);

    /// Create an `ArchetypeId` from a plain value.
    ///
    /// This is useful if you need to store the `ArchetypeId` as a plain value,
    /// for example in a specialized data structure such as a bitset.
    ///
    /// While it doesn't break any safety invariants, you should ensure the
    /// values comes from a pre-existing [`ArchetypeId::index`] in this world
    /// to avoid panics and other unexpected behaviors.
    #[inline]
    pub const fn new(index: usize) -> Self {
        ArchetypeId(index as u32)
    }

    /// The plain value of this `ArchetypeId`.
    ///
    /// In bevy, this is mostly used to store archetype ids in [`FixedBitSet`]s.
    ///
    /// [`FixedBitSet`]: fixedbitset::FixedBitSet
    #[inline]
    pub fn index(self) -> usize {
        self.0 as usize
    }
}

/// Used in [`ArchetypeAfterBundleInsert`] to track whether components in the bundle are newly
/// added or already existed in the entity's archetype.
#[derive(Copy, Clone, Eq, PartialEq)]
pub(crate) enum ComponentStatus {
    Added,
    Existing,
}

/// Used in [`Edges`] to cache the result of inserting a bundle into the source archetype.
pub(crate) struct ArchetypeAfterBundleInsert {
    /// The target archetype after the bundle is inserted into the source archetype.
    pub archetype_id: ArchetypeId,
    /// For each component iterated in the same order as the source [`Bundle`](crate::bundle::Bundle),
    /// indicate if the component is newly added to the target archetype or if it already existed.
    bundle_status: Box<[ComponentStatus]>,
    /// The set of additional required components that must be initialized immediately when adding this Bundle.
    ///
    /// The initial values are determined based on the provided constructor, falling back to the `Default` trait if none is given.
    pub required_components: Box<[RequiredComponentConstructor]>,
    /// The components inserted by this bundle, with added components before existing ones.
    /// Added components includes any Required Components that are inserted when adding this bundle,
    /// but existing components only includes ones explicitly contributed by this bundle.
    inserted: Box<[ComponentId]>,
    /// The number of components added by this bundle, including Required Components.
    added_len: usize,
    /// The pairs of exclusive relationships that the source archetype has and the target
    /// archetype does not, because the bundle adds another pair of the same relationship.
    replaced: Box<[ComponentId]>,
}

impl ArchetypeAfterBundleInsert {
    pub(crate) fn inserted(&self) -> &[ComponentId] {
        &self.inserted
    }

    pub(crate) fn added(&self) -> &[ComponentId] {
        // SAFETY: `added_len` is always in range `0..=inserted.len()`
        unsafe { self.inserted.get(..self.added_len).unwrap_unchecked() }
    }

    pub(crate) fn existing(&self) -> &[ComponentId] {
        // SAFETY: `added_len` is always in range `0..=inserted.len()`
        unsafe { self.inserted.get(self.added_len..).unwrap_unchecked() }
    }

    /// The pairs of exclusive relationships that inserting the bundle removes.
    pub(crate) fn replaced(&self) -> &[ComponentId] {
        &self.replaced
    }
}

/// This trait is used to report the status of [`Bundle`](crate::bundle::Bundle) components
/// being inserted into a given entity, relative to that entity's original archetype.
/// See [`BundleInfo::write_components`](`crate::bundle::BundleInfo::write_components`) for more info.
pub(crate) trait BundleComponentStatus {
    /// Returns the Bundle's component status for the given "bundle index".
    ///
    /// # Safety
    /// Callers must ensure that index is always a valid bundle index for the
    /// Bundle associated with this [`BundleComponentStatus`]
    unsafe fn get_status(&self, index: usize) -> ComponentStatus;
}

impl BundleComponentStatus for ArchetypeAfterBundleInsert {
    #[inline]
    unsafe fn get_status(&self, index: usize) -> ComponentStatus {
        // SAFETY: caller has ensured index is a valid bundle index for this bundle
        unsafe { *self.bundle_status.get_unchecked(index) }
    }
}

pub(crate) struct SpawnBundleStatus;

impl BundleComponentStatus for SpawnBundleStatus {
    #[inline]
    unsafe fn get_status(&self, _index: usize) -> ComponentStatus {
        // Components inserted during a spawn call are always treated as added.
        ComponentStatus::Added
    }
}

/// Archetypes and bundles form a graph. Adding or removing a bundle moves
/// an [`Entity`] to a new [`Archetype`].
///
/// [`Edges`] caches the results of these moves. Each archetype caches
/// the result of a structural alteration. This can be used to monitor the
/// state of the archetype graph.
///
/// Note: This type only contains edges the [`World`] has already traversed.
/// If any of functions return `None`, it doesn't mean there is guaranteed
/// not to be a result of adding or removing that bundle, but rather that
/// operation that has moved an entity along that edge has not been performed
/// yet.
///
/// [`World`]: crate::world::World
#[derive(Default)]
pub struct Edges {
    insert_bundle: SparseArray<BundleId, ArchetypeAfterBundleInsert>,
    remove_bundle: SparseArray<BundleId, Option<ArchetypeId>>,
    take_bundle: SparseArray<BundleId, Option<ArchetypeId>>,
}

impl Edges {
    /// Checks the cache for the target archetype when inserting a bundle into the
    /// source archetype.
    ///
    /// If this returns `None`, it means there has not been a transition from
    /// the source archetype via the provided bundle.
    #[inline]
    pub fn get_archetype_after_bundle_insert(&self, bundle_id: BundleId) -> Option<ArchetypeId> {
        self.get_archetype_after_bundle_insert_internal(bundle_id)
            .map(|bundle| bundle.archetype_id)
    }

    /// Internal version of `get_archetype_after_bundle_insert` that
    /// fetches the full `ArchetypeAfterBundleInsert`.
    #[inline]
    pub(crate) fn get_archetype_after_bundle_insert_internal(
        &self,
        bundle_id: BundleId,
    ) -> Option<&ArchetypeAfterBundleInsert> {
        self.insert_bundle.get(bundle_id)
    }

    /// Caches the target archetype when inserting a bundle into the source archetype.
    #[inline]
    pub(crate) fn cache_archetype_after_bundle_insert(
        &mut self,
        bundle_id: BundleId,
        archetype_id: ArchetypeId,
        bundle_status: impl Into<Box<[ComponentStatus]>>,
        required_components: impl Into<Box<[RequiredComponentConstructor]>>,
        mut added: Vec<ComponentId>,
        existing: Vec<ComponentId>,
        replaced: Vec<ComponentId>,
    ) {
        let added_len = added.len();
        // Make sure `extend` doesn't over-reserve, since the conversion to `Box<[_]>` would reallocate to shrink.
        added.reserve_exact(existing.len());
        added.extend(existing);
        self.insert_bundle.insert(
            bundle_id,
            ArchetypeAfterBundleInsert {
                archetype_id,
                bundle_status: bundle_status.into(),
                required_components: required_components.into(),
                added_len,
                inserted: added.into(),
                replaced: replaced.into(),
            },
        );
    }

    /// Checks the cache for the target archetype when removing a bundle from the
    /// source archetype.
    ///
    /// If this returns `None`, it means there has not been a transition from
    /// the source archetype via the provided bundle.
    ///
    /// If this returns `Some(None)`, it means that the bundle cannot be removed
    /// from the source archetype.
    #[inline]
    pub fn get_archetype_after_bundle_remove(
        &self,
        bundle_id: BundleId,
    ) -> Option<Option<ArchetypeId>> {
        self.remove_bundle.get(bundle_id).cloned()
    }

    /// Caches the target archetype when removing a bundle from the source archetype.
    #[inline]
    pub(crate) fn cache_archetype_after_bundle_remove(
        &mut self,
        bundle_id: BundleId,
        archetype_id: Option<ArchetypeId>,
    ) {
        self.remove_bundle.insert(bundle_id, archetype_id);
    }

    /// Checks the cache for the target archetype when taking a bundle from the
    /// source archetype.
    ///
    /// Unlike `remove`, `take` will only succeed if the source archetype
    /// contains all of the components in the bundle.
    ///
    /// If this returns `None`, it means there has not been a transition from
    /// the source archetype via the provided bundle.
    ///
    /// If this returns `Some(None)`, it means that the bundle cannot be taken
    /// from the source archetype.
    #[inline]
    pub fn get_archetype_after_bundle_take(
        &self,
        bundle_id: BundleId,
    ) -> Option<Option<ArchetypeId>> {
        self.take_bundle.get(bundle_id).cloned()
    }

    /// Caches the target archetype when taking a bundle from the source archetype.
    ///
    /// Unlike `remove`, `take` will only succeed if the source archetype
    /// contains all of the components in the bundle.
    #[inline]
    pub(crate) fn cache_archetype_after_bundle_take(
        &mut self,
        bundle_id: BundleId,
        archetype_id: Option<ArchetypeId>,
    ) {
        self.take_bundle.insert(bundle_id, archetype_id);
    }
}

/// Metadata about an [`Entity`] in a [`Archetype`].
pub struct ArchetypeEntity {
    entity: Entity,
    table_row: TableRow,
}

impl ArchetypeEntity {
    /// The ID of the entity.
    #[inline]
    pub const fn id(&self) -> Entity {
        self.entity
    }

    /// The row in the [`Table`] where the entity's components are stored.
    ///
    /// [`Table`]: crate::storage::Table
    #[inline]
    pub const fn table_row(&self) -> TableRow {
        self.table_row
    }
}

/// Internal metadata for an [`Entity`] getting removed from an [`Archetype`].
pub(crate) struct ArchetypeSwapRemoveResult {
    /// If the [`Entity`] was not the last in the [`Archetype`], it gets removed by swapping it out
    /// with the last entity in the archetype. In that case, this field contains the swapped entity.
    pub(crate) swapped_entity: Option<Entity>,
    /// The [`TableRow`] where the removed entity's components are stored.
    pub(crate) table_row: TableRow,
}

/// Internal metadata for a [`Component`] within a given [`Archetype`].
///
/// [`Component`]: crate::component::Component
struct ArchetypeComponentInfo {
    storage_type: StorageType,
}

bitflags::bitflags! {
    /// Flags used to keep track of metadata about the component in this [`Archetype`]
    ///
    /// Used primarily to early-out when there are no [`ComponentHook`] registered for any contained components.
    #[derive(Clone, Copy)]
    pub(crate) struct ArchetypeFlags: u32 {
        const ON_ADD_HOOK    = (1 << 0);
        const ON_INSERT_HOOK = (1 << 1);
        const ON_DISCARD_HOOK = (1 << 2);
        const ON_REMOVE_HOOK = (1 << 3);
        const ON_DESPAWN_HOOK = (1 << 4);
        const ON_ADD_OBSERVER = (1 << 5);
        const ON_INSERT_OBSERVER = (1 << 6);
        const ON_DISCARD_OBSERVER = (1 << 7);
        const ON_REMOVE_OBSERVER = (1 << 8);
        const ON_DESPAWN_OBSERVER = (1 << 9);
        /// The archetype contains a component that was unregistered, so it stays empty.
        const DEAD = (1 << 10);
    }
}

/// Metadata for a single archetype within a [`World`].
///
/// For more information, see the *[module level documentation]*.
///
/// [`World`]: crate::world::World
/// [module level documentation]: crate::archetype
pub struct Archetype {
    id: ArchetypeId,
    table_id: TableId,
    edges: Edges,
    entities: Vec<ArchetypeEntity>,
    components: ImmutableDenseComponentMap<ArchetypeComponentInfo>,
    /// For each wildcard `(R, *)`, `(*, T)` and `(*, *)` that the archetype's pairs match, the
    /// pairs it matches, in the order of [`Archetype::components`].
    wildcards: ImmutableDenseComponentMap<WildcardPairs>,
    pub(crate) flags: ArchetypeFlags,
}

/// The pairs of an archetype that match one wildcard.
struct WildcardPairs {
    ids: Box<[ComponentId]>,
    pairs: Box<[ArchetypePair]>,
}

/// A pair of an [`Archetype`], with what is needed to fetch it without looking it up.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ArchetypePair {
    /// The pair's id.
    pub id: ComponentId,
    /// The pair's relationship.
    pub relationship: ComponentId,
    /// The pair's target.
    pub target: Entity,
    /// The index of the pair's column in the archetype's [`Table`](crate::storage::Table), or
    /// `None` if the pair is stored in a sparse set.
    pub column: Option<u32>,
}

impl Archetype {
    /// `table_components` and `sparse_set_components` must be sorted
    pub(crate) fn new(
        components: &Components,
        component_index: &mut ComponentIndex,
        observers: &Observers,
        id: ArchetypeId,
        table_id: TableId,
        table_components: impl Iterator<Item = ComponentId>,
        sparse_set_components: impl Iterator<Item = ComponentId>,
    ) -> Self {
        let (min_table, _) = table_components.size_hint();
        let (min_sparse, _) = sparse_set_components.size_hint();
        let mut flags = ArchetypeFlags::empty();
        let mut archetype_components = DenseComponentMap::with_capacity(min_table + min_sparse);
        let mut wildcards: Vec<(ComponentId, Vec<ArchetypePair>)> = Vec::new();
        let mut all_pairs = Vec::new();
        let table_components = table_components.map(|id| (id, StorageType::Table));
        let sparse_set_components = sparse_set_components.map(|id| (id, StorageType::SparseSet));
        let mut next_column = 0;
        for (component_id, storage_type) in table_components.chain(sparse_set_components) {
            // SAFETY: We are creating an archetype that includes this component so it must exist
            let info = unsafe { components.get_info_unchecked(component_id) };
            info.update_archetype_flags(&mut flags);
            observers.update_archetype_flags(component_id, &mut flags);
            archetype_components.insert(component_id, ArchetypeComponentInfo { storage_type });
            // NOTE: the `table_components` are sorted AND they were inserted in the `Table` in the same
            // sorted order, so the index of the `Column` in the `Table` is the same as the index of the
            // component in the `table_components` vector
            let column = (storage_type == StorageType::Table).then(|| {
                next_column += 1;
                next_column - 1
            });
            if let ComponentKind::Pair {
                relationship,
                target,
                ..
            } = info.kind()
            {
                let pair = ArchetypePair {
                    id: component_id,
                    relationship,
                    target,
                    column: column.map(|column| column as u32),
                };
                all_pairs.push(pair);
                // Registering a pair registers both of its wildcards.
                let matched = [
                    components.relationship_wildcard(relationship),
                    components.target_wildcard(target),
                ];
                for wildcard in matched.into_iter().flatten() {
                    match wildcards.iter_mut().find(|(id, _)| *id == wildcard) {
                        Some((_, pairs)) => pairs.push(pair),
                        None => wildcards.push((wildcard, alloc::vec![pair])),
                    }
                }
            }
            component_index.insert(
                component_id,
                id,
                ArchetypeRecord {
                    column: column.map(|column| column as u32),
                    count: 1,
                },
            );
        }

        // `*` matches every component, and `(*, *)` every pair, as in flecs.
        let component_count = archetype_components.len();
        if component_count > 0 {
            // Table components come first, so the first component has column 0 if the archetype
            // has a table component.
            component_index.insert(
                WILDCARD,
                id,
                ArchetypeRecord {
                    column: (next_column > 0).then_some(0),
                    count: component_count as u16,
                },
            );
        }
        if !all_pairs.is_empty() {
            wildcards.push((WILDCARD_PAIR, all_pairs));
        }

        let mut archetype_wildcards = DenseComponentMap::with_capacity(wildcards.len());
        for (wildcard, pairs) in wildcards {
            observers.update_archetype_flags(wildcard, &mut flags);
            component_index.insert(
                wildcard,
                id,
                ArchetypeRecord {
                    column: pairs[0].column,
                    count: pairs.len() as u16,
                },
            );
            archetype_wildcards.insert(
                wildcard,
                WildcardPairs {
                    ids: pairs.iter().map(|pair| pair.id).collect(),
                    pairs: pairs.into_boxed_slice(),
                },
            );
        }
        Self {
            id,
            table_id,
            entities: Vec::new(),
            components: archetype_components.into_immutable(),
            wildcards: archetype_wildcards.into_immutable(),
            edges: Default::default(),
            flags,
        }
    }

    /// Fetches the ID for the archetype.
    #[inline]
    pub fn id(&self) -> ArchetypeId {
        self.id
    }

    /// Fetches the flags for the archetype.
    #[inline]
    pub(crate) fn flags(&self) -> ArchetypeFlags {
        self.flags
    }

    /// Fetches the archetype's [`Table`] ID.
    ///
    /// [`Table`]: crate::storage::Table
    #[inline]
    pub fn table_id(&self) -> TableId {
        self.table_id
    }

    /// Fetches the entities contained in this archetype.
    #[inline]
    pub fn entities(&self) -> &[ArchetypeEntity] {
        &self.entities
    }

    /// Fetches the entities contained in this archetype.
    #[inline]
    pub fn entities_with_location(&self) -> impl Iterator<Item = (Entity, EntityLocation)> {
        self.entities.iter().enumerate().map(
            |(archetype_row, &ArchetypeEntity { entity, table_row })| {
                (
                    entity,
                    EntityLocation {
                        archetype_id: self.id,
                        // SAFETY: The entities in the archetype must be unique and there are never more than u32::MAX entities.
                        archetype_row: unsafe {
                            ArchetypeRow::new(NonMaxU32::new_unchecked(archetype_row as u32))
                        },
                        table_id: self.table_id,
                        table_row,
                    },
                )
            },
        )
    }

    /// Gets an iterator of all of the components stored in [`Table`]s.
    ///
    /// All of the IDs are unique.
    ///
    /// [`Table`]: crate::storage::Table
    #[inline]
    pub fn table_components(&self) -> impl Iterator<Item = ComponentId> + '_ {
        self.components
            .iter()
            .filter(|(_, component)| component.storage_type == StorageType::Table)
            .map(|(id, _)| id)
    }

    /// Gets an iterator of all of the components stored in [`ComponentSparseSet`]s.
    ///
    /// All of the IDs are unique.
    ///
    /// [`ComponentSparseSet`]: crate::storage::ComponentSparseSet
    #[inline]
    pub fn sparse_set_components(&self) -> impl Iterator<Item = ComponentId> + '_ {
        self.components
            .iter()
            .filter(|(_, component)| component.storage_type == StorageType::SparseSet)
            .map(|(id, _)| id)
    }

    /// Returns a slice of all of the components in the archetype.
    ///
    /// All of the IDs are unique.
    #[inline]
    pub fn components(&self) -> &[ComponentId] {
        self.components.indices()
    }

    /// Gets an iterator of all of the components in the archetype.
    ///
    /// All of the IDs are unique.
    #[inline]
    pub fn iter_components(&self) -> impl Iterator<Item = ComponentId> + Clone {
        self.components.indices().iter().copied()
    }

    /// Returns the total number of components in the archetype
    #[inline]
    pub fn component_count(&self) -> usize {
        self.components.len()
    }

    /// Fetches an immutable reference to the archetype's [`Edges`], a cache of
    /// archetypal relationships.
    #[inline]
    pub fn edges(&self) -> &Edges {
        &self.edges
    }

    /// Fetches a mutable reference to the archetype's [`Edges`], a cache of
    /// archetypal relationships.
    #[inline]
    pub(crate) fn edges_mut(&mut self) -> &mut Edges {
        &mut self.edges
    }

    /// Fetches the row in the [`Table`] where the components for the entity at `index`
    /// is stored.
    ///
    /// An entity's archetype row can be fetched from [`EntityLocation::archetype_row`], which
    /// can be retrieved from [`Entities::get`].
    ///
    /// # Panics
    /// This function will panic if `index >= self.len()`.
    ///
    /// [`Table`]: crate::storage::Table
    /// [`EntityLocation::archetype_row`]: crate::entity::EntityLocation::archetype_row
    /// [`Entities::get`]: crate::entity::Entities::get
    #[inline]
    pub fn entity_table_row(&self, row: ArchetypeRow) -> TableRow {
        self.entities[row.index()].table_row
    }

    /// Updates if the components for the entity at `index` can be found
    /// in the corresponding table.
    ///
    /// # Panics
    /// This function will panic if `index >= self.len()`.
    #[inline]
    pub(crate) fn set_entity_table_row(&mut self, row: ArchetypeRow, table_row: TableRow) {
        self.entities[row.index()].table_row = table_row;
    }

    /// Allocates an entity to the archetype.
    ///
    /// # Safety
    /// - valid component values must have been or be immediately written to the relevant storages
    /// - `table_row` must be valid
    #[inline]
    pub(crate) unsafe fn allocate(
        &mut self,
        entity: Entity,
        table_row: TableRow,
    ) -> EntityLocation {
        // SAFETY: An entity can not have multiple archetype rows and there can not be more than u32::MAX entities.
        let archetype_row = unsafe { ArchetypeRow::new(NonMaxU32::new_unchecked(self.len())) };
        self.entities.push(ArchetypeEntity { entity, table_row });

        EntityLocation {
            archetype_id: self.id,
            archetype_row,
            table_id: self.table_id,
            table_row,
        }
    }

    #[inline]
    pub(crate) fn reserve(&mut self, additional: usize) {
        self.entities.reserve(additional);
    }

    /// Shrinks the capacity of the archetype's entity list with a lower bound.
    #[inline]
    pub(crate) fn shrink_to(&mut self, min_capacity: usize) {
        self.entities.shrink_to(min_capacity);
    }

    /// Removes the entity at `row` by swapping it out. Returns the table row the entity is stored
    /// in.
    ///
    /// # Panics
    /// This function will panic if `row >= self.entities.len()`
    #[inline]
    pub(crate) fn swap_remove(&mut self, row: ArchetypeRow) -> ArchetypeSwapRemoveResult {
        let is_last = row.index() == self.entities.len() - 1;
        let entity = self.entities.swap_remove(row.index());
        ArchetypeSwapRemoveResult {
            swapped_entity: if is_last {
                None
            } else {
                Some(self.entities[row.index()].entity)
            },
            table_row: entity.table_row,
        }
    }

    /// Gets the total number of entities that belong to the archetype.
    #[inline]
    pub fn len(&self) -> u32 {
        // No entity may have more than one archetype row, so there are no duplicates,
        // and there may only ever be u32::MAX entities, so the length never exceeds u32's capacity.
        self.entities.len() as u32
    }

    /// Gets the total number of entities the archetype can hold without reallocating.
    #[inline]
    pub fn capacity(&self) -> u32 {
        self.entities.capacity() as u32
    }

    /// Checks if the archetype has any entities.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.entities.is_empty()
    }

    /// Checks if the archetype contains a specific component. This runs in `O(1)` time.
    ///
    /// This is `false` for wildcards, which are never stored. Use [`Archetype::matches_id`]
    /// to also match wildcards.
    #[inline]
    pub fn contains(&self, component_id: ComponentId) -> bool {
        self.components.contains(component_id)
    }

    /// Checks if the archetype contains a component, or a pair that matches the wildcard
    /// `(R, *)`, `(*, T)` or `(*, *)`. [`WILDCARD`] matches every archetype that has a
    /// component.
    #[inline]
    pub fn matches_id(&self, id: ComponentId) -> bool {
        self.components.contains(id)
            || self.wildcards.contains(id)
            || (id == WILDCARD && self.components.len() > 0)
    }

    /// Returns the pairs of the archetype that match the wildcard `(R, *)`, `(*, T)` or
    /// `(*, *)`, in the order of [`Archetype::components`]. Returns an empty slice if no pair
    /// matches, or if `wildcard` is not one of these wildcards.
    #[inline]
    pub fn wildcard_pairs(&self, wildcard: ComponentId) -> &[ComponentId] {
        self.wildcards.get(wildcard).map_or(&[], |pairs| &pairs.ids)
    }

    /// Returns the pairs of the archetype that match the wildcard `(R, *)`, `(*, T)` or
    /// `(*, *)`, like [`Archetype::wildcard_pairs`], with their parts and storage.
    #[inline]
    pub fn wildcard_pair_records(&self, wildcard: ComponentId) -> &[ArchetypePair] {
        self.wildcards
            .get(wildcard)
            .map_or(&[], |pairs| &pairs.pairs)
    }

    /// Returns the wildcards that the archetype's pairs match, including [`WILDCARD_PAIR`] if
    /// it has a pair. [`WILDCARD`], which every non-empty archetype matches, is not included.
    #[inline]
    pub fn wildcards(&self) -> &[ComponentId] {
        self.wildcards.indices()
    }

    /// Returns every pair of the archetype, with its parts and storage, in the order of
    /// [`Archetype::components`].
    #[inline]
    pub fn pairs(&self) -> &[ArchetypePair] {
        self.wildcard_pair_records(WILDCARD_PAIR)
    }

    /// Gets the type of storage where a component in the archetype can be found.
    /// Returns `None` if the component is not part of the archetype.
    /// This runs in `O(1)` time.
    #[inline]
    pub fn get_storage_type(&self, component_id: ComponentId) -> Option<StorageType> {
        self.components
            .get(component_id)
            .map(|info| info.storage_type)
    }

    /// Clears all entities from the archetype.
    pub(crate) fn clear_entities(&mut self) {
        self.entities.clear();
    }

    /// Returns true if any of the components in this archetype have `on_add` hooks
    #[inline]
    pub fn has_add_hook(&self) -> bool {
        self.flags().contains(ArchetypeFlags::ON_ADD_HOOK)
    }

    /// Returns true if any of the components in this archetype have `on_insert` hooks
    #[inline]
    pub fn has_insert_hook(&self) -> bool {
        self.flags().contains(ArchetypeFlags::ON_INSERT_HOOK)
    }

    /// Returns true if any of the components in this archetype have `on_discard` hooks
    #[inline]
    pub fn has_discard_hook(&self) -> bool {
        self.flags().contains(ArchetypeFlags::ON_DISCARD_HOOK)
    }

    /// Returns true if any of the components in this archetype have `on_remove` hooks
    #[inline]
    pub fn has_remove_hook(&self) -> bool {
        self.flags().contains(ArchetypeFlags::ON_REMOVE_HOOK)
    }

    /// Returns true if any of the components in this archetype have `on_despawn` hooks
    #[inline]
    pub fn has_despawn_hook(&self) -> bool {
        self.flags().contains(ArchetypeFlags::ON_DESPAWN_HOOK)
    }

    /// Returns true if any of the components in this archetype have at least one [`Add`] observer
    ///
    /// [`Add`]: crate::lifecycle::Add
    #[inline]
    pub fn has_add_observer(&self) -> bool {
        self.flags().contains(ArchetypeFlags::ON_ADD_OBSERVER)
    }

    /// Returns true if any of the components in this archetype have at least one [`Insert`] observer
    ///
    /// [`Insert`]: crate::lifecycle::Insert
    #[inline]
    pub fn has_insert_observer(&self) -> bool {
        self.flags().contains(ArchetypeFlags::ON_INSERT_OBSERVER)
    }

    /// Returns true if any of the components in this archetype have at least one [`Discard`] observer
    ///
    /// [`Discard`]: crate::lifecycle::Discard
    #[inline]
    pub fn has_discard_observer(&self) -> bool {
        self.flags().contains(ArchetypeFlags::ON_DISCARD_OBSERVER)
    }

    /// Returns true if any of the components in this archetype have at least one [`Remove`] observer
    ///
    /// [`Remove`]: crate::lifecycle::Remove
    #[inline]
    pub fn has_remove_observer(&self) -> bool {
        self.flags().contains(ArchetypeFlags::ON_REMOVE_OBSERVER)
    }

    /// Returns true if any of the components in this archetype have at least one [`Despawn`] observer
    ///
    /// [`Despawn`]: crate::lifecycle::Despawn
    #[inline]
    pub fn has_despawn_observer(&self) -> bool {
        self.flags().contains(ArchetypeFlags::ON_DESPAWN_OBSERVER)
    }
}

/// The next [`ArchetypeId`] in an [`Archetypes`] collection.
///
/// This is used in archetype update methods to limit archetype updates to the
/// ones added since the last time the method ran.
#[derive(Debug, Copy, Clone, PartialEq)]
pub struct ArchetypeGeneration(pub(crate) ArchetypeId);

impl ArchetypeGeneration {
    /// The first archetype.
    #[inline]
    pub const fn initial() -> Self {
        ArchetypeGeneration(ArchetypeId::EMPTY)
    }
}

#[derive(Hash, PartialEq, Eq)]
struct ArchetypeComponents {
    table_components: Box<[ComponentId]>,
    sparse_set_components: Box<[ComponentId]>,
}

/// Finds the archetypes that have a component, a pair or a wildcard.
///
/// The index holds one [`ComponentRecord`] per id that at least one live archetype matches. A
/// record lists the archetypes in [`ArchetypeId`] order, each with an [`ArchetypeRecord`] that
/// says where the id is in the archetype.
///
/// Besides the ids an archetype stores, it is registered under every wildcard it matches:
/// `(R, *)` and `(*, T)` for each of its pairs `(R, T)`, `(*, *)` if it has a pair, and
/// [`WILDCARD`] if it has a component. A wildcard's record counts the archetype's components
/// that match it, and points at the first one. For an archetype with the table components
/// `(Eats, Apples), (Eats, Pears)`:
///
/// | id               | column | count |
/// |------------------|--------|-------|
/// | `(Eats, Apples)` | 0      | 1     |
/// | `(Eats, Pears)`  | 1      | 1     |
/// | `(Eats, *)`      | 0      | 2     |
/// | `(*, Apples)`    | 0      | 1     |
/// | `(*, Pears)`     | 1      | 1     |
/// | `(*, *)`         | 0      | 2     |
/// | `*`              | 0      | 2     |
///
/// The index answers which archetypes have an id. The other direction, which of an archetype's
/// pairs match a wildcard, is kept on the archetype: see [`Archetype::wildcard_pairs`] and
/// [`Archetype::wildcard_pair_records`]. Pair ids are not ordered by relationship or target, so
/// the matches of a wildcard are not adjacent in [`Archetype::components`].
///
/// Archetypes that become dead because one of their components was unregistered are removed
/// from the index, as is the record of the unregistered id.
#[derive(Debug, Default)]
pub struct ComponentIndex {
    records: ComponentMap<ComponentRecord>,
}

impl ComponentIndex {
    /// Returns the record of `id`, or `None` if no archetype matches `id`.
    #[inline]
    pub fn get(&self, id: ComponentId) -> Option<&ComponentRecord> {
        self.records.get(id)
    }

    /// Returns `true` if an archetype matches `id`.
    #[inline]
    pub fn contains(&self, id: ComponentId) -> bool {
        self.records.contains(id)
    }

    /// Returns where `id` is in `archetype`, or `None` if `archetype` does not match `id`.
    #[inline]
    pub fn get_record(&self, id: ComponentId, archetype: ArchetypeId) -> Option<&ArchetypeRecord> {
        self.get(id)?.get(archetype)
    }

    /// Adds `archetype` to the record of `id`.
    ///
    /// # Panics
    /// If the record already lists `archetype` or an archetype with a greater id.
    pub(crate) fn insert(
        &mut self,
        id: ComponentId,
        archetype: ArchetypeId,
        record: ArchetypeRecord,
    ) {
        let component_record = self.records.get_or_insert_with(id, Default::default);
        assert!(
            component_record
                .archetypes
                .last()
                .is_none_or(|&last| last < archetype),
            "archetypes must be added to the component index in id order"
        );
        component_record.archetypes.push(archetype);
        component_record.records.push(record);
    }

    /// Removes `archetype` from the record of `id`, and removes the record if it becomes empty.
    pub(crate) fn remove_archetype(&mut self, id: ComponentId, archetype: ArchetypeId) {
        let Some(component_record) = self.records.get_mut(id) else {
            return;
        };
        if let Ok(position) = component_record.archetypes.binary_search(&archetype) {
            component_record.archetypes.remove(position);
            component_record.records.remove(position);
        }
        if component_record.archetypes.is_empty() {
            self.records.remove(id);
        }
    }

    /// Removes and returns the record of `id`.
    pub(crate) fn remove(&mut self, id: ComponentId) -> Option<ComponentRecord> {
        self.records.remove(id)
    }
}

/// The archetypes that match one id, in [`ArchetypeId`] order. See [`ComponentIndex`].
///
/// A record is never empty: the index drops it when its last archetype is removed.
#[derive(Debug, Default)]
pub struct ComponentRecord {
    archetypes: Vec<ArchetypeId>,
    /// Parallel to `archetypes`.
    records: Vec<ArchetypeRecord>,
}

impl ComponentRecord {
    /// Returns the number of archetypes that match the id.
    #[inline]
    pub fn len(&self) -> usize {
        self.archetypes.len()
    }

    /// Returns `true` if no archetype matches the id. This is never the case for a record in the
    /// index.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.archetypes.is_empty()
    }

    /// Returns the archetypes that match the id, in ascending order.
    #[inline]
    pub fn archetypes(&self) -> &[ArchetypeId] {
        &self.archetypes
    }

    /// Iterates over the archetypes that match the id, in ascending order, with where the id is
    /// in each.
    #[inline]
    pub fn iter(&self) -> impl ExactSizeIterator<Item = (ArchetypeId, &ArchetypeRecord)> + '_ {
        self.archetypes.iter().copied().zip(self.records.iter())
    }

    /// Returns where the id is in `archetype`, or `None` if `archetype` does not match it.
    #[inline]
    pub fn get(&self, archetype: ArchetypeId) -> Option<&ArchetypeRecord> {
        let position = self.archetypes.binary_search(&archetype).ok()?;
        self.records.get(position)
    }

    /// Returns the archetypes that match the id and were created at or after `generation`, in
    /// ascending order.
    #[inline]
    pub fn since(&self, generation: ArchetypeGeneration) -> &[ArchetypeId] {
        let start = self
            .archetypes
            .partition_point(|&archetype| archetype < generation.0);
        &self.archetypes[start..]
    }
}

/// The backing store of all [`Archetype`]s within a [`World`].
///
/// For more information, see the *[module level documentation]*.
///
/// [`World`]: crate::world::World
/// [module level documentation]: crate::archetype
pub struct Archetypes {
    pub(crate) archetypes: Vec<Archetype>,
    /// find the archetype id by the archetype's components
    by_components: HashMap<ArchetypeComponents, ArchetypeId>,
    /// find all the archetypes that contain a component
    pub(crate) by_component: ComponentIndex,
}

/// Where an id is in an [`Archetype`]: one record of a [`ComponentRecord`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ArchetypeRecord {
    column: Option<u32>,
    count: u16,
}

impl ArchetypeRecord {
    /// Returns the index of the id's column in the archetype's [`Table`](crate::storage::Table),
    /// or for a wildcard the column of its first match. `None` if that component is stored in a
    /// sparse set.
    #[inline]
    pub fn column(&self) -> Option<u32> {
        self.column
    }

    /// Returns the number of the archetype's components that the id matches: 1 for a component
    /// or a pair, and the number of matches for a wildcard.
    #[inline]
    pub fn count(&self) -> u16 {
        self.count
    }
}

impl Archetypes {
    pub(crate) fn new() -> Self {
        let mut archetypes = Archetypes {
            archetypes: Vec::new(),
            by_components: Default::default(),
            by_component: Default::default(),
        };
        // SAFETY: Empty archetype has no components
        unsafe {
            archetypes.get_id_or_insert(
                &Components::default(),
                &Observers::default(),
                TableId::empty(),
                Vec::new(),
                Vec::new(),
            );
        }
        archetypes
    }

    /// Returns the "generation", a handle to the current highest archetype ID.
    ///
    /// This can be used with the `Index` [`Archetypes`] implementation to
    /// iterate over newly introduced [`Archetype`]s since the last time this
    /// function was called.
    #[inline]
    pub fn generation(&self) -> ArchetypeGeneration {
        let id = ArchetypeId::new(self.archetypes.len());
        ArchetypeGeneration(id)
    }

    /// Fetches the total number of [`Archetype`]s within the world.
    #[inline]
    #[expect(
        clippy::len_without_is_empty,
        reason = "The internal vec is never empty"
    )]
    pub fn len(&self) -> usize {
        self.archetypes.len()
    }

    /// Returns the number of spawned entities, in time linear in the number of [`Archetype`]s.
    pub fn entity_count(&self) -> u32 {
        self.iter().map(Archetype::len).sum()
    }

    /// Fetches an immutable reference to the archetype without any components.
    ///
    /// Shorthand for `archetypes.get(ArchetypeId::EMPTY).unwrap()`
    #[inline]
    pub fn empty(&self) -> &Archetype {
        // SAFETY: empty archetype always exists
        unsafe { self.archetypes.get_unchecked(ArchetypeId::EMPTY.index()) }
    }

    /// Fetches a mutable reference to the archetype without any components.
    #[inline]
    pub(crate) fn empty_mut(&mut self) -> &mut Archetype {
        // SAFETY: empty archetype always exists
        unsafe {
            self.archetypes
                .get_unchecked_mut(ArchetypeId::EMPTY.index())
        }
    }

    /// Fetches an immutable reference to an [`Archetype`] using its
    /// ID. Returns `None` if no corresponding archetype exists.
    #[inline]
    pub fn get(&self, id: ArchetypeId) -> Option<&Archetype> {
        self.archetypes.get(id.index())
    }

    /// Tries to fetch mutable references to two disjoint archetypes.
    ///
    /// Returns `(&mut Archetype, None)` if the same [`ArchetypeId`] was provided twice.
    ///
    /// # Safety
    /// - Both [`ArchetypeId`]s must be valid for this [`Archetypes`].
    #[inline]
    pub(crate) unsafe fn get_maybe_disjoint_mut(
        &mut self,
        id_a: ArchetypeId,
        id_b: ArchetypeId,
    ) -> (&mut Archetype, Option<&mut Archetype>) {
        if id_a == id_b {
            // SAFETY:
            // - The caller ensures `id_a` is in-bounds.
            let archetype_a = unsafe { self.archetypes.get_unchecked_mut(id_a.index()) };
            (archetype_a, None)
        } else {
            // SAFETY:
            // - `id_a` and `id_b` do not overlap in this branch.
            // - The caller ensures `id_a` and `id_b` are in-bounds.
            let [archetype_a, archetype_b] = unsafe {
                self.archetypes
                    .get_disjoint_unchecked_mut([id_a.index(), id_b.index()])
            };
            (archetype_a, Some(archetype_b))
        }
    }

    /// Returns a read-only iterator over all archetypes.
    #[inline]
    pub fn iter(&self) -> impl Iterator<Item = &Archetype> {
        self.archetypes.iter()
    }

    /// Gets the archetype id matching the given inputs or inserts a new one if it doesn't exist.
    ///
    /// Specifically, it returns a tuple where the first element
    /// is the [`ArchetypeId`] that the given inputs belong to, and the second element is a boolean indicating whether a new archetype was created.
    ///
    /// `table_components` and `sparse_set_components` must be sorted
    ///
    /// # Safety
    /// [`TableId`] must exist in tables
    /// `table_components` and `sparse_set_components` must exist in `components`
    pub(crate) unsafe fn get_id_or_insert(
        &mut self,
        components: &Components,
        observers: &Observers,
        table_id: TableId,
        table_components: Vec<ComponentId>,
        sparse_set_components: Vec<ComponentId>,
    ) -> (ArchetypeId, bool) {
        let archetype_identity = ArchetypeComponents {
            sparse_set_components: sparse_set_components.into_boxed_slice(),
            table_components: table_components.into_boxed_slice(),
        };

        let archetypes = &mut self.archetypes;
        let component_index = &mut self.by_component;
        match self.by_components.entry(archetype_identity) {
            Entry::Occupied(occupied) => (*occupied.get(), false),
            Entry::Vacant(vacant) => {
                let ArchetypeComponents {
                    table_components,
                    sparse_set_components,
                } = vacant.key();
                let id = ArchetypeId::new(archetypes.len());
                archetypes.push(Archetype::new(
                    components,
                    component_index,
                    observers,
                    id,
                    table_id,
                    table_components.iter().copied(),
                    sparse_set_components.iter().copied(),
                ));
                vacant.insert(id);
                (id, true)
            }
        }
    }

    /// Clears all entities from all archetypes.
    pub(crate) fn clear_entities(&mut self) {
        for archetype in &mut self.archetypes {
            archetype.clear_entities();
        }
    }

    /// Get the component index
    pub fn component_index(&self) -> &ComponentIndex {
        &self.by_component
    }

    /// Removes `id` from the component index. If `id` is not a wildcard, also marks every
    /// archetype that has it [`ArchetypeFlags::DEAD`] and removes those archetypes from the
    /// index. No entity may be in such an archetype.
    pub(crate) fn retire_component(&mut self, id: ComponentId, is_wildcard: bool) {
        let Some(record) = self.by_component.remove(id) else {
            return;
        };
        if is_wildcard {
            return;
        }
        for archetype_id in record.archetypes {
            let archetype = &mut self.archetypes[archetype_id.index()];
            archetype.flags.insert(ArchetypeFlags::DEAD);
            for &matched in archetype
                .components()
                .iter()
                .chain(archetype.wildcards())
                .chain([&WILDCARD])
            {
                self.by_component.remove_archetype(matched, archetype_id);
            }
        }
    }

    pub(crate) fn update_flags(
        &mut self,
        component_id: ComponentId,
        flags: ArchetypeFlags,
        set: bool,
    ) {
        if let Some(record) = self.by_component.get(component_id) {
            for archetype_id in record.archetypes() {
                // SAFETY: the component index only contains valid archetype ids
                self.archetypes
                    .get_mut(archetype_id.index())
                    .unwrap()
                    .flags
                    .set(flags, set);
            }
        }
    }
}

impl Index<RangeFrom<ArchetypeGeneration>> for Archetypes {
    type Output = [Archetype];

    #[inline]
    fn index(&self, index: RangeFrom<ArchetypeGeneration>) -> &Self::Output {
        &self.archetypes[index.start.0.index()..]
    }
}

impl Index<ArchetypeId> for Archetypes {
    type Output = Archetype;

    #[inline]
    fn index(&self, index: ArchetypeId) -> &Self::Output {
        &self.archetypes[index.index()]
    }
}

impl IndexMut<ArchetypeId> for Archetypes {
    #[inline]
    fn index_mut(&mut self, index: ArchetypeId) -> &mut Self::Output {
        &mut self.archetypes[index.index()]
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{component::LOW_COMPONENT_IDS, prelude::*, world::World};

    #[derive(Component)]
    struct Eats;

    #[derive(Component)]
    #[component(storage = "SparseSet")]
    struct SparseEats;

    #[derive(Component)]
    struct A;

    #[derive(Component)]
    struct B;

    #[derive(Component)]
    #[component(storage = "SparseSet")]
    struct S;

    /// Returns the column and count of the record of `id` for `archetype`.
    fn record(world: &World, id: ComponentId, archetype: ArchetypeId) -> (Option<u32>, u16) {
        let record = world
            .archetypes()
            .component_index()
            .get_record(id, archetype)
            .unwrap();
        (record.column(), record.count())
    }

    /// Spawns an entity with `(R, apples)` and `(R, pears)`, the pairs registered in that order,
    /// and returns the records of its archetype as in the [`ComponentIndex`] docs.
    fn eats_apples_and_pears<R: Component>(
        world: &mut World,
        value: impl Fn() -> R,
    ) -> [(Option<u32>, u16); 7] {
        let eats = world.register_component::<R>();
        let [apples, pears] = [world.spawn_empty().id(), world.spawn_empty().id()];
        let eats_apples = world.register_pair(eats, apples);
        let eats_pears = world.register_pair(eats, pears);
        let entity = world
            .spawn_empty()
            .insert_pair(apples, value())
            .insert_pair(pears, value())
            .id();
        let archetype = &world.archetypes()[world.entity(entity).archetype().id()];
        assert_eq!(archetype.components(), &[eats_apples, eats_pears]);
        let components = world.components();
        let eats_any = components.relationship_wildcard(eats).unwrap();
        let any_apples = components.target_wildcard(apples).unwrap();
        let any_pears = components.target_wildcard(pears).unwrap();
        // The archetype is in no other record.
        assert_eq!(archetype.wildcards().len(), 4);
        assert!(world
            .archetypes()
            .component_index()
            .get_record(eats, archetype.id())
            .is_none());
        [
            eats_apples,
            eats_pears,
            eats_any,
            any_apples,
            any_pears,
            WILDCARD_PAIR,
            WILDCARD,
        ]
        .map(|id| record(world, id, archetype.id()))
    }

    #[test]
    fn records_of_wildcards_point_at_the_first_match() {
        let mut world = World::new();
        assert_eq!(
            eats_apples_and_pears(&mut world, || Eats),
            [
                (Some(0), 1),
                (Some(1), 1),
                (Some(0), 2),
                (Some(0), 1),
                (Some(1), 1),
                (Some(0), 2),
                (Some(0), 2),
            ]
        );
    }

    #[test]
    fn records_of_sparse_set_pairs_have_no_column() {
        let mut world = World::new();
        assert_eq!(
            eats_apples_and_pears(&mut world, || SparseEats),
            [
                (None, 1),
                (None, 1),
                (None, 2),
                (None, 1),
                (None, 1),
                (None, 2),
                (None, 2)
            ]
        );
    }

    #[test]
    fn records_of_any_component_and_any_pair() {
        let mut world = World::new();
        world.register_component::<A>();
        world.register_component::<B>();
        let t = world.spawn_empty().id();
        let table = world.spawn((A, B)).archetype().id();
        let sparse = world.spawn(S).archetype().id();
        let mixed = world
            .spawn((A, S))
            .insert_pair(t, SparseEats)
            .insert_pair(t, Eats)
            .archetype()
            .id();

        assert_eq!(record(&world, WILDCARD, table), (Some(0), 2));
        assert_eq!(record(&world, WILDCARD, sparse), (None, 1));
        assert_eq!(record(&world, WILDCARD, mixed), (Some(0), 4));
        let index = world.archetypes().component_index();
        assert!(index.get_record(WILDCARD_PAIR, table).is_none());
        assert!(index.get_record(WILDCARD_PAIR, sparse).is_none());

        // Table components come first, so the first pair is the table pair.
        let eats_t = world.pair_id::<Eats>(t);
        let archetype = &world.archetypes()[mixed];
        let column = archetype
            .table_components()
            .position(|id| id == eats_t)
            .unwrap();
        assert_eq!(
            record(&world, WILDCARD_PAIR, mixed),
            (Some(column as u32), 2)
        );
    }

    /// Asserts that the record of each id lists exactly the live archetypes that match it, in
    /// ascending order.
    fn assert_records_match(world: &World, ids: &[ComponentId]) {
        let archetypes = world.archetypes();
        for &id in ids {
            let expected: Vec<ArchetypeId> = archetypes
                .iter()
                .filter(|archetype| {
                    archetype.matches_id(id) && !archetype.flags().contains(ArchetypeFlags::DEAD)
                })
                .map(Archetype::id)
                .collect();
            let listed = archetypes
                .component_index()
                .get(id)
                .map_or(&[][..], ComponentRecord::archetypes);
            assert_eq!(listed, &expected[..]);
            assert!(listed.windows(2).all(|pair| pair[0] < pair[1]));
        }
    }

    #[test]
    fn records_list_archetypes_in_ascending_order() {
        let mut world = World::new();
        let ids = [
            world.register_component::<A>(),
            world.register_component::<B>(),
            world.register_component::<S>(),
            world.register_component::<Eats>(),
            WILDCARD,
            WILDCARD_PAIR,
        ];
        let targets: Vec<Entity> = (0..4).map(|_| world.spawn_empty().id()).collect();
        // Archetypes are created in an order unrelated to the components they share.
        for i in [5_usize, 2, 7, 0, 3, 6, 1, 4] {
            let mut entity = world.spawn_empty();
            if i & 1 != 0 {
                entity.insert(A);
            }
            if i & 2 != 0 {
                entity.insert(B);
            }
            if i & 4 != 0 {
                entity.insert(S);
            }
            entity.insert_pair(targets[i % targets.len()], Eats);
        }
        let mut wildcards: Vec<ComponentId> = targets
            .iter()
            .map(|&t| world.components().target_wildcard(t).unwrap())
            .collect();
        wildcards.push(world.components().relationship_wildcard(ids[3]).unwrap());
        assert_records_match(&world, &ids);
        assert_records_match(&world, &wildcards);

        // Removing archetypes keeps the order.
        world.despawn(targets[1]);
        assert_records_match(&world, &ids);
    }

    #[test]
    fn since_returns_the_new_archetypes() {
        let mut world = World::new();
        let a = world.register_component::<A>();
        let old = world.spawn(A).archetype().id();
        let generation = world.archetypes().generation();
        world.spawn(B);
        let new = [
            world.spawn((A, B)).archetype().id(),
            world.spawn((A, S)).archetype().id(),
        ];

        let record = world.archetypes().component_index().get(a).unwrap();
        assert_eq!(record.since(generation), &new);
        assert_eq!(
            record.since(ArchetypeGeneration::initial()),
            &[old, new[0], new[1]]
        );
        assert!(record.since(world.archetypes().generation()).is_empty());
    }

    #[test]
    fn records_are_kept_apart_by_generation() {
        // A high id, whose entity index can be reused with a new generation once it is freed.
        let index = crate::entity::EntityIndex::from_raw_u32(LOW_COMPONENT_IDS + 1).unwrap();
        let generation = crate::entity::EntityGeneration::FIRST;
        let [old, new] = [generation, generation.after_versions(1)].map(|generation| {
            ComponentId::from_entity_unchecked(Entity::from_index_and_generation(index, generation))
        });
        let record = ArchetypeRecord {
            column: None,
            count: 1,
        };
        let mut component_index = ComponentIndex::default();
        component_index.insert(old, ArchetypeId::new(1), record);
        assert!(component_index.get(new).is_none());

        component_index.remove_archetype(old, ArchetypeId::new(1));
        assert!(!component_index.contains(old));
        component_index.insert(new, ArchetypeId::new(2), record);
        assert!(component_index.get(old).is_none());
        assert_eq!(
            component_index.get(new).unwrap().archetypes(),
            &[ArchetypeId::new(2)]
        );
    }
}
