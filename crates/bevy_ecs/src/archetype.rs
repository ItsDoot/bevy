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
//! Empty archetypes can be removed (see [`World::remove_empty_archetypes`]). Removed archetype
//! ids are reused for archetypes created later, so an [`ArchetypeId`] should not be held across
//! structural changes without checking [`Archetypes::generation`].
//!
//! Archetypes can be fetched from [`Archetypes`], which is accessible via [`World::archetypes`].
//!
//! [`Table`]: crate::storage::Table
//! [`World::archetypes`]: crate::world::World::archetypes
//! [`World::remove_empty_archetypes`]: crate::world::World::remove_empty_archetypes

use crate::{
    bundle::BundleId,
    component::{ComponentId, Components, RequiredComponentConstructor, StorageType},
    entity::{Entity, EntityLocation},
    event::{Event, EventKey},
    observer::Observers,
    storage::{ImmutableSparseSet, SparseArray, SparseSet, TableId, TableRow},
};
use alloc::{boxed::Box, vec::Vec};
use bevy_platform::collections::{hash_map::Entry, HashMap};
use core::{
    hash::Hash,
    ops::{Index, IndexMut},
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
    /// For bundles with [fragmenting](crate::relationship::Fragmentation) relationships, the id
    /// each explicit component is stored under: the pair id for fragmenting relationships, and the
    /// component's own id otherwise. `None` for other bundles.
    storage_ids: Option<Box<[ComponentId]>>,
    /// Pairs of exclusive relationships in the source archetype that this insertion replaces
    /// with a pair for a different target.
    replaced: Box<[ComponentId]>,
}

impl ArchetypeAfterBundleInsert {
    pub(crate) fn inserted(&self) -> &[ComponentId] {
        &self.inserted
    }

    /// Pairs of exclusive relationships that the insertion removes from the entity, because the
    /// bundle relates the entity to a different target.
    pub(crate) fn replaced(&self) -> &[ComponentId] {
        &self.replaced
    }

    pub(crate) fn added(&self) -> &[ComponentId] {
        // SAFETY: `added_len` is always in range `0..=inserted.len()`
        unsafe { self.inserted.get(..self.added_len).unwrap_unchecked() }
    }

    pub(crate) fn existing(&self) -> &[ComponentId] {
        // SAFETY: `added_len` is always in range `0..=inserted.len()`
        unsafe { self.inserted.get(self.added_len..).unwrap_unchecked() }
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

    /// Returns the id that the explicit component at `index`, whose id is `component_id`, is
    /// stored under. This differs from `component_id` for fragmenting relationships, which are
    /// stored under a pair id.
    ///
    /// # Safety
    /// Callers must ensure that index is always a valid bundle index for the
    /// Bundle associated with this [`BundleComponentStatus`]
    #[inline]
    unsafe fn storage_id(&self, index: usize, component_id: ComponentId) -> ComponentId {
        let _ = index;
        component_id
    }
}

impl BundleComponentStatus for ArchetypeAfterBundleInsert {
    #[inline]
    unsafe fn get_status(&self, index: usize) -> ComponentStatus {
        // SAFETY: caller has ensured index is a valid bundle index for this bundle
        unsafe { *self.bundle_status.get_unchecked(index) }
    }

    #[inline]
    unsafe fn storage_id(&self, index: usize, component_id: ComponentId) -> ComponentId {
        match &self.storage_ids {
            // SAFETY: caller has ensured index is a valid bundle index for this bundle, and
            // `storage_ids` has one entry per explicit component.
            Some(storage_ids) => unsafe { *storage_ids.get_unchecked(index) },
            None => component_id,
        }
    }
}

/// The status of each component when spawning a bundle with fragmenting relationships: every
/// component is added, and fragmenting relationships are stored under the given pair ids.
pub(crate) struct SpawnFragmentedBundleStatus<'a>(pub &'a ArchetypeAfterBundleInsert);

impl BundleComponentStatus for SpawnFragmentedBundleStatus<'_> {
    #[inline]
    unsafe fn get_status(&self, _index: usize) -> ComponentStatus {
        ComponentStatus::Added
    }

    #[inline]
    unsafe fn storage_id(&self, index: usize, component_id: ComponentId) -> ComponentId {
        // SAFETY: ensured by caller
        unsafe { self.0.storage_id(index, component_id) }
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
    /// Insertions of bundles with fragmenting relationships, keyed by bundle and by the pair id
    /// inserted for each fragmenting relationship.
    insert_fragmented_bundle:
        HashMap<BundleId, HashMap<Box<[ComponentId]>, ArchetypeAfterBundleInsert>>,
    remove_bundle: SparseArray<BundleId, Option<ArchetypeId>>,
    take_bundle: SparseArray<BundleId, Option<ArchetypeId>>,
    /// Removals of a single pair, which the source archetype contains.
    remove_pair: HashMap<ComponentId, ArchetypeId>,
}

/// Identifies one cached transition in an archetype's [`Edges`].
///
/// The destination archetype of each edge records the edge's source and key, so that the edge
/// can be removed from its source when the destination archetype is removed.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) enum EdgeKey {
    Insert(BundleId),
    InsertFragmented(BundleId, Box<[ComponentId]>),
    Remove(BundleId),
    Take(BundleId),
    RemovePair(ComponentId),
}

impl Edges {
    /// Removes the cached transition identified by `key`.
    pub(crate) fn remove_edge(&mut self, key: &EdgeKey) {
        match key {
            EdgeKey::Insert(bundle_id) => {
                self.insert_bundle.remove(*bundle_id);
            }
            EdgeKey::InsertFragmented(bundle_id, pairs) => {
                if let Some(edges) = self.insert_fragmented_bundle.get_mut(bundle_id) {
                    edges.remove(pairs);
                    if edges.is_empty() {
                        self.insert_fragmented_bundle.remove(bundle_id);
                    }
                }
            }
            EdgeKey::Remove(bundle_id) => {
                self.remove_bundle.remove(*bundle_id);
            }
            EdgeKey::Take(bundle_id) => {
                self.take_bundle.remove(*bundle_id);
            }
            EdgeKey::RemovePair(pair) => {
                self.remove_pair.remove(pair);
            }
        }
    }

    /// Checks the cache for the target archetype when removing a single pair, which the source
    /// archetype contains.
    #[inline]
    pub(crate) fn get_archetype_after_pair_remove(&self, pair: ComponentId) -> Option<ArchetypeId> {
        self.remove_pair.get(&pair).copied()
    }

    /// Returns every cached transition that leads to an archetype, along with that archetype.
    fn outgoing(&self) -> impl Iterator<Item = (EdgeKey, ArchetypeId)> + '_ {
        let insert = self
            .insert_bundle
            .iter()
            .map(|(bundle_id, after)| (EdgeKey::Insert(bundle_id), after.archetype_id));
        let insert_fragmented =
            self.insert_fragmented_bundle
                .iter()
                .flat_map(|(&bundle_id, edges)| {
                    edges.iter().map(move |(pairs, after)| {
                        (
                            EdgeKey::InsertFragmented(bundle_id, pairs.clone()),
                            after.archetype_id,
                        )
                    })
                });
        let remove = self
            .remove_bundle
            .iter()
            .filter_map(|(bundle_id, id)| id.map(|id| (EdgeKey::Remove(bundle_id), id)));
        let take = self
            .take_bundle
            .iter()
            .filter_map(|(bundle_id, id)| id.map(|id| (EdgeKey::Take(bundle_id), id)));
        let remove_pair = self
            .remove_pair
            .iter()
            .map(|(&pair, &id)| (EdgeKey::RemovePair(pair), id));
        insert
            .chain(insert_fragmented)
            .chain(remove)
            .chain(take)
            .chain(remove_pair)
    }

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

    /// Checks the cache for the result of inserting a bundle with fragmenting relationships,
    /// where `pairs` holds the pair id inserted for each of them.
    #[inline]
    pub(crate) fn get_archetype_after_fragmented_bundle_insert_internal(
        &self,
        bundle_id: BundleId,
        pairs: &[ComponentId],
    ) -> Option<&ArchetypeAfterBundleInsert> {
        self.insert_fragmented_bundle.get(&bundle_id)?.get(pairs)
    }

    /// Caches the target archetype when inserting a bundle into the source archetype.
    ///
    /// `pairs` must be empty unless the bundle has fragmenting relationships, in which case it holds
    /// the pair id inserted for each of them.
    #[inline]
    fn cache_archetype_after_bundle_insert(
        &mut self,
        bundle_id: BundleId,
        pairs: &[ComponentId],
        after: ArchetypeAfterBundleInsert,
    ) {
        if pairs.is_empty() {
            self.insert_bundle.insert(bundle_id, after);
        } else {
            self.insert_fragmented_bundle
                .entry(bundle_id)
                .or_default()
                .insert(pairs.into(), after);
        }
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
    fn cache_archetype_after_bundle_remove(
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
    fn cache_archetype_after_bundle_take(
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
    /// The archetypes with an edge leading to this archetype, and the key of that edge.
    incoming_edges: Vec<(ArchetypeId, EdgeKey)>,
    entities: Vec<ArchetypeEntity>,
    components: ImmutableSparseSet<ComponentId, ArchetypeComponentInfo>,
    /// The pair ids in `components` of each fragmenting relationship, sorted.
    relationships: ImmutableSparseSet<ComponentId, Box<[ComponentId]>>,
    pub(crate) flags: ArchetypeFlags,
    /// `false` if this archetype was removed and its id is waiting to be reused.
    alive: bool,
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
        let mut archetype_components = SparseSet::with_capacity(min_table + min_sparse);
        for (idx, component_id) in table_components.enumerate() {
            // SAFETY: We are creating an archetype that includes this component so it must exist
            let info = unsafe { components.get_info_unchecked(component_id) };
            info.update_archetype_flags(&mut flags);
            observers.update_archetype_flags(component_id, &mut flags);
            archetype_components.insert(
                component_id,
                ArchetypeComponentInfo {
                    storage_type: StorageType::Table,
                },
            );
            // NOTE: the `table_components` are sorted AND they were inserted in the `Table` in the same
            // sorted order, so the index of the `Column` in the `Table` is the same as the index of the
            // component in the `table_components` vector
            component_index
                .entry(component_id)
                .or_default()
                .insert(id, ArchetypeRecord { column: Some(idx) });
        }

        for component_id in sparse_set_components {
            // SAFETY: We are creating an archetype that includes this component so it must exist
            let info = unsafe { components.get_info_unchecked(component_id) };
            info.update_archetype_flags(&mut flags);
            observers.update_archetype_flags(component_id, &mut flags);
            archetype_components.insert(
                component_id,
                ArchetypeComponentInfo {
                    storage_type: StorageType::SparseSet,
                },
            );
            component_index
                .entry(component_id)
                .or_default()
                .insert(id, ArchetypeRecord { column: None });
        }

        let relationships = relationship_pairs(components, archetype_components.indices());
        for &relationship in relationships.indices() {
            // Observers watch the relationship of a pair.
            observers.update_archetype_flags(relationship, &mut flags);
            component_index
                .entry(relationship)
                .or_default()
                .insert(id, ArchetypeRecord { column: None });
        }

        Self {
            id,
            table_id,
            entities: Vec::new(),
            components: archetype_components.into_immutable(),
            relationships,
            edges: Default::default(),
            incoming_edges: Vec::new(),
            flags,
            alive: true,
        }
    }

    /// Creates the placeholder stored in the slot of a removed archetype.
    fn dead(id: ArchetypeId) -> Self {
        Self {
            id,
            table_id: TableId::empty(),
            entities: Vec::new(),
            components: SparseSet::new().into_immutable(),
            relationships: SparseSet::new().into_immutable(),
            edges: Default::default(),
            incoming_edges: Vec::new(),
            flags: ArchetypeFlags::empty(),
            alive: false,
        }
    }

    /// Returns `false` if this archetype has been removed and its slot is waiting to be reused.
    ///
    /// A removed archetype has no components and no entities.
    #[inline]
    pub fn is_alive(&self) -> bool {
        self.alive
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
            .map(|(id, _)| *id)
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
            .map(|(id, _)| *id)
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
    /// For a [fragmenting](crate::relationship::Fragmentation) relationship, this returns `true`
    /// if the archetype contains a pair of the relationship with any target.
    #[inline]
    pub fn contains(&self, component_id: ComponentId) -> bool {
        self.components.contains(component_id) || self.relationships.contains(component_id)
    }

    /// Gets the type of storage where a component in the archetype can be found.
    /// Returns `None` if the component is not part of the archetype.
    /// This runs in `O(1)` time.
    ///
    /// For a [fragmenting](crate::relationship::Fragmentation) relationship, this returns the
    /// storage type of its pairs if the archetype contains a pair of the relationship.
    #[inline]
    pub fn get_storage_type(&self, component_id: ComponentId) -> Option<StorageType> {
        match self.components.get(component_id) {
            Some(info) => Some(info.storage_type),
            None => self
                .relationships
                .contains(component_id)
                .then_some(StorageType::Table),
        }
    }

    /// Returns the pair ids in this archetype of the fragmenting relationship `relationship`,
    /// sorted. Returns an empty slice if there are none.
    ///
    /// See [`ComponentId::is_pair`].
    #[inline]
    pub fn pairs_of(&self, relationship: ComponentId) -> &[ComponentId] {
        self.relationships
            .get(relationship)
            .map_or(&[], |pairs| &pairs[..])
    }

    /// Returns the fragmenting relationships that have pairs in this archetype.
    #[inline]
    pub fn relationships(&self) -> &[ComponentId] {
        self.relationships.indices()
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

/// A position in the history of archetype and table creations and removals of an [`Archetypes`]
/// collection.
///
/// This is used in archetype update methods to limit archetype updates to the
/// changes made since the last time the method ran.
#[derive(Debug, Copy, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct ArchetypeGeneration(pub(crate) u64);

impl ArchetypeGeneration {
    /// The start of the history, before any archetype was created.
    #[inline]
    pub const fn initial() -> Self {
        ArchetypeGeneration(0)
    }
}

/// A change to the set of archetypes and tables in an [`Archetypes`] collection.
#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub(crate) enum ArchetypeChange {
    /// An archetype was created, possibly reusing the id of a removed one.
    Created(ArchetypeId),
    /// An archetype was removed. Its id may be reused by a later [`ArchetypeChange::Created`].
    Removed(ArchetypeId),
    /// A table was removed. Its id may be reused by a table created later.
    TableRemoved(TableId),
}

/// The fewest changes kept in the history before old entries are discarded.
const MIN_CHANGE_HISTORY: usize = 1024;

#[derive(Hash, PartialEq, Eq)]
struct ArchetypeComponents {
    table_components: Box<[ComponentId]>,
    sparse_set_components: Box<[ComponentId]>,
}

/// Maps a [`ComponentId`] to the list of [`Archetypes`]([`Archetype`]) that contain the [`Component`](crate::component::Component),
/// along with an [`ArchetypeRecord`] which contains some metadata about how the component is stored in the archetype.
pub type ComponentIndex = HashMap<ComponentId, HashMap<ArchetypeId, ArchetypeRecord>>;

/// The backing store of all [`Archetype`]s within a [`World`].
///
/// For more information, see the *[module level documentation]*.
///
/// [`World`]: crate::world::World
/// [module level documentation]: crate::archetype
pub struct Archetypes {
    pub(crate) archetypes: Vec<Archetype>,
    /// Ids of removed archetypes, waiting to be reused.
    free: Vec<ArchetypeId>,
    /// find the archetype id by the archetype's components
    by_components: HashMap<ArchetypeComponents, ArchetypeId>,
    /// find all the archetypes that contain a component
    pub(crate) by_component: ComponentIndex,
    /// The number of live archetypes that use each table, indexed by [`TableId`].
    table_archetype_counts: Vec<u32>,
    /// Recent archetype and table creations and removals, oldest first.
    changes: Vec<ArchetypeChange>,
    /// The generation of `changes[0]`.
    changes_start: u64,
    /// The generation just after the most recent removal.
    last_removal: ArchetypeGeneration,
}

/// Metadata about how a component is stored in an [`Archetype`].
pub struct ArchetypeRecord {
    /// Index of the component in the archetype's [`Table`](crate::storage::Table),
    /// or None if the component is a sparse set component.
    #[expect(
        dead_code,
        reason = "Currently unused, but planned to be used to implement a component index to improve performance of fragmenting relations."
    )]
    pub(crate) column: Option<usize>,
}

impl Archetypes {
    pub(crate) fn new() -> Self {
        let mut archetypes = Archetypes {
            archetypes: Vec::new(),
            free: Vec::new(),
            by_components: Default::default(),
            by_component: Default::default(),
            table_archetype_counts: Vec::new(),
            changes: Vec::new(),
            changes_start: 0,
            last_removal: ArchetypeGeneration::initial(),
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

    /// Returns the "generation", a handle to the current position in the history of archetype
    /// creations and removals.
    ///
    /// The generation changes whenever an archetype or table is created or removed.
    #[inline]
    pub fn generation(&self) -> ArchetypeGeneration {
        ArchetypeGeneration(self.changes_start + self.changes.len() as u64)
    }

    /// Returns the generation just after the most recent archetype or table removal.
    ///
    /// Archetype and table ids recorded before this generation may since have been reused.
    #[inline]
    pub fn last_removal_generation(&self) -> ArchetypeGeneration {
        self.last_removal
    }

    /// Returns the archetype and table changes made since `generation`, oldest first.
    ///
    /// Returns `None` if some of those changes are no longer recorded. The caller must then
    /// rebuild whatever it derived from the archetypes from scratch.
    #[inline]
    pub(crate) fn changes_since(
        &self,
        generation: ArchetypeGeneration,
    ) -> Option<&[ArchetypeChange]> {
        let offset = generation.0.checked_sub(self.changes_start)?;
        self.changes.get(offset as usize..)
    }

    fn push_change(&mut self, change: ArchetypeChange) {
        // Old history is only needed by stale caches, which can rebuild in time linear in the
        // number of archetypes. Keeping history proportional to that number bounds memory use
        // while keeping rebuilds rare.
        let limit = MIN_CHANGE_HISTORY.max(2 * self.len());
        if self.changes.len() >= limit {
            let discard = self.changes.len() / 2;
            self.changes.drain(..discard);
            self.changes_start += discard as u64;
        }
        self.changes.push(change);
    }

    /// Fetches the total number of [`Archetype`]s within the world.
    ///
    /// Removed archetypes are not counted.
    #[inline]
    #[expect(
        clippy::len_without_is_empty,
        reason = "The empty archetype always exists"
    )]
    pub fn len(&self) -> usize {
        self.archetypes.len() - self.free.len()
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
    ///
    /// Removed archetypes are skipped.
    #[inline]
    pub fn iter(&self) -> impl Iterator<Item = &Archetype> {
        self.archetypes.iter().filter(|archetype| archetype.alive)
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
        let id = match self.by_components.entry(archetype_identity) {
            Entry::Occupied(occupied) => return (*occupied.get(), false),
            Entry::Vacant(vacant) => {
                let ArchetypeComponents {
                    table_components,
                    sparse_set_components,
                } = vacant.key();
                let id = self
                    .free
                    .pop()
                    .unwrap_or_else(|| ArchetypeId::new(archetypes.len()));
                let archetype = Archetype::new(
                    components,
                    component_index,
                    observers,
                    id,
                    table_id,
                    table_components.iter().copied(),
                    sparse_set_components.iter().copied(),
                );
                if id.index() == archetypes.len() {
                    archetypes.push(archetype);
                } else {
                    archetypes[id.index()] = archetype;
                }
                vacant.insert(id);
                id
            }
        };
        let table_index = table_id.as_usize();
        if table_index >= self.table_archetype_counts.len() {
            self.table_archetype_counts.resize(table_index + 1, 0);
        }
        self.table_archetype_counts[table_index] += 1;
        self.push_change(ArchetypeChange::Created(id));
        (id, true)
    }

    /// Removes an empty archetype, making its id available for reuse.
    ///
    /// All cached edges leading to or from the archetype are removed.
    ///
    /// Returns the archetype's table if no remaining archetype uses it. The caller must remove that
    /// table and then call [`Archetypes::table_removed`].
    ///
    /// # Panics
    /// Panics if `id` is [`ArchetypeId::EMPTY`], if the archetype was already removed, or if it
    /// contains entities.
    pub(crate) fn remove(&mut self, id: ArchetypeId) -> Option<TableId> {
        assert_ne!(
            id,
            ArchetypeId::EMPTY,
            "the empty archetype cannot be removed"
        );
        let archetype = &self.archetypes[id.index()];
        assert!(archetype.alive, "archetype {id:?} was already removed");
        assert!(
            archetype.is_empty(),
            "archetype {id:?} cannot be removed while it contains entities"
        );

        let archetype = core::mem::replace(&mut self.archetypes[id.index()], Archetype::dead(id));

        self.by_components.remove(&ArchetypeComponents {
            table_components: archetype.table_components().collect(),
            sparse_set_components: archetype.sparse_set_components().collect(),
        });
        for component_id in archetype
            .iter_components()
            .chain(archetype.relationships().iter().copied())
        {
            if let Some(archetypes) = self.by_component.get_mut(&component_id) {
                archetypes.remove(&id);
                if archetypes.is_empty() {
                    self.by_component.remove(&component_id);
                }
            }
        }

        // Edges leading here would now point at a removed (or reused) id.
        for (source, key) in &archetype.incoming_edges {
            if *source != id {
                self.archetypes[source.index()].edges.remove_edge(key);
            }
        }
        // Our outgoing edges are dropped with us, so their destinations must forget them.
        for (key, destination) in archetype.edges.outgoing() {
            if destination != id {
                self.archetypes[destination.index()]
                    .incoming_edges
                    .retain(|(source, k)| !(*source == id && *k == key));
            }
        }

        self.free.push(id);
        self.push_change(ArchetypeChange::Removed(id));
        self.last_removal = self.generation();

        let table_id = archetype.table_id;
        let count = &mut self.table_archetype_counts[table_id.as_usize()];
        *count -= 1;
        (*count == 0 && table_id != TableId::empty()).then_some(table_id)
    }

    /// Records that the table returned by [`Archetypes::remove`] has been removed.
    pub(crate) fn table_removed(&mut self, table_id: TableId) {
        self.push_change(ArchetypeChange::TableRemoved(table_id));
        self.last_removal = self.generation();
    }

    /// Records the edge `source -> destination` in the destination's list of incoming edges.
    fn record_incoming_edge(
        &mut self,
        source: ArchetypeId,
        key: EdgeKey,
        destination: Option<ArchetypeId>,
    ) {
        if let Some(destination) = destination
            && destination != source
        {
            self.archetypes[destination.index()]
                .incoming_edges
                .push((source, key));
        }
    }

    /// Caches the target archetype when inserting a bundle into the source archetype.
    ///
    /// `pairs` must be empty unless the bundle has fragmenting relationships, in which case it holds
    /// the pair id inserted for each of them, and `storage_ids` holds the id each explicit
    /// component is stored under.
    pub(crate) fn cache_archetype_after_bundle_insert(
        &mut self,
        source: ArchetypeId,
        bundle_id: BundleId,
        pairs: &[ComponentId],
        archetype_id: ArchetypeId,
        bundle_status: impl Into<Box<[ComponentStatus]>>,
        required_components: impl Into<Box<[RequiredComponentConstructor]>>,
        mut added: Vec<ComponentId>,
        existing: Vec<ComponentId>,
        storage_ids: Option<Box<[ComponentId]>>,
        replaced: Vec<ComponentId>,
    ) {
        let added_len = added.len();
        // Make sure `extend` doesn't over-reserve, since the conversion to `Box<[_]>` would reallocate to shrink.
        added.reserve_exact(existing.len());
        added.extend(existing);
        let after = ArchetypeAfterBundleInsert {
            archetype_id,
            bundle_status: bundle_status.into(),
            required_components: required_components.into(),
            added_len,
            inserted: added.into(),
            storage_ids,
            replaced: replaced.into(),
        };
        self.archetypes[source.index()]
            .edges
            .cache_archetype_after_bundle_insert(bundle_id, pairs, after);
        let key = if pairs.is_empty() {
            EdgeKey::Insert(bundle_id)
        } else {
            EdgeKey::InsertFragmented(bundle_id, pairs.into())
        };
        self.record_incoming_edge(source, key, Some(archetype_id));
    }

    /// Caches the target archetype when removing a bundle from the source archetype.
    pub(crate) fn cache_archetype_after_bundle_remove(
        &mut self,
        source: ArchetypeId,
        bundle_id: BundleId,
        archetype_id: Option<ArchetypeId>,
    ) {
        self.archetypes[source.index()]
            .edges
            .cache_archetype_after_bundle_remove(bundle_id, archetype_id);
        self.record_incoming_edge(source, EdgeKey::Remove(bundle_id), archetype_id);
    }

    /// Caches the target archetype when removing a single pair, which the source archetype
    /// contains. Since the pair is in the source archetype, the edge is dropped along with it
    /// before the pair id can be reused.
    pub(crate) fn cache_archetype_after_pair_remove(
        &mut self,
        source: ArchetypeId,
        pair: ComponentId,
        archetype_id: ArchetypeId,
    ) {
        debug_assert!(self.archetypes[source.index()].contains(pair));
        self.archetypes[source.index()]
            .edges
            .remove_pair
            .insert(pair, archetype_id);
        self.record_incoming_edge(source, EdgeKey::RemovePair(pair), Some(archetype_id));
    }

    /// Caches the target archetype when taking a bundle from the source archetype.
    pub(crate) fn cache_archetype_after_bundle_take(
        &mut self,
        source: ArchetypeId,
        bundle_id: BundleId,
        archetype_id: Option<ArchetypeId>,
    ) {
        self.archetypes[source.index()]
            .edges
            .cache_archetype_after_bundle_take(bundle_id, archetype_id);
        self.record_incoming_edge(source, EdgeKey::Take(bundle_id), archetype_id);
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

    pub(crate) fn update_flags(
        &mut self,
        component_id: ComponentId,
        flags: ArchetypeFlags,
        set: bool,
    ) {
        if let Some(archetypes) = self.by_component.get(&component_id) {
            for archetype_id in archetypes.keys() {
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

/// Groups the pair ids in `component_ids` by their relationship.
pub(crate) fn relationship_pairs(
    components: &Components,
    component_ids: &[ComponentId],
) -> ImmutableSparseSet<ComponentId, Box<[ComponentId]>> {
    let mut relationships = SparseSet::<ComponentId, Vec<ComponentId>>::new();
    for &id in component_ids {
        if let Some((relationship, _)) = components.get_pair(id) {
            relationships
                .get_or_insert_with(relationship, Vec::new)
                .push(id);
        }
    }
    let mut result = SparseSet::with_capacity(relationships.len());
    for (&relationship, pairs) in relationships.iter() {
        let mut pairs = pairs.clone();
        pairs.sort_unstable();
        result.insert(relationship, pairs.into_boxed_slice());
    }
    result.into_immutable()
}

#[cfg(test)]
mod tests {
    use crate::{
        archetype::ArchetypeId,
        component::Component,
        query::{QueryState, With},
        world::World,
    };
    use alloc::vec::Vec;

    #[derive(Component, Debug, PartialEq, Eq, Clone, Copy)]
    struct A(u32);
    #[derive(Component, Debug, PartialEq, Eq, Clone, Copy)]
    struct B(u32);
    #[derive(Component, Debug, PartialEq, Eq, Clone, Copy)]
    #[component(storage = "SparseSet")]
    struct S(u32);

    #[test]
    fn remove_empty_archetypes_reuses_ids() {
        let mut world = World::new();
        let e = world.spawn((A(1), B(1))).id();
        let removed_id = world.entity(e).location().archetype_id;
        world.despawn(e);

        let before = world.archetypes().len();
        assert_eq!(world.remove_empty_archetypes(), 1);
        assert_eq!(world.archetypes().len(), before - 1);
        assert!(!world.archetypes()[removed_id].is_alive());
        assert!(world
            .archetypes()
            .iter()
            .all(|archetype| archetype.id() != removed_id));

        let e = world.spawn(B(2)).id();
        assert_eq!(world.entity(e).location().archetype_id, removed_id);
        assert_eq!(world.get::<B>(e), Some(&B(2)));
        assert_eq!(world.get::<A>(e), None);
    }

    #[test]
    fn empty_archetype_is_kept() {
        let mut world = World::new();
        world.spawn_empty();
        world.remove_empty_archetypes();
        assert!(world.archetypes()[ArchetypeId::EMPTY].is_alive());
    }

    fn check_query_after_reuse(storage_sparse: bool) {
        let mut world = World::new();
        let mut dense = world.query::<&A>();
        let mut archetypal = world.query_filtered::<&A, With<S>>();

        let e1 = if storage_sparse {
            world.spawn((A(1), S(1))).id()
        } else {
            world.spawn((A(1), B(1))).id()
        };
        assert_eq!(dense.iter(&world).collect::<Vec<_>>(), [&A(1)]);
        assert_eq!(
            archetypal.iter(&world).count(),
            if storage_sparse { 1 } else { 0 }
        );

        world.despawn(e1);
        world.remove_empty_archetypes();

        // These reuse the removed archetype and table ids for different component sets.
        world.spawn(B(2));
        world.spawn(S(3));
        let e4 = world.spawn((A(4), S(4))).id();

        assert_eq!(dense.iter(&world).collect::<Vec<_>>(), [&A(4)]);
        assert_eq!(archetypal.iter(&world).collect::<Vec<_>>(), [&A(4)]);
        assert!(dense.get(&world, e4).is_ok());
        assert_eq!(
            world.query::<&B>().iter(&world).collect::<Vec<_>>(),
            [&B(2)]
        );
    }

    #[test]
    fn query_state_forgets_removed_archetypes() {
        check_query_after_reuse(false);
        check_query_after_reuse(true);
    }

    #[test]
    #[should_panic(expected = "was not updated after an archetype was removed")]
    fn stale_query_state_panics() {
        let mut world = World::new();
        let e = world.spawn(A(1)).id();
        let state = QueryState::<&A>::new(&mut world);
        world.despawn(e);
        world.remove_empty_archetypes();
        let _ = state.query_manual(&world).iter().count();
    }

    #[test]
    fn edges_to_removed_archetypes_are_dropped() {
        let mut world = World::new();
        let e = world.spawn(A(1)).id();
        world.entity_mut(e).insert(B(1));
        let ab = world.entity(e).location().archetype_id;
        world.entity_mut(e).remove::<B>();
        world.entity_mut(e).insert(S(1));
        world.entity_mut(e).remove::<S>();
        // `ab` and the archetype with `S` are now empty; the `A` archetype has edges to both.
        world.remove_empty_archetypes();
        assert!(!world.archetypes()[ab].is_alive());

        // Fill the removed slots with unrelated archetypes.
        world.spawn((B(9), S(9)));
        world.spawn(S(8));

        world.entity_mut(e).insert(B(2));
        assert_eq!(world.get::<A>(e), Some(&A(1)));
        assert_eq!(world.get::<B>(e), Some(&B(2)));
        assert_eq!(world.get::<S>(e), None);
        world.entity_mut(e).remove::<B>();
        assert_eq!(world.get::<B>(e), None);
        assert_eq!(world.get::<A>(e), Some(&A(1)));
    }

    #[test]
    fn query_state_rebuilds_after_history_is_truncated() {
        let mut world = World::new();
        let mut state = world.query::<&A>();
        let kept = world.spawn(A(0)).id();
        assert_eq!(state.iter(&world).count(), 1);

        // Create and remove many archetypes so the change history is truncated.
        for i in 0..1500 {
            let e = world.spawn((A(i), B(i))).id();
            world.entity_mut(e).insert(S(i));
            world.despawn(e);
            world.remove_empty_archetypes();
        }
        let e = world.spawn((A(7), S(7))).id();
        assert!(world
            .archetypes()
            .changes_since(state.archetype_generation)
            .is_none());

        let mut found = state.iter(&world).copied().collect::<Vec<_>>();
        found.sort_by_key(|a| a.0);
        assert_eq!(found, [A(0), A(7)]);
        assert!(state.get(&world, kept).is_ok());
        assert!(state.get(&world, e).is_ok());
    }
}
