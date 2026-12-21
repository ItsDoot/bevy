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
//! # Lifetime
//!
//! An archetype is created the first time an entity gets its set of components, and stays when
//! it becomes empty. It is freed when one of its components can never be stored again: when the
//! component is unregistered, or when the target of one of its pairs is despawned. Freeing
//! removes the archetype from the component index and from the edges of the archetype graph,
//! and frees its table if no other archetype stores its components in it.
//!
//! The slot of a freed archetype holds a vacant archetype, without components, entities or
//! edges, so that indexing [`Archetypes`] by an [`ArchetypeId`] never fails. [`Archetypes::iter`]
//! and [`Archetypes::len`] skip vacant slots. The next archetype that is created reuses the slot
//! and its id, and the next table that is created reuses the slot of a freed table.
//!
//! Because ids are reused, an [`ArchetypeId`] alone does not tell whether it still names the
//! same archetype. [`Archetypes::generation`] counts the archetypes created and the batches of
//! archetypes freed, and each archetype keeps the [`ArchetypeGeneration`] it was created at.
//! An id taken at a generation still names the same archetype as long as
//! [`Archetypes::last_removal`] is not greater than that generation. Query states use this to
//! find the archetypes created since their last update, and to drop the archetypes that were
//! freed since then.
//!
//! Archetypes can be fetched from [`Archetypes`], which is accessible via [`World::archetypes`].
//!
//! [`Table`]: crate::storage::Table
//! [`World::archetypes`]: crate::world::World::archetypes

use crate::{
    bundle::BundleId,
    component::{
        ComponentId, ComponentInfo, ComponentKind, ComponentMap, Components, DenseComponentMap,
        ImmutableDenseComponentMap, RequiredComponentConstructor, StorageType, WILDCARD,
        WILDCARD_PAIR,
    },
    entity::{Entity, EntityLocation},
    event::{Event, EventKey},
    observer::Observers,
    storage::{SparseArray, TableId, TableRow, Tables},
};
use alloc::{boxed::Box, vec::Vec};
use bevy_platform::collections::{hash_map::Entry, HashMap, HashSet};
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
    /// The edges of other archetypes that lead to this one, so that they can be removed when
    /// this archetype is freed.
    incoming: Vec<EdgeRef>,
}

/// An edge of the archetype `from` that leads to the archetype holding the ref.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct EdgeRef {
    from: ArchetypeId,
    bundle: BundleId,
    kind: EdgeKind,
}

/// Which of the maps of [`Edges`] an edge is in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum EdgeKind {
    Insert,
    Remove,
    Take,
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
    fn cache_archetype_after_bundle_insert(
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

    /// Removes the cached edge of `bundle` in the map `kind`.
    fn remove(&mut self, bundle: BundleId, kind: EdgeKind) {
        match kind {
            EdgeKind::Insert => drop(self.insert_bundle.remove(bundle)),
            EdgeKind::Remove => drop(self.remove_bundle.remove(bundle)),
            EdgeKind::Take => drop(self.take_bundle.remove(bundle)),
        }
    }

    /// Returns the archetypes that the cached edges lead to. An archetype may be returned more
    /// than once.
    fn targets(&self) -> impl Iterator<Item = ArchetypeId> + '_ {
        self.insert_bundle
            .values()
            .map(|edge| edge.archetype_id)
            .chain(self.remove_bundle.values().flatten().copied())
            .chain(self.take_bundle.values().flatten().copied())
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
        /// The archetype was freed, and its slot holds no archetype.
        const VACANT = (1 << 10);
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
    /// The value of [`Archetypes::generation`] when the archetype was created.
    generation: ArchetypeGeneration,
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
        generation: ArchetypeGeneration,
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
                generation,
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
                generation,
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
                generation,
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
            generation,
            table_id,
            entities: Vec::new(),
            components: archetype_components.into_immutable(),
            wildcards: archetype_wildcards.into_immutable(),
            edges: Default::default(),
            flags,
        }
    }

    /// The archetype that holds the slot `id` of a freed archetype: it has no components, no
    /// edges and no entities.
    fn vacant(id: ArchetypeId, generation: ArchetypeGeneration) -> Self {
        Self {
            id,
            generation,
            table_id: TableId::empty(),
            edges: Default::default(),
            entities: Vec::new(),
            components: DenseComponentMap::with_capacity(0).into_immutable(),
            wildcards: DenseComponentMap::with_capacity(0).into_immutable(),
            flags: ArchetypeFlags::VACANT,
        }
    }

    /// Returns `true` if the archetype was freed, and its slot holds no archetype.
    #[inline]
    pub(crate) fn is_vacant(&self) -> bool {
        self.flags.contains(ArchetypeFlags::VACANT)
    }

    /// Fetches the ID for the archetype.
    #[inline]
    pub fn id(&self) -> ArchetypeId {
        self.id
    }

    /// Fetches the value of [`Archetypes::generation`] when the archetype was created.
    ///
    /// Archetype ids are reused once their archetype is freed, so an [`ArchetypeId`] names the
    /// same archetype only as long as the generation of its slot stays the same.
    #[inline]
    pub fn generation(&self) -> ArchetypeGeneration {
        self.generation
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

/// A point in the history of an [`Archetypes`] collection.
///
/// The counter goes up by one for every archetype created, and by one for every batch of
/// archetypes freed. Each archetype stores the generation it was created at, see
/// [`Archetype::generation`]. Archetype update methods use it to find the archetypes created
/// since the last time they ran, and to notice that archetypes were freed since then.
#[derive(Debug, Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ArchetypeGeneration(pub(crate) u64);

impl ArchetypeGeneration {
    /// The generation before the first archetype.
    #[inline]
    pub const fn initial() -> Self {
        ArchetypeGeneration(0)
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
/// record lists the archetypes in creation order, each with an [`ArchetypeRecord`] that says
/// where the id is in the archetype. Archetype ids are reused, so creation order is not id
/// order.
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
/// Archetypes that are freed because one of their components was unregistered are removed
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
    pub fn get_record(&self, id: ComponentId, archetype: &Archetype) -> Option<&ArchetypeRecord> {
        self.get(id)?.get(archetype)
    }

    /// Adds `archetype`, created at `generation`, to the record of `id`.
    ///
    /// # Panics
    /// If the record already lists an archetype created at or after `generation`.
    pub(crate) fn insert(
        &mut self,
        id: ComponentId,
        archetype: ArchetypeId,
        generation: ArchetypeGeneration,
        record: ArchetypeRecord,
    ) {
        let component_record = self.records.get_or_insert_with(id, Default::default);
        assert!(
            component_record
                .generations
                .last()
                .is_none_or(|&last| last < generation),
            "archetypes must be added to the component index in creation order"
        );
        component_record.archetypes.push(archetype);
        component_record.generations.push(generation);
        component_record.records.push(record);
    }

    /// Removes `archetype`, created at `generation`, from the record of `id`, and removes the
    /// record if it becomes empty.
    pub(crate) fn remove_archetype(
        &mut self,
        id: ComponentId,
        archetype: ArchetypeId,
        generation: ArchetypeGeneration,
    ) {
        let Some(component_record) = self.records.get_mut(id) else {
            return;
        };
        if let Some(position) = component_record.position(archetype, generation) {
            component_record.archetypes.remove(position);
            component_record.generations.remove(position);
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

/// The archetypes that match one id, in creation order. See [`ComponentIndex`].
///
/// A record is never empty: the index drops it when its last archetype is removed.
#[derive(Debug, Default)]
pub struct ComponentRecord {
    archetypes: Vec<ArchetypeId>,
    /// The generation of each archetype, parallel to `archetypes` and increasing.
    generations: Vec<ArchetypeGeneration>,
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

    /// Returns the archetypes that match the id, in creation order.
    #[inline]
    pub fn archetypes(&self) -> &[ArchetypeId] {
        &self.archetypes
    }

    /// Iterates over the archetypes that match the id, in creation order, with where the id is
    /// in each.
    #[inline]
    pub fn iter(&self) -> impl ExactSizeIterator<Item = (ArchetypeId, &ArchetypeRecord)> + '_ {
        self.archetypes.iter().copied().zip(self.records.iter())
    }

    /// Returns where the id is in `archetype`, or `None` if `archetype` does not match it.
    #[inline]
    pub fn get(&self, archetype: &Archetype) -> Option<&ArchetypeRecord> {
        let position = self.position(archetype.id(), archetype.generation())?;
        self.records.get(position)
    }

    /// Returns the position of `archetype`, created at `generation`, in the record.
    #[inline]
    fn position(&self, archetype: ArchetypeId, generation: ArchetypeGeneration) -> Option<usize> {
        let position = self.generations.binary_search(&generation).ok()?;
        (self.archetypes[position] == archetype).then_some(position)
    }

    /// Returns the archetypes that match the id and were created at or after `generation`, in
    /// creation order.
    #[inline]
    pub fn since(&self, generation: ArchetypeGeneration) -> &[ArchetypeId] {
        let start = self
            .generations
            .partition_point(|&created| created < generation);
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
    /// The archetypes by id. The slot of a freed archetype holds a vacant archetype.
    pub(crate) archetypes: Vec<Archetype>,
    /// The slots of freed archetypes, given to new archetypes before new slots are added.
    free: Vec<ArchetypeId>,
    /// The live archetypes, in creation order.
    by_generation: Vec<ArchetypeId>,
    /// The generation the next archetype is created at, see [`ArchetypeGeneration`].
    next_generation: ArchetypeGeneration,
    /// The generation right after the last batch of archetypes was freed.
    last_removal: ArchetypeGeneration,
    /// find the archetype id by the archetype's components
    by_components: HashMap<ArchetypeComponents, ArchetypeId>,
    /// find all the archetypes that contain a component
    pub(crate) by_component: ComponentIndex,
    /// See [`Archetypes::traversal_generations`].
    pub(crate) traversal: TraversalGenerations,
}

/// Counters of the structural changes to the entities that may be the targets of pairs of
/// [`Traversable`](crate::component::Traversable) relationships. See
/// [`Archetypes::traversal_generations`].
///
/// Each counter only changes; compare it with an earlier value to find out whether such a change
/// happened since.
#[derive(Debug, Default)]
pub struct TraversalGenerations {
    any: u32,
    /// Ids that a target gained or lost, with the wildcards of such pairs, and [`WILDCARD`].
    /// Only ids in `watched` are counted.
    ids: HashMap<ComponentId, u32>,
    /// The ids whose counters a traversal term compares. Ids are never removed.
    watched: HashSet<ComponentId>,
    /// The number of times [`World::clear_entities`](crate::world::World::clear_entities)
    /// ran, which every counter includes.
    clears: u32,
}

impl TraversalGenerations {
    /// Changes when a target changes archetype or is despawned.
    #[inline]
    pub fn any(&self) -> u32 {
        self.any
    }

    /// Changes when a target that changes archetype gains or loses `id`. For a wildcard `(R, *)`,
    /// `(*, T)` or `(*, *)`, when it gains or loses a pair that the wildcard matches. For
    /// [`WILDCARD`], when any target changes archetype. For `(R, *)` of a traversable `R`, also
    /// when a target of a pair of `R` is despawned. Every id's counter changes when
    /// [`World::clear_entities`](crate::world::World::clear_entities) runs.
    ///
    /// Only the ids that a traversal term watches are counted: the counter of another id
    /// changes only with `clear_entities`.
    #[inline]
    pub fn id(&self, id: ComponentId) -> u32 {
        self.ids
            .get(&id)
            .copied()
            .unwrap_or(0)
            .wrapping_add(self.clears)
    }

    /// Counts the changes to `id` from now on, for a traversal term that compares its counter.
    pub(crate) fn watch(&mut self, id: ComponentId) {
        self.watched.insert(id);
    }

    /// Records that every entity was despawned and the component entities respawned without
    /// their changes being noted: every counter changes.
    pub(crate) fn note_clear(&mut self) {
        self.any = self.any.wrapping_add(1);
        self.clears = self.clears.wrapping_add(1);
    }

    /// Records that `entity` moved from the archetype `old` to `new`, if it may be a target.
    #[inline]
    pub(crate) fn note_move(
        &mut self,
        components: &Components,
        entity: Entity,
        old: &Archetype,
        new: &Archetype,
    ) {
        if components.is_traversable_target(entity) {
            self.record_move(components, old, new);
        }
    }

    #[cold]
    fn record_move(&mut self, components: &Components, old: &Archetype, new: &Archetype) {
        self.any = self.any.wrapping_add(1);
        if self.watched.is_empty() {
            return;
        }
        self.bump(WILDCARD);
        for (from, to) in [(old, new), (new, old)] {
            for &id in from.components() {
                if to.contains(id) {
                    continue;
                }
                self.bump(id);
                if let Some(ComponentKind::Pair {
                    relationship,
                    target,
                    ..
                }) = components.get_info(id).map(ComponentInfo::kind)
                {
                    let wildcards = [
                        components.relationship_wildcard(relationship),
                        components.target_wildcard(target),
                        Some(WILDCARD_PAIR),
                    ];
                    for wildcard in wildcards.into_iter().flatten() {
                        self.bump(wildcard);
                    }
                }
            }
        }
    }

    /// Records that `entity` is despawned, if it may be a target: bumps `(R, *)` for each
    /// traversable relationship `R` with a pair that targets it. Call it before the pairs that
    /// target `entity` are unregistered.
    #[inline]
    pub(crate) fn note_despawn(&mut self, components: &Components, entity: Entity) {
        if components.is_traversable_target(entity) {
            self.record_despawn(components, entity);
        }
    }

    #[cold]
    fn record_despawn(&mut self, components: &Components, entity: Entity) {
        self.any = self.any.wrapping_add(1);
        for &pair in components.pairs_of_target(entity) {
            let Some((relationship, _)) = components.pair_parts(pair) else {
                continue;
            };
            if components.is_traversable(relationship)
                && let Some(wildcard) = components.relationship_wildcard(relationship)
            {
                self.bump(wildcard);
            }
        }
    }

    fn bump(&mut self, id: ComponentId) {
        if !self.watched.contains(&id) {
            return;
        }
        let generation = self.ids.entry(id).or_default();
        *generation = generation.wrapping_add(1);
    }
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
            free: Vec::new(),
            by_generation: Vec::new(),
            next_generation: ArchetypeGeneration::initial(),
            last_removal: ArchetypeGeneration::initial(),
            by_components: Default::default(),
            by_component: Default::default(),
            traversal: TraversalGenerations::default(),
        };
        // SAFETY: Empty archetype has no components
        unsafe {
            archetypes.insert(
                &Components::default(),
                &Observers::default(),
                TableId::empty(),
                Vec::new(),
                Vec::new(),
            );
        }
        archetypes
    }

    /// Returns the current "generation", the point in the history of the archetypes that the
    /// next archetype is created at.
    ///
    /// Pass it to [`Self::created_since`] or [`ComponentRecord::since`] to find the archetypes
    /// created since it was taken, and compare it with [`Self::last_removal`] to find out
    /// whether archetypes were freed since then.
    #[inline]
    pub fn generation(&self) -> ArchetypeGeneration {
        self.next_generation
    }

    /// Returns the generation right after the last batch of archetypes was freed, or
    /// [`ArchetypeGeneration::initial`] if none was. A generation taken before it, that is a
    /// smaller one, may name archetypes that were freed, and whose ids were reused since.
    #[inline]
    pub fn last_removal(&self) -> ArchetypeGeneration {
        self.last_removal
    }

    /// Returns a counter that changes whenever an entity that may be the target of a pair of a
    /// [`Traversable`](crate::component::Traversable) relationship changes archetype or is
    /// despawned. Shorthand for `self.traversal_generations().any()`.
    #[inline]
    pub fn traversal_generation(&self) -> u32 {
        self.traversal.any
    }

    /// Returns the counters that tell traversal terms which structural changes happened to the
    /// targets of pairs of [`Traversable`](crate::component::Traversable) relationships.
    ///
    /// Traversal terms such as [`Up<D, Pair<R>>`](crate::query::Up) cache, per table, the
    /// ancestor they read from. Each ancestor is such a target, so the cache is valid while no
    /// target of a pair of the relationship is despawned, and no target gains or loses a
    /// component the cached results depend on. Freed tables (see [`Self::last_removal`]) only
    /// invalidate their own slots.
    ///
    /// Only the ids that such terms watch are counted per id. A term watches its ids when its
    /// state is created with the world; one created without it compares
    /// [`TraversalGenerations::any`] instead.
    #[inline]
    pub fn traversal_generations(&self) -> &TraversalGenerations {
        &self.traversal
    }

    /// Returns the live archetypes created at or after `generation`, in creation order.
    #[inline]
    pub fn created_since(&self, generation: ArchetypeGeneration) -> &[ArchetypeId] {
        let start = self
            .by_generation
            .partition_point(|&id| self.archetypes[id.index()].generation < generation);
        &self.by_generation[start..]
    }

    /// Fetches the number of live [`Archetype`]s within the world. Freed archetypes are not
    /// counted.
    #[inline]
    #[expect(
        clippy::len_without_is_empty,
        reason = "The empty archetype is never freed"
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

    /// Returns a read-only iterator over all live archetypes.
    #[inline]
    pub fn iter(&self) -> impl Iterator<Item = &Archetype> {
        self.archetypes
            .iter()
            .filter(|archetype| !archetype.is_vacant())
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
        tables: &mut Tables,
        components: &Components,
        observers: &Observers,
        table_id: TableId,
        table_components: Vec<ComponentId>,
        sparse_set_components: Vec<ComponentId>,
    ) -> (ArchetypeId, bool) {
        // SAFETY: ensured by the caller.
        let (id, created) = unsafe {
            self.insert(
                components,
                observers,
                table_id,
                table_components,
                sparse_set_components,
            )
        };
        if created {
            tables.add_archetype(table_id);
        }
        (id, created)
    }

    /// [`Self::get_id_or_insert`], without counting the archetype as a user of its table.
    ///
    /// # Safety
    /// See [`Self::get_id_or_insert`].
    unsafe fn insert(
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
                let id = self
                    .free
                    .pop()
                    .unwrap_or_else(|| ArchetypeId::new(archetypes.len()));
                let generation = self.next_generation;
                self.next_generation.0 += 1;
                let archetype = Archetype::new(
                    components,
                    component_index,
                    observers,
                    id,
                    generation,
                    table_id,
                    table_components.iter().copied(),
                    sparse_set_components.iter().copied(),
                );
                if id.index() == archetypes.len() {
                    archetypes.push(archetype);
                } else {
                    archetypes[id.index()] = archetype;
                }
                self.by_generation.push(id);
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

    /// Removes `id` from the component index. If `id` is not a wildcard, also frees every
    /// archetype that has it. No entity may be in such an archetype.
    pub(crate) fn retire_component(
        &mut self,
        id: ComponentId,
        is_wildcard: bool,
        tables: &mut Tables,
    ) {
        let Some(record) = self.by_component.remove(id) else {
            return;
        };
        if is_wildcard {
            return;
        }
        self.free(&record.archetypes, tables);
    }

    /// Caches the result of inserting the bundle `bundle_id` into the archetype `from`.
    #[expect(
        clippy::too_many_arguments,
        reason = "the parts of the cached edge are passed through"
    )]
    pub(crate) fn cache_insert_edge(
        &mut self,
        from: ArchetypeId,
        bundle_id: BundleId,
        archetype_id: ArchetypeId,
        bundle_status: impl Into<Box<[ComponentStatus]>>,
        required_components: impl Into<Box<[RequiredComponentConstructor]>>,
        added: Vec<ComponentId>,
        existing: Vec<ComponentId>,
        replaced: Vec<ComponentId>,
    ) {
        self[from].edges.cache_archetype_after_bundle_insert(
            bundle_id,
            archetype_id,
            bundle_status,
            required_components,
            added,
            existing,
            replaced,
        );
        self.add_edge_ref(from, bundle_id, Some(archetype_id), EdgeKind::Insert);
    }

    /// Caches the result of removing the bundle `bundle_id` from the archetype `from`.
    pub(crate) fn cache_remove_edge(
        &mut self,
        from: ArchetypeId,
        bundle_id: BundleId,
        archetype_id: Option<ArchetypeId>,
    ) {
        self[from]
            .edges
            .cache_archetype_after_bundle_remove(bundle_id, archetype_id);
        self.add_edge_ref(from, bundle_id, archetype_id, EdgeKind::Remove);
    }

    /// Caches the result of taking the bundle `bundle_id` from the archetype `from`.
    pub(crate) fn cache_take_edge(
        &mut self,
        from: ArchetypeId,
        bundle_id: BundleId,
        archetype_id: Option<ArchetypeId>,
    ) {
        self[from]
            .edges
            .cache_archetype_after_bundle_take(bundle_id, archetype_id);
        self.add_edge_ref(from, bundle_id, archetype_id, EdgeKind::Take);
    }

    /// Records the edge of `from` on the archetype it leads to. An edge that leads nowhere or
    /// back to `from` needs no ref, because it is dropped with `from`.
    fn add_edge_ref(
        &mut self,
        from: ArchetypeId,
        bundle: BundleId,
        to: Option<ArchetypeId>,
        kind: EdgeKind,
    ) {
        if let Some(to) = to
            && to != from
        {
            self[to].edges.incoming.push(EdgeRef { from, bundle, kind });
        }
    }

    /// Frees the archetypes `ids`, which must be empty, live and not [`ArchetypeId::EMPTY`], as
    /// one batch.
    ///
    /// Each archetype is removed from the archetype-by-components map and the component index,
    /// the edges that lead to it and from it are removed, and its table is freed if no other
    /// archetype uses it. Its slot then holds a vacant archetype until a new archetype reuses
    /// it. [`Self::last_removal`] moves past the current generation.
    pub(crate) fn free(&mut self, ids: &[ArchetypeId], tables: &mut Tables) {
        if ids.is_empty() {
            return;
        }
        for &id in ids {
            let archetype = &self.archetypes[id.index()];
            assert!(
                id != ArchetypeId::EMPTY && !archetype.is_vacant() && archetype.is_empty(),
                "only a live, empty archetype other than the empty archetype can be freed"
            );
            let key = ArchetypeComponents {
                table_components: archetype.table_components().collect(),
                sparse_set_components: archetype.sparse_set_components().collect(),
            };
            self.by_components.remove(&key);
            for &matched in archetype
                .components()
                .iter()
                .chain(archetype.wildcards())
                .chain([&WILDCARD])
            {
                self.by_component
                    .remove_archetype(matched, id, archetype.generation);
            }

            let vacant = Archetype::vacant(id, archetype.generation);
            let archetype = core::mem::replace(&mut self.archetypes[id.index()], vacant);
            for target in archetype.edges.targets() {
                if target != id {
                    self.archetypes[target.index()]
                        .edges
                        .incoming
                        .retain(|edge| edge.from != id);
                }
            }
            for edge in &archetype.edges.incoming {
                self.archetypes[edge.from.index()]
                    .edges
                    .remove(edge.bundle, edge.kind);
            }
            tables.remove_archetype(archetype.table_id);
            self.free.push(id);
        }
        self.by_generation
            .retain(|&id| !self.archetypes[id.index()].is_vacant());
        self.next_generation.0 += 1;
        self.last_removal = self.next_generation;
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
            .get_record(id, &world.archetypes()[archetype])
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
            .get_record(eats, archetype)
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
        let archetypes = world.archetypes();
        assert!(index
            .get_record(WILDCARD_PAIR, &archetypes[table])
            .is_none());
        assert!(index
            .get_record(WILDCARD_PAIR, &archetypes[sparse])
            .is_none());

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
                .filter(|archetype| archetype.matches_id(id))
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

    /// Returns where the edge of `bundle` in the map `kind` of `edges` leads.
    fn edge(edges: &Edges, bundle: BundleId, kind: EdgeKind) -> Option<ArchetypeId> {
        match kind {
            EdgeKind::Insert => edges
                .insert_bundle
                .get(bundle)
                .map(|edge| edge.archetype_id),
            EdgeKind::Remove => edges.remove_bundle.get(bundle).copied().flatten(),
            EdgeKind::Take => edges.take_bundle.get(bundle).copied().flatten(),
        }
    }

    /// Asserts that every edge between two archetypes leads to a live archetype that holds a ref
    /// to it, and that every ref names a live edge.
    fn assert_edges_consistent(world: &World) {
        let archetypes = world.archetypes();
        for archetype in archetypes.iter() {
            let id = archetype.id();
            for target in archetype.edges.targets().filter(|&target| target != id) {
                let target = &archetypes[target];
                assert!(!target.is_vacant(), "an edge leads to a freed archetype");
                assert!(target.edges.incoming.iter().any(|edge| edge.from == id));
            }
            for edge_ref in &archetype.edges.incoming {
                let source = &archetypes[edge_ref.from];
                assert!(!source.is_vacant(), "a ref names a freed archetype");
                assert_eq!(
                    edge(&source.edges, edge_ref.bundle, edge_ref.kind),
                    Some(id)
                );
            }
        }
    }

    #[test]
    fn despawning_a_target_frees_its_archetypes_and_tables() {
        let mut world = World::new();
        let t = world.spawn_empty().id();
        let e = world.spawn(A).id();
        let a_archetype = world.entity(e).archetype().id();
        world.entity_mut(e).insert_pair(t, Eats);
        let freed = world.entity(e).archetype().id();
        let freed_table = world.archetypes()[freed].table_id();
        world.entity_mut(e).remove_pair::<Eats>(t);
        assert_eq!(world.entity(e).archetype().id(), a_archetype);
        assert!(world.archetypes()[a_archetype]
            .edges
            .targets()
            .any(|target| target == freed));
        let (archetypes, tables) = (world.archetypes().len(), world.storages().tables.len());

        world.despawn(t);

        let archetype = &world.archetypes()[freed];
        assert!(archetype.is_vacant());
        assert_eq!(archetype.component_count(), 0);
        assert!(world
            .archetypes()
            .iter()
            .all(|archetype| archetype.id() != freed));
        assert_eq!(world.archetypes().len(), archetypes - 1);
        // No other archetype stored its components in its table.
        assert_eq!(world.storages().tables.len(), tables - 1);
        let table = &world.storages().tables[freed_table];
        assert!(table.is_empty());
        assert!(table
            .get_column(world.components().component_id::<A>().unwrap())
            .is_none());
        assert!(!world.archetypes()[a_archetype]
            .edges
            .targets()
            .any(|target| target == freed));
        assert_edges_consistent(&world);
    }

    #[test]
    fn a_table_shared_by_archetypes_survives_freeing_one() {
        let mut world = World::new();
        let t = world.spawn_empty().id();
        let freed = world.spawn(A).insert_pair(t, SparseEats).archetype().id();
        let kept = world.spawn((A, S)).archetype().id();
        let table = world.archetypes()[freed].table_id();
        assert_eq!(world.archetypes()[kept].table_id(), table);
        let tables = world.storages().tables.len();

        world.despawn(t);

        assert!(world.archetypes()[freed].is_vacant());
        assert_eq!(world.storages().tables.len(), tables);
        let a = world.register_component::<A>();
        assert!(world.storages().tables[table].get_column(a).is_some());
        let e = world.spawn((A, S)).id();
        assert_eq!(world.entity(e).archetype().id(), kept);
        assert_edges_consistent(&world);
    }

    #[test]
    fn edges_between_archetypes_freed_together() {
        let mut world = World::new();
        let t = world.spawn_empty().id();
        let e = world.spawn(A).insert_pair(t, Eats).id();
        let first = world.entity(e).archetype().id();
        // Edges in both directions between two archetypes that are freed in one batch, and
        // edges from and to archetypes that stay.
        world.entity_mut(e).insert(B);
        let second = world.entity(e).archetype().id();
        world.entity_mut(e).remove::<B>();
        world.entity_mut(e).insert(B);
        world.entity_mut(e).remove::<A>();
        world.entity_mut(e).remove_pair::<Eats>(t);
        assert!(world.entity_mut(e).take::<B>().is_some());
        assert_edges_consistent(&world);

        world.despawn(t);

        assert!(world.archetypes()[first].is_vacant());
        assert!(world.archetypes()[second].is_vacant());
        assert_edges_consistent(&world);
    }

    #[test]
    fn a_freed_component_set_can_be_inserted_again() {
        let mut world = World::new();
        let mut query = world.query::<(&A, &B)>();
        let e = world.spawn((A, B)).id();
        let old = world.entity(e).archetype().id();
        let old_generation = world.archetypes()[old].generation();
        let table = world.archetypes()[old].table_id();
        assert_eq!(query.iter(&world).count(), 1);
        world.despawn(e);
        world.archetypes.free(&[old], &mut world.storages.tables);
        assert!(world.storages().tables[table].is_empty());
        let b = world.register_component::<B>();
        assert!(world.archetypes().component_index().get(b).is_none());

        let e = world.spawn((A, B)).id();
        let new = world.entity(e).archetype().id();
        // The slot and the table are reused.
        assert_eq!(new, old);
        assert!(world.archetypes()[new].generation() > old_generation);
        assert_eq!(world.archetypes()[new].table_id(), table);
        assert_eq!(query.iter(&world).count(), 1);
        world.entity_mut(e).remove::<A>();
        world.entity_mut(e).insert(A);
        assert_eq!(world.entity(e).archetype().id(), new);
        assert_eq!(query.iter(&world).count(), 1);
        assert_edges_consistent(&world);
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
        component_index.insert(old, ArchetypeId::new(1), ArchetypeGeneration(1), record);
        assert!(component_index.get(new).is_none());

        component_index.remove_archetype(old, ArchetypeId::new(1), ArchetypeGeneration(1));
        assert!(!component_index.contains(old));
        component_index.insert(new, ArchetypeId::new(2), ArchetypeGeneration(2), record);
        assert!(component_index.get(old).is_none());
        assert_eq!(
            component_index.get(new).unwrap().archetypes(),
            &[ArchetypeId::new(2)]
        );
    }
}
