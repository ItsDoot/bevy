//! Query data and filters for relationship pairs.
//!
//! A query names the pairs of a relationship `R` through the wildcard `(R, *)`. Access to any
//! pair of `R` is recorded as access to `(R, *)`, so two systems that write different pairs of
//! the same relationship do not run in parallel.

use core::{iter::FusedIterator, marker::PhantomData, slice};

use crate::{
    archetype::{Archetype, ArchetypeId, ArchetypePair},
    change_detection::{ComponentTickCells, ComponentTicksMut, ComponentTicksRef, Tick},
    component::{Component, ComponentId, Components, Mutable, StorageType, WILDCARD},
    entity::Entity,
    query::{
        access_iter::{EcsAccessLevel, EcsAccessType},
        ArchetypeQueryData, FilteredAccess, FilteredAccessSet, Has, IterQueryData, QueryData,
        QueryFilter, ReadOnlyQueryData, ReleaseStateQueryData, SingleEntityQueryData, WorldQuery,
    },
    storage::{SparseSets, Table, TableId, TableRow},
    world::{unsafe_world_cell::UnsafeWorldCell, Mut, Ref, World},
};
use bevy_ptr::Ptr;
use bevy_utils::prelude::DebugName;

/// Query data that fetches every pair of the relationship `R` on an entity.
///
/// `Pairs<&R>` yields a [`PairsIter`] of `(target, Ref<R>)`, and `Pairs<&mut R>` a
/// [`PairsIterMut`] of `(target, Mut<R>)`. The query matches entities with at least one pair
/// of `R`.
///
/// Access is recorded on the wildcard `(R, *)`, so `Pairs<&mut R>` conflicts with any other
/// access to a pair of `R`.
///
/// ```
/// # use bevy_ecs::{prelude::*, query::Pairs};
/// #[derive(Component)]
/// struct Likes(u32);
///
/// let mut world = World::new();
/// let [alice, bob] = [world.spawn_empty().id(), world.spawn_empty().id()];
/// world
///     .spawn_empty()
///     .insert_pair(alice, Likes(1))
///     .insert_pair(bob, Likes(2));
///
/// let mut query = world.query::<Pairs<&Likes>>();
/// let total: u32 = query
///     .iter(&world)
///     .flat_map(|pairs| pairs.map(|(_target, likes)| likes.0))
///     .sum();
/// assert_eq!(total, 3);
/// ```
pub struct Pairs<D>(PhantomData<D>);

/// A marker for the pairs of the relationship `R`, used as [`Has<Pair<R>>`](Has).
pub struct Pair<R>(PhantomData<R>);

/// The state of the pair queries of the relationship `R`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PairsState {
    /// The relationship component `R`.
    pub relationship: ComponentId,
    /// The wildcard `(R, *)`.
    pub wildcard: ComponentId,
}

impl PairsState {
    fn init<R: Component>(world: &mut World) -> Self {
        let relationship = world.register_component::<R>();
        let wildcard = world.register_pair(relationship, WILDCARD.entity());
        Self {
            relationship,
            wildcard,
        }
    }

    fn get<R: Component>(components: &Components) -> Option<Self> {
        let relationship = components.component_id::<R>()?;
        let wildcard = components.relationship_wildcard(relationship)?;
        Some(Self {
            relationship,
            wildcard,
        })
    }
}

/// The [`WorldQuery::Fetch`] type of [`Pairs`].
#[derive(Clone, Copy)]
#[doc(hidden)]
pub struct PairsFetch<'w> {
    /// The pairs of `R` in the current archetype.
    pairs: &'w [ArchetypePair],
    /// The table of the current archetype.
    table: Option<&'w Table>,
    sparse_sets: &'w SparseSets,
    last_run: Tick,
    this_run: Tick,
}

impl<'w> PairsFetch<'w> {
    /// Returns the storage of the pairs of `entity`, which is at `table_row` of the current
    /// archetype's table.
    #[inline]
    fn storage(&self, entity: Entity, table_row: TableRow) -> PairsStorage<'w> {
        PairsStorage {
            table: self
                .table
                .expect("`set_archetype` is called before `fetch`"),
            sparse_sets: self.sparse_sets,
            entity,
            table_row,
            last_run: self.last_run,
            this_run: self.this_run,
        }
    }
}

/// Where the pairs of one entity are stored.
#[derive(Clone, Copy)]
struct PairsStorage<'w> {
    table: &'w Table,
    sparse_sets: &'w SparseSets,
    entity: Entity,
    table_row: TableRow,
    last_run: Tick,
    this_run: Tick,
}

impl<'w> PairsStorage<'w> {
    /// Returns the value and ticks of the entity's pair `pair`.
    ///
    /// # Safety
    ///
    /// - `pair` must be a pair of the entity's archetype, and that archetype's table must be
    ///   `self.table`.
    /// - the caller must have the access to the pair that it uses the result for.
    #[inline]
    unsafe fn get(&self, pair: &ArchetypePair) -> (Ptr<'w>, ComponentTickCells<'w>) {
        match pair.column {
            Some(column) => {
                let column = self.table.column_at(column as usize, pair.id);
                // SAFETY: the entity is at `table_row` of the table, and the caller has access.
                unsafe {
                    (
                        column.get_data_unchecked(self.table_row),
                        ComponentTickCells {
                            added: column.get_added_tick_unchecked(self.table_row),
                            changed: column.get_changed_tick_unchecked(self.table_row),
                            changed_by: column.get_changed_by_unchecked(self.table_row),
                            summary_tick: column.get_summary_tick(),
                        },
                    )
                }
            }
            None => self
                .sparse_sets
                .get(pair.id)
                .and_then(|sparse_set| sparse_set.get_with_ticks(self.entity))
                .expect("the entity's archetype has the pair"),
        }
    }
}

/// Implements the parts of [`WorldQuery`] that `Pairs<&R>` and `Pairs<&mut R>` share.
macro_rules! pairs_world_query {
    () => {
        type Fetch<'w> = PairsFetch<'w>;
        type State = PairsState;

        fn shrink_fetch<'wlong: 'wshort, 'wshort>(
            fetch: Self::Fetch<'wlong>,
        ) -> Self::Fetch<'wshort> {
            fetch
        }

        #[inline]
        unsafe fn init_fetch<'w, 's>(
            world: UnsafeWorldCell<'w>,
            _state: &'s Self::State,
            last_run: Tick,
            this_run: Tick,
        ) -> Self::Fetch<'w> {
            PairsFetch {
                pairs: &[],
                table: None,
                // SAFETY: the query only reads the pairs it has access to, and the storage
                // layout is not changed while the fetch lives.
                sparse_sets: unsafe { &world.storages().sparse_sets },
                last_run,
                this_run,
            }
        }

        // The pairs of `R` differ between archetypes that share a table.
        const IS_DENSE: bool = false;

        #[inline]
        unsafe fn set_archetype<'w, 's>(
            fetch: &mut Self::Fetch<'w>,
            state: &'s Self::State,
            _archetype_id: ArchetypeId,
            archetype: &'w Archetype,
            _table_id: TableId,
            table: &'w Table,
        ) {
            fetch.pairs = archetype.wildcard_pair_records(state.wildcard);
            fetch.table = Some(table);
        }

        #[inline]
        unsafe fn set_table<'w, 's>(
            _fetch: &mut Self::Fetch<'w>,
            _state: &'s Self::State,
            _table_id: TableId,
            _table: &'w Table,
        ) {
            unreachable!("`Pairs` is not dense");
        }

        fn init_nested_access(
            _state: &Self::State,
            _component_access_set: &mut FilteredAccessSet,
        ) -> Result<(), FilteredAccessSet> {
            Ok(())
        }

        fn init_state(world: &mut World) -> Self::State {
            PairsState::init::<R>(world)
        }

        fn get_state(components: &Components) -> Option<Self::State> {
            PairsState::get::<R>(components)
        }

        fn matches_component_set(
            state: &Self::State,
            set_contains_id: &impl Fn(ComponentId) -> bool,
        ) -> bool {
            set_contains_id(state.wildcard)
        }

        fn update_archetypes(_state: &mut Self::State, _world: UnsafeWorldCell) {}
    };
}

// SAFETY:
// `fetch` reads the pairs of `R` on the current entity.
// This is sound because `update_component_access` adds read access to `(R, *)`, which stands for
// every pair of `R`, and panics when appropriate.
// `update_component_access` adds a `With` filter for `(R, *)`.
// This is sound because `matches_component_set` returns whether the set matches `(R, *)`.
unsafe impl<R: Component> WorldQuery for Pairs<&R> {
    pairs_world_query!();

    fn update_component_access(state: &Self::State, access: &mut FilteredAccess) {
        assert!(
            !access.access().has_write(state.wildcard),
            "Pairs<&{}> conflicts with a previous access in this query. Shared access cannot coincide with exclusive access.",
            DebugName::type_name::<R>(),
        );
        access.add_read(state.wildcard);
    }
}

// SAFETY: `Self` is the same as `Self::ReadOnly`
unsafe impl<R: Component> QueryData for Pairs<&R> {
    const IS_READ_ONLY: bool = true;
    const IS_ARCHETYPAL: bool = true;
    type ReadOnly = Self;
    type Item<'w, 's> = PairsIter<'w, R>;

    fn shrink<'wlong: 'wshort, 'wshort, 's>(
        item: Self::Item<'wlong, 's>,
    ) -> Self::Item<'wshort, 's> {
        item
    }

    #[inline]
    unsafe fn fetch<'w, 's>(
        _state: &'s Self::State,
        fetch: &mut Self::Fetch<'w>,
        entity: Entity,
        table_row: TableRow,
    ) -> Option<Self::Item<'w, 's>> {
        Some(PairsIter {
            storage: fetch.storage(entity, table_row),
            pairs: fetch.pairs.iter(),
            marker: PhantomData,
        })
    }

    fn iter_access(state: &Self::State) -> impl Iterator<Item = EcsAccessType<'_>> {
        core::iter::once(EcsAccessType::Component(EcsAccessLevel::Read(
            state.wildcard,
        )))
    }
}

// SAFETY: access is read only and only on the current entity
unsafe impl<R: Component> IterQueryData for Pairs<&R> {}

// SAFETY: access is read only
unsafe impl<R: Component> ReadOnlyQueryData for Pairs<&R> {}

// SAFETY: access is only on the current entity
unsafe impl<R: Component> SingleEntityQueryData for Pairs<&R> {}

impl<R: Component> ReleaseStateQueryData for Pairs<&R> {
    fn release_state<'w>(item: Self::Item<'w, '_>) -> Self::Item<'w, 'static> {
        item
    }
}

impl<R: Component> ArchetypeQueryData for Pairs<&R> {}

// SAFETY:
// `fetch` reads and writes the pairs of `R` on the current entity.
// This is sound because `update_component_access` adds write access to `(R, *)`, which stands
// for every pair of `R`, and panics when appropriate.
// `update_component_access` adds a `With` filter for `(R, *)`.
// This is sound because `matches_component_set` returns whether the set matches `(R, *)`.
// The accesses of `Pairs<&R>` are a subset of the accesses of `Self`.
unsafe impl<'__w, R: Component<Mutability = Mutable>> WorldQuery for Pairs<&'__w mut R> {
    pairs_world_query!();

    fn update_component_access(state: &Self::State, access: &mut FilteredAccess) {
        assert!(
            !access.access().has_read(state.wildcard),
            "Pairs<&mut {}> conflicts with a previous access in this query. Mutable access must be unique.",
            DebugName::type_name::<R>(),
        );
        access.add_write(state.wildcard);
    }
}

// SAFETY: access of `Pairs<&R>` is a subset of `Pairs<&mut R>`
unsafe impl<'__w, R: Component<Mutability = Mutable>> QueryData for Pairs<&'__w mut R> {
    const IS_READ_ONLY: bool = false;
    const IS_ARCHETYPAL: bool = true;
    type ReadOnly = Pairs<&'__w R>;
    type Item<'w, 's> = PairsIterMut<'w, R>;

    fn shrink<'wlong: 'wshort, 'wshort, 's>(
        item: Self::Item<'wlong, 's>,
    ) -> Self::Item<'wshort, 's> {
        item
    }

    #[inline]
    unsafe fn fetch<'w, 's>(
        _state: &'s Self::State,
        fetch: &mut Self::Fetch<'w>,
        entity: Entity,
        table_row: TableRow,
    ) -> Option<Self::Item<'w, 's>> {
        Some(PairsIterMut {
            storage: fetch.storage(entity, table_row),
            pairs: fetch.pairs.iter(),
            marker: PhantomData,
        })
    }

    fn iter_access(state: &Self::State) -> impl Iterator<Item = EcsAccessType<'_>> {
        core::iter::once(EcsAccessType::Component(EcsAccessLevel::Write(
            state.wildcard,
        )))
    }
}

// SAFETY: access is only on the current entity
unsafe impl<R: Component<Mutability = Mutable>> IterQueryData for Pairs<&mut R> {}

// SAFETY: access is only on the current entity
unsafe impl<R: Component<Mutability = Mutable>> SingleEntityQueryData for Pairs<&mut R> {}

impl<R: Component<Mutability = Mutable>> ReleaseStateQueryData for Pairs<&mut R> {
    fn release_state<'w>(item: Self::Item<'w, '_>) -> Self::Item<'w, 'static> {
        item
    }
}

impl<R: Component<Mutability = Mutable>> ArchetypeQueryData for Pairs<&mut R> {}

/// The targets and values of an entity's pairs of `R`, fetched by [`Pairs<&R>`](Pairs).
pub struct PairsIter<'w, R> {
    storage: PairsStorage<'w>,
    pairs: slice::Iter<'w, ArchetypePair>,
    marker: PhantomData<&'w R>,
}

impl<R> Clone for PairsIter<'_, R> {
    fn clone(&self) -> Self {
        Self {
            storage: self.storage,
            pairs: self.pairs.clone(),
            marker: PhantomData,
        }
    }
}

impl<'w, R: Component> Iterator for PairsIter<'w, R> {
    type Item = (Entity, Ref<'w, R>);

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        let pair = self.pairs.next()?;
        // SAFETY:
        // - the pair is one of the entity's archetype, whose table is `storage.table`.
        // - the query has read access to every pair of `R` on this entity.
        let (value, cells) = unsafe { self.storage.get(pair) };
        // SAFETY: pairs of `R` store values of `R`, and the access is as above.
        let value = unsafe {
            Ref {
                value: value.deref::<R>(),
                ticks: ComponentTicksRef::from_tick_cells(
                    cells,
                    self.storage.last_run,
                    self.storage.this_run,
                ),
            }
        };
        Some((pair.target, value))
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.pairs.size_hint()
    }
}

impl<R: Component> ExactSizeIterator for PairsIter<'_, R> {}

impl<R: Component> FusedIterator for PairsIter<'_, R> {}

/// The targets and values of an entity's pairs of `R`, fetched by [`Pairs<&mut R>`](Pairs).
pub struct PairsIterMut<'w, R> {
    storage: PairsStorage<'w>,
    pairs: slice::Iter<'w, ArchetypePair>,
    marker: PhantomData<&'w mut R>,
}

impl<'w, R: Component<Mutability = Mutable>> Iterator for PairsIterMut<'w, R> {
    type Item = (Entity, Mut<'w, R>);

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        let pair = self.pairs.next()?;
        // SAFETY:
        // - the pair is one of the entity's archetype, whose table is `storage.table`.
        // - the query has write access to every pair of `R` on this entity, and each pair is
        //   yielded once.
        let (value, cells) = unsafe { self.storage.get(pair) };
        // SAFETY: pairs of `R` store values of `R`, and the access is as above.
        let value = unsafe {
            Mut {
                value: value.assert_unique().deref_mut::<R>(),
                ticks: ComponentTicksMut::from_tick_cells(
                    cells,
                    self.storage.last_run,
                    self.storage.this_run,
                ),
            }
        };
        Some((pair.target, value))
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.pairs.size_hint()
    }
}

impl<R: Component<Mutability = Mutable>> ExactSizeIterator for PairsIterMut<'_, R> {}

impl<R: Component<Mutability = Mutable>> FusedIterator for PairsIterMut<'_, R> {}

/// Implements a filter on the wildcard `(R, *)`.
macro_rules! pair_filter {
    ($(#[$meta:meta])* $name:ident, $add_filter:ident, $matches:expr) => {
        $(#[$meta])*
        pub struct $name<R>(PhantomData<R>);

        // SAFETY:
        // `update_component_access` does not add any accesses.
        // This is sound because [`QueryFilter::filter_fetch`] does not access any components.
        // `update_component_access` adds a filter for `(R, *)`.
        // This is sound because `matches_component_set` matches the set against `(R, *)` the
        // same way.
        unsafe impl<R: Component> WorldQuery for $name<R> {
            type Fetch<'w> = ();
            type State = PairsState;

            fn shrink_fetch<'wlong: 'wshort, 'wshort>(
                _: Self::Fetch<'wlong>,
            ) -> Self::Fetch<'wshort> {
            }

            #[inline]
            unsafe fn init_fetch(
                _world: UnsafeWorldCell,
                _state: &Self::State,
                _last_run: Tick,
                _this_run: Tick,
            ) {
            }

            // Archetypes that share a table have the same table pairs.
            const IS_DENSE: bool = matches!(R::STORAGE_TYPE, StorageType::Table);

            #[inline]
            unsafe fn set_archetype<'w, 's>(
                _fetch: &mut Self::Fetch<'w>,
                _state: &'s Self::State,
                _archetype_id: ArchetypeId,
                _archetype: &'w Archetype,
                _table_id: TableId,
                _table: &'w Table,
            ) {
            }

            #[inline]
            unsafe fn set_table(
                _fetch: &mut (),
                _state: &Self::State,
                _table_id: TableId,
                _table: &Table,
            ) {
            }

            #[inline]
            fn update_component_access(state: &Self::State, access: &mut FilteredAccess) {
                access.$add_filter(state.wildcard);
            }

            fn init_nested_access(
                _state: &Self::State,
                _component_access_set: &mut FilteredAccessSet,
            ) -> Result<(), FilteredAccessSet> {
                Ok(())
            }

            fn init_state(world: &mut World) -> Self::State {
                PairsState::init::<R>(world)
            }

            fn get_state(components: &Components) -> Option<Self::State> {
                PairsState::get::<R>(components)
            }

            fn matches_component_set(
                state: &Self::State,
                set_contains_id: &impl Fn(ComponentId) -> bool,
            ) -> bool {
                let matches: fn(bool) -> bool = $matches;
                matches(set_contains_id(state.wildcard))
            }

            fn update_archetypes(_state: &mut Self::State, _world: UnsafeWorldCell) {}
        }

        // SAFETY: WorldQuery impl performs no access at all
        unsafe impl<R: Component> QueryFilter for $name<R> {
            const IS_ARCHETYPAL: bool = true;

            #[inline(always)]
            unsafe fn filter_table(_state: &Self::State, _fetch: &mut Self::Fetch<'_>) -> bool {
                true
            }

            #[inline(always)]
            unsafe fn filter_fetch(
                _state: &Self::State,
                _fetch: &mut Self::Fetch<'_>,
                _entity: Entity,
                _table_row: TableRow,
            ) -> bool {
                true
            }
        }
    };
}

pair_filter!(
    /// Filter that selects entities with at least one pair of the relationship `R`.
    WithPair,
    and_with,
    |matches| matches
);

pair_filter!(
    /// Filter that selects entities without any pair of the relationship `R`.
    ///
    /// This is the negation of [`WithPair`].
    WithoutPair,
    and_without,
    |matches| !matches
);

// SAFETY:
// `update_component_access` only adds archetypal access to `(R, *)`.
// This is sound because `fetch` does not access any components.
unsafe impl<R: Component> WorldQuery for Has<Pair<R>> {
    type Fetch<'w> = bool;
    type State = PairsState;

    fn shrink_fetch<'wlong: 'wshort, 'wshort>(fetch: Self::Fetch<'wlong>) -> Self::Fetch<'wshort> {
        fetch
    }

    #[inline]
    unsafe fn init_fetch<'w, 's>(
        _world: UnsafeWorldCell<'w>,
        _state: &'s Self::State,
        _last_run: Tick,
        _this_run: Tick,
    ) -> Self::Fetch<'w> {
        false
    }

    // Tables do not know which wildcards their columns match.
    const IS_DENSE: bool = false;

    #[inline]
    unsafe fn set_archetype<'w, 's>(
        fetch: &mut Self::Fetch<'w>,
        state: &'s Self::State,
        _archetype_id: ArchetypeId,
        archetype: &'w Archetype,
        _table_id: TableId,
        _table: &Table,
    ) {
        *fetch = archetype.matches_id(state.wildcard);
    }

    #[inline]
    unsafe fn set_table<'w, 's>(
        _fetch: &mut Self::Fetch<'w>,
        _state: &'s Self::State,
        _table_id: TableId,
        _table: &'w Table,
    ) {
        unreachable!("`Has<Pair<R>>` is not dense");
    }

    fn update_component_access(state: &Self::State, access: &mut FilteredAccess) {
        access.access_mut().add_archetypal(state.wildcard);
    }

    fn init_nested_access(
        _state: &Self::State,
        _component_access_set: &mut FilteredAccessSet,
    ) -> Result<(), FilteredAccessSet> {
        Ok(())
    }

    fn init_state(world: &mut World) -> Self::State {
        PairsState::init::<R>(world)
    }

    fn get_state(components: &Components) -> Option<Self::State> {
        PairsState::get::<R>(components)
    }

    fn matches_component_set(
        _state: &Self::State,
        _set_contains_id: &impl Fn(ComponentId) -> bool,
    ) -> bool {
        // `Has<Pair<R>>` always matches
        true
    }

    fn update_archetypes(_state: &mut Self::State, _world: UnsafeWorldCell) {}
}

// SAFETY: `Self` is the same as `Self::ReadOnly`
unsafe impl<R: Component> QueryData for Has<Pair<R>> {
    const IS_READ_ONLY: bool = true;
    const IS_ARCHETYPAL: bool = true;
    type ReadOnly = Self;
    type Item<'w, 's> = bool;

    fn shrink<'wlong: 'wshort, 'wshort, 's>(
        item: Self::Item<'wlong, 's>,
    ) -> Self::Item<'wshort, 's> {
        item
    }

    #[inline(always)]
    unsafe fn fetch<'w, 's>(
        _state: &'s Self::State,
        fetch: &mut Self::Fetch<'w>,
        _entity: Entity,
        _table_row: TableRow,
    ) -> Option<Self::Item<'w, 's>> {
        Some(*fetch)
    }

    fn iter_access(_state: &Self::State) -> impl Iterator<Item = EcsAccessType<'_>> {
        core::iter::empty()
    }
}

// SAFETY: access is read only and only on the current entity
unsafe impl<R: Component> IterQueryData for Has<Pair<R>> {}

// SAFETY: access is read only
unsafe impl<R: Component> ReadOnlyQueryData for Has<Pair<R>> {}

// SAFETY: access is only on the current entity
unsafe impl<R: Component> SingleEntityQueryData for Has<Pair<R>> {}

impl<R: Component> ReleaseStateQueryData for Has<Pair<R>> {
    fn release_state<'w>(item: Self::Item<'w, '_>) -> Self::Item<'w, 'static> {
        item
    }
}

impl<R: Component> ArchetypeQueryData for Has<Pair<R>> {}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{prelude::*, system::RunSystemOnce, world::FilteredEntityMut};
    use alloc::{vec, vec::Vec};

    #[derive(Component, Debug, PartialEq, Eq, Clone, Copy)]
    struct Likes(u32);

    #[derive(Component, Debug, PartialEq, Eq, Clone, Copy)]
    #[component(storage = "SparseSet")]
    struct Owes(u32);

    #[derive(Component)]
    struct A;

    /// Collects `(source, target, value)` for every pair a `Pairs<&R>` query yields.
    fn collect<R: Component + Copy>(world: &mut World) -> Vec<(Entity, Entity, R)> {
        let mut query = world.query::<(Entity, Pairs<&R>)>();
        query
            .iter(world)
            .flat_map(|(source, pairs)| pairs.map(move |(target, value)| (source, target, *value)))
            .collect()
    }

    fn pairs_of<R: Component + Copy>(storage_test: impl Fn(u32) -> R) -> Vec<(u32, u32, R)> {
        let mut world = World::new();
        // Built before any pair exists.
        let mut early = world.query::<Pairs<&R>>();
        let targets: Vec<Entity> = (0..3).map(|_| world.spawn_empty().id()).collect();
        let sources: Vec<Entity> = (0..3).map(|_| world.spawn(A).id()).collect();
        // Source `i` has pairs with targets `0..i`.
        for (i, &source) in sources.iter().enumerate() {
            for (j, &target) in targets.iter().enumerate().take(i) {
                world
                    .entity_mut(source)
                    .insert_pair(target, storage_test((10 * i + j) as u32));
            }
        }
        assert_eq!(early.iter(&world).count(), 2);
        assert_eq!(
            early.iter(&world).map(|pairs| pairs.len()).sum::<usize>(),
            3
        );
        let index = |entity: Entity, list: &[Entity]| {
            list.iter().position(|&e| e == entity).unwrap() as u32
        };
        let mut items: Vec<(u32, u32, R)> = collect::<R>(&mut world)
            .into_iter()
            .map(|(source, target, value)| {
                (index(source, &sources), index(target, &targets), value)
            })
            .collect();
        items.sort_by_key(|&(source, target, _)| (source, target));
        items
    }

    #[test]
    fn iterate_table_pairs() {
        assert_eq!(
            pairs_of(Likes),
            vec![(1, 0, Likes(10)), (2, 0, Likes(20)), (2, 1, Likes(21))]
        );
    }

    #[test]
    fn iterate_sparse_set_pairs() {
        assert_eq!(
            pairs_of(Owes),
            vec![(1, 0, Owes(10)), (2, 0, Owes(20)), (2, 1, Owes(21))]
        );
    }

    #[test]
    fn mutate_pairs() {
        let mut world = World::new();
        let [t1, t2] = [(); 2].map(|()| world.spawn_empty().id());
        let e = world
            .spawn_empty()
            .insert_pair(t1, Likes(1))
            .insert_pair(t2, Likes(2))
            .id();
        let mut query = world.query::<Pairs<&mut Likes>>();
        world.increment_change_tick();
        for pairs in query.iter_mut(&mut world) {
            for (target, mut likes) in pairs {
                if target == t2 {
                    likes.0 += 10;
                }
            }
        }
        assert_eq!(world.entity(e).get_pair::<Likes>(t1), Some(&Likes(1)));
        assert_eq!(world.entity(e).get_pair::<Likes>(t2), Some(&Likes(12)));

        // Change detection is per pair.
        let changed = world
            .run_system_once(|query: Query<Pairs<&mut Likes>>| {
                query
                    .iter()
                    .flat_map(|pairs| {
                        pairs
                            .filter(|(_, likes)| likes.is_changed())
                            .map(|(target, _)| target)
                    })
                    .collect::<Vec<_>>()
            })
            .unwrap();
        assert_eq!(changed, vec![t1, t2]);
    }

    #[test]
    fn pair_filters() {
        let mut world = World::new();
        let t = world.spawn_empty().id();
        let with = world.spawn(A).insert_pair(t, Likes(1)).id();
        let without = world.spawn(A).id();
        let sparse = world.spawn(A).insert_pair(t, Owes(1)).id();

        let mut query = world.query_filtered::<Entity, (With<A>, WithPair<Likes>)>();
        assert_eq!(query.iter(&world).collect::<Vec<_>>(), vec![with]);
        let mut query = world.query_filtered::<Entity, (With<A>, WithoutPair<Likes>)>();
        let mut entities = query.iter(&world).collect::<Vec<_>>();
        entities.sort();
        let mut expected = vec![without, sparse];
        expected.sort();
        assert_eq!(entities, expected);
        let mut query = world.query_filtered::<Entity, WithPair<Owes>>();
        assert_eq!(query.iter(&world).collect::<Vec<_>>(), vec![sparse]);

        let mut query = world.query_filtered::<(Entity, Has<Pair<Likes>>), With<A>>();
        let mut has: Vec<(Entity, bool)> = query.iter(&world).collect();
        has.sort();
        let mut expected = vec![(with, true), (without, false), (sparse, false)];
        expected.sort();
        assert_eq!(has, expected);
    }

    #[test]
    fn access_is_per_relationship() {
        let mut world = World::new();
        let [t1, t2] = [(); 2].map(|()| world.spawn_empty().id());
        let likes = world.register_component::<Likes>();
        let p1 = world.register_pair(likes, t1);
        let p2 = world.register_pair(likes, t2);
        let wildcard = world.components().relationship_wildcard(likes).unwrap();

        let query = world.query::<Pairs<&mut Likes>>();
        assert!(query.component_access().access().has_write(wildcard));
        assert!(!query.component_access().access().has_read(likes));

        // Dynamic access to one pair is recorded on `(R, *)` too.
        let q1 = QueryBuilder::<FilteredEntityMut>::new(&mut world)
            .mut_id(p1)
            .build();
        let q2 = QueryBuilder::<FilteredEntityMut>::new(&mut world)
            .ref_id(p2)
            .build();
        assert!(q1.component_access().access().has_write(wildcard));
        assert!(!q1
            .component_access()
            .access()
            .is_compatible(q2.component_access().access()));
        // `&R` and the pairs of `R` are stored apart.
        let plain = world.query::<&mut Likes>();
        assert!(plain
            .component_access()
            .access()
            .is_compatible(query.component_access().access()));
    }

    #[test]
    #[should_panic(expected = "conflicts with a previous access")]
    fn conflicting_pair_access_in_one_query_panics() {
        let mut world = World::new();
        world.query::<(Pairs<&mut Likes>, Pairs<&Likes>)>();
    }

    #[test]
    fn filtered_entity_mut_accesses_pairs_by_id() {
        let mut world = World::new();
        let [t1, t2] = [(); 2].map(|()| world.spawn_empty().id());
        let e = world
            .spawn_empty()
            .insert_pair(t1, Likes(1))
            .insert_pair(t2, Likes(2))
            .id();
        let p1 = world.pair_id::<Likes>(t1);
        let p2 = world.pair_id::<Likes>(t2);
        let mut query = QueryBuilder::<FilteredEntityMut>::new(&mut world)
            .mut_id(p1)
            .build();
        let mut entity = query.get_mut(&mut world, e).unwrap();
        // SAFETY: pairs of `Likes` store `Likes`.
        unsafe { entity.get_mut_by_id(p1).unwrap().with_type::<Likes>().0 = 5 };
        // Access is per relationship, so the other pair is accessible too.
        assert!(entity.get_by_id(p2).is_some());
        assert_eq!(world.entity(e).get_pair::<Likes>(t1), Some(&Likes(5)));
    }

    #[test]
    fn a_live_pairs_query_survives_target_despawn() {
        let mut world = World::new();
        let [t1, t2] = [(); 2].map(|()| world.spawn_empty().id());
        let e = world
            .spawn_empty()
            .insert_pair(t1, Likes(1))
            .insert_pair(t2, Likes(2))
            .id();
        let mut query = world.query::<Pairs<&Likes>>();
        assert_eq!(query.iter(&world).next().unwrap().len(), 2);
        let likes = world.component_id::<Likes>().unwrap();
        let wildcard = world.components().relationship_wildcard(likes).unwrap();
        assert!(world.components().is_delete_locked(wildcard));

        world.despawn(t1);

        let pairs: Vec<(Entity, Likes)> = query
            .iter(&world)
            .flat_map(|pairs| pairs.map(|(target, likes)| (target, *likes)))
            .collect();
        assert_eq!(pairs, vec![(t2, Likes(2))]);
        assert_eq!(world.entity(e).pairs::<Likes>().count(), 1);
    }
}
