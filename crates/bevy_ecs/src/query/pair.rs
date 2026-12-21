//! Query data and filters for relationship pairs.
//!
//! A query names the pairs of a relationship `R` through the wildcard `(R, *)`. Access to any
//! pair of `R` is recorded as access to `(R, *)`, so two systems that write different pairs of
//! the same relationship do not run in parallel.
//!
//! There are two ways to read every pair of `R`:
//! - [`Pairs<&R>`](Pairs) yields one item per entity, holding an iterator over all of the
//!   entity's pairs of `R`. Use it with any query method, including mutable iteration, `get`
//!   and parallel iteration.
//! - [`PairMatch<&R>`](PairMatch) is one result per pair, as in flecs:
//!   [`Query::iter_matches`](crate::system::Query::iter_matches) yields each entity once per
//!   pair of `R`. Use it to combine pairs with other terms, such as two `PairMatch` terms, whose
//!   results are every combination of their pairs. Every other query method yields one item per
//!   entity, with its first pair. With mutable data, read the results with
//!   [`QueryMatchIter::fetch_next`](crate::query::QueryMatchIter::fetch_next), since an
//!   entity's items must not be alive at once.
//!
//! [`PairMatch<Pair<R>>`](PairMatch) reports which pair matched without reading it, and
//! [`Matched`] reports the id of every wildcard term, including those added at runtime with
//! [`QueryBuilder::match_pair`](crate::query::QueryBuilder::match_pair) and
//! [`QueryBuilder::match_id`](crate::query::QueryBuilder::match_id): `(*, T)`, `(*, *)` and
//! `*`.
//!
//! ```
//! # use bevy_ecs::{prelude::*, query::{Pair, PairMatch}};
//! #[derive(Component)]
//! struct Eats;
//!
//! let mut world = World::new();
//! let [apples, pears] = [(); 2].map(|_| world.spawn_empty().id());
//! let e = world
//!     .spawn_empty()
//!     .insert_pair(apples, Eats)
//!     .insert_pair(pears, Eats)
//!     .id();
//!
//! let mut query = world.query::<(Entity, PairMatch<Pair<Eats>>)>();
//! for (entity, eats) in query.iter_matches(&world) {
//!     println!("{entity} eats {}", eats.target);
//! }
//! assert_eq!(query.iter_matches(&world).count(), 2);
//! ```

use alloc::vec::Vec;
use core::{iter::FusedIterator, marker::PhantomData, ptr::NonNull, slice};

use crate::{
    archetype::{Archetype, ArchetypeId, ArchetypePair},
    change_detection::{ComponentTickCells, ComponentTicksMut, ComponentTicksRef, Tick},
    component::{
        Component, ComponentId, Components, Mutable, PairPart, PairType, StorageType, WILDCARD,
    },
    entity::Entity,
    query::{
        access_iter::{EcsAccessLevel, EcsAccessType},
        ArchetypeQueryData, FilteredAccess, FilteredAccessSet, Has, IterQueryData, MatchMode,
        MatchTerm, MatchedId, MatchedIds, QueryData, QueryFilter, ReadOnlyQueryData,
        ReleaseStateQueryData, SingleEntityQueryData, WorldQuery,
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
/// A zero-sized `R` is yielded for every pair of `R`, whatever the pair stores (see
/// [`PairType`]), with the pair's change ticks. Use [`PairSecond`] to read the values of pairs
/// that store their target's component.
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
    pub(crate) fn init<R: Component>(world: &mut World) -> Self {
        let relationship = world.register_component::<R>();
        let wildcard = world.register_pair(relationship, WILDCARD.entity());
        Self {
            relationship,
            wildcard,
        }
    }

    pub(crate) fn get<R: Component>(components: &Components) -> Option<Self> {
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
    components: &'w Components,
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
                components: world.components(),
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
            debug_assert!(
                size_of::<R>() == 0
                    || fetch.pairs.iter().all(|pair| {
                        fetch.components.pair_type(pair.id) == Some(PairType::Relationship)
                    }),
                "every pair of a relationship that has a size stores the relationship"
            );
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
        // SAFETY: the pairs of a relationship that has a size store values of it, the pairs of
        // a zero-sized relationship may store anything, and the access is as above.
        let value = unsafe {
            Ref {
                value: if size_of::<R>() == 0 {
                    // The pair's column may be aligned for its target's component, not for `R`.
                    NonNull::<R>::dangling().as_ref()
                } else {
                    value.deref::<R>()
                },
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
        // SAFETY: the pairs of a relationship that has a size store values of it, the pairs of
        // a zero-sized relationship may store anything, and the access is as above.
        let value = unsafe {
            Mut {
                value: if size_of::<R>() == 0 {
                    // The pair's column may be aligned for its target's component, not for `R`.
                    NonNull::<R>::dangling().as_mut()
                } else {
                    value.assert_unique().deref_mut::<R>()
                },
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

            // Archetypes that share a table have the same table pairs. The pairs of a
            // relationship that has a size all use its storage type, but those of a zero-sized
            // relationship may store their target's component, in a sparse set.
            const IS_DENSE: bool =
                size_of::<R>() > 0 && matches!(R::STORAGE_TYPE, StorageType::Table);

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

mod sealed {
    pub trait Sealed {}
}

/// `&V` or `&mut V`: the query data of one pair in [`PairFirst`] and [`PairSecond`], which
/// fetches the pair's values as `V`.
pub trait PairValueData: QueryData<State = ComponentId> + sealed::Sealed {
    /// The type of the pair's values.
    type Value: Component;
    /// The read-only form, `&V`.
    type ReadOnlyData: PairValueData<Value = Self::Value, ReadOnlyData = Self::ReadOnlyData>
        + ReadOnlyQueryData;
    /// Whether the data writes the pair.
    const IS_WRITE: bool;
}

impl<V: Component> sealed::Sealed for &V {}

impl<V: Component> PairValueData for &V {
    type Value = V;
    type ReadOnlyData = Self;
    const IS_WRITE: bool = false;
}

impl<V: Component<Mutability = Mutable>> sealed::Sealed for &mut V {}

impl<'a, V: Component<Mutability = Mutable>> PairValueData for &'a mut V {
    type Value = V;
    type ReadOnlyData = &'a V;
    const IS_WRITE: bool = true;
}

/// Query data that fetches the pair `(R, T)` of a relationship `R` that stores its own values,
/// where `T` is the target's component type. `D` is `&R` or `&mut R`.
///
/// The pair must store values of `R`, or be a tag (see [`PairType`]); creating the query
/// panics otherwise. Use [`PairSecond`] for pairs that store values of `T`.
///
/// Access is recorded on the wildcard `(R, *)`, as for [`Pairs`]: two `PairFirst<&mut R, _>` in
/// one query conflict, even with different targets.
///
/// ```
/// # use bevy_ecs::{prelude::*, query::PairFirst};
/// #[derive(Component)]
/// struct Position(f32, f32);
///
/// #[derive(Component)]
/// struct Begin;
///
/// #[derive(Component)]
/// struct End;
///
/// let mut world = World::new();
/// let begin = world.register_component::<Begin>().entity();
/// let end = world.register_component::<End>().entity();
/// world
///     .spawn_empty()
///     .insert_pair(begin, Position(0., 0.))
///     .insert_pair(end, Position(10., 20.));
///
/// let mut query = world.query::<(PairFirst<&Position, Begin>, PairFirst<&Position, End>)>();
/// let (from, to) = query.single(&world).unwrap();
/// assert_eq!(to.0 - from.0, 10.);
/// ```
pub struct PairFirst<D, T>(PhantomData<(D, T)>);

/// Query data that fetches the pair `(R, T)` that stores values of its target's component `T`.
/// `D` is `&T` or `&mut T`.
///
/// The pair must store values of `T`: `R` is zero-sized and has no
/// [`PairIsTag`](crate::component::PairIsTag), and `T` has a size (see [`PairType`]). Creating
/// the query panics otherwise. Use [`PairFirst`] for the other pairs.
///
/// Access is recorded on the wildcard `(R, *)`, as for [`Pairs`]: two `PairSecond<R, &mut _>`
/// in one query conflict, even with different targets.
///
/// ```
/// # use bevy_ecs::{prelude::*, query::PairSecond};
/// #[derive(Component)]
/// struct Eats;
///
/// #[derive(Component)]
/// struct Apples(u32);
///
/// let mut world = World::new();
/// world.spawn_empty().insert_pair_second::<Eats, Apples>(Apples(3));
///
/// let mut query = world.query::<PairSecond<Eats, &mut Apples>>();
/// for mut apples in query.iter_mut(&mut world) {
///     apples.0 -= 1;
/// }
/// let mut query = world.query::<PairSecond<Eats, &Apples>>();
/// assert_eq!(query.single(&world).unwrap().0, 2);
/// ```
pub struct PairSecond<R, D>(PhantomData<(R, D)>);

/// The state of [`PairFirst`] and [`PairSecond`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PairTermState {
    /// The pair `(R, T)`.
    pub pair: ComponentId,
    /// The wildcard `(R, *)`.
    pub wildcard: ComponentId,
}

impl PairTermState {
    fn init<R: Component, T: Component>(world: &mut World, part: PairPart) -> Self {
        let pair = world.typed_pair_id::<R, T>();
        Self::from_pair::<R, T>(world.components(), pair, part)
    }

    fn get<R: Component, T: Component>(components: &Components, part: PairPart) -> Option<Self> {
        let relationship = components.component_id::<R>()?;
        let target = components.component_id::<T>()?.entity();
        let pair = components.pair_id(relationship, target)?;
        Some(Self::from_pair::<R, T>(components, pair, part))
    }

    /// Panics unless the pair `(R, T)` stores values of its `part`.
    fn from_pair<R: Component, T: Component>(
        components: &Components,
        pair: ComponentId,
        part: PairPart,
    ) -> Self {
        let r = DebugName::type_name::<R>();
        let t = DebugName::type_name::<T>();
        match (part, components.pair_type(pair).expect("a registered pair")) {
            (PairPart::First, PairType::Target) => {
                panic!("the pair ({r}, {t}) stores values of {t}; use `PairSecond<{r}, &{t}>`")
            }
            (PairPart::Second, PairType::Relationship) => {
                panic!("the pair ({r}, {t}) stores values of {r}; use `PairFirst<&{r}, {t}>`")
            }
            (PairPart::Second, PairType::Tag) => {
                panic!("the pair ({r}, {t}) is a tag; use `PairFirst<&{r}, {t}>`")
            }
            _ => {}
        }
        let (relationship, _) = components.pair_parts(pair).expect("a pair");
        Self {
            pair,
            wildcard: components
                .relationship_wildcard(relationship)
                .expect("registered with the pair"),
        }
    }
}

/// Implements the query traits of a single-pair term, `$name<$generics>`, whose pair is
/// `($R, $T)` and whose data `D` fetches the values of the pair's `$part`.
macro_rules! pair_term {
    ($name:ident<$first:ident, $second:ident>, $R:ty, $T:ty, $part:expr) => {
        // SAFETY:
        // `fetch` reads or writes the pair `(R, T)` on the current entity through `D`, with the
        // pair's id as `D`'s state. The pair copies the descriptor of `D::Value`, as
        // `init_state` and `get_state` check, so `D` accesses it as one of its own components.
        // `update_component_access` adds read or write access to `(R, *)`, which stands for
        // every pair of `R`, as `D` does, and panics when appropriate.
        // `update_component_access` adds a `With` filter for `(R, T)` and `(R, *)`.
        // This is sound because `matches_component_set` returns whether the set matches
        // `(R, T)`, and every set with `(R, T)` matches `(R, *)`.
        unsafe impl<$first, $second> WorldQuery for $name<$first, $second>
        where
            $R: Component,
            $T: Component,
            D: PairValueData,
        {
            type Fetch<'w> = <D as WorldQuery>::Fetch<'w>;
            type State = PairTermState;

            fn shrink_fetch<'wlong: 'wshort, 'wshort>(
                fetch: Self::Fetch<'wlong>,
            ) -> Self::Fetch<'wshort> {
                D::shrink_fetch(fetch)
            }

            #[inline]
            unsafe fn init_fetch<'w, 's>(
                world: UnsafeWorldCell<'w>,
                state: &'s Self::State,
                last_run: Tick,
                this_run: Tick,
            ) -> Self::Fetch<'w> {
                // SAFETY: the caller's guarantees hold for `D` with the pair's id, as above.
                unsafe { D::init_fetch(world, &state.pair, last_run, this_run) }
            }

            // The pair's storage type is `D::Value`'s.
            const IS_DENSE: bool = D::IS_DENSE;

            #[inline]
            unsafe fn set_archetype<'w, 's>(
                fetch: &mut Self::Fetch<'w>,
                state: &'s Self::State,
                archetype_id: ArchetypeId,
                archetype: &'w Archetype,
                table_id: TableId,
                table: &'w Table,
            ) {
                // SAFETY: the caller's guarantees hold for `D` with the pair's id, as above.
                unsafe {
                    D::set_archetype(fetch, &state.pair, archetype_id, archetype, table_id, table);
                }
            }

            #[inline]
            unsafe fn set_table<'w, 's>(
                fetch: &mut Self::Fetch<'w>,
                state: &'s Self::State,
                table_id: TableId,
                table: &'w Table,
            ) {
                // SAFETY: the caller's guarantees hold for `D` with the pair's id, as above.
                unsafe { D::set_table(fetch, &state.pair, table_id, table) }
            }

            fn update_component_access(state: &Self::State, access: &mut FilteredAccess) {
                if D::IS_WRITE {
                    assert!(
                        !access.access().has_read(state.wildcard),
                        "{} conflicts with a previous access to a pair of the same relationship in this query. Mutable access must be unique.",
                        DebugName::type_name::<Self>(),
                    );
                    access.add_write(state.wildcard);
                } else {
                    assert!(
                        !access.access().has_write(state.wildcard),
                        "{} conflicts with a previous access to a pair of the same relationship in this query. Shared access cannot coincide with exclusive access.",
                        DebugName::type_name::<Self>(),
                    );
                    access.add_read(state.wildcard);
                }
                access.and_with(state.pair);
            }

            fn init_nested_access(
                _state: &Self::State,
                _component_access_set: &mut FilteredAccessSet,
            ) -> Result<(), FilteredAccessSet> {
                Ok(())
            }

            fn init_state(world: &mut World) -> Self::State {
                PairTermState::init::<$R, $T>(world, $part)
            }

            fn get_state(components: &Components) -> Option<Self::State> {
                PairTermState::get::<$R, $T>(components, $part)
            }

            fn matches_component_set(
                state: &Self::State,
                set_contains_id: &impl Fn(ComponentId) -> bool,
            ) -> bool {
                set_contains_id(state.pair)
            }

            fn update_archetypes(_state: &mut Self::State, _world: UnsafeWorldCell) {}
        }

        // SAFETY: the read-only form has the same state, and reads where `Self` reads or
        // writes.
        unsafe impl<$first, $second> QueryData for $name<$first, $second>
        where
            $R: Component,
            $T: Component,
            D: PairValueData,
        {
            const IS_READ_ONLY: bool = !D::IS_WRITE;
            const IS_ARCHETYPAL: bool = true;
            type ReadOnly = pair_term!(@read_only $name<$first, $second>);
            type Item<'w, 's> = D::Item<'w, 's>;

            fn shrink<'wlong: 'wshort, 'wshort, 's>(
                item: Self::Item<'wlong, 's>,
            ) -> Self::Item<'wshort, 's> {
                D::shrink(item)
            }

            #[inline(always)]
            unsafe fn fetch<'w, 's>(
                state: &'s Self::State,
                fetch: &mut Self::Fetch<'w>,
                entity: Entity,
                table_row: TableRow,
            ) -> Option<Self::Item<'w, 's>> {
                // SAFETY: the caller's guarantees hold for `D` with the pair's id, as above.
                unsafe { D::fetch(&state.pair, fetch, entity, table_row) }
            }

            fn iter_access(state: &Self::State) -> impl Iterator<Item = EcsAccessType<'_>> {
                core::iter::once(EcsAccessType::Component(if D::IS_WRITE {
                    EcsAccessLevel::Write(state.wildcard)
                } else {
                    EcsAccessLevel::Read(state.wildcard)
                }))
            }
        }

        // SAFETY: `D` accesses only the current entity.
        unsafe impl<$first, $second> IterQueryData for $name<$first, $second>
        where
            $R: Component,
            $T: Component,
            D: PairValueData + IterQueryData,
        {
        }

        // SAFETY: `D` is read only.
        unsafe impl<$first, $second> ReadOnlyQueryData for $name<$first, $second>
        where
            $R: Component,
            $T: Component,
            D: PairValueData<ReadOnlyData = D> + ReadOnlyQueryData,
        {
        }

        // SAFETY: `D` accesses only the current entity.
        unsafe impl<$first, $second> SingleEntityQueryData for $name<$first, $second>
        where
            $R: Component,
            $T: Component,
            D: PairValueData + SingleEntityQueryData,
        {
        }

        impl<$first, $second> ReleaseStateQueryData for $name<$first, $second>
        where
            $R: Component,
            $T: Component,
            D: PairValueData + ReleaseStateQueryData,
        {
            fn release_state<'w>(item: Self::Item<'w, '_>) -> Self::Item<'w, 'static> {
                D::release_state(item)
            }
        }

        impl<$first, $second> ArchetypeQueryData for $name<$first, $second>
        where
            $R: Component,
            $T: Component,
            D: PairValueData + ArchetypeQueryData,
        {
        }
    };
    (@read_only PairFirst<$first:ident, $second:ident>) => {
        PairFirst<D::ReadOnlyData, $second>
    };
    (@read_only PairSecond<$first:ident, $second:ident>) => {
        PairSecond<$first, D::ReadOnlyData>
    };
}

pair_term!(PairFirst<D, T>, D::Value, T, PairPart::First);
pair_term!(PairSecond<R, D>, R, D::Value, PairPart::Second);

/// Query data for one pair of the relationship `R` per result: the wildcard term `(R, *)`, or
/// `(R, _)` with [`First`].
///
/// `D` is [`Pair<R>`], which yields the pair's [`MatchedPair`] (its id, relationship and
/// target), `&R`, which yields `(target, Ref<R>)`, or `&mut R`, which yields
/// `(target, Mut<R>)`. The query matches entities with at least one pair of `R`.
///
/// [`Query::iter_matches`](crate::system::Query::iter_matches) yields one item per pair of `R`
/// on each entity, or only the first with `M` = [`First`]. Every other way of reading the query,
/// such as [`Query::iter`](crate::system::Query::iter) and [`Query::get`](crate::system::Query::get),
/// yields one item per entity, with its first pair of `R` in component order. Use [`Pairs`] to
/// read every pair of `R` inside one item instead.
///
/// Values are read as for [`Pairs`]: a zero-sized `R` is yielded for every pair, with the
/// pair's change ticks. Access is recorded on `(R, *)`.
///
/// ```
/// # use bevy_ecs::{prelude::*, query::{Pair, PairMatch}};
/// #[derive(Component)]
/// struct Eats;
///
/// let mut world = World::new();
/// let [apples, pears] = [(); 2].map(|_| world.spawn_empty().id());
/// let e = world
///     .spawn_empty()
///     .insert_pair(apples, Eats)
///     .insert_pair(pears, Eats)
///     .id();
///
/// let mut query = world.query::<(Entity, PairMatch<Pair<Eats>>)>();
/// let foods: Vec<Entity> = query.iter_matches(&world).map(|(_, eats)| eats.target).collect();
/// assert_eq!(foods, [apples, pears]);
/// // One item per entity, with the first match.
/// assert_eq!(query.iter(&world).count(), 1);
/// ```
pub struct PairMatch<D, M = Each>(PhantomData<(D, M)>);

/// The [`MatchMode::Each`] mode of [`PairMatch`]: one result per matching pair, `(R, *)`.
pub struct Each;

/// The [`MatchMode::First`] mode of [`PairMatch`]: at most one result, for the first matching
/// pair, `(R, _)`.
pub struct First;

/// [`Each`] or [`First`].
pub trait PairMatchMode: sealed::Sealed {
    /// The mode.
    const MODE: MatchMode;
}

impl sealed::Sealed for Each {}

impl PairMatchMode for Each {
    const MODE: MatchMode = MatchMode::Each;
}

impl sealed::Sealed for First {}

impl PairMatchMode for First {
    const MODE: MatchMode = MatchMode::First;
}

/// The pair that a [`PairMatch<Pair<R>>`](PairMatch) term resolved to.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct MatchedPair {
    /// The pair's id.
    pub id: ComponentId,
    /// The pair's relationship, `R`.
    pub relationship: ComponentId,
    /// The pair's target.
    pub target: Entity,
}

/// The state of [`PairMatch`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PairMatchState {
    /// The relationship and its wildcard `(R, *)`.
    pub pairs: PairsState,
    /// The index of the term among the query's match terms.
    pub term: u8,
}

impl PairMatchState {
    fn new(pairs: PairsState) -> Self {
        Self {
            pairs,
            term: u8::MAX,
        }
    }
}

/// The [`WorldQuery::Fetch`] type of [`PairMatch`].
#[derive(Clone, Copy)]
#[doc(hidden)]
pub struct PairMatchFetch<'w> {
    /// The pair of the current result, or `None` if the term matched nothing.
    pair: Option<ArchetypePair>,
    /// The table of the current archetype.
    table: Option<&'w Table>,
    sparse_sets: &'w SparseSets,
    components: &'w Components,
    last_run: Tick,
    this_run: Tick,
}

impl<'w> PairMatchFetch<'w> {
    /// Returns the current pair and the storage of `entity`, which is at `table_row` of the
    /// current archetype's table.
    #[inline]
    fn get(&self, entity: Entity, table_row: TableRow) -> (&ArchetypePair, PairsStorage<'w>) {
        let pair = self
            .pair
            .as_ref()
            .expect("`set_match` is called before `fetch` on an archetype with a matching pair");
        let storage = PairsStorage {
            table: self
                .table
                .expect("`set_archetype` is called before `fetch`"),
            sparse_sets: self.sparse_sets,
            entity,
            table_row,
            last_run: self.last_run,
            this_run: self.this_run,
        };
        (pair, storage)
    }
}

/// Implements the parts of [`WorldQuery`] that every [`PairMatch`] shares. `$access` adds the
/// term's access to `(R, *)`.
macro_rules! pair_match_world_query {
    ($access:expr) => {
        type Fetch<'w> = PairMatchFetch<'w>;
        type State = PairMatchState;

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
            PairMatchFetch {
                pair: None,
                table: None,
                // SAFETY: the query only reads the pairs it has access to, and the storage
                // layout is not changed while the fetch lives.
                sparse_sets: unsafe { &world.storages().sparse_sets },
                components: world.components(),
                last_run,
                this_run,
            }
        }

        // The pairs of `R` differ between archetypes that share a table.
        const IS_DENSE: bool = false;

        #[inline]
        unsafe fn set_archetype<'w, 's>(
            fetch: &mut Self::Fetch<'w>,
            _state: &'s Self::State,
            _archetype_id: ArchetypeId,
            _archetype: &'w Archetype,
            _table_id: TableId,
            table: &'w Table,
        ) {
            fetch.table = Some(table);
            fetch.pair = None;
        }

        #[inline]
        unsafe fn set_table<'w, 's>(
            _fetch: &mut Self::Fetch<'w>,
            _state: &'s Self::State,
            _table_id: TableId,
            _table: &'w Table,
        ) {
            unreachable!("`PairMatch` is not dense");
        }

        fn update_component_access(state: &Self::State, access: &mut FilteredAccess) {
            let add: fn(&PairsState, &mut FilteredAccess) = $access;
            add(&state.pairs, access);
        }

        fn init_nested_access(
            _state: &Self::State,
            _component_access_set: &mut FilteredAccessSet,
        ) -> Result<(), FilteredAccessSet> {
            Ok(())
        }

        fn init_state(world: &mut World) -> Self::State {
            PairMatchState::new(PairsState::init::<R>(world))
        }

        fn get_state(components: &Components) -> Option<Self::State> {
            PairsState::get::<R>(components).map(PairMatchState::new)
        }

        fn matches_component_set(
            state: &Self::State,
            set_contains_id: &impl Fn(ComponentId) -> bool,
        ) -> bool {
            set_contains_id(state.pairs.wildcard)
        }

        fn update_archetypes(_state: &mut Self::State, _world: UnsafeWorldCell) {}

        fn init_match_terms(state: &mut Self::State, terms: &mut Vec<MatchTerm>) {
            state.term = terms.len().try_into().unwrap_or(u8::MAX);
            terms.push(MatchTerm::new(state.pairs.wildcard, M::MODE));
        }

        #[inline]
        unsafe fn set_match<'w>(
            fetch: &mut Self::Fetch<'w>,
            state: &Self::State,
            matched: &[MatchedId],
        ) {
            let matched = matched[state.term as usize];
            fetch.pair = if matched.id == state.pairs.wildcard {
                // An optional term that matched nothing.
                None
            } else {
                let (relationship, target) = fetch
                    .components
                    .pair_parts(matched.id)
                    .expect("a wildcard of a relationship matches its pairs");
                debug_assert!(
                    size_of::<R>() == 0
                        || fetch.components.pair_type(matched.id) == Some(PairType::Relationship),
                    "every pair of a relationship that has a size stores the relationship"
                );
                Some(ArchetypePair {
                    id: matched.id,
                    relationship,
                    target,
                    column: matched.column,
                })
            };
        }
    };
}

// SAFETY:
// `fetch` reads no component.
// `update_component_access` adds a `With` filter for `(R, *)`.
// This is sound because `matches_component_set` returns whether the set matches `(R, *)`.
unsafe impl<R: Component, M: PairMatchMode> WorldQuery for PairMatch<Pair<R>, M> {
    pair_match_world_query!(|state, access| access.and_with(state.wildcard));
}

// SAFETY: `Self` is the same as `Self::ReadOnly`
unsafe impl<R: Component, M: PairMatchMode> QueryData for PairMatch<Pair<R>, M> {
    const IS_READ_ONLY: bool = true;
    const IS_ARCHETYPAL: bool = true;
    type ReadOnly = Self;
    type Item<'w, 's> = MatchedPair;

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
        let (pair, _) = fetch.get(entity, table_row);
        Some(MatchedPair {
            id: pair.id,
            relationship: pair.relationship,
            target: pair.target,
        })
    }

    fn iter_access(_state: &Self::State) -> impl Iterator<Item = EcsAccessType<'_>> {
        core::iter::empty()
    }
}

// SAFETY:
// `fetch` reads the current pair of `R` on the current entity.
// This is sound because `update_component_access` adds read access to `(R, *)`, which stands for
// every pair of `R`, and panics when appropriate.
// `update_component_access` adds a `With` filter for `(R, *)`.
// This is sound because `matches_component_set` returns whether the set matches `(R, *)`.
unsafe impl<R: Component, M: PairMatchMode> WorldQuery for PairMatch<&R, M> {
    pair_match_world_query!(|state, access| {
        assert!(
            !access.access().has_write(state.wildcard),
            "PairMatch<&{}> conflicts with a previous access in this query. Shared access cannot coincide with exclusive access.",
            DebugName::type_name::<R>(),
        );
        access.add_read(state.wildcard);
    });
}

// SAFETY: `Self` is the same as `Self::ReadOnly`
unsafe impl<R: Component, M: PairMatchMode> QueryData for PairMatch<&R, M> {
    const IS_READ_ONLY: bool = true;
    const IS_ARCHETYPAL: bool = true;
    type ReadOnly = Self;
    type Item<'w, 's> = (Entity, Ref<'w, R>);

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
        let (pair, storage) = fetch.get(entity, table_row);
        // SAFETY:
        // - the pair is one of the entity's archetype, whose table is `storage.table`.
        // - the query has read access to every pair of `R` on this entity.
        let (value, cells) = unsafe { storage.get(pair) };
        // SAFETY: the pairs of a relationship that has a size store values of it, the pairs of
        // a zero-sized relationship may store anything, and the access is as above.
        let value = unsafe {
            Ref {
                value: if size_of::<R>() == 0 {
                    // The pair's column may be aligned for its target's component, not for `R`.
                    NonNull::<R>::dangling().as_ref()
                } else {
                    value.deref::<R>()
                },
                ticks: ComponentTicksRef::from_tick_cells(
                    cells,
                    storage.last_run,
                    storage.this_run,
                ),
            }
        };
        Some((pair.target, value))
    }

    fn iter_access(state: &Self::State) -> impl Iterator<Item = EcsAccessType<'_>> {
        core::iter::once(EcsAccessType::Component(EcsAccessLevel::Read(
            state.pairs.wildcard,
        )))
    }
}

// SAFETY:
// `fetch` reads and writes the current pair of `R` on the current entity.
// This is sound because `update_component_access` adds write access to `(R, *)`, which stands
// for every pair of `R`, and panics when appropriate.
// `update_component_access` adds a `With` filter for `(R, *)`.
// This is sound because `matches_component_set` returns whether the set matches `(R, *)`.
// The accesses of `PairMatch<&R, M>` are a subset of the accesses of `Self`.
unsafe impl<'__w, R: Component<Mutability = Mutable>, M: PairMatchMode> WorldQuery
    for PairMatch<&'__w mut R, M>
{
    pair_match_world_query!(|state, access| {
        assert!(
            !access.access().has_read(state.wildcard),
            "PairMatch<&mut {}> conflicts with a previous access in this query. Mutable access must be unique.",
            DebugName::type_name::<R>(),
        );
        access.add_write(state.wildcard);
    });
}

// SAFETY: access of `PairMatch<&R, M>` is a subset of `PairMatch<&mut R, M>`
unsafe impl<'__w, R: Component<Mutability = Mutable>, M: PairMatchMode> QueryData
    for PairMatch<&'__w mut R, M>
{
    const IS_READ_ONLY: bool = false;
    const IS_ARCHETYPAL: bool = true;
    type ReadOnly = PairMatch<&'__w R, M>;
    type Item<'w, 's> = (Entity, Mut<'w, R>);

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
        let (pair, storage) = fetch.get(entity, table_row);
        // SAFETY:
        // - the pair is one of the entity's archetype, whose table is `storage.table`.
        // - the query has write access to every pair of `R` on this entity, and the caller
        //   ensures no other item for this entity is alive.
        let (value, cells) = unsafe { storage.get(pair) };
        // SAFETY: the pairs of a relationship that has a size store values of it, the pairs of
        // a zero-sized relationship may store anything, and the access is as above.
        let value = unsafe {
            Mut {
                value: if size_of::<R>() == 0 {
                    // The pair's column may be aligned for its target's component, not for `R`.
                    NonNull::<R>::dangling().as_mut()
                } else {
                    value.assert_unique().deref_mut::<R>()
                },
                ticks: ComponentTicksMut::from_tick_cells(
                    cells,
                    storage.last_run,
                    storage.this_run,
                ),
            }
        };
        Some((pair.target, value))
    }

    fn iter_access(state: &Self::State) -> impl Iterator<Item = EcsAccessType<'_>> {
        core::iter::once(EcsAccessType::Component(EcsAccessLevel::Write(
            state.pairs.wildcard,
        )))
    }
}

/// Implements the marker traits of `PairMatch<$D, M>`.
macro_rules! pair_match_traits {
    ($($D:ty => [$($bounds:tt)*]),*) => {$(
        // SAFETY: access is only on the current entity, and each entity is yielded once per
        // match only by `QueryMatchIter`, which lends items unless the data is read-only.
        unsafe impl<R: $($bounds)*, M: PairMatchMode> IterQueryData for PairMatch<$D, M> {}

        // SAFETY: access is only on the current entity
        unsafe impl<R: $($bounds)*, M: PairMatchMode> SingleEntityQueryData for PairMatch<$D, M> {}

        impl<R: $($bounds)*, M: PairMatchMode> ReleaseStateQueryData for PairMatch<$D, M> {
            fn release_state<'w>(item: Self::Item<'w, '_>) -> Self::Item<'w, 'static> {
                item
            }
        }

        impl<R: $($bounds)*, M: PairMatchMode> ArchetypeQueryData for PairMatch<$D, M> {}
    )*};
}

pair_match_traits!(
    Pair<R> => [Component],
    &R => [Component],
    &mut R => [Component<Mutability = Mutable>]
);

// SAFETY: access is read only
unsafe impl<R: Component, M: PairMatchMode> ReadOnlyQueryData for PairMatch<Pair<R>, M> {}

// SAFETY: access is read only
unsafe impl<R: Component, M: PairMatchMode> ReadOnlyQueryData for PairMatch<&R, M> {}

/// Query data that yields the id each wildcard match term of the query resolved to, for the
/// current result: the general form of flecs's `it.ids`.
///
/// The ids are in term order: the terms of the query's data, then of its filter, then those
/// added by [`QueryBuilder::match_pair`](crate::query::QueryBuilder::match_pair) and
/// [`QueryBuilder::match_id`](crate::query::QueryBuilder::match_id), in call order. See
/// [`QueryState::match_terms`](crate::query::QueryState::match_terms). An optional term that
/// matched nothing reports its own wildcard.
///
/// Use it with [`Query::iter_matches`](crate::system::Query::iter_matches) to read terms that a
/// typed query cannot name, such as `(*, T)`, `(*, *)` and `*`.
///
/// ```
/// # use bevy_ecs::{component::WILDCARD, prelude::*, query::Matched};
/// #[derive(Component)]
/// struct Eats;
///
/// #[derive(Component)]
/// struct Grows;
///
/// let mut world = World::new();
/// let apples = world.spawn_empty().id();
/// let e = world
///     .spawn_empty()
///     .insert_pair(apples, Eats)
///     .insert_pair(apples, Grows)
///     .id();
///
/// // `(*, apples)`
/// let mut query = QueryBuilder::<(Entity, Matched)>::new(&mut world)
///     .match_pair(WILDCARD, apples)
///     .build();
/// let eats = world.pair_id::<Eats>(apples);
/// let grows = world.pair_id::<Grows>(apples);
/// let mut pairs: Vec<_> = query.iter_matches(&world).map(|(_, ids)| ids[0].id).collect();
/// pairs.sort();
/// let mut expected = vec![eats, grows];
/// expected.sort();
/// assert_eq!(pairs, expected);
/// ```
pub struct Matched;

// SAFETY:
// `fetch` reads no component, and `update_component_access` adds no access or filter.
unsafe impl WorldQuery for Matched {
    type Fetch<'w> = MatchedIds;
    type State = ();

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
        MatchedIds::EMPTY
    }

    // A query with match terms is never dense, and without them there is nothing to fetch.
    const IS_DENSE: bool = true;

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
    unsafe fn set_table<'w, 's>(
        _fetch: &mut Self::Fetch<'w>,
        _state: &'s Self::State,
        _table_id: TableId,
        _table: &'w Table,
    ) {
    }

    fn update_component_access(_state: &Self::State, _access: &mut FilteredAccess) {}

    fn init_nested_access(
        _state: &Self::State,
        _component_access_set: &mut FilteredAccessSet,
    ) -> Result<(), FilteredAccessSet> {
        Ok(())
    }

    fn init_state(_world: &mut World) -> Self::State {}

    fn get_state(_components: &Components) -> Option<Self::State> {
        Some(())
    }

    fn matches_component_set(
        _state: &Self::State,
        _set_contains_id: &impl Fn(ComponentId) -> bool,
    ) -> bool {
        true
    }

    fn update_archetypes(_state: &mut Self::State, _world: UnsafeWorldCell) {}

    #[inline]
    unsafe fn set_match<'w>(
        fetch: &mut Self::Fetch<'w>,
        _state: &Self::State,
        matched: &[MatchedId],
    ) {
        *fetch = MatchedIds::from_row(matched);
    }
}

// SAFETY: `Self` is the same as `Self::ReadOnly`
unsafe impl QueryData for Matched {
    const IS_READ_ONLY: bool = true;
    const IS_ARCHETYPAL: bool = true;
    type ReadOnly = Self;
    type Item<'w, 's> = MatchedIds;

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
unsafe impl IterQueryData for Matched {}

// SAFETY: access is read only
unsafe impl ReadOnlyQueryData for Matched {}

// SAFETY: access is only on the current entity
unsafe impl SingleEntityQueryData for Matched {}

impl ReleaseStateQueryData for Matched {
    fn release_state<'w>(item: Self::Item<'w, '_>) -> Self::Item<'w, 'static> {
        item
    }
}

impl ArchetypeQueryData for Matched {}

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

    /// A zero-sized relationship.
    #[derive(Component)]
    struct Eats;

    #[derive(Component, Debug, PartialEq, Eq, Clone, Copy)]
    struct Apples(u32);

    #[derive(Component, Debug, PartialEq, Eq, Clone, Copy)]
    #[component(storage = "SparseSet")]
    struct Pears(u32);

    /// A zero-sized component used as a pair target.
    #[derive(Component)]
    struct Begin;

    #[test]
    fn pair_terms_fetch_table_and_sparse_set_pairs() {
        let mut world = World::new();
        let begin = world.register_component::<Begin>().entity();
        let e = world
            .spawn(A)
            .insert_pair_second::<Eats, Apples>(Apples(1))
            .insert_pair_second::<Eats, Pears>(Pears(2))
            .insert_pair(begin, Likes(3))
            .insert_pair(begin, Owes(4))
            .id();
        let other = world.spawn(A).insert_pair(begin, Likes(5)).id();

        let mut query = world.query::<(
            PairSecond<Eats, &Apples>,
            PairSecond<Eats, &Pears>,
            PairFirst<&Likes, Begin>,
            PairFirst<&Owes, Begin>,
        )>();
        assert_eq!(
            query.single(&world).unwrap(),
            (&Apples(1), &Pears(2), &Likes(3), &Owes(4))
        );

        let mut query = world.query::<(Entity, PairFirst<&Likes, Begin>)>();
        let mut items: Vec<(Entity, Likes)> =
            query.iter(&world).map(|(e, likes)| (e, *likes)).collect();
        items.sort_by_key(|&(_, likes)| likes.0);
        assert_eq!(items, vec![(e, Likes(3)), (other, Likes(5))]);

        let mut query =
            world.query_filtered::<(Entity, Option<PairSecond<Eats, &Pears>>), With<A>>();
        let mut items: Vec<(Entity, Option<u32>)> = query
            .iter(&world)
            .map(|(e, pears)| (e, pears.map(|pears| pears.0)))
            .collect();
        items.sort();
        let mut expected = vec![(e, Some(2)), (other, None)];
        expected.sort();
        assert_eq!(items, expected);

        let mut query =
            world.query::<(PairSecond<Eats, &mut Pears>, PairFirst<&mut Likes, Begin>)>();
        let (mut pears, mut likes) = query.single_mut(&mut world).unwrap();
        pears.0 += 10;
        likes.0 += 10;
        assert_eq!(
            world.entity(e).get_pair_second::<Eats, Pears>(),
            Some(&Pears(12))
        );
        assert_eq!(world.entity(e).get_pair::<Likes>(begin), Some(&Likes(13)));
    }

    #[test]
    fn pair_terms_detect_changes() {
        let mut world = World::new();
        let e = world
            .spawn_empty()
            .insert_pair_second::<Eats, Apples>(Apples(1))
            .id();
        let system = world.register_system(|mut query: Query<PairSecond<Eats, &mut Apples>>| {
            query.single_mut().unwrap().is_changed()
        });
        let changed = |world: &mut World| world.run_system(system).unwrap();
        assert!(changed(&mut world));
        assert!(!changed(&mut world));
        world
            .entity_mut(e)
            .get_pair_second_mut::<Eats, Apples>()
            .unwrap()
            .0 += 1;
        assert!(changed(&mut world));
    }

    #[test]
    #[should_panic(expected = "use `PairSecond<")]
    fn pair_first_on_a_target_typed_pair_panics() {
        let mut world = World::new();
        world.query::<PairFirst<&Eats, Apples>>();
    }

    #[test]
    #[should_panic(expected = "use `PairFirst<")]
    fn pair_second_on_a_relationship_typed_pair_panics() {
        let mut world = World::new();
        world.query::<PairSecond<Likes, &Apples>>();
    }

    #[test]
    #[should_panic(expected = "is a tag")]
    fn pair_second_on_a_tag_pair_panics() {
        let mut world = World::new();
        world.query::<PairSecond<Eats, &Begin>>();
    }

    #[test]
    fn pairs_of_a_zero_sized_relationship_include_target_typed_pairs() {
        let mut world = World::new();
        let bob = world.spawn_empty().id();
        let apples = world.register_component::<Apples>().entity();
        let pears = world.register_component::<Pears>().entity();
        world
            .spawn_empty()
            .insert_pair(bob, Eats)
            .insert_pair_second::<Eats, Apples>(Apples(1))
            .insert_pair_second::<Eats, Pears>(Pears(2));
        let mut query = world.query::<Pairs<&Eats>>();
        let mut targets: Vec<Entity> = query
            .iter(&world)
            .flat_map(|pairs| pairs.map(|(target, _)| target))
            .collect();
        targets.sort();
        let mut expected = vec![bob, apples, pears];
        expected.sort();
        assert_eq!(targets, expected);

        // Writing the zero-sized relationship marks the pair changed, and leaves its value.
        world.increment_change_tick();
        let mut query = world.query::<Pairs<&mut Eats>>();
        for pairs in query.iter_mut(&mut world) {
            for (_, mut eats) in pairs {
                eats.set_changed();
            }
        }
        let mut query = world.query::<PairSecond<Eats, &Apples>>();
        assert_eq!(query.single(&world).unwrap(), &Apples(1));
    }

    #[test]
    fn with_pair_of_a_zero_sized_relationship_is_not_dense() {
        let mut world = World::new();
        let with = world
            .spawn(A)
            .insert_pair_second::<Eats, Pears>(Pears(1))
            .id();
        // Same table as `with`: the pair is in a sparse set.
        world.spawn(A);
        let mut query = world.query_filtered::<Entity, (With<A>, WithPair<Eats>)>();
        assert_eq!(query.iter(&world).collect::<Vec<_>>(), vec![with]);
        let mut query = world.query_filtered::<Entity, (With<A>, WithoutPair<Eats>)>();
        assert_eq!(query.iter(&world).count(), 1);
    }

    #[test]
    fn pair_terms_access_their_relationship_wildcard() {
        #[derive(Component)]
        struct End;

        let mut world = World::new();
        // Reads of two pairs of one relationship do not conflict.
        world.query::<(PairFirst<&Likes, Begin>, PairFirst<&Likes, End>)>();

        let second = world.query::<PairSecond<Eats, &mut Apples>>();
        let pairs = world.query::<Pairs<&Eats>>();
        assert!(!second
            .component_access()
            .access()
            .is_compatible(pairs.component_access().access()));
        let plain = world.query::<&mut Apples>();
        assert!(plain
            .component_access()
            .access()
            .is_compatible(second.component_access().access()));

        // The pair is locked, so despawning its target would leave a tombstone.
        let pair = world.typed_pair_id::<Eats, Apples>();
        assert!(world.components().is_delete_locked(pair));
    }

    #[test]
    #[should_panic(
        expected = "conflicts with a previous access to a pair of the same relationship"
    )]
    fn writing_two_pairs_of_one_relationship_in_one_query_panics() {
        #[derive(Component)]
        struct End;

        let mut world = World::new();
        world.query::<(PairFirst<&mut Likes, Begin>, PairFirst<&mut Likes, End>)>();
    }

    #[derive(Component, Debug, PartialEq, Eq, Clone, Copy)]
    struct Hunger(u32);

    /// Spawns an entity that eats apples and pears, and one that eats bob, with a `Hunger`.
    fn diets(world: &mut World) -> ([Entity; 3], [Entity; 2]) {
        let [apples, pears, bob] = [(); 3].map(|()| world.spawn_empty().id());
        let e = world
            .spawn(Hunger(10))
            .insert_pair(apples, Likes(1))
            .insert_pair(pears, Likes(2))
            .id();
        let f = world.spawn(Hunger(20)).insert_pair(bob, Likes(3)).id();
        ([apples, pears, bob], [e, f])
    }

    #[test]
    fn iter_matches_yields_an_item_per_pair() {
        let mut world = World::new();
        let ([apples, pears, bob], [e, f]) = diets(&mut world);

        let mut query = world.query::<(Entity, PairMatch<Pair<Likes>>)>();
        let mut items: Vec<(Entity, Entity)> = query
            .iter_matches(&world)
            .map(|(entity, pair)| (entity, pair.target))
            .collect();
        items.sort();
        let mut expected = vec![(e, apples), (e, pears), (f, bob)];
        expected.sort();
        assert_eq!(items, expected);
        assert_eq!(query.iter_matches(&world).size_hint(), (3, Some(3)));

        // Plain iteration and `get` yield each entity once, with its first pair.
        let items: Vec<(Entity, MatchedPair)> = query.iter(&world).collect();
        assert_eq!(items.len(), 2);
        let likes = world.components().component_id::<Likes>().unwrap();
        for (_, pair) in &items {
            assert_eq!(pair.relationship, likes);
        }
        assert_eq!(query.get(&world, f).unwrap().1.target, bob);
        let (_, pair) = query.get(&world, e).unwrap();
        let expected_first = [apples, pears]
            .map(|t| world.components().pair_id(likes, t).unwrap())
            .into_iter()
            .min()
            .unwrap();
        assert_eq!(pair.id, expected_first);
        assert_eq!(
            items.iter().find(|(entity, _)| *entity == e).unwrap().1,
            pair
        );
    }

    #[test]
    fn the_goal_scenario() {
        let mut world = World::new();
        let eats = world.register_component::<Eats>();
        world.register_component::<A>();
        let [apples, pears, bob] = [(); 3].map(|()| world.spawn_empty().id());
        let e = world
            .spawn_empty()
            .insert_pair(apples, Eats)
            .insert_pair(pears, Eats)
            .insert_pair(bob, Likes(1))
            .id();

        let mut query = world.query::<(Entity, PairMatch<Pair<Eats>>)>();
        let foods: Vec<Entity> = query
            .iter_matches(&world)
            .map(|(entity, pair)| {
                assert_eq!(entity, e);
                assert_eq!(pair.relationship, eats);
                pair.target
            })
            .collect();
        assert_eq!(foods, [apples, pears]);
        assert_eq!(query.iter(&world).count(), 1);

        let mut query = world.query::<PairMatch<Pair<Eats>, First>>();
        assert_eq!(query.iter_matches(&world).count(), 1);
        assert_eq!(query.iter_matches(&world).next().unwrap().target, apples);
    }

    #[test]
    fn iter_matches_mut_writes_each_pair() {
        let mut world = World::new();
        let ([apples, pears, bob], [e, f]) = diets(&mut world);
        let mut query = world.query::<(&mut Hunger, PairMatch<&mut Likes>)>();
        let mut iter = query.iter_matches_mut(&mut world);
        let mut count = 0;
        while let Some((mut hunger, (_target, mut likes))) = iter.fetch_next() {
            hunger.0 -= likes.0;
            likes.0 *= 10;
            count += 1;
        }
        assert_eq!(count, 3);
        assert_eq!(world.get::<Hunger>(e), Some(&Hunger(7)));
        assert_eq!(world.get::<Hunger>(f), Some(&Hunger(17)));
        assert_eq!(world.entity(e).get_pair::<Likes>(apples), Some(&Likes(10)));
        assert_eq!(world.entity(e).get_pair::<Likes>(pears), Some(&Likes(20)));
        assert_eq!(world.entity(f).get_pair::<Likes>(bob), Some(&Likes(30)));

        let mut query = world.query::<PairMatch<&Likes>>();
        let mut values: Vec<u32> = query.iter_matches(&world).map(|(_, v)| v.0).collect();
        values.sort();
        assert_eq!(values, vec![10, 20, 30]);
    }

    #[test]
    fn pair_match_reads_sparse_set_and_zero_sized_pairs() {
        let mut world = World::new();
        let [t1, t2] = [(); 2].map(|()| world.spawn_empty().id());
        let apples = world.register_component::<Apples>().entity();
        world
            .spawn_empty()
            .insert_pair(t1, Owes(1))
            .insert_pair(t2, Owes(2))
            .insert_pair(t1, Eats)
            .insert_pair_second::<Eats, Apples>(Apples(3));
        let mut query = world.query::<PairMatch<&Owes>>();
        let mut owed: Vec<(Entity, u32)> =
            query.iter_matches(&world).map(|(t, v)| (t, v.0)).collect();
        owed.sort();
        let mut expected = vec![(t1, 1), (t2, 2)];
        expected.sort();
        assert_eq!(owed, expected);

        // A zero-sized relationship is read for every pair, whatever it stores.
        let mut query = world.query::<PairMatch<&Eats>>();
        let mut targets: Vec<Entity> = query.iter_matches(&world).map(|(t, _)| t).collect();
        targets.sort();
        let mut expected = vec![t1, apples];
        expected.sort();
        assert_eq!(targets, expected);
    }

    #[test]
    fn two_pair_match_terms_give_the_product() {
        let mut world = World::new();
        let [a, b, c] = [(); 3].map(|()| world.spawn_empty().id());
        world
            .spawn_empty()
            .insert_pair(a, Likes(1))
            .insert_pair(b, Likes(2))
            .insert_pair(a, Eats)
            .insert_pair(b, Eats)
            .insert_pair(c, Eats);
        let mut query = world.query::<(PairMatch<&Likes>, PairMatch<Pair<Eats>>)>();
        let items: Vec<(u32, Entity)> = query
            .iter_matches(&world)
            .map(|((_, likes), eats)| (likes.0, eats.target))
            .collect();
        assert_eq!(items, vec![(1, a), (1, b), (1, c), (2, a), (2, b), (2, c)]);
    }

    #[test]
    fn optional_pair_match() {
        let mut world = World::new();
        let t = world.spawn_empty().id();
        let with = world.spawn(A).insert_pair(t, Likes(1)).id();
        let without = world.spawn(A).id();
        let mut query =
            world.query_filtered::<(Entity, Option<PairMatch<&Likes>>, Matched), With<A>>();
        assert!(query.match_terms()[0].optional);
        let wildcard = query.match_terms()[0].id;
        let mut items: Vec<(Entity, Option<u32>, ComponentId)> = query
            .iter_matches(&world)
            .map(|(e, likes, matched)| (e, likes.map(|(_, l)| l.0), matched[0].id))
            .collect();
        items.sort();
        let mut expected = vec![
            (with, Some(1), world.pair_id::<Likes>(t)),
            (without, None, wildcard),
        ];
        expected.sort();
        assert_eq!(items, expected);
        assert_eq!(query.iter(&world).count(), 2);
    }

    #[test]
    fn pair_match_in_a_system_sees_new_archetypes() {
        let mut world = World::new();
        let system = world.register_system(|query: Query<PairMatch<&Likes>>| {
            let mut values: Vec<u32> = query.iter_matches().map(|(_, l)| l.0).collect();
            values.sort();
            values
        });
        assert_eq!(world.run_system(system).unwrap(), Vec::<u32>::new());
        let [t1, t2] = [(); 2].map(|()| world.spawn_empty().id());
        world.spawn_empty().insert_pair(t1, Likes(1));
        world
            .spawn(A)
            .insert_pair(t1, Likes(2))
            .insert_pair(t2, Likes(3));
        assert_eq!(world.run_system(system).unwrap(), vec![1, 2, 3]);
    }

    #[test]
    fn iter_matches_without_terms_is_iter() {
        let mut world = World::new();
        world.spawn(A);
        world.spawn((A, Likes(1)));
        let mut query = world.query::<Entity>();
        let mut matches: Vec<Entity> = query.iter_matches(&world).collect();
        let mut all: Vec<Entity> = query.iter(&world).collect();
        matches.sort();
        all.sort();
        assert_eq!(matches, all);
    }

    #[test]
    fn pair_match_access() {
        let mut world = World::new();
        let ids = world.query::<PairMatch<Pair<Likes>>>();
        let read = world.query::<PairMatch<&Likes>>();
        let write = world.query::<PairMatch<&mut Likes>>();
        let pairs = world.query::<Pairs<&Likes>>();
        let likes = world.component_id::<Likes>().unwrap();
        let wildcard = world.components().relationship_wildcard(likes).unwrap();
        assert!(!ids.component_access().access().has_read(wildcard));
        assert!(read.component_access().access().has_read(wildcard));
        assert!(write.component_access().access().has_write(wildcard));
        assert!(!write
            .component_access()
            .access()
            .is_compatible(pairs.component_access().access()));
        assert!(ids
            .component_access()
            .access()
            .is_compatible(write.component_access().access()));
    }

    #[test]
    #[should_panic(expected = "conflicts with a previous access")]
    fn conflicting_pair_match_access_panics() {
        let mut world = World::new();
        world.query::<(PairMatch<&mut Likes>, PairMatch<&Likes>)>();
    }

    #[test]
    #[should_panic(expected = "cannot be transmuted or joined yet")]
    fn transmuting_a_query_with_match_terms_panics() {
        let mut world = World::new();
        let mut query = world.query::<(Entity, PairMatch<Pair<Likes>>)>();
        query.query(&world).transmute_lens::<Entity>();
    }

    #[test]
    #[should_panic(expected = "cannot be transmuted or joined yet")]
    fn transmuting_into_a_query_with_match_terms_panics() {
        let mut world = World::new();
        world.register_component::<Likes>();
        let t = world.spawn_empty().id();
        world.spawn_empty().insert_pair(t, Likes(1));
        let mut query = world.query::<(Entity, Pairs<&Likes>)>();
        query
            .query(&world)
            .transmute_lens::<(Entity, PairMatch<&Likes>)>();
    }
}
