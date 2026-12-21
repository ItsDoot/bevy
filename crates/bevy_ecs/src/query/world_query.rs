use crate::{
    archetype::{Archetype, ArchetypeId},
    change_detection::Tick,
    component::{ComponentId, Components},
    entity::Entity,
    query::{FilteredAccess, FilteredAccessSet, MatchTerm, MatchedId},
    storage::{Table, TableId},
    world::{unsafe_world_cell::UnsafeWorldCell, World},
};
use alloc::vec::Vec;
use variadics_please::all_tuples;

/// Types that can be used as parameters in a [`Query`].
/// Types that implement this should also implement either [`QueryData`] or [`QueryFilter`]
///
/// # Safety
///
/// Implementor must ensure that
/// [`update_component_access`], [`QueryData::provide_extra_access`], [`matches_component_set`], [`QueryData::fetch`], [`QueryFilter::filter_fetch`] and [`init_fetch`]
/// obey the following:
///
/// - For each component mutably accessed by [`QueryData::fetch`], [`update_component_access`] or [`QueryData::provide_extra_access`] should add write access unless read or write access has already been added, in which case it should panic.
/// - For each component readonly accessed by [`QueryData::fetch`] or [`QueryFilter::filter_fetch`], [`update_component_access`] or [`QueryData::provide_extra_access`] should add read access unless write access has already been added, in which case it should panic.
/// - If `fetch` mutably accesses the same component twice, [`update_component_access`] should panic.
/// - [`update_component_access`] may not add a `Without` filter for a component unless [`matches_component_set`] always returns `false` when the component set contains that component.
/// - [`update_component_access`] may not add a `With` filter for a component unless [`matches_component_set`] always returns `false` when the component set doesn't contain that component.
/// - In cases where the query represents a disjunction (such as an `Or` filter) where each element is a valid [`WorldQuery`], the following rules must be obeyed:
///     - [`matches_component_set`] must be a disjunction of the element's implementations
///     - [`update_component_access`] must replace the filters with a disjunction of filters
///     - Each filter in that disjunction must be a conjunction of the corresponding element's filter with the previous `access`
/// - For each resource readonly accessed by [`init_fetch`], [`update_component_access`] should add read access.
/// - Mutable resource access is not allowed.
/// - Any access added during [`QueryData::provide_extra_access`] must be a subset of `available_access`, and must not conflict with any access in `access`.
///
/// When implementing [`update_component_access`], note that `add_read` and `add_write` both also add a `With` filter, whereas `extend_access` does not change the filters.
///
/// [`QueryData::provide_extra_access`]: crate::query::QueryData::provide_extra_access
/// [`QueryData::fetch`]: crate::query::QueryData::fetch
/// [`QueryFilter::filter_fetch`]: crate::query::QueryFilter::filter_fetch
/// [`init_fetch`]: Self::init_fetch
/// [`matches_component_set`]: Self::matches_component_set
/// [`Query`]: crate::system::Query
/// [`update_component_access`]: Self::update_component_access
/// [`QueryData`]: crate::query::QueryData
/// [`QueryFilter`]: crate::query::QueryFilter
pub unsafe trait WorldQuery {
    /// Per archetype/table state retrieved by this [`WorldQuery`] to compute [`Self::Item`](crate::query::QueryData::Item) for each entity.
    type Fetch<'w>: Clone;

    /// State used to construct a [`Self::Fetch`](WorldQuery::Fetch). This will be cached inside [`QueryState`](crate::query::QueryState),
    /// so it is best to move as much data / computation here as possible to reduce the cost of
    /// constructing [`Self::Fetch`](WorldQuery::Fetch).
    type State: Send + Sync + Sized;

    /// This function manually implements subtyping for the query fetches.
    fn shrink_fetch<'wlong: 'wshort, 'wshort>(fetch: Self::Fetch<'wlong>) -> Self::Fetch<'wshort>;

    /// Creates a new instance of [`Self::Fetch`](WorldQuery::Fetch),
    /// by combining data from the [`World`] with the cached [`Self::State`](WorldQuery::State).
    /// Readonly accesses resources registered in [`WorldQuery::update_component_access`].
    ///
    /// # Safety
    ///
    /// - `state` must have been initialized (via [`WorldQuery::init_state`]) using the same `world` passed
    ///   in to this function.
    /// - `world` must have the **right** to access any access registered in [`WorldQuery::update_component_access`]
    ///   or [`WorldQuery::init_nested_access`].
    /// - [`WorldQuery::update_component_access`] must not request conflicting access.
    ///   If `Self` is `ReadOnlyQueryData` or `QueryFilter`, the access is read-only and can never conflict.
    ///   Otherwise, [`WorldQuery::update_component_access`] must be called to ensure it does not panic.
    /// - [`WorldQuery::init_nested_access`] must not request conflicting access.
    ///   If `Self` is [`ReadOnlyQueryData`](crate::query::ReadOnlyQueryData) or [`QueryFilter`](crate::query::QueryFilter), the access is read-only and can never conflict.
    ///   If `Self` is [`SingleEntityQueryData`](crate::query::SingleEntityQueryData), there is no external access and it cannot conflict.
    ///   Otherwise, [`WorldQuery::init_nested_access`] must be called to ensure it does not return [`Err`].
    unsafe fn init_fetch<'w, 's>(
        world: UnsafeWorldCell<'w>,
        state: &'s Self::State,
        last_run: Tick,
        this_run: Tick,
    ) -> Self::Fetch<'w>;

    /// Returns true if (and only if) every table of every archetype matched by this fetch contains
    /// all of the matched components.
    ///
    /// This is used to select a more efficient "table iterator"
    /// for "dense" queries. If this returns true, [`WorldQuery::set_table`] must be used before
    /// [`QueryData::fetch`](crate::query::QueryData::fetch) can be called for iterators. If this returns false,
    /// [`WorldQuery::set_archetype`] must be used before [`QueryData::fetch`](crate::query::QueryData::fetch) can be called for
    /// iterators.
    const IS_DENSE: bool;

    /// Adjusts internal state to account for the next [`Archetype`]. This will always be called on
    /// archetypes that match this [`WorldQuery`].
    ///
    /// # Safety
    ///
    /// - `archetype` and `tables` must be from the same [`World`] that [`WorldQuery::init_state`] was called on.
    /// - `table` must correspond to `archetype`.
    /// - `state` must be the [`State`](Self::State) that `fetch` was initialized with.
    unsafe fn set_archetype<'w, 's>(
        fetch: &mut Self::Fetch<'w>,
        state: &'s Self::State,
        archetype_id: ArchetypeId,
        archetype: &'w Archetype,
        table_id: TableId,
        table: &'w Table,
    );

    /// Adjusts internal state to account for the next [`Table`]. This will always be called on tables
    /// that match this [`WorldQuery`].
    ///
    /// # Safety
    ///
    /// - `table` must be from the same [`World`] that [`WorldQuery::init_state`] was called on.
    /// - `state` must be the [`State`](Self::State) that `fetch` was initialized with.
    unsafe fn set_table<'w, 's>(
        fetch: &mut Self::Fetch<'w>,
        state: &'s Self::State,
        table_id: TableId,
        table: &'w Table,
    );

    /// Adds any component accesses to the current entity used by this [`WorldQuery`] to `access`.
    ///
    /// Used to check which queries are disjoint and can run in parallel
    // This does not have a default body of `{}` because 99% of cases need to add accesses
    // and forgetting to do so would be unsound.
    fn update_component_access(state: &Self::State, access: &mut FilteredAccess);

    /// Adds any component accesses to other entities used by this [`WorldQuery`].
    ///
    /// This method must return [`Err`] if the access would conflict with any existing access in the [`FilteredAccessSet`].
    ///
    /// This is used for queries to request access to entities other than the current one,
    /// such as to read resources or to follow relations.
    #[expect(
        clippy::result_large_err,
        reason = "The error is the conflicting access, which is only built when systems conflict."
    )]
    fn init_nested_access(
        state: &Self::State,
        component_access_set: &mut FilteredAccessSet,
    ) -> Result<(), FilteredAccessSet>;

    /// Creates and initializes a [`State`](WorldQuery::State) for this [`WorldQuery`] type.
    fn init_state(world: &mut World) -> Self::State;

    /// Attempts to initialize a [`State`](WorldQuery::State) for this [`WorldQuery`] type using read-only
    /// access to [`Components`].
    fn get_state(components: &Components) -> Option<Self::State>;

    /// Returns `true` if this query matches a set of components. Otherwise, returns `false`.
    ///
    /// Used to check which [`Archetype`]s can be skipped by the query
    /// (if none of the [`Component`](crate::component::Component)s match).
    /// This is how archetypal query filters like `With` work.
    fn matches_component_set(
        state: &Self::State,
        set_contains_id: &impl Fn(ComponentId) -> bool,
    ) -> bool;

    /// Called when the query state is updating its archetype cache.
    /// This can be used by nested queries to update their internal archetype caches.
    fn update_archetypes(state: &mut Self::State, world: UnsafeWorldCell);

    /// Pushes the wildcard [`MatchTerm`]s of this query to `terms`, in term order, and records
    /// in `state` the index of each term it pushes.
    ///
    /// A query made of other queries forwards this to each of them in order, and marks the terms
    /// of optional subqueries as [`optional`](MatchTerm::optional). The default pushes nothing.
    ///
    /// The [`QueryState`](crate::query::QueryState) calls this once, after [`init_state`] or
    /// [`get_state`], for the data and then the filter. It then gives each archetype's resolved
    /// matches to [`set_match`].
    ///
    /// [`init_state`]: Self::init_state
    /// [`get_state`]: Self::get_state
    /// [`set_match`]: Self::set_match
    fn init_match_terms(_state: &mut Self::State, _terms: &mut Vec<MatchTerm>) {}

    /// Adjusts the fetch to one result of the current archetype: `matched` holds the id that
    /// each [`MatchTerm`] of the query resolved to, indexed as [`init_match_terms`] recorded.
    ///
    /// The default does nothing.
    ///
    /// # Safety
    ///
    /// - [`set_archetype`] must have been called on `fetch` with the current archetype.
    /// - `matched` must hold, at each index that [`init_match_terms`] recorded in `state`, an id
    ///   of the current archetype that the term matches, with its column, or the term's own
    ///   wildcard with no column if the term is optional and matches nothing in the archetype.
    /// - `state` must be the [`State`](Self::State) that `fetch` was initialized with.
    ///
    /// [`init_match_terms`]: Self::init_match_terms
    /// [`set_archetype`]: Self::set_archetype
    #[inline]
    unsafe fn set_match<'w>(
        _fetch: &mut Self::Fetch<'w>,
        _state: &Self::State,
        _matched: &[MatchedId],
    ) {
    }

    /// Gives the fixed-source terms of this query their source entities, in term order: each
    /// such term, like [`Src`](crate::query::Src), takes the entity at the front of `sources`
    /// and advances the slice.
    ///
    /// A query made of other queries forwards this to each of them in order. The default takes
    /// nothing.
    ///
    /// The [`QueryState`](crate::query::QueryState) calls this once, after [`init_state`] or
    /// [`get_state`] and before [`init_match_terms`], for the data and then the filter, with the
    /// entities given to [`QueryBuilder::source`](crate::query::QueryBuilder::source). It panics
    /// if any are left over.
    ///
    /// [`init_state`]: Self::init_state
    /// [`get_state`]: Self::get_state
    /// [`init_match_terms`]: Self::init_match_terms
    fn init_sources(_state: &mut Self::State, _sources: &mut &[Entity]) {}

    /// Returns `true` if no entity can match this query with this `fetch`, whatever the
    /// archetype: every [`QueryData::fetch`] would return `None` and every
    /// [`QueryFilter::filter_fetch`] would return `false`.
    ///
    /// Iterators call this once, after [`init_fetch`], and skip every archetype if it returns
    /// `true`. A [`Src`](crate::query::Src) term whose source lacks its data returns `true`.
    /// A tuple returns `true` if any element does. Returning `false` is always correct, and is
    /// the default.
    ///
    /// [`QueryData::fetch`]: crate::query::QueryData::fetch
    /// [`QueryFilter::filter_fetch`]: crate::query::QueryFilter::filter_fetch
    /// [`init_fetch`]: Self::init_fetch
    #[inline]
    fn matches_nothing(_fetch: &Self::Fetch<'_>) -> bool {
        false
    }

    /// Returns `true` if no entity of the current table or archetype can match this query with
    /// this `fetch`: every [`QueryData::fetch`] would return `None` and every
    /// [`QueryFilter::filter_fetch`] would return `false` for its entities.
    ///
    /// Iterators call this after [`set_table`] or [`set_archetype`], and skip the storage's
    /// entities if it returns `true`. A traversal term like [`Up`](crate::query::Up) that
    /// resolves its source per table returns `true` for a table with no source. A tuple
    /// returns `true` if any element does; `Option`, `AnyOf` and `Or` return `false`. Returning
    /// `false` is always correct, and is the default.
    ///
    /// [`matches_storage`](Self::matches_storage) keeps such tables out of the matched tables
    /// of an updated [`QueryState`](crate::query::QueryState). This check still skips them on
    /// paths that do not update the state, and lets the compiler drop per-entity checks that
    /// the storage already decided.
    ///
    /// [`QueryData::fetch`]: crate::query::QueryData::fetch
    /// [`QueryFilter::filter_fetch`]: crate::query::QueryFilter::filter_fetch
    /// [`set_table`]: Self::set_table
    /// [`set_archetype`]: Self::set_archetype
    #[inline]
    fn storage_matches_nothing(_fetch: &Self::Fetch<'_>) -> bool {
        false
    }

    /// Returns `false` if no entity of `archetype` can match this query, given what it resolved
    /// per storage in [`update_archetypes`]. The [`QueryState`](crate::query::QueryState) then
    /// leaves the archetype out of its matched archetypes and tables.
    ///
    /// The query state calls this for archetypes that [`matches_component_set`] accepts, after
    /// [`update_archetypes`]. A traversal term like [`Up`](crate::query::Up) that resolves its
    /// source per table returns `false` for a table with no source. A tuple returns `false` if
    /// any element does; `Option`, `AnyOf` and `Or` return `true`. Returning `true` is always
    /// correct, and is the default.
    ///
    /// [`update_archetypes`]: Self::update_archetypes
    /// [`matches_component_set`]: Self::matches_component_set
    #[inline]
    fn matches_storage(_state: &Self::State, _archetype: &Archetype) -> bool {
        true
    }

    /// Returns a counter that changes whenever [`matches_storage`] may return a different value
    /// for an archetype it was already asked about. When it changes, the
    /// [`QueryState`](crate::query::QueryState) matches every archetype again.
    ///
    /// A query made of other queries returns the wrapping sum of theirs. The default is `0`.
    ///
    /// [`matches_storage`]: Self::matches_storage
    #[inline]
    fn rematch_generation(_state: &Self::State) -> u32 {
        0
    }
}

macro_rules! impl_tuple_world_query {
    ($(#[$meta:meta])* $(($name: ident, $state: ident)),*) => {

        #[expect(
            clippy::allow_attributes,
            reason = "This is a tuple-related macro; as such the lints below may not always apply."
        )]
        #[allow(
            non_snake_case,
            reason = "The names of some variables are provided by the macro's caller, not by us."
        )]
        #[allow(
            unused_variables,
            reason = "Zero-length tuples won't use any of the parameters."
        )]
        #[allow(
            clippy::unused_unit,
            reason = "Zero-length tuples will generate some function bodies equivalent to `()`; however, this macro is meant for all applicable tuples, and as such it makes no sense to rewrite it just for that case."
        )]
        $(#[$meta])*
        // SAFETY:
        // `fetch` accesses are the conjunction of the subqueries' accesses
        // This is sound because `update_component_access` adds accesses according to the implementations of all the subqueries.
        // `update_component_access` adds all `With` and `Without` filters from the subqueries.
        // This is sound because `matches_component_set` always returns `false` if any the subqueries' implementations return `false`.
        unsafe impl<$($name: WorldQuery),*> WorldQuery for ($($name,)*) {
            type Fetch<'w> = ($($name::Fetch<'w>,)*);
            type State = ($($name::State,)*);


            fn shrink_fetch<'wlong: 'wshort, 'wshort>(fetch: Self::Fetch<'wlong>) -> Self::Fetch<'wshort> {
                let ($($name,)*) = fetch;
                ($(
                    $name::shrink_fetch($name),
                )*)
            }

            #[inline]
            unsafe fn init_fetch<'w, 's>(world: UnsafeWorldCell<'w>, state: &'s Self::State, last_run: Tick, this_run: Tick) -> Self::Fetch<'w> {
                let ($($name,)*) = state;
                // SAFETY: The invariants are upheld by the caller.
                ($(unsafe { $name::init_fetch(world, $name, last_run, this_run) },)*)
            }

            const IS_DENSE: bool = true $(&& $name::IS_DENSE)*;

            #[inline]
            unsafe fn set_archetype<'w, 's>(
                fetch: &mut Self::Fetch<'w>,
                state: &'s Self::State,
                archetype_id: ArchetypeId,
                archetype: &'w Archetype,
                table_id: TableId,
                table: &'w Table
            ) {
                let ($($name,)*) = fetch;
                let ($($state,)*) = state;
                // SAFETY: The invariants are upheld by the caller.
                $(unsafe { $name::set_archetype($name, $state, archetype_id, archetype, table_id, table); })*
            }

            #[inline]
            unsafe fn set_table<'w, 's>(fetch: &mut Self::Fetch<'w>, state: &'s Self::State, table_id: TableId, table: &'w Table) {
                let ($($name,)*) = fetch;
                let ($($state,)*) = state;
                // SAFETY: The invariants are upheld by the caller.
                $(unsafe { $name::set_table($name, $state, table_id, table); })*
            }


            fn update_component_access(state: &Self::State, access: &mut FilteredAccess) {
                let ($($name,)*) = state;
                $($name::update_component_access($name, access);)*
            }

            fn init_nested_access(
                state: &Self::State,
                _component_access_set: &mut FilteredAccessSet,
            ) -> Result<(), FilteredAccessSet> {
                let ($($state,)*) = state;
                $($name::init_nested_access($state, _component_access_set)?;)*
                Ok(())
            }

            fn init_state(world: &mut World) -> Self::State {
                ($($name::init_state(world),)*)
            }
            fn get_state(components: &Components) -> Option<Self::State> {
                Some(($($name::get_state(components)?,)*))
            }

            fn matches_component_set(state: &Self::State, set_contains_id: &impl Fn(ComponentId) -> bool) -> bool {
                let ($($name,)*) = state;
                true $(&& $name::matches_component_set($name, set_contains_id))*
            }

            fn update_archetypes(state: &mut Self::State, _world: UnsafeWorldCell) {
                let ($($name,)*) = state;
                $($name::update_archetypes($name, _world);)*
            }

            fn init_match_terms(state: &mut Self::State, _terms: &mut Vec<MatchTerm>) {
                let ($($name,)*) = state;
                $($name::init_match_terms($name, _terms);)*
            }

            #[inline]
            unsafe fn set_match<'w>(
                fetch: &mut Self::Fetch<'w>,
                state: &Self::State,
                _matched: &[MatchedId],
            ) {
                let ($($name,)*) = fetch;
                let ($($state,)*) = state;
                // SAFETY: The invariants are upheld by the caller.
                $(unsafe { $name::set_match($name, $state, _matched); })*
            }

            fn init_sources(state: &mut Self::State, _sources: &mut &[Entity]) {
                let ($($name,)*) = state;
                $($name::init_sources($name, _sources);)*
            }

            #[inline]
            fn matches_nothing(fetch: &Self::Fetch<'_>) -> bool {
                let ($($name,)*) = fetch;
                false $(|| $name::matches_nothing($name))*
            }

            #[inline]
            fn storage_matches_nothing(fetch: &Self::Fetch<'_>) -> bool {
                let ($($name,)*) = fetch;
                false $(|| $name::storage_matches_nothing($name))*
            }

            #[inline]
            fn matches_storage(state: &Self::State, _archetype: &Archetype) -> bool {
                let ($($name,)*) = state;
                true $(&& $name::matches_storage($name, _archetype))*
            }

            #[inline]
            fn rematch_generation(state: &Self::State) -> u32 {
                let ($($name,)*) = state;
                0u32 $(.wrapping_add($name::rematch_generation($name)))*
            }
        }
    };
}

all_tuples!(
    #[doc(fake_variadic)]
    impl_tuple_world_query,
    0,
    15,
    F,
    S
);
