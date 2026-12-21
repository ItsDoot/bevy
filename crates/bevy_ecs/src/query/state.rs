use crate::{
    archetype::{Archetype, ArchetypeGeneration, ArchetypeId, Archetypes},
    change_detection::Tick,
    component::{ComponentId, DeleteLock},
    entity::{Entity, EntityEquivalent, EntitySet, UniqueEntityArray},
    entity_disabling::DefaultQueryFilters,
    prelude::FromWorld,
    query::{
        ArchetypeFilter, ContiguousQueryData, FilteredAccess, FilteredAccessSet, IterQueryData,
        MatchCache, MatchTerm, QueryCombinationIter, QueryContiguousIter, QueryContiguousParIter,
        QueryIter, QueryMatchIter, QueryNotDenseError, QueryParIter, SingleEntityQueryData,
        WorldQuery,
    },
    storage::{Table, TableId},
    system::Query,
    world::{unsafe_world_cell::UnsafeWorldCell, DeferredWorld, World, WorldId},
};

#[cfg(all(not(target_family = "wasm"), feature = "multi_threaded"))]
use crate::entity::UniqueEntityEquivalentSlice;

#[cfg(feature = "trace")]
use alloc::format;
use alloc::vec::Vec;
use bevy_utils::prelude::DebugName;
#[cfg(feature = "trace")]
use bevy_utils::prelude::ShortName;
#[cfg(debug_assertions)]
use core::any::TypeId;
use core::{fmt, ptr};
use fixedbitset::FixedBitSet;
use log::warn;
#[cfg(feature = "trace")]
use tracing::Span;

use super::{
    NopWorldQuery, QueryBuilder, QueryData, QueryEntityError, QueryFilter, QueryManyIter,
    QueryManyUniqueIter, QuerySingleError, ROQueryItem, ReadOnlyQueryData,
};

/// An ID for either a table or an archetype. Used for Query iteration.
///
/// Query iteration is exclusively dense (over tables) or archetypal (over archetypes) based on whether
/// the query filters are dense or not. This is represented by the [`QueryState::is_dense`] field.
///
/// Note that `D::IS_DENSE` and `F::IS_DENSE` have no relationship with `QueryState::is_dense` and
/// any combination of their values can happen.
///
/// This is a union instead of an enum as the usage is determined at compile time, as all [`StorageId`]s for
/// a [`QueryState`] will be all [`TableId`]s or all [`ArchetypeId`]s, and not a mixture of both. This
/// removes the need for discriminator to minimize memory usage and branching during iteration, but requires
/// a safety invariant be verified when disambiguating them.
///
/// # Safety
/// Must be initialized and accessed as a [`TableId`], if both generic parameters to the query are dense.
/// Must be initialized and accessed as an [`ArchetypeId`] otherwise.
#[derive(Clone, Copy)]
pub(super) union StorageId {
    pub(super) table_id: TableId,
    pub(super) archetype_id: ArchetypeId,
}

/// Provides scoped access to a [`World`] state according to a given [`QueryData`] and [`QueryFilter`].
///
/// This data is cached between system runs, and is used to:
/// - store metadata about which [`Table`] or [`Archetype`] are matched by the query. "Matched" means
///   that the query will iterate over the data in the matched table/archetype.
/// - cache the [`State`] needed to compute the [`Fetch`] struct used to retrieve data
///   from a specific [`Table`] or [`Archetype`]
/// - build iterators that can iterate over the query results
///
/// [`State`]: crate::query::world_query::WorldQuery::State
/// [`Fetch`]: crate::query::world_query::WorldQuery::Fetch
/// [`Table`]: crate::storage::Table
///
/// # Manual methods
///
/// Methods that take `&self` and a world, such as [`Self::query_manual`],
/// [`Self::get_manual`] and [`Self::iter_manual`], do not update the matched archetypes. If
/// archetypes were created since the last update, the results miss their entities. If archetypes
/// were freed since the last update, these methods panic: archetype and table ids are reused,
/// so the state may name slots that now hold other archetypes. Call
/// [`Self::update_archetypes`] after structural changes to the world and before these methods.
///
/// # Safety
///
/// If the query is not read-only,
/// then before calling any other methods on a new `QueryState`
/// other than [`QueryState::update_archetypes`], [`QueryState::update_archetypes_unsafe_world_cell`],
/// [`Self::init_access`] must be called.
#[repr(C)]
// SAFETY NOTE:
// Do not add any new fields that use the `D` or `F` generic parameters as this may
// make `QueryState::as_transmuted_state` unsound if not done with care.
pub struct QueryState<D: QueryData, F: QueryFilter = ()> {
    world_id: WorldId,
    pub(crate) archetype_generation: ArchetypeGeneration,
    /// The [`WorldQuery::rematch_generation`] of `D` plus that of `F` when the matched
    /// archetypes were last rebuilt.
    rematch_generation: u32,
    /// The number of times the matched archetypes were rebuilt.
    #[cfg(test)]
    pub(crate) rematches: usize,
    /// Metadata about the [`Table`](crate::storage::Table)s matched by this query.
    pub(crate) matched_tables: FixedBitSet,
    /// Metadata about the [`Archetype`]s matched by this query.
    pub(crate) matched_archetypes: FixedBitSet,
    /// [`FilteredAccess`] computed by combining the `D` and `F` access. Used to check which other queries
    /// this query can run in parallel with.
    /// Note that because we do a zero-cost reference conversion in `Query::as_readonly`,
    /// the access for a read-only query may include accesses for the original mutable version,
    /// but the `Query` does not have exclusive access to those components.
    pub(crate) component_access: FilteredAccess,
    /// Keeps the components that this query accesses by id from being unregistered.
    delete_lock: DeleteLock,
    // NOTE: we maintain both a bitset and a vec because iterating the vec is faster
    pub(super) matched_storage_ids: Vec<StorageId>,
    // Represents whether this query iteration is dense or not. When this is true
    // `matched_storage_ids` stores `TableId`s, otherwise it stores `ArchetypeId`s.
    pub(super) is_dense: bool,
    pub(crate) fetch_state: D::State,
    pub(crate) filter_state: F::State,
    /// The wildcard match terms of `D`, `F` and the builder, and each matched archetype's rows.
    pub(crate) matches: MatchCache,
    #[cfg(feature = "trace")]
    par_iter_span: Span,
}

impl<D: QueryData, F: QueryFilter> fmt::Debug for QueryState<D, F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("QueryState")
            .field("world_id", &self.world_id)
            .field("matched_table_count", &self.matched_tables.count_ones(..))
            .field(
                "matched_archetype_count",
                &self.matched_archetypes.count_ones(..),
            )
            .finish_non_exhaustive()
    }
}

impl<D: QueryData, F: QueryFilter> FromWorld for QueryState<D, F> {
    fn from_world(world: &mut World) -> Self {
        world.query_filtered()
    }
}

impl<D: QueryData, F: QueryFilter> QueryState<D, F> {
    /// Converts this `QueryState` to a `QueryState` that does not access anything mutably.
    ///
    /// The returned `QueryState` includes any original mutable query access,
    /// and it is sound to transmute back to `QueryState<D, F>`.
    pub fn into_readonly(self) -> QueryState<D::ReadOnly, F> {
        let QueryState {
            world_id,
            archetype_generation,
            rematch_generation,
            #[cfg(test)]
            rematches,
            matched_tables,
            matched_archetypes,
            component_access,
            delete_lock,
            matched_storage_ids,
            is_dense,
            fetch_state,
            filter_state,
            matches,
            #[cfg(feature = "trace")]
            par_iter_span,
        } = self;

        QueryState {
            world_id,
            archetype_generation,
            rematch_generation,
            #[cfg(test)]
            rematches,
            matched_tables,
            matched_archetypes,
            component_access,
            delete_lock,
            matched_storage_ids,
            is_dense,
            fetch_state,
            filter_state,
            matches,
            #[cfg(feature = "trace")]
            par_iter_span,
        }
    }

    /// Converts this `QueryState` reference to a `QueryState` that does not access anything mutably.
    pub fn as_readonly(&self) -> &QueryState<D::ReadOnly, F> {
        // SAFETY: invariant on `WorldQuery` trait upholds that `D::ReadOnly` and `F::ReadOnly`
        // have a subset of the access, and match the exact same archetypes/tables as `D`/`F` respectively.
        unsafe { self.as_transmuted_state::<D::ReadOnly, F>() }
    }

    /// Converts this `QueryState` reference to a `QueryState` that does not return any data
    /// which can be faster.
    ///
    /// This doesn't use `NopWorldQuery` as it loses filter functionality, for example
    /// `NopWorldQuery<Changed<T>>` is functionally equivalent to `With<T>`.
    pub(crate) fn as_nop(&self) -> &QueryState<NopWorldQuery<D>, F> {
        // SAFETY: `NopWorldQuery` doesn't have any accesses and defers to
        // `D` for table/archetype matching
        unsafe { self.as_transmuted_state::<NopWorldQuery<D>, F>() }
    }

    /// Converts this `QueryState` reference to any other `QueryState` with
    /// the same `WorldQuery::State` associated types.
    ///
    /// Consider using `as_readonly` or `as_nop` instead which are safe functions.
    ///
    /// # Safety
    ///
    /// `NewD` must have a subset of the access that `D` does and match the exact same archetypes/tables
    /// `NewF` must have a subset of the access that `F` does and match the exact same archetypes/tables
    pub(crate) unsafe fn as_transmuted_state<
        NewD: ReadOnlyQueryData<State = D::State>,
        NewF: QueryFilter<State = F::State>,
    >(
        &self,
    ) -> &QueryState<NewD, NewF> {
        &*ptr::from_ref(self).cast::<QueryState<NewD, NewF>>()
    }

    /// Returns the components accessed by this query.
    pub fn component_access(&self) -> &FilteredAccess {
        &self.component_access
    }

    /// Returns the tables matched by this query.
    ///
    /// With traversal terms such as [`Up<D, Pair<R>>`](crate::query::Up), whether a table
    /// matches depends on other entities: a table whose entities have no source is not matched.
    /// The matched tables and archetypes are then rebuilt by the next update after such a
    /// source changes.
    pub fn matched_tables(&self) -> impl Iterator<Item = TableId> + '_ {
        self.matched_tables.ones().map(TableId::from_usize)
    }

    /// Returns the archetypes matched by this query.
    pub fn matched_archetypes(&self) -> impl Iterator<Item = ArchetypeId> + '_ {
        self.matched_archetypes.ones().map(ArchetypeId::new)
    }

    /// Creates a new [`QueryState`] from a given [`World`] and inherits the result of `world.id()`.
    ///
    /// Unlike [`QueryState::new`], this does not check access of nested queries,
    /// so [`Self::init_access`] must be called before querying using this state or returning it to safe code.
    ///
    /// # Safety
    ///
    /// If the query is not read-only,
    /// then before calling any other methods on the returned `QueryState`
    /// other than [`QueryState::update_archetypes`], [`QueryState::update_archetypes_unsafe_world_cell`],
    /// [`Self::init_access`] must be called.
    pub unsafe fn new_unchecked(world: &mut World) -> Self {
        let fetch_state = D::init_state(world);
        let filter_state = F::init_state(world);
        // SAFETY: Caller ensures `init_access` is called
        let mut state =
            unsafe { Self::from_states_uninitialized(world, fetch_state, filter_state, &[]) };
        state.update_archetypes(world);
        state
    }

    /// Adds all access from this query and any nested queries to the `component_access_set`.
    /// Panics if the access from this query and any nested queries conflict with each other
    /// or with any previous access.
    #[expect(
        clippy::result_large_err,
        reason = "The error is the conflicting access, which is only built when systems conflict."
    )]
    pub fn init_access(
        &self,
        component_access_set: &mut FilteredAccessSet,
    ) -> Result<(), FilteredAccessSet> {
        component_access_set.try_add(self.component_access.clone())?;
        D::init_nested_access(&self.fetch_state, component_access_set)?;
        F::init_nested_access(&self.filter_state, component_access_set)?;
        Ok(())
    }

    /// Creates a new [`QueryState`] from a given [`World`] and inherits the result of `world.id()`.
    pub fn new(world: &mut World) -> Self {
        // SAFETY: We immediately call `init_access`
        let state = unsafe { Self::new_unchecked(world) };
        state.assert_no_conflicts_with_nested_queries(world.into());
        state
    }

    /// Creates a new [`QueryState`] from an immutable [`World`] reference and inherits the result of `world.id()`.
    ///
    /// This function may fail if, for example,
    /// the components that make up this query have not been registered into the world.
    pub fn try_new(world: &World) -> Option<Self> {
        let fetch_state = D::get_state(world.components())?;
        let filter_state = F::get_state(world.components())?;
        // SAFETY: We immediately call `init_access`
        let mut state =
            unsafe { Self::from_states_uninitialized(world, fetch_state, filter_state, &[]) };
        state.assert_no_conflicts_with_nested_queries(world.into());
        state.update_archetypes(world);
        Some(state)
    }

    /// Creates a new [`QueryState`] but does not populate it with the matched results from the World yet
    ///
    /// `new_archetype` and its variants must be called on all of the World's archetypes before the
    /// state can return valid query results.
    ///
    /// # Safety
    ///
    /// If the query is not read-only,
    /// then before calling any other methods on the returned `QueryState`
    /// other than [`QueryState::update_archetypes`], [`QueryState::update_archetypes_unsafe_world_cell`],
    /// [`Self::init_access`] must be called.
    unsafe fn from_states_uninitialized(
        world: &World,
        mut fetch_state: <D as WorldQuery>::State,
        mut filter_state: <F as WorldQuery>::State,
        sources: &[Entity],
    ) -> Self {
        Self::init_sources(&mut fetch_state, &mut filter_state, sources);
        let matches =
            Self::init_match_terms(world, &mut fetch_state, &mut filter_state, Vec::new());
        let mut component_access = FilteredAccess::default();
        D::update_component_access(&fetch_state, &mut component_access);

        // Use a temporary empty FilteredAccess for filters. This prevents them from conflicting with the
        // main Query's `fetch_state` access. Filters are allowed to conflict with the main query fetch
        // because they are evaluated *before* a specific reference is constructed.
        let mut filter_component_access = FilteredAccess::default();
        F::update_component_access(&filter_state, &mut filter_component_access);

        // Merge the temporary filter access with the main access. This ensures that filter access is
        // properly considered in a global "cross-query" context (both within systems and across systems).
        component_access.extend(&filter_component_access);

        // For queries without dynamic filters the dense-ness of the query is equal to the dense-ness
        // of its static type parameters.
        // A wildcard's matches can be in sparse sets, so archetypes that share a table can
        // resolve differently.
        let mut is_dense = D::IS_DENSE && F::IS_DENSE && matches.is_empty();

        if let Some(default_filters) = world.get_resource::<DefaultQueryFilters>() {
            default_filters.modify_access(&mut component_access);
            is_dense &= default_filters.is_dense(world.components());
        }

        // SAFETY: Caller ensures `init_access` is called
        Self {
            world_id: world.id(),
            archetype_generation: ArchetypeGeneration::initial(),
            rematch_generation: Self::term_rematch_generation(&fetch_state, &filter_state),
            #[cfg(test)]
            rematches: 0,
            matched_storage_ids: Vec::new(),
            is_dense,
            fetch_state,
            filter_state,
            matches,
            delete_lock: DeleteLock::new(world.components(), &component_access),
            component_access,
            matched_tables: Default::default(),
            matched_archetypes: Default::default(),
            #[cfg(feature = "trace")]
            par_iter_span: tracing::info_span!(
                "par_for_each",
                query = format!("{}", ShortName(core::any::type_name::<D>())),
                filter = format!("{}", ShortName(core::any::type_name::<F>())),
            ),
        }
    }

    /// Creates a new [`QueryState`] from a given [`QueryBuilder`] and inherits its [`FilteredAccess`].
    pub fn from_builder(builder: &mut QueryBuilder<D, F>) -> Self {
        let mut fetch_state = D::init_state(builder.world_mut());
        let mut filter_state = F::init_state(builder.world_mut());
        Self::init_sources(&mut fetch_state, &mut filter_state, builder.sources());
        let matches = Self::init_match_terms(
            builder.world(),
            &mut fetch_state,
            &mut filter_state,
            builder.match_terms().to_vec(),
        );

        let mut component_access = FilteredAccess::default();
        D::update_component_access(&fetch_state, &mut component_access);
        D::provide_extra_access(
            &mut fetch_state,
            component_access.access_mut(),
            builder.access().access(),
        );

        let mut component_access = builder.access().clone();

        // For dynamic queries the dense-ness is given by the query builder.
        let mut is_dense = builder.is_dense() && matches.is_empty();

        if let Some(default_filters) = builder.world().get_resource::<DefaultQueryFilters>() {
            default_filters.modify_access(&mut component_access);
            is_dense &= default_filters.is_dense(builder.world().components());
        }

        // SAFETY: We immediately call `init_access`
        let mut state = Self {
            world_id: builder.world().id(),
            archetype_generation: ArchetypeGeneration::initial(),
            rematch_generation: Self::term_rematch_generation(&fetch_state, &filter_state),
            #[cfg(test)]
            rematches: 0,
            matched_storage_ids: Vec::new(),
            is_dense,
            fetch_state,
            filter_state,
            matches,
            delete_lock: DeleteLock::new(builder.world().components(), &component_access),
            component_access,
            matched_tables: Default::default(),
            matched_archetypes: Default::default(),
            #[cfg(feature = "trace")]
            par_iter_span: tracing::info_span!(
                "par_for_each",
                query = format!("{}", ShortName(core::any::type_name::<D>())),
                filter = format!("{}", ShortName(core::any::type_name::<F>())),
            ),
        };
        state.assert_no_conflicts_with_nested_queries(builder.world().into());
        state.update_archetypes(builder.world());
        state
    }

    /// Gives the fixed-source terms of `D`, then `F`, their `sources`, in order.
    ///
    /// # Panics
    ///
    /// Panics if a term has no source left, or if sources are left over.
    fn init_sources(fetch_state: &mut D::State, filter_state: &mut F::State, sources: &[Entity]) {
        let mut rest = sources;
        D::init_sources(fetch_state, &mut rest);
        F::init_sources(filter_state, &mut rest);
        assert!(
            rest.is_empty(),
            "the builder gave {} sources and the query has {} `Src` terms",
            sources.len(),
            sources.len() - rest.len()
        );
    }

    /// Collects the match terms of `D`, then `F`, then the builder's `extra` terms.
    fn init_match_terms(
        world: &World,
        fetch_state: &mut D::State,
        filter_state: &mut F::State,
        extra: Vec<MatchTerm>,
    ) -> MatchCache {
        let mut terms = Vec::new();
        D::init_match_terms(fetch_state, &mut terms);
        F::init_match_terms(filter_state, &mut terms);
        terms.extend(extra);
        MatchCache::new(terms, world.components())
    }

    /// Returns the wildcard match terms of this query: those of `D`, then those of `F`, then
    /// those added by the [`QueryBuilder`], in order.
    pub fn match_terms(&self) -> &[MatchTerm] {
        self.matches.terms()
    }

    /// Calls [`WorldQuery::set_archetype`] on the data `fetch`, then [`WorldQuery::set_match`]
    /// with the archetype's first row if the query has match terms.
    ///
    /// Every per-entity path calls this instead of `D::set_archetype`, so that terms resolve to
    /// their first match. [`QueryMatchIter`] sets each row itself.
    ///
    /// # Safety
    ///
    /// The requirements of [`WorldQuery::set_archetype`] for `D`, with `self.fetch_state`, and the
    /// archetype must be matched by this state.
    #[inline]
    pub(crate) unsafe fn set_archetype_fetch<'w>(
        &self,
        fetch: &mut D::Fetch<'w>,
        archetype_id: ArchetypeId,
        archetype: &'w Archetype,
        table_id: TableId,
        table: &'w Table,
    ) {
        // SAFETY: upheld by the caller.
        unsafe {
            D::set_archetype(
                fetch,
                &self.fetch_state,
                archetype_id,
                archetype,
                table_id,
                table,
            );
            if let Some(row) = self.matches.first_row(archetype_id) {
                D::set_match(fetch, &self.fetch_state, row);
            }
        }
    }

    /// [`set_archetype_fetch`](Self::set_archetype_fetch) for the filter.
    ///
    /// # Safety
    ///
    /// The requirements of [`WorldQuery::set_archetype`] for `F`, with `self.filter_state`, and
    /// the archetype must be matched by this state.
    #[inline]
    pub(crate) unsafe fn set_archetype_filter<'w>(
        &self,
        filter: &mut F::Fetch<'w>,
        archetype_id: ArchetypeId,
        archetype: &'w Archetype,
        table_id: TableId,
        table: &'w Table,
    ) {
        // SAFETY: upheld by the caller.
        unsafe {
            F::set_archetype(
                filter,
                &self.filter_state,
                archetype_id,
                archetype,
                table_id,
                table,
            );
            if let Some(row) = self.matches.first_row(archetype_id) {
                F::set_match(filter, &self.filter_state, row);
            }
        }
    }

    /// Panics if this state, `NewD` or `NewF` has match terms, which transmuting and joining do
    /// not support yet.
    fn assert_no_match_terms<NewD: QueryData, NewF: QueryFilter>(
        &self,
        fetch_state: &mut NewD::State,
        filter_state: &mut NewF::State,
    ) {
        let mut terms = Vec::new();
        NewD::init_match_terms(fetch_state, &mut terms);
        NewF::init_match_terms(filter_state, &mut terms);
        assert!(
            self.matches.is_empty() && terms.is_empty(),
            "queries with wildcard match terms cannot be transmuted or joined yet"
        );
    }

    fn assert_no_conflicts_with_nested_queries(&self, world: UnsafeWorldCell<'_>) {
        self.init_access(&mut FilteredAccessSet::new())
            .unwrap_or_else(|access2| {
                // Find the other conflicting query.
                // By initializing `access` with the access of the later query,
                // the earlier one will detect the conflict instead.
                let mut access = access2.clone();
                let access1 = self.init_access(&mut access).expect_err(
                    "Query with internal access conflict must always report a conflict",
                );
                let conflicts = access1.get_conflicts(&access2);
                let mut accesses = conflicts.format_conflict_list(world);
                // Access list may be empty (if access to all components requested)
                if !accesses.is_empty() {
                    accesses.insert_str(0, " on component(s) ");
                }
                panic!(
                    "`{}` has access conflicts between nested queries{accesses}.",
                    DebugName::type_name::<Self>().shortname()
                );
            });
    }

    /// Creates a [`Query`] from the given [`QueryState`] and [`World`].
    ///
    /// This will create read-only queries, see [`Self::query_mut`] for mutable queries.
    pub fn query<'w, 's>(&'s mut self, world: &'w World) -> Query<'w, 's, D::ReadOnly, F> {
        self.update_archetypes(world);
        self.query_manual(world)
    }

    /// Creates a [`Query`] from the given [`QueryState`] and [`World`].
    ///
    /// This method is slightly more efficient than [`QueryState::query`] in some situations, since
    /// it does not update this instance's internal cache. The resulting query may skip an entity that
    /// belongs to an archetype that has not been cached.
    ///
    /// To ensure that the cache is up to date, call [`QueryState::update_archetypes`] before this method.
    /// The cache is also updated in [`QueryState::new`], [`QueryState::get`], or any method with mutable
    /// access to `self`.
    ///
    /// This will create read-only queries, see [`Self::query_mut`] for mutable queries.
    ///
    /// # Panics
    ///
    /// If archetypes were freed since the last call to [`Self::update_archetypes`]. See
    /// [manual methods](Self#manual-methods).
    pub fn query_manual<'w, 's>(&'s self, world: &'w World) -> Query<'w, 's, D::ReadOnly, F> {
        self.validate_world(world.id());
        // SAFETY:
        // - We have read access to the entire world, and we call `as_readonly()` so the query only performs read access.
        // - We called `validate_world`.
        unsafe {
            self.as_readonly()
                .query_unchecked_manual(world.as_unsafe_world_cell_readonly())
        }
    }

    /// Creates a [`Query`] from the given [`QueryState`] and [`World`].
    pub fn query_mut<'w, 's>(
        &'s mut self,
        world: impl Into<DeferredWorld<'w>>,
    ) -> Query<'w, 's, D, F> {
        let mut world = world.into();
        let last_run = world.last_change_tick();
        let this_run = world.change_tick();
        // SAFETY: We have exclusive access to the entire world.
        unsafe {
            self.query_unchecked_with_ticks(world.into_unsafe_world_cell(), last_run, this_run)
        }
    }

    /// Creates a [`Query`] from the given [`QueryState`] and [`World`].
    ///
    /// # Safety
    ///
    /// This does not check for mutable query correctness. To be safe, make sure mutable queries
    /// have unique access to the components they query.
    pub unsafe fn query_unchecked<'w, 's>(
        &'s mut self,
        world: UnsafeWorldCell<'w>,
    ) -> Query<'w, 's, D, F> {
        self.update_archetypes_unsafe_world_cell(world);
        // SAFETY: Caller ensures we have the required access
        unsafe { self.query_unchecked_manual(world) }
    }

    /// Creates a [`Query`] from the given [`QueryState`] and [`World`].
    ///
    /// This method is slightly more efficient than [`QueryState::query_unchecked`] in some situations, since
    /// it does not update this instance's internal cache. The resulting query may skip an entity that
    /// belongs to an archetype that has not been cached.
    ///
    /// To ensure that the cache is up to date, call [`QueryState::update_archetypes`] before this method.
    /// The cache is also updated in [`QueryState::new`], [`QueryState::get`], or any method with mutable
    /// access to `self`.
    ///
    /// # Safety
    ///
    /// This does not check for mutable query correctness. To be safe, make sure mutable queries
    /// have unique access to the components they query.
    /// This does not validate that `world.id()` matches `self.world_id`. Calling this on a `world`
    /// with a mismatched [`WorldId`] is unsound.
    ///
    /// # Panics
    ///
    /// If archetypes were freed since the last call to [`Self::update_archetypes`]. See
    /// [manual methods](Self#manual-methods).
    pub unsafe fn query_unchecked_manual<'w, 's>(
        &'s self,
        world: UnsafeWorldCell<'w>,
    ) -> Query<'w, 's, D, F> {
        let last_run = world.last_change_tick();
        let this_run = world.change_tick();
        // SAFETY:
        // - The caller ensured we have the correct access to the world.
        // - The caller ensured that the world matches.
        unsafe { self.query_unchecked_manual_with_ticks(world, last_run, this_run) }
    }

    /// Creates a [`Query`] from the given [`QueryState`] and [`World`].
    ///
    /// # Safety
    ///
    /// This does not check for mutable query correctness. To be safe, make sure mutable queries
    /// have unique access to the components they query.
    pub unsafe fn query_unchecked_with_ticks<'w, 's>(
        &'s mut self,
        world: UnsafeWorldCell<'w>,
        last_run: Tick,
        this_run: Tick,
    ) -> Query<'w, 's, D, F> {
        self.update_archetypes_unsafe_world_cell(world);
        // SAFETY:
        // - The caller ensured we have the correct access to the world.
        // - We called `update_archetypes_unsafe_world_cell`, which calls `validate_world`.
        unsafe { self.query_unchecked_manual_with_ticks(world, last_run, this_run) }
    }

    /// Creates a [`Query`] from the given [`QueryState`] and [`World`].
    ///
    /// This method is slightly more efficient than [`QueryState::query_unchecked_with_ticks`] in some situations, since
    /// it does not update this instance's internal cache. The resulting query may skip an entity that
    /// belongs to an archetype that has not been cached.
    ///
    /// To ensure that the cache is up to date, call [`QueryState::update_archetypes`] before this method.
    /// The cache is also updated in [`QueryState::new`], [`QueryState::get`], or any method with mutable
    /// access to `self`.
    ///
    /// # Safety
    ///
    /// This does not check for mutable query correctness. To be safe, make sure mutable queries
    /// have unique access to the components they query.
    /// This does not validate that `world.id()` matches `self.world_id`. Calling this on a `world`
    /// with a mismatched [`WorldId`] is unsound.
    ///
    /// # Panics
    ///
    /// If archetypes were freed since the last call to [`Self::update_archetypes`]. See
    /// [manual methods](Self#manual-methods).
    pub unsafe fn query_unchecked_manual_with_ticks<'w, 's>(
        &'s self,
        world: UnsafeWorldCell<'w>,
        last_run: Tick,
        this_run: Tick,
    ) -> Query<'w, 's, D, F> {
        self.validate_not_stale(world.archetypes());
        // SAFETY:
        // - The caller ensured we have the correct access to the world.
        // - The caller ensured that the world matches.
        unsafe { Query::new(world, self, last_run, this_run) }
    }

    /// Checks if the query is empty for the given [`World`], where the last change and current tick are given.
    ///
    /// This is equivalent to `self.iter().next().is_none()`, and thus the worst case runtime will be `O(n)`
    /// where `n` is the number of *potential* matches. This can be notably expensive for queries that rely
    /// on non-archetypal filters such as [`Added`], [`Changed`] or [`Spawned`] which must individually check
    /// each query result for a match.
    ///
    /// # Panics
    ///
    /// If `world` does not match the one used to call `QueryState::new` for this instance.
    ///
    /// [`Added`]: crate::query::Added
    /// [`Changed`]: crate::query::Changed
    /// [`Spawned`]: crate::query::Spawned
    #[inline]
    pub fn is_empty(&self, world: &World, last_run: Tick, this_run: Tick) -> bool {
        self.validate_world(world.id());
        // SAFETY:
        // - We have read access to the entire world, and `is_empty()` only performs read access.
        // - We called `validate_world`.
        unsafe {
            self.query_unchecked_manual_with_ticks(
                world.as_unsafe_world_cell_readonly(),
                last_run,
                this_run,
            )
        }
        .is_empty()
    }

    /// Returns `true` if the given [`Entity`] matches the query.
    ///
    /// This is always guaranteed to run in `O(1)` time.
    #[inline]
    pub fn contains(&self, entity: Entity, world: &World, last_run: Tick, this_run: Tick) -> bool {
        self.validate_world(world.id());
        // SAFETY:
        // - We have read access to the entire world, and `is_empty()` only performs read access.
        // - We called `validate_world`.
        unsafe {
            self.query_unchecked_manual_with_ticks(
                world.as_unsafe_world_cell_readonly(),
                last_run,
                this_run,
            )
        }
        .contains(entity)
    }

    /// Updates the state's internal view of the [`World`]'s archetypes. If this is not called before querying data,
    /// the results may not accurately reflect what is in the `world`.
    ///
    /// This is only required if a `manual` method (such as [`Self::get_manual`]) is being called, and it only needs to
    /// be called if the `world` has been structurally mutated (i.e. added/removed a component or resource). Users using
    /// non-`manual` methods such as [`QueryState::get`] do not need to call this as it will be automatically called for them.
    /// `manual` methods panic if archetypes were freed since the last update, see
    /// [manual methods](Self#manual-methods).
    ///
    /// The update drops the matched archetypes that were freed, in time linear in the number of
    /// matched archetypes, then matches the archetypes created since the last update. If a term
    /// may now decide differently for archetypes it already matched (see
    /// [`WorldQuery::rematch_generation`]), as a traversal term does after a source changes,
    /// every archetype is matched again instead.
    ///
    /// If you have an [`UnsafeWorldCell`] instead of `&World`, consider using [`QueryState::update_archetypes_unsafe_world_cell`].
    ///
    /// # Panics
    ///
    /// If `world` does not match the one used to call `QueryState::new` for this instance.
    #[inline]
    pub fn update_archetypes(&mut self, world: &World) {
        self.update_archetypes_unsafe_world_cell(world.as_unsafe_world_cell_readonly());
    }

    /// Updates the state's internal view of the `world`'s archetypes. If this is not called before querying data,
    /// the results may not accurately reflect what is in the `world`.
    ///
    /// This is only required if a `manual` method (such as [`Self::get_manual`]) is being called, and it only needs to
    /// be called if the `world` has been structurally mutated (i.e. added/removed a component or resource). Users using
    /// non-`manual` methods such as [`QueryState::get`] do not need to call this as it will be automatically called for them.
    ///
    /// # Note
    ///
    /// This method only accesses world metadata.
    ///
    /// # Panics
    ///
    /// If `world` does not match the one used to call `QueryState::new` for this instance.
    pub fn update_archetypes_unsafe_world_cell(&mut self, world: UnsafeWorldCell) {
        self.validate_world(world.id());
        D::update_archetypes(&mut self.fetch_state, world);
        F::update_archetypes(&mut self.filter_state, world);
        let rematch_generation =
            Self::term_rematch_generation(&self.fetch_state, &self.filter_state);
        if rematch_generation != self.rematch_generation {
            // Archetypes already matched may not match anymore, and the reverse.
            self.rematch_generation = rematch_generation;
            self.clear_matched_archetypes();
        }
        let archetypes = world.archetypes();
        // skip if we are already up to date
        if self.archetype_generation == archetypes.generation() {
            return;
        }
        if archetypes.last_removal() > self.archetype_generation {
            self.prune_archetypes(archetypes);
        }
        if self.component_access.required.is_clear() {
            let old_generation =
                core::mem::replace(&mut self.archetype_generation, archetypes.generation());

            for &archetype_id in archetypes.created_since(old_generation) {
                // SAFETY: The validate_world call ensures that the world is the same the QueryState
                // was initialized from.
                unsafe {
                    self.new_archetype(&archetypes[archetype_id]);
                }
            }
        } else {
            let old_generation =
                core::mem::replace(&mut self.archetype_generation, archetypes.generation());
            // Only the new archetypes of the required id with the fewest of them can match. If a
            // required id has no record, no archetype has it, so none can match.
            let index = archetypes.component_index();
            let mut candidates: Option<&[ArchetypeId]> = None;
            for component_id in self.component_access.required.iter() {
                let Some(record) = index.get(component_id) else {
                    return;
                };
                let new = record.since(old_generation);
                if candidates.is_none_or(|candidates| new.len() < candidates.len()) {
                    candidates = Some(new);
                }
            }
            for &archetype_id in candidates.unwrap_or_default() {
                // SAFETY: The validate_world call ensures that the world is the same the QueryState
                // was initialized from.
                unsafe {
                    self.new_archetype(&archetypes[archetype_id]);
                }
            }
        }
    }

    /// The sum of the [`WorldQuery::rematch_generation`] of `D` and `F`.
    fn term_rematch_generation(fetch_state: &D::State, filter_state: &F::State) -> u32 {
        D::rematch_generation(fetch_state).wrapping_add(F::rematch_generation(filter_state))
    }

    /// Forgets every matched archetype and table, so that the next update matches every
    /// archetype again.
    fn clear_matched_archetypes(&mut self) {
        self.matched_archetypes.clear();
        self.matched_tables.clear();
        self.matched_storage_ids.clear();
        self.matches.clear();
        self.archetype_generation = ArchetypeGeneration::initial();
        #[cfg(test)]
        {
            self.rematches += 1;
        }
    }

    /// Drops the matched archetypes that were freed since the last update, and those whose slot
    /// was reused by an archetype created since then. The new archetypes are matched afterwards
    /// like any other.
    ///
    /// This is linear in the number of matched archetypes, and runs at most once per update.
    fn prune_archetypes(&mut self, archetypes: &Archetypes) {
        let generation = self.archetype_generation;
        let dropped: Vec<usize> = self
            .matched_archetypes
            .ones()
            .filter(|&index| {
                let archetype = &archetypes[ArchetypeId::new(index)];
                archetype.is_vacant() || archetype.generation() >= generation
            })
            .collect();
        if dropped.is_empty() {
            return;
        }
        for index in dropped {
            self.matched_archetypes.remove(index);
        }
        let matched_archetypes = &self.matched_archetypes;
        self.matches
            .retain_archetypes(|archetype| matched_archetypes.contains(archetype.index()));
        // A live archetype never points at a freed table, so the tables of the archetypes that
        // are kept are the tables that are still matched.
        self.matched_tables.clear();
        for index in self.matched_archetypes.ones() {
            let table = archetypes[ArchetypeId::new(index)].table_id();
            self.matched_tables.grow_and_insert(table.as_usize());
        }
        if self.is_dense {
            let matched_tables = &self.matched_tables;
            self.matched_storage_ids.retain(|id| {
                // SAFETY: dense queries store table ids.
                matched_tables.contains(unsafe { id.table_id }.as_usize())
            });
        } else {
            let matched_archetypes = &self.matched_archetypes;
            self.matched_storage_ids.retain(|id| {
                // SAFETY: sparse queries store archetype ids.
                matched_archetypes.contains(unsafe { id.archetype_id }.index())
            });
        }
    }

    /// Panics if archetypes were freed since the last update of this state, because its
    /// matched archetypes may then name slots that hold other archetypes.
    #[inline]
    #[track_caller]
    pub(crate) fn validate_not_stale(&self, archetypes: &Archetypes) {
        #[inline(never)]
        #[track_caller]
        #[cold]
        fn panic_stale() -> ! {
            panic!("This QueryState was used without being updated after archetypes were freed. Call `QueryState::update_archetypes` first.");
        }

        if archetypes.last_removal() > self.archetype_generation {
            panic_stale();
        }
    }

    /// # Panics
    ///
    /// If `world_id` does not match the [`World`] used to call `QueryState::new` for this instance.
    ///
    /// Many unsafe query methods require the world to match for soundness. This function is the easiest
    /// way of ensuring that it matches.
    #[inline]
    #[track_caller]
    pub fn validate_world(&self, world_id: WorldId) {
        #[inline(never)]
        #[track_caller]
        #[cold]
        fn panic_mismatched(this: WorldId, other: WorldId) -> ! {
            panic!("Encountered a mismatched World. This QueryState was created from {this:?}, but a method was called using {other:?}.");
        }

        if self.world_id != world_id {
            panic_mismatched(self.world_id, world_id);
        }
    }

    /// Update the current [`QueryState`] with information from the provided [`Archetype`]
    /// (if applicable, i.e. if the archetype has any intersecting [`ComponentId`] with the current [`QueryState`]).
    ///
    /// # Safety
    /// `archetype` must be from the `World` this state was initialized from.
    pub unsafe fn new_archetype(&mut self, archetype: &Archetype) {
        if archetype.is_vacant() {
            return;
        }
        if D::matches_component_set(&self.fetch_state, &|id| archetype.matches_id(id))
            && F::matches_component_set(&self.filter_state, &|id| archetype.matches_id(id))
            && self.matches_component_set(&|id| archetype.matches_id(id))
            && D::matches_storage(&self.fetch_state, archetype)
            && F::matches_storage(&self.filter_state, archetype)
        {
            let archetype_index = archetype.id().index();
            if !self.matched_archetypes.contains(archetype_index) {
                if !self.matches.is_empty() && !self.matches.add_archetype(archetype) {
                    // The terms' wildcards are in the component set, so a required term always
                    // has a match.
                    debug_assert!(false, "a required match term has no match");
                    return;
                }
                self.matched_archetypes.grow_and_insert(archetype_index);
                if !self.is_dense {
                    self.matched_storage_ids.push(StorageId {
                        archetype_id: archetype.id(),
                    });
                }
            }
            let table_index = archetype.table_id().as_usize();
            if !self.matched_tables.contains(table_index) {
                self.matched_tables.grow_and_insert(table_index);
                if self.is_dense {
                    self.matched_storage_ids.push(StorageId {
                        table_id: archetype.table_id(),
                    });
                }
            }
        }
    }

    /// Returns `true` if this query matches a set of components. Otherwise, returns `false`.
    pub fn matches_component_set(&self, set_contains_id: &impl Fn(ComponentId) -> bool) -> bool {
        self.component_access.filter_sets.iter().any(|set| {
            set.with.iter().all(set_contains_id)
                && set.without.iter().all(|index| !set_contains_id(index))
        })
    }

    /// Use this to transform a [`QueryState`] into a more generic [`QueryState`].
    /// This can be useful for passing to another function that might take the more general form.
    /// See [`Query::transmute_lens`](crate::system::Query::transmute_lens) for more details.
    ///
    /// You should not call [`update_archetypes`](Self::update_archetypes) on the returned [`QueryState`] as the result will be unpredictable.
    /// You might end up with a mix of archetypes that only matched the original query + archetypes that only match
    /// the new [`QueryState`]. Most of the safe methods on [`QueryState`] call [`QueryState::update_archetypes`] internally, so this
    /// best used through a [`Query`]
    pub fn transmute<'a, NewD: SingleEntityQueryData>(
        &self,
        world: impl Into<UnsafeWorldCell<'a>>,
    ) -> QueryState<NewD> {
        self.transmute_filtered::<NewD, ()>(world.into())
    }

    /// Creates a new [`QueryState`] with the same underlying [`FilteredAccess`], matched tables and archetypes
    /// as self but with a new type signature.
    ///
    /// Panics if `NewD` or `NewF` require accesses that this query does not have.
    pub fn transmute_filtered<'a, NewD: SingleEntityQueryData, NewF: QueryFilter>(
        &self,
        world: impl Into<UnsafeWorldCell<'a>>,
    ) -> QueryState<NewD, NewF> {
        let world = world.into();
        self.validate_world(world.id());

        let mut component_access = FilteredAccess::default();
        let mut fetch_state = NewD::get_state(world.components()).expect("Could not create fetch_state, Please initialize all referenced components before transmuting.");
        let mut filter_state = NewF::get_state(world.components()).expect("Could not create filter_state, Please initialize all referenced components before transmuting.");
        // A fixed-source term panics here: it has no source.
        QueryState::<NewD, NewF>::init_sources(&mut fetch_state, &mut filter_state, &[]);
        self.assert_no_match_terms::<NewD, NewF>(&mut fetch_state, &mut filter_state);

        let mut self_access = self.component_access.clone();
        if D::IS_READ_ONLY {
            // The current state was transmuted from a mutable
            // `QueryData` to a read-only one.
            // Ignore any write access in the current state.
            self_access.access_mut().clear_writes();
        }

        NewD::update_component_access(&fetch_state, &mut component_access);
        NewD::provide_extra_access(
            &mut fetch_state,
            component_access.access_mut(),
            self_access.access(),
        );

        let mut filter_component_access = FilteredAccess::default();
        NewF::update_component_access(&filter_state, &mut filter_component_access);

        component_access.extend(&filter_component_access);
        assert!(
            component_access.is_subset(&self_access),
            "Transmuted state for {} attempts to access terms that are not allowed by original state {}.",
            DebugName::type_name::<(NewD, NewF)>(), DebugName::type_name::<(D, F)>()
        );

        // For transmuted queries, the dense-ness of the query is equal to the dense-ness of the original query.
        //
        // We ensure soundness using `FilteredAccess::required`.
        //
        // Any `WorldQuery` implementations that rely on a query being sparse for soundness,
        // including `&`, `&mut`, `Ref`, and `Mut`, will add a sparse set component to the `required` set.
        // (`Option<&Sparse>` and `Has<Sparse>` will incorrectly report a component as never being present
        // when doing dense iteration, but are not unsound.  See https://github.com/bevyengine/bevy/issues/16397)
        //
        // And any query with a sparse set component in the `required` set must have `is_dense = false`.
        // For static queries, the `WorldQuery` implementations ensure this.
        // For dynamic queries, anything that adds a `required` component also adds a `with` filter.
        //
        // The `component_access.is_subset()` check ensures that if the new query has a sparse set component in the `required` set,
        // then the original query must also have had that component in the `required` set.
        // Therefore, if the `WorldQuery` implementations rely on a query being sparse for soundness,
        // then there was a sparse set component in the `required` set, and the query has `is_dense = false`.
        let is_dense = self.is_dense;

        // SAFETY: `D: SingleEntityQueryData`, so we do not need to call `init_access`
        QueryState {
            world_id: self.world_id,
            archetype_generation: self.archetype_generation,
            rematch_generation: QueryState::<NewD, NewF>::term_rematch_generation(
                &fetch_state,
                &filter_state,
            ),
            #[cfg(test)]
            rematches: 0,
            matched_storage_ids: self.matched_storage_ids.clone(),
            is_dense,
            fetch_state,
            filter_state,
            matches: MatchCache::default(),
            delete_lock: DeleteLock::new(world.components(), &self_access),
            component_access: self_access,
            matched_tables: self.matched_tables.clone(),
            matched_archetypes: self.matched_archetypes.clone(),
            #[cfg(feature = "trace")]
            par_iter_span: tracing::info_span!(
                "par_for_each",
                query = format!("{}", ShortName(core::any::type_name::<D>())),
                filter = format!("{}", ShortName(core::any::type_name::<F>())),
            ),
        }
    }

    /// Use this to combine two queries. The data accessed will be the intersection
    /// of archetypes included in both queries. This can be useful for accessing a
    /// subset of the entities between two queries.
    ///
    /// You should not call `update_archetypes` on the returned `QueryState` as the result
    /// could be unpredictable. You might end up with a mix of archetypes that only matched
    /// the original query + archetypes that only match the new `QueryState`. Most of the
    /// safe methods on `QueryState` call [`QueryState::update_archetypes`] internally, so
    /// this is best used through a `Query`.
    ///
    /// ## Performance
    ///
    /// This will have similar performance as constructing a new `QueryState` since much of internal state
    /// needs to be reconstructed. But it will be a little faster as it only needs to compare the intersection
    /// of matching archetypes rather than iterating over all archetypes.
    ///
    /// ## Panics
    ///
    /// Will panic if `NewD` contains accesses not in `Q` or `OtherQ`.
    pub fn join<'a, OtherD: QueryData, NewD: SingleEntityQueryData>(
        &self,
        world: impl Into<UnsafeWorldCell<'a>>,
        other: &QueryState<OtherD>,
    ) -> QueryState<NewD, ()> {
        self.join_filtered::<_, (), NewD, ()>(world, other)
    }

    /// Use this to combine two queries. The data accessed will be the intersection
    /// of archetypes included in both queries.
    ///
    /// ## Panics
    ///
    /// Will panic if `NewD` or `NewF` requires accesses not in `Q` or `OtherQ`.
    pub fn join_filtered<
        'a,
        OtherD: QueryData,
        OtherF: QueryFilter,
        NewD: SingleEntityQueryData,
        NewF: QueryFilter,
    >(
        &self,
        world: impl Into<UnsafeWorldCell<'a>>,
        other: &QueryState<OtherD, OtherF>,
    ) -> QueryState<NewD, NewF> {
        if self.world_id != other.world_id {
            panic!("Joining queries initialized on different worlds is not allowed.");
        }

        let world = world.into();

        self.validate_world(world.id());

        let mut component_access = FilteredAccess::default();
        let mut new_fetch_state = NewD::get_state(world.components())
            .expect("Could not create fetch_state, Please initialize all referenced components before transmuting.");
        let mut new_filter_state = NewF::get_state(world.components())
            .expect("Could not create filter_state, Please initialize all referenced components before transmuting.");
        // A fixed-source term panics here: it has no source.
        QueryState::<NewD, NewF>::init_sources(&mut new_fetch_state, &mut new_filter_state, &[]);
        self.assert_no_match_terms::<NewD, NewF>(&mut new_fetch_state, &mut new_filter_state);
        assert!(
            other.matches.is_empty(),
            "queries with wildcard match terms cannot be transmuted or joined yet"
        );

        let mut joined_component_access = self.component_access.clone();
        joined_component_access.extend(&other.component_access);

        if D::IS_READ_ONLY && self.component_access.access().has_any_write()
            || OtherD::IS_READ_ONLY && other.component_access.access().has_any_write()
        {
            // One of the input states was transmuted from a mutable
            // `QueryData` to a read-only one.
            // Ignore any write access in that current state.
            // The simplest way to do this is to clear *all* writes
            // and then add back in any writes that are valid
            joined_component_access.access_mut().clear_writes();
            if !D::IS_READ_ONLY {
                joined_component_access
                    .access_mut()
                    .extend(self.component_access.access());
            }
            if !OtherD::IS_READ_ONLY {
                joined_component_access
                    .access_mut()
                    .extend(other.component_access.access());
            }
        }

        NewD::update_component_access(&new_fetch_state, &mut component_access);
        NewD::provide_extra_access(
            &mut new_fetch_state,
            component_access.access_mut(),
            joined_component_access.access(),
        );

        let mut new_filter_component_access = FilteredAccess::default();
        NewF::update_component_access(&new_filter_state, &mut new_filter_component_access);

        component_access.extend(&new_filter_component_access);

        assert!(
            component_access.is_subset(&joined_component_access),
            "Joined state for {} attempts to access terms that are not allowed by state {} joined with {}.",
            DebugName::type_name::<(NewD, NewF)>(), DebugName::type_name::<(D, F)>(), DebugName::type_name::<(OtherD, OtherF)>()
        );

        self.validate_not_stale(world.archetypes());
        other.validate_not_stale(world.archetypes());
        if self.archetype_generation != other.archetype_generation {
            warn!("You have tried to join queries with different archetype_generations. This could lead to unpredictable results.");
        }

        // the join is dense of both the queries were dense.
        let is_dense = self.is_dense && other.is_dense;

        // take the intersection of the matched ids
        let mut matched_tables = self.matched_tables.clone();
        let mut matched_archetypes = self.matched_archetypes.clone();
        matched_tables.intersect_with(&other.matched_tables);
        matched_archetypes.intersect_with(&other.matched_archetypes);
        let matched_storage_ids = if is_dense {
            matched_tables
                .ones()
                .map(|id| StorageId {
                    table_id: TableId::from_usize(id),
                })
                .collect()
        } else {
            matched_archetypes
                .ones()
                .map(|id| StorageId {
                    archetype_id: ArchetypeId::new(id),
                })
                .collect()
        };

        // SAFETY: `D: SingleEntityQueryData`, so we do not need to call `init_access`
        QueryState {
            world_id: self.world_id,
            archetype_generation: self.archetype_generation,
            rematch_generation: QueryState::<NewD, NewF>::term_rematch_generation(
                &new_fetch_state,
                &new_filter_state,
            ),
            #[cfg(test)]
            rematches: 0,
            matched_storage_ids,
            is_dense,
            fetch_state: new_fetch_state,
            filter_state: new_filter_state,
            matches: MatchCache::default(),
            delete_lock: DeleteLock::new(world.components(), &joined_component_access),
            component_access: joined_component_access,
            matched_tables,
            matched_archetypes,
            #[cfg(feature = "trace")]
            par_iter_span: tracing::info_span!(
                "par_for_each",
                query = format!("{}", ShortName(core::any::type_name::<D>())),
                filter = format!("{}", ShortName(core::any::type_name::<F>())),
            ),
        }
    }

    /// Gets the query result for the given [`World`] and [`Entity`].
    ///
    /// This can only be called for read-only queries, see [`Self::get_mut`] for write-queries.
    ///
    /// If you need to get multiple items at once but get borrowing errors,
    /// consider using [`Self::update_archetypes`] followed by multiple [`Self::get_manual`] calls,
    /// or making a single call with [`Self::get_many`]  or [`Self::iter_many`].
    ///
    /// This is always guaranteed to run in `O(1)` time.
    #[inline]
    pub fn get<'w>(
        &mut self,
        world: &'w World,
        entity: Entity,
    ) -> Result<ROQueryItem<'w, '_, D>, QueryEntityError> {
        self.query(world).get_inner(entity)
    }

    /// Returns the read-only query results for the given array of [`Entity`].
    ///
    /// In case of a nonexisting entity or mismatched component, a [`QueryEntityError`] is
    /// returned instead.
    ///
    /// Note that the unlike [`QueryState::get_many_mut`], the entities passed in do not need to be unique.
    ///
    /// # Examples
    ///
    /// ```
    /// use bevy_ecs::prelude::*;
    /// use bevy_ecs::query::QueryEntityError;
    ///
    /// #[derive(Component, PartialEq, Debug)]
    /// struct A(usize);
    ///
    /// let mut world = World::new();
    /// let entity_vec: Vec<Entity> = (0..3).map(|i|world.spawn(A(i)).id()).collect();
    /// let entities: [Entity; 3] = entity_vec.try_into().unwrap();
    ///
    /// world.spawn(A(73));
    ///
    /// let mut query_state = world.query::<&A>();
    ///
    /// let component_values = query_state.get_many(&world, entities).unwrap();
    ///
    /// assert_eq!(component_values, [&A(0), &A(1), &A(2)]);
    ///
    /// let wrong_entity = Entity::from_raw_u32(365).unwrap();
    ///
    /// assert_eq!(match query_state.get_many(&mut world, [wrong_entity]).unwrap_err() {QueryEntityError::NotSpawned(error) => error.entity(), _ => panic!()}, wrong_entity);
    /// ```
    #[inline]
    pub fn get_many<'w, const N: usize>(
        &mut self,
        world: &'w World,
        entities: [Entity; N],
    ) -> Result<[ROQueryItem<'w, '_, D>; N], QueryEntityError> {
        self.query(world).get_many_inner(entities)
    }

    /// Returns the read-only query results for the given [`UniqueEntityArray`].
    ///
    /// In case of a nonexisting entity or mismatched component, a [`QueryEntityError`] is
    /// returned instead.
    ///
    /// # Examples
    ///
    /// ```
    /// use bevy_ecs::{prelude::*, query::QueryEntityError, entity::{EntitySetIterator, UniqueEntityArray, UniqueEntityVec}};
    ///
    /// #[derive(Component, PartialEq, Debug)]
    /// struct A(usize);
    ///
    /// let mut world = World::new();
    /// let entity_set: UniqueEntityVec = world.spawn_batch((0..3).map(A)).collect_set();
    /// let entity_set: UniqueEntityArray<3> = entity_set.try_into().unwrap();
    ///
    /// world.spawn(A(73));
    ///
    /// let mut query_state = world.query::<&A>();
    ///
    /// let component_values = query_state.get_many_unique(&world, entity_set).unwrap();
    ///
    /// assert_eq!(component_values, [&A(0), &A(1), &A(2)]);
    ///
    /// let wrong_entity = Entity::from_raw_u32(365).unwrap();
    ///
    /// assert_eq!(match query_state.get_many_unique(&mut world, UniqueEntityArray::from([wrong_entity])).unwrap_err() {QueryEntityError::NotSpawned(error) => error.entity(), _ => panic!()}, wrong_entity);
    /// ```
    #[inline]
    pub fn get_many_unique<'w, const N: usize>(
        &mut self,
        world: &'w World,
        entities: UniqueEntityArray<N>,
    ) -> Result<[ROQueryItem<'w, '_, D>; N], QueryEntityError> {
        self.query(world).get_many_unique_inner(entities)
    }

    /// Gets the query result for the given [`World`] and [`Entity`].
    ///
    /// This is always guaranteed to run in `O(1)` time.
    #[inline]
    pub fn get_mut<'w>(
        &mut self,
        world: &'w mut World,
        entity: Entity,
    ) -> Result<D::Item<'w, '_>, QueryEntityError> {
        self.query_mut(world).get_inner(entity)
    }

    /// Returns the query results for the given array of [`Entity`].
    ///
    /// In case of a nonexisting entity or mismatched component, a [`QueryEntityError`] is
    /// returned instead.
    ///
    /// ```
    /// use bevy_ecs::prelude::*;
    /// use bevy_ecs::query::QueryEntityError;
    ///
    /// #[derive(Component, PartialEq, Debug)]
    /// struct A(usize);
    ///
    /// let mut world = World::new();
    ///
    /// let entities: Vec<Entity> = (0..3).map(|i|world.spawn(A(i)).id()).collect();
    /// let entities: [Entity; 3] = entities.try_into().unwrap();
    ///
    /// world.spawn(A(73));
    ///
    /// let mut query_state = world.query::<&mut A>();
    ///
    /// let mut mutable_component_values = query_state.get_many_mut(&mut world, entities).unwrap();
    ///
    /// for mut a in &mut mutable_component_values {
    ///     a.0 += 5;
    /// }
    ///
    /// let component_values = query_state.get_many(&world, entities).unwrap();
    ///
    /// assert_eq!(component_values, [&A(5), &A(6), &A(7)]);
    ///
    /// let wrong_entity = Entity::from_raw_u32(57).unwrap();
    /// let invalid_entity = world.spawn_empty().id();
    ///
    /// assert_eq!(match query_state.get_many(&mut world, [wrong_entity]).unwrap_err() {QueryEntityError::NotSpawned(error) => error.entity(), _ => panic!()}, wrong_entity);
    /// assert_eq!(match query_state.get_many_mut(&mut world, [invalid_entity]).unwrap_err() {QueryEntityError::QueryDoesNotMatch(entity, _) => entity, _ => panic!()}, invalid_entity);
    /// assert_eq!(query_state.get_many_mut(&mut world, [entities[0], entities[0]]).unwrap_err(), QueryEntityError::AliasedMutability(entities[0]));
    /// ```
    #[inline]
    pub fn get_many_mut<'w, const N: usize>(
        &mut self,
        world: &'w mut World,
        entities: [Entity; N],
    ) -> Result<[D::Item<'w, '_>; N], QueryEntityError>
    where
        D: IterQueryData,
    {
        self.query_mut(world).get_many_mut_inner(entities)
    }

    /// Returns the query results for the given [`UniqueEntityArray`].
    ///
    /// In case of a nonexisting entity or mismatched component, a [`QueryEntityError`] is
    /// returned instead.
    ///
    /// ```
    /// use bevy_ecs::{prelude::*, query::QueryEntityError, entity::{EntitySetIterator, UniqueEntityArray, UniqueEntityVec}};
    ///
    /// #[derive(Component, PartialEq, Debug)]
    /// struct A(usize);
    ///
    /// let mut world = World::new();
    ///
    /// let entity_set: UniqueEntityVec = world.spawn_batch((0..3).map(A)).collect_set();
    /// let entity_set: UniqueEntityArray<3> = entity_set.try_into().unwrap();
    ///
    /// world.spawn(A(73));
    ///
    /// let mut query_state = world.query::<&mut A>();
    ///
    /// let mut mutable_component_values = query_state.get_many_unique_mut(&mut world, entity_set).unwrap();
    ///
    /// for mut a in &mut mutable_component_values {
    ///     a.0 += 5;
    /// }
    ///
    /// let component_values = query_state.get_many_unique(&world, entity_set).unwrap();
    ///
    /// assert_eq!(component_values, [&A(5), &A(6), &A(7)]);
    ///
    /// let wrong_entity = Entity::from_raw_u32(57).unwrap();
    /// let invalid_entity = world.spawn_empty().id();
    ///
    /// assert_eq!(match query_state.get_many_unique(&mut world, UniqueEntityArray::from([wrong_entity])).unwrap_err() {QueryEntityError::NotSpawned(error) => error.entity(), _ => panic!()}, wrong_entity);
    /// assert_eq!(match query_state.get_many_unique_mut(&mut world, UniqueEntityArray::from([invalid_entity])).unwrap_err() {QueryEntityError::QueryDoesNotMatch(entity, _) => entity, _ => panic!()}, invalid_entity);
    /// ```
    #[inline]
    pub fn get_many_unique_mut<'w, const N: usize>(
        &mut self,
        world: &'w mut World,
        entities: UniqueEntityArray<N>,
    ) -> Result<[D::Item<'w, '_>; N], QueryEntityError>
    where
        D: IterQueryData,
    {
        self.query_mut(world).get_many_unique_inner(entities)
    }

    /// Gets the query result for the given [`World`] and [`Entity`].
    ///
    /// This method is slightly more efficient than [`QueryState::get`] in some situations, since
    /// it does not update this instance's internal cache. This method will return an error if `entity`
    /// belongs to an archetype that has not been cached.
    ///
    /// To ensure that the cache is up to date, call [`QueryState::update_archetypes`] before this method.
    /// The cache is also updated in [`QueryState::new`], `QueryState::get`, or any method with mutable
    /// access to `self`.
    ///
    /// This can only be called for read-only queries, see [`Self::get_mut`] for mutable queries.
    ///
    /// This is always guaranteed to run in `O(1)` time.
    #[inline]
    pub fn get_manual<'w>(
        &self,
        world: &'w World,
        entity: Entity,
    ) -> Result<ROQueryItem<'w, '_, D>, QueryEntityError> {
        self.query_manual(world).get_inner(entity)
    }

    /// Gets the query result for the given [`World`] and [`Entity`].
    ///
    /// This is always guaranteed to run in `O(1)` time.
    ///
    /// # Safety
    ///
    /// This does not check for mutable query correctness. To be safe, make sure mutable queries
    /// have unique access to the components they query.
    #[inline]
    pub unsafe fn get_unchecked<'w>(
        &mut self,
        world: UnsafeWorldCell<'w>,
        entity: Entity,
    ) -> Result<D::Item<'w, '_>, QueryEntityError> {
        // SAFETY: Upheld by caller
        unsafe { self.query_unchecked(world) }.get_inner(entity)
    }

    /// Returns an [`Iterator`] over the query results for the given [`World`].
    ///
    /// This can only be called for read-only queries, see [`Self::iter_mut`] for write-queries.
    ///
    /// If you need to iterate multiple times at once but get borrowing errors,
    /// consider using [`Self::update_archetypes`] followed by multiple [`Self::iter_manual`] calls.
    #[inline]
    pub fn iter<'w, 's>(&'s mut self, world: &'w World) -> QueryIter<'w, 's, D::ReadOnly, F> {
        self.query(world).iter_inner()
    }

    /// Returns an [`Iterator`] over the query results for the given [`World`].
    ///
    /// This iterator is always guaranteed to return results from each matching entity once and only once.
    /// Iteration order is not guaranteed.
    #[inline]
    pub fn iter_mut<'w, 's>(&'s mut self, world: &'w mut World) -> QueryIter<'w, 's, D, F> {
        self.query_mut(world).iter_inner()
    }

    /// Returns an [`Iterator`] over the query results for the given [`World`], with one result
    /// per entity and wildcard match. See [`Query::iter_matches`].
    ///
    /// This can only be called for read-only queries, see [`Self::iter_matches_mut`] for
    /// write-queries.
    #[inline]
    pub fn iter_matches<'w, 's>(
        &'s mut self,
        world: &'w World,
    ) -> QueryMatchIter<'w, 's, D::ReadOnly, F> {
        self.query(world).iter_matches_inner()
    }

    /// Returns a [`QueryMatchIter`] over the query results for the given [`World`], with one
    /// result per entity and wildcard match. See [`Query::iter_matches_mut`].
    #[inline]
    pub fn iter_matches_mut<'w, 's>(
        &'s mut self,
        world: &'w mut World,
    ) -> QueryMatchIter<'w, 's, D, F> {
        self.query_mut(world).iter_matches_inner()
    }

    /// Returns an [`Iterator`] over the query results for the given [`World`] without updating the query's archetypes.
    /// Archetypes must be manually updated before by using [`Self::update_archetypes`].
    ///
    /// This iterator is always guaranteed to return results from each matching entity once and only once.
    /// Iteration order is not guaranteed.
    ///
    /// This can only be called for read-only queries.
    #[inline]
    pub fn iter_manual<'w, 's>(&'s self, world: &'w World) -> QueryIter<'w, 's, D::ReadOnly, F> {
        self.query_manual(world).into_iter()
    }

    /// Returns an [`Iterator`] over all possible combinations of `K` query results without repetition.
    /// This can only be called for read-only queries.
    ///
    /// A combination is an arrangement of a collection of items where order does not matter.
    ///
    /// `K` is the number of items that make up each subset, and the number of items returned by the iterator.
    /// `N` is the number of total entities output by query.
    ///
    /// For example, given the list [1, 2, 3, 4], where `K` is 2, the combinations without repeats are
    /// [1, 2], [1, 3], [1, 4], [2, 3], [2, 4], [3, 4].
    /// And in this case, `N` would be defined as 4 since the size of the input list is 4.
    ///
    ///  For combinations of size `K` of query taking `N` inputs, you will get:
    /// - if `K == N`: one combination of all query results
    /// - if `K < N`: all possible `K`-sized combinations of query results, without repetition
    /// - if `K > N`: empty set (no `K`-sized combinations exist)
    ///
    /// The `iter_combinations` method does not guarantee order of iteration.
    ///
    /// This iterator is always guaranteed to return results from each unique pair of matching entities.
    /// Iteration order is not guaranteed.
    ///
    /// This can only be called for read-only queries, see [`Self::iter_combinations_mut`] for
    /// write-queries.
    #[inline]
    pub fn iter_combinations<'w, 's, const K: usize>(
        &'s mut self,
        world: &'w World,
    ) -> QueryCombinationIter<'w, 's, D::ReadOnly, F, K> {
        self.query(world).iter_combinations_inner()
    }

    /// Returns an [`Iterator`] over all possible combinations of `K` query results without repetition.
    ///
    /// A combination is an arrangement of a collection of items where order does not matter.
    ///
    /// `K` is the number of items that make up each subset, and the number of items returned by the iterator.
    /// `N` is the number of total entities output by query.
    ///
    /// For example, given the list [1, 2, 3, 4], where `K` is 2, the combinations without repeats are
    /// [1, 2], [1, 3], [1, 4], [2, 3], [2, 4], [3, 4].
    /// And in this case, `N` would be defined as 4 since the size of the input list is 4.
    ///
    ///  For combinations of size `K` of query taking `N` inputs, you will get:
    /// - if `K == N`: one combination of all query results
    /// - if `K < N`: all possible `K`-sized combinations of query results, without repetition
    /// - if `K > N`: empty set (no `K`-sized combinations exist)
    ///
    /// The `iter_combinations_mut` method does not guarantee order of iteration.
    #[inline]
    pub fn iter_combinations_mut<'w, 's, const K: usize>(
        &'s mut self,
        world: &'w mut World,
    ) -> QueryCombinationIter<'w, 's, D, F, K>
    where
        D: IterQueryData,
    {
        self.query_mut(world).iter_combinations_inner()
    }

    /// Returns an [`Iterator`] over the read-only query items generated from an [`Entity`] list.
    ///
    /// Items are returned in the order of the list of entities.
    /// In case of a nonexisting entity or mismatched component, a [`QueryEntityError`] is generated instead.
    ///
    /// If you need to iterate multiple times at once but get borrowing errors,
    /// consider using [`Self::update_archetypes`] followed by multiple [`Self::iter_many_manual`] calls.
    ///
    /// # See also
    ///
    /// - [`iter_many_mut`](Self::iter_many_mut) to get mutable query items.
    #[inline]
    pub fn iter_many<'w, 's, EntityList: IntoIterator<Item: EntityEquivalent>>(
        &'s mut self,
        world: &'w World,
        entities: EntityList,
    ) -> QueryManyIter<'w, 's, D::ReadOnly, F, EntityList::IntoIter> {
        self.query(world).iter_many_inner(entities)
    }

    /// Returns an [`Iterator`] over the read-only query items generated from an [`Entity`] list.
    ///
    /// Items are returned in the order of the list of entities.
    /// In case of a nonexisting entity or mismatched component, a [`QueryEntityError`] is generated instead.
    ///
    /// If `world` archetypes changed since [`Self::update_archetypes`] was last called,
    /// this will skip entities contained in new archetypes.
    ///
    /// This can only be called for read-only queries.
    ///
    /// # See also
    ///
    /// - [`iter_many`](Self::iter_many) to update archetypes.
    /// - [`iter_manual`](Self::iter_manual) to iterate over all query items.
    #[inline]
    pub fn iter_many_manual<'w, 's, EntityList: IntoIterator<Item: EntityEquivalent>>(
        &'s self,
        world: &'w World,
        entities: EntityList,
    ) -> QueryManyIter<'w, 's, D::ReadOnly, F, EntityList::IntoIter> {
        self.query_manual(world).iter_many_inner(entities)
    }

    /// Returns an iterator over the query items generated from an [`Entity`] list.
    ///
    /// Items are returned in the order of the list of entities.
    /// In case of a nonexisting entity or mismatched component, a [`QueryEntityError`] is generated instead.
    #[inline]
    pub fn iter_many_mut<'w, 's, EntityList: IntoIterator<Item: EntityEquivalent>>(
        &'s mut self,
        world: &'w mut World,
        entities: EntityList,
    ) -> QueryManyIter<'w, 's, D, F, EntityList::IntoIter> {
        self.query_mut(world).iter_many_inner(entities)
    }

    /// Returns an [`Iterator`] over the unique read-only query items generated from an [`EntitySet`].
    ///
    /// Items are returned in the order of the list of entities.
    /// In case of a nonexisting entity or mismatched component, a [`QueryEntityError`] is generated instead.
    ///
    /// # See also
    ///
    /// - [`iter_many_unique_mut`](Self::iter_many_unique_mut) to get mutable query items.
    #[inline]
    pub fn iter_many_unique<'w, 's, EntityList: EntitySet>(
        &'s mut self,
        world: &'w World,
        entities: EntityList,
    ) -> QueryManyUniqueIter<'w, 's, D::ReadOnly, F, EntityList::IntoIter> {
        self.query(world).iter_many_unique_inner(entities)
    }

    /// Returns an [`Iterator`] over the unique read-only query items generated from an [`EntitySet`].
    ///
    /// Items are returned in the order of the list of entities.
    /// In case of a nonexisting entity or mismatched component, a [`QueryEntityError`] is generated instead.
    ///
    /// If `world` archetypes changed since [`Self::update_archetypes`] was last called,
    /// this will skip entities contained in new archetypes.
    ///
    /// This can only be called for read-only queries.
    ///
    /// # See also
    ///
    /// - [`iter_many_unique`](Self::iter_many) to update archetypes.
    /// - [`iter_many`](Self::iter_many) to iterate over a non-unique entity list.
    /// - [`iter_manual`](Self::iter_manual) to iterate over all query items.
    #[inline]
    pub fn iter_many_unique_manual<'w, 's, EntityList: EntitySet>(
        &'s self,
        world: &'w World,
        entities: EntityList,
    ) -> QueryManyUniqueIter<'w, 's, D::ReadOnly, F, EntityList::IntoIter> {
        self.query_manual(world).iter_many_unique_inner(entities)
    }

    /// Returns an iterator over the unique query items generated from an [`EntitySet`].
    ///
    /// Items are returned in the order of the list of entities.
    /// In case of a nonexisting entity or mismatched component, a [`QueryEntityError`] is generated instead.
    #[inline]
    pub fn iter_many_unique_mut<'w, 's, EntityList: EntitySet>(
        &'s mut self,
        world: &'w mut World,
        entities: EntityList,
    ) -> QueryManyUniqueIter<'w, 's, D, F, EntityList::IntoIter>
    where
        D: IterQueryData,
    {
        self.query_mut(world).iter_many_unique_inner(entities)
    }
    /// Returns an [`Iterator`] over the query results for the given [`World`].
    ///
    /// This iterator is always guaranteed to return results from each matching entity once and only once.
    /// Iteration order is not guaranteed.
    ///
    /// # Safety
    ///
    /// This does not check for mutable query correctness. To be safe, make sure mutable queries
    /// have unique access to the components they query.
    #[inline]
    pub unsafe fn iter_unchecked<'w, 's>(
        &'s mut self,
        world: UnsafeWorldCell<'w>,
    ) -> QueryIter<'w, 's, D, F> {
        // SAFETY: Upheld by caller
        unsafe { self.query_unchecked(world) }.iter_inner()
    }

    /// Returns an [`Iterator`] over all possible combinations of `K` query results for the
    /// given [`World`] without repetition.
    /// This can only be called for read-only queries.
    ///
    /// This iterator is always guaranteed to return results from each unique pair of matching entities.
    /// Iteration order is not guaranteed.
    ///
    /// # Safety
    ///
    /// This does not check for mutable query correctness. To be safe, make sure mutable queries
    /// have unique access to the components they query.
    #[inline]
    pub unsafe fn iter_combinations_unchecked<'w, 's, const K: usize>(
        &'s mut self,
        world: UnsafeWorldCell<'w>,
    ) -> QueryCombinationIter<'w, 's, D, F, K>
    where
        D: IterQueryData,
    {
        // SAFETY: Upheld by caller
        unsafe { self.query_unchecked(world) }.iter_combinations_inner()
    }

    /// Returns a parallel iterator over the query results for the given [`World`].
    ///
    /// This can only be called for read-only queries, see [`par_iter_mut`] for write-queries.
    ///
    /// Note that you must use the `for_each` method to iterate over the
    /// results, see [`par_iter_mut`] for an example.
    ///
    /// [`par_iter_mut`]: Self::par_iter_mut
    #[inline]
    pub fn par_iter<'w, 's>(
        &'s mut self,
        world: &'w World,
    ) -> QueryParIter<'w, 's, D::ReadOnly, F> {
        self.query(world).par_iter_inner()
    }

    /// Returns a parallel iterator over the query results for the given [`World`].
    ///
    /// This can only be called for mutable queries, see [`par_iter`] for read-only-queries.
    ///
    /// # Examples
    ///
    /// ```
    /// use bevy_ecs::prelude::*;
    /// use bevy_ecs::query::QueryEntityError;
    ///
    /// #[derive(Component, PartialEq, Debug)]
    /// struct A(usize);
    ///
    /// # bevy_tasks::ComputeTaskPool::get_or_init(|| bevy_tasks::TaskPool::new());
    ///
    /// let mut world = World::new();
    ///
    /// # let entities: Vec<Entity> = (0..3).map(|i| world.spawn(A(i)).id()).collect();
    /// # let entities: [Entity; 3] = entities.try_into().unwrap();
    ///
    /// let mut query_state = world.query::<&mut A>();
    ///
    /// query_state.par_iter_mut(&mut world).for_each(|mut a| {
    ///     a.0 += 5;
    /// });
    ///
    /// # let component_values = query_state.get_many(&world, entities).unwrap();
    ///
    /// # assert_eq!(component_values, [&A(5), &A(6), &A(7)]);
    ///
    /// # let wrong_entity = Entity::from_raw_u32(57).unwrap();
    /// # let invalid_entity = world.spawn_empty().id();
    ///
    /// # assert_eq!(match query_state.get_many(&mut world, [wrong_entity]).unwrap_err() {QueryEntityError::NotSpawned(error) => error.entity(), _ => panic!()}, wrong_entity);
    /// assert_eq!(match query_state.get_many_mut(&mut world, [invalid_entity]).unwrap_err() {QueryEntityError::QueryDoesNotMatch(entity, _) => entity, _ => panic!()}, invalid_entity);
    /// # assert_eq!(query_state.get_many_mut(&mut world, [entities[0], entities[0]]).unwrap_err(), QueryEntityError::AliasedMutability(entities[0]));
    /// ```
    ///
    /// # Panics
    /// The [`ComputeTaskPool`] is not initialized. If using this from a query that is being
    /// initialized and run from the ECS scheduler, this should never panic.
    ///
    /// [`par_iter`]: Self::par_iter
    /// [`ComputeTaskPool`]: bevy_tasks::ComputeTaskPool
    #[inline]
    pub fn par_iter_mut<'w, 's>(&'s mut self, world: &'w mut World) -> QueryParIter<'w, 's, D, F>
    where
        D: IterQueryData,
    {
        self.query_mut(world).par_iter_inner()
    }

    /// Returns a contiguous iterator over the query results for the given [`World`] or [`Err`] with [`QueryNotDenseError`] if
    /// the query is not dense hence not contiguously iterable.
    #[inline]
    pub fn contiguous_iter<'w, 's>(
        &'s mut self,
        world: &'w World,
    ) -> Result<QueryContiguousIter<'w, 's, D::ReadOnly, F>, QueryNotDenseError>
    where
        D::ReadOnly: ContiguousQueryData,
        F: ArchetypeFilter,
    {
        self.query(world).contiguous_iter_inner()
    }

    /// Returns a contiguous iterator over the query results for the given [`World`] or [`Err`] with [`QueryNotDenseError`] if
    /// the query is not dense hence not contiguously iterable.
    ///
    /// This can only be called for mutable queries, see [`Self::contiguous_iter`] for read-only-queries.
    #[inline]
    pub fn contiguous_iter_mut<'w, 's>(
        &'s mut self,
        world: &'w mut World,
    ) -> Result<QueryContiguousIter<'w, 's, D, F>, QueryNotDenseError>
    where
        D: ContiguousQueryData,
        F: ArchetypeFilter,
    {
        self.query_mut(world).contiguous_iter_inner()
    }

    /// Returns a parallel contiguous iterator over the query results for the
    /// given [`World`] or [`Err`] with [`QueryNotDenseError`] if the query is
    /// not dense hence not contiguously iterable.
    ///
    /// This can only be called for read-only queries. See
    /// [`Self::contiguous_par_iter_mut`] for queries that may write to the
    /// components.
    ///
    /// Note that you must use the [`QueryContiguousParIter::for_each`] method
    /// to iterate over the results. See [`Self::contiguous_par_iter_mut`] for
    /// an example.
    ///
    /// # Panics
    /// The [`ComputeTaskPool`] is not initialized. If using this from a query
    /// that is being initialized and run from the ECS scheduler, this should
    /// never panic.
    ///
    /// [`ComputeTaskPool`]: bevy_tasks::ComputeTaskPool
    #[inline]
    pub fn contiguous_par_iter<'w, 's>(
        &'s mut self,
        world: &'w World,
    ) -> Result<QueryContiguousParIter<'w, 's, D::ReadOnly, F>, QueryNotDenseError>
    where
        D::ReadOnly: ContiguousQueryData,
        F: ArchetypeFilter,
    {
        self.query(world).contiguous_par_iter_inner()
    }

    /// Returns a parallel contiguous iterator over the query results for the
    /// given [`World`] or [`Err`] with [`QueryNotDenseError`] if the query is
    /// not dense hence not contiguously iterable.
    ///
    /// This version of the method is for mutable queries. For read-only
    /// queries, see [`Self::contiguous_par_iter`].
    ///
    /// # Examples
    ///
    /// ```
    /// use bevy_ecs::prelude::*;
    /// use bevy_ecs::query::QueryEntityError;
    ///
    /// #[derive(Component, PartialEq, Debug)]
    /// struct A(usize);
    ///
    /// # bevy_tasks::ComputeTaskPool::get_or_init(|| bevy_tasks::TaskPool::new());
    ///
    /// let mut world = World::new();
    ///
    /// # let entities: Vec<Entity> = (0..3).map(|i| world.spawn(A(i)).id()).collect();
    /// # let entities: [Entity; 3] = entities.try_into().unwrap();
    ///
    /// let mut query_state = world.query::<&mut A>();
    ///
    /// query_state.contiguous_par_iter_mut(&mut world).unwrap().for_each(|mut batch| {
    ///     for a in batch {
    ///         a.0 += 5;
    ///     }
    /// });
    ///
    /// # let component_values = query_state.get_many(&world, entities).unwrap();
    ///
    /// # assert_eq!(component_values, [&A(5), &A(6), &A(7)]);
    ///
    /// # let wrong_entity = Entity::from_raw_u32(57).unwrap();
    /// # let invalid_entity = world.spawn_empty().id();
    ///
    /// # assert_eq!(match query_state.get_many(&mut world, [wrong_entity]).unwrap_err() {QueryEntityError::NotSpawned(error) => error.entity(), _ => panic!()}, wrong_entity);
    /// assert_eq!(match query_state.get_many_mut(&mut world, [invalid_entity]).unwrap_err() {QueryEntityError::QueryDoesNotMatch(entity, _) => entity, _ => panic!()}, invalid_entity);
    /// # assert_eq!(query_state.get_many_mut(&mut world, [entities[0], entities[0]]).unwrap_err(), QueryEntityError::AliasedMutability(entities[0]));
    /// ```
    ///
    /// # Panics
    /// The [`ComputeTaskPool`] is not initialized. If using this from a query
    /// that is being initialized and run from the ECS scheduler, this should
    /// never panic.
    ///
    /// [`ComputeTaskPool`]: bevy_tasks::ComputeTaskPool
    #[inline]
    pub fn contiguous_par_iter_mut<'w, 's>(
        &'s mut self,
        world: &'w mut World,
    ) -> Result<QueryContiguousParIter<'w, 's, D, F>, QueryNotDenseError>
    where
        D: ContiguousQueryData,
        F: ArchetypeFilter,
    {
        self.query_mut(world).contiguous_par_iter_inner()
    }

    /// Runs `func` on each query result in parallel for the given [`World`], where the last change and
    /// the current change tick are given. This is faster than the equivalent
    /// `iter()` method, but cannot be chained like a normal [`Iterator`].
    ///
    /// # Panics
    /// The [`ComputeTaskPool`] is not initialized. If using this from a query that is being
    /// initialized and run from the ECS scheduler, this should never panic.
    ///
    /// # Safety
    ///
    /// This does not check for mutable query correctness. To be safe, make sure mutable queries
    /// have unique access to the components they query.
    /// This does not validate that `world.id()` matches `self.world_id`. Calling this on a `world`
    /// with a mismatched [`WorldId`] is unsound.
    ///
    /// [`ComputeTaskPool`]: bevy_tasks::ComputeTaskPool
    #[cfg(all(not(target_family = "wasm"), feature = "multi_threaded"))]
    pub(crate) unsafe fn par_fold_init_unchecked_manual<'w, 's, T, FN, INIT>(
        &'s self,
        init_accum: INIT,
        world: UnsafeWorldCell<'w>,
        batch_size: u32,
        func: FN,
        last_run: Tick,
        this_run: Tick,
    ) where
        FN: Fn(T, D::Item<'w, 's>) -> T + Send + Sync + Clone,
        INIT: Fn() -> T + Sync + Send + Clone,
        D: IterQueryData,
    {
        // NOTE: If you are changing query iteration code, remember to update the following places, where relevant:
        // QueryIter, QueryIterationCursor, QueryManyIter, QueryCombinationIter,QueryState::par_fold_init_unchecked_manual,
        // QueryState::par_many_fold_init_unchecked_manual, QueryState::par_many_unique_fold_init_unchecked_manual, QueryContiguousIter::next
        use arrayvec::ArrayVec;

        self.validate_not_stale(world.archetypes());
        {
            // A fixed-source term whose source doesn't match fails for every archetype.
            // SAFETY: The caller ensures `world` has the access of this state.
            let fetch = unsafe { D::init_fetch(world, &self.fetch_state, last_run, this_run) };
            // SAFETY: The caller ensures `world` has the access of this state.
            let filter = unsafe { F::init_fetch(world, &self.filter_state, last_run, this_run) };
            if D::matches_nothing(&fetch) || F::matches_nothing(&filter) {
                return;
            }
        }
        bevy_tasks::ComputeTaskPool::get().scope(|scope| {
            // SAFETY: We only access table data that has been registered in `self.component_access`.
            let tables = unsafe { &world.storages().tables };
            let archetypes = world.archetypes();
            let mut batch_queue = ArrayVec::new();
            let mut queue_entity_count = 0;

            // submit a list of storages which smaller than batch_size as single task
            let submit_batch_queue = |queue: &mut ArrayVec<StorageId, 128>| {
                if queue.is_empty() {
                    return;
                }
                let queue = core::mem::take(queue);
                let mut func = func.clone();
                let init_accum = init_accum.clone();
                scope.spawn(async move {
                    #[cfg(feature = "trace")]
                    let _span = self.par_iter_span.enter();
                    let mut iter = self
                        .query_unchecked_manual_with_ticks(world, last_run, this_run)
                        .into_iter();
                    let mut accum = init_accum();
                    for storage_id in queue {
                        accum = iter.fold_over_storage_range(accum, &mut func, storage_id, None);
                    }
                });
            };

            // submit single storage larger than batch_size
            let submit_single = |count, storage_id: StorageId| {
                for offset in (0..count).step_by(batch_size as usize) {
                    let mut func = func.clone();
                    let init_accum = init_accum.clone();
                    let len = batch_size.min(count - offset);
                    let batch = offset..offset + len;
                    scope.spawn(async move {
                        #[cfg(feature = "trace")]
                        let _span = self.par_iter_span.enter();
                        let accum = init_accum();
                        self.query_unchecked_manual_with_ticks(world, last_run, this_run)
                            .into_iter()
                            .fold_over_storage_range(accum, &mut func, storage_id, Some(batch));
                    });
                }
            };

            let storage_entity_count = |storage_id: StorageId| -> u32 {
                if self.is_dense {
                    tables[storage_id.table_id].entity_count()
                } else {
                    archetypes[storage_id.archetype_id].len()
                }
            };

            for storage_id in &self.matched_storage_ids {
                let count = storage_entity_count(*storage_id);

                // skip empty storage
                if count == 0 {
                    continue;
                }
                // immediately submit large storage
                if count >= batch_size {
                    submit_single(count, *storage_id);
                    continue;
                }
                // merge small storage
                batch_queue.push(*storage_id);
                queue_entity_count += count;

                // submit batch_queue
                if queue_entity_count >= batch_size || batch_queue.is_full() {
                    submit_batch_queue(&mut batch_queue);
                    queue_entity_count = 0;
                }
            }
            submit_batch_queue(&mut batch_queue);
        });
    }

    /// Runs `func` on each query result in parallel for the given [`EntitySet`],
    /// where the last change and the current change tick are given. This is faster than the
    /// equivalent `iter_many_unique()` method, but cannot be chained like a normal [`Iterator`].
    ///
    /// # Panics
    /// The [`ComputeTaskPool`] is not initialized. If using this from a query that is being
    /// initialized and run from the ECS scheduler, this should never panic.
    ///
    /// # Safety
    ///
    /// This does not check for mutable query correctness. To be safe, make sure mutable queries
    /// have unique access to the components they query.
    /// This does not validate that `world.id()` matches `self.world_id`. Calling this on a `world`
    /// with a mismatched [`WorldId`] is unsound.
    ///
    /// [`ComputeTaskPool`]: bevy_tasks::ComputeTaskPool
    #[cfg(all(not(target_family = "wasm"), feature = "multi_threaded"))]
    pub(crate) unsafe fn par_many_unique_fold_init_unchecked_manual<'w, 's, T, FN, INIT, E>(
        &'s self,
        init_accum: INIT,
        world: UnsafeWorldCell<'w>,
        entity_list: &UniqueEntityEquivalentSlice<E>,
        batch_size: u32,
        mut func: FN,
        last_run: Tick,
        this_run: Tick,
    ) where
        FN: Fn(T, Result<D::Item<'w, 's>, QueryEntityError>) -> T + Send + Sync + Clone,
        INIT: Fn() -> T + Sync + Send + Clone,
        E: EntityEquivalent + Sync,
        D: IterQueryData,
    {
        // NOTE: If you are changing query iteration code, remember to update the following places, where relevant:
        // QueryIter, QueryIterationCursor, QueryManyIter, QueryCombinationIter,QueryState::par_fold_init_unchecked_manual
        // QueryState::par_many_fold_init_unchecked_manual, QueryState::par_many_unique_fold_init_unchecked_manual, QueryContiguousIter::next

        bevy_tasks::ComputeTaskPool::get().scope(|scope| {
            let chunks = entity_list.chunks_exact(batch_size as usize);
            let remainder = chunks.remainder();

            for batch in chunks {
                let mut func = func.clone();
                let init_accum = init_accum.clone();
                scope.spawn(async move {
                    #[cfg(feature = "trace")]
                    let _span = self.par_iter_span.enter();
                    let accum = init_accum();
                    self.query_unchecked_manual_with_ticks(world, last_run, this_run)
                        .iter_many_unique_inner(batch)
                        .fold(accum, &mut func);
                });
            }

            #[cfg(feature = "trace")]
            let _span = self.par_iter_span.enter();
            let accum = init_accum();
            self.query_unchecked_manual_with_ticks(world, last_run, this_run)
                .iter_many_unique_inner(remainder)
                .fold(accum, &mut func);
        });
    }

    #[cfg(all(not(target_family = "wasm"), feature = "multi_threaded"))]
    pub(crate) unsafe fn contiguous_par_fold_init_unchecked_manual<'w, 's, T>(
        &'s self,
        init_accum: impl Fn() -> T + Send + Sync + Clone,
        world: UnsafeWorldCell<'w>,
        batch_size: u32,
        func: impl Fn(T, D::Contiguous<'w, 's>) -> T + Send + Sync + Clone,
        last_run: Tick,
        this_run: Tick,
    ) where
        D: ContiguousQueryData,
        F: ArchetypeFilter,
    {
        debug_assert!(self.is_dense);
        // The caller ensures a batch size of at least 1.
        debug_assert!(batch_size > 0);
        self.validate_not_stale(world.archetypes());

        // The maximum number of tables we can accumulate before we must flush
        // them into a batch.
        const MAX_TABLES_PER_BATCH: usize = 32;

        bevy_tasks::ComputeTaskPool::get().scope(|scope| {
            use core::ops::Range;

            use smallvec::SmallVec;

            // SAFETY: We only access table data that has been registered in
            // `self.component_access`.
            let tables = unsafe { &world.storages().tables };

            // Unlike ordinary parallel iteration, contiguous iteration uses a
            // unified queuing system that accumulates row *ranges* from
            // multiple tables, not tables as a whole. This allows individual
            // jobs to include any combination of entire tables and portions of
            // tables.
            let mut batch_queue: SmallVec<[(TableId, Range<u32>); 4]> = SmallVec::new();
            let mut queue_entity_count = 0;

            // Submits a full batch.
            let submit_batch_queue = |queue: SmallVec<[(TableId, Range<u32>); 4]>| {
                let (func, init_accum) = (func.clone(), init_accum.clone());
                scope.spawn(async move {
                    #[cfg(feature = "trace")]
                    let _span = self.par_iter_span.enter();
                    // SAFETY: Contiguous iteration can only process tables, so
                    // we must have a table here.
                    let tables = unsafe { &world.storages().tables };
                    let mut fetch = D::init_fetch(world, &self.fetch_state, last_run, this_run);
                    let mut accum = init_accum();
                    for (table_id, range) in queue {
                        let table = &tables[table_id];
                        D::set_table(&mut fetch, &self.fetch_state, table_id, table);
                        let item = D::fetch_contiguous(
                            &self.fetch_state,
                            &mut fetch,
                            table.entities(),
                            range,
                        );
                        accum = func(accum, item);
                    }
                });
            };

            // Go over all the tables.
            for storage_id in &self.matched_storage_ids {
                let table_id = storage_id.table_id;
                let row_count = tables[table_id].entity_count();

                // Accumulate rows until we either hit the `batch_size` or hit
                // the maximum number of tables.
                let mut row_start_offset = 0;
                while row_start_offset < row_count {
                    // If we hit the maximum number of tables, force a submit.
                    if batch_queue.len() == MAX_TABLES_PER_BATCH {
                        submit_batch_queue(core::mem::take(&mut batch_queue));
                        queue_entity_count = 0;
                    }

                    // Can the remaining rows fill the batch?
                    // Submit exact fits too, so the next table cannot add an empty range
                    // to a full batch.
                    if queue_entity_count + row_count - row_start_offset >= batch_size {
                        // Push enough rows to fill the batch.
                        let row_end_offset = row_start_offset + (batch_size - queue_entity_count);
                        batch_queue.push((table_id, row_start_offset..row_end_offset));
                        row_start_offset = row_end_offset;

                        // And submit it.
                        submit_batch_queue(core::mem::take(&mut batch_queue));
                        queue_entity_count = 0;
                    } else {
                        // We can fit the entire remainder of the table.
                        batch_queue.push((table_id, row_start_offset..row_count));
                        queue_entity_count += row_count - row_start_offset;
                        break;
                    }
                }
            }

            // If we have any rows left over, submit them now.
            if !batch_queue.is_empty() {
                submit_batch_queue(batch_queue);
            }
        });
    }
}

impl<D: ReadOnlyQueryData, F: QueryFilter> QueryState<D, F> {
    /// Runs `func` on each read-only query result in parallel for the given [`Entity`] list,
    /// where the last change and the current change tick are given. This is faster than the equivalent
    /// `iter_many()` method, but cannot be chained like a normal [`Iterator`].
    ///
    /// # Panics
    /// The [`ComputeTaskPool`] is not initialized. If using this from a query that is being
    /// initialized and run from the ECS scheduler, this should never panic.
    ///
    /// # Safety
    ///
    /// This does not check for mutable query correctness. To be safe, make sure mutable queries
    /// have unique access to the components they query.
    /// This does not validate that `world.id()` matches `self.world_id`. Calling this on a `world`
    /// with a mismatched [`WorldId`] is unsound.
    ///
    /// [`ComputeTaskPool`]: bevy_tasks::ComputeTaskPool
    #[cfg(all(not(target_family = "wasm"), feature = "multi_threaded"))]
    pub(crate) unsafe fn par_many_fold_init_unchecked_manual<'w, 's, T, FN, INIT, E>(
        &'s self,
        init_accum: INIT,
        world: UnsafeWorldCell<'w>,
        entity_list: &[E],
        batch_size: u32,
        mut func: FN,
        last_run: Tick,
        this_run: Tick,
    ) where
        FN: Fn(T, Result<D::Item<'w, 's>, QueryEntityError>) -> T + Send + Sync + Clone,
        INIT: Fn() -> T + Sync + Send + Clone,
        E: EntityEquivalent + Sync,
    {
        // NOTE: If you are changing query iteration code, remember to update the following places, where relevant:
        // QueryIter, QueryIterationCursor, QueryManyIter, QueryCombinationIter, QueryState::par_fold_init_unchecked_manual
        // QueryState::par_many_fold_init_unchecked_manual, QueryState::par_many_unique_fold_init_unchecked_manual, QueryContiguousIter::next

        bevy_tasks::ComputeTaskPool::get().scope(|scope| {
            let chunks = entity_list.chunks_exact(batch_size as usize);
            let remainder = chunks.remainder();

            for batch in chunks {
                let mut func = func.clone();
                let init_accum = init_accum.clone();
                scope.spawn(async move {
                    #[cfg(feature = "trace")]
                    let _span = self.par_iter_span.enter();
                    let accum = init_accum();
                    self.query_unchecked_manual_with_ticks(world, last_run, this_run)
                        .iter_many_inner(batch)
                        .fold(accum, &mut func);
                });
            }

            #[cfg(feature = "trace")]
            let _span = self.par_iter_span.enter();
            let accum = init_accum();
            self.query_unchecked_manual_with_ticks(world, last_run, this_run)
                .iter_many_inner(remainder)
                .fold(accum, &mut func);
        });
    }
}

impl<D: QueryData, F: QueryFilter> QueryState<D, F> {
    /// Returns a single immutable query result when there is exactly one entity matching
    /// the query.
    ///
    /// This can only be called for read-only queries,
    /// see [`single_mut`](Self::single_mut) for write-queries.
    ///
    /// If the number of query results is not exactly one, a [`QuerySingleError`] is returned
    /// instead.
    ///
    /// # Example
    ///
    /// Sometimes, you might want to handle the error in a specific way,
    /// generally by spawning the missing entity.
    ///
    /// ```rust
    /// use bevy_ecs::prelude::*;
    /// use bevy_ecs::query::QuerySingleError;
    ///
    /// #[derive(Component)]
    /// struct A(usize);
    ///
    /// fn my_system(query: Query<&A>, mut commands: Commands) {
    ///     match query.single() {
    ///         Ok(a) => (), // Do something with `a`
    ///         Err(err) => match err {
    ///             QuerySingleError::NoEntities(_) => {
    ///                 commands.spawn(A(0));
    ///             }
    ///             QuerySingleError::MultipleEntities(_) => panic!("Multiple entities found!"),
    ///         },
    ///     }
    /// }
    /// ```
    ///
    /// However in most cases, this error can simply be handled with a graceful early return.
    /// If this is an expected failure mode, you can do this using the `let else` pattern like so:
    /// ```rust
    /// use bevy_ecs::prelude::*;
    ///
    /// #[derive(Component)]
    /// struct A(usize);
    ///
    /// fn my_system(query: Query<&A>) {
    ///   let Ok(a) = query.single() else {
    ///     return;
    ///   };
    ///
    ///   // Do something with `a`
    /// }
    /// ```
    ///
    /// If this is unexpected though, you should probably use the `?` operator
    /// in combination with Bevy's error handling apparatus.
    ///
    /// ```rust
    /// use bevy_ecs::prelude::*;
    ///
    /// #[derive(Component)]
    /// struct A(usize);
    ///
    /// fn my_system(query: Query<&A>) -> Result {
    ///  let a = query.single()?;
    ///
    ///  // Do something with `a`
    ///  Ok(())
    /// }
    /// ```
    ///
    /// This allows you to globally control how errors are handled in your application,
    /// by setting up a custom error handler.
    /// See the [`bevy_ecs::error`] module docs for more information!
    /// Commonly, you might want to panic on an error during development, but log the error and continue
    /// execution in production.
    ///
    /// Simply unwrapping the [`Result`] also works, but should generally be reserved for tests.
    #[inline]
    pub fn single<'w>(
        &mut self,
        world: &'w World,
    ) -> Result<ROQueryItem<'w, '_, D>, QuerySingleError> {
        self.query(world).single_inner()
    }

    /// Returns a single mutable query result when there is exactly one entity matching
    /// the query.
    ///
    /// If the number of query results is not exactly one, a [`QuerySingleError`] is returned
    /// instead.
    ///
    /// # Examples
    ///
    /// Please see [`Query::single`] for advice on handling the error.
    #[inline]
    pub fn single_mut<'w>(
        &mut self,
        world: &'w mut World,
    ) -> Result<D::Item<'w, '_>, QuerySingleError>
    where
        D: IterQueryData,
    {
        self.query_mut(world).single_inner()
    }

    /// Returns a query result when there is exactly one entity matching the query.
    ///
    /// If the number of query results is not exactly one, a [`QuerySingleError`] is returned
    /// instead.
    ///
    /// # Safety
    ///
    /// This does not check for mutable query correctness. To be safe, make sure mutable queries
    /// have unique access to the components they query.
    #[inline]
    pub unsafe fn single_unchecked<'w>(
        &mut self,
        world: UnsafeWorldCell<'w>,
    ) -> Result<D::Item<'w, '_>, QuerySingleError>
    where
        D: IterQueryData,
    {
        // SAFETY: Upheld by caller
        unsafe { self.query_unchecked(world) }.single_inner()
    }

    /// Returns a query result when there is exactly one entity matching the query,
    /// where the last change and the current change tick are given.
    ///
    /// If the number of query results is not exactly one, a [`QuerySingleError`] is returned
    /// instead.
    ///
    /// # Safety
    ///
    /// This does not check for mutable query correctness. To be safe, make sure mutable queries
    /// have unique access to the components they query.
    /// This does not validate that `world.id()` matches `self.world_id`. Calling this on a `world`
    /// with a mismatched [`WorldId`] is unsound.
    #[inline]
    pub unsafe fn single_unchecked_manual<'w>(
        &self,
        world: UnsafeWorldCell<'w>,
        last_run: Tick,
        this_run: Tick,
    ) -> Result<D::Item<'w, '_>, QuerySingleError>
    where
        D: IterQueryData,
    {
        // SAFETY:
        // - The caller ensured we have the correct access to the world.
        // - The caller ensured that the world matches.
        unsafe { self.query_unchecked_manual_with_ticks(world, last_run, this_run) }.single_inner()
    }
}

impl<D: QueryData, F: QueryFilter> From<QueryBuilder<'_, D, F>> for QueryState<D, F> {
    fn from(mut value: QueryBuilder<D, F>) -> Self {
        QueryState::from_builder(&mut value)
    }
}

/// A [`QueryState`] whose exact [`QueryData`] type has been erased so that
/// it has the same type as its read-only version,
/// but that still preserves any original mutable query access.
///
/// This is primarily useful for manually implementing [`QueryData`] types that contain other queries,
/// and is used by [`NestedQuery`].
/// In most cases, it will be easier to delegate to [`NestedQuery`] than to use [`ErasedQueryState`] directly.
///
/// [`QueryData`] types have a requirement that their [`WorldQuery::State`] equal the `State`
/// for their [`QueryData::ReadOnly`] type.
/// This is used to allow efficient conversion to read-only queries, such as in [`Query::iter`].
/// Unfortunately, it prevents a mutable [`QueryState`] from being used directly inside of a [`WorldQuery::State`] type,
/// since `QueryState<D>` and `QueryState<D::ReadOnly>` are different types.
/// (And although they could be transmuted to each other,
/// any types or tuples containing them would be different types and could not be.)
///
/// Instead, types with nested mutable queries can use `type State = ErasedQueryState<D::ReadOnly, F>`.
/// That type will be the same for `D` and `D::ReadOnly`,
/// and it may be recovered as either `QueryState<D, F>` or `QueryState<D::ReadOnly, F>`.
///
/// [`ErasedQueryState`] is implemented by storing the state as a `QueryState<D::ReadOnly, F>`
/// that preserves any original mutable query access,
/// and then transmuting references back to `&QueryState<D, F>` or `&mut QueryState<D, F>` as needed.
///
/// [`NestedQuery`]: crate::query::NestedQuery
pub struct ErasedQueryState<R: ReadOnlyQueryData + 'static, F: QueryFilter = ()> {
    /// The original `QueryState<D, F>` for some `D: QueryData<ReadOnly = R>`,
    /// with the original [`QueryData`] type erased while preserving any original mutable query access.
    query_state: QueryState<R, F>,
    /// The `D: QueryData<ReadOnly = R>` type parameter originally passed to [`Self::new`].
    ///
    /// This is used to validate that the correct type is passed to [`Self::recover_query_data_type`]
    /// and [`Self::recover_query_data_type_mut`].
    #[cfg(debug_assertions)]
    original_query_data_type: TypeId,
}

impl<R: ReadOnlyQueryData + 'static, F: QueryFilter> ErasedQueryState<R, F> {
    /// Create an [`ErasedQueryState`] from a [`QueryState`],
    /// erasing the original [`QueryData`] type while preserving any original mutable query access.
    pub fn new<D: QueryData<ReadOnly = R> + 'static>(query_state: QueryState<D, F>) -> Self {
        Self {
            query_state: query_state.into_readonly(),
            #[cfg(debug_assertions)]
            original_query_data_type: TypeId::of::<D>(),
        }
    }

    /// Cast to a [`QueryState`] reference, recovering the original [`QueryData`] type
    /// or the read-only version of it.
    ///
    /// This must be called with either the original [`QueryData`] type supplied to [`Self::new`],
    /// or with the [`QueryData::ReadOnly`] of that type (which will equal `R`).
    ///
    /// Note that if this [`ErasedQueryState`] was created from a [`ReadOnlyQueryData`],
    /// then it is *not* sound to call this with a mutable [`QueryData`],
    /// since the resulting [`QueryState`] will not have performed conflict checks
    /// and will not include mutable component access.
    ///
    /// # Example
    ///
    /// ```
    /// # use bevy_ecs::prelude::*;
    /// # use bevy_ecs::query::ErasedQueryState;
    /// # #[derive(Component)]
    /// # struct C1;
    /// # #[derive(Component)]
    /// # struct C2;
    /// # let mut world = World::new();
    /// let query_state: QueryState<(&C1, &mut C2)> = world.query();
    /// let erased: ErasedQueryState<(&C1, &C2)> = ErasedQueryState::new(query_state);
    /// // SAFETY: `(&C1, &mut C2)` was the original `QueryData` type
    /// let recovered_mutable = unsafe { erased.recover_query_data_type::<(&C1, &mut C2)>() };
    /// // SAFETY: `(&C1, &C2)` is the read-only version of `(&C1, &mut C2)`,
    /// // and therefore equal to `R`
    /// let recovered_readonly = unsafe { erased.recover_query_data_type::<(&C1, &C2)>() };
    /// ```
    ///
    /// ```should_panic
    /// # use bevy_ecs::prelude::*;
    /// # use bevy_ecs::query::ErasedQueryState;
    /// # #[derive(Component)]
    /// # struct C1;
    /// # #[derive(Component)]
    /// # struct C2;
    /// # let mut world = World::new();
    /// # let query_state: QueryState<(&C1, &mut C2)> = world.query();
    /// # let erased: ErasedQueryState<(&C1, &C2)> = ErasedQueryState::new(query_state);
    /// // This compiles, but is unsound because it is not the original `QueryData` type,
    /// // so the `QueryState` does not have mutable access to `C1`.
    /// let invalid = unsafe { erased.recover_query_data_type::<(&mut C1, &mut C2)>() };
    /// ```
    ///
    /// # Safety
    ///
    /// Either `D` is read-only (and therefore equal to `R`),
    /// or `self` was created from a call to [`Self::new<D>`] with the *same* `D`.
    pub unsafe fn recover_query_data_type<D: QueryData<ReadOnly = R> + 'static>(
        &self,
    ) -> &QueryState<D, F> {
        #[cfg(debug_assertions)]
        if TypeId::of::<D>() != TypeId::of::<R>() {
            assert_eq!(TypeId::of::<D>(), self.original_query_data_type);
        }
        // SAFETY: Caller ensures this is either a no-op,
        // or that the contents were created as a valid `QueryState<D, F>`
        unsafe {
            ptr::from_ref(&self.query_state)
                .cast::<QueryState<D, F>>()
                .as_ref_unchecked()
        }
    }

    /// Cast to a mutable [`QueryState`] reference, recovering the original [`QueryData`] type
    /// or the read-only version of it.
    ///
    /// This must be called with either the original [`QueryData`] type supplied to [`Self::new`],
    /// or with the [`QueryData::ReadOnly`] of that type (which will equal `R`).
    ///
    /// Note that if this [`ErasedQueryState`] was created from a [`ReadOnlyQueryData`],
    /// then it is *not* sound to call this with a mutable [`QueryData`],
    /// since the resulting [`QueryState`] will not have performed conflict checks
    /// and will not include mutable component access.
    ///
    /// # Example
    ///
    /// ```
    /// # use bevy_ecs::prelude::*;
    /// # use bevy_ecs::query::ErasedQueryState;
    /// # #[derive(Component)]
    /// # struct C1;
    /// # #[derive(Component)]
    /// # struct C2;
    /// # let mut world = World::new();
    /// let query_state: QueryState<(&C1, &mut C2)> = world.query();
    /// let mut erased: ErasedQueryState<(&C1, &C2)> = ErasedQueryState::new(query_state);
    /// // SAFETY: `(&C1, &mut C2)` was the original `QueryData` type
    /// let recovered_mutable = unsafe { erased.recover_query_data_type_mut::<(&C1, &mut C2)>() };
    /// // SAFETY: `(&C1, &C2)` is the read-only version of `(&C1, &mut C2)`,
    /// // and therefore equal to `R`
    /// let recovered_readonly = unsafe { erased.recover_query_data_type_mut::<(&C1, &C2)>() };
    /// ```
    ///
    /// ```should_panic
    /// # use bevy_ecs::prelude::*;
    /// # use bevy_ecs::query::ErasedQueryState;
    /// # #[derive(Component)]
    /// # struct C1;
    /// # #[derive(Component)]
    /// # struct C2;
    /// # let mut world = World::new();
    /// # let query_state: QueryState<(&C1, &mut C2)> = world.query();
    /// # let mut erased: ErasedQueryState<(&C1, &C2)> = ErasedQueryState::new(query_state);
    /// // This compiles, but is unsound because it is not the original `QueryData` type,
    /// // so the `QueryState` does not have mutable access to `C1`.
    /// let invalid = unsafe { erased.recover_query_data_type_mut::<(&mut C1, &mut C2)>() };
    /// ```
    ///
    /// # Safety
    ///
    /// Either `D` is read-only (and therefore equal to `R`),
    /// or `self` was created from a call to [`Self::new<D>`] with the *same* `D`.
    pub unsafe fn recover_query_data_type_mut<D: QueryData<ReadOnly = R> + 'static>(
        &mut self,
    ) -> &mut QueryState<D, F> {
        #[cfg(debug_assertions)]
        if TypeId::of::<D>() != TypeId::of::<R>() {
            assert_eq!(TypeId::of::<D>(), self.original_query_data_type);
        }
        // SAFETY: Caller ensures this is either a no-op,
        // or that the contents were created as a valid `QueryState<D, F>`
        unsafe {
            ptr::from_mut(&mut self.query_state)
                .cast::<QueryState<D, F>>()
                .as_mut_unchecked()
        }
    }
}

#[cfg(test)]
mod tests {
    use super::QueryState;
    use crate::{
        archetype::ArchetypeId,
        component::{Component, ComponentId, WILDCARD},
        entity_disabling::DefaultQueryFilters,
        prelude::*,
        query::{Matched, QueryData, QueryFilter},
        system::{QueryLens, RunSystemOnce},
        world::{EntityRef, FilteredEntityMut, FilteredEntityRef},
    };

    #[test]
    #[should_panic]
    fn right_world_get() {
        let mut world_1 = World::new();
        let world_2 = World::new();

        let mut query_state = world_1.query::<Entity>();
        let _panics = query_state.get(&world_2, Entity::from_raw_u32(0).unwrap());
    }

    #[test]
    #[should_panic]
    fn right_world_get_many() {
        let mut world_1 = World::new();
        let world_2 = World::new();

        let mut query_state = world_1.query::<Entity>();
        let _panics = query_state.get_many(&world_2, []);
    }

    #[test]
    #[should_panic]
    fn right_world_get_many_mut() {
        let mut world_1 = World::new();
        let mut world_2 = World::new();

        let mut query_state = world_1.query::<Entity>();
        let _panics = query_state.get_many_mut(&mut world_2, []);
    }

    #[derive(Component, PartialEq, Debug)]
    struct A(usize);

    #[derive(Component, PartialEq, Debug)]
    struct B(usize);

    #[derive(Component, PartialEq, Debug)]
    struct C(usize);

    #[derive(Component)]
    struct D;

    #[test]
    fn can_transmute_to_more_general() {
        let mut world = World::new();
        world.spawn((A(1), B(0)));

        let query_state = world.query::<(&A, &B)>();
        let mut new_query_state = query_state.transmute::<&A>(&world);
        assert_eq!(new_query_state.iter(&world).len(), 1);
        let a = new_query_state.single(&world).unwrap();

        assert_eq!(a.0, 1);
    }

    #[test]
    fn cannot_get_data_not_in_original_query() {
        let mut world = World::new();
        world.spawn((A(0), B(0)));
        world.spawn((A(1), B(0), C(0)));

        let query_state = world.query_filtered::<(&A, &B), Without<C>>();
        let mut new_query_state = query_state.transmute::<&A>(&world);
        // even though we change the query to not have Without<C>, we do not get the component with C.
        let a = new_query_state.single(&world).unwrap();

        assert_eq!(a.0, 0);
    }

    #[test]
    fn can_transmute_empty_tuple() {
        let mut world = World::new();
        world.register_component::<A>();
        let entity = world.spawn(A(10)).id();

        let q = world.query_filtered::<(), With<A>>();
        let mut q = q.transmute::<Entity>(&world);
        assert_eq!(q.single(&world).unwrap(), entity);
    }

    #[test]
    fn can_transmute_immut_fetch() {
        let mut world = World::new();
        world.spawn(A(10));

        let q = world.query::<&A>();
        let mut new_q = q.transmute::<Ref<A>>(&world);
        assert!(new_q.single(&world).unwrap().is_added());

        let q = world.query::<Ref<A>>();
        let _ = q.transmute::<&A>(&world);
    }

    #[test]
    fn can_transmute_mut_fetch() {
        let mut world = World::new();
        world.spawn(A(0));

        let q = world.query::<&mut A>();
        let _ = q.transmute::<Ref<A>>(&world);
        let _ = q.transmute::<&A>(&world);
    }

    #[test]
    fn can_transmute_entity_mut() {
        let mut world = World::new();
        world.spawn(A(0));

        let q: QueryState<EntityMut<'_>> = world.query::<EntityMut>();
        let _ = q.transmute::<EntityRef>(&world);
    }

    #[test]
    fn can_generalize_with_option() {
        let mut world = World::new();
        world.spawn((A(0), B(0)));

        let query_state = world.query::<(Option<&A>, &B)>();
        let _ = query_state.transmute::<Option<&A>>(&world);
        let _ = query_state.transmute::<&B>(&world);
    }

    #[test]
    #[should_panic]
    fn cannot_transmute_to_include_data_not_in_original_query() {
        let mut world = World::new();
        world.register_component::<A>();
        world.register_component::<B>();
        world.spawn(A(0));

        let query_state = world.query::<&A>();
        let mut _new_query_state = query_state.transmute::<(&A, &B)>(&world);
    }

    #[test]
    #[should_panic]
    fn cannot_transmute_immut_to_mut() {
        let mut world = World::new();
        world.spawn(A(0));

        let query_state = world.query::<&A>();
        let mut _new_query_state = query_state.transmute::<&mut A>(&world);
    }

    #[test]
    #[should_panic]
    fn cannot_transmute_option_to_immut() {
        let mut world = World::new();
        world.spawn(C(0));

        let query_state = world.query::<Option<&A>>();
        let mut new_query_state = query_state.transmute::<&A>(&world);
        let x = new_query_state.single(&world).unwrap();
        assert_eq!(x.0, 1234);
    }

    #[test]
    #[should_panic]
    fn cannot_transmute_entity_ref() {
        let mut world = World::new();
        world.register_component::<A>();

        let q = world.query::<EntityRef>();
        let _ = q.transmute::<&A>(&world);
    }

    #[test]
    fn can_transmute_filtered_entity() {
        let mut world = World::new();
        let entity = world.spawn((A(0), B(1))).id();
        let query = QueryState::<(Entity, &A, &B)>::new(&mut world)
            .transmute::<(Entity, FilteredEntityRef)>(&world);

        let mut query = query;
        // Our result is completely untyped
        let (_entity, entity_ref) = query.single(&world).unwrap();

        assert_eq!(entity, entity_ref.id());
        assert_eq!(0, entity_ref.get::<A>().unwrap().0);
        assert_eq!(1, entity_ref.get::<B>().unwrap().0);
    }

    #[test]
    fn can_transmute_added() {
        let mut world = World::new();
        let entity_a = world.spawn(A(0)).id();

        let mut query = QueryState::<(Entity, &A, Has<B>)>::new(&mut world)
            .transmute_filtered::<(Entity, Has<B>), Added<A>>(&world);

        assert_eq!((entity_a, false), query.single(&world).unwrap());

        world.clear_trackers();

        let entity_b = world.spawn((A(0), B(0))).id();
        assert_eq!((entity_b, true), query.single(&world).unwrap());

        world.clear_trackers();

        assert!(query.single(&world).is_err());
    }

    #[test]
    fn can_transmute_changed() {
        let mut world = World::new();
        let entity_a = world.spawn(A(0)).id();

        let mut detection_query = QueryState::<(Entity, &A)>::new(&mut world)
            .transmute_filtered::<Entity, Changed<A>>(&world);

        let mut change_query = QueryState::<&mut A>::new(&mut world);
        assert_eq!(entity_a, detection_query.single(&world).unwrap());

        world.clear_trackers();

        assert!(detection_query.single(&world).is_err());

        change_query.single_mut(&mut world).unwrap().0 = 1;

        assert_eq!(entity_a, detection_query.single(&world).unwrap());
    }

    #[test]
    #[should_panic]
    fn cannot_transmute_changed_without_access() {
        let mut world = World::new();
        world.register_component::<A>();
        world.register_component::<B>();
        let query = QueryState::<&A>::new(&mut world);
        let _new_query = query.transmute_filtered::<Entity, Changed<B>>(&world);
    }

    #[test]
    #[should_panic]
    fn cannot_transmute_mutable_after_readonly() {
        let mut world = World::new();
        // Calling this method would mean we had aliasing queries.
        fn bad(_: Query<&mut A>, _: Query<&A>) {}
        world
            .run_system_once(|query: Query<&mut A>| {
                let mut readonly = query.as_readonly();
                let mut lens: QueryLens<&mut A> = readonly.transmute_lens();
                bad(lens.query(), query.as_readonly());
            })
            .unwrap();
    }

    // Regression test for #14629
    #[test]
    #[should_panic]
    fn transmute_with_different_world() {
        let mut world = World::new();
        world.spawn((A(1), B(2)));

        let mut world2 = World::new();
        world2.register_component::<B>();

        world.query::<(&A, &B)>().transmute::<&B>(&world2);
    }

    /// Regression test for issue #14528
    #[test]
    fn transmute_from_sparse_to_dense() {
        #[derive(Component)]
        struct Dense;

        #[derive(Component)]
        #[component(storage = "SparseSet")]
        struct Sparse;

        let mut world = World::new();

        world.spawn(Dense);
        world.spawn((Dense, Sparse));

        let mut query = world
            .query_filtered::<&Dense, With<Sparse>>()
            .transmute::<&Dense>(&world);

        let matched = query.iter(&world).count();
        assert_eq!(matched, 1);
    }
    #[test]
    fn transmute_from_dense_to_sparse() {
        #[derive(Component)]
        struct Dense;

        #[derive(Component)]
        #[component(storage = "SparseSet")]
        struct Sparse;

        let mut world = World::new();

        world.spawn(Dense);
        world.spawn((Dense, Sparse));

        let mut query = world
            .query::<&Dense>()
            .transmute_filtered::<&Dense, With<Sparse>>(&world);

        // Note: `transmute_filtered` is supposed to keep the same matched tables/archetypes,
        // so it doesn't actually filter out those entities without `Sparse` and the iteration
        // remains dense.
        let matched = query.iter(&world).count();
        assert_eq!(matched, 2);
    }

    #[test]
    fn transmute_to_or_filter() {
        let mut world = World::new();
        world.spawn(D);
        world.spawn((A(0), D));

        let mut query = world
            .query::<(&D, Option<&A>)>()
            .transmute_filtered::<Entity, Or<(With<A>,)>>(&world);
        let iter = query.iter(&world);
        let len = iter.len();
        let count = iter.count();
        // `transmute_filtered` keeps the same matched tables, so it should match both entities
        // More importantly, `count()` and `len()` should return the same result!
        assert_eq!(len, 2);
        assert_eq!(count, len);

        let mut query = world
            .query::<(&D, Option<&A>)>()
            .transmute_filtered::<Entity, Or<(Changed<A>,)>>(&world);
        let iter = query.iter(&world);
        let count = iter.count();
        // The behavior of a non-archetypal filter like `Changed` should be the same as an archetypal one like `With`.
        assert_eq!(count, 2);
    }

    #[test]
    fn dense_query_over_option_is_buggy() {
        #[derive(Component)]
        #[component(storage = "SparseSet")]
        struct Sparse;

        let mut world = World::new();
        world.spawn(Sparse);

        let mut query =
            QueryState::<EntityRef>::new(&mut world).transmute::<Option<&Sparse>>(&world);
        // EntityRef always performs dense iteration
        // But `Option<&Sparse>` will incorrectly report a component as never being present when doing dense iteration
        // See https://github.com/bevyengine/bevy/issues/16397
        assert!(query.is_dense);
        let matched = query.iter(&world).filter(Option::is_some).count();
        assert_eq!(matched, 0);

        let mut query = QueryState::<EntityRef>::new(&mut world).transmute::<Has<Sparse>>(&world);
        // EntityRef always performs dense iteration
        // But `Has<Sparse>` will incorrectly report a component as never being present when doing dense iteration
        // See https://github.com/bevyengine/bevy/issues/16397
        assert!(query.is_dense);
        let matched = query.iter(&world).filter(|&has| has).count();
        assert_eq!(matched, 0);
    }

    #[test]
    fn join() {
        let mut world = World::new();
        world.spawn(A(0));
        world.spawn(B(1));
        let entity_ab = world.spawn((A(2), B(3))).id();
        world.spawn((A(4), B(5), C(6)));

        let query_1 = QueryState::<&A, Without<C>>::new(&mut world);
        let query_2 = QueryState::<&B, Without<C>>::new(&mut world);
        let mut new_query: QueryState<Entity, ()> = query_1.join_filtered(&world, &query_2);

        assert_eq!(new_query.single(&world).unwrap(), entity_ab);
    }

    #[test]
    fn join_with_get() {
        let mut world = World::new();
        world.spawn(A(0));
        world.spawn(B(1));
        let entity_ab = world.spawn((A(2), B(3))).id();
        let entity_abc = world.spawn((A(4), B(5), C(6))).id();

        let query_1 = QueryState::<&A>::new(&mut world);
        let query_2 = QueryState::<&B, Without<C>>::new(&mut world);
        let mut new_query: QueryState<Entity, ()> = query_1.join_filtered(&world, &query_2);

        assert!(new_query.get(&world, entity_ab).is_ok());
        // should not be able to get entity with c.
        assert!(new_query.get(&world, entity_abc).is_err());
    }

    #[test]
    #[should_panic]
    fn cannot_join_wrong_fetch() {
        let mut world = World::new();
        world.register_component::<C>();
        let query_1 = QueryState::<&A>::new(&mut world);
        let query_2 = QueryState::<&B>::new(&mut world);
        let _query: QueryState<&C> = query_1.join(&world, &query_2);
    }

    #[test]
    #[should_panic]
    fn cannot_join_wrong_filter() {
        let mut world = World::new();
        let query_1 = QueryState::<&A, Without<C>>::new(&mut world);
        let query_2 = QueryState::<&B, Without<C>>::new(&mut world);
        let _: QueryState<Entity, Changed<C>> = query_1.join_filtered(&world, &query_2);
    }

    #[test]
    #[should_panic]
    fn cannot_join_mutable_after_readonly() {
        let mut world = World::new();
        // Calling this method would mean we had aliasing queries.
        fn bad(_: Query<(&mut A, &mut B)>, _: Query<&A>) {}
        world
            .run_system_once(|query_a: Query<&mut A>, mut query_b: Query<&mut B>| {
                let mut readonly = query_a.as_readonly();
                let mut lens: QueryLens<(&mut A, &mut B)> = readonly.join(&mut query_b);
                bad(lens.query(), query_a.as_readonly());
            })
            .unwrap();
    }

    #[test]
    fn join_to_filtered_entity_mut() {
        let mut world = World::new();
        world.spawn((A(2), B(3)));

        let query_1 = QueryState::<&mut A>::new(&mut world);
        let query_2 = QueryState::<&mut B>::new(&mut world);
        let mut new_query: QueryState<(Entity, FilteredEntityMut)> = query_1.join(&world, &query_2);

        let (_entity, mut entity_mut) = new_query.single_mut(&mut world).unwrap();
        assert!(entity_mut.get_mut::<A>().is_some());
        assert!(entity_mut.get_mut::<B>().is_some());
    }

    #[test]
    fn query_respects_default_filters() {
        let mut world = World::new();
        world.spawn((A(0), B(0), D));
        world.spawn((B(0), C(0), D));
        world.spawn((C(0), D));

        world.register_disabling_component::<C>();

        // Without<C> only matches the first entity
        let mut query = QueryState::<&D>::new(&mut world);
        assert_eq!(1, query.iter(&world).count());

        // With<C> matches the last two entities
        let mut query = QueryState::<&D, With<C>>::new(&mut world);
        assert_eq!(2, query.iter(&world).count());

        // Has should bypass the filter entirely
        let mut query = QueryState::<(&D, Has<C>)>::new(&mut world);
        assert_eq!(3, query.iter(&world).count());

        // Allow should bypass the filter entirely
        let mut query = QueryState::<&D, Allow<C>>::new(&mut world);
        assert_eq!(3, query.iter(&world).count());

        // Other filters should still be respected
        let mut query = QueryState::<(&D, Has<C>), Without<B>>::new(&mut world);
        assert_eq!(1, query.iter(&world).count());
    }

    #[derive(Component)]
    struct Table;

    #[derive(Component)]
    #[component(storage = "SparseSet")]
    struct Sparse;

    #[derive(Component)]
    struct Dummy;

    #[test]
    fn query_default_filters_updates_is_dense() {
        let mut world = World::new();
        world.spawn((Dummy, Table, Sparse));
        world.spawn((Dummy, Table));
        world.spawn((Dummy, Sparse));

        let mut query = QueryState::<&Dummy>::new(&mut world);
        // There are no sparse components involved thus the query is dense
        assert!(query.is_dense);
        assert_eq!(3, query.query(&world).count());

        world.register_disabling_component::<Sparse>();

        let mut query = QueryState::<&Dummy>::new(&mut world);
        // The query doesn't ask for sparse components, but the default filters adds
        // a sparse component thus it is NOT dense
        assert!(!query.is_dense);
        assert_eq!(1, query.query(&world).count());

        let mut df = DefaultQueryFilters::from_world(&mut world);
        df.register_disabling_component(world.register_component::<Table>());
        world.insert_resource(df);

        let mut query = QueryState::<&Dummy>::new(&mut world);
        // If the filter is instead a table components, the query can still be dense
        assert!(query.is_dense);
        assert_eq!(1, query.query(&world).count());

        let mut query = QueryState::<&Sparse>::new(&mut world);
        // But only if the original query was dense
        assert!(!query.is_dense);
        assert_eq!(1, query.query(&world).count());
    }

    #[test]
    fn updated_query_matches_like_a_new_one() {
        let mut world = World::new();
        world.spawn((A(0), B(0)));
        let mut query = world.query::<(Entity, &A)>();
        // New archetypes with `A`, in an order unrelated to their components, and one without.
        world.spawn((A(1), C(0)));
        world.spawn(B(1));
        world.spawn(A(2));
        world.spawn((A(3), B(2), C(1)));
        query.update_archetypes(&world);

        let mut new_query = world.query::<(Entity, &A)>();
        assert_eq!(query.matched_archetypes, new_query.matched_archetypes);
        assert_eq!(
            query.iter(&world).collect::<alloc::vec::Vec<_>>(),
            new_query.iter(&world).collect::<alloc::vec::Vec<_>>()
        );
    }

    #[test]
    fn query_for_a_component_no_archetype_has_matches_nothing() {
        let mut world = World::new();
        world.register_component::<D>();
        world.spawn(A(0));
        let mut query = world.query_filtered::<&A, With<D>>();
        world.spawn((A(1), B(0)));
        query.update_archetypes(&world);
        assert!(query.matched_archetypes.is_clear());

        world.spawn((A(2), D));
        assert_eq!(query.iter(&world).count(), 1);
    }

    #[test]
    fn wildcard_queries_match_new_archetypes() {
        let mut world = World::new();
        let rel = world.register_component::<D>();
        let t = world.spawn_empty().id();
        world.spawn(A(0)).insert_pair(t, D);
        let any_target = world.components().relationship_wildcard(rel).unwrap();
        let mut with_any_target = QueryBuilder::<Entity>::new(&mut world)
            .with_id(any_target)
            .build();
        let mut with_any = QueryBuilder::<Entity>::new(&mut world)
            .with_id(WILDCARD)
            .build();
        assert_eq!(with_any_target.iter(&world).count(), 1);
        let before = with_any.iter(&world).count();

        let t2 = world.spawn_empty().id();
        world.spawn(B(0)).insert_pair(t2, D);
        world.spawn(C(0));
        assert_eq!(with_any_target.iter(&world).count(), 2);
        assert_eq!(with_any.iter(&world).count(), before + 2);
    }

    /// The matched archetypes of `query`, in id order, each with its rows of match ids.
    fn matched<D: QueryData, F: QueryFilter>(
        query: &QueryState<D, F>,
    ) -> alloc::vec::Vec<(ArchetypeId, alloc::vec::Vec<alloc::vec::Vec<ComponentId>>)> {
        query
            .matched_archetypes()
            .map(|archetype| {
                let rows = query
                    .matches
                    .rows(archetype)
                    .map(|row| query.matches.row(row).iter().map(|id| id.id).collect())
                    .collect();
                (archetype, rows)
            })
            .collect()
    }

    fn sorted<T: Ord>(mut items: alloc::vec::Vec<T>) -> alloc::vec::Vec<T> {
        items.sort();
        items
    }

    #[test]
    fn a_reused_slot_is_matched_as_a_new_archetype() {
        let mut world = World::new();
        let mut with_a = world.query::<(Entity, &A)>();
        let mut any = QueryBuilder::<(Entity, Matched)>::new(&mut world)
            .match_id(WILDCARD)
            .build();
        let t = world.spawn_empty().id();
        let e = world.spawn(A(0)).insert_pair(t, D).id();
        let slot = world.entity(e).archetype().id();
        let d_t = world.pair_id::<D>(t);
        let a = world.register_component::<A>();
        assert_eq!(with_a.iter(&world).count(), 1);
        assert_eq!(
            sorted(any.iter_matches(&world).map(|(_, m)| m[0].id).collect()),
            sorted(alloc::vec![a, d_t])
        );

        world.despawn(t);
        let b = world.spawn(B(0)).id();
        assert_eq!(world.entity(b).archetype().id(), slot);

        with_a.update_archetypes(&world);
        assert!(!with_a.matched_archetypes.contains(slot.index()));
        assert_eq!(
            with_a
                .iter(&world)
                .map(|(e, _)| e)
                .collect::<alloc::vec::Vec<_>>(),
            alloc::vec![e]
        );
        any.update_archetypes(&world);
        let b_id = world.register_component::<B>();
        let rows = any.matches.rows(slot);
        assert_eq!(rows.len(), 1);
        assert_eq!(any.matches.row(rows.start)[0].id, b_id);
        assert_eq!(
            sorted(
                any.iter_matches(&world)
                    .map(|(e, m)| (e, m[0].id))
                    .collect()
            ),
            sorted(alloc::vec![(e, a), (b, b_id)])
        );
    }

    #[test]
    fn a_dense_query_drops_a_reused_table() {
        let mut world = World::new();
        let mut with_a = world.query::<(Entity, &A)>();
        let mut with_b = world.query::<(Entity, &B)>();
        assert!(with_a.is_dense && with_b.is_dense);
        let t = world.spawn_empty().id();
        let e = world.spawn(A(0)).insert_pair(t, D).id();
        let table = world.entity(e).archetype().table_id();
        assert_eq!(with_a.iter(&world).count(), 1);
        assert!(with_a.matched_tables.contains(table.as_usize()));

        world.despawn(t);
        let b = world.spawn((B(0), C(0))).id();
        assert_eq!(world.entity(b).archetype().table_id(), table);

        assert_eq!(
            with_a
                .iter(&world)
                .map(|(e, _)| e)
                .collect::<alloc::vec::Vec<_>>(),
            alloc::vec![e]
        );
        assert!(!with_a.matched_tables.contains(table.as_usize()));
        assert_eq!(
            with_b
                .iter(&world)
                .map(|(e, _)| e)
                .collect::<alloc::vec::Vec<_>>(),
            alloc::vec![b]
        );
        assert!(with_b.matched_tables.contains(table.as_usize()));
    }

    #[test]
    fn old_and_new_queries_agree_after_archetype_churn() {
        let mut world = World::new();
        let d = world.register_component::<D>();
        let mut everything = world.query::<Entity>();
        let mut with_a = world.query::<(Entity, &A)>();
        let mut with_b = world.query_filtered::<Entity, (With<B>, Without<C>)>();
        let mut any_d = QueryBuilder::<(Entity, Matched)>::new(&mut world)
            .match_pair(d, WILDCARD.entity())
            .build();
        let mut targets: alloc::vec::Vec<Entity> = alloc::vec::Vec::new();
        let mut state: u64 = 0x2545_f491_4f6c_dd1d;
        let mut next = move |n: u64| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state % n
        };
        for _ in 0..300 {
            match next(4) {
                0 | 1 => {
                    let mut entity = world.spawn_empty();
                    if next(2) == 0 {
                        entity.insert(A(0));
                    }
                    if next(2) == 0 {
                        entity.insert(B(0));
                    }
                    if next(3) == 0 {
                        entity.insert(C(0));
                    }
                    let entity = entity.id();
                    for _ in 0..next(3) {
                        if targets.is_empty() {
                            break;
                        }
                        let target = targets[next(targets.len() as u64) as usize];
                        world.entity_mut(entity).insert_pair(target, D);
                    }
                }
                2 => targets.push(world.spawn_empty().id()),
                _ => {
                    if !targets.is_empty() {
                        let target = targets.swap_remove(next(targets.len() as u64) as usize);
                        world.despawn(target);
                    }
                }
            }
            if next(5) == 0 {
                everything.update_archetypes(&world);
                with_a.update_archetypes(&world);
                with_b.update_archetypes(&world);
                any_d.update_archetypes(&world);
            }
        }
        everything.update_archetypes(&world);
        with_a.update_archetypes(&world);
        with_b.update_archetypes(&world);
        any_d.update_archetypes(&world);

        assert_eq!(matched(&everything), matched(&world.query::<Entity>()));
        assert_eq!(matched(&with_a), matched(&world.query::<(Entity, &A)>()));
        let fresh_b = world.query_filtered::<Entity, (With<B>, Without<C>)>();
        assert_eq!(matched(&with_b), matched(&fresh_b));
        let mut fresh_d = QueryBuilder::<(Entity, Matched)>::new(&mut world)
            .match_pair(d, WILDCARD.entity())
            .build();
        assert_eq!(matched(&any_d), matched(&fresh_d));
        assert_eq!(
            sorted(with_a.iter(&world).map(|(e, _)| e).collect()),
            sorted(
                world
                    .query::<(Entity, &A)>()
                    .iter(&world)
                    .map(|(e, _)| e)
                    .collect()
            )
        );
        assert_eq!(
            sorted(
                any_d
                    .iter_matches(&world)
                    .map(|(e, m)| (e, m[0].id))
                    .collect()
            ),
            sorted(
                fresh_d
                    .iter_matches(&world)
                    .map(|(e, m)| (e, m[0].id))
                    .collect()
            )
        );
    }

    #[test]
    #[should_panic(expected = "without being updated after archetypes were freed")]
    fn a_stale_state_panics_after_a_free() {
        let mut world = World::new();
        let t = world.spawn_empty().id();
        world.spawn(A(0)).insert_pair(t, D);
        let mut query = world.query::<&A>();
        query.update_archetypes(&world);
        world.despawn(t);
        let _ = query.query_manual(&world);
    }

    #[test]
    fn a_state_is_not_stale_after_creations_or_an_update() {
        let mut world = World::new();
        let t = world.spawn_empty().id();
        world.spawn(A(0)).insert_pair(t, D);
        let mut query = world.query::<&A>();
        query.update_archetypes(&world);
        world.spawn((A(1), B(0)));
        // A state that missed new archetypes only misses their entities.
        assert_eq!(query.iter_manual(&world).count(), 1);
        world.despawn(t);
        query.update_archetypes(&world);
        assert_eq!(query.iter_manual(&world).count(), 2);
    }

    #[test]
    #[should_panic(expected = "without being updated after archetypes were freed")]
    fn joining_a_stale_state_panics() {
        let mut world = World::new();
        let t = world.spawn_empty().id();
        world.spawn((A(0), B(0))).insert_pair(t, D);
        let mut a = world.query::<&A>();
        let mut b = world.query::<&B>();
        a.update_archetypes(&world);
        b.update_archetypes(&world);
        world.despawn(t);
        a.update_archetypes(&world);
        let _ = a.join::<_, Entity>(&world, &b);
    }

    #[test]
    fn a_pruned_wildcard_query_drops_every_row_of_an_archetype() {
        let mut world = World::new();
        let d = world.register_component::<D>();
        let mut query = QueryBuilder::<(Entity, Matched)>::new(&mut world)
            .match_pair(d, WILDCARD.entity())
            .build();
        let [apples, pears] = [(); 2].map(|()| world.spawn_empty().id());
        let e = world
            .spawn_empty()
            .insert_pair(apples, D)
            .insert_pair(pears, D)
            .id();
        let old = world.entity(e).archetype().id();
        assert_eq!(query.iter_matches(&world).count(), 2);
        assert_eq!(query.matches.rows(old).len(), 2);

        world.despawn(apples);
        query.update_archetypes(&world);

        assert_eq!(query.matches.rows(old).len(), 0);
        let d_pears = world.pair_id::<D>(pears);
        assert_eq!(
            query
                .iter_matches(&world)
                .map(|(e, m)| (e, m[0].id))
                .collect::<alloc::vec::Vec<_>>(),
            alloc::vec![(e, d_pears)]
        );
    }

    #[test]
    fn archetype_churn_keeps_memory_bounded() {
        let mut world = World::new();
        let mut with_a = world.query::<&A>();
        let mut everything = world.query::<Entity>();
        let mut round = |world: &mut World| {
            let parent = world.spawn_empty().id();
            world.spawn(A(0)).insert_pair(parent, D);
            world.despawn(parent);
            with_a.update_archetypes(world);
            everything.update_archetypes(world);
            (
                world.archetypes().len(),
                world.archetypes().archetypes.len(),
                world.storages().tables.len(),
                with_a.matched_archetypes.len(),
                with_a.matched_tables.len(),
                everything.matched_archetypes.len(),
                with_a.matched_storage_ids.len(),
            )
        };
        let first = round(&mut world);
        for _ in 0..10_000 {
            assert_eq!(round(&mut world), first);
        }
        assert_eq!(world.query::<&A>().iter(&world).count(), 10_001);
    }
}
