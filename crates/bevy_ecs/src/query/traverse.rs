//! Query terms that read from an ancestor of the entity being iterated: [`Up`] and [`SelfUp`].

use crate::{
    archetype::{Archetype, ArchetypeGeneration, ArchetypeId, Archetypes, TraversalGenerations},
    change_detection::Tick,
    component::{Component, ComponentId, Components, DeleteLock, StorageType},
    entity::{Entities, Entity, EntityHashMap},
    hierarchy::ChildOf,
    query::{
        access_iter::{EcsAccessLevel, EcsAccessType},
        source::nested_term_access,
        FilteredAccess, FilteredAccessSet, IterQueryData, Pair, PairsState, QueryData, QueryFilter,
        ReadFetch, ReadOnlyQueryData, ReleaseStateQueryData, SingleEntityQueryData, SourceFetch,
        Sourced, WorldQuery,
    },
    relationship::Relationship,
    storage::{Table, TableId, TableRow},
    world::{
        unsafe_world_cell::{UnsafeEntityCell, UnsafeWorldCell},
        World,
    },
};
use alloc::{vec, vec::Vec};
use bevy_utils::prelude::DebugName;
use core::{iter, marker::PhantomData};

/// Runs the query data or filter `D` on the nearest ancestor of the iterated entity that
/// matches it, found by following the relationship `R` upward.
///
/// `R` is a [`Relationship`] component, [`ChildOf`] by default, or [`Pair<R>`] for a pair
/// relationship with [`Traversable`].
///
/// As query data, `D` is any [`SingleEntityQueryData`], and the item is a [`Sourced`] holding
/// `D`'s item. As a filter, `D` is any [`QueryFilter`].
///
/// [`Up<D, R>`] follows the relationship `R` upward from the iterated entity, and runs the query
/// data or filter `D` on the first entity it reaches whose archetype matches `D`: its *source*.
/// The item is a [`Sourced`], which derefs to `D`'s item and tells which ancestor it came from:
///
/// ```
/// # use bevy_ecs::{prelude::*, query::Up};
/// #[derive(Component)]
/// struct Position(f32);
///
/// let mut world = World::new();
/// let root = world.spawn(Position(1.0)).id();
/// let mid = world.spawn(ChildOf(root)).id(); // no `Position`
/// let leaf = world.spawn((Position(3.0), ChildOf(mid))).id();
///
/// let mut query = world.query::<(Entity, &Position, Up<&Position>)>();
/// let (entity, _, parent_position) = query.single(&world).unwrap();
/// assert_eq!(entity, leaf);
/// assert_eq!(parent_position.0, 1.0);
/// assert_eq!(parent_position.source(), root);
/// ```
///
/// `Up` is strict: an entity without the relationship, or whose ancestors all lack `D`, is not
/// yielded. `Option<Up<D>>` yields `None` for the field instead. [`SelfUp<D, R>`] reads `D` on
/// the iterated entity itself if it has it, and otherwise on the nearest ancestor that does,
/// which suits values that cascade down a hierarchy, such as styles.
///
/// As a filter, `Up<F>` keeps the entities whose nearest ancestor matching `F`'s archetype passes
/// `F`: `Up<With<Hidden>>` keeps entities with an ancestor that has `Hidden`, and
/// `Up<Changed<T>>` those whose nearest ancestor with `T` changed it.
///
/// # Two kinds of relationship
///
/// - A [`Relationship`] component such as [`ChildOf`], the default. The parent is stored per
///   entity, so children of different parents share archetypes, and the walk runs for every
///   entity, in `O(depth)`. Consecutive entities with the same parent share one walk.
/// - [`Pair<R>`], for a pair relationship `R` with [`Traversable`]. Pairs are part of the
///   archetype, so the source is the same for every entity of a table. It is resolved once per
///   table and cached in the query state, and tables without a source are left out of the
///   query's matched tables. Every table is resolved again, and the query's matched tables
///   rebuilt, only after an entity that is the target of a pair of a traversable relationship
///   gains or loses a pair of `R` or a component that `D` matches on, or a target of a pair of
///   `R` is despawned (see [`Archetypes::traversal_generations`]). When tables are freed, only
///   their slots are resolved again.
///
/// ```
/// # use bevy_ecs::{component::{PairIsTag, Traversable}, prelude::*, query::{Pair, Up}};
/// # #[derive(Component)]
/// # struct Position(f32);
/// #[derive(Component)]
/// struct Under;
///
/// let mut world = World::new();
/// let under = world.register_component::<Under>();
/// world.entity_mut(under.entity()).insert((PairIsTag, Traversable));
/// let a = world.spawn(Position(1.0)).id();
/// let b = world.spawn_empty().insert_pair(a, Under).id();
/// let c = world.spawn(Position(0.0)).insert_pair(b, Under).id();
///
/// let mut query = world.query::<(Entity, &Position, Up<&Position, Pair<Under>>)>();
/// let sources: Vec<_> = query.iter(&world).map(|(e, _, p)| (e, p.source())).collect();
/// assert_eq!(sources, [(c, a)]);
///
/// // `b` is the target of a pair of a traversable relationship, so the change is seen.
/// world.entity_mut(b).insert(Position(2.0));
/// let sources: Vec<_> = query.iter(&world).map(|(e, _, p)| (e, p.source())).collect();
/// assert_eq!(sources.len(), 2);
/// assert!(sources.contains(&(b, a)) && sources.contains(&(c, b)));
/// ```
///
/// A traversable pair relationship must store values of the relationship or nothing, so it
/// must have a size or [`PairIsTag`], and it must use table storage. Its pairs are declared
/// acyclic. With several targets, they are tried in archetype order, and the first that leads
/// to a match wins.
///
/// # Access
///
/// Like [`Src`](crate::query::Src), the access of `D` is registered as access to other
/// entities, with no default query filters. Ancestors are themselves iterated, so
/// `(&mut Position, Up<&Position>)` conflicts with itself, and creating its state panics.
/// `Up<&mut T>` gives the item a [`Mut`](crate::world::Mut) to an ancestor's value, which
/// siblings share, so such queries are not [`IterQueryData`]: read them through
/// [`QueryIter::fetch_next`](crate::query::QueryIter::fetch_next),
/// [`Query::get_mut`](crate::system::Query::get_mut) or
/// [`Query::single_mut`](crate::system::Query::single_mut). `SelfUp` is read-only.
///
/// The component kind also reads `R` on the iterated entity and on every ancestor it walks
/// through.
///
/// # Panics
///
/// - Following a [`Relationship`] cycle panics when it is walked. [`ChildOf`] refuses only
///   self-parenting.
/// - `Up<D, Pair<R>>` panics when its state is created if `R` uses sparse-set storage, when it
///   is first updated if `R` lacks [`Traversable`], and when it finds a cycle.
/// - `D` may not hold wildcard match terms such as [`PairMatch`](crate::query::PairMatch).
///
/// [`Archetypes::traversal_generations`]: crate::archetype::Archetypes::traversal_generations
/// [`Traversable`]: crate::component::Traversable
/// [`PairIsTag`]: crate::component::PairIsTag
pub struct Up<D, R = ChildOf>(PhantomData<(D, R)>);

/// Runs the read-only query data or filter `D` on the iterated entity if its archetype matches
/// `D`, and otherwise on its nearest ancestor that matches, like [`Up`].
///
/// An entity that matches `D` is yielded even without the relationship. The item's
/// [`source`](Sourced::source) is the entity itself when it matches.
pub struct SelfUp<D, R = ChildOf>(PhantomData<(D, R)>);

mod sealed {
    pub trait Sealed {}
}

impl<R: Relationship> sealed::Sealed for R {}
impl<R: Component> sealed::Sealed for Pair<R> {}

/// A relationship that [`Up`] and [`SelfUp`] can follow: a [`Relationship`] component, walked
/// per entity, or [`Pair<R>`] for a traversable pair relationship, resolved per table.
///
/// The methods that point a [`SourceFetch`] at an ancestor may be called for storages that lack
/// the relationship, and then point it at nothing.
///
/// # Safety
///
/// This trait is sealed. Implementations must follow the rules of [`WorldQuery`] for the access
/// they add on the iterated entity and the nested access they register, and must point the
/// source fetch only at entities whose archetype matches the inner term.
pub unsafe trait UpRelationship: sealed::Sealed {
    /// State kept in the term's state.
    type State: Send + Sync;
    /// Fetch kept in the term's fetch.
    type Fetch<'w>: Clone;
    /// Whether [`Self::set_table`] can be used instead of [`Self::set_archetype`].
    const IS_DENSE: bool;
    /// Whether the source is the same for every entity of a storage. If so, the source fetch
    /// points at it after [`Self::set_table`] or [`Self::set_archetype`].
    const PER_STORAGE: bool;

    /// Creates the state, given the state of the inner term `D`.
    #[doc(hidden)]
    fn init_state<D: WorldQuery>(world: &mut World, inner: &D::State) -> Self::State;
    /// Creates the state, given the state of the inner term `D`.
    #[doc(hidden)]
    fn get_state<D: WorldQuery>(components: &Components, inner: &D::State) -> Option<Self::State>;
    /// Adds the access to the iterated entity, with a `With` filter for the relationship.
    #[doc(hidden)]
    fn update_component_access(state: &Self::State, access: &mut FilteredAccess);
    /// Adds the access to ancestors that the walk needs, other than the inner term's.
    #[doc(hidden)]
    #[expect(
        clippy::result_large_err,
        reason = "The error is the conflicting access, which is only built when systems conflict."
    )]
    fn init_nested_access(
        state: &Self::State,
        component_access_set: &mut FilteredAccessSet,
    ) -> Result<(), FilteredAccessSet>;
    /// Whether a set of components holds the relationship.
    #[doc(hidden)]
    fn matches_component_set(
        state: &Self::State,
        set_contains_id: &impl Fn(ComponentId) -> bool,
    ) -> bool;
    #[doc(hidden)]
    fn update_archetypes<D: WorldQuery>(
        state: &mut Self::State,
        inner: &D::State,
        world: UnsafeWorldCell,
    );
    /// Whether entities of `archetype` may have a source, as resolved by the last
    /// [`Self::update_archetypes`]. `true` for storages it did not resolve.
    #[doc(hidden)]
    fn matches_storage(state: &Self::State, archetype: &Archetype) -> bool;
    /// Changes whenever [`Self::matches_storage`] may change for an archetype it was already
    /// asked about.
    #[doc(hidden)]
    fn rematch_generation(state: &Self::State) -> u32;
    #[doc(hidden)]
    fn iter_access(state: &Self::State) -> impl Iterator<Item = EcsAccessType<'_>>;
    #[doc(hidden)]
    fn shrink_fetch<'wlong: 'wshort, 'wshort>(fetch: Self::Fetch<'wlong>) -> Self::Fetch<'wshort>;
    /// # Safety
    ///
    /// As [`WorldQuery::init_fetch`].
    #[doc(hidden)]
    unsafe fn init_fetch<'w>(
        world: UnsafeWorldCell<'w>,
        state: &Self::State,
        last_run: Tick,
        this_run: Tick,
    ) -> Self::Fetch<'w>;
    /// # Safety
    ///
    /// As [`WorldQuery::set_archetype`], with `source` created with `inner`.
    #[doc(hidden)]
    unsafe fn set_archetype<'w, D: WorldQuery>(
        fetch: &mut Self::Fetch<'w>,
        state: &Self::State,
        inner: &D::State,
        source: &mut SourceFetch<'w, D>,
        archetype: &'w Archetype,
        table_id: TableId,
        table: &'w Table,
    );
    /// # Safety
    ///
    /// As [`WorldQuery::set_table`], with `source` created with `inner`. Only called if
    /// [`Self::IS_DENSE`].
    #[doc(hidden)]
    unsafe fn set_table<'w, D: WorldQuery>(
        fetch: &mut Self::Fetch<'w>,
        state: &Self::State,
        inner: &D::State,
        source: &mut SourceFetch<'w, D>,
        table_id: TableId,
        table: &'w Table,
    );
    /// Points `source` at the source of `entity`, at `table_row` of the current storage, and
    /// returns whether there is one.
    ///
    /// # Safety
    ///
    /// As [`QueryData::fetch`], after [`Self::set_table`] or [`Self::set_archetype`].
    #[doc(hidden)]
    unsafe fn find_source<'w, D: WorldQuery>(
        fetch: &mut Self::Fetch<'w>,
        state: &Self::State,
        inner: &D::State,
        source: &mut SourceFetch<'w, D>,
        entity: Entity,
        table_row: TableRow,
    ) -> bool;
}

/// The [`UpRelationship::Fetch`] of a [`Relationship`] component.
#[doc(hidden)]
pub struct RelationshipUpFetch<'w, R: Component> {
    /// `R` on the iterated entity.
    relationship: ReadFetch<'w, R>,
    /// Whether the current storage has `R`. [`SelfUp`] visits storages that don't.
    has_relationship: bool,
}

impl<R: Component> Clone for RelationshipUpFetch<'_, R> {
    fn clone(&self) -> Self {
        Self {
            relationship: self.relationship,
            has_relationship: self.has_relationship,
        }
    }
}

// SAFETY:
// - The relationship is read on the iterated entity through `&R`, whose access is added in
//   `update_component_access`, with a `With` filter that `matches_component_set` agrees with.
// - It is read on ancestors only if their archetype contains it, which the nested access in
//   `init_nested_access` covers.
// - `find_source` points the source fetch only through `point_at_location`, which checks that
//   the inner term matches.
unsafe impl<R: Relationship> UpRelationship for R {
    type State = ComponentId;
    type Fetch<'w> = RelationshipUpFetch<'w, R>;
    const IS_DENSE: bool = <&R as WorldQuery>::IS_DENSE;
    const PER_STORAGE: bool = false;

    fn init_state<D: WorldQuery>(world: &mut World, _inner: &D::State) -> ComponentId {
        <&R as WorldQuery>::init_state(world)
    }

    fn get_state<D: WorldQuery>(components: &Components, _inner: &D::State) -> Option<ComponentId> {
        <&R as WorldQuery>::get_state(components)
    }

    fn update_component_access(state: &ComponentId, access: &mut FilteredAccess) {
        <&R as WorldQuery>::update_component_access(state, access);
    }

    fn init_nested_access(
        &state: &ComponentId,
        component_access_set: &mut FilteredAccessSet,
    ) -> Result<(), FilteredAccessSet> {
        let mut access = FilteredAccess::default();
        access.add_read(state);
        component_access_set.try_add(access)?;
        Ok(())
    }

    fn matches_component_set(
        &state: &ComponentId,
        set_contains_id: &impl Fn(ComponentId) -> bool,
    ) -> bool {
        set_contains_id(state)
    }

    fn update_archetypes<D: WorldQuery>(_: &mut ComponentId, _: &D::State, _: UnsafeWorldCell) {}

    // The walk runs per entity, so nothing is resolved per storage.
    fn matches_storage(_: &ComponentId, _: &Archetype) -> bool {
        true
    }

    fn rematch_generation(_: &ComponentId) -> u32 {
        0
    }

    fn iter_access(&state: &ComponentId) -> impl Iterator<Item = EcsAccessType<'_>> {
        iter::once(EcsAccessType::Component(EcsAccessLevel::Read(state)))
    }

    fn shrink_fetch<'wlong: 'wshort, 'wshort>(
        fetch: RelationshipUpFetch<'wlong, R>,
    ) -> RelationshipUpFetch<'wshort, R> {
        RelationshipUpFetch {
            relationship: <&R as WorldQuery>::shrink_fetch(fetch.relationship),
            has_relationship: fetch.has_relationship,
        }
    }

    #[inline]
    unsafe fn init_fetch<'w>(
        world: UnsafeWorldCell<'w>,
        state: &ComponentId,
        last_run: Tick,
        this_run: Tick,
    ) -> RelationshipUpFetch<'w, R> {
        RelationshipUpFetch {
            // SAFETY: Upheld by the caller.
            relationship: unsafe {
                <&R as WorldQuery>::init_fetch(world, state, last_run, this_run)
            },
            has_relationship: false,
        }
    }

    #[inline]
    unsafe fn set_archetype<'w, D: WorldQuery>(
        fetch: &mut RelationshipUpFetch<'w, R>,
        state: &ComponentId,
        _inner: &D::State,
        source: &mut SourceFetch<'w, D>,
        archetype: &'w Archetype,
        table_id: TableId,
        table: &'w Table,
    ) {
        // The walk for the previous storage may not hold for the next one.
        source.clear();
        fetch.has_relationship = archetype.contains(*state);
        if fetch.has_relationship {
            // SAFETY: Upheld by the caller, and `&R` matches the archetype.
            unsafe {
                <&R as WorldQuery>::set_archetype(
                    &mut fetch.relationship,
                    state,
                    archetype.id(),
                    archetype,
                    table_id,
                    table,
                );
            }
        }
    }

    #[inline]
    unsafe fn set_table<'w, D: WorldQuery>(
        fetch: &mut RelationshipUpFetch<'w, R>,
        state: &ComponentId,
        _inner: &D::State,
        source: &mut SourceFetch<'w, D>,
        table_id: TableId,
        table: &'w Table,
    ) {
        source.clear();
        // `R` uses table storage, since `IS_DENSE`.
        fetch.has_relationship = table.has_column(*state);
        if fetch.has_relationship {
            // SAFETY: Upheld by the caller, and `&R` matches the table.
            unsafe {
                <&R as WorldQuery>::set_table(&mut fetch.relationship, state, table_id, table);
            }
        }
    }

    #[inline]
    unsafe fn find_source<'w, D: WorldQuery>(
        fetch: &mut RelationshipUpFetch<'w, R>,
        &state: &ComponentId,
        inner: &D::State,
        source: &mut SourceFetch<'w, D>,
        entity: Entity,
        table_row: TableRow,
    ) -> bool {
        if !fetch.has_relationship {
            source.clear();
            return false;
        }
        // SAFETY: `set_table` or `set_archetype` set the fetch to the current storage, which has
        // `R`, and the caller passes an entity of it. The read of `R` is registered.
        let Some(relationship) = (unsafe {
            <&R as QueryData>::fetch(&state, &mut fetch.relationship, entity, table_row)
        }) else {
            source.clear();
            return false;
        };
        let parent = relationship.get();
        if source.walked_from == Some(parent) {
            // A sibling walked from the same parent.
            return source.source().is_some();
        }

        let world = source.world();
        // A walk longer than the number of entities is a cycle.
        let max_hops = world.entities().len();
        let mut hops = 0;
        let mut current = parent;
        loop {
            let Ok(location) = world.entities().get_spawned(current) else {
                source.clear();
                break;
            };
            let archetype: &'w Archetype = &world.archetypes()[location.archetype_id];
            // SAFETY: `location` is the location of `current` and `archetype` its archetype.
            // The access of `D` is registered as nested access.
            if unsafe { source.point_at_location(inner, current, location, archetype) } {
                break;
            }
            if !archetype.contains(state) {
                break;
            }
            let cell = UnsafeEntityCell::new(world, current, location, Tick::new(0), Tick::new(0));
            // SAFETY: The nested access reads `R` on entities that have it, and `current` has it.
            let Some(next) = (unsafe { cell.get_by_id(state) }) else {
                break;
            };
            // SAFETY: `state` is the id of `R`.
            current = unsafe { next.deref::<R>() }.get();
            hops += 1;
            assert!(
                hops <= max_hops,
                "`{}` has a cycle through {current}",
                DebugName::type_name::<R>()
            );
        }
        source.walked_from = Some(parent);
        source.source().is_some()
    }
}

/// The source cached for a table by `Up<D, Pair<R>>`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum UpSource {
    /// The table is not resolved.
    Unknown,
    /// No ancestor matches.
    Missing,
    /// The nearest ancestor that matches.
    Found(Entity),
}

/// The progress of the walk from one entity, within one update of `Up<D, Pair<R>>`.
#[derive(Clone, Copy, Debug)]
enum Visit {
    InProgress,
    Done(Option<Entity>),
}

/// The [`UpRelationship::State`] of [`Pair<R>`].
#[doc(hidden)]
pub struct PairUpState {
    pairs: PairsState,
    /// Whether `R` was checked for `Traversable`.
    checked: bool,
    /// The source of each table, indexed by [`TableId`].
    sources: Vec<UpSource>,
    /// [`TraversalGenerations::any`] when `sources` was last updated.
    any: u32,
    /// The ids the sources depend on, `(R, *)` and those of `D`, each with its
    /// [`TraversalGenerations::id`] when `sources` was last updated. They are watched.
    tracked: Vec<(ComponentId, u32)>,
    /// Whether any change to a target may change the sources: `D` accesses every component, or
    /// the state was created without the world, which could not watch `tracked`.
    track_all: bool,
    /// [`Archetypes::generation`] when `sources` was last updated.
    archetype_generation: ArchetypeGeneration,
    /// Walks memoized within one update. Kept to reuse its allocation.
    visits: EntityHashMap<Visit>,
    /// Incremented whenever `sources` is reset, which may change the source of a table that
    /// was resolved before. See [`WorldQuery::rematch_generation`].
    rematch: u32,
    /// The number of times `sources` was reset.
    #[cfg(test)]
    rebuilds: usize,
}

impl PairUpState {
    /// Watches and records the ids that the sources depend on: `(R, *)`, which the walk
    /// follows, and the ids in the access and filters of `D`, which decide where the walk stops.
    ///
    /// `D::matches_component_set` is assumed to test only ids in its access and filters, as
    /// every term in this crate does.
    fn track<D: WorldQuery>(&mut self, inner: &D::State, generations: &mut TraversalGenerations) {
        let mut access = FilteredAccess::default();
        D::update_component_access(inner, &mut access);
        let mut ids: Vec<ComponentId> = vec![self.pairs.wildcard];
        let parts = access.access();
        for set in [parts.reads(), parts.writes()] {
            match set.as_finite_set() {
                Some(set) => ids.extend(set.iter()),
                None => self.track_all = true,
            }
        }
        ids.extend(parts.archetypal().iter());
        ids.extend(access.with_filters());
        ids.extend(access.without_filters());
        ids.sort_unstable();
        ids.dedup();
        for &id in &ids {
            generations.watch(id);
        }
        self.tracked = ids.into_iter().map(|id| (id, generations.id(id))).collect();
        self.any = generations.any();
    }

    /// Returns whether a change to a target since the last update may have changed the
    /// sources, and records the current generations.
    fn targets_changed(&mut self, generations: &TraversalGenerations) -> bool {
        if self.any == generations.any() {
            return false;
        }
        self.any = generations.any();
        let mut changed = self.track_all;
        for (id, generation) in &mut self.tracked {
            let current = generations.id(*id);
            if *generation != current {
                *generation = current;
                changed = true;
            }
        }
        changed
    }

    fn new<R: Component>(pairs: PairsState) -> Self {
        assert!(
            R::STORAGE_TYPE == StorageType::Table,
            "`{}` uses sparse-set storage, and `Up` follows only pair relationships with table storage",
            DebugName::type_name::<R>()
        );
        Self {
            pairs,
            checked: false,
            sources: Vec::new(),
            any: 0,
            tracked: Vec::new(),
            track_all: false,
            archetype_generation: ArchetypeGeneration::initial(),
            visits: EntityHashMap::default(),
            rematch: 0,
            #[cfg(test)]
            rebuilds: 0,
        }
    }
}

/// Resolves the sources of tables for one update of `Up<D, Pair<R>>`.
struct PairWalk<'a, D: WorldQuery> {
    inner: &'a D::State,
    relationship: ComponentId,
    wildcard: ComponentId,
    archetypes: &'a Archetypes,
    entities: &'a Entities,
    components: &'a Components,
    visits: &'a mut EntityHashMap<Visit>,
}

impl<D: WorldQuery> PairWalk<'_, D> {
    /// The source of the entities of `archetype`: the first of its targets that leads to a match.
    fn archetype(&mut self, archetype: &Archetype) -> UpSource {
        archetype
            .wildcard_pair_records(self.wildcard)
            .iter()
            .find_map(|pair| self.entity(pair.target))
            .map_or(UpSource::Missing, UpSource::Found)
    }

    /// The first entity that matches `D`, starting at `entity` and following its pairs.
    fn entity(&mut self, entity: Entity) -> Option<Entity> {
        match self.visits.get(&entity) {
            Some(Visit::Done(result)) => return *result,
            Some(Visit::InProgress) => panic!(
                "the traversable relationship {} has a cycle through {entity}",
                self.components
                    .get_name(self.relationship)
                    .expect("registered")
            ),
            None => {}
        }
        let result = match self.entities.get_spawned(entity) {
            Err(_) => None,
            Ok(location) => {
                let archetype = &self.archetypes[location.archetype_id];
                if D::matches_component_set(self.inner, &|id| archetype.matches_id(id)) {
                    Some(entity)
                } else {
                    self.visits.insert(entity, Visit::InProgress);
                    archetype
                        .wildcard_pair_records(self.wildcard)
                        .iter()
                        .find_map(|pair| self.entity(pair.target))
                }
            }
        };
        self.visits.insert(entity, Visit::Done(result));
        result
    }
}

// SAFETY:
// - Nothing is read on the iterated entity: `update_component_access` adds only a `With` filter
//   for `(R, *)`, which `matches_component_set` agrees with.
// - Walking reads only archetype metadata.
// - `set_table` points the source fetch only through `point_at`, which checks that the inner
//   term matches.
unsafe impl<R: Component> UpRelationship for Pair<R> {
    type State = PairUpState;
    type Fetch<'w> = ();
    // Every pair of a traversable relationship is a table column, so archetypes that share a
    // table have the same pairs of `R`, and the same source.
    const IS_DENSE: bool = true;
    const PER_STORAGE: bool = true;

    fn init_state<D: WorldQuery>(world: &mut World, inner: &D::State) -> PairUpState {
        let mut state = PairUpState::new::<R>(PairsState::init::<R>(world));
        state.track::<D>(inner, &mut world.archetypes.traversal);
        state
    }

    fn get_state<D: WorldQuery>(components: &Components, _inner: &D::State) -> Option<PairUpState> {
        let mut state = PairUpState::new::<R>(PairsState::get::<R>(components)?);
        // Without the world, the ids cannot be watched: any change to a target may change the
        // sources.
        state.track_all = true;
        Some(state)
    }

    fn update_component_access(state: &PairUpState, access: &mut FilteredAccess) {
        access.and_with(state.pairs.wildcard);
    }

    fn init_nested_access(
        _state: &PairUpState,
        _component_access_set: &mut FilteredAccessSet,
    ) -> Result<(), FilteredAccessSet> {
        Ok(())
    }

    fn matches_component_set(
        state: &PairUpState,
        set_contains_id: &impl Fn(ComponentId) -> bool,
    ) -> bool {
        set_contains_id(state.pairs.wildcard)
    }

    fn update_archetypes<D: WorldQuery>(
        state: &mut PairUpState,
        inner: &D::State,
        world: UnsafeWorldCell,
    ) {
        let components = world.components();
        if !state.checked {
            assert!(
                components.is_traversable(state.pairs.relationship),
                "`{}` is not `Traversable`; insert `Traversable` on its component entity before following its pairs with `Up`",
                DebugName::type_name::<R>()
            );
            state.checked = true;
        }
        let archetypes = world.archetypes();
        let rebuild = state.targets_changed(archetypes.traversal_generations());
        let removed = !rebuild && archetypes.last_removal() > state.archetype_generation;
        let since = if rebuild {
            state.sources.fill(UpSource::Unknown);
            state.rematch = state.rematch.wrapping_add(1);
            #[cfg(test)]
            {
                state.rebuilds += 1;
            }
            ArchetypeGeneration::initial()
        } else {
            state.archetype_generation
        };
        state.archetype_generation = archetypes.generation();
        let new = archetypes
            .component_index()
            .get(state.pairs.wildcard)
            .map_or(&[][..], |record| record.since(since));
        if removed {
            // Tables were freed, and their slots may hold other tables now or later. Sources are
            // entities, so no other table's source depends on a freed table, and the query state
            // drops the freed archetypes itself: only the stale slots are reset.
            // SAFETY: Only table metadata is read.
            let tables = &unsafe { world.storages() }.tables;
            for (index, source) in state.sources.iter_mut().enumerate() {
                if *source != UpSource::Unknown && !tables.is_live(TableId::from_usize(index)) {
                    *source = UpSource::Unknown;
                }
            }
            // A slot reused since the last update holds the table of a new archetype.
            for &archetype_id in new {
                let table = archetypes[archetype_id].table_id().as_usize();
                if let Some(source) = state.sources.get_mut(table) {
                    *source = UpSource::Unknown;
                }
            }
        }
        if new.is_empty() {
            return;
        }
        let mut walk = PairWalk::<D> {
            inner,
            relationship: state.pairs.relationship,
            wildcard: state.pairs.wildcard,
            archetypes,
            entities: world.entities(),
            components,
            visits: &mut state.visits,
        };
        for &archetype_id in new {
            let archetype = &archetypes[archetype_id];
            let table = archetype.table_id().as_usize();
            if state.sources.len() <= table {
                state.sources.resize(table + 1, UpSource::Unknown);
            }
            if state.sources[table] == UpSource::Unknown {
                state.sources[table] = walk.archetype(archetype);
            }
        }
        state.visits.clear();
    }

    fn matches_storage(state: &PairUpState, archetype: &Archetype) -> bool {
        state.sources.get(archetype.table_id().as_usize()) != Some(&UpSource::Missing)
    }

    fn rematch_generation(state: &PairUpState) -> u32 {
        state.rematch
    }

    fn iter_access(_state: &PairUpState) -> impl Iterator<Item = EcsAccessType<'_>> {
        iter::empty()
    }

    fn shrink_fetch<'wlong: 'wshort, 'wshort>(_: ()) {}

    #[inline]
    unsafe fn init_fetch(_: UnsafeWorldCell, _: &PairUpState, _: Tick, _: Tick) {}

    #[inline]
    unsafe fn set_archetype<'w, D: WorldQuery>(
        fetch: &mut (),
        state: &PairUpState,
        inner: &D::State,
        source: &mut SourceFetch<'w, D>,
        _archetype: &'w Archetype,
        table_id: TableId,
        table: &'w Table,
    ) {
        // SAFETY: Upheld by the caller.
        unsafe { Self::set_table(fetch, state, inner, source, table_id, table) };
    }

    #[inline]
    unsafe fn set_table<'w, D: WorldQuery>(
        _fetch: &mut (),
        state: &PairUpState,
        inner: &D::State,
        source: &mut SourceFetch<'w, D>,
        table_id: TableId,
        _table: &'w Table,
    ) {
        match state.sources.get(table_id.as_usize()) {
            // If the source no longer matches, the cache is stale, which happens only on paths
            // that skip `update_archetypes`. It is then treated as missing.
            // SAFETY: The access of `D` is registered as nested access.
            Some(&UpSource::Found(entity)) => unsafe {
                source.point_at(inner, entity);
            },
            // `Unknown` only on paths that skip `update_archetypes`, or for tables without
            // pairs of `R`, which `SelfUp` visits.
            _ => source.clear(),
        }
    }

    #[inline]
    unsafe fn find_source<'w, D: WorldQuery>(
        _fetch: &mut (),
        _state: &PairUpState,
        _inner: &D::State,
        source: &mut SourceFetch<'w, D>,
        _entity: Entity,
        _table_row: TableRow,
    ) -> bool {
        source.source().is_some()
    }
}

/// The [`WorldQuery::State`] of [`Up`] and [`SelfUp`].
pub struct UpState<S, K> {
    inner: S,
    relationship: K,
    /// The access of the inner term, registered as access to other entities.
    access: FilteredAccess,
    /// The query's own delete lock covers only its access to the current entity.
    _delete_lock: DeleteLock,
}

impl<S, K> UpState<S, K> {
    fn new<D: WorldQuery<State = S>>(
        components: &Components,
        mut inner: S,
        relationship: K,
    ) -> Self {
        let access = nested_term_access::<D>(&mut inner, "traversal terms");
        Self {
            _delete_lock: DeleteLock::new(components, &access),
            access,
            inner,
            relationship,
        }
    }

    #[cfg(test)]
    pub(crate) fn relationship(&self) -> &K {
        &self.relationship
    }
}

/// The [`WorldQuery::Fetch`] of [`Up`] and [`SelfUp`].
#[doc(hidden)]
pub struct UpFetch<'w, D: WorldQuery, R: UpRelationship> {
    relationship: R::Fetch<'w>,
    source: SourceFetch<'w, D>,
    /// For [`SelfUp`]: whether the current storage matches `D`, which is then read on the
    /// iterated entity.
    own: bool,
}

impl<D: WorldQuery, R: UpRelationship> Clone for UpFetch<'_, D, R> {
    fn clone(&self) -> Self {
        Self {
            relationship: self.relationship.clone(),
            source: self.source.clone(),
            own: self.own,
        }
    }
}

impl<'w, D: WorldQuery, R: UpRelationship> UpFetch<'w, D, R> {
    fn shrink<'wshort>(self) -> UpFetch<'wshort, D, R>
    where
        'w: 'wshort,
    {
        UpFetch {
            relationship: R::shrink_fetch(self.relationship),
            source: self.source.shrink(),
            own: self.own,
        }
    }

    /// # Safety
    ///
    /// As [`WorldQuery::init_fetch`].
    unsafe fn new(
        world: UnsafeWorldCell<'w>,
        state: &UpState<D::State, R::State>,
        last_run: Tick,
        this_run: Tick,
    ) -> Self {
        // SAFETY: Upheld by the caller. The access of `D` is registered as nested access.
        unsafe {
            Self {
                relationship: R::init_fetch(world, &state.relationship, last_run, this_run),
                source: SourceFetch::new(world, &state.inner, last_run, this_run),
                own: false,
            }
        }
    }

    /// Points the source fetch at the source of `entity`, and returns whether there is one.
    ///
    /// # Safety
    ///
    /// As [`UpRelationship::find_source`].
    #[inline(always)]
    unsafe fn find_source(
        &mut self,
        state: &UpState<D::State, R::State>,
        entity: Entity,
        table_row: TableRow,
    ) -> bool {
        // SAFETY: Upheld by the caller.
        unsafe {
            R::find_source(
                &mut self.relationship,
                &state.relationship,
                &state.inner,
                &mut self.source,
                entity,
                table_row,
            )
        }
    }

    /// Whether no entity of the current storage has a source that matches: the relationship
    /// resolves sources per storage, and there is none, or the inner term rules out the
    /// source's storage.
    #[inline]
    fn up_storage_matches_nothing(&self) -> bool {
        R::PER_STORAGE
            && (self.source.source().is_none() || D::storage_matches_nothing(&self.source.inner))
    }

    /// For a filter: whether any entity of the current storage may pass.
    ///
    /// # Safety
    ///
    /// As [`QueryFilter::filter_table`].
    #[inline]
    unsafe fn filter_up_table(&mut self, state: &UpState<D::State, R::State>) -> bool
    where
        D: QueryFilter,
    {
        if !R::PER_STORAGE {
            return true;
        }
        // SAFETY: The source fetch was pointed at the storage's source, which set the inner
        // fetch to its archetype.
        self.source.source().is_some()
            && unsafe { D::filter_table(&state.inner, &mut self.source.inner) }
    }
}

// SAFETY:
// - On the iterated entity, `fetch` and `filter_fetch` access only what `R` adds in
//   `update_component_access`, with filters that `matches_component_set` agrees with.
// - The inner term runs only on ancestors whose archetype matches it, and its access is
//   registered as nested access, along with what `R` reads on ancestors.
unsafe impl<D: WorldQuery, R: UpRelationship> WorldQuery for Up<D, R> {
    type Fetch<'w> = UpFetch<'w, D, R>;
    type State = UpState<D::State, R::State>;

    fn shrink_fetch<'wlong: 'wshort, 'wshort>(fetch: Self::Fetch<'wlong>) -> Self::Fetch<'wshort> {
        fetch.shrink()
    }

    #[inline]
    unsafe fn init_fetch<'w, 's>(
        world: UnsafeWorldCell<'w>,
        state: &'s Self::State,
        last_run: Tick,
        this_run: Tick,
    ) -> Self::Fetch<'w> {
        // SAFETY: Upheld by the caller.
        unsafe { UpFetch::new(world, state, last_run, this_run) }
    }

    const IS_DENSE: bool = R::IS_DENSE;

    #[inline]
    unsafe fn set_archetype<'w, 's>(
        fetch: &mut Self::Fetch<'w>,
        state: &'s Self::State,
        _archetype_id: ArchetypeId,
        archetype: &'w Archetype,
        table_id: TableId,
        table: &'w Table,
    ) {
        // SAFETY: Upheld by the caller.
        unsafe {
            R::set_archetype(
                &mut fetch.relationship,
                &state.relationship,
                &state.inner,
                &mut fetch.source,
                archetype,
                table_id,
                table,
            );
        }
    }

    #[inline]
    unsafe fn set_table<'w, 's>(
        fetch: &mut Self::Fetch<'w>,
        state: &'s Self::State,
        table_id: TableId,
        table: &'w Table,
    ) {
        // SAFETY: Upheld by the caller.
        unsafe {
            R::set_table(
                &mut fetch.relationship,
                &state.relationship,
                &state.inner,
                &mut fetch.source,
                table_id,
                table,
            );
        }
    }

    fn update_component_access(state: &Self::State, access: &mut FilteredAccess) {
        R::update_component_access(&state.relationship, access);
    }

    fn init_nested_access(
        state: &Self::State,
        component_access_set: &mut FilteredAccessSet,
    ) -> Result<(), FilteredAccessSet> {
        component_access_set.try_add(state.access.clone())?;
        R::init_nested_access(&state.relationship, component_access_set)?;
        D::init_nested_access(&state.inner, component_access_set)
    }

    fn init_state(world: &mut World) -> Self::State {
        let inner = D::init_state(world);
        let relationship = R::init_state::<D>(world, &inner);
        UpState::new::<D>(world.components(), inner, relationship)
    }

    fn get_state(components: &Components) -> Option<Self::State> {
        let inner = D::get_state(components)?;
        let relationship = R::get_state::<D>(components, &inner)?;
        Some(UpState::new::<D>(components, inner, relationship))
    }

    fn matches_component_set(
        state: &Self::State,
        set_contains_id: &impl Fn(ComponentId) -> bool,
    ) -> bool {
        R::matches_component_set(&state.relationship, set_contains_id)
    }

    fn update_archetypes(state: &mut Self::State, world: UnsafeWorldCell) {
        D::update_archetypes(&mut state.inner, world);
        R::update_archetypes::<D>(&mut state.relationship, &state.inner, world);
    }

    fn init_sources(state: &mut Self::State, sources: &mut &[Entity]) {
        D::init_sources(&mut state.inner, sources);
    }

    #[inline]
    fn matches_nothing(fetch: &Self::Fetch<'_>) -> bool {
        D::matches_nothing(&fetch.source.inner)
    }

    #[inline]
    fn storage_matches_nothing(fetch: &Self::Fetch<'_>) -> bool {
        fetch.up_storage_matches_nothing()
    }

    fn matches_storage(state: &Self::State, archetype: &Archetype) -> bool {
        R::matches_storage(&state.relationship, archetype)
    }

    fn rematch_generation(state: &Self::State) -> u32 {
        D::rematch_generation(&state.inner).wrapping_add(R::rematch_generation(&state.relationship))
    }
}

// SAFETY:
// - `Self::ReadOnly` runs `D::ReadOnly`, a subset of the access of `D`, and matches the same
//   archetypes: those with the relationship.
// - `IS_READ_ONLY` iff `D::IS_READ_ONLY` iff `D: ReadOnlyQueryData` iff `Self: ReadOnlyQueryData`.
unsafe impl<D: SingleEntityQueryData<ReadOnly: SingleEntityQueryData>, R: UpRelationship> QueryData
    for Up<D, R>
{
    const IS_READ_ONLY: bool = D::IS_READ_ONLY;
    // `fetch` returns `None` when no ancestor matches.
    const IS_ARCHETYPAL: bool = false;
    type ReadOnly = Up<D::ReadOnly, R>;
    type Item<'w, 's> = Sourced<D::Item<'w, 's>>;

    fn shrink<'wlong: 'wshort, 'wshort, 's>(
        item: Self::Item<'wlong, 's>,
    ) -> Self::Item<'wshort, 's> {
        Sourced {
            source: item.source,
            item: D::shrink(item.item),
        }
    }

    #[inline(always)]
    unsafe fn fetch<'w, 's>(
        state: &'s Self::State,
        fetch: &mut Self::Fetch<'w>,
        entity: Entity,
        table_row: TableRow,
    ) -> Option<Self::Item<'w, 's>> {
        // SAFETY:
        // - Upheld by the caller.
        // - If `D` is not read-only, then `Self` is not `IterQueryData`, so no other item of
        //   this query is alive.
        unsafe {
            if !fetch.find_source(state, entity, table_row) {
                return None;
            }
            fetch.source.fetch(&state.inner)
        }
    }

    fn iter_access(state: &Self::State) -> impl Iterator<Item = EcsAccessType<'_>> {
        // Access to ancestors is registered in `init_nested_access`.
        R::iter_access(&state.relationship)
    }
}

// SAFETY: All access through `D` is read-only, and `R` only reads.
unsafe impl<D: ReadOnlyQueryData + SingleEntityQueryData, R: UpRelationship> ReadOnlyQueryData
    for Up<D, R>
{
}

// SAFETY: All access through `D` is read-only, so items for different entities may alias.
// Mutable `D` must not be `IterQueryData`: siblings would alias the same value.
unsafe impl<D: ReadOnlyQueryData + SingleEntityQueryData, R: UpRelationship> IterQueryData
    for Up<D, R>
{
}

impl<
        D: ReleaseStateQueryData + SingleEntityQueryData<ReadOnly: SingleEntityQueryData>,
        R: UpRelationship,
    > ReleaseStateQueryData for Up<D, R>
{
    fn release_state<'w>(item: Self::Item<'w, '_>) -> Self::Item<'w, 'static> {
        Sourced {
            source: item.source,
            item: D::release_state(item.item),
        }
    }
}

// SAFETY: `filter_fetch` reads through `F` only on ancestors, and that access is registered in
// `init_nested_access`.
unsafe impl<F: QueryFilter, R: UpRelationship> QueryFilter for Up<F, R> {
    const IS_ARCHETYPAL: bool = false;

    #[inline]
    unsafe fn filter_table(state: &Self::State, fetch: &mut Self::Fetch<'_>) -> bool {
        // SAFETY: Upheld by the caller.
        unsafe { fetch.filter_up_table(state) }
    }

    #[inline(always)]
    unsafe fn filter_fetch(
        state: &Self::State,
        fetch: &mut Self::Fetch<'_>,
        entity: Entity,
        table_row: TableRow,
    ) -> bool {
        // SAFETY: Upheld by the caller.
        unsafe {
            fetch.find_source(state, entity, table_row) && fetch.source.filter_fetch(&state.inner)
        }
    }
}

// SAFETY:
// - On the iterated entity, `fetch` and `filter_fetch` access what `D` accesses if the storage
//   matches `D`, and otherwise what `R` accesses. `update_component_access` adds both, with the
//   disjunction of their filters, and `matches_component_set` is the disjunction of theirs.
// - Otherwise as `Up`.
unsafe impl<D: WorldQuery, R: UpRelationship> WorldQuery for SelfUp<D, R> {
    type Fetch<'w> = UpFetch<'w, D, R>;
    type State = UpState<D::State, R::State>;

    fn shrink_fetch<'wlong: 'wshort, 'wshort>(fetch: Self::Fetch<'wlong>) -> Self::Fetch<'wshort> {
        fetch.shrink()
    }

    #[inline]
    unsafe fn init_fetch<'w, 's>(
        world: UnsafeWorldCell<'w>,
        state: &'s Self::State,
        last_run: Tick,
        this_run: Tick,
    ) -> Self::Fetch<'w> {
        // SAFETY: Upheld by the caller.
        unsafe { UpFetch::new(world, state, last_run, this_run) }
    }

    // A dense `D` decides from the table whether the entity has it.
    const IS_DENSE: bool = D::IS_DENSE && R::IS_DENSE;

    #[inline]
    unsafe fn set_archetype<'w, 's>(
        fetch: &mut Self::Fetch<'w>,
        state: &'s Self::State,
        archetype_id: ArchetypeId,
        archetype: &'w Archetype,
        table_id: TableId,
        table: &'w Table,
    ) {
        fetch.own = D::matches_component_set(&state.inner, &|id| archetype.matches_id(id));
        if fetch.own {
            fetch.source.forget_archetype();
            // SAFETY: Upheld by the caller, and `D` matches the archetype.
            unsafe {
                D::set_archetype(
                    &mut fetch.source.inner,
                    &state.inner,
                    archetype_id,
                    archetype,
                    table_id,
                    table,
                );
            }
        } else {
            // SAFETY: Upheld by the caller.
            unsafe {
                <Up<D, R> as WorldQuery>::set_archetype(
                    fetch,
                    state,
                    archetype_id,
                    archetype,
                    table_id,
                    table,
                );
            }
        }
    }

    #[inline]
    unsafe fn set_table<'w, 's>(
        fetch: &mut Self::Fetch<'w>,
        state: &'s Self::State,
        table_id: TableId,
        table: &'w Table,
    ) {
        // `D` is dense, so all of its components are table columns.
        fetch.own = D::matches_component_set(&state.inner, &|id| table.has_column(id));
        if fetch.own {
            fetch.source.forget_archetype();
            // SAFETY: Upheld by the caller, and `D` matches the table.
            unsafe { D::set_table(&mut fetch.source.inner, &state.inner, table_id, table) };
        } else {
            // SAFETY: Upheld by the caller.
            unsafe { <Up<D, R> as WorldQuery>::set_table(fetch, state, table_id, table) };
        }
    }

    fn update_component_access(state: &Self::State, access: &mut FilteredAccess) {
        // Built as `Or<(D, R)>`: `D` on the entity itself, or the relationship to walk.
        let mut own = access.clone();
        D::update_component_access(&state.inner, &mut own);
        let mut up = access.clone();
        R::update_component_access(&state.relationship, &mut up);
        let mut new_access = FilteredAccess::matches_nothing();
        for intermediate in [&own, &up] {
            new_access.append_or(intermediate);
            new_access.extend_access(intermediate);
        }
        new_access.required = core::mem::take(&mut access.required);
        *access = new_access;
    }

    fn init_nested_access(
        state: &Self::State,
        component_access_set: &mut FilteredAccessSet,
    ) -> Result<(), FilteredAccessSet> {
        <Up<D, R> as WorldQuery>::init_nested_access(state, component_access_set)
    }

    fn init_state(world: &mut World) -> Self::State {
        <Up<D, R> as WorldQuery>::init_state(world)
    }

    fn get_state(components: &Components) -> Option<Self::State> {
        <Up<D, R> as WorldQuery>::get_state(components)
    }

    fn matches_component_set(
        state: &Self::State,
        set_contains_id: &impl Fn(ComponentId) -> bool,
    ) -> bool {
        D::matches_component_set(&state.inner, set_contains_id)
            || R::matches_component_set(&state.relationship, set_contains_id)
    }

    fn update_archetypes(state: &mut Self::State, world: UnsafeWorldCell) {
        <Up<D, R> as WorldQuery>::update_archetypes(state, world);
    }

    fn init_sources(state: &mut Self::State, sources: &mut &[Entity]) {
        D::init_sources(&mut state.inner, sources);
    }

    #[inline]
    fn matches_nothing(fetch: &Self::Fetch<'_>) -> bool {
        D::matches_nothing(&fetch.source.inner)
    }

    #[inline]
    fn storage_matches_nothing(fetch: &Self::Fetch<'_>) -> bool {
        if fetch.own {
            D::storage_matches_nothing(&fetch.source.inner)
        } else {
            fetch.up_storage_matches_nothing()
        }
    }

    fn matches_storage(state: &Self::State, archetype: &Archetype) -> bool {
        // As in `set_archetype`: `D` is read on the entity itself if the archetype matches it.
        if D::matches_component_set(&state.inner, &|id| archetype.matches_id(id)) {
            D::matches_storage(&state.inner, archetype)
        } else {
            R::matches_storage(&state.relationship, archetype)
        }
    }

    fn rematch_generation(state: &Self::State) -> u32 {
        <Up<D, R> as WorldQuery>::rematch_generation(state)
    }
}

// SAFETY: `D` is read-only, so `Self::ReadOnly` is `Self`. A mutable `D` would conflict with
// itself: the same component on the entity and on its ancestors.
unsafe impl<D: ReadOnlyQueryData + SingleEntityQueryData, R: UpRelationship> QueryData
    for SelfUp<D, R>
{
    const IS_READ_ONLY: bool = true;
    const IS_ARCHETYPAL: bool = false;
    type ReadOnly = Self;
    type Item<'w, 's> = Sourced<D::Item<'w, 's>>;

    fn shrink<'wlong: 'wshort, 'wshort, 's>(
        item: Self::Item<'wlong, 's>,
    ) -> Self::Item<'wshort, 's> {
        Sourced {
            source: item.source,
            item: D::shrink(item.item),
        }
    }

    #[inline(always)]
    unsafe fn fetch<'w, 's>(
        state: &'s Self::State,
        fetch: &mut Self::Fetch<'w>,
        entity: Entity,
        table_row: TableRow,
    ) -> Option<Self::Item<'w, 's>> {
        if fetch.own {
            // SAFETY: The inner fetch was set to the current storage, which matches `D`, and the
            // access of `D` to the current entity is registered.
            return unsafe { D::fetch(&state.inner, &mut fetch.source.inner, entity, table_row) }
                .map(|item| Sourced {
                    source: entity,
                    item,
                });
        }
        // SAFETY: Upheld by the caller.
        unsafe { <Up<D, R> as QueryData>::fetch(state, fetch, entity, table_row) }
    }

    fn iter_access(state: &Self::State) -> impl Iterator<Item = EcsAccessType<'_>> {
        D::iter_access(&state.inner).chain(R::iter_access(&state.relationship))
    }
}

// SAFETY: All access is read-only.
unsafe impl<D: ReadOnlyQueryData + SingleEntityQueryData, R: UpRelationship> ReadOnlyQueryData
    for SelfUp<D, R>
{
}

// SAFETY: All access is read-only.
unsafe impl<D: ReadOnlyQueryData + SingleEntityQueryData, R: UpRelationship> IterQueryData
    for SelfUp<D, R>
{
}

impl<D: ReadOnlyQueryData + ReleaseStateQueryData + SingleEntityQueryData, R: UpRelationship>
    ReleaseStateQueryData for SelfUp<D, R>
{
    fn release_state<'w>(item: Self::Item<'w, '_>) -> Self::Item<'w, 'static> {
        Sourced {
            source: item.source,
            item: D::release_state(item.item),
        }
    }
}

// SAFETY: `filter_fetch` reads through `F` on the current entity only if the storage matches
// `F`, which `update_component_access` registers, and otherwise as `Up`.
unsafe impl<F: QueryFilter, R: UpRelationship> QueryFilter for SelfUp<F, R> {
    const IS_ARCHETYPAL: bool = false;

    #[inline]
    unsafe fn filter_table(state: &Self::State, fetch: &mut Self::Fetch<'_>) -> bool {
        if fetch.own {
            // SAFETY: The inner fetch was set to the current storage.
            return unsafe { F::filter_table(&state.inner, &mut fetch.source.inner) };
        }
        // SAFETY: Upheld by the caller.
        unsafe { fetch.filter_up_table(state) }
    }

    #[inline(always)]
    unsafe fn filter_fetch(
        state: &Self::State,
        fetch: &mut Self::Fetch<'_>,
        entity: Entity,
        table_row: TableRow,
    ) -> bool {
        if fetch.own {
            // SAFETY: The inner fetch was set to the current storage, which has `entity`.
            return unsafe {
                F::filter_fetch(&state.inner, &mut fetch.source.inner, entity, table_row)
            };
        }
        // SAFETY: Upheld by the caller.
        unsafe { <Up<F, R> as QueryFilter>::filter_fetch(state, fetch, entity, table_row) }
    }
}

#[cfg(test)]
mod differential;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        component::{Exclusive, OnDespawnTarget, PairIsTag, Traversable},
        prelude::*,
        query::{PairMatch, QueryEntityError},
        system::RunSystemOnce,
    };
    use alloc::{vec, vec::Vec};

    #[derive(Component, Debug, PartialEq)]
    struct Position(f32);

    #[derive(Component, Debug, PartialEq)]
    struct Other(u32);

    #[derive(Component, Debug, PartialEq)]
    #[component(storage = "SparseSet")]
    struct Sparse(u32);

    #[derive(Component)]
    struct Hidden;

    #[derive(Component, Debug, PartialEq)]
    struct Style(u8);

    /// A traversable pair relationship.
    #[derive(Component)]
    struct Under;

    /// A traversable pair relationship that can have several targets.
    #[derive(Component)]
    struct Near;

    fn sorted<T: Ord>(mut items: Vec<T>) -> Vec<T> {
        items.sort();
        items
    }

    /// `root(Position 1) <- child <- grandchild(Position 3)`, without `Position` on `child`.
    fn hierarchy() -> (World, [Entity; 3]) {
        let mut world = World::new();
        let root = world.spawn(Position(1.0)).id();
        let child = world.spawn(ChildOf(root)).id();
        let grandchild = world.spawn((Position(3.0), ChildOf(child))).id();
        (world, [root, child, grandchild])
    }

    // 10a: `Up<D, R: Relationship>`.

    #[test]
    fn reads_the_nearest_ancestor_with_the_data() {
        let (mut world, [root, child, grandchild]) = hierarchy();
        let mut q = world.query::<(Entity, &Position, Up<&Position>)>();
        let (e, _, p) = q.single(&world).unwrap();
        assert_eq!((e, p.0, p.source()), (grandchild, 1.0, root));

        world.entity_mut(child).insert(Position(2.0));
        let items = sorted(
            q.iter(&world)
                .map(|(e, p, up)| (e, p.0 as i32, up.source(), up.0 as i32))
                .collect(),
        );
        assert_eq!(
            items,
            sorted(vec![(child, 2, root, 1), (grandchild, 3, child, 2)])
        );
    }

    #[test]
    fn roots_and_chains_without_the_data_are_not_yielded() {
        let (mut world, [root, child, grandchild]) = hierarchy();
        let lone = world.spawn(Position(5.0)).id();
        let orphan_root = world.spawn_empty().id();
        let orphan = world.spawn((Position(6.0), ChildOf(orphan_root))).id();

        let mut q = world.query::<(Entity, Up<&Position>)>();
        assert_eq!(
            sorted(q.iter(&world).map(|(e, _)| e).collect()),
            sorted(vec![child, grandchild])
        );

        let mut optional = world.query::<(Entity, &Position, Option<Up<&Position>>)>();
        let items = sorted(
            optional
                .iter(&world)
                .map(|(e, _, up)| (e, up.map(|up| up.source())))
                .collect(),
        );
        assert_eq!(
            items,
            sorted(vec![
                (root, None),
                (grandchild, Some(root)),
                (lone, None),
                (orphan, None),
            ])
        );
    }

    #[test]
    fn reparenting_changes_the_result() {
        let (mut world, [root, child, grandchild]) = hierarchy();
        let other = world.spawn(Position(9.0)).id();
        let mut q = world.query::<(Entity, Up<&Position>)>();
        assert_eq!(q.get(&world, grandchild).unwrap().1.source(), root);
        world.entity_mut(child).insert(ChildOf(other));
        assert_eq!(q.get(&world, grandchild).unwrap().1.source(), other);
        world.entity_mut(grandchild).insert(ChildOf(root));
        assert_eq!(q.get(&world, grandchild).unwrap().1.source(), root);
    }

    #[test]
    fn siblings_share_one_walk_and_cousins_do_not() {
        let mut world = World::new();
        let a = world.spawn(Position(1.0)).id();
        let b = world.spawn(Position(2.0)).id();
        let a_mid = world.spawn(ChildOf(a)).id();
        let b_mid = world.spawn(ChildOf(b)).id();
        // Alternate parents within one table.
        let mut expected = Vec::new();
        for i in 0..6 {
            let (mid, root) = if i % 3 == 0 { (a_mid, a) } else { (b_mid, b) };
            let e = world.spawn((Other(i), ChildOf(mid))).id();
            expected.push((e, root));
        }
        let mut q = world.query_filtered::<(Entity, Up<&Position>), With<Other>>();
        let items = sorted(q.iter(&world).map(|(e, p)| (e, p.source())).collect());
        assert_eq!(items, sorted(expected));
    }

    #[test]
    fn sparse_set_data_on_the_ancestor() {
        let (mut world, [root, _, grandchild]) = hierarchy();
        world.entity_mut(root).insert(Sparse(4));
        let mut q = world.query::<(Entity, Up<&Sparse>)>();
        let items: Vec<_> = q.iter(&world).map(|(e, s)| (e, s.0)).collect();
        assert_eq!(items.len(), 2);
        assert!(items.contains(&(grandchild, 4)));
    }

    #[test]
    fn tuples_stop_at_the_first_ancestor_with_all_of_them() {
        let (mut world, [root, child, grandchild]) = hierarchy();
        world.entity_mut(root).insert(Other(1));
        world.entity_mut(child).insert(Position(2.0));
        let mut q = world.query::<(Entity, Up<(&Position, &Other)>)>();
        let (_, up) = q.get(&world, grandchild).unwrap();
        assert_eq!((up.source(), up.0 .0, up.1 .0), (root, 1.0, 1));
    }

    #[test]
    fn entity_is_the_parent() {
        let (mut world, [root, child, grandchild]) = hierarchy();
        let mut q = world.query::<(Entity, Up<Entity>)>();
        let items = sorted(q.iter(&world).map(|(e, p)| (e, *p)).collect());
        assert_eq!(items, sorted(vec![(child, root), (grandchild, child)]));
    }

    #[test]
    #[should_panic(expected = "has a cycle through")]
    fn a_child_of_cycle_panics() {
        let mut world = World::new();
        let a = world.spawn_empty().id();
        let b = world.spawn(ChildOf(a)).id();
        world.entity_mut(a).insert(ChildOf(b));
        let mut q = world.query::<Up<&Position>>();
        q.iter(&world).count();
    }

    #[derive(Resource, Default)]
    struct Seen(Vec<bool>);

    fn record_changed(q: Query<(&Position, Up<Ref<Position>>)>, mut seen: ResMut<Seen>) {
        let (_, up) = q.single().unwrap();
        seen.0.push(up.is_changed());
    }

    #[test]
    fn ref_uses_the_system_last_run() {
        let (mut world, [root, ..]) = hierarchy();
        world.init_resource::<Seen>();
        let mut system = IntoSystem::into_system(record_changed);
        system.initialize(&mut world);
        system.run((), &mut world).unwrap();
        system.run((), &mut world).unwrap();
        world.get_mut::<Position>(root).unwrap().0 = 7.0;
        system.run((), &mut world).unwrap();
        system.run((), &mut world).unwrap();
        assert_eq!(world.resource::<Seen>().0, vec![true, false, true, false]);
    }

    #[test]
    fn access_conflicts_with_other_systems() {
        let mut world = World::new();
        let mut reader = IntoSystem::into_system(|_: Query<(&Position, Up<&Position>)>| {});
        let mut position = IntoSystem::into_system(|_: Query<&mut Position>| {});
        let mut child_of = IntoSystem::into_system(|_: Query<&mut Other, With<ChildOf>>| {});
        let mut other = IntoSystem::into_system(|_: Query<&mut Other>| {});
        let reader = reader.initialize(&mut world);
        let position = position.initialize(&mut world);
        let child_of = child_of.initialize(&mut world);
        let other = other.initialize(&mut world);
        assert!(!reader.is_compatible(&position));
        assert!(reader.is_compatible(&child_of));
        assert!(reader.is_compatible(&other));
    }

    // 10b: mutable `Up` and `Up` as a filter.

    #[test]
    fn mutation_through_fetch_next() {
        let (mut world, [root, child, _]) = hierarchy();
        world.spawn((Position(0.0), ChildOf(child)));
        let mut changed = world.query_filtered::<Entity, Changed<Position>>();
        world.clear_trackers();
        assert_eq!(changed.iter(&world).count(), 0);

        let mut q = world.query::<(Entity, Up<&mut Position>)>();
        let mut iter = q.iter_mut(&mut world);
        while let Some((_, mut p)) = iter.fetch_next() {
            p.0 += 1.0;
        }
        // Both grandchildren and `child` reach `root`.
        assert_eq!(world.get::<Position>(root).unwrap().0, 4.0);
        assert_eq!(changed.iter(&world).collect::<Vec<_>>(), vec![root]);

        let leaf = world.spawn(ChildOf(root)).id();
        let mut q = world.query::<Up<&mut Position>>();
        q.get_mut(&mut world, leaf).unwrap().0 = 0.0;
        assert_eq!(world.get::<Position>(root).unwrap().0, 0.0);
    }

    #[test]
    #[should_panic(expected = "access conflicts between nested queries")]
    fn mut_data_with_up_read_panics() {
        let mut world = World::new();
        world.query::<(&mut Position, Up<&Position>)>();
    }

    #[test]
    #[should_panic(expected = "access conflicts between nested queries")]
    fn read_data_with_up_write_panics() {
        let mut world = World::new();
        world.query::<(&Position, Up<&mut Position>)>();
    }

    #[test]
    fn filters_on_ancestors() {
        let (mut world, [root, child, grandchild]) = hierarchy();
        let mut hidden = world.query_filtered::<Entity, Up<With<Hidden>>>();
        let mut visible = world.query_filtered::<Entity, Up<Without<Hidden>>>();
        let mut changed = world.query_filtered::<Entity, Up<Changed<Position>>>();
        assert_eq!(hidden.iter(&world).count(), 0);
        assert_eq!(
            sorted(visible.iter(&world).collect()),
            sorted(vec![child, grandchild])
        );

        world.entity_mut(root).insert(Hidden);
        assert_eq!(
            sorted(hidden.iter(&world).collect()),
            sorted(vec![child, grandchild])
        );
        // The parent of `child` has `Hidden`; the parent of `grandchild` does not.
        assert_eq!(visible.iter(&world).collect::<Vec<_>>(), vec![grandchild]);

        assert_eq!(
            sorted(changed.iter(&world).collect()),
            sorted(vec![child, grandchild])
        );
        world.clear_trackers();
        assert_eq!(changed.iter(&world).count(), 0);
        world.get_mut::<Position>(root).unwrap().0 = 2.0;
        assert_eq!(
            sorted(changed.iter(&world).collect()),
            sorted(vec![child, grandchild])
        );
        world.clear_trackers();
        world.entity_mut(child).insert(Position(0.0));
        // `grandchild` now stops at `child`, whose `Position` was just added. `root`'s did not
        // change, so `child` is not yielded.
        assert_eq!(changed.iter(&world).collect::<Vec<_>>(), vec![grandchild]);
    }

    // 10c: `Traversable` and the traversal generation.

    fn traversable<R: Component>(world: &mut World, with_tag: bool) {
        let id = world.register_component::<R>();
        if with_tag {
            world
                .entity_mut(id.entity())
                .insert((PairIsTag, Traversable));
        } else {
            world.entity_mut(id.entity()).insert(Traversable);
        }
    }

    #[test]
    fn the_generation_moves_for_traversable_targets_only() {
        #[derive(Component)]
        struct Likes;

        let mut world = World::new();
        traversable::<Under>(&mut world, true);
        let generation = |world: &World| world.archetypes().traversal_generation();
        let target = world.spawn_empty().id();
        let liked = world.spawn_empty().id();
        let plain = world.spawn_empty().id();
        world.spawn_empty().insert_pair(target, Under);
        world.spawn_empty().insert_pair(liked, Likes);

        let start = generation(&world);
        world.entity_mut(plain).insert(Position(0.0));
        world.entity_mut(liked).insert(Position(0.0));
        world.entity_mut(liked).remove::<Position>();
        assert_eq!(generation(&world), start);

        world.entity_mut(target).insert(Position(0.0));
        let after_insert = generation(&world);
        assert_ne!(after_insert, start);
        // Same archetype: no change.
        world.entity_mut(target).insert(Position(1.0));
        assert_eq!(generation(&world), after_insert);
        world.entity_mut(target).insert(Sparse(0));
        let after_sparse = generation(&world);
        assert_ne!(after_sparse, after_insert);
        world.entity_mut(target).remove::<Position>();
        let after_remove = generation(&world);
        assert_ne!(after_remove, after_sparse);
        world.despawn(target);
        assert_ne!(generation(&world), after_remove);

        let after_despawn = generation(&world);
        world.despawn(liked);
        world.despawn(plain);
        assert_eq!(generation(&world), after_despawn);
    }

    #[test]
    #[should_panic(expected = "is zero-sized and has no `PairIsTag`")]
    fn traversable_zst_without_pair_is_tag_panics() {
        let mut world = World::new();
        traversable::<Under>(&mut world, false);
    }

    #[test]
    fn traversable_sized_relationship_needs_no_tag() {
        #[derive(Component)]
        struct Weighted(#[expect(dead_code, reason = "only the size matters")] u8);
        let mut world = World::new();
        traversable::<Weighted>(&mut world, false);
        let id = world.register_component::<Weighted>();
        assert!(world.components().is_traversable(id));
    }

    #[test]
    #[should_panic(expected = "cannot gain or lose `Traversable` once a pair of it is registered")]
    fn traversable_after_a_pair_panics() {
        let mut world = World::new();
        let id = world.register_component::<Under>();
        world.entity_mut(id.entity()).insert(PairIsTag);
        let t = world.spawn_empty().id();
        world.spawn_empty().insert_pair(t, Under);
        world.entity_mut(id.entity()).insert(Traversable);
    }

    // 10d: `Up<D, Pair<R>>`.

    /// `Under` is exclusive and traversable. `a(Position 1) <- b <- c(Position 0)`.
    fn pair_hierarchy() -> (World, [Entity; 3]) {
        let mut world = World::new();
        let under = world.register_component::<Under>();
        world
            .entity_mut(under.entity())
            .insert((Exclusive, PairIsTag, Traversable));
        let a = world.spawn(Position(1.0)).id();
        let b = world.spawn_empty().insert_pair(a, Under).id();
        let c = world.spawn(Position(0.0)).insert_pair(b, Under).id();
        (world, [a, b, c])
    }

    type PairUp = (Entity, Up<&'static Position, Pair<Under>>);

    fn pair_sources(world: &World, q: &mut QueryState<PairUp>) -> Vec<(Entity, Entity)> {
        sorted(q.iter(world).map(|(e, p)| (e, p.source())).collect())
    }

    fn rebuilds(q: &QueryState<PairUp>) -> usize {
        q.fetch_state.1.relationship().rebuilds
    }

    #[test]
    fn pair_reads_the_nearest_ancestor() {
        let (mut world, [a, b, c]) = pair_hierarchy();
        let mut q = world.query::<PairUp>();
        assert_eq!(pair_sources(&world, &mut q), sorted(vec![(b, a), (c, a)]));
        world.entity_mut(b).insert(Position(2.0));
        assert_eq!(pair_sources(&world, &mut q), sorted(vec![(b, a), (c, b)]));
        let (_, p) = q.get(&world, c).unwrap();
        assert_eq!(p.0, 2.0);
    }

    #[test]
    fn pair_with_several_targets_takes_the_first_that_resolves() {
        let mut world = World::new();
        traversable::<Near>(&mut world, true);
        let empty = world.spawn_empty().id();
        let x = world.spawn(Position(1.0)).id();
        let y = world.spawn(Position(2.0)).id();
        let e = world
            .spawn_empty()
            .insert_pair(empty, Near)
            .insert_pair(y, Near)
            .insert_pair(x, Near)
            .id();
        let first = world
            .entity(e)
            .archetype()
            .wildcard_pair_records(
                world
                    .components()
                    .relationship_wildcard(world.component_id::<Near>().unwrap())
                    .unwrap(),
            )
            .iter()
            .map(|pair| pair.target)
            .find(|&target| target != empty)
            .unwrap();
        let mut q = world.query::<Up<&Position, Pair<Near>>>();
        assert_eq!(q.get(&world, e).unwrap().source(), first);
    }

    #[test]
    fn pair_cache_follows_changes_to_ancestors() {
        let (mut world, [a, b, c]) = pair_hierarchy();
        let mut q = world.query::<PairUp>();
        assert_eq!(pair_sources(&world, &mut q), sorted(vec![(b, a), (c, a)]));

        world.entity_mut(a).remove::<Position>();
        assert_eq!(pair_sources(&world, &mut q), vec![]);
        world.entity_mut(a).insert(Position(1.0));
        assert_eq!(pair_sources(&world, &mut q), sorted(vec![(b, a), (c, a)]));

        // Reparent the middle node.
        let other = world.spawn(Position(5.0)).id();
        world.entity_mut(b).insert_pair(other, Under);
        assert_eq!(
            pair_sources(&world, &mut q),
            sorted(vec![(b, other), (c, other)])
        );
    }

    #[test]
    fn pair_cache_after_despawning_a_target() {
        for policy in [OnDespawnTarget::Remove, OnDespawnTarget::Despawn] {
            let (mut world, [a, b, c]) = pair_hierarchy();
            let under = world.register_component::<Under>();
            world.entity_mut(under.entity()).insert(policy);
            let mut q = world.query::<PairUp>();
            assert_eq!(pair_sources(&world, &mut q), sorted(vec![(b, a), (c, a)]));
            world.despawn(a);
            assert_eq!(pair_sources(&world, &mut q), vec![], "{policy:?}");
            let alive = world.get_entity(c).is_ok();
            assert_eq!(alive, policy == OnDespawnTarget::Remove);
        }
    }

    #[test]
    #[should_panic]
    fn pair_cache_with_the_panic_policy() {
        let (mut world, [a, ..]) = pair_hierarchy();
        let under = world.register_component::<Under>();
        world
            .entity_mut(under.entity())
            .insert(OnDespawnTarget::Panic);
        world.despawn(a);
    }

    #[test]
    fn pair_cache_survives_a_reused_table() {
        let (mut world, [a, b, c]) = pair_hierarchy();
        let mut q = world.query::<PairUp>();
        assert_eq!(pair_sources(&world, &mut q), sorted(vec![(b, a), (c, a)]));
        let c_table = world.entity(c).archetype().table_id();

        // Despawning `b` frees `c`'s table, and the next new table takes its id.
        world.despawn(b);
        let x = world.spawn(Position(4.0)).id();
        let d = world.spawn_empty().insert_pair(x, Under).id();
        assert_eq!(world.entity(d).archetype().table_id(), c_table);
        assert_eq!(pair_sources(&world, &mut q), vec![(d, x)]);
    }

    #[test]
    fn pair_cache_drops_a_table_freed_without_a_traversal_change() {
        #[derive(Component)]
        struct Likes;

        let (mut world, [a, b, c]) = pair_hierarchy();
        let t = world.spawn_empty().id();
        world.entity_mut(c).insert_pair(t, Likes);
        let mut q = world.query::<PairUp>();
        assert_eq!(pair_sources(&world, &mut q), sorted(vec![(b, a), (c, a)]));
        let c_table = world.entity(c).archetype().table_id();
        let generation = world.archetypes().traversal_generation();

        // `t` and `c` are not targets of `Under`, so only `last_removal` tells the cache that
        // `c`'s table was freed.
        world.despawn(t);
        let x = world.spawn_empty().id();
        let d = world.spawn_empty().insert_pair(x, Under).id();
        assert_eq!(world.entity(d).archetype().table_id(), c_table);
        assert_eq!(world.archetypes().traversal_generation(), generation);
        assert_eq!(pair_sources(&world, &mut q), sorted(vec![(b, a), (c, a)]));
    }

    #[test]
    fn new_archetypes_are_resolved_without_a_rebuild() {
        let (mut world, [a, b, c]) = pair_hierarchy();
        let mut q = world.query::<PairUp>();
        assert_eq!(pair_sources(&world, &mut q), sorted(vec![(b, a), (c, a)]));
        let before = rebuilds(&q);
        // A leaf is not a target: no rebuild.
        let d = world.spawn(Other(1)).insert_pair(b, Under).id();
        assert_eq!(
            pair_sources(&world, &mut q),
            sorted(vec![(b, a), (c, a), (d, a)])
        );
        assert_eq!(rebuilds(&q), before);
        // A target gained a component that `&Position` does not match on: no rebuild.
        world.entity_mut(b).insert(Other(0));
        assert_eq!(
            pair_sources(&world, &mut q),
            sorted(vec![(b, a), (c, a), (d, a)])
        );
        assert_eq!(rebuilds(&q), before);
        // A target gained `Position`: rebuild.
        world.entity_mut(b).insert(Position(2.0));
        assert_eq!(
            pair_sources(&world, &mut q),
            sorted(vec![(b, a), (c, b), (d, b)])
        );
        assert_eq!(rebuilds(&q), before + 1);
    }

    #[test]
    fn only_tracked_changes_to_targets_rebuild() {
        let (mut world, [a, b, c]) = pair_hierarchy();
        let mut q = world.query::<PairUp>();
        let expected = sorted(vec![(b, a), (c, a)]);
        assert_eq!(pair_sources(&world, &mut q), expected);
        let start = rebuilds(&q);

        world.entity_mut(a).insert(Hidden);
        world.entity_mut(b).insert(Sparse(0));
        world.entity_mut(a).remove::<Hidden>();
        assert_eq!(pair_sources(&world, &mut q), expected);
        assert_eq!(rebuilds(&q), start);

        // A pair of `Under` on a target.
        let other = world.spawn(Position(5.0)).id();
        world.entity_mut(b).insert_pair(other, Under);
        assert_eq!(
            pair_sources(&world, &mut q),
            sorted(vec![(b, other), (c, other)])
        );
        assert_eq!(rebuilds(&q), start + 1);

        // A despawned target.
        world.despawn(other);
        assert_eq!(pair_sources(&world, &mut q), vec![]);
        assert!(rebuilds(&q) > start + 1);
    }

    #[test]
    fn filter_ids_are_tracked() {
        let (mut world, [a, b, c]) = pair_hierarchy();
        world.entity_mut(a).insert(Other(0));
        // `Without<Hidden>` only puts `Hidden` in the filters.
        let mut q =
            world.query_filtered::<Entity, Up<(With<Other>, Without<Hidden>), Pair<Under>>>();
        assert_eq!(sorted(q.iter(&world).collect()), sorted(vec![b, c]));
        world.entity_mut(a).insert(Hidden);
        assert_eq!(q.iter(&world).count(), 0);
        world.entity_mut(b).insert(Other(1));
        assert_eq!(q.iter(&world).collect::<Vec<_>>(), vec![c]);
    }

    #[test]
    fn data_that_reads_everything_tracks_every_change() {
        let (mut world, [_, b, _]) = pair_hierarchy();
        let mut q = world.query::<Up<EntityRef, Pair<Under>>>();
        q.update_archetypes(&world);
        let start = q.fetch_state.relationship().rebuilds;
        world.entity_mut(b).insert(Other(0));
        q.update_archetypes(&world);
        assert_eq!(q.fetch_state.relationship().rebuilds, start + 1);
    }

    #[test]
    #[should_panic(expected = "is not `Traversable`")]
    fn pair_without_traversable_panics() {
        let mut world = World::new();
        world.query::<Up<&Position, Pair<Under>>>();
    }

    #[test]
    #[should_panic(expected = "uses sparse-set storage")]
    fn pair_with_sparse_storage_panics() {
        #[derive(Component)]
        #[component(storage = "SparseSet")]
        struct Loose(#[expect(dead_code, reason = "only the size matters")] u8);
        let mut world = World::new();
        world.query::<Up<&Position, Pair<Loose>>>();
    }

    #[test]
    #[should_panic(expected = "has a cycle through")]
    fn pair_cycle_panics() {
        let mut world = World::new();
        traversable::<Near>(&mut world, true);
        let x = world.spawn_empty().id();
        let y = world.spawn_empty().insert_pair(x, Near).id();
        world.entity_mut(x).insert_pair(y, Near);
        world.query::<Up<&Position, Pair<Near>>>();
    }

    #[test]
    #[should_panic(expected = "which traversal terms do not support")]
    fn match_terms_inside_up_panic() {
        #[derive(Component)]
        struct Eats;
        let mut world = World::new();
        world.query::<Up<PairMatch<&Eats>>>();
    }

    #[test]
    fn par_iter_agrees_with_iter() {
        use std::sync::Mutex;
        let (mut world, [a, ..]) = pair_hierarchy();
        for i in 0..50 {
            let mid = world.spawn(Other(i)).insert_pair(a, Under).id();
            world.spawn(Position(0.0)).insert_pair(mid, Under);
        }
        let mut q = world.query::<PairUp>();
        let expected = pair_sources(&world, &mut q);
        let found = Mutex::new(Vec::new());
        q.par_iter(&world).for_each(|(e, p)| {
            found.lock().unwrap().push((e, p.source()));
        });
        assert_eq!(sorted(found.into_inner().unwrap()), expected);
    }

    #[test]
    fn both_kinds_in_one_query() {
        let (mut world, [a, b, c]) = pair_hierarchy();
        let parent = world.spawn(Other(7)).id();
        world.entity_mut(c).insert(ChildOf(parent));
        let mut q = world.query::<(Up<&Other>, Up<&Position, Pair<Under>>)>();
        let (other, position) = q.get(&world, c).unwrap();
        assert_eq!((other.source(), other.0), (parent, 7));
        assert_eq!(position.source(), a);
        assert!(q.get(&world, b).is_err());
    }

    #[test]
    fn pair_filter() {
        let (mut world, [a, b, c]) = pair_hierarchy();
        let mut q = world.query_filtered::<Entity, Up<With<Hidden>, Pair<Under>>>();
        assert_eq!(q.iter(&world).count(), 0);
        world.entity_mut(a).insert(Hidden);
        assert_eq!(sorted(q.iter(&world).collect()), sorted(vec![b, c]));
    }

    static FETCHES: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);

    /// Query data that counts the rows it is fetched for.
    struct CountRows;

    // SAFETY: accesses nothing.
    unsafe impl WorldQuery for CountRows {
        type Fetch<'w> = ();
        type State = ();

        fn shrink_fetch<'wlong: 'wshort, 'wshort>(_: ()) {}

        unsafe fn init_fetch(_: UnsafeWorldCell, _: &(), _: Tick, _: Tick) {}

        const IS_DENSE: bool = true;

        unsafe fn set_archetype(
            _: &mut (),
            _: &(),
            _: ArchetypeId,
            _: &Archetype,
            _: TableId,
            _: &Table,
        ) {
        }

        unsafe fn set_table(_: &mut (), _: &(), _: TableId, _: &Table) {}

        fn update_component_access(_: &(), _: &mut FilteredAccess) {}

        fn init_nested_access(_: &(), _: &mut FilteredAccessSet) -> Result<(), FilteredAccessSet> {
            Ok(())
        }

        fn init_state(_: &mut World) {}

        fn get_state(_: &Components) -> Option<()> {
            Some(())
        }

        fn matches_component_set(_: &(), _: &impl Fn(ComponentId) -> bool) -> bool {
            true
        }

        fn update_archetypes(_: &mut (), _: UnsafeWorldCell) {}
    }

    // SAFETY: accesses nothing.
    unsafe impl QueryData for CountRows {
        const IS_READ_ONLY: bool = true;
        const IS_ARCHETYPAL: bool = true;
        type ReadOnly = Self;
        type Item<'w, 's> = ();

        fn shrink<'wlong: 'wshort, 'wshort, 's>(
            _item: Self::Item<'wlong, 's>,
        ) -> Self::Item<'wshort, 's> {
        }

        unsafe fn fetch<'w, 's>(
            _state: &'s Self::State,
            _fetch: &mut Self::Fetch<'w>,
            _entity: Entity,
            _table_row: TableRow,
        ) -> Option<Self::Item<'w, 's>> {
            FETCHES.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
            Some(())
        }

        fn iter_access(_: &()) -> impl Iterator<Item = EcsAccessType<'_>> {
            iter::empty()
        }
    }

    // SAFETY: accesses nothing.
    unsafe impl IterQueryData for CountRows {}
    // SAFETY: accesses nothing.
    unsafe impl ReadOnlyQueryData for CountRows {}

    #[test]
    fn tables_without_a_source_are_skipped() {
        use core::sync::atomic::Ordering;
        let (mut world, _) = pair_hierarchy();
        // Ten entities in a table under an ancestor chain without `Position`.
        let lone = world.spawn_empty().id();
        for _ in 0..10 {
            world.spawn(Other(0)).insert_pair(lone, Under);
        }
        let mut q = world.query::<(CountRows, Up<&Position, Pair<Under>>)>();
        let mut filtered = world.query_filtered::<CountRows, Up<With<Position>, Pair<Under>>>();
        let mut self_up = world.query::<(CountRows, SelfUp<&Position, Pair<Under>>)>();

        FETCHES.store(0, Ordering::Relaxed);
        assert_eq!(q.iter(&world).count(), 2);
        let mut iter = q.iter(&world);
        let mut by_next = 0;
        while iter.next().is_some() {
            by_next += 1;
        }
        assert_eq!(by_next, 2);
        q.par_iter(&world).for_each(|_| {});
        assert_eq!(filtered.iter(&world).count(), 2);
        // `a` is its own source.
        assert_eq!(self_up.iter(&world).count(), 3);
        // Only the rows of `b` and `c` for the four iterations of `Up`, and `a`, `b` and `c` for
        // `SelfUp`: none of the ten rows without a source.
        assert_eq!(FETCHES.load(Ordering::Relaxed), 4 * 2 + 3);
    }

    // 11: revalidation of the query cache.

    fn table_of(world: &World, entity: Entity) -> TableId {
        world.entity(entity).archetype().table_id()
    }

    fn rematches<D: QueryData, F: QueryFilter>(q: &QueryState<D, F>) -> usize {
        q.rematches
    }

    #[test]
    fn tables_without_a_source_are_not_matched() {
        let (mut world, [a, b, c]) = pair_hierarchy();
        let orphan = world.spawn_empty().id();
        let d = world.spawn(Other(0)).insert_pair(orphan, Under).id();
        let mut q = world.query::<PairUp>();
        q.update_archetypes(&world);
        assert!(!q.matched_tables().any(|t| t == table_of(&world, d)));
        assert!(q.matched_tables().any(|t| t == table_of(&world, c)));
        assert!(matches!(
            q.get(&world, d),
            Err(QueryEntityError::QueryDoesNotMatch(..))
        ));

        world.entity_mut(orphan).insert(Position(4.0));
        assert_eq!(
            pair_sources(&world, &mut q),
            sorted(vec![(b, a), (c, a), (d, orphan)])
        );
        assert!(q.matched_tables().any(|t| t == table_of(&world, d)));
    }

    #[test]
    fn the_source_moves_up_and_down() {
        let (mut world, [a, b, c]) = pair_hierarchy();
        let root = world.spawn(Position(9.0)).id();
        world.entity_mut(a).insert_pair(root, Under);
        let mut q = world.query::<PairUp>();
        assert_eq!(
            pair_sources(&world, &mut q),
            sorted(vec![(a, root), (b, a), (c, a)])
        );
        // The source loses `Position`: the tables move up to the grandparent.
        world.entity_mut(a).remove::<Position>();
        assert_eq!(
            pair_sources(&world, &mut q),
            sorted(vec![(a, root), (b, root), (c, root)])
        );
        // Then nothing is left above: the tables leave the cache.
        world.entity_mut(root).remove::<Position>();
        assert_eq!(pair_sources(&world, &mut q), vec![]);
        assert_eq!(q.matched_tables().count(), 0);
        // A middle node gains `Position`: it becomes the source.
        world.entity_mut(b).insert(Position(2.0));
        assert_eq!(pair_sources(&world, &mut q), vec![(c, b)]);
        assert_eq!(
            q.matched_tables().collect::<Vec<_>>(),
            vec![table_of(&world, c)]
        );
    }

    #[test]
    fn optional_and_self_up_keep_their_tables() {
        let (mut world, [a, b, c]) = pair_hierarchy();
        world.entity_mut(a).remove::<Position>();
        let mut optional = world.query::<(Entity, Option<Up<&Position, Pair<Under>>>)>();
        optional.update_archetypes(&world);
        for e in [b, c] {
            assert!(optional.matched_tables().any(|t| t == table_of(&world, e)));
            assert!(optional.get(&world, e).unwrap().1.is_none());
        }
        // `c` has `Position` and no source; `b` has neither.
        let mut self_up = world.query::<(Entity, SelfUp<&Position, Pair<Under>>)>();
        let lone = world.spawn(Position(5.0)).id();
        let items = sorted(self_up.iter(&world).map(|(e, p)| (e, p.source())).collect());
        assert_eq!(items, sorted(vec![(c, c), (lone, lone)]));
        assert!(!self_up.matched_tables().any(|t| t == table_of(&world, b)));
    }

    #[test]
    fn one_rematch_per_rebuild() {
        let (mut world, [a, b, c]) = pair_hierarchy();
        let mut q = world.query::<PairUp>();
        q.update_archetypes(&world);
        let (rebuilt, rematched) = (rebuilds(&q), rematches(&q));
        // New archetypes and changes that no source depends on.
        world.spawn(Other(1)).insert_pair(b, Under);
        world.entity_mut(a).insert(Hidden);
        world.spawn(Position(0.0));
        q.update_archetypes(&world);
        assert_eq!((rebuilds(&q), rematches(&q)), (rebuilt, rematched));
        // A source changes.
        world.entity_mut(b).insert(Position(2.0));
        q.update_archetypes(&world);
        q.update_archetypes(&world);
        assert_eq!((rebuilds(&q), rematches(&q)), (rebuilt + 1, rematched + 1));
        assert_eq!(q.get(&world, c).unwrap().1.source(), b);
    }

    #[test]
    fn par_iter_agrees_with_iter_after_a_rematch() {
        use std::sync::Mutex;
        let (mut world, [a, ..]) = pair_hierarchy();
        let mut mids = Vec::new();
        for i in 0..50 {
            let mid = world.spawn(Other(i)).insert_pair(a, Under).id();
            world.spawn(Position(0.0)).insert_pair(mid, Under);
            mids.push(mid);
        }
        let mut q = world.query::<PairUp>();
        q.update_archetypes(&world);
        world.entity_mut(a).remove::<Position>();
        world.entity_mut(mids[3]).insert(Position(1.0));
        let expected = pair_sources(&world, &mut q);
        assert_eq!(expected.len(), 1);
        let found = Mutex::new(Vec::new());
        q.par_iter(&world).for_each(|(e, p)| {
            found.lock().unwrap().push((e, p.source()));
        });
        assert_eq!(sorted(found.into_inner().unwrap()), expected);
    }

    #[derive(Resource, Default)]
    struct Sources(Vec<Vec<(Entity, Entity)>>);

    fn record_sources(q: Query<(Entity, Up<&Position, Pair<Under>>)>, mut seen: ResMut<Sources>) {
        seen.0
            .push(sorted(q.iter().map(|(e, p)| (e, p.source())).collect()));
    }

    #[test]
    fn a_system_sees_the_change() {
        let (mut world, [a, b, c]) = pair_hierarchy();
        world.init_resource::<Sources>();
        let mut system = IntoSystem::into_system(record_sources);
        system.initialize(&mut world);
        system.run((), &mut world).unwrap();
        world.entity_mut(a).remove::<Position>();
        system.run((), &mut world).unwrap();
        world.entity_mut(b).insert(Position(2.0));
        system.run((), &mut world).unwrap();
        assert_eq!(
            world.resource::<Sources>().0,
            vec![sorted(vec![(b, a), (c, a)]), vec![], vec![(c, b)]]
        );
    }

    #[test]
    fn pair_cache_after_clear_entities() {
        #[derive(Component)]
        struct Target;

        let mut world = World::new();
        traversable::<Under>(&mut world, true);
        // A component entity as the target: its pairs survive `clear_entities`, and so do the
        // archetypes that hold them.
        let target = world.register_component::<Target>().entity();
        world.entity_mut(target).insert(Position(1.0));
        let x = world.spawn_empty().insert_pair(target, Under).id();
        let mut q = world.query::<PairUp>();
        assert_eq!(pair_sources(&world, &mut q), vec![(x, target)]);

        world.clear_entities();
        // The target is respawned without `Position`, and nothing notes the change.
        let y = world.spawn_empty().insert_pair(target, Under).id();
        assert_eq!(pair_sources(&world, &mut q), vec![]);
        assert!(!q.matched_tables().any(|t| t == table_of(&world, y)));
        world.entity_mut(target).insert(Position(2.0));
        assert_eq!(pair_sources(&world, &mut q), vec![(y, target)]);
    }

    #[test]
    fn despawning_a_target_rebuilds_only_its_relationship() {
        let (mut world, [a, b, c]) = pair_hierarchy();
        traversable::<Near>(&mut world, true);
        let near_target = world.spawn(Position(3.0)).id();
        let holder = world.spawn_empty().insert_pair(near_target, Near).id();
        let mut under = world.query::<PairUp>();
        let mut near = world.query::<(Entity, Up<&Position, Pair<Near>>)>();
        under.update_archetypes(&world);
        near.update_archetypes(&world);
        let under_rebuilds = rebuilds(&under);
        let near_rebuilds = near.fetch_state.1.relationship().rebuilds;

        world.despawn(near_target);
        assert_eq!(
            pair_sources(&world, &mut under),
            sorted(vec![(b, a), (c, a)])
        );
        assert_eq!(near.iter(&world).count(), 0);
        assert!(world.get_entity(holder).is_ok());
        assert_eq!(rebuilds(&under), under_rebuilds);
        assert_eq!(
            near.fetch_state.1.relationship().rebuilds,
            near_rebuilds + 1
        );
    }

    #[test]
    fn freeing_an_unrelated_archetype_keeps_the_cache() {
        #[derive(Component)]
        struct Likes;

        let (mut world, [a, b, c]) = pair_hierarchy();
        let mut q = world.query::<PairUp>();
        q.update_archetypes(&world);
        let (rebuilt, rematched) = (rebuilds(&q), rematches(&q));
        let t = world.spawn_empty().id();
        world.spawn_empty().insert_pair(t, Likes);
        world.despawn(t);
        assert_eq!(pair_sources(&world, &mut q), sorted(vec![(b, a), (c, a)]));
        assert_eq!((rebuilds(&q), rematches(&q)), (rebuilt, rematched));
    }

    #[test]
    fn a_reused_table_slot_is_resolved_again() {
        #[derive(Component)]
        struct Likes;

        // With an update between the free and the reuse, and without.
        for update_between in [true, false] {
            let (mut world, [a, b, c]) = pair_hierarchy();
            let orphan = world.spawn_empty().id();
            // `d` is alone in its table, which has no source.
            let t = world.spawn_empty().id();
            let d = world.spawn(Other(0)).insert_pair(orphan, Under).id();
            world.entity_mut(d).insert_pair(t, Likes);
            world.spawn(Hidden);
            let mut q = world.query::<PairUp>();
            assert_eq!(pair_sources(&world, &mut q), sorted(vec![(b, a), (c, a)]));
            let d_table = table_of(&world, d);
            let rebuilt = rebuilds(&q);

            // Despawning `t` moves `d` out and frees its table, whose slot the next new table
            // takes.
            world.despawn(t);
            if update_between {
                q.update_archetypes(&world);
            }
            let e = world.spawn(Hidden).insert_pair(a, Under).id();
            assert_eq!(table_of(&world, e), d_table);
            assert_eq!(
                pair_sources(&world, &mut q),
                sorted(vec![(b, a), (c, a), (e, a)])
            );
            assert!(q.matched_tables().any(|t| t == d_table));
            assert_eq!(rebuilds(&q), rebuilt);
        }
    }

    #[test]
    fn only_watched_ids_are_counted() {
        let (mut world, [a, ..]) = pair_hierarchy();
        let position = world.register_component::<Position>();
        let hidden = world.register_component::<Hidden>();
        let id = |world: &World, id| world.archetypes().traversal_generations().id(id);
        let (position_before, hidden_before) = (id(&world, position), id(&world, hidden));
        // No traversal term watches anything yet.
        world.entity_mut(a).remove::<Position>().insert(Hidden);
        assert_eq!(id(&world, position), position_before);
        assert_eq!(id(&world, hidden), hidden_before);

        let mut q = world.query::<PairUp>();
        q.update_archetypes(&world);
        world.entity_mut(a).insert(Position(1.0)).remove::<Hidden>();
        assert_ne!(id(&world, position), position_before);
        assert_eq!(id(&world, hidden), hidden_before);
    }

    #[test]
    fn a_state_made_without_the_world_sees_changes() {
        let (mut world, [a, b, c]) = pair_hierarchy();
        let mut q = QueryState::<PairUp>::try_new(&world).unwrap();
        assert_eq!(pair_sources(&world, &mut q), sorted(vec![(b, a), (c, a)]));
        world.entity_mut(b).insert(Position(2.0));
        assert_eq!(pair_sources(&world, &mut q), sorted(vec![(b, a), (c, b)]));
        // Any change to a target rebuilds it.
        let rebuilt = rebuilds(&q);
        world.entity_mut(a).insert(Hidden);
        q.update_archetypes(&world);
        assert_eq!(rebuilds(&q), rebuilt + 1);
    }

    /// The scenario from the STEP 11 plan.
    #[test]
    fn revalidation_scenario() {
        let mut world = World::new();
        traversable::<Under>(&mut world, true);
        traversable::<Near>(&mut world, true);
        let under = world.register_component::<Under>();
        world.entity_mut(under.entity()).insert(Exclusive);
        let a = world.spawn(Position(1.0)).id();
        let b = world.spawn_empty().insert_pair(a, Under).id();
        let c = world.spawn(Position(0.0)).insert_pair(b, Under).id();
        let orphan = world.spawn_empty().id();
        let d = world.spawn(Position(0.0)).insert_pair(orphan, Under).id();

        let mut q = world.query::<PairUp>();
        q.update_archetypes(&world);
        let d_archetype = world.entity(d).archetype().id();
        assert!(!q.matched_archetypes().any(|id| id == d_archetype));
        assert!(matches!(
            q.get(&world, d),
            Err(QueryEntityError::QueryDoesNotMatch(..))
        ));

        world.entity_mut(a).remove::<Position>();
        assert_eq!(q.iter(&world).count(), 0);

        world.entity_mut(a).insert(Position(1.0));
        world.entity_mut(b).insert(Position(2.0));
        assert_eq!(pair_sources(&world, &mut q), sorted(vec![(b, a), (c, b)]));

        world
            .entity_mut(b)
            .remove::<Position>()
            .insert_pair(orphan, Under);
        assert!(q.iter(&world).all(|(e, _)| e != c));

        let x = world.spawn_empty().id();
        world.spawn_empty().insert_pair(x, Near);
        q.update_archetypes(&world);
        let (rebuilt, rematched) = (rebuilds(&q), rematches(&q));
        world.despawn(x);
        q.update_archetypes(&world);
        assert_eq!((rebuilds(&q), rematches(&q)), (rebuilt, rematched));
    }

    // 10e: `SelfUp`.

    #[test]
    fn self_up_cascades() {
        let mut world = World::new();
        let root = world.spawn(Style(1)).id();
        let mid = world.spawn(ChildOf(root)).id();
        let styled = world.spawn((Style(2), ChildOf(mid))).id();
        let leaf = world.spawn(ChildOf(styled)).id();
        let unstyled_root = world.spawn_empty().id();
        world.spawn(ChildOf(unstyled_root));

        let mut q = world.query::<(Entity, SelfUp<&Style>)>();
        let items = sorted(q.iter(&world).map(|(e, s)| (e, s.source(), s.0)).collect());
        assert_eq!(
            items,
            sorted(vec![
                (root, root, 1),
                (mid, root, 1),
                (styled, styled, 2),
                (leaf, styled, 2),
            ])
        );
    }

    #[test]
    fn self_up_with_pairs() {
        let (mut world, [a, b, c]) = pair_hierarchy();
        let mut q = world.query::<(Entity, SelfUp<&Position, Pair<Under>>)>();
        let items = sorted(q.iter(&world).map(|(e, p)| (e, p.source())).collect());
        assert_eq!(items, sorted(vec![(a, a), (b, a), (c, c)]));
    }

    #[test]
    fn self_up_filter() {
        let mut world = World::new();
        let root = world.spawn(Hidden).id();
        let child = world.spawn(ChildOf(root)).id();
        world.spawn_empty();
        let mut q = world.query_filtered::<Entity, SelfUp<With<Hidden>>>();
        assert_eq!(sorted(q.iter(&world).collect()), sorted(vec![root, child]));
    }

    #[test]
    #[should_panic]
    fn self_up_with_mut_data_panics() {
        let mut world = World::new();
        world.query::<(&mut Style, SelfUp<&Style>)>();
    }

    #[test]
    fn self_up_conflicts_with_a_writer() {
        let mut world = World::new();
        let mut reader = IntoSystem::into_system(|_: Query<SelfUp<&Style>>| {});
        let mut writer = IntoSystem::into_system(|_: Query<&mut Style>| {});
        let mut other = IntoSystem::into_system(|_: Query<&mut Other>| {});
        let reader = reader.initialize(&mut world);
        let writer = writer.initialize(&mut world);
        let other = other.initialize(&mut world);
        assert!(!reader.is_compatible(&writer));
        assert!(reader.is_compatible(&other));
    }

    #[test]
    fn in_a_system() {
        let (mut world, _) = hierarchy();
        let sum = world
            .run_system_once(|q: Query<(&Position, Up<&Position>)>| {
                q.iter().map(|(p, up)| p.0 * up.0).sum::<f32>()
            })
            .unwrap();
        assert_eq!(sum, 3.0);
    }
}
