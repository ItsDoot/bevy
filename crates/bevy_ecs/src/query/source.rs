//! Query terms that read from an entity other than the one being iterated.
//!
//! [`Src<D>`] runs the query data or filter `D` on a fixed entity, its *source*, given to
//! [`QueryBuilder::source`] when the query is built. Every item sees the same value:
//!
//! ```
//! # use bevy_ecs::{prelude::*, query::Src};
//! #[derive(Component)]
//! struct Position(f32);
//! #[derive(Component)]
//! struct TimeOfDay {
//!     hour: u8,
//! }
//!
//! let mut world = World::new();
//! let game = world.spawn(TimeOfDay { hour: 6 }).id();
//! world.spawn(Position(0.0));
//! world.spawn(Position(1.0));
//!
//! let mut query = QueryBuilder::<(&Position, Src<&TimeOfDay>)>::new(&mut world)
//!     .source(game)
//!     .build();
//! for (position, time) in query.iter(&world) {
//!     // `time` derefs to the `TimeOfDay` on `game`.
//!     assert_eq!(time.hour, 6);
//!     assert_eq!(time.source(), game);
//! }
//! ```
//!
//! If the source lacks the data, or is not spawned, the query yields nothing.
//! `Option<Src<D>>` yields `None` for the field instead. As a filter, `Src<F>` keeps every
//! entity or none: `Src<Without<Paused>>` yields nothing while the source has `Paused`, and
//! `Src<Changed<T>>` yields results only on runs where the source's `T` changed.
//!
//! [`Singleton<D>`] is a `Src` whose source is the entity of a resource `R`, where `R` is stored
//! (see [`IsResource`](crate::resource::IsResource)). It needs no builder.
//!
//! # When to use it
//!
//! - A [`Res`](crate::system::Res) or [`Single`](crate::system::Single) parameter reads the
//!   value once, outside the loop. Use one of them when the value doesn't need to be part of
//!   the query item, or when the source can't be named when the query is built.
//! - A [`NestedQuery`](crate::query::NestedQuery) can read any entity, chosen per item.
//! - `Src` puts the value in the item, from an entity fixed when the query is built, and makes
//!   the query yield nothing when the source lacks it.
//! - [`Up`](crate::query::Up) puts in the item the value of the nearest ancestor that has it,
//!   chosen per entity by following a relationship.
//!
//! # Mutable access
//!
//! `Src<&mut T>` gives every item a [`Mut`](crate::world::Mut) to the same value, so only one
//! item may be alive at a time. Such queries are not [`IterQueryData`]: they have no
//! [`Iterator`], and are read through [`QueryIter::fetch_next`](crate::query::QueryIter::fetch_next),
//! [`Query::get_mut`](crate::system::Query::get_mut) or
//! [`Query::single_mut`](crate::system::Query::single_mut):
//!
//! ```
//! # use bevy_ecs::{prelude::*, query::Src};
//! # #[derive(Component)]
//! # struct Position(f32);
//! # #[derive(Component)]
//! # struct TimeOfDay { hour: u8 }
//! # let mut world = World::new();
//! # let game = world.spawn(TimeOfDay { hour: 6 }).id();
//! # world.spawn(Position(0.0));
//! let mut query = QueryBuilder::<(&Position, Src<&mut TimeOfDay>)>::new(&mut world)
//!     .source(game)
//!     .build();
//! let mut iter = query.iter_mut(&mut world);
//! while let Some((_, mut time)) = iter.fetch_next() {
//!     time.hour += 1;
//! }
//! ```
//!
//! # Access
//!
//! The access of a `Src` term is registered as access to other entities, like that of a
//! `NestedQuery`. It has no default query filters, so `Src<&T>` conflicts with `&mut T` in the
//! same query or in a parallel system. `Singleton` registers the access of a `Res`.
//!
//! Queries with a required `Src` term are not [`ArchetypeQueryData`], so they have no
//! [`ExactSizeIterator`], and they cannot be transmuted or joined.
//!
//! [`ArchetypeQueryData`]: crate::query::ArchetypeQueryData
//! [`QueryBuilder::source`]: crate::query::QueryBuilder::source

use crate::{
    archetype::{Archetype, ArchetypeId},
    change_detection::Tick,
    component::{ComponentId, Components, DeleteLock, Mutable, IS_COMPONENT, IS_RESOURCE},
    entity::{Entity, EntityLocation},
    query::{
        access_iter::EcsAccessType, Added, Changed, FilteredAccess, FilteredAccessSet, Has,
        IterQueryData, QueryData, QueryFilter, ReadOnlyQueryData, ReleaseStateQueryData,
        SingleEntityQueryData, With, Without, WorldQuery,
    },
    resource::Resource,
    storage::{Table, TableId, TableRow},
    world::{unsafe_world_cell::UnsafeWorldCell, Mut, Ref, World},
};
use alloc::vec::Vec;
use bevy_utils::prelude::DebugName;
use core::{
    fmt, iter,
    marker::PhantomData,
    ops::{Deref, DerefMut},
};

/// Runs the query data or filter `D` on a fixed entity, the *source*, instead of the entity
/// being iterated. See the [module docs](self).
///
/// The source is given by [`QueryBuilder::source`](crate::query::QueryBuilder::source), in term
/// order. Building the query any other way panics.
///
/// As query data, `D` is any [`SingleEntityQueryData`], and the item is a [`Sourced`] holding
/// `D`'s item. As a filter, `D` is any [`QueryFilter`].
///
/// # Panics
///
/// Creating the query state panics if the term has no source, or if `D` holds wildcard match
/// terms such as [`PairMatch`](crate::query::PairMatch).
pub struct Src<D>(PhantomData<D>);

/// The item of a [`Src`] term: `D`'s item, read from the entity [`source`](Self::source).
///
/// Derefs to the inner item.
#[derive(Clone, Copy)]
pub struct Sourced<I> {
    pub(crate) source: Entity,
    pub(crate) item: I,
}

impl<I> Sourced<I> {
    /// The entity the item was read from.
    #[inline]
    pub fn source(&self) -> Entity {
        self.source
    }

    /// Returns the inner item.
    #[inline]
    pub fn into_inner(self) -> I {
        self.item
    }
}

impl<I> Deref for Sourced<I> {
    type Target = I;

    #[inline]
    fn deref(&self) -> &I {
        &self.item
    }
}

impl<I> DerefMut for Sourced<I> {
    #[inline]
    fn deref_mut(&mut self) -> &mut I {
        &mut self.item
    }
}

impl<I: fmt::Debug> fmt::Debug for Sourced<I> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Sourced")
            .field("source", &self.source)
            .field("item", &self.item)
            .finish()
    }
}

/// The [`WorldQuery::State`] of [`Src`] and [`Singleton`].
pub struct SrcState<S> {
    /// `None` until [`WorldQuery::init_sources`] runs.
    source: Option<Entity>,
    inner: S,
    /// The access of the inner term, registered as access to other entities.
    access: FilteredAccess,
    /// Whether the source must be a resource entity.
    resource: bool,
    /// The query's own delete lock covers only its access to the current entity.
    _delete_lock: DeleteLock,
}

impl<S> SrcState<S> {
    fn new<D: WorldQuery<State = S>>(
        components: &Components,
        mut inner: S,
        source: Option<Entity>,
        resource: bool,
    ) -> Self {
        let mut access = nested_term_access::<D>(&mut inner, "fixed-source terms");
        if resource {
            access.and_with(IS_RESOURCE);
            access.and_with(IS_COMPONENT);
        }
        Self {
            source,
            inner,
            _delete_lock: DeleteLock::new(components, &access),
            access,
            resource,
        }
    }

    /// The source entity, once given.
    pub fn source(&self) -> Option<Entity> {
        self.source
    }
}

/// Returns the access of the term `D`, run on another entity by a term of the kind `kind`.
///
/// # Panics
///
/// Panics if `D` holds wildcard match terms.
pub(crate) fn nested_term_access<D: WorldQuery>(
    state: &mut D::State,
    kind: &str,
) -> FilteredAccess {
    let mut terms = Vec::new();
    D::init_match_terms(state, &mut terms);
    assert!(
        terms.is_empty(),
        "`{}` holds wildcard match terms, which {kind} do not support",
        DebugName::type_name::<D>()
    );
    let mut access = FilteredAccess::default();
    D::update_component_access(state, &mut access);
    access
}

/// Runs the query data or filter `D` on one entity other than the current one: the *source*.
///
/// This is the [`WorldQuery::Fetch`] of [`Src`] and [`Singleton`], whose source is fixed, and the
/// part of the fetch of the traversal terms [`Up`](crate::query::Up) and
/// [`SelfUp`](crate::query::SelfUp) that reads from the ancestor they found.
#[doc(hidden)]
pub struct SourceFetch<'w, D: WorldQuery> {
    world: UnsafeWorldCell<'w>,
    pub(crate) inner: D::Fetch<'w>,
    /// The source and its row, if the source matches the inner term.
    target: Option<(Entity, TableRow)>,
    /// The archetype `inner` was last set to with [`WorldQuery::set_archetype`].
    archetype: Option<ArchetypeId>,
    /// The entity whose walk up a relationship found `target`, if `target` was found that way.
    /// Traversal terms use it to skip the walk for the next sibling.
    pub(crate) walked_from: Option<Entity>,
}

impl<D: WorldQuery> Clone for SourceFetch<'_, D> {
    fn clone(&self) -> Self {
        Self {
            world: self.world,
            inner: self.inner.clone(),
            target: self.target,
            archetype: self.archetype,
            walked_from: self.walked_from,
        }
    }
}

impl<'w, D: WorldQuery> SourceFetch<'w, D> {
    /// Creates a fetch that points at no source.
    ///
    /// # Safety
    ///
    /// As [`WorldQuery::init_fetch`] for `D`, with the access of `D` registered as nested access.
    #[inline]
    pub(crate) unsafe fn new(
        world: UnsafeWorldCell<'w>,
        state: &D::State,
        last_run: Tick,
        this_run: Tick,
    ) -> Self {
        Self {
            world,
            // SAFETY: Upheld by the caller.
            inner: unsafe { D::init_fetch(world, state, last_run, this_run) },
            target: None,
            archetype: None,
            walked_from: None,
        }
    }

    pub(crate) fn shrink<'wshort>(self) -> SourceFetch<'wshort, D>
    where
        'w: 'wshort,
    {
        SourceFetch {
            world: self.world,
            inner: D::shrink_fetch(self.inner),
            target: self.target,
            archetype: self.archetype,
            walked_from: self.walked_from,
        }
    }

    /// The world the fetch reads from.
    #[inline]
    pub(crate) fn world(&self) -> UnsafeWorldCell<'w> {
        self.world
    }

    /// The source, if the fetch points at one.
    #[inline]
    pub(crate) fn source(&self) -> Option<Entity> {
        self.target.map(|(source, _)| source)
    }

    /// Points at no source.
    #[inline]
    pub(crate) fn clear(&mut self) {
        self.target = None;
        self.walked_from = None;
    }

    /// Forgets the archetype the inner fetch was set to, after the caller set it to another
    /// storage itself.
    #[inline]
    pub(crate) fn forget_archetype(&mut self) {
        self.clear();
        self.archetype = None;
    }

    /// Points at `entity` if it is spawned and its archetype matches `D`. Returns whether it
    /// does; if not, the fetch points at no source.
    ///
    /// # Safety
    ///
    /// - `state` must be the state the fetch was created with, from the world of the fetch.
    /// - Reading `D` on `entity`, when it matches, must be covered by the nested access.
    #[inline]
    pub(crate) unsafe fn point_at(&mut self, state: &D::State, entity: Entity) -> bool {
        let Ok(location) = self.world.entities().get_spawned(entity) else {
            self.clear();
            return false;
        };
        let archetype: &'w Archetype = &self.world.archetypes()[location.archetype_id];
        // SAFETY: Upheld by the caller.
        unsafe { self.point_at_location(state, entity, location, archetype) }
    }

    /// Points at `entity`, at `location` in `archetype`, if `archetype` matches `D`. Returns
    /// whether it does; if not, the fetch points at no source.
    ///
    /// # Safety
    ///
    /// - As [`Self::point_at`].
    /// - `location` must be the location of the spawned `entity`, and `archetype` its archetype.
    #[inline]
    pub(crate) unsafe fn point_at_location(
        &mut self,
        state: &D::State,
        entity: Entity,
        location: EntityLocation,
        archetype: &'w Archetype,
    ) -> bool {
        self.walked_from = None;
        if !D::matches_component_set(state, &|id| archetype.matches_id(id)) {
            self.target = None;
            return false;
        }
        // No structural change happens while a fetch is alive, so the inner fetch is still set
        // to the archetype and table if the id is the same.
        if self.archetype != Some(location.archetype_id) {
            // SAFETY: Only the table's metadata and columns registered in the nested access are
            // read.
            let table: &'w Table = unsafe { &self.world.storages().tables[location.table_id] };
            // SAFETY:
            // - The archetype and table are the source's, from the world `state` was created in.
            // - `D` matches the archetype.
            // - `state` is the state `inner` was initialized with.
            unsafe {
                D::set_archetype(
                    &mut self.inner,
                    state,
                    location.archetype_id,
                    archetype,
                    location.table_id,
                    table,
                );
            }
            self.archetype = Some(location.archetype_id);
        }
        self.target = Some((entity, location.table_row));
        true
    }

    /// Fetches `D` from the source.
    ///
    /// # Safety
    ///
    /// - `state` must be the state the fetch was created with.
    /// - The caller must have the access to the source that `D` reads, and if `D` is not
    ///   read-only, no other item of `D` for the source may be alive.
    #[inline(always)]
    pub(crate) unsafe fn fetch<'s>(
        &mut self,
        state: &'s D::State,
    ) -> Option<Sourced<D::Item<'w, 's>>>
    where
        D: QueryData,
    {
        let (source, row) = self.target?;
        // SAFETY: `point_at_location` set the inner fetch to the source's archetype and table,
        // and `source` and `row` are in them. The rest is upheld by the caller.
        unsafe { D::fetch(state, &mut self.inner, source, row) }
            .map(|item| Sourced { source, item })
    }

    /// Runs the filter `D` on the source. Returns `false` if there is none.
    ///
    /// # Safety
    ///
    /// As [`Self::fetch`].
    #[inline(always)]
    pub(crate) unsafe fn filter_fetch(&mut self, state: &D::State) -> bool
    where
        D: QueryFilter,
    {
        let Some((source, row)) = self.target else {
            return false;
        };
        // SAFETY: As in `fetch`.
        unsafe { D::filter_fetch(state, &mut self.inner, source, row) }
    }
}

// SAFETY:
// - `update_component_access` adds nothing: `fetch` and `filter_fetch` don't access the current
//   entity. Everything is read from the source, and that access is registered in
//   `init_nested_access`, along with any nested access of `D`.
// - `init_fetch` reads from the source only if `D::matches_component_set` holds for its
//   archetype, so the `With` filters of `D` in the nested access are sound.
// - `matches_component_set` always returns `true` and no filters are added.
unsafe impl<D: WorldQuery> WorldQuery for Src<D> {
    type Fetch<'w> = SourceFetch<'w, D>;
    type State = SrcState<D::State>;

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
        // SAFETY: The invariants are upheld by the caller. The access of `D` is part of the
        // nested access.
        let mut fetch = unsafe { SourceFetch::new(world, &state.inner, last_run, this_run) };
        let Some(source) = state.source else {
            return fetch;
        };
        let Ok(location) = world.entities().get_spawned(source) else {
            return fetch;
        };
        let archetype: &'w Archetype = &world.archetypes()[location.archetype_id];
        if state.resource && !archetype.contains(IS_RESOURCE) {
            return fetch;
        }
        // SAFETY: `location` is the source's, and the access of `D` is part of the nested
        // access.
        unsafe { fetch.point_at_location(&state.inner, source, location, archetype) };
        fetch
    }

    // The fetch ignores the current storage.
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

    fn update_component_access(_state: &Self::State, _access: &mut FilteredAccess) {
        // This performs no access on the current entity.
        // Access to the source is registered in `init_nested_access`.
    }

    fn init_nested_access(
        state: &Self::State,
        component_access_set: &mut FilteredAccessSet,
    ) -> Result<(), FilteredAccessSet> {
        component_access_set.try_add(state.access.clone())?;
        D::init_nested_access(&state.inner, component_access_set)
    }

    fn init_state(world: &mut World) -> Self::State {
        let inner = D::init_state(world);
        SrcState::new::<D>(world.components(), inner, None, false)
    }

    fn get_state(components: &Components) -> Option<Self::State> {
        let inner = D::get_state(components)?;
        Some(SrcState::new::<D>(components, inner, None, false))
    }

    fn matches_component_set(
        _state: &Self::State,
        _set_contains_id: &impl Fn(ComponentId) -> bool,
    ) -> bool {
        true
    }

    fn update_archetypes(state: &mut Self::State, world: UnsafeWorldCell) {
        D::update_archetypes(&mut state.inner, world);
    }

    fn init_sources(state: &mut Self::State, sources: &mut &[Entity]) {
        let Some((&source, rest)) = sources.split_first() else {
            panic!(
                "`{}` has no source; build the query with `QueryBuilder::source`",
                DebugName::type_name::<Self>()
            );
        };
        state.source = Some(source);
        *sources = rest;
        D::init_sources(&mut state.inner, sources);
    }

    #[inline]
    fn matches_nothing(fetch: &Self::Fetch<'_>) -> bool {
        fetch.target.is_none() || D::matches_nothing(&fetch.inner)
    }
}

// SAFETY:
// - `Self::ReadOnly` runs `D::ReadOnly` on the same source, a subset of the access of `D`, and
//   matches the same archetypes: all of them.
// - `IS_READ_ONLY` iff `D::IS_READ_ONLY` iff `D: ReadOnlyQueryData` iff `Self: ReadOnlyQueryData`.
unsafe impl<D: SingleEntityQueryData<ReadOnly: SingleEntityQueryData>> QueryData for Src<D> {
    const IS_READ_ONLY: bool = D::IS_READ_ONLY;
    // `fetch` returns `None` when the source doesn't match.
    const IS_ARCHETYPAL: bool = false;
    type ReadOnly = Src<D::ReadOnly>;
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
        _entity: Entity,
        _table_row: TableRow,
    ) -> Option<Self::Item<'w, 's>> {
        // SAFETY:
        // - `init_fetch` pointed the fetch at the source.
        // - The access of `D` is registered in `init_nested_access`.
        // - If `D` is not read-only, then `Self` is not `IterQueryData`, so no other item of
        //   this query is alive.
        unsafe { fetch.fetch(&state.inner) }
    }

    fn iter_access(_state: &Self::State) -> impl Iterator<Item = EcsAccessType<'_>> {
        // This performs no access on the current entity.
        // Access to the source is registered in `init_nested_access`.
        iter::empty()
    }
}

// SAFETY: All access is through `D`, which is read-only.
unsafe impl<D: ReadOnlyQueryData + SingleEntityQueryData> ReadOnlyQueryData for Src<D> {}

// SAFETY: All access is through `D`, which is read-only, so items for different entities may
// alias. Mutable `D` must not be `IterQueryData`: every item would alias the same value.
unsafe impl<D: ReadOnlyQueryData + SingleEntityQueryData> IterQueryData for Src<D> {}

impl<D: ReleaseStateQueryData + SingleEntityQueryData<ReadOnly: SingleEntityQueryData>>
    ReleaseStateQueryData for Src<D>
{
    fn release_state<'w>(item: Self::Item<'w, '_>) -> Self::Item<'w, 'static> {
        Sourced {
            source: item.source,
            item: D::release_state(item.item),
        }
    }
}

// SAFETY: `filter_fetch` reads only through `F`, from the source, and that access is registered
// in `init_nested_access`.
unsafe impl<F: QueryFilter> QueryFilter for Src<F> {
    const IS_ARCHETYPAL: bool = false;

    #[inline]
    unsafe fn filter_table(state: &Self::State, fetch: &mut Self::Fetch<'_>) -> bool {
        // SAFETY: If the source matched, `init_fetch` called `set_archetype` on the inner fetch.
        fetch.target.is_some() && unsafe { F::filter_table(&state.inner, &mut fetch.inner) }
    }

    #[inline(always)]
    unsafe fn filter_fetch(
        state: &Self::State,
        fetch: &mut Self::Fetch<'_>,
        _entity: Entity,
        _table_row: TableRow,
    ) -> bool {
        // SAFETY: `init_fetch` pointed the fetch at the source, and the access of `F` is
        // registered in `init_nested_access`.
        unsafe { fetch.filter_fetch(&state.inner) }
    }
}

mod sealed {
    pub trait Sealed {}
}

/// A query term on a single resource, for use in [`Singleton`].
///
/// Implemented for `&R`, [`Ref<R>`], `&mut R`, [`Mut<R>`], [`Has<R>`], and the filters
/// [`With<R>`], [`Without<R>`], [`Changed<R>`] and [`Added<R>`], where `R` is a [`Resource`].
pub trait SingletonTerm: WorldQuery + sealed::Sealed {
    /// The resource the term reads.
    type Resource: Resource;
}

macro_rules! impl_singleton_term {
    ($(<$($lt:lifetime,)? $r:ident $(: $bound:path)?> $ty:ty),* $(,)?) => {
        $(
            impl<$($lt,)? $r: Resource $(+ $bound)?> sealed::Sealed for $ty {}

            impl<$($lt,)? $r: Resource $(+ $bound)?> SingletonTerm for $ty {
                type Resource = $r;
            }
        )*
    };
}

impl_singleton_term!(
    <'a, R> &'a R,
    <'a, R> Ref<'a, R>,
    <'a, R: crate::component::Component<Mutability = Mutable>> &'a mut R,
    <'a, R: crate::component::Component<Mutability = Mutable>> Mut<'a, R>,
    <R> Has<R>,
    <R> With<R>,
    <R> Without<R>,
    <R> Changed<R>,
    <R> Added<R>,
);

/// Runs the query data or filter `D` on the entity of a resource `R`: a [`Src`] whose source is
/// derived from the type. It needs no builder.
///
/// `D` is a [`SingletonTerm`], such as `&R` or `Changed<R>`. The item is a [`Sourced`], which
/// derefs to `D`'s item.
///
/// ```
/// # use bevy_ecs::{prelude::*, query::Singleton};
/// #[derive(Component)]
/// struct Position(f32);
/// #[derive(Resource)]
/// struct Gravity(f32);
///
/// let mut world = World::new();
/// world.insert_resource(Gravity(9.8));
/// world.spawn(Position(0.0));
///
/// let mut query = world.query::<(&Position, Singleton<&Gravity>)>();
/// let (_, gravity) = query.single(&world).unwrap();
/// assert_eq!(gravity.0, 9.8);
/// ```
///
/// If the resource does not exist, the query yields nothing; `Option<Singleton<&R>>` yields
/// `None` instead. The term registers the access of a [`Res<R>`](crate::system::Res) or
/// [`ResMut<R>`](crate::system::ResMut), so it conflicts with them, but not with ordinary
/// queries.
pub struct Singleton<D>(PhantomData<D>);

impl<D: SingletonTerm> Singleton<D> {
    fn new_state(components: &Components, inner: D::State, id: ComponentId) -> SrcState<D::State> {
        SrcState::new::<D>(components, inner, Some(id.entity()), true)
    }
}

// SAFETY: Defers to `Src<D>`, whose safety does not depend on how the source is chosen. The
// nested access adds `With` filters for `IsResource` and `IsComponent`, and `init_fetch` reads
// from the source only if it has both: it has `IsComponent` because it is the entity of a
// component id, and `IsResource` is checked.
unsafe impl<D: SingletonTerm> WorldQuery for Singleton<D> {
    type Fetch<'w> = SourceFetch<'w, D>;
    type State = SrcState<D::State>;

    fn shrink_fetch<'wlong: 'wshort, 'wshort>(fetch: Self::Fetch<'wlong>) -> Self::Fetch<'wshort> {
        <Src<D> as WorldQuery>::shrink_fetch(fetch)
    }

    #[inline]
    unsafe fn init_fetch<'w, 's>(
        world: UnsafeWorldCell<'w>,
        state: &'s Self::State,
        last_run: Tick,
        this_run: Tick,
    ) -> Self::Fetch<'w> {
        // SAFETY: The invariants are upheld by the caller.
        unsafe { <Src<D> as WorldQuery>::init_fetch(world, state, last_run, this_run) }
    }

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
        state: &Self::State,
        component_access_set: &mut FilteredAccessSet,
    ) -> Result<(), FilteredAccessSet> {
        <Src<D> as WorldQuery>::init_nested_access(state, component_access_set)
    }

    fn init_state(world: &mut World) -> Self::State {
        let inner = D::init_state(world);
        let id = world.register_component::<D::Resource>();
        Self::new_state(world.components(), inner, id)
    }

    fn get_state(components: &Components) -> Option<Self::State> {
        let inner = D::get_state(components)?;
        let id = components.component_id::<D::Resource>()?;
        Some(Self::new_state(components, inner, id))
    }

    fn matches_component_set(
        _state: &Self::State,
        _set_contains_id: &impl Fn(ComponentId) -> bool,
    ) -> bool {
        true
    }

    fn update_archetypes(state: &mut Self::State, world: UnsafeWorldCell) {
        <Src<D> as WorldQuery>::update_archetypes(state, world);
    }

    #[inline]
    fn matches_nothing(fetch: &Self::Fetch<'_>) -> bool {
        <Src<D> as WorldQuery>::matches_nothing(fetch)
    }
}

// SAFETY: Defers to `Src<D>`.
unsafe impl<D: SingletonTerm + SingleEntityQueryData<ReadOnly: SingletonTerm + SingleEntityQueryData>>
    QueryData for Singleton<D>
{
    const IS_READ_ONLY: bool = D::IS_READ_ONLY;
    const IS_ARCHETYPAL: bool = false;
    type ReadOnly = Singleton<D::ReadOnly>;
    type Item<'w, 's> = Sourced<D::Item<'w, 's>>;

    fn shrink<'wlong: 'wshort, 'wshort, 's>(
        item: Self::Item<'wlong, 's>,
    ) -> Self::Item<'wshort, 's> {
        <Src<D> as QueryData>::shrink(item)
    }

    #[inline(always)]
    unsafe fn fetch<'w, 's>(
        state: &'s Self::State,
        fetch: &mut Self::Fetch<'w>,
        entity: Entity,
        table_row: TableRow,
    ) -> Option<Self::Item<'w, 's>> {
        // SAFETY: The invariants are upheld by the caller.
        unsafe { <Src<D> as QueryData>::fetch(state, fetch, entity, table_row) }
    }

    fn iter_access(_state: &Self::State) -> impl Iterator<Item = EcsAccessType<'_>> {
        iter::empty()
    }
}

// SAFETY: All access is through `D`, which is read-only.
unsafe impl<D: SingletonTerm + ReadOnlyQueryData + SingleEntityQueryData> ReadOnlyQueryData
    for Singleton<D>
{
}

// SAFETY: All access is through `D`, which is read-only.
unsafe impl<D: SingletonTerm + ReadOnlyQueryData + SingleEntityQueryData> IterQueryData
    for Singleton<D>
{
}

impl<
        D: SingletonTerm
            + ReleaseStateQueryData
            + SingleEntityQueryData<ReadOnly: SingletonTerm + SingleEntityQueryData>,
    > ReleaseStateQueryData for Singleton<D>
{
    fn release_state<'w>(item: Self::Item<'w, '_>) -> Self::Item<'w, 'static> {
        <Src<D> as ReleaseStateQueryData>::release_state(item)
    }
}

// SAFETY: Defers to `Src<F>`.
unsafe impl<F: SingletonTerm + QueryFilter> QueryFilter for Singleton<F> {
    const IS_ARCHETYPAL: bool = false;

    #[inline]
    unsafe fn filter_table(state: &Self::State, fetch: &mut Self::Fetch<'_>) -> bool {
        // SAFETY: The invariants are upheld by the caller.
        unsafe { <Src<F> as QueryFilter>::filter_table(state, fetch) }
    }

    #[inline(always)]
    unsafe fn filter_fetch(
        state: &Self::State,
        fetch: &mut Self::Fetch<'_>,
        entity: Entity,
        table_row: TableRow,
    ) -> bool {
        // SAFETY: The invariants are upheld by the caller.
        unsafe { <Src<F> as QueryFilter>::filter_fetch(state, fetch, entity, table_row) }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        prelude::*,
        query::{PairFirst, PairMatch, Pairs},
        system::{ParamBuilder, QueryParamBuilder, RunSystemOnce, SystemParamBuilder},
    };
    use alloc::{vec, vec::Vec};
    use core::sync::atomic::{AtomicUsize, Ordering};

    #[derive(Component, Debug, PartialEq)]
    struct Position(f32);

    #[derive(Component, Debug, PartialEq)]
    struct TimeOfDay {
        hour: u8,
    }

    #[derive(Component)]
    struct Paused;

    #[derive(Component, Debug, PartialEq)]
    #[component(storage = "SparseSet")]
    struct Sparse(u32);

    #[derive(Component, Debug, PartialEq)]
    struct Other(u32);

    #[derive(Resource, Debug, PartialEq)]
    struct Gravity(f32);

    fn setup() -> (World, Entity) {
        let mut world = World::new();
        let game = world.spawn(TimeOfDay { hour: 6 }).id();
        world.spawn(Position(0.0));
        world.spawn(Position(1.0));
        (world, game)
    }

    #[test]
    fn reads_the_source_for_every_item() {
        let (mut world, game) = setup();
        let mut q = QueryBuilder::<(&Position, Src<&TimeOfDay>)>::new(&mut world)
            .source(game)
            .build();
        let items: Vec<_> = q.iter(&world).collect();
        assert_eq!(items.len(), 2);
        for (_, time) in items {
            assert_eq!(time.hour, 6);
            assert_eq!(time.source(), game);
            assert_eq!(time.into_inner(), &TimeOfDay { hour: 6 });
        }
    }

    #[test]
    fn missing_data_on_the_source_yields_nothing() {
        let (mut world, game) = setup();
        let e = world.spawn(Position(2.0)).id();
        let mut q = QueryBuilder::<(&Position, Src<&TimeOfDay>)>::new(&mut world)
            .source(game)
            .build();
        let mut optional = QueryBuilder::<(&Position, Option<Src<&TimeOfDay>>)>::new(&mut world)
            .source(game)
            .build();
        assert_eq!(q.iter(&world).count(), 3);
        assert!(q.get(&world, e).is_ok());

        world.entity_mut(game).remove::<TimeOfDay>();
        assert_eq!(q.iter(&world).count(), 0);
        assert!(q.get(&world, e).is_err());
        assert_eq!(optional.iter(&world).count(), 3);
        assert!(optional.iter(&world).all(|(_, time)| time.is_none()));

        world.entity_mut(game).insert(TimeOfDay { hour: 7 });
        assert_eq!(q.iter(&world).count(), 3);
        world.despawn(game);
        assert_eq!(q.iter(&world).count(), 0);
        assert!(q.get(&world, e).is_err());
        assert!(optional.iter(&world).all(|(_, time)| time.is_none()));
    }

    #[test]
    fn follows_the_source_to_a_new_archetype() {
        let (mut world, game) = setup();
        let mut q = QueryBuilder::<(&Position, Src<&TimeOfDay>)>::new(&mut world)
            .source(game)
            .build();
        assert!(q.iter(&world).all(|(_, time)| time.hour == 6));
        world.entity_mut(game).insert(Other(0));
        world.entity_mut(game).get_mut::<TimeOfDay>().unwrap().hour = 9;
        assert_eq!(q.iter(&world).count(), 2);
        assert!(q.iter(&world).all(|(_, time)| time.hour == 9));
    }

    #[test]
    fn sparse_set_on_the_source() {
        let (mut world, game) = setup();
        world.entity_mut(game).insert(Sparse(4));
        let mut q = QueryBuilder::<(&Position, Src<&Sparse>)>::new(&mut world)
            .source(game)
            .build();
        assert_eq!(q.iter(&world).count(), 2);
        assert!(q.iter(&world).all(|(_, sparse)| sparse.0 == 4));
    }

    #[test]
    fn source_among_the_iterated_entities() {
        let mut world = World::new();
        let a = world.spawn(Other(1)).id();
        world.spawn(Other(2));
        let mut q = QueryBuilder::<(&Other, Src<&Other>)>::new(&mut world)
            .source(a)
            .build();
        let mut items: Vec<_> = q.iter(&world).map(|(o, s)| (o.0, s.0)).collect();
        items.sort();
        assert_eq!(items, vec![(1, 1), (2, 1)]);
    }

    #[test]
    fn inner_data_shapes() {
        #[derive(Component)]
        struct Likes(u32);
        #[derive(Component)]
        struct Begin;

        let (mut world, game) = setup();
        let [alice, bob] = [(); 2].map(|_| world.spawn_empty().id());
        let begin = world.register_component::<Begin>().entity();
        world
            .entity_mut(game)
            .insert(Other(3))
            .insert_pair(alice, Likes(1))
            .insert_pair(bob, Likes(2))
            .insert_pair(begin, Position(5.0));

        let mut q = QueryBuilder::<(&Position, Src<(&TimeOfDay, &Other)>)>::new(&mut world)
            .source(game)
            .build();
        assert!(q
            .iter(&world)
            .all(|(_, inner)| inner.0.hour == 6 && inner.1 .0 == 3));

        let mut q = QueryBuilder::<(&Position, Src<Entity>)>::new(&mut world)
            .source(game)
            .build();
        assert!(q.iter(&world).all(|(_, e)| *e == game));

        let mut q = QueryBuilder::<(&Position, Src<PairFirst<&Position, Begin>>)>::new(&mut world)
            .source(game)
            .build();
        assert!(q.iter(&world).all(|(_, p)| p.0 == 5.0));

        let mut q = QueryBuilder::<(&Position, Src<Pairs<&Likes>>)>::new(&mut world)
            .source(game)
            .build();
        let totals: Vec<u32> = q
            .iter(&world)
            .map(|(_, pairs)| pairs.into_inner().map(|(_, likes)| likes.0).sum())
            .collect();
        assert_eq!(totals, vec![3, 3]);

        let mut q =
            QueryBuilder::<(&Position, Src<(Has<Paused>, Option<&Sparse>)>)>::new(&mut world)
                .source(game)
                .build();
        assert!(q
            .iter(&world)
            .all(|(_, inner)| !inner.0 && inner.1.is_none()));
    }

    #[test]
    fn sources_are_given_in_term_order() {
        let mut world = World::new();
        let a = world.spawn(Other(1)).id();
        let b = world.spawn(Other(2)).id();
        world.spawn(Position(0.0));
        let mut q = QueryBuilder::<(&Position, Src<&Other>, Src<&Other>), Src<With<Other>>>::new(
            &mut world,
        )
        .source(a)
        .source(b)
        .source(a)
        .build();
        let (_, first, second) = q.single(&world).unwrap();
        assert_eq!((first.0, first.source()), (1, a));
        assert_eq!((second.0, second.source()), (2, b));
    }

    #[test]
    #[should_panic(expected = "has no source; build the query with `QueryBuilder::source`")]
    fn no_builder_panics() {
        let mut world = World::new();
        world.query::<Src<&TimeOfDay>>();
    }

    #[test]
    #[should_panic(expected = "the builder gave 2 sources and the query has 1 `Src` terms")]
    fn too_many_sources_panics() {
        let (mut world, game) = setup();
        QueryBuilder::<(&Position, Src<&TimeOfDay>)>::new(&mut world)
            .source(game)
            .source(game)
            .build();
    }

    #[test]
    #[should_panic(expected = "which fixed-source terms do not support")]
    fn match_terms_inside_src_panic() {
        #[derive(Component)]
        struct Eats;
        let (mut world, game) = setup();
        QueryBuilder::<Src<PairMatch<&Eats>>>::new(&mut world)
            .source(game)
            .build();
    }

    #[test]
    #[should_panic(expected = "has no source")]
    fn transmute_to_src_filter_panics() {
        let (mut world, _) = setup();
        let q = world.query::<&Position>();
        q.transmute_filtered::<&Position, Src<With<TimeOfDay>>>(&world);
    }

    #[derive(Resource, Default)]
    struct Seen(Vec<bool>);

    fn record_changed(q: Query<(&Position, Src<Ref<TimeOfDay>>)>, mut seen: ResMut<Seen>) {
        let (_, time) = q.iter().next().unwrap();
        seen.0.push(time.is_changed());
    }

    fn read_time(_: Query<(&Position, Src<&TimeOfDay>)>) {}

    #[test]
    fn ref_uses_the_system_last_run() {
        let (mut world, game) = setup();
        world.init_resource::<Seen>();
        let mut system = IntoSystem::into_system(
            (
                QueryParamBuilder::new(
                    move |builder: &mut QueryBuilder<(&Position, Src<Ref<TimeOfDay>>)>| {
                        builder.source(game);
                    },
                ),
                ParamBuilder,
            )
                .build_state(&mut world)
                .build_system(record_changed),
        );
        system.initialize(&mut world);
        system.run((), &mut world).unwrap();
        system.run((), &mut world).unwrap();
        world.entity_mut(game).get_mut::<TimeOfDay>().unwrap().hour = 7;
        system.run((), &mut world).unwrap();
        system.run((), &mut world).unwrap();
        assert_eq!(world.resource::<Seen>().0, vec![true, false, true, false]);
    }

    #[test]
    fn nested_access_conflicts_with_other_systems() {
        let (mut world, game) = setup();
        let mut reader = IntoSystem::into_system(
            (QueryParamBuilder::new(
                move |builder: &mut QueryBuilder<(&Position, Src<&TimeOfDay>)>| {
                    builder.source(game);
                },
            ),)
                .build_state(&mut world)
                .build_system(read_time),
        );
        let mut writer = IntoSystem::into_system(|_: Query<&mut TimeOfDay>| {});
        let mut other = IntoSystem::into_system(|_: Query<&mut Other>| {});
        let reader = reader.initialize(&mut world);
        let writer = writer.initialize(&mut world);
        let other = other.initialize(&mut world);
        assert!(!reader.is_compatible(&writer));
        assert!(reader.is_compatible(&other));
    }

    #[test]
    fn mutation_through_fetch_next() {
        let (mut world, game) = setup();
        let mut q = QueryBuilder::<(&Position, Src<&mut TimeOfDay>)>::new(&mut world)
            .source(game)
            .build();
        let mut iter = q.iter_mut(&mut world);
        while let Some((_, mut time)) = iter.fetch_next() {
            time.hour += 1;
        }
        assert_eq!(world.get::<TimeOfDay>(game).unwrap().hour, 8);

        let e = world.spawn(Position(2.0)).id();
        let mut q = QueryBuilder::<(&Position, Src<&mut TimeOfDay>)>::new(&mut world)
            .source(game)
            .build();
        q.get_mut(&mut world, e).unwrap().1.hour = 0;
        assert_eq!(world.get::<TimeOfDay>(game).unwrap().hour, 0);
    }

    #[test]
    fn mutation_sets_the_changed_tick() {
        let (mut world, game) = setup();
        let mut q = QueryBuilder::<(&Position, Src<&mut TimeOfDay>)>::new(&mut world)
            .source(game)
            .build();
        let mut changed = world.query_filtered::<(), Changed<TimeOfDay>>();
        world.clear_trackers();
        assert_eq!(changed.iter(&world).count(), 0);
        q.iter_mut(&mut world).fetch_next().unwrap().1.hour = 1;
        assert_eq!(changed.iter(&world).count(), 1);
    }

    #[test]
    fn mutable_fields_of_different_components() {
        let (mut world, game) = setup();
        let mut q = QueryBuilder::<(&mut Position, Src<&mut TimeOfDay>)>::new(&mut world)
            .source(game)
            .build();
        let mut iter = q.iter_mut(&mut world);
        while let Some((mut position, mut time)) = iter.fetch_next() {
            position.0 += f32::from(time.hour);
            time.hour += 1;
        }
        assert_eq!(world.get::<TimeOfDay>(game).unwrap().hour, 8);
    }

    #[test]
    #[should_panic(expected = "access conflicts between nested queries")]
    fn mut_data_with_src_read_panics() {
        let (mut world, game) = setup();
        QueryBuilder::<(&mut TimeOfDay, Src<&TimeOfDay>)>::new(&mut world)
            .source(game)
            .build();
    }

    #[test]
    #[should_panic(expected = "access conflicts between nested queries")]
    fn read_data_with_src_write_panics() {
        let (mut world, game) = setup();
        QueryBuilder::<(&TimeOfDay, Src<&mut TimeOfDay>)>::new(&mut world)
            .source(game)
            .build();
    }

    #[test]
    fn filters_on_the_source() {
        let (mut world, game) = setup();
        let mut with = QueryBuilder::<&Position, Src<With<Paused>>>::new(&mut world)
            .source(game)
            .build();
        let mut without = QueryBuilder::<&Position, Src<Without<Paused>>>::new(&mut world)
            .source(game)
            .build();
        assert_eq!(with.iter(&world).count(), 0);
        assert_eq!(without.iter(&world).count(), 2);
        world.entity_mut(game).insert(Paused);
        assert_eq!(with.iter(&world).count(), 2);
        assert_eq!(without.iter(&world).count(), 0);
    }

    #[test]
    fn changed_on_the_source() {
        let (mut world, game) = setup();
        let mut q = QueryBuilder::<&Position, Src<Changed<TimeOfDay>>>::new(&mut world)
            .source(game)
            .build();
        assert_eq!(q.iter(&world).count(), 2);
        world.clear_trackers();
        assert_eq!(q.iter(&world).count(), 0);
        world.entity_mut(game).get_mut::<TimeOfDay>().unwrap().hour = 1;
        assert_eq!(q.iter(&world).count(), 2);
        world.clear_trackers();
        assert_eq!(q.iter(&world).count(), 0);
    }

    static SET_CALLS: AtomicUsize = AtomicUsize::new(0);

    /// Query data that counts the calls to `set_archetype` and `set_table`.
    struct Counting;

    // SAFETY: accesses nothing.
    unsafe impl WorldQuery for Counting {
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
            SET_CALLS.fetch_add(1, Ordering::Relaxed);
        }

        unsafe fn set_table(_: &mut (), _: &(), _: TableId, _: &Table) {
            SET_CALLS.fetch_add(1, Ordering::Relaxed);
        }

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
    unsafe impl QueryData for Counting {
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
            Some(())
        }

        fn iter_access(_: &()) -> impl Iterator<Item = EcsAccessType<'_>> {
            iter::empty()
        }
    }

    // SAFETY: accesses nothing.
    unsafe impl IterQueryData for Counting {}
    // SAFETY: accesses nothing.
    unsafe impl ReadOnlyQueryData for Counting {}

    #[test]
    fn failing_source_skips_every_archetype() {
        let (mut world, game) = setup();
        world.spawn((Position(2.0), Other(0)));
        let mut q = QueryBuilder::<(&Position, Counting, Src<&TimeOfDay>)>::new(&mut world)
            .source(game)
            .build();
        let mut filtered =
            QueryBuilder::<(&Position, Counting), Src<With<Paused>>>::new(&mut world)
                .source(game)
                .build();

        SET_CALLS.store(0, Ordering::Relaxed);
        assert_eq!(q.iter(&world).count(), 3);
        assert_eq!(SET_CALLS.load(Ordering::Relaxed), 2);

        world.entity_mut(game).remove::<TimeOfDay>();
        SET_CALLS.store(0, Ordering::Relaxed);
        assert_eq!(q.iter(&world).count(), 0);
        assert_eq!(q.iter_matches(&world).count(), 0);
        assert_eq!(filtered.iter(&world).count(), 0);
        q.par_iter(&world).for_each(|_| {});
        assert_eq!(SET_CALLS.load(Ordering::Relaxed), 0);
    }

    #[test]
    fn singleton_reads_the_resource() {
        let (mut world, _) = setup();
        world.insert_resource(Gravity(9.8));
        let mut q = world.query::<(&Position, Singleton<&Gravity>)>();
        assert_eq!(q.iter(&world).count(), 2);
        let resource_entity = world.register_component::<Gravity>().entity();
        for (_, gravity) in q.iter(&world) {
            assert_eq!(gravity.into_inner(), world.resource::<Gravity>());
            assert_eq!(gravity.source(), resource_entity);
        }

        let mut q = world.query::<(&Position, Singleton<&mut Gravity>)>();
        let mut iter = q.iter_mut(&mut world);
        while let Some((_, mut gravity)) = iter.fetch_next() {
            gravity.0 += 1.0;
        }
        assert_eq!(world.resource::<Gravity>().0, 11.8);
    }

    #[test]
    fn missing_singleton_yields_nothing() {
        let (mut world, _) = setup();
        let mut q = world.query::<(&Position, Singleton<&Gravity>)>();
        let mut optional = world.query::<(&Position, Option<Singleton<&Gravity>>)>();
        let mut filtered = world.query_filtered::<&Position, Singleton<With<Gravity>>>();
        assert_eq!(q.iter(&world).count(), 0);
        assert_eq!(filtered.iter(&world).count(), 0);
        assert!(optional.iter(&world).all(|(_, g)| g.is_none()));
        assert_eq!(optional.iter(&world).count(), 2);

        world.insert_resource(Gravity(1.0));
        assert_eq!(q.iter(&world).count(), 2);
        assert_eq!(filtered.iter(&world).count(), 2);
        world.remove_resource::<Gravity>();
        assert_eq!(q.iter(&world).count(), 0);
        assert_eq!(filtered.iter(&world).count(), 0);
    }

    #[test]
    fn singleton_has_the_access_of_res() {
        let mut world = World::new();
        let mut singleton =
            IntoSystem::into_system(|_: Query<(&Position, Singleton<&Gravity>)>| {});
        let mut query = IntoSystem::into_system(|_: Query<&mut Gravity>| {});
        let mut res_mut = IntoSystem::into_system(|_: ResMut<Gravity>| {});
        let mut res = IntoSystem::into_system(|_: Res<Gravity>| {});
        let singleton = singleton.initialize(&mut world);
        let query = query.initialize(&mut world);
        let res_mut = res_mut.initialize(&mut world);
        let res = res.initialize(&mut world);
        assert!(singleton.is_compatible(&query));
        assert!(singleton.is_compatible(&res));
        assert!(!singleton.is_compatible(&res_mut));

        // Within one query, the resource entity is not one of the iterated entities.
        world.query::<(&mut Gravity, Singleton<&Gravity>)>();
    }

    #[test]
    fn singleton_in_a_system() {
        let (mut world, _) = setup();
        world.insert_resource(Gravity(2.0));
        let sum = world
            .run_system_once(|q: Query<(&Position, Singleton<&Gravity>)>| {
                q.iter().map(|(p, g)| p.0 * g.0).sum::<f32>()
            })
            .unwrap();
        assert_eq!(sum, 2.0);
    }
}
