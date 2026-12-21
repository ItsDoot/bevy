//! Wildcard query terms that return one result per matching id.
//!
//! A term such as `(R, *)` can match several ids of one archetype. Each [`WorldQuery`] that is
//! such a term pushes a [`MatchTerm`] in [`WorldQuery::init_match_terms`], and the
//! [`QueryState`](super::QueryState) enumerates, for each matched archetype, every combination of
//! the terms' matches. Each combination is a row of [`MatchedId`]s, one per term.
//!
//! [`QueryState::iter_matches`](super::QueryState::iter_matches) yields one item per entity and
//! row. Every other way of reading a query yields one item per entity, with the archetype's first
//! row.
//!
//! [`WorldQuery`]: super::WorldQuery
//! [`WorldQuery::init_match_terms`]: super::WorldQuery::init_match_terms

use alloc::{boxed::Box, vec::Vec};
use core::ops::{Deref, Range};

use crate::{
    archetype::{Archetype, ArchetypeId},
    component::{
        ComponentId, ComponentInfo, ComponentKind, Components, StorageType, WILDCARD, WILDCARD_PAIR,
    },
};

/// The most match terms one query can have.
pub const MAX_MATCH_TERMS: usize = 16;

/// How many results a [`MatchTerm`] returns for one archetype.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum MatchMode {
    /// One result per matching id, written `*`.
    Each,
    /// At most one result, for the first matching id, written `_`.
    First,
}

/// A query term whose id is a wildcard: [`WILDCARD`], [`WILDCARD_PAIR`], `(R, *)` or `(*, T)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct MatchTerm {
    /// The wildcard.
    pub id: ComponentId,
    /// How many results the term returns.
    pub mode: MatchMode,
    /// Whether the term is inside an optional query, such as [`Option`] or
    /// [`Or`](super::Or). An optional term that matches nothing in an archetype resolves to a
    /// [`MatchedId`] whose id is the term's wildcard. A required term always matches.
    pub optional: bool,
}

impl MatchTerm {
    /// A required term.
    pub fn new(id: ComponentId, mode: MatchMode) -> Self {
        Self {
            id,
            mode,
            optional: false,
        }
    }
}

/// The id that a [`MatchTerm`] resolved to in one archetype.
///
/// An optional term that matched nothing resolves to its own wildcard id, which no archetype
/// stores.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct MatchedId {
    /// The matched component or pair.
    pub id: ComponentId,
    /// The index of its column in the archetype's [`Table`](crate::storage::Table), or `None` if
    /// it is stored in a sparse set or the term matched nothing.
    pub column: Option<u32>,
}

/// The matched ids of every term of one result, as [`Matched`](super::Matched) yields them.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct MatchedIds {
    len: u8,
    ids: [MatchedId; MAX_MATCH_TERMS],
}

impl MatchedIds {
    pub(crate) const EMPTY: Self = Self {
        len: 0,
        ids: [MatchedId {
            id: WILDCARD,
            column: None,
        }; MAX_MATCH_TERMS],
    };

    /// Copies `row`, which has at most [`MAX_MATCH_TERMS`] ids.
    #[inline]
    pub(crate) fn from_row(row: &[MatchedId]) -> Self {
        let mut ids = Self::EMPTY;
        ids.ids[..row.len()].copy_from_slice(row);
        ids.len = row.len() as u8;
        ids
    }
}

impl Deref for MatchedIds {
    type Target = [MatchedId];

    #[inline]
    fn deref(&self) -> &[MatchedId] {
        &self.ids[..self.len as usize]
    }
}

impl core::fmt::Debug for MatchedIds {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_list().entries(self.iter()).finish()
    }
}

/// The match terms of a query, and the rows of every archetype it matched.
///
/// Rows are stored flat, with a stride of the number of terms. Queries without terms store
/// nothing.
#[derive(Debug, Clone, Default)]
pub(crate) struct MatchCache {
    terms: Box<[MatchTerm]>,
    ids: Vec<MatchedId>,
    /// The rows of each archetype, indexed by archetype index. Archetypes that were not matched
    /// have an empty range.
    ranges: Vec<Range<u32>>,
}

impl MatchCache {
    /// Panics if there are more than [`MAX_MATCH_TERMS`] terms, or if the id of a term is not a
    /// wildcard.
    pub(crate) fn new(terms: Vec<MatchTerm>, components: &Components) -> Self {
        for term in &terms {
            assert!(
                is_match_term_id(components, term.id),
                "the id of a match term must be a wildcard, and {:?} is not one",
                term.id
            );
        }
        assert!(
            terms.len() <= MAX_MATCH_TERMS,
            "a query can have at most {MAX_MATCH_TERMS} wildcard match terms, and this one has {}",
            terms.len()
        );
        Self {
            terms: terms.into_boxed_slice(),
            ids: Vec::new(),
            ranges: Vec::new(),
        }
    }

    /// The match terms, in term order.
    #[inline]
    pub(crate) fn terms(&self) -> &[MatchTerm] {
        &self.terms
    }

    /// Returns `true` if the query has no match terms.
    #[inline]
    pub(crate) fn is_empty(&self) -> bool {
        self.terms.is_empty()
    }

    /// Enumerates the rows of `archetype`, which the query matched. Returns `false`, storing
    /// nothing, if a required term matches nothing in it.
    pub(crate) fn add_archetype(&mut self, archetype: &Archetype) -> bool {
        let start = self.ids.len() as u32;
        let rows = archetype_matches(archetype, &self.terms, &mut self.ids);
        if rows == 0 {
            return false;
        }
        let index = archetype.id().index();
        if self.ranges.len() <= index {
            self.ranges.resize(index + 1, 0..0);
        }
        self.ranges[index] = start / self.stride()..start / self.stride() + rows;
        true
    }

    /// Drops the rows of every archetype.
    pub(crate) fn clear(&mut self) {
        self.ids.clear();
        self.ranges.clear();
    }

    /// Drops the rows of the archetypes for which `keep` returns `false`. The rows that are kept
    /// are compacted once more than half of the stored rows were dropped.
    pub(crate) fn retain_archetypes(&mut self, keep: impl Fn(ArchetypeId) -> bool) {
        if self.terms.is_empty() {
            return;
        }
        let mut kept_rows = 0;
        for (index, range) in self.ranges.iter_mut().enumerate() {
            if range.start == range.end {
                continue;
            }
            if keep(ArchetypeId::new(index)) {
                kept_rows += range.len();
            } else {
                *range = 0..0;
            }
        }
        let stride = self.terms.len();
        if kept_rows * stride * 2 >= self.ids.len() {
            return;
        }
        let mut ids = Vec::with_capacity(kept_rows * stride);
        for range in &mut self.ranges {
            if range.start == range.end {
                continue;
            }
            let start = (ids.len() / stride) as u32;
            ids.extend_from_slice(
                &self.ids[range.start as usize * stride..range.end as usize * stride],
            );
            *range = start..start + range.len() as u32;
        }
        self.ids = ids;
    }

    #[inline]
    fn stride(&self) -> u32 {
        self.terms.len() as u32
    }

    /// The rows of the matched archetype `archetype`.
    #[inline]
    pub(crate) fn rows(&self, archetype: ArchetypeId) -> Range<u32> {
        self.ranges.get(archetype.index()).cloned().unwrap_or(0..0)
    }

    /// The row at index `row`, from [`rows`](Self::rows).
    #[inline]
    pub(crate) fn row(&self, row: u32) -> &[MatchedId] {
        let stride = self.terms.len();
        let start = row as usize * stride;
        &self.ids[start..start + stride]
    }

    /// The first row of the matched archetype `archetype`, or `None` if the query has no terms.
    #[inline]
    pub(crate) fn first_row(&self, archetype: ArchetypeId) -> Option<&[MatchedId]> {
        if self.terms.is_empty() {
            return None;
        }
        Some(self.row(self.rows(archetype).start))
    }
}

/// Pushes the candidates of the term `id` in `archetype` to `out`, in the order of
/// [`Archetype::components`].
fn term_candidates(archetype: &Archetype, id: ComponentId, out: &mut Vec<MatchedId>) {
    if id == WILDCARD {
        let mut next_column = 0;
        out.extend(archetype.iter_components().map(|id| {
            let column = (archetype.get_storage_type(id) == Some(StorageType::Table)).then(|| {
                next_column += 1;
                next_column - 1
            });
            MatchedId { id, column }
        }));
    } else {
        // `(*, *)`, `(R, *)` and `(*, T)`.
        out.extend(
            archetype
                .wildcard_pair_records(id)
                .iter()
                .map(|pair| MatchedId {
                    id: pair.id,
                    column: pair.column,
                }),
        );
    }
}

/// Returns `true` if `id` can be the id of a [`MatchTerm`].
pub(crate) fn is_match_term_id(components: &Components, id: ComponentId) -> bool {
    id == WILDCARD
        || id == WILDCARD_PAIR
        || matches!(
            components.get_info(id).map(ComponentInfo::kind),
            Some(ComponentKind::Wildcard { .. })
        )
}

/// Pushes every row of `terms` in `archetype` to `out` and returns the number of rows.
///
/// The rows are the cartesian product of the terms' matches, with the last term varying fastest,
/// as flecs's backtracking produces them. A [`MatchMode::First`] term uses only its first match.
/// Returns 0, pushing nothing, if a required term has no match.
fn archetype_matches(archetype: &Archetype, terms: &[MatchTerm], out: &mut Vec<MatchedId>) -> u32 {
    let mut candidates = Vec::new();
    let mut ends = Vec::with_capacity(terms.len());
    for term in terms {
        let start = candidates.len();
        term_candidates(archetype, term.id, &mut candidates);
        if term.mode == MatchMode::First {
            candidates.truncate(start + 1);
        }
        if candidates.len() == start {
            if !term.optional {
                return 0;
            }
            candidates.push(MatchedId {
                id: term.id,
                column: None,
            });
        }
        ends.push(candidates.len());
    }
    let starts: Vec<usize> = core::iter::once(0)
        .chain(ends.iter().copied())
        .take(terms.len())
        .collect();
    let rows = starts
        .iter()
        .zip(&ends)
        .try_fold(1u32, |rows, (start, end)| {
            rows.checked_mul((end - start) as u32)
        })
        .expect("too many wildcard matches in one archetype");
    let mut current = starts.clone();
    for _ in 0..rows {
        out.extend(current.iter().map(|&index| candidates[index]));
        for term in (0..terms.len()).rev() {
            current[term] += 1;
            if current[term] < ends[term] {
                break;
            }
            current[term] = starts[term];
        }
    }
    rows
}

/// Returns the first row of `terms` in `archetype`, in which each term resolves to its first
/// match, or `None` if a required term has no match.
pub(crate) fn first_match_row(
    archetype: &Archetype,
    terms: &[MatchTerm],
) -> Option<Vec<MatchedId>> {
    let first: Vec<MatchTerm> = terms
        .iter()
        .map(|term| MatchTerm {
            mode: MatchMode::First,
            ..*term
        })
        .collect();
    let mut row = Vec::with_capacity(terms.len());
    (archetype_matches(archetype, &first, &mut row) == 1).then_some(row)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        component::{Component, ANY},
        entity::Entity,
        prelude::*,
        query::{Matched, QueryData, QueryFilter},
    };
    use alloc::{vec, vec::Vec};

    #[derive(Component)]
    struct Eats;

    #[derive(Component)]
    struct Likes;

    #[derive(Component)]
    struct Grows;

    #[derive(Component)]
    #[component(storage = "SparseSet")]
    struct Owes;

    #[derive(Component)]
    struct A;

    #[derive(Component)]
    struct B;

    /// The rows of `entity`'s archetype in `state`, as the ids of each row.
    fn rows<D: QueryData, F: QueryFilter>(
        world: &mut World,
        state: &mut QueryState<D, F>,
        entity: Entity,
    ) -> Vec<Vec<ComponentId>> {
        state.update_archetypes(world);
        let archetype = world.entity(entity).archetype().id();
        assert!(state.matched_archetypes.contains(archetype.index()));
        state
            .matches
            .rows(archetype)
            .map(|row| state.matches.row(row).iter().map(|m| m.id).collect())
            .collect()
    }

    fn sorted(mut ids: Vec<ComponentId>) -> Vec<ComponentId> {
        ids.sort();
        ids
    }

    #[test]
    fn a_relationship_wildcard_has_a_row_per_pair() {
        let mut world = World::new();
        let [apples, pears] = [(); 2].map(|()| world.spawn_empty().id());
        let e = world
            .spawn_empty()
            .insert_pair(apples, Eats)
            .insert_pair(pears, Eats)
            .id();
        let eats = world.register_component::<Eats>();
        let [eats_apples, eats_pears] = [apples, pears].map(|t| world.pair_id::<Eats>(t));

        let mut each = QueryBuilder::<Entity>::new(&mut world)
            .match_pair(eats, WILDCARD.entity())
            .build();
        let mut first = QueryBuilder::<Entity>::new(&mut world)
            .match_pair(eats, ANY.entity())
            .build();
        assert_eq!(each.match_terms()[0].mode, MatchMode::Each);
        assert_eq!(first.match_terms()[0].mode, MatchMode::First);
        assert_eq!(
            first.match_terms()[0].id,
            world.components().relationship_wildcard(eats).unwrap()
        );

        let each_rows = rows(&mut world, &mut each, e);
        assert_eq!(
            each_rows,
            sorted(vec![eats_apples, eats_pears])
                .into_iter()
                .map(|id| vec![id])
                .collect::<Vec<_>>()
        );
        assert_eq!(rows(&mut world, &mut first, e), vec![each_rows[0].clone()]);
    }

    #[test]
    fn a_target_wildcard_collects_pairs_that_are_not_adjacent() {
        let mut world = World::new();
        let [apples, pears] = [(); 2].map(|()| world.spawn_empty().id());
        let e = world
            .spawn_empty()
            .insert_pair(apples, Eats)
            .insert_pair(pears, Likes)
            .insert_pair(apples, Grows)
            .id();
        let mut query = QueryBuilder::<Entity>::new(&mut world)
            .match_pair(WILDCARD, apples)
            .build();
        let expected = sorted(vec![
            world.pair_id::<Eats>(apples),
            world.pair_id::<Grows>(apples),
        ]);
        assert_eq!(
            rows(&mut world, &mut query, e),
            vec![vec![expected[0]], vec![expected[1]]]
        );
    }

    #[test]
    fn two_terms_give_the_product_with_the_last_term_fastest() {
        let mut world = World::new();
        let targets: Vec<Entity> = (0..3).map(|_| world.spawn_empty().id()).collect();
        let mut e = world.spawn_empty();
        for &t in &targets[..2] {
            e.insert_pair(t, Eats);
        }
        for &t in &targets {
            e.insert_pair(t, Likes);
        }
        let e = e.id();
        let eats = world.register_component::<Eats>();
        let likes = world.register_component::<Likes>();
        let eats_pairs = sorted(
            targets[..2]
                .iter()
                .map(|&t| world.pair_id::<Eats>(t))
                .collect(),
        );
        let likes_pairs = sorted(targets.iter().map(|&t| world.pair_id::<Likes>(t)).collect());
        let mut query = QueryBuilder::<Entity>::new(&mut world)
            .match_pair(eats, WILDCARD.entity())
            .match_pair(likes, WILDCARD.entity())
            .build();
        let expected: Vec<Vec<ComponentId>> = eats_pairs
            .iter()
            .flat_map(|&e| likes_pairs.iter().map(move |&l| vec![e, l]))
            .collect();
        assert_eq!(expected.len(), 6);
        assert_eq!(rows(&mut world, &mut query, e), expected);
    }

    #[test]
    fn any_component_and_any_pair() {
        let mut world = World::new();
        let t = world.spawn_empty().id();
        let e = world.spawn((A, B)).insert_pair(t, Eats).id();
        let [a, b] = [
            world.register_component::<A>(),
            world.register_component::<B>(),
        ];
        let pair = world.pair_id::<Eats>(t);

        let mut all = QueryBuilder::<Entity>::new(&mut world)
            .match_id(WILDCARD)
            .build();
        assert_eq!(
            rows(&mut world, &mut all, e),
            sorted(vec![a, b, pair])
                .into_iter()
                .map(|id| vec![id])
                .collect::<Vec<_>>()
        );
        let mut pairs = QueryBuilder::<Entity>::new(&mut world)
            .match_pair(WILDCARD, WILDCARD.entity())
            .build();
        assert_eq!(pairs.match_terms()[0].id, WILDCARD_PAIR);
        assert_eq!(rows(&mut world, &mut pairs, e), vec![vec![pair]]);
        let mut any_pair = QueryBuilder::<Entity>::new(&mut world)
            .match_pair(ANY, ANY.entity())
            .build();
        assert_eq!(rows(&mut world, &mut any_pair, e), vec![vec![pair]]);
        // `_` on its own can only return one result, so it adds no term.
        let mut any = QueryBuilder::<Entity>::new(&mut world)
            .match_id(ANY)
            .build();
        assert!(any.match_terms().is_empty());
        assert_eq!(any.iter(&world).collect::<Vec<_>>(), vec![e]);
    }

    #[test]
    fn matches_record_their_columns() {
        let mut world = World::new();
        let t = world.spawn_empty().id();
        let e = world
            .spawn(A)
            .insert_pair(t, Eats)
            .insert_pair(t, Owes)
            .id();
        let mut query = QueryBuilder::<Entity>::new(&mut world)
            .match_pair(WILDCARD, t)
            .build();
        rows(&mut world, &mut query, e);
        let owes = world.pair_id::<Owes>(t);
        let location = world.entity(e).location();
        let table = &world.storages().tables[location.table_id];
        let archetype = location.archetype_id;
        let matched: Vec<MatchedId> = query
            .matches
            .rows(archetype)
            .map(|row| query.matches.row(row)[0])
            .collect();
        assert_eq!(matched.len(), 2);
        for m in matched {
            if m.id == owes {
                assert_eq!(m.column, None);
            } else {
                assert!(m.column.is_some());
                assert!(table.has_column(m.id));
            }
        }
    }

    #[test]
    fn archetypes_created_later_are_matched() {
        let mut world = World::new();
        let eats = world.register_component::<Eats>();
        let mut query = QueryBuilder::<Entity>::new(&mut world)
            .match_pair(eats, WILDCARD.entity())
            .build();
        let [apples, pears] = [(); 2].map(|()| world.spawn_empty().id());
        let one = world.spawn_empty().insert_pair(apples, Eats).id();
        let two = world
            .spawn_empty()
            .insert_pair(apples, Eats)
            .insert_pair(pears, Eats)
            .id();
        assert_eq!(rows(&mut world, &mut query, one).len(), 1);
        assert_eq!(rows(&mut world, &mut query, two).len(), 2);
        assert_eq!(query.iter_matches(&world).count(), 3);
    }

    #[test]
    fn builder_terms_report_their_ids() {
        let mut world = World::new();
        let [apples, pears] = [(); 2].map(|()| world.spawn_empty().id());
        let e = world
            .spawn(A)
            .insert_pair(apples, Eats)
            .insert_pair(pears, Eats)
            .insert_pair(apples, Likes)
            .id();
        let components = world.components();
        let eats = components.component_id::<Eats>().unwrap();
        let a = components.component_id::<A>().unwrap();
        let [eats_apples, eats_pears, likes_apples] = [
            world.pair_id::<Eats>(apples),
            world.pair_id::<Eats>(pears),
            world.pair_id::<Likes>(apples),
        ];

        let collect = |world: &mut World, build: &dyn Fn(&mut QueryBuilder<(Entity, Matched)>)| {
            let mut builder = QueryBuilder::new(world);
            build(&mut builder);
            let mut query = builder.build();
            let mut ids: Vec<ComponentId> = query
                .iter_matches(world)
                .map(|(entity, matched)| {
                    assert_eq!(entity, e);
                    assert_eq!(matched.len(), 1);
                    matched[0].id
                })
                .collect();
            ids.sort();
            ids
        };

        assert_eq!(
            collect(&mut world, &|b| {
                b.match_pair(WILDCARD, apples);
            }),
            sorted(vec![eats_apples, likes_apples])
        );
        assert_eq!(
            collect(&mut world, &|b| {
                b.match_pair(WILDCARD, WILDCARD.entity());
            }),
            sorted(vec![eats_apples, eats_pears, likes_apples])
        );
        assert_eq!(
            collect(&mut world, &|b| {
                b.match_id(WILDCARD);
            }),
            sorted(vec![a, eats_apples, eats_pears, likes_apples])
        );
        let first = collect(&mut world, &|b| {
            b.match_pair(eats, ANY.entity());
        });
        assert_eq!(first.len(), 1);
        assert!([eats_apples, eats_pears].contains(&first[0]));

        // The parts of the reported ids.
        let mut query = QueryBuilder::<(Entity, Matched)>::new(&mut world)
            .match_pair(WILDCARD, apples)
            .build();
        for (_, matched) in query.iter_matches(&world) {
            let (relationship, target) = world.components().pair_parts(matched[0].id).unwrap();
            assert_eq!(target, apples);
            assert_ne!(relationship, WILDCARD);
        }
    }

    #[test]
    fn an_exact_pair_adds_no_term() {
        let mut world = World::new();
        let apples = world.spawn_empty().id();
        let e = world.spawn_empty().insert_pair(apples, Eats).id();
        let eats = world.register_component::<Eats>();
        let mut query = QueryBuilder::<Entity>::new(&mut world)
            .match_pair(eats, apples)
            .build();
        assert!(query.match_terms().is_empty());
        assert_eq!(query.iter(&world).collect::<Vec<_>>(), vec![e]);
    }

    #[test]
    #[should_panic(expected = "takes a wildcard")]
    fn match_id_of_a_component_panics() {
        let mut world = World::new();
        let a = world.register_component::<A>();
        QueryBuilder::<Entity>::new(&mut world).match_id(a);
    }

    #[test]
    fn terms_in_an_or_are_optional() {
        let mut world = World::new();
        let apples = world.spawn_empty().id();
        let with_pair = world.spawn(A).insert_pair(apples, Eats).id();
        let without = world.spawn(A).id();
        let eats = world.register_component::<Eats>();
        let mut query = QueryBuilder::<(Entity, Matched)>::new(&mut world)
            .or(|builder| {
                builder.match_pair(eats, WILDCARD.entity());
                builder.with::<A>();
            })
            .build();
        assert!(query.match_terms()[0].optional);
        let wildcard = query.match_terms()[0].id;
        let mut items: Vec<(Entity, ComponentId)> = query
            .iter_matches(&world)
            .map(|(entity, matched)| (entity, matched[0].id))
            .collect();
        items.sort();
        let mut expected = vec![
            (with_pair, world.pair_id::<Eats>(apples)),
            (without, wildcard),
        ];
        expected.sort();
        assert_eq!(items, expected);
    }
}
