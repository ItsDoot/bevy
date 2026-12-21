---
title: "`WorldQuery` impls that wrap other queries should forward `matches_storage` and `rematch_generation`"
pull_requests: []
---

`WorldQuery` has two new provided methods:

- `matches_storage(state, archetype)`: whether entities of the archetype can match, given what the query resolved per storage in `update_archetypes`. `QueryState` calls it after `matches_component_set` when it matches a new archetype, and leaves the archetype out of its matched archetypes and tables if it returns `false`. Traversal terms such as `Up<D, Pair<R>>` return `false` for a table whose entities have no source. The default returns `true`.
- `rematch_generation(state)`: a counter that changes whenever `matches_storage` may change for an archetype it was already asked about. When the sum for the data and the filter changes, `QueryState` matches every archetype again. The default returns `0`.

Existing impls keep compiling and stay correct for queries that don't contain traversal terms.

A `WorldQuery` impl that wraps other queries should forward both:

- `matches_storage`: an impl that requires all of its inner queries to match, such as a tuple-like type, returns `false` if any of them does. An impl that matches when an inner query does not, such as `Option`, `AnyOf` or `Or`, keeps the default.
- `rematch_generation`: every impl that wraps queries returns the wrapping sum of theirs, `Option`, `AnyOf` and `Or` included.

An impl that forwards `matches_storage` but not `rematch_generation` can keep tables that no longer match, or miss tables that started to, after an ancestor changes.

`#[derive(QueryData)]` and `#[derive(QueryFilter)]` forward both.

`TraversalGenerations::despawns` is removed. The despawn of a target of a pair of a traversable relationship `R` now changes `TraversalGenerations::id` of `(R, *)`, and still changes `TraversalGenerations::any`.

`TraversalGenerations::id` now counts only the ids that a traversal term watches: those that the state of an `Up<D, Pair<R>>` depends on, from the time it was created with the world. The counters of other ids no longer change when targets move.
