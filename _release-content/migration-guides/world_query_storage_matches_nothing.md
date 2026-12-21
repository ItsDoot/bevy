---
title: "`WorldQuery` impls that wrap other queries may forward `storage_matches_nothing`"
pull_requests: []
---

`WorldQuery` has a new provided method, `storage_matches_nothing`. Iterators call it after `set_table` or `set_archetype`, and skip the storage's entities if it returns `true`. Traversal terms such as `Up<D, Pair<R>>`, which resolve their source per table, return `true` for a table whose entities have no source. The default returns `false`, so existing impls keep compiling and stay correct.

A `WorldQuery` impl that wraps other queries and requires all of them to match, such as a tuple-like type, may forward it: return `true` if any inner query does. An impl that matches when an inner query does not, such as `Option`, `AnyOf` or `Or`, should keep the default. Returning `false` is always correct; forwarding only lets iteration skip tables early.

`#[derive(QueryData)]` and `#[derive(QueryFilter)]` forward it.
