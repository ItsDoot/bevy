---
title: "`WorldQuery` impls that wrap other queries forward `init_sources`"
pull_requests: []
---

`WorldQuery` has two new provided methods, `init_sources` and `matches_nothing`, for fixed-source query terms such as `Src<D>` and `Singleton<D>`. Their defaults do nothing, so existing impls keep compiling.

A `WorldQuery` impl that wraps other queries, such as a tuple-like type or an `Option`-like wrapper, should forward `init_sources` to each inner query in term order, as it forwards `init_match_terms`. Otherwise a `Src` term inside it gets no source, and creating the query state panics.

Such an impl may also forward `matches_nothing`: return `true` if an inner query that must match does. This only lets iteration skip every archetype early. Returning `false` is always correct.

`#[derive(QueryData)]` and `#[derive(QueryFilter)]` forward both.
