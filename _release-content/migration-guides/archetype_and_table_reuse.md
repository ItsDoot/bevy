---
title: Archetypes and tables are freed and their ids reused
pull_requests: []
---

Archetypes used to live until the world was dropped. Now an archetype is freed when one of its components is unregistered or the target of one of its pairs is despawned, and its table is freed when no other archetype uses it. The next archetype or table that is created reuses the freed id.

An `ArchetypeId` or `TableId` that you keep can therefore name a different archetype or table later. Indexing `Archetypes` by the id of a freed archetype returns an archetype without components or entities, until the id is reused. To find out whether an id still names the same archetype, keep `Archetype::generation` with it, or compare an `ArchetypeGeneration` you took when you got the id with `Archetypes::last_removal`: if `last_removal` is greater, archetypes were freed since.

`ArchetypeGeneration` is no longer the next `ArchetypeId`. It counts the archetypes created and the batches of archetypes freed, and is ordered. `Archetypes` no longer implements `Index<RangeFrom<ArchetypeGeneration>>`:

```rust
// 0.19
for archetype in &world.archetypes()[generation..] {
    // ...
}

// 0.20
let archetypes = world.archetypes();
for &id in archetypes.created_since(generation) {
    let archetype = &archetypes[id];
    // ...
}
```

`ComponentRecord` lists its archetypes in creation order, not `ArchetypeId` order. `ComponentRecord::get` and `ComponentIndex::get_record` take an `&Archetype` instead of an `ArchetypeId`. `ComponentRecord::since` still returns the archetypes created at or after a generation.

`Archetypes::len` and `Tables::len` count live archetypes and tables, and `Archetypes::iter` and `Tables::iter` skip freed ones. `Tables::iter` returns `impl Iterator<Item = &Table>` instead of `core::slice::Iter<Table>`.

`QueryState` methods that read the matched archetypes without updating them, such as `query_manual`, `get_manual`, `iter_manual`, `is_empty` and `contains`, now panic if archetypes were freed since the state was last updated, instead of reading archetypes whose ids may have been reused. `QueryState::join` and `join_filtered` panic if either state is stale in that way. Call `QueryState::update_archetypes` after changing the world and before using these methods.
