---
title: `ComponentIndex` is a struct with ordered records
pull_requests: []
---

`ComponentIndex`, returned by `Archetypes::component_index`, was a type alias for `HashMap<ComponentId, HashMap<ArchetypeId, ArchetypeRecord>>`. It is now a struct. Each id maps to a `ComponentRecord`, which lists its archetypes in the order they were created. The index also holds records for the wildcards `(R, *)`, `(*, T)`, `(*, *)` and `*`.

| Before | After |
|---|---|
| `index.get(&id)` | `index.get(id)` |
| `index.contains_key(&id)` | `index.contains(id)` |
| `index[&id][&archetype_id]` | `index.get_record(id, &archetypes[archetype_id]).unwrap()` |
| `index.get(&id).map(HashMap::keys)` | `index.get(id).map(ComponentRecord::archetypes)` |
| `archetypes.iter()` on a record (`(&ArchetypeId, &ArchetypeRecord)`) | `record.iter()` (`(ArchetypeId, &ArchetypeRecord)`) |

`ArchetypeRecord`'s fields are private. Use `ArchetypeRecord::column`, which now returns `Option<u32>` instead of `Option<usize>`, and `ArchetypeRecord::count`. For a wildcard, `column` is the column of the first component that matches it instead of `None`.

Archetypes that are freed, because one of their components was unregistered or the target of one of their pairs was despawned, are removed from the index, and so is the record of the unregistered component.
