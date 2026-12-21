---
title: Cleanup policies for despawned components and pair targets
pull_requests: []
---

`OnDespawnComponent` has a new variant, `OnDespawnComponent::Despawn`. Despawning a component entity with it unregisters the component, like `OnDespawnComponent::Remove`, but despawns every entity that has the component, or a pair of the relationship, instead of removing it. Like `Remove`, it can only be inserted on components without a Rust type. Exhaustive `match`es on `OnDespawnComponent` need a new arm.

`EntityCommands::insert_pair` no longer panics when the target was despawned before the command runs. It does what despawning the target would have done to an entity with the pair, according to the relationship's `OnDespawnTarget`:

- `OnDespawnTarget::Remove`: the command does nothing.
- `OnDespawnTarget::Despawn`: the command despawns the entity.
- `OnDespawnTarget::Panic`: the command fails with an `InsertPairOfDespawnedTargetError`, which goes to the error handler. The default error handler panics.

The result is now the same whether the target is despawned before or after the command runs. A target that is allocated but not spawned yet, such as one from `Commands::spawn_empty` whose spawn command has not run, makes the command fail with an error instead of panicking. `EntityWorldMut::insert_pair` and `World::register_pair` still panic when the target is not spawned.

Despawning an entity now checks, before anything changes, the despawns that `OnDespawnComponent::Despawn` and `OnDespawnTarget::Despawn` lead to. If one of them reaches a component entity with `OnDespawnComponent::Panic`, a component entity that cannot be unregistered because a query accesses it or another component requires it, or a target with a pair whose relationship has `OnDespawnTarget::Panic`, the despawn panics before any hook or observer runs, instead of partway through. Despawning a component entity with `OnDespawnComponent::Panic`, such as that of a Rust type, also panics before its `Despawn` observers run. Removing `IsComponent` from a component entity checks each despawn as it happens.

