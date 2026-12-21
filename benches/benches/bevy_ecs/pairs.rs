use bevy_ecs::{
    component::{
        ComponentCloneBehavior, ComponentDefinition, ComponentDescriptor, OnDespawnTarget,
        StorageType,
    },
    prelude::*,
    ptr::OwningPtr,
    query::{PairMatch, Pairs},
};
use core::{alloc::Layout, hint::black_box};
use criterion::{criterion_group, BatchSize, Criterion};

criterion_group!(
    benches,
    insert_pairs_distinct_targets,
    iterate_pairs,
    despawn_pair_target,
    despawn_target_of_registered_pairs,
    despawn_plain_entities_next_to_pairs,
    despawn_component_relationship_and_target,
    archetype_churn
);

#[derive(Component, Clone, Copy)]
struct Rel(u64);

#[derive(Component, Clone, Copy)]
struct Plain(u64);

/// Inserts `(Rel, t)` for `n` distinct targets, one per entity. Each pair is registered and
/// creates an archetype.
fn insert_pairs_distinct_targets(c: &mut Criterion) {
    let mut group = c.benchmark_group("pairs_insert_distinct_targets");
    group.warm_up_time(core::time::Duration::from_millis(500));
    group.measurement_time(core::time::Duration::from_secs(4));

    for n in [10, 100, 1_000] {
        group.bench_function(format!("{n}_targets"), |bencher| {
            bencher.iter_batched_ref(
                || {
                    let mut world = World::new();
                    let targets: Vec<Entity> = (0..n).map(|_| world.spawn_empty().id()).collect();
                    let sources: Vec<Entity> = (0..n).map(|_| world.spawn_empty().id()).collect();
                    (world, targets, sources)
                },
                |(world, targets, sources)| {
                    for (&source, &target) in sources.iter().zip(targets.iter()) {
                        world.entity_mut(source).insert_pair(target, Rel(1));
                    }
                },
                BatchSize::SmallInput,
            );
        });
    }

    group.finish();
}

/// Iterates `Pairs<&Rel>` over 10,000 entities with 1, 4 and 16 pairs each, next to
/// `PairMatch<&Rel>` through `iter_matches`, which yields one item per pair, and `&Plain` on the
/// same entities for comparison.
fn iterate_pairs(c: &mut Criterion) {
    let mut group = c.benchmark_group("pairs_iterate");
    group.warm_up_time(core::time::Duration::from_millis(500));
    group.measurement_time(core::time::Duration::from_secs(4));

    for pairs_per_entity in [1, 4, 16] {
        let mut world = World::new();
        let targets: Vec<Entity> = (0..pairs_per_entity)
            .map(|_| world.spawn_empty().id())
            .collect();
        for _ in 0..10_000 {
            let mut entity = world.spawn(Plain(1));
            for &target in &targets {
                entity.insert_pair(target, Rel(1));
            }
        }

        let mut pairs = world.query::<Pairs<&Rel>>();
        group.bench_function(format!("{pairs_per_entity}_pairs"), |bencher| {
            bencher.iter(|| {
                let mut sum = 0;
                for entity_pairs in pairs.iter(&world) {
                    for (_, rel) in entity_pairs {
                        sum += rel.0;
                    }
                }
                black_box(sum);
            });
        });

        let mut matches = world.query::<PairMatch<&Rel>>();
        group.bench_function(
            format!("{pairs_per_entity}_pairs_iter_matches"),
            |bencher| {
                bencher.iter(|| {
                    let mut sum = 0;
                    for (_, rel) in matches.iter_matches(&world) {
                        sum += rel.0;
                    }
                    black_box(sum);
                });
            },
        );

        let mut plain = world.query::<&Plain>();
        group.bench_function(format!("{pairs_per_entity}_pairs_plain"), |bencher| {
            bencher.iter(|| {
                let mut sum = 0;
                for value in plain.iter(&world) {
                    sum += value.0;
                }
                black_box(sum);
            });
        });
    }

    group.finish();
}

/// Despawns a target that `m` entities have a pair with.
fn despawn_pair_target(c: &mut Criterion) {
    let mut group = c.benchmark_group("pairs_despawn_target");
    group.warm_up_time(core::time::Duration::from_millis(500));
    group.measurement_time(core::time::Duration::from_secs(4));

    for m in [10, 1_000] {
        group.bench_function(format!("{m}_sources"), |bencher| {
            bencher.iter_batched_ref(
                || {
                    let mut world = World::new();
                    let target = world.spawn_empty().id();
                    let other = world.spawn_empty().id();
                    for _ in 0..m {
                        world
                            .spawn(Plain(1))
                            .insert_pair(target, Rel(1))
                            .insert_pair(other, Rel(2));
                    }
                    (world, target)
                },
                |(world, target)| {
                    world.despawn(*target);
                },
                BatchSize::SmallInput,
            );
        });
    }

    group.finish();
}

/// Despawns a target that `n` pairs with distinct relationships are registered for, of which one
/// entity holds one. A relationship of an unheld pair has [`OnDespawnTarget::Despawn`], so the
/// despawn looks for holders.
fn despawn_target_of_registered_pairs(c: &mut Criterion) {
    let mut group = c.benchmark_group("pairs_despawn_target_of_registered_pairs");
    group.warm_up_time(core::time::Duration::from_millis(500));
    group.measurement_time(core::time::Duration::from_secs(4));

    for n in [1, 100, 10_000] {
        group.bench_function(format!("{n}_pairs"), |bencher| {
            bencher.iter_batched_ref(
                || {
                    let mut world = World::new();
                    let target = world.spawn_empty().id();
                    world.spawn(Plain(1)).insert_pair(target, Rel(1));
                    for i in 1..n {
                        // Each call registers a new component, also for the same type.
                        let relationship = world
                            .register_component_with_descriptor(ComponentDescriptor::new::<Rel>());
                        if i == 1 {
                            world
                                .entity_mut(relationship.entity())
                                .insert(OnDespawnTarget::Despawn);
                        }
                        world.register_pair(relationship, target);
                    }
                    (world, target)
                },
                |(world, target)| {
                    world.despawn(*target);
                },
                BatchSize::PerIteration,
            );
        });
    }

    group.finish();
}

/// Despawns 10,000 entities that no pair targets, while 10,000 pairs with distinct targets are
/// registered. No despawn has pairs to handle, so this measures the check for them.
fn despawn_plain_entities_next_to_pairs(c: &mut Criterion) {
    let mut group = c.benchmark_group("pairs_despawn_plain_entities");
    group.warm_up_time(core::time::Duration::from_millis(500));
    group.measurement_time(core::time::Duration::from_secs(4));

    group.bench_function("10000_entities_10000_pairs", |bencher| {
        bencher.iter_batched_ref(
            || {
                let mut world = World::new();
                let relationship = world.register_component::<Rel>();
                for _ in 0..10_000 {
                    let target = world.spawn_empty().id();
                    world.register_pair(relationship, target);
                }
                let plain: Vec<Entity> = (0..10_000).map(|_| world.spawn(Plain(1)).id()).collect();
                (world, plain)
            },
            |(world, plain)| {
                for &entity in plain.iter() {
                    world.despawn(entity);
                }
            },
            BatchSize::LargeInput,
        );
    });

    group.finish();
}

/// Despawns an entity that is a component, a relationship and a pair target. Each of `m`
/// entities holds it as a component, as the relationship of a pair and as the target of a pair,
/// so each moves once to the archetype without any of them.
fn despawn_component_relationship_and_target(c: &mut Criterion) {
    let mut group = c.benchmark_group("pairs_despawn_component_relationship_and_target");
    group.warm_up_time(core::time::Duration::from_millis(500));
    group.measurement_time(core::time::Duration::from_secs(4));

    for m in [10, 1_000] {
        group.bench_function(format!("{m}_holders"), |bencher| {
            bencher.iter_batched_ref(
                || {
                    let mut world = World::new();
                    // SAFETY: `()` needs no drop and is `Send + Sync`.
                    let descriptor = unsafe {
                        ComponentDescriptor::new_with_layout(
                            "X",
                            StorageType::Table,
                            Layout::new::<()>(),
                            None,
                            true,
                            false,
                            ComponentCloneBehavior::Default,
                            None,
                        )
                    };
                    let x_entity = world.spawn(ComponentDefinition::new(descriptor)).id();
                    let x = world.components().id_of(x_entity).unwrap();
                    let target = world.spawn_empty().id();
                    let x_target = world.register_pair(x, target);
                    for _ in 0..m {
                        let mut entity = world.spawn(Plain(1));
                        entity.insert_pair(x_entity, Rel(1));
                        for id in [x, x_target] {
                            OwningPtr::make((), |ptr| {
                                // SAFETY: `X` and its pairs with targets that are not
                                // components store `()`.
                                unsafe { entity.insert_by_id(id, ptr) };
                            });
                        }
                    }
                    (world, x_entity)
                },
                |(world, x_entity)| {
                    world.despawn(*x_entity);
                },
                BatchSize::SmallInput,
            );
        });
    }

    group.finish();
}

/// Spawns a parent and a child with a pair targeting it, then despawns the parent, which frees
/// the archetype and table of the child's pair. Archetype and table ids are reused, so the world
/// does not grow however many rounds run.
fn archetype_churn(c: &mut Criterion) {
    let mut group = c.benchmark_group("pairs_archetype_churn");
    group.warm_up_time(core::time::Duration::from_millis(500));
    group.measurement_time(core::time::Duration::from_secs(4));

    group.bench_function("spawn_parent_and_child_despawn_parent", |bencher| {
        let mut world = World::new();
        let mut query = world.query::<&Plain>();
        bencher.iter(|| {
            let parent = world.spawn_empty().id();
            let child = world.spawn(Plain(1)).insert_pair(parent, Rel(1)).id();
            world.despawn(parent);
            world.despawn(child);
            query.update_archetypes(&world);
        });
        black_box(world.archetypes().len());
    });

    group.finish();
}
