use bevy_ecs::{
    component::{ComponentDescriptor, OnDespawnTarget},
    prelude::*,
    query::{PairMatch, Pairs},
};
use core::hint::black_box;
use criterion::{criterion_group, BatchSize, Criterion};

criterion_group!(
    benches,
    insert_pairs_distinct_targets,
    iterate_pairs,
    despawn_pair_target,
    despawn_target_of_registered_pairs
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
