use core::hint::black_box;

use bevy_ecs::{
    component::{Component, ComponentDescriptor},
    world::World,
};
use criterion::Criterion;
use std::time::Instant;

#[derive(Component)]
struct Padding;

#[derive(Component)]
struct Queried;

#[derive(Component)]
struct Rel;

/// Benchmarks [`QueryState::update_archetypes`](bevy_ecs::query::QueryState::update_archetypes)
/// for a query that is already up to date, which is what every system does for each of its
/// queries on every run.
///
/// The queried component is registered after `padding` other components, so that it gets a high
/// [`ComponentId`](bevy_ecs::component::ComponentId), as components of an app do that are
/// registered after the engine's own.
pub fn query_update_archetypes_up_to_date(criterion: &mut Criterion) {
    let mut group = criterion.benchmark_group("query_update_archetypes_up_to_date");
    group.warm_up_time(core::time::Duration::from_millis(500));
    group.measurement_time(core::time::Duration::from_secs(4));

    for padding in [0, 2_000, 6_000] {
        group.bench_function(format!("{padding}_components"), |bencher| {
            let mut world = World::new();
            for _ in 0..padding {
                // Each call registers a new component, also for the same type.
                world.register_component_with_descriptor(ComponentDescriptor::new::<Padding>());
            }
            world.spawn(Queried);
            let mut query = world.query::<&Queried>();

            bencher.iter(|| {
                black_box(&mut query).update_archetypes(black_box(&world));
            });
        });
    }

    group.finish();
}

/// Benchmarks [`QueryState::update_archetypes`](bevy_ecs::query::QueryState::update_archetypes)
/// for 1000 queries, as of 1000 systems, of a component that `existing` archetypes have, after one
/// archetype without the component was created, as happens when other systems spawn or move
/// entities.
///
/// Each archetype has a pair with its own target. Creating the new archetype is not timed.
pub fn query_update_archetypes_one_new(criterion: &mut Criterion) {
    let mut group = criterion.benchmark_group("query_update_archetypes_one_new");
    group.warm_up_time(core::time::Duration::from_millis(500));
    group.measurement_time(core::time::Duration::from_secs(4));

    for existing in [1_000, 10_000] {
        group.bench_function(format!("{existing}_archetypes"), |bencher| {
            let mut world = World::new();
            for _ in 0..existing {
                let target = world.spawn_empty().id();
                world.spawn(Queried).insert_pair(target, Rel);
            }
            let mut queries: Vec<_> = (0..1000).map(|_| world.query::<&Queried>()).collect();

            bencher.iter_custom(|iters| {
                let mut elapsed = core::time::Duration::ZERO;
                for _ in 0..iters {
                    let target = world.spawn_empty().id();
                    world.spawn_empty().insert_pair(target, Rel);
                    let start = Instant::now();
                    for query in &mut queries {
                        query.update_archetypes(black_box(&world));
                    }
                    elapsed += start.elapsed();
                }
                elapsed
            });
        });
    }

    group.finish();
}

/// Benchmarks [`QueryState::update_archetypes`](bevy_ecs::query::QueryState::update_archetypes)
/// for 100 queries of a component that `matched` archetypes have, after one archetype was
/// created and freed, which makes every query drop the archetypes that were freed from the ones
/// it matched. Creating and freeing the archetype is not timed.
///
/// Each archetype has a pair with its own target.
pub fn query_update_archetypes_after_free(criterion: &mut Criterion) {
    let mut group = criterion.benchmark_group("query_update_archetypes_after_free");
    group.warm_up_time(core::time::Duration::from_millis(500));
    group.measurement_time(core::time::Duration::from_secs(4));

    for matched in [10, 100, 1_000] {
        group.bench_function(format!("{matched}_archetypes"), |bencher| {
            let mut world = World::new();
            world.spawn(Queried);
            for _ in 0..matched {
                let target = world.spawn_empty().id();
                world.spawn(Queried).insert_pair(target, Rel);
            }
            let mut queries: Vec<_> = (0..100).map(|_| world.query::<&Queried>()).collect();

            bencher.iter_custom(|iters| {
                let mut elapsed = core::time::Duration::ZERO;
                for _ in 0..iters {
                    let target = world.spawn_empty().id();
                    let entity = world.spawn(Queried).insert_pair(target, Rel).id();
                    world.despawn(target);
                    world.despawn(entity);
                    let start = Instant::now();
                    for query in &mut queries {
                        query.update_archetypes(black_box(&world));
                    }
                    elapsed += start.elapsed();
                }
                elapsed
            });
        });
    }

    group.finish();
}
