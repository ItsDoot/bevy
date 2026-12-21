use bevy_ecs::{
    prelude::*,
    query::{Singleton, Src},
};
use core::hint::black_box;
use criterion::{criterion_group, Criterion};

criterion_group!(benches, iterate_fixed_source, failing_fixed_source);

#[derive(Component, Clone, Copy)]
struct Position(f32);

#[derive(Component)]
struct TimeOfDay(f32);

#[derive(Resource)]
struct TimeOfDayRes(f32);

#[derive(Component)]
struct Marker<const N: usize>;

/// Iterates `(&Position, Src<&TimeOfDay>)` over 10,000 entities, next to `&Position` with the
/// same value read once outside the loop, and `Singleton<&TimeOfDayRes>`.
fn iterate_fixed_source(c: &mut Criterion) {
    let mut group = c.benchmark_group("fixed_source_iterate");
    group.warm_up_time(core::time::Duration::from_millis(500));
    group.measurement_time(core::time::Duration::from_secs(4));

    let mut world = World::new();
    let game = world.spawn(TimeOfDay(2.0)).id();
    world.insert_resource(TimeOfDayRes(2.0));
    world.spawn_batch((0..10_000).map(|i| Position(i as f32)));

    let mut src = QueryBuilder::<(&Position, Src<&TimeOfDay>)>::new(&mut world)
        .source(game)
        .build();
    group.bench_function("src", |bencher| {
        bencher.iter(|| {
            let mut sum = 0.0;
            for (position, time) in src.iter(&world) {
                sum += position.0 * time.0;
            }
            black_box(sum);
        });
    });

    let mut singleton = world.query::<(&Position, Singleton<&TimeOfDayRes>)>();
    group.bench_function("singleton", |bencher| {
        bencher.iter(|| {
            let mut sum = 0.0;
            for (position, time) in singleton.iter(&world) {
                sum += position.0 * time.0;
            }
            black_box(sum);
        });
    });

    let mut plain = world.query::<&Position>();
    group.bench_function("resource_outside_loop", |bencher| {
        bencher.iter(|| {
            let time = world.resource::<TimeOfDayRes>();
            let mut sum = 0.0;
            for position in plain.iter(&world) {
                sum += position.0 * time.0;
            }
            black_box(sum);
        });
    });

    group.finish();
}

/// Iterates a query whose fixed source lacks its component, over 10,000 entities in 1,024
/// archetypes, next to the same query with a matching source.
fn failing_fixed_source(c: &mut Criterion) {
    let mut group = c.benchmark_group("fixed_source_failing");
    group.warm_up_time(core::time::Duration::from_millis(500));
    group.measurement_time(core::time::Duration::from_secs(4));

    let mut world = World::new();
    let game = world.spawn(TimeOfDay(2.0)).id();
    let empty = world.spawn_empty().id();
    for i in 0..10_240usize {
        let mut entity = world.spawn(Position(i as f32));
        let bits = i % 1024;
        macro_rules! markers {
            ($($n:literal)*) => {$(
                if bits & (1 << $n) != 0 {
                    entity.insert(Marker::<$n>);
                }
            )*};
        }
        markers!(0 1 2 3 4 5 6 7 8 9);
    }

    for (name, source) in [
        ("1024_archetypes_failing", empty),
        ("1024_archetypes_matching", game),
    ] {
        let mut query = QueryBuilder::<(&Position, Src<&TimeOfDay>)>::new(&mut world)
            .source(source)
            .build();
        group.bench_function(name, |bencher| {
            bencher.iter(|| {
                let mut sum = 0.0;
                for (position, time) in query.iter(&world) {
                    sum += position.0 * time.0;
                }
                black_box(sum);
            });
        });
    }

    group.finish();
}
