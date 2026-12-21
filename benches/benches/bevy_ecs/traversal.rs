use bevy_ecs::{
    component::{PairIsTag, Traversable},
    prelude::*,
    query::{Pair, Pairs, Up},
};
use core::hint::black_box;
use criterion::{criterion_group, Criterion};

criterion_group!(benches, up_child_of, up_pair, up_pair_rebuild, up_pair_skip);

#[derive(Component, Clone, Copy)]
struct Position(f32);

/// A traversable pair relationship.
#[derive(Component)]
struct Under;

#[derive(Component)]
struct Marker;

const LEAVES: usize = 10_000;
const LEAVES_PER_PARENT: usize = 100;

/// Spawns `LEAVES` entities with `Position`, `LEAVES_PER_PARENT` per parent. Each parent is the
/// end of a chain of `depth` ancestors, of which only the root has `Position`.
fn hierarchy(depth: usize, mut link: impl FnMut(&mut World, Entity, Entity)) -> World {
    let mut world = World::new();
    let under = world.register_component::<Under>();
    world
        .entity_mut(under.entity())
        .insert((PairIsTag, Traversable));
    for _ in 0..LEAVES / LEAVES_PER_PARENT {
        let mut parent = world.spawn(Position(1.0)).id();
        for _ in 1..depth {
            let child = world.spawn_empty().id();
            link(&mut world, child, parent);
            parent = child;
        }
        for i in 0..LEAVES_PER_PARENT {
            let leaf = world.spawn(Position(i as f32)).id();
            link(&mut world, leaf, parent);
        }
    }
    world
}

fn child_of(world: &mut World, child: Entity, parent: Entity) {
    world.entity_mut(child).insert(ChildOf(parent));
}

fn under(world: &mut World, child: Entity, parent: Entity) {
    world.entity_mut(child).insert_pair(parent, Under);
}

/// `(&Position, Up<&Position>)` over 10,000 entities, next to `(&Position, &ChildOf)` with a
/// lookup query walking up per item.
fn up_child_of(c: &mut Criterion) {
    let mut group = c.benchmark_group("up_child_of");
    group.warm_up_time(core::time::Duration::from_millis(500));
    group.measurement_time(core::time::Duration::from_secs(4));

    for depth in [1, 8] {
        let mut world = hierarchy(depth, child_of);

        let mut up = world.query::<(&Position, Up<&Position>)>();
        assert_eq!(up.iter(&world).count(), LEAVES);
        group.bench_function(format!("depth_{depth}/up"), |bencher| {
            bencher.iter(|| {
                let mut sum = 0.0;
                for (position, parent) in up.iter(&world) {
                    sum += position.0 * parent.0;
                }
                black_box(sum);
            });
        });

        let mut items = world.query::<(&Position, &ChildOf)>();
        let mut lookup = world.query::<(Option<&Position>, Option<&ChildOf>)>();
        group.bench_function(format!("depth_{depth}/manual"), |bencher| {
            bencher.iter(|| {
                let lookup = lookup.query(&world);
                let mut sum = 0.0;
                for (position, child_of) in items.iter(&world) {
                    let mut current = child_of.parent();
                    while let Ok((found, next)) = lookup.get(current) {
                        if let Some(found) = found {
                            sum += position.0 * found.0;
                            break;
                        }
                        let Some(next) = next else { break };
                        current = next.parent();
                    }
                }
                black_box(sum);
            });
        });
    }

    group.finish();
}

/// `(&Position, Up<&Position, Pair<Under>>)` over 10,000 entities, next to
/// `(&Position, Pairs<&Under>)` with a lookup query walking up per item.
fn up_pair(c: &mut Criterion) {
    let mut group = c.benchmark_group("up_pair");
    group.warm_up_time(core::time::Duration::from_millis(500));
    group.measurement_time(core::time::Duration::from_secs(4));

    for depth in [1, 8] {
        let mut world = hierarchy(depth, under);

        let mut up = world.query::<(&Position, Up<&Position, Pair<Under>>)>();
        assert_eq!(up.iter(&world).count(), LEAVES);
        group.bench_function(format!("depth_{depth}/up"), |bencher| {
            bencher.iter(|| {
                let mut sum = 0.0;
                for (position, parent) in up.iter(&world) {
                    sum += position.0 * parent.0;
                }
                black_box(sum);
            });
        });

        let mut items = world.query::<(&Position, Pairs<&Under>)>();
        let mut lookup = world.query::<(Option<&Position>, Option<Pairs<&Under>>)>();
        group.bench_function(format!("depth_{depth}/manual"), |bencher| {
            bencher.iter(|| {
                let lookup = lookup.query(&world);
                let mut sum = 0.0;
                for (position, mut pairs) in items.iter(&world) {
                    let Some((mut current, _)) = pairs.next() else {
                        continue;
                    };
                    while let Ok((found, next)) = lookup.get(current) {
                        if let Some(found) = found {
                            sum += position.0 * found.0;
                            break;
                        }
                        let Some((next, _)) = next.and_then(|mut pairs| pairs.next()) else {
                            break;
                        };
                        current = next;
                    }
                }
                black_box(sum);
            });
        });
    }

    group.finish();
}

/// Iterates `(&Position, Up<&Position, Pair<Under>>)` over 10,000 entities in 1,000 tables,
/// after a structural change to one root, which makes the query resolve every table again,
/// next to the same iteration without a change, and after a change to an entity that is not a
/// target.
fn up_pair_rebuild(c: &mut Criterion) {
    let mut group = c.benchmark_group("up_pair_rebuild");
    group.warm_up_time(core::time::Duration::from_millis(500));
    group.measurement_time(core::time::Duration::from_secs(4));

    let mut world = World::new();
    let under = world.register_component::<Under>();
    world
        .entity_mut(under.entity())
        .insert((PairIsTag, Traversable));
    let root = world.spawn(Position(1.0)).id();
    for _ in 0..1_000 {
        let parent = world.spawn_empty().insert_pair(root, Under).id();
        for i in 0..10 {
            world.spawn(Position(i as f32)).insert_pair(parent, Under);
        }
    }
    let mut up = world.query::<(&Position, Up<&Position, Pair<Under>>)>();
    assert_eq!(up.iter(&world).count(), 10_000);

    group.bench_function("steady", |bencher| {
        bencher.iter(|| {
            let mut sum = 0.0;
            for (position, parent) in up.iter(&world) {
                sum += position.0 * parent.0;
            }
            black_box(sum);
        });
    });

    // The same structural change on an entity that is not a target, which keeps the cache.
    let unrelated = world.spawn(Position(0.0)).id();
    for (name, entity) in [("root_changed", root), ("unrelated_changed", unrelated)] {
        let mut marked = false;
        group.bench_function(name, |bencher| {
            bencher.iter(|| {
                if marked {
                    world.entity_mut(entity).remove::<Marker>();
                } else {
                    world.entity_mut(entity).insert(Marker);
                }
                marked = !marked;
                let mut sum = 0.0;
                for (position, parent) in up.iter(&world) {
                    sum += position.0 * parent.0;
                }
                black_box(sum);
            });
        });
    }

    group.finish();
}

/// Iterates `(&Position, Up<&Position, Pair<Under>>)` over 10,000 entities in 1,000 tables, half
/// of them under an ancestor without `Position`, whose rows the query skips.
fn up_pair_skip(c: &mut Criterion) {
    let mut group = c.benchmark_group("up_pair_skip");
    group.warm_up_time(core::time::Duration::from_millis(500));
    group.measurement_time(core::time::Duration::from_secs(4));

    let mut world = World::new();
    let under = world.register_component::<Under>();
    world
        .entity_mut(under.entity())
        .insert((PairIsTag, Traversable));
    let with = world.spawn(Position(1.0)).id();
    let without = world.spawn_empty().id();
    for i in 0..1_000 {
        let root = if i % 2 == 0 { with } else { without };
        let parent = world.spawn_empty().insert_pair(root, Under).id();
        for j in 0..10 {
            world.spawn(Position(j as f32)).insert_pair(parent, Under);
        }
    }
    let mut up = world.query::<(&Position, Up<&Position, Pair<Under>>)>();
    assert_eq!(up.iter(&world).count(), 5_000);

    group.bench_function("half_missing", |bencher| {
        bencher.iter(|| {
            let mut sum = 0.0;
            for (position, parent) in up.iter(&world) {
                sum += position.0 * parent.0;
            }
            black_box(sum);
        });
    });

    group.finish();
}
