use bevy_ecs::{
    component::{PairIsTag, Traversable},
    prelude::*,
    query::{Pair, Pairs, Up},
};
use core::hint::black_box;
use criterion::{criterion_group, Criterion};

criterion_group!(
    benches,
    up_child_of,
    up_pair,
    up_pair_rebuild,
    up_pair_skip,
    up_pair_rematch,
    up_pair_churn,
    traversal_writer
);

#[derive(Component, Clone, Copy)]
struct Position(f32);

/// A traversable pair relationship.
#[derive(Component)]
struct Under;

#[derive(Component)]
struct Marker;

/// A traversable pair relationship that `Up<_, Pair<Under>>` does not follow.
#[derive(Component)]
struct Near;

/// A pair relationship that is not traversable.
#[derive(Component)]
struct Likes;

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

/// 10,000 entities in 1,000 tables under one root, iterated after `Position` is toggled on the
/// root, which changes the source of every table: half the time all of them have one, and half
/// the time none.
fn up_pair_rematch(c: &mut Criterion) {
    let mut group = c.benchmark_group("up_pair_rematch");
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

    let mut has_position = true;
    group.bench_function("toggle_root_position", |bencher| {
        bencher.iter(|| {
            if has_position {
                world.entity_mut(root).remove::<Position>();
            } else {
                world.entity_mut(root).insert(Position(1.0));
            }
            has_position = !has_position;
            let mut sum = 0.0;
            for (position, parent) in up.iter(&world) {
                sum += position.0 * parent.0;
            }
            black_box(sum);
        });
    });

    group.finish();
}

/// 10,000 entities in 1,000 tables under one root, iterated after a target of another pair
/// relationship is spawned, paired and despawned, which frees an archetype: for a relationship
/// that is not traversable, and for a traversable one that the query does not follow.
fn up_pair_churn(c: &mut Criterion) {
    let mut group = c.benchmark_group("up_pair_churn");
    group.warm_up_time(core::time::Duration::from_millis(500));
    group.measurement_time(core::time::Duration::from_secs(4));

    let mut world = World::new();
    for id in [
        world.register_component::<Under>(),
        world.register_component::<Near>(),
    ] {
        world
            .entity_mut(id.entity())
            .insert((PairIsTag, Traversable));
    }
    let root = world.spawn(Position(1.0)).id();
    for _ in 0..1_000 {
        let parent = world.spawn_empty().insert_pair(root, Under).id();
        for i in 0..10 {
            world.spawn(Position(i as f32)).insert_pair(parent, Under);
        }
    }
    let mut up = world.query::<(&Position, Up<&Position, Pair<Under>>)>();
    assert_eq!(up.iter(&world).count(), 10_000);
    let holder = world.spawn(Marker).id();

    fn churn<R: Component>(
        world: &mut World,
        holder: Entity,
        relationship: R,
        up: &mut QueryState<(&'static Position, Up<&'static Position, Pair<Under>>)>,
    ) {
        let target = world.spawn_empty().id();
        world.entity_mut(holder).insert_pair(target, relationship);
        world.despawn(target);
        let mut sum = 0.0;
        for (position, parent) in up.iter(world) {
            sum += position.0 * parent.0;
        }
        black_box(sum);
    }

    group.bench_function("not_traversable", |bencher| {
        bencher.iter(|| churn(&mut world, holder, Likes, &mut up));
    });
    group.bench_function("other_traversable", |bencher| {
        bencher.iter(|| churn(&mut world, holder, Near, &mut up));
    });

    group.finish();
}

macro_rules! filler {
    ($($name:ident),*) => {
        $(
            #[derive(Component, Default)]
            struct $name(#[expect(dead_code, reason = "only the layout matters")] u32);
        )*
    };
}

filler!(F0, F1, F2, F3, F4, F5, F6, F7, F8, F9, F10, F11, F12, F13, F14, F15, F16, F17, F18, F19);

/// Twenty components, nested because tuples implement `Default` up to twelve elements.
type Filler = (
    (F0, F1, F2, F3, F4, F5, F6, F7, F8, F9),
    (F10, F11, F12, F13, F14, F15, F16, F17, F18, F19),
);

/// The cost of recording the structural changes of traversable targets: `Marker` is inserted on
/// or removed from 1,000 targets, each with 20 components, with no traversal query, and with one
/// that depends on two ids.
fn traversal_writer(c: &mut Criterion) {
    let mut group = c.benchmark_group("traversal_writer");
    group.warm_up_time(core::time::Duration::from_millis(500));
    group.measurement_time(core::time::Duration::from_secs(4));

    for with_query in [false, true] {
        let mut world = World::new();
        let under = world.register_component::<Under>();
        world
            .entity_mut(under.entity())
            .insert((PairIsTag, Traversable));
        let targets: Vec<Entity> = (0..1_000)
            .map(|_| {
                let target = world.spawn(Filler::default()).id();
                world.spawn_empty().insert_pair(target, Under);
                target
            })
            .collect();
        let mut up = with_query.then(|| world.query::<Up<&Position, Pair<Under>>>());
        let mut marked = false;
        let name = if with_query { "one_query" } else { "no_query" };
        group.bench_function(name, |bencher| {
            bencher.iter(|| {
                for &target in &targets {
                    if marked {
                        world.entity_mut(target).remove::<Marker>();
                    } else {
                        world.entity_mut(target).insert(Marker);
                    }
                }
                marked = !marked;
                if let Some(up) = &mut up {
                    black_box(up.iter(&world).count());
                }
            });
        });
    }

    group.finish();
}
