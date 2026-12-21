//! A differential test of the traversal caches: random structural changes, after each of which
//! long-lived query states must agree with fresh ones.
//!
//! A fresh [`QueryState`] has no cache, so any difference is a missed or wrong invalidation.
//! The seeds are fixed; set `BEVY_TRAVERSAL_SEEDS` to a number of seeds to run more.

use crate::{
    component::{Exclusive, OnDespawnTarget, PairIsTag, Traversable},
    entity::EntityHashMap,
    entity_disabling::DefaultQueryFilters,
    error::ignore,
    prelude::*,
    query::{Pair, QueryEntityError, SelfUp, Up},
    storage::TableId,
    system::entity_command,
    world::{CommandQueue, DeferredWorld},
};
use alloc::{format, string::String, vec::Vec};
use rand::{rngs::Xoshiro128PlusPlus, RngExt, SeedableRng};

#[derive(Component, Debug, PartialEq)]
struct Position(u32);

#[derive(Component, Debug, PartialEq)]
#[component(storage = "SparseSet")]
struct Sparse(u32);

#[derive(Component)]
struct Marker;

/// Exclusive, so inserting a pair reparents.
#[derive(Component)]
struct Under;

/// Several targets per entity.
#[derive(Component)]
struct Near;

/// Component entities used as targets: their pairs survive [`World::clear_entities`].
#[derive(Component)]
struct TargetA;

#[derive(Component)]
struct TargetB;

const STEPS: usize = 300;
const DEFAULT_SEEDS: u64 = 24;

/// The world under test, and what the test knows about it.
struct Harness {
    world: World,
    rng: Xoshiro128PlusPlus,
    /// Spawn order, so that a pair only points at an older entity and no cycle forms.
    ranks: EntityHashMap<u64>,
    next_rank: u64,
    /// Component entities that are always alive and may be targets.
    fixed: [Entity; 2],
    /// Whether this seed uses `clear_entities`.
    clears: bool,
    log: Vec<String>,
}

impl Harness {
    fn new(seed: u64) -> Self {
        let mut rng = Xoshiro128PlusPlus::seed_from_u64(seed);
        let mut world = World::new();
        // `clear_entities` despawns resources too, so a fresh state would lose the default
        // filters that a long-lived one keeps.
        world.remove_resource::<DefaultQueryFilters>();
        let policies = [OnDespawnTarget::Remove, OnDespawnTarget::Despawn];
        let under = world.register_component::<Under>();
        world.entity_mut(under.entity()).insert((
            Exclusive,
            PairIsTag,
            Traversable,
            policies[rng.random_range(0..2)],
        ));
        let near = world.register_component::<Near>();
        world.entity_mut(near.entity()).insert((
            PairIsTag,
            Traversable,
            policies[rng.random_range(0..2)],
        ));
        // `clear_entities` despawns observers without unregistering them, so seeds use either
        // the observer or `clear_entities`.
        let observe = seed.is_multiple_of(2);
        if observe {
            // Moves a target while its holder is despawned or loses `Marker`.
            world.add_observer(|remove: On<Remove<Marker>>, mut world: DeferredWorld| {
                let under = world.components().component_id::<Under>().unwrap();
                let Some(wildcard) = world.components().relationship_wildcard(under) else {
                    return;
                };
                let Ok(entity) = world.get_entity(remove.entity) else {
                    return;
                };
                let targets: Vec<Entity> = entity
                    .archetype()
                    .wildcard_pair_records(wildcard)
                    .iter()
                    .map(|pair| pair.target)
                    .collect();
                for target in targets {
                    world.commands().entity(target).try_insert(Position(99));
                }
            });
        }
        let fixed = [
            world.register_component::<TargetA>().entity(),
            world.register_component::<TargetB>().entity(),
        ];
        let mut harness = Self {
            world,
            rng,
            ranks: EntityHashMap::default(),
            next_rank: 0,
            fixed,
            clears: !observe,
            log: Vec::new(),
        };
        for entity in fixed {
            harness.rank(entity);
        }
        harness
    }

    fn rank(&mut self, entity: Entity) {
        self.ranks.insert(entity, self.next_rank);
        self.next_rank += 1;
    }

    /// The live entities the test spawned, oldest first, then the fixed targets.
    fn live(&self) -> Vec<Entity> {
        let mut live: Vec<Entity> = self
            .ranks
            .keys()
            .copied()
            .filter(|&e| self.world.get_entity(e).is_ok())
            .collect();
        live.sort_by_key(|e| self.ranks[e]);
        live
    }

    /// A random live entity that is not a fixed target.
    fn pick(&mut self) -> Option<Entity> {
        let live: Vec<Entity> = self
            .live()
            .into_iter()
            .filter(|e| !self.fixed.contains(e))
            .collect();
        (!live.is_empty()).then(|| live[self.rng.random_range(0..live.len())])
    }

    /// A random live entity older than `entity`, fixed targets included.
    fn older_than(&mut self, entity: Entity) -> Option<Entity> {
        let rank = self.ranks[&entity];
        let older: Vec<Entity> = self
            .live()
            .into_iter()
            .filter(|e| self.ranks[e] < rank)
            .collect();
        (!older.is_empty()).then(|| older[self.rng.random_range(0..older.len())])
    }

    /// The targets of `entity`'s pairs of `R`.
    fn targets<R: Component>(&self, entity: Entity) -> Vec<Entity> {
        let Some(relationship) = self.world.component_id::<R>() else {
            return Vec::new();
        };
        let Some(wildcard) = self.world.components().relationship_wildcard(relationship) else {
            return Vec::new();
        };
        self.world
            .entity(entity)
            .archetype()
            .wildcard_pair_records(wildcard)
            .iter()
            .map(|pair| pair.target)
            .collect()
    }

    fn spawn(&mut self) -> Entity {
        let mut entity = self.world.spawn_empty();
        if self.rng.random_bool(0.5) {
            entity.insert(Position(self.rng.random_range(0..100)));
        }
        if self.rng.random_bool(0.2) {
            entity.insert(Sparse(self.rng.random_range(0..100)));
        }
        if self.rng.random_bool(0.2) {
            entity.insert(Marker);
        }
        let id = entity.id();
        self.rank(id);
        id
    }

    /// Applies one random operation directly to the world.
    fn step(&mut self) {
        let op = self.rng.random_range(0..100);
        match op {
            0..12 => {
                let e = self.spawn();
                self.log.push(format!("spawn {e}"));
            }
            12..20 => {
                if let Some(e) = self.pick() {
                    self.log.push(format!("despawn {e}"));
                    self.world.despawn(e);
                }
            }
            20..32 => {
                let target = self.random_target();
                if let Some(e) = target {
                    if self.world.entity(e).contains::<Position>() {
                        self.log.push(format!("remove Position {e}"));
                        self.world.entity_mut(e).remove::<Position>();
                    } else {
                        self.log.push(format!("insert Position {e}"));
                        self.world.entity_mut(e).insert(Position(op));
                    }
                }
            }
            32..38 => {
                if let Some(e) = self.random_target() {
                    if self.world.entity(e).contains::<Sparse>() {
                        self.log.push(format!("remove Sparse {e}"));
                        self.world.entity_mut(e).remove::<Sparse>();
                    } else {
                        self.log.push(format!("insert Sparse {e}"));
                        self.world.entity_mut(e).insert(Sparse(op));
                    }
                }
            }
            38..44 => {
                if let Some(e) = self.random_target() {
                    if self.world.entity(e).contains::<Marker>() {
                        self.log.push(format!("remove Marker {e}"));
                        self.world.entity_mut(e).remove::<Marker>();
                    } else {
                        self.log.push(format!("insert Marker {e}"));
                        self.world.entity_mut(e).insert(Marker);
                    }
                }
            }
            44..62 => {
                if let Some(e) = self.pick()
                    && let Some(target) = self.older_than(e)
                {
                    self.log.push(format!("insert_pair Under {e} -> {target}"));
                    self.world.entity_mut(e).insert_pair(target, Under);
                }
            }
            62..68 => {
                if let Some(e) = self.pick()
                    && let Some(&target) = self.targets::<Under>(e).first()
                {
                    self.log.push(format!("remove_pair Under {e} -> {target}"));
                    self.world.entity_mut(e).remove_pair::<Under>(target);
                }
            }
            68..78 => {
                if let Some(e) = self.pick()
                    && let Some(target) = self.older_than(e)
                {
                    self.log.push(format!("insert_pair Near {e} -> {target}"));
                    self.world.entity_mut(e).insert_pair(target, Near);
                }
            }
            78..82 => {
                if let Some(e) = self.pick()
                    && let Some(&target) = self.targets::<Near>(e).first()
                {
                    self.log.push(format!("remove_pair Near {e} -> {target}"));
                    self.world.entity_mut(e).remove_pair::<Near>(target);
                }
            }
            82..99 => self.commands(),
            _ if !self.clears => {}
            _ => {
                self.log.push(String::from("clear_entities"));
                self.world.clear_entities();
                let fixed = self.fixed;
                self.ranks.retain(|e, _| fixed.contains(e));
            }
        }
    }

    /// A random entity to change, fixed targets included.
    fn random_target(&mut self) -> Option<Entity> {
        let live = self.live();
        (!live.is_empty()).then(|| live[self.rng.random_range(0..live.len())])
    }

    /// Queues a few operations, including pairs to targets despawned in the same batch, and
    /// applies them.
    fn commands(&mut self) {
        let mut queue = CommandQueue::default();
        let count = self.rng.random_range(1..6);
        let mut ops = Vec::new();
        for _ in 0..count {
            let Some(e) = self.pick() else {
                break;
            };
            match self.rng.random_range(0..5) {
                0 => ops.push((0, e, e)),
                1 => ops.push((1, e, e)),
                2 => {
                    if let Some(target) = self.older_than(e) {
                        ops.push((2, e, target));
                    }
                }
                3 => {
                    if let Some(&target) = self.targets::<Under>(e).first() {
                        ops.push((3, e, target));
                    }
                }
                _ => ops.push((4, e, e)),
            }
        }
        self.log.push(format!("commands {ops:?}"));
        let mut commands = Commands::new(&mut queue, &self.world);
        for (op, e, target) in ops {
            let mut entity = commands.entity(e);
            match op {
                0 => {
                    entity.try_insert(Position(7));
                }
                1 => {
                    entity.try_remove::<Position>();
                }
                2 => {
                    entity.queue_handled(entity_command::insert_pair(target, Under), ignore);
                }
                3 => {
                    entity.queue_handled(entity_command::remove_pair::<Under>(target), ignore);
                }
                _ => {
                    entity.try_despawn();
                }
            }
        }
        queue.apply(&mut self.world);
    }
}

/// What a query state gives: its items, its non-empty matched tables, and `get` for each live
/// entity, which is `None` if the entity does not match.
type Snapshot<T> = (Vec<T>, Vec<usize>, Vec<(Entity, Option<T>)>);

macro_rules! snapshot {
    ($world:expr, $state:expr, $live:expr, |$item:pat_param| $map:expr) => {{
        let world: &World = $world;
        let state = $state;
        let mut items: Vec<_> = state.iter(world).map(|$item| $map).collect();
        items.sort();
        let mut tables: Vec<usize> = state
            .matched_tables()
            .filter(|&id| !world.storages().tables[id].is_empty())
            .map(TableId::as_usize)
            .collect();
        tables.sort();
        let gets: Vec<_> = $live
            .iter()
            .map(|&e| {
                let item = match state.get(world, e) {
                    Ok($item) => Some($map),
                    Err(QueryEntityError::QueryDoesNotMatch(..)) => None,
                    Err(error) => panic!("unexpected error for {e}: {error:?}"),
                };
                (e, item)
            })
            .collect();
        let snapshot: Snapshot<_> = (items, tables, gets);
        snapshot
    }};
}

/// Runs `$body` with the long-lived state and a fresh one, and compares their snapshots.
macro_rules! compare {
    ($harness:expr, $live:expr, $name:literal, $long:expr, $ty:ty, |$item:pat_param| $map:expr) => {{
        let long = snapshot!(&$harness.world, $long, $live, |$item| $map);
        let mut fresh_state = $harness.world.query_filtered::<$ty, ()>();
        let fresh = snapshot!(&$harness.world, &mut fresh_state, $live, |$item| $map);
        if long != fresh {
            panic!(
                "{} differs from a fresh state after:\n{}\nlong-lived: {:?}\nfresh: {:?}",
                $name,
                $harness.log.join("\n"),
                long,
                fresh
            );
        }
    }};
}

type UpPosition = (Entity, Up<&'static Position, Pair<Under>>);
type SelfUpPosition = (Entity, SelfUp<&'static Position, Pair<Under>>);
type OptionUp = (Entity, Option<Up<&'static Position, Pair<Under>>>);
type TwoUps = (
    Entity,
    Up<&'static Position, Pair<Under>>,
    Up<&'static Sparse, Pair<Near>>,
);

fn run(seed: u64) {
    let mut h = Harness::new(seed);
    h.log.push(format!("seed {seed}"));
    let mut up = h.world.query::<UpPosition>();
    let mut self_up = h.world.query::<SelfUpPosition>();
    let mut filter = h
        .world
        .query_filtered::<Entity, Up<With<Marker>, Pair<Under>>>();
    let mut option = h.world.query::<OptionUp>();
    let mut two = h.world.query::<TwoUps>();
    for _ in 0..STEPS {
        h.step();
        let live = h.live();
        compare!(h, &live, "Up", &mut up, UpPosition, |(e, p)| (
            e,
            p.source(),
            p.0
        ));
        compare!(
            h,
            &live,
            "SelfUp",
            &mut self_up,
            SelfUpPosition,
            |(e, p)| (e, p.source(), p.0)
        );
        let long = snapshot!(&h.world, &mut filter, &live, |e| e);
        let mut fresh_state = h
            .world
            .query_filtered::<Entity, Up<With<Marker>, Pair<Under>>>();
        let fresh = snapshot!(&h.world, &mut fresh_state, &live, |e| e);
        assert_eq!(long, fresh, "Up filter, after:\n{}", h.log.join("\n"));
        compare!(h, &live, "Option<Up>", &mut option, OptionUp, |(e, p)| (
            e,
            p.map(|p| p.source())
        ));
        compare!(h, &live, "two Ups", &mut two, TwoUps, |(e, p, s)| (
            e,
            p.source(),
            s.source()
        ));
    }
}

#[test]
fn long_lived_states_agree_with_fresh_ones() {
    let seeds = std::env::var("BEVY_TRAVERSAL_SEEDS")
        .ok()
        .and_then(|seeds| seeds.parse().ok())
        .unwrap_or(DEFAULT_SEEDS);
    for seed in 0..seeds {
        run(seed);
    }
}
