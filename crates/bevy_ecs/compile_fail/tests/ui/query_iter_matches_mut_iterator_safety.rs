use bevy_ecs::prelude::*;
use bevy_ecs::query::PairMatch;

#[derive(Component)]
struct Position(f32);

#[derive(Component)]
struct Eats;

fn system(mut query: Query<(&mut Position, PairMatch<&Eats>)>) {
    // An entity is yielded once per pair, so two items could hold the same `Mut<Position>`.
    let items: Vec<_> = query.iter_matches_mut().collect();
    //~^ E0599
}

fn main() {}
