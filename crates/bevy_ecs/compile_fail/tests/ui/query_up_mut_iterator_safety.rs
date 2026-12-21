use bevy_ecs::prelude::*;
use bevy_ecs::query::Up;

#[derive(Component)]
struct Position(f32);

fn collect(mut query: Query<(Entity, Up<&mut Position>)>) {
    // Siblings hold a `Mut` to the same ancestor's `Position`, so two items must not be alive at
    // once.
    let items: Vec<_> = query.iter_mut().collect();
    //~^ E0599
}

fn for_loop(mut query: Query<(Entity, Up<&mut Position>)>) {
    for (_, mut position) in query.iter_mut() {
        //~^ E0277
        position.0 += 1.0;
    }
}

fn main() {}
