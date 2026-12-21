use bevy_ecs::prelude::*;
use bevy_ecs::query::Src;

#[derive(Component)]
struct Position(f32);

#[derive(Component)]
struct TimeOfDay(u8);

fn collect(mut query: Query<(&Position, Src<&mut TimeOfDay>)>) {
    // Every item holds a `Mut` to the same `TimeOfDay`, so two items must not be alive at once.
    let items: Vec<_> = query.iter_mut().collect();
    //~^ E0599
}

fn for_loop(mut query: Query<(&Position, Src<&mut TimeOfDay>)>) {
    for (_, mut time) in query.iter_mut() {
        //~^ E0277
        time.0 += 1;
    }
}

fn main() {}
