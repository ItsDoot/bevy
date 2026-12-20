use crate::{
    bundle::BundleRemover,
    change_detection::MaybeLocation,
    component::Component,
    entity::{Entity, EntityCloner},
    lifecycle::{Add, Remove},
    observer::On,
    prelude::{Has, With},
    query::QueryState,
    relationship::{Fragmentation, Relationship, RelationshipHookMode, RelationshipTarget},
    resource::Resource,
    world::World,
};
use alloc::{vec, vec::Vec};

#[derive(Component, Clone, Debug, PartialEq)]
#[relationship(relationship_target = Members, fragmenting)]
struct MemberOf(Entity);

#[derive(Component, Clone, Debug)]
#[relationship_target(relationship = MemberOf)]
struct Members(Vec<Entity>);

#[derive(Component, Clone, Debug, PartialEq)]
#[relationship(relationship_target = LikedBy, fragmenting, non_exclusive)]
struct Likes(Entity);

#[derive(Component, Debug)]
#[relationship_target(relationship = Likes)]
struct LikedBy(Vec<Entity>);

#[derive(Component, Debug)]
#[relationship(relationship_target = OwnedItems, fragmenting)]
struct OwnedBy(Entity);

#[derive(Component, Debug)]
#[relationship_target(relationship = OwnedBy, linked_spawn)]
struct OwnedItems(Vec<Entity>);

#[derive(Component, Clone)]
struct Marker;

fn sorted(mut entities: Vec<Entity>) -> Vec<Entity> {
    entities.sort();
    entities
}

fn members(world: &World, target: Entity) -> Vec<Entity> {
    let mut members: Vec<Entity> = world
        .get::<Members>(target)
        .map(|members| members.iter().collect())
        .unwrap_or_default();
    members.sort();
    members
}

fn related<R: Relationship>(world: &mut World, target: Entity) -> Vec<Entity> {
    let mut query = QueryState::<Entity>::new(world);
    let mut entities: Vec<Entity> = query.iter_related::<R>(world, target).collect();
    entities.sort();
    entities
}

#[test]
fn derive_sets_fragmentation() {
    assert_eq!(MemberOf::FRAGMENTATION, Fragmentation::Exclusive);
    assert_eq!(Likes::FRAGMENTATION, Fragmentation::NonExclusive);
}

#[test]
fn targets_split_archetypes() {
    let mut world = World::new();
    let a = world.spawn_empty().id();
    let b = world.spawn_empty().id();
    let x = world.spawn(MemberOf(a)).id();
    let y = world.spawn(MemberOf(a)).id();
    let z = world.spawn(MemberOf(b)).id();

    let location = |entity: Entity| world.entity(entity).location().archetype_id;
    assert_eq!(location(x), location(y));
    assert_ne!(location(x), location(z));

    assert_eq!(world.get::<MemberOf>(x), Some(&MemberOf(a)));
    assert_eq!(world.get::<MemberOf>(z), Some(&MemberOf(b)));
    assert_eq!(members(&world, a), sorted(vec![x, y]));
    assert_eq!(members(&world, b), vec![z]);

    let mut query = QueryState::<(Entity, &MemberOf)>::new(&mut world);
    let mut all: Vec<(Entity, Entity)> = query
        .iter(&world)
        .map(|(entity, member_of)| (entity, member_of.0))
        .collect();
    all.sort();
    let mut expected = vec![(x, a), (y, a), (z, b)];
    expected.sort();
    assert_eq!(all, expected);

    let mut query = QueryState::<Entity, With<MemberOf>>::new(&mut world);
    assert_eq!(query.iter(&world).count(), 3);
    let mut query = QueryState::<Has<MemberOf>>::new(&mut world);
    assert!(query.get(&world, x).unwrap());

    assert_eq!(related::<MemberOf>(&mut world, a), sorted(vec![x, y]));
    assert_eq!(related::<MemberOf>(&mut world, b), vec![z]);
}

#[test]
fn iter_related_applies_query_filters() {
    let mut world = World::new();
    let a = world.spawn_empty().id();
    let x = world.spawn((MemberOf(a), Marker)).id();
    world.spawn(MemberOf(a));

    let mut query = QueryState::<Entity, With<Marker>>::new(&mut world);
    let entities: Vec<Entity> = query.iter_related::<MemberOf>(&world, a).collect();
    assert_eq!(entities, vec![x]);

    let unrelated = world.spawn_empty().id();
    assert_eq!(related::<MemberOf>(&mut world, unrelated), vec![]);
}

#[test]
fn exclusive_insert_replaces_target() {
    let mut world = World::new();
    let a = world.spawn_empty().id();
    let b = world.spawn_empty().id();
    let x = world.spawn((MemberOf(a), Marker)).id();

    world.entity_mut(x).insert(MemberOf(b));
    assert_eq!(world.get::<MemberOf>(x), Some(&MemberOf(b)));
    assert!(world.entity(x).contains::<Marker>());
    assert_eq!(world.entity(x).relationships::<MemberOf>().count(), 1);
    assert_eq!(members(&world, a), vec![]);
    assert_eq!(members(&world, b), vec![x]);
    assert_eq!(related::<MemberOf>(&mut world, a), vec![]);
    assert_eq!(related::<MemberOf>(&mut world, b), vec![x]);

    // Inserting the same target again changes nothing.
    world.entity_mut(x).insert(MemberOf(b));
    assert_eq!(members(&world, b), vec![x]);
}

#[test]
fn exclusive_insert_if_new_keeps_target() {
    let mut world = World::new();
    let a = world.spawn_empty().id();
    let b = world.spawn_empty().id();
    let x = world.spawn(MemberOf(a)).id();

    world.entity_mut(x).insert_if_new(MemberOf(b));
    assert_eq!(world.get::<MemberOf>(x), Some(&MemberOf(a)));
    assert_eq!(members(&world, a), vec![x]);
    assert_eq!(members(&world, b), vec![]);
}

#[test]
fn remove_relationship() {
    let mut world = World::new();
    let a = world.spawn_empty().id();
    let x = world.spawn((MemberOf(a), Marker)).id();

    world.entity_mut(x).remove::<MemberOf>();
    assert!(!world.entity(x).contains::<MemberOf>());
    assert!(world.entity(x).contains::<Marker>());
    assert!(world.get::<Members>(a).is_none());
    assert_eq!(related::<MemberOf>(&mut world, a), vec![]);
}

#[test]
fn non_exclusive_relates_to_many_targets() {
    let mut world = World::new();
    let a = world.spawn_empty().id();
    let b = world.spawn_empty().id();
    let c = world.spawn_empty().id();
    let x = world.spawn(Likes(a)).id();
    world.entity_mut(x).insert(Likes(b));
    world.entity_mut(x).insert(Likes(c));

    let mut targets: Vec<Entity> = world
        .entity(x)
        .relationships::<Likes>()
        .map(|likes| likes.0)
        .collect();
    targets.sort();
    assert_eq!(targets, sorted(vec![a, b, c]));
    assert_eq!(world.entity(x).get_related::<Likes>(b), Some(&Likes(b)));
    for target in [a, b, c] {
        assert_eq!(
            world
                .get::<LikedBy>(target)
                .unwrap()
                .iter()
                .collect::<Vec<_>>(),
            vec![x]
        );
        assert_eq!(related::<Likes>(&mut world, target), vec![x]);
    }

    world.entity_mut(x).remove_pair::<Likes>(b);
    assert!(world.entity(x).get_related::<Likes>(b).is_none());
    assert!(world.entity(x).get_related::<Likes>(a).is_some());
    assert!(world.get::<LikedBy>(b).is_none());
    assert_eq!(world.entity(x).relationships::<Likes>().count(), 2);

    let taken = world.entity_mut(x).take_pair::<Likes>(c);
    assert_eq!(taken, Some(Likes(c)));
    assert!(world.get::<LikedBy>(c).is_none());

    world.entity_mut(x).remove::<Likes>();
    assert_eq!(world.entity(x).relationships::<Likes>().count(), 0);
    assert!(world.get::<LikedBy>(a).is_none());
}

#[test]
fn removing_target_component_removes_only_its_pair() {
    let mut world = World::new();
    let a = world.spawn_empty().id();
    let b = world.spawn_empty().id();
    let x = world.spawn(Likes(a)).id();
    world.entity_mut(x).insert(Likes(b));

    world.entity_mut(a).remove::<LikedBy>();
    world.flush();
    assert!(world.entity(x).get_related::<Likes>(a).is_none());
    assert!(world.entity(x).get_related::<Likes>(b).is_some());
}

#[test]
fn spawn_and_insert_batches() {
    let mut world = World::new();
    let a = world.spawn_empty().id();
    let b = world.spawn_empty().id();
    let spawned: Vec<Entity> = world
        .spawn_batch([MemberOf(a), MemberOf(b), MemberOf(a)])
        .collect();
    assert_eq!(members(&world, a), sorted(vec![spawned[0], spawned[2]]));
    assert_eq!(members(&world, b), vec![spawned[1]]);

    let x = world.spawn_empty().id();
    let y = world.spawn_empty().id();
    world.insert_batch([(x, MemberOf(b)), (y, MemberOf(a))]);
    assert_eq!(world.get::<MemberOf>(x), Some(&MemberOf(b)));
    assert_eq!(world.get::<MemberOf>(y), Some(&MemberOf(a)));
    assert_eq!(
        related::<MemberOf>(&mut world, b),
        sorted(vec![spawned[1], x])
    );
}

#[test]
fn despawned_target_releases_pair() {
    let mut world = World::new();
    let archetypes_before = world.archetypes().len();
    let a = world.spawn_empty().id();
    let x = world.spawn(MemberOf(a)).id();
    let relationship = world.component_id::<MemberOf>().unwrap();
    assert!(world.components().get_pair_id(relationship, a).is_some());

    world.despawn(a);
    assert!(!world.entity(x).contains::<MemberOf>());
    assert!(world.components().get_pair_id(relationship, a).is_none());
    assert_eq!(world.components().pair_count(), 0);

    world.despawn(x);
    world.remove_empty_archetypes();
    assert_eq!(world.archetypes().len(), archetypes_before);
}

#[test]
fn pair_is_kept_while_entities_have_it() {
    let mut world = World::new();
    let a = world.spawn_empty().id();
    let x = world.spawn(MemberOf(a)).id();
    let relationship = world.component_id::<MemberOf>().unwrap();
    let pair = world.components().get_pair_id(relationship, a).unwrap();

    // Despawn the target without running the hook that removes the relationship.
    let members_id = world.component_id::<Members>().unwrap();
    world.entity_mut(a).remove_by_ids_with_caller(
        &[members_id],
        MaybeLocation::caller(),
        RelationshipHookMode::Skip,
        BundleRemover::empty_pre_remove,
    );
    world.despawn(a);
    assert!(world.entity(x).contains_id(pair));
    assert_eq!(world.components().get_pair(pair), Some((relationship, a)));

    world.entity_mut(x).remove::<MemberOf>();
    assert!(world.components().get_pair(pair).is_none());
}

#[test]
fn invalid_target_is_removed_and_released() {
    let mut world = World::new();
    let a = world.spawn_empty().id();
    world.despawn(a);
    let x = world.spawn(MemberOf(a)).id();
    world.flush();
    assert!(!world.entity(x).contains::<MemberOf>());
    assert_eq!(world.components().pair_count(), 0);
}

#[test]
fn self_reference_is_removed() {
    let mut world = World::new();
    let x = world.spawn_empty().id();
    world.entity_mut(x).insert(Likes(x));
    world.flush();
    assert_eq!(world.entity(x).relationships::<Likes>().count(), 0);
}

#[test]
fn linked_spawn_despawns_sources() {
    let mut world = World::new();
    let owner = world.spawn_empty().id();
    let item = world.spawn(OwnedBy(owner)).id();
    world.despawn(owner);
    assert!(world.get_entity(item).is_err());
    assert_eq!(world.components().pair_count(), 0);
}

#[test]
fn observers_see_the_relationship() {
    #[derive(Resource, Default)]
    struct Events(Vec<(&'static str, Entity)>);

    let mut world = World::new();
    world.init_resource::<Events>();
    world.add_observer(
        |add: On<Add<MemberOf>>, mut events: crate::system::ResMut<Events>| {
            events.0.push(("add", add.entity));
        },
    );
    world.add_observer(
        |remove: On<Remove<MemberOf>>, mut events: crate::system::ResMut<Events>| {
            events.0.push(("remove", remove.entity));
        },
    );
    let a = world.spawn_empty().id();
    let b = world.spawn_empty().id();
    let x = world.spawn(MemberOf(a)).id();
    world.entity_mut(x).insert(MemberOf(b));
    world.entity_mut(x).remove::<MemberOf>();
    assert_eq!(
        world.resource::<Events>().0,
        vec![("add", x), ("remove", x), ("add", x), ("remove", x)]
    );
}

#[test]
fn dynamic_insert_and_remove() {
    let mut world = World::new();
    let a = world.spawn_empty().id();
    let b = world.spawn_empty().id();
    let relationship = world.register_component::<Likes>();
    let x = world.spawn_empty().id();
    for target in [a, b] {
        crate::ptr::OwningPtr::make(Likes(target), |ptr| {
            // SAFETY: `ptr` points to a `Likes`.
            unsafe { world.entity_mut(x).insert_by_id(relationship, ptr) };
        });
    }
    assert_eq!(world.entity(x).relationships::<Likes>().count(), 2);

    let pair = world.components().get_pair_id(relationship, a).unwrap();
    world.entity_mut(x).remove_by_id(pair);
    assert!(world.entity(x).get_related::<Likes>(a).is_none());
    assert!(world.entity(x).get_related::<Likes>(b).is_some());

    world.entity_mut(x).remove_by_id(relationship);
    assert_eq!(world.entity(x).relationships::<Likes>().count(), 0);
}

#[test]
fn retain_keeps_pairs_of_retained_relationship() {
    let mut world = World::new();
    let a = world.spawn_empty().id();
    let b = world.spawn_empty().id();
    let x = world.spawn((Likes(a), Marker)).id();
    world.entity_mut(x).insert(Likes(b));

    world.entity_mut(x).retain::<Likes>();
    assert!(!world.entity(x).contains::<Marker>());
    assert_eq!(world.entity(x).relationships::<Likes>().count(), 2);

    world.entity_mut(x).retain::<Marker>();
    assert_eq!(world.entity(x).relationships::<Likes>().count(), 0);
}

#[test]
fn clone_entity_keeps_target() {
    let mut world = World::new();
    let a = world.spawn_empty().id();
    let x = world.spawn((MemberOf(a), Marker)).id();
    let clone = world.entity_mut(x).clone_and_spawn();
    assert_eq!(world.get::<MemberOf>(clone), Some(&MemberOf(a)));
    assert_eq!(members(&world, a), sorted(vec![x, clone]));
}

#[test]
#[should_panic(expected = "fragmenting relationships cannot be modified in place")]
fn modify_component_panics() {
    let mut world = World::new();
    let a = world.spawn_empty().id();
    let b = world.spawn_empty().id();
    let x = world.spawn(MemberOf(a)).id();
    let _ = world.modify_component::<MemberOf, _>(x, |member_of| member_of.set_risky(b));
}

#[test]
fn clone_filters_apply_to_pairs() {
    let mut world = World::new();
    let a = world.spawn_empty().id();
    let b = world.spawn_empty().id();
    let x = world.spawn((Likes(a), Marker)).id();
    world.entity_mut(x).insert(Likes(b));

    let denied = world.spawn_empty().id();
    EntityCloner::build_opt_out(&mut world)
        .deny::<Likes>()
        .clone_entity(x, denied);
    assert!(world.entity(denied).contains::<Marker>());
    assert_eq!(world.entity(denied).relationships::<Likes>().count(), 0);

    let allowed = world.spawn_empty().id();
    EntityCloner::build_opt_in(&mut world)
        .allow::<Likes>()
        .clone_entity(x, allowed);
    assert!(!world.entity(allowed).contains::<Marker>());
    assert_eq!(world.entity(allowed).relationships::<Likes>().count(), 2);
}

#[test]
fn moving_target_retargets_pairs() {
    let mut world = World::new();
    let a = world.spawn_empty().id();
    let x = world.spawn((MemberOf(a), Marker)).id();
    let new_target = world.spawn_empty().id();

    EntityCloner::build_opt_out(&mut world)
        .move_components(true)
        .clone_entity(a, new_target);
    assert_eq!(world.get::<MemberOf>(x), Some(&MemberOf(new_target)));
    assert!(world.entity(x).contains::<Marker>());
    assert_eq!(members(&world, new_target), vec![x]);
    assert!(world.get::<Members>(a).is_none());
    assert_eq!(related::<MemberOf>(&mut world, new_target), vec![x]);
    assert_eq!(related::<MemberOf>(&mut world, a), vec![]);
}
