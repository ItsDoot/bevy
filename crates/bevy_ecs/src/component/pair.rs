//! Relationship pairs.
//!
//! A pair `(R, T)` is a component made from a relationship component `R` and a target entity
//! `T`. It stores values of `R`, and an entity can hold one `(R, T)` for each target `T`.
//!
//! Each pair is a component of its own, with a [`ComponentId`] allocated the first time the pair
//! is registered and a component entity that carries [`PairOf`]. Because pairs are ordinary
//! components, tables, sparse sets, change detection and dynamic bundles store them without
//! knowing about pairs.
//!
//! Registering a pair also registers two wildcards: `(R, *)`, written
//! `(R, WILDCARD.entity())`, and `(*, T)`, written `(WILDCARD, T)`. Wildcards are never stored on
//! an entity. Despawning `T` unregisters every pair that targets it, and unregistering `R`
//! unregisters every pair of `R`.

use alloc::{format, string::String, vec::Vec};
use bevy_platform::collections::{HashMap, HashSet};
use core::alloc::Layout;
#[cfg(feature = "bevy_reflect")]
use {crate::reflect::ReflectComponent, bevy_reflect::Reflect};

use crate::{
    archetype::ArchetypeEntity,
    component::{
        entity::{retire_and_despawn, unregister_pairs},
        Component, ComponentCloneBehavior, ComponentDescriptor, ComponentId, ComponentInfo,
        Components, ComponentsRegistrator, StorageType, WILDCARD,
    },
    entity::{Entity, EntityHashMap},
    lifecycle::HookContext,
    world::{DeferredWorld, World},
};

/// Stands for any relationship or any target in a pair.
///
/// Its [`ComponentId`] is [`WILDCARD`]. `(R, *)` is the pair of `R` with the target
/// `WILDCARD.entity()`, and `(*, T)` is the pair of [`WILDCARD`] with the target `T`.
#[derive(Component, Debug, Clone, Copy, PartialEq, Eq, Default)]
#[component(immutable, clone_behavior = Ignore)]
#[cfg_attr(feature = "bevy_reflect", derive(Reflect), reflect(Component, Debug))]
pub struct Wildcard;

/// Whether a component is a plain component, a relationship pair or a wildcard.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ComponentKind {
    /// A component that is not a pair.
    Plain,
    /// The pair `(relationship, target)`.
    Pair {
        /// The relationship component, whose values the pair stores.
        relationship: ComponentId,
        /// The target entity.
        target: Entity,
    },
    /// `(R, *)` with `relationship: Some(R)`, or `(*, T)` with `target: Some(T)`.
    ///
    /// Wildcards are never stored on an entity: archetypes and queries use them to find the
    /// pairs of a relationship or of a target.
    Wildcard {
        /// The relationship of `(R, *)`.
        relationship: Option<ComponentId>,
        /// The target of `(*, T)`.
        target: Option<Entity>,
    },
}

impl ComponentKind {
    /// Returns `true` for pairs and wildcards.
    #[inline]
    pub fn is_pair_or_wildcard(self) -> bool {
        !matches!(self, Self::Plain)
    }
}

/// The relationship and target of a pair, stored on the pair's component entity.
///
/// Wildcards carry it too: `(R, *)` has the target `WILDCARD.entity()`, and `(*, T)` has the
/// relationship [`WILDCARD`].
#[derive(Component, Debug, Clone, Copy, PartialEq, Eq)]
#[component(immutable, on_insert, clone_behavior = Ignore)]
#[cfg_attr(feature = "bevy_reflect", derive(Reflect), reflect(Component, Debug))]
pub struct PairOf {
    /// The relationship component.
    pub relationship: ComponentId,
    /// The target entity.
    pub target: Entity,
}

impl PairOf {
    fn on_insert(world: DeferredWorld, context: HookContext) {
        let components = world.components();
        let pair_of = *world.entity(context.entity).get::<Self>().unwrap();
        let parts = components
            .id_of(context.entity)
            .and_then(|id| components.pair_parts(id));
        assert_eq!(
            parts,
            Some((pair_of.relationship, pair_of.target)),
            "`PairOf` can only be inserted on the entity of the pair it describes, and {} is not one",
            context.entity
        );
    }
}

/// The pairs of one relationship or of one target.
#[derive(Debug)]
pub(crate) struct PairRecord {
    /// `(R, *)` or `(*, T)`.
    pub(crate) wildcard: ComponentId,
    /// The registered pairs of the relationship or target.
    pub(crate) pairs: Vec<ComponentId>,
}

/// Finds pairs and wildcards by their parts.
#[derive(Debug, Default)]
pub(crate) struct PairIndex {
    pairs: HashMap<(ComponentId, Entity), ComponentId>,
    relationships: HashMap<ComponentId, PairRecord>,
    targets: EntityHashMap<PairRecord>,
    /// Relationships whose entity has [`Exclusive`].
    exclusive: HashSet<ComponentId>,
    /// The [`OnDespawnTarget`] of relationships that do not use the default.
    on_despawn_target: HashMap<ComponentId, OnDespawnTarget>,
}

/// Makes the relationship whose component entity it is inserted on exclusive: an entity has at
/// most one pair of it. Inserting `(R, B)` on an entity that has `(R, A)` removes `(R, A)`,
/// running its discard and remove hooks and observers before the move.
///
/// Insert this on `R`'s entity before any pair of `R` is registered.
///
/// # Panics
///
/// Inserting it panics if the entity is not a component entity, if it is a pair or a
/// wildcard, or if a pair of the relationship is already registered. Removing it panics while
/// pairs of the relationship are registered.
///
/// ```
/// # use bevy_ecs::{component::Exclusive, prelude::*};
/// #[derive(Component)]
/// struct LivesIn;
///
/// let mut world = World::new();
/// let likes = world.register_component::<LivesIn>();
/// world.entity_mut(likes.entity()).insert(Exclusive);
/// let [paris, rome] = [world.spawn_empty().id(), world.spawn_empty().id()];
/// let mut person = world.spawn_empty();
/// person.insert_pair(paris, LivesIn).insert_pair(rome, LivesIn);
/// assert_eq!(person.pairs::<LivesIn>().map(|(city, _)| city).collect::<Vec<_>>(), [rome]);
/// ```
#[derive(Component, Debug, Clone, Copy, PartialEq, Eq, Default)]
#[component(immutable, on_insert, on_remove, clone_behavior = Ignore)]
#[cfg_attr(feature = "bevy_reflect", derive(Reflect), reflect(Component, Debug))]
pub struct Exclusive;

impl Exclusive {
    fn on_insert(mut world: DeferredWorld, context: HookContext) {
        let entity = context.entity;
        let components = world.components();
        let Some(id) = components.id_of(entity) else {
            panic!(
                "`Exclusive` can only be inserted on a component entity, and {entity} is not one"
            );
        };
        assert_not_paired(components, id);
        world.commands().queue(move |world: &mut World| {
            if world.get::<Exclusive>(entity).is_none() {
                return;
            }
            // A pair may have been registered by a command queued before this one.
            assert_not_paired(world.components(), id);
            world.components.pairs.exclusive.insert(id);
        });
    }

    fn on_remove(mut world: DeferredWorld, context: HookContext) {
        let entity = context.entity;
        world.commands().queue(move |world: &mut World| {
            let Some(id) = world.components().id_of(entity) else {
                // The relationship was unregistered with its pairs.
                return;
            };
            if world.get::<Exclusive>(entity).is_some() {
                // Inserted again.
                return;
            }
            assert_not_paired(world.components(), id);
            world.components.pairs.exclusive.remove(&id);
        });
    }
}

fn assert_not_paired(components: &Components, relationship: ComponentId) {
    let info = components.get_info(relationship).expect("registered");
    assert!(
        !info.kind().is_pair_or_wildcard(),
        "{} is a pair or a wildcard, which cannot be exclusive",
        info.name()
    );
    assert!(
        components.relationship_wildcard(relationship).is_none(),
        "the relationship {} cannot change whether it is exclusive once a pair of it is registered",
        info.name()
    );
}

impl PairIndex {
    /// Forgets that the unregistered component `id` is an exclusive relationship.
    pub(super) fn forget_relationship(&mut self, id: ComponentId) {
        self.exclusive.remove(&id);
        self.on_despawn_target.remove(&id);
    }
}

impl Components {
    /// Returns the id of the pair `(relationship, target)`, if it is registered.
    ///
    /// `(relationship, WILDCARD.entity())` returns `(R, *)`, and `(WILDCARD, target)`
    /// returns `(*, T)`.
    pub fn pair_id(&self, relationship: ComponentId, target: Entity) -> Option<ComponentId> {
        if target == WILDCARD.entity() {
            self.relationship_wildcard(relationship)
        } else if relationship == WILDCARD {
            self.target_wildcard(target)
        } else {
            self.pairs.pairs.get(&(relationship, target)).copied()
        }
    }

    /// Returns `(R, *)` for the relationship `R`, if any pair of `R` was registered.
    #[inline]
    pub fn relationship_wildcard(&self, relationship: ComponentId) -> Option<ComponentId> {
        self.pairs
            .relationships
            .get(&relationship)
            .map(|record| record.wildcard)
    }

    /// Returns `(*, T)` for the target `T`, if any pair targeting `T` is registered.
    #[inline]
    pub fn target_wildcard(&self, target: Entity) -> Option<ComponentId> {
        self.pairs
            .targets
            .get(&target)
            .map(|record| record.wildcard)
    }

    /// Returns the relationship and target of a pair or wildcard, using [`WILDCARD`] for the
    /// wildcard part. Returns `None` for other components.
    pub fn pair_parts(&self, id: ComponentId) -> Option<(ComponentId, Entity)> {
        match self.get_info(id)?.kind() {
            ComponentKind::Pair {
                relationship,
                target,
            } => Some((relationship, target)),
            ComponentKind::Wildcard {
                relationship: Some(relationship),
                ..
            } => Some((relationship, WILDCARD.entity())),
            ComponentKind::Wildcard {
                target: Some(target),
                ..
            } => Some((WILDCARD, target)),
            ComponentKind::Plain | ComponentKind::Wildcard { .. } => None,
        }
    }

    /// Returns the id that access to `id` is recorded on: `(R, *)` for a pair of `R`, and `id`
    /// itself for every other component.
    ///
    /// Recording access to every pair of `R` on `(R, *)` is conservative: two systems that
    /// write different pairs of `R` conflict.
    pub fn access_id(&self, id: ComponentId) -> ComponentId {
        match self.get_info(id).map(ComponentInfo::kind) {
            Some(ComponentKind::Pair { relationship, .. }) => {
                self.relationship_wildcard(relationship).unwrap_or(id)
            }
            _ => id,
        }
    }

    /// Returns `(R, *)` if `id` is a pair of `R`.
    #[inline]
    pub(crate) fn wildcard_of_pair(&self, id: ComponentId) -> Option<ComponentId> {
        if self.pairs.relationships.is_empty() {
            return None;
        }
        match self.get_info(id)?.kind() {
            ComponentKind::Pair { relationship, .. } => self.relationship_wildcard(relationship),
            _ => None,
        }
    }

    /// Returns `true` if the relationship `R` is [`Exclusive`].
    #[inline]
    pub fn is_exclusive(&self, relationship: ComponentId) -> bool {
        !self.pairs.exclusive.is_empty() && self.pairs.exclusive.contains(&relationship)
    }

    /// Returns the [`OnDespawnTarget`] of the relationship `R`.
    #[inline]
    pub fn on_despawn_target(&self, relationship: ComponentId) -> OnDespawnTarget {
        self.pairs
            .on_despawn_target
            .get(&relationship)
            .copied()
            .unwrap_or_default()
    }

    /// Returns the registered pairs of the relationship `R`.
    pub fn pairs_of_relationship(&self, relationship: ComponentId) -> &[ComponentId] {
        self.pairs
            .relationships
            .get(&relationship)
            .map_or(&[], |record| &record.pairs)
    }

    /// Returns the registered pairs that target `T`.
    pub fn pairs_of_target(&self, target: Entity) -> &[ComponentId] {
        self.pairs
            .targets
            .get(&target)
            .map_or(&[], |record| &record.pairs)
    }

    /// Returns `true` if a registered pair targets `entity`.
    ///
    /// This is cheap when no pair is registered, which keeps it out of the way of despawns.
    #[inline]
    pub(crate) fn is_pair_target(&self, entity: Entity) -> bool {
        !self.pairs.targets.is_empty() && self.pairs.targets.contains_key(&entity)
    }

    /// Removes the pair or wildcard `id` from the pair index, so that it is not found by its
    /// parts anymore.
    pub(crate) fn forget_pair(&mut self, id: ComponentId) {
        let Some(info) = self.components.get(id) else {
            return;
        };
        let index = &mut self.pairs;
        match info.kind() {
            ComponentKind::Plain => {}
            ComponentKind::Pair {
                relationship,
                target,
            } => {
                index.pairs.remove(&(relationship, target));
                if let Some(record) = index.relationships.get_mut(&relationship) {
                    record.pairs.retain(|&pair| pair != id);
                }
                if let Some(record) = index.targets.get_mut(&target) {
                    record.pairs.retain(|&pair| pair != id);
                }
            }
            ComponentKind::Wildcard {
                relationship,
                target,
            } => {
                if let Some(relationship) = relationship {
                    index.relationships.remove(&relationship);
                }
                if let Some(target) = target {
                    index.targets.remove(&target);
                }
            }
        }
    }
}

impl ComponentsRegistrator<'_> {
    /// Registers the pair `(relationship, target)` and returns its id. If the pair is
    /// already registered, this returns its id.
    ///
    /// This also registers `(R, *)` and `(*, T)` if they are not registered yet.
    /// `(relationship, WILDCARD.entity())` registers and returns only `(R, *)`, and
    /// `(WILDCARD, target)` only `(*, T)`.
    ///
    /// The pair stores values of the relationship: it copies the relationship's layout, drop
    /// function, storage type, mutability, clone behavior and hooks. It has no
    /// [`TypeId`](core::any::TypeId), so it can be unregistered, and it has no required
    /// components even if the relationship does.
    ///
    /// The entity of the pair is spawned by the next
    /// [`World::flush`](crate::world::World::flush).
    ///
    /// # Panics
    ///
    /// Panics if `relationship` is not a registered component, or if it is a pair or a
    /// wildcard.
    pub fn register_pair(&mut self, relationship: ComponentId, target: Entity) -> ComponentId {
        if let Some(id) = self.pair_id(relationship, target) {
            return id;
        }
        if relationship == WILDCARD {
            return self.register_target_wildcard(target);
        }
        let info = self.get_info(relationship).unwrap_or_else(|| {
            panic!(
                "cannot register a pair of {relationship:?}, which is not a registered component"
            )
        });
        assert!(
            !info.kind().is_pair_or_wildcard(),
            "cannot register a pair of {}, which is a pair or a wildcard",
            info.name()
        );
        let wildcard = self.register_relationship_wildcard(relationship);
        if target == WILDCARD.entity() {
            return wildcard;
        }
        self.register_target_wildcard(target);

        // SAFETY: `relationship` was checked above.
        let info = unsafe { self.get_info_unchecked(relationship) };
        let name = format!("({}, {})", info.name(), self.target_name(target));
        let descriptor = info.descriptor.for_pair(name);
        let hooks = info.hooks.clone();
        let kind = ComponentKind::Pair {
            relationship,
            target,
        };
        let id = self.register_pair_inner(descriptor, kind);
        let components = &mut *self.components;
        // SAFETY: just registered.
        unsafe { components.components.get_mut(id).unwrap_unchecked() }.hooks = hooks;
        let index = &mut components.pairs;
        index.pairs.insert((relationship, target), id);
        for record in [
            index.relationships.get_mut(&relationship),
            index.targets.get_mut(&target),
        ] {
            // Both wildcards were registered above.
            record.unwrap().pairs.push(id);
        }
        id
    }

    fn register_relationship_wildcard(&mut self, relationship: ComponentId) -> ComponentId {
        if let Some(id) = self.relationship_wildcard(relationship) {
            return id;
        }
        let name = format!("({}, *)", self.target_name(relationship.entity()));
        let id = self.register_pair_inner(
            wildcard_descriptor(name),
            ComponentKind::Wildcard {
                relationship: Some(relationship),
                target: None,
            },
        );
        self.components.pairs.relationships.insert(
            relationship,
            PairRecord {
                wildcard: id,
                pairs: Vec::new(),
            },
        );
        id
    }

    fn register_target_wildcard(&mut self, target: Entity) -> ComponentId {
        if let Some(id) = self.target_wildcard(target) {
            return id;
        }
        let name = format!("(*, {})", self.target_name(target));
        let id = self.register_pair_inner(
            wildcard_descriptor(name),
            ComponentKind::Wildcard {
                relationship: None,
                target: Some(target),
            },
        );
        self.components.pairs.targets.insert(
            target,
            PairRecord {
                wildcard: id,
                pairs: Vec::new(),
            },
        );
        id
    }

    fn register_pair_inner(
        &mut self,
        descriptor: ComponentDescriptor,
        kind: ComponentKind,
    ) -> ComponentId {
        let id = ComponentId::from_entity_unchecked(self.allocator.alloc_pair_id());
        // SAFETY: the id was just allocated.
        unsafe { self.components.register_component_inner(id, descriptor) };
        // SAFETY: just registered.
        unsafe { self.components.components.get_mut(id).unwrap_unchecked() }.kind = kind;
        id
    }

    /// The name of a target in the name of a pair: its component name if it is a component.
    fn target_name(&self, target: Entity) -> String {
        if target == WILDCARD.entity() {
            return String::from("*");
        }
        match self.id_of(target).and_then(|id| self.get_name(id)) {
            Some(name) => format!("{name}"),
            None => format!("{target}"),
        }
    }
}

fn wildcard_descriptor(name: String) -> ComponentDescriptor {
    // SAFETY: `()` needs no drop and is `Send + Sync`.
    unsafe {
        ComponentDescriptor::new_with_layout(
            name,
            StorageType::Table,
            Layout::new::<()>(),
            None,
            false,
            false,
            ComponentCloneBehavior::Ignore,
            None,
        )
    }
}

impl World {
    /// Registers the pair `(relationship, target)` and returns its id. If the pair is
    /// already registered, this returns its id.
    ///
    /// See [`ComponentsRegistrator::register_pair`].
    ///
    /// # Panics
    ///
    /// Panics if `target` is not spawned, or if `relationship` is not a registered component
    /// or is a pair or a wildcard.
    pub fn register_pair(&mut self, relationship: ComponentId, target: Entity) -> ComponentId {
        if let Some(id) = self.components.pair_id(relationship, target) {
            return id;
        }
        assert!(
            target == WILDCARD.entity() || self.entities.contains_spawned(target),
            "cannot register a pair with target {target}, which is not spawned"
        );
        let id = self
            .components_registrator()
            .register_pair(relationship, target);
        self.flush_components();
        id
    }
}

impl World {
    /// Registers the relationship `R` and the pair `(R, target)`, and returns the pair's id.
    ///
    /// See [`ComponentsRegistrator::register_pair`].
    ///
    /// # Panics
    ///
    /// Panics if `target` is not spawned.
    pub fn pair_id<R: Component>(&mut self, target: Entity) -> ComponentId {
        let relationship = self.register_component::<R>();
        self.register_pair(relationship, target)
    }
}

/// What happens to the entities that have a pair `(R, T)` when `T` is despawned.
///
/// Insert this on `R`'s component entity to choose. A relationship without it behaves as
/// [`OnDespawnTarget::Remove`]. The policy can be changed at any time.
///
/// ```
/// # use bevy_ecs::{component::OnDespawnTarget, prelude::*};
/// #[derive(Component)]
/// struct PartOf;
///
/// let mut world = World::new();
/// let part_of = world.register_component::<PartOf>();
/// world.entity_mut(part_of.entity()).insert(OnDespawnTarget::Despawn);
/// let car = world.spawn_empty().id();
/// let wheel = world.spawn_empty().insert_pair(car, PartOf).id();
/// world.despawn(car);
/// assert!(world.get_entity(wheel).is_err());
/// ```
#[derive(Component, Debug, Clone, Copy, PartialEq, Eq, Default)]
#[component(immutable, on_insert, on_remove, clone_behavior = Ignore)]
#[cfg_attr(
    feature = "bevy_reflect",
    derive(Reflect),
    reflect(Component, Debug, PartialEq)
)]
pub enum OnDespawnTarget {
    /// Remove the pair from the entities that have it.
    #[default]
    Remove,
    /// Despawn the entities that have the pair. They are despawned like any other entity, so
    /// the targets among them have their own pairs handled in turn.
    Despawn,
    /// Panic, without despawning the target, if an entity has the pair.
    Panic,
}

impl OnDespawnTarget {
    fn on_insert(mut world: DeferredWorld, context: HookContext) {
        let entity = context.entity;
        let components = world.components();
        let Some(info) = components
            .id_of(entity)
            .and_then(|id| components.get_info(id))
        else {
            panic!("`OnDespawnTarget` can only be inserted on a component entity, and {entity} is not one");
        };
        assert!(
            !info.kind().is_pair_or_wildcard(),
            "{} is a pair or a wildcard, which cannot be a relationship",
            info.name()
        );
        world
            .commands()
            .queue(move |world: &mut World| update_on_despawn_target(world, entity));
    }

    fn on_remove(mut world: DeferredWorld, context: HookContext) {
        let entity = context.entity;
        world
            .commands()
            .queue(move |world: &mut World| update_on_despawn_target(world, entity));
    }
}

/// Copies the [`OnDespawnTarget`] of the relationship at `entity` into the pair index.
fn update_on_despawn_target(world: &mut World, entity: Entity) {
    let Some(relationship) = world.components().id_of(entity) else {
        // The relationship was unregistered.
        return;
    };
    let policy = world.get::<OnDespawnTarget>(entity).copied();
    let policies = &mut world.components.pairs.on_despawn_target;
    match policy {
        None | Some(OnDespawnTarget::Remove) => policies.remove(&relationship),
        Some(policy) => policies.insert(relationship, policy),
    };
}

/// Panics if `target` cannot be despawned, because an entity has a pair targeting it whose
/// relationship has [`OnDespawnTarget::Panic`].
pub(crate) fn assert_target_can_despawn(world: &World, target: Entity) {
    let components = world.components();
    if components.pairs.on_despawn_target.is_empty() {
        return;
    }
    for &pair in components.pairs_of_target(target) {
        let Some((relationship, _)) = components.pair_parts(pair) else {
            continue;
        };
        if components.on_despawn_target(relationship) != OnDespawnTarget::Panic {
            continue;
        }
        let held = world
            .archetypes()
            .component_index()
            .get(&pair)
            .is_some_and(|archetypes| {
                archetypes
                    .keys()
                    .any(|&archetype| !world.archetypes()[archetype].is_empty())
            });
        assert!(
            !held,
            "cannot despawn {target}: entities have the pair {}, whose relationship has `OnDespawnTarget::Panic`",
            components.get_name(pair).expect("registered")
        );
    }
}

/// Handles the pairs that target `target`, which was despawned: despawns the entities that have
/// a pair whose relationship has [`OnDespawnTarget::Despawn`], then unregisters every pair that
/// targets `target`, and `(*, T)`.
pub(crate) fn despawn_target_pairs(world: &mut World, target: Entity) {
    let Some(wildcard) = world.components.target_wildcard(target) else {
        return;
    };
    let components = world.components();
    let sources: Vec<Entity> = components
        .pairs_of_target(target)
        .iter()
        .filter(|&&pair| {
            components
                .pair_parts(pair)
                .is_some_and(|(relationship, _)| {
                    components.on_despawn_target(relationship) == OnDespawnTarget::Despawn
                })
        })
        .filter_map(|pair| world.archetypes().component_index().get(pair))
        .flat_map(|archetypes| archetypes.keys())
        .flat_map(|&archetype| world.archetypes()[archetype].entities())
        .map(ArchetypeEntity::id)
        .collect();
    for source in sources {
        if let Ok(source) = world.get_entity_mut(source) {
            source.despawn();
        }
    }
    let pairs = world.components().pairs_of_target(target).to_vec();
    unregister_pairs(world, &pairs);
    retire_and_despawn(world, wildcard);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        archetype::ArchetypeFlags,
        component::{ComponentDefinition, ComponentLayout, IsComponent},
        prelude::*,
        ptr::OwningPtr,
        world::FilteredEntityRef,
    };
    use core::sync::atomic::{AtomicUsize, Ordering};

    #[derive(Component, Debug, PartialEq, Eq)]
    struct Likes(u32);

    #[derive(Component)]
    struct A;

    fn insert_pair(world: &mut World, entity: Entity, pair: ComponentId, value: Likes) {
        OwningPtr::make(value, |ptr| {
            // SAFETY: pairs of `Likes` store `Likes`.
            unsafe { world.entity_mut(entity).insert_by_id(pair, ptr) };
        });
    }

    fn get_pair(world: &World, entity: Entity, pair: ComponentId) -> Option<&Likes> {
        let value = world.entity(entity).get_by_id(pair).ok()?;
        // SAFETY: pairs of `Likes` store `Likes`.
        Some(unsafe { value.deref::<Likes>() })
    }

    #[test]
    fn insert_and_remove_by_id() {
        let mut world = World::new();
        let likes = world.register_component::<Likes>();
        let [t1, t2] = [world.spawn_empty().id(), world.spawn_empty().id()];
        let p1 = world.register_pair(likes, t1);
        let p2 = world.register_pair(likes, t2);
        assert_ne!(p1, p2);
        assert_eq!(world.register_pair(likes, t1), p1);
        assert_eq!(world.components().pair_id(likes, t1), Some(p1));
        assert_eq!(world.components().pair_parts(p1), Some((likes, t1)));

        let e = world.spawn_empty().id();
        insert_pair(&mut world, e, p1, Likes(1));
        insert_pair(&mut world, e, p2, Likes(2));
        assert_eq!(get_pair(&world, e, p1), Some(&Likes(1)));
        assert_eq!(get_pair(&world, e, p2), Some(&Likes(2)));
        assert!(!world.entity(e).contains_id(likes));

        world.entity_mut(e).remove_by_id(p1);
        assert_eq!(get_pair(&world, e, p1), None);
        assert_eq!(get_pair(&world, e, p2), Some(&Likes(2)));
    }

    #[test]
    fn pairs_and_wildcards_are_component_entities() {
        let mut world = World::new();
        let likes = world.register_component::<Likes>();
        let t = world.spawn_empty().id();
        let pair = world.register_pair(likes, t);
        let any_target = world
            .components()
            .pair_id(likes, WILDCARD.entity())
            .unwrap();
        let any_relationship = world.components().pair_id(WILDCARD, t).unwrap();
        assert_eq!(
            world.components().relationship_wildcard(likes),
            Some(any_target)
        );
        assert_eq!(
            world.components().target_wildcard(t),
            Some(any_relationship)
        );
        assert_eq!(world.components().pairs_of_relationship(likes), &[pair]);
        assert_eq!(world.components().pairs_of_target(t), &[pair]);

        for (id, relationship, target) in [
            (pair, likes, t),
            (any_target, likes, WILDCARD.entity()),
            (any_relationship, WILDCARD, t),
        ] {
            // Pairs never take ids in the low range.
            assert_eq!(id.low_index(), None);
            let entity = world.entity(id.entity());
            assert!(entity.contains::<IsComponent>());
            assert_eq!(
                entity.get::<PairOf>(),
                Some(&PairOf {
                    relationship,
                    target
                })
            );
            assert_eq!(
                entity.get::<ComponentLayout>(),
                Some(&ComponentLayout::of(
                    world.components().get_info(id).unwrap()
                ))
            );
        }
        let info = world.components().get_info(pair).unwrap();
        assert_eq!(info.type_id(), None);
        assert_eq!(
            info.layout(),
            world.components().get_info(likes).unwrap().layout()
        );
        assert_eq!(
            info.kind(),
            ComponentKind::Pair {
                relationship: likes,
                target: t
            }
        );
    }

    #[test]
    fn despawning_the_target_removes_its_pairs() {
        let mut world = World::new();
        let likes = world.register_component::<Likes>();
        let [t, other] = [world.spawn_empty().id(), world.spawn_empty().id()];
        let pair = world.register_pair(likes, t);
        let other_pair = world.register_pair(likes, other);
        let any_relationship = world.components().target_wildcard(t).unwrap();
        let sources = [world.spawn(A).id(), world.spawn_empty().id()];
        for source in sources {
            insert_pair(&mut world, source, pair, Likes(1));
            insert_pair(&mut world, source, other_pair, Likes(2));
        }
        let dead_archetype = world.entity(sources[0]).archetype().id();

        world.despawn(t);

        for source in sources {
            assert!(!world.entity(source).contains_id(pair));
            assert_eq!(get_pair(&world, source, other_pair), Some(&Likes(2)));
        }
        assert!(world.entity(sources[0]).contains::<A>());
        for id in [pair, any_relationship] {
            assert!(world.components().get_info(id).is_none());
            assert!(world.get_entity(id.entity()).is_err());
        }
        assert_eq!(world.components().pair_id(likes, t), None);
        assert_eq!(world.components().target_wildcard(t), None);
        assert_eq!(
            world.components().pairs_of_relationship(likes),
            &[other_pair]
        );
        assert!(world.archetypes()[dead_archetype]
            .flags()
            .contains(ArchetypeFlags::DEAD));
        // `(R, *)` stays while `R` has pairs.
        assert!(world.components().relationship_wildcard(likes).is_some());
    }

    #[test]
    fn despawning_the_target_drops_pair_values() {
        static DROPS: AtomicUsize = AtomicUsize::new(0);
        #[derive(Component)]
        #[component(storage = "SparseSet")]
        struct Counted;
        impl Drop for Counted {
            fn drop(&mut self) {
                DROPS.fetch_add(1, Ordering::Relaxed);
            }
        }

        let mut world = World::new();
        let counted = world.register_component::<Counted>();
        let t = world.spawn_empty().id();
        let pair = world.register_pair(counted, t);
        for _ in 0..2 {
            let source = world.spawn_empty().id();
            OwningPtr::make(Counted, |ptr| {
                // SAFETY: pairs of `Counted` store `Counted`.
                unsafe { world.entity_mut(source).insert_by_id(pair, ptr) };
            });
        }
        assert_eq!(DROPS.load(Ordering::Relaxed), 0);
        world.despawn(t);
        assert_eq!(DROPS.load(Ordering::Relaxed), 2);
        assert!(world.storages().sparse_sets.get(pair).is_none());
    }

    #[test]
    fn a_locked_pair_becomes_a_tombstone() {
        let mut world = World::new();
        let likes = world.register_component::<Likes>();
        let t = world.spawn_empty().id();
        let pair = world.register_pair(likes, t);
        let source = world.spawn_empty().id();
        insert_pair(&mut world, source, pair, Likes(1));
        let mut query = QueryBuilder::<FilteredEntityRef>::new(&mut world)
            .ref_id(pair)
            .build();
        assert!(world.components().is_delete_locked(pair));
        assert_eq!(query.iter(&world).count(), 1);

        world.despawn(t);

        let info = world.components().get_info(pair).unwrap();
        assert!(info.is_dead());
        assert!(!world.components().is_id_valid(pair));
        assert_eq!(world.components().id_of(pair.entity()), None);
        assert_eq!(world.components().pair_id(likes, t), None);
        assert!(world
            .components()
            .iter_registered()
            .all(|(id, _)| id != pair));
        assert!(!world.entity(source).contains_id(pair));
        // The query still works, and matches nothing.
        assert_eq!(query.iter(&world).count(), 0);

        drop(query);
        world.flush();
        assert!(world.components().get_info(pair).is_none());
    }

    #[test]
    #[should_panic(expected = "doesn't exist in this world")]
    fn inserting_a_tombstone_panics() {
        let mut world = World::new();
        let likes = world.register_component::<Likes>();
        let t = world.spawn_empty().id();
        let pair = world.register_pair(likes, t);
        let _query = QueryBuilder::<FilteredEntityRef>::new(&mut world)
            .ref_id(pair)
            .build();
        world.despawn(t);
        let source = world.spawn_empty().id();
        insert_pair(&mut world, source, pair, Likes(1));
    }

    #[test]
    #[should_panic(expected = "cannot be stored on an entity")]
    fn inserting_a_wildcard_panics() {
        let mut world = World::new();
        let likes = world.register_component::<Likes>();
        let t = world.spawn_empty().id();
        world.register_pair(likes, t);
        let wildcard = world.components().relationship_wildcard(likes).unwrap();
        let source = world.spawn_empty().id();
        OwningPtr::make((), |ptr| {
            // SAFETY: wildcards have the layout of `()`.
            unsafe { world.entity_mut(source).insert_by_id(wildcard, ptr) };
        });
    }

    #[test]
    fn clearing_keeps_pairs_whose_parts_are_components() {
        let mut world = World::new();
        let likes = world.register_component::<Likes>();
        let a = world.register_component::<A>();
        let t = world.spawn_empty().id();
        let kept = world.register_pair(likes, a.entity());
        let lost = world.register_pair(likes, t);
        let source = world.spawn_empty().id();
        insert_pair(&mut world, source, kept, Likes(1));
        insert_pair(&mut world, source, lost, Likes(2));
        let registered = world.components().num_registered();

        world.clear_all();

        assert_eq!(world.components().pair_id(likes, a.entity()), Some(kept));
        assert_eq!(
            world.get::<PairOf>(kept.entity()),
            Some(&PairOf {
                relationship: likes,
                target: a.entity()
            })
        );
        // The pair targeting `t` and `(*, t)` are gone.
        assert_eq!(world.components().pair_id(likes, t), None);
        assert!(world.components().get_info(lost).is_none());
        assert_eq!(world.components().num_registered(), registered - 2);
        // New entities do not reuse the ids of either.
        let entities: Vec<Entity> = (0..4).map(|_| world.spawn_empty().id()).collect();
        assert!(!entities.contains(&kept.entity()));
        assert!(!entities.contains(&lost.entity()));
        let new = world.spawn_empty().id();
        insert_pair(&mut world, new, kept, Likes(3));
        assert_eq!(get_pair(&world, new, kept), Some(&Likes(3)));
    }

    #[test]
    fn unregistering_the_relationship_unregisters_its_pairs() {
        let mut world = World::new();
        // SAFETY: `u32` needs no drop and is `Send + Sync`.
        let descriptor = unsafe {
            ComponentDescriptor::new_with_layout(
                "Dynamic",
                StorageType::Table,
                Layout::new::<u32>(),
                None,
                true,
                false,
                ComponentCloneBehavior::Default,
                None,
            )
        };
        let relationship = world.spawn(ComponentDefinition::new(descriptor)).id();
        let relationship = world.components().id_of(relationship).unwrap();
        let t = world.spawn_empty().id();
        let pair = world.register_pair(relationship, t);
        let any_target = world
            .components()
            .relationship_wildcard(relationship)
            .unwrap();
        let source = world.spawn_empty().id();
        OwningPtr::make(1_u32, |ptr| {
            // SAFETY: the pair stores `u32`.
            unsafe { world.entity_mut(source).insert_by_id(pair, ptr) };
        });

        world.despawn(relationship.entity());

        for id in [relationship, pair, any_target] {
            assert!(world.components().get_info(id).is_none());
        }
        assert!(!world.entity(source).contains_id(pair));
        // `(*, T)` stays: it is removed with `T`.
        assert!(world.components().target_wildcard(t).is_some());
        world.despawn(t);
        assert!(world.components().target_wildcard(t).is_none());
    }

    #[test]
    #[should_panic(expected = "not spawned")]
    fn registering_a_pair_with_a_dead_target_panics() {
        let mut world = World::new();
        let likes = world.register_component::<Likes>();
        let t = world.spawn_empty().id();
        world.despawn(t);
        world.register_pair(likes, t);
    }

    #[test]
    #[should_panic(expected = "is a pair or a wildcard")]
    fn pairs_of_pairs_panic() {
        let mut world = World::new();
        let likes = world.register_component::<Likes>();
        let t = world.spawn_empty().id();
        let pair = world.register_pair(likes, t);
        world.register_pair(pair, t);
    }

    #[test]
    fn archetypes_index_their_pairs_by_wildcard() {
        let mut world = World::new();
        let likes = world.register_component::<Likes>();
        let [t1, t2] = [world.spawn_empty().id(), world.spawn_empty().id()];
        let p1 = world.register_pair(likes, t1);
        let p2 = world.register_pair(likes, t2);
        let e = world.spawn(A).id();
        insert_pair(&mut world, e, p2, Likes(2));
        insert_pair(&mut world, e, p1, Likes(1));

        let components = world.components();
        let any_target = components.relationship_wildcard(likes).unwrap();
        let [any_t1, any_t2] = [t1, t2].map(|t| components.target_wildcard(t).unwrap());
        let archetype = &world.archetypes()[world.entity(e).archetype().id()];
        // Wildcards are matched but not stored.
        assert!(!archetype.contains(any_target));
        assert!(archetype.matches_id(any_target));
        assert!(archetype.matches_id(any_t1));
        assert!(!archetype.matches_id(likes));
        assert!(!archetype.components().contains(&any_target));
        let mut pairs = alloc::vec![p1, p2];
        pairs.sort();
        assert_eq!(archetype.wildcard_pairs(any_target), &pairs[..]);
        assert_eq!(archetype.wildcard_pairs(any_t1), &[p1]);
        assert_eq!(archetype.wildcard_pairs(any_t2), &[p2]);
        assert_eq!(archetype.wildcard_pairs(likes), &[]);
        let index = world.archetypes().component_index();
        assert_eq!(index[&any_target][&archetype.id()].count, 2);
        assert_eq!(index[&any_t1][&archetype.id()].count, 1);
    }

    #[test]
    fn query_by_pair_and_wildcard() {
        let mut world = World::new();
        let likes = world.register_component::<Likes>();
        let [t1, t2] = [world.spawn_empty().id(), world.spawn_empty().id()];
        let p1 = world.register_pair(likes, t1);
        let p2 = world.register_pair(likes, t2);
        let any_target = world.components().relationship_wildcard(likes).unwrap();
        let any_t1 = world.components().target_wildcard(t1).unwrap();
        // Built before any entity has a pair, so these see the archetypes as they are created.
        let mut with_any = QueryBuilder::<Entity>::new(&mut world)
            .with_id(any_target)
            .build();
        let mut with_t1 = QueryBuilder::<Entity>::new(&mut world)
            .with_id(any_t1)
            .build();
        let mut without_any = QueryBuilder::<Entity>::new(&mut world)
            .with::<A>()
            .without_id(any_target)
            .build();

        let e1 = world.spawn(A).id();
        insert_pair(&mut world, e1, p1, Likes(1));
        let e2 = world.spawn(A).id();
        insert_pair(&mut world, e2, p2, Likes(2));
        let e12 = world.spawn_empty().id();
        insert_pair(&mut world, e12, p1, Likes(1));
        insert_pair(&mut world, e12, p2, Likes(2));
        let plain = world.spawn(A).id();

        let mut exact = QueryBuilder::<Entity>::new(&mut world).with_id(p2).build();
        let sorted = |mut entities: Vec<Entity>| {
            entities.sort();
            entities
        };
        assert_eq!(
            sorted(with_any.iter(&world).collect()),
            sorted(alloc::vec![e1, e2, e12])
        );
        assert_eq!(
            sorted(with_t1.iter(&world).collect()),
            sorted(alloc::vec![e1, e12])
        );
        assert_eq!(
            sorted(exact.iter(&world).collect()),
            sorted(alloc::vec![e2, e12])
        );
        assert_eq!(
            without_any.iter(&world).collect::<Vec<_>>(),
            alloc::vec![plain]
        );

        // Removing the last pair of `R` stops `(R, *)` from matching.
        world.entity_mut(e1).remove_by_id(p1);
        assert_eq!(
            sorted(with_any.iter(&world).collect()),
            sorted(alloc::vec![e2, e12])
        );
        assert_eq!(
            sorted(without_any.iter(&world).collect()),
            sorted(alloc::vec![e1, plain])
        );
    }

    #[test]
    fn typed_entity_api() {
        let mut world = World::new();
        let [t1, t2, t3] = [(); 3].map(|()| world.spawn_empty().id());
        let mut entity = world.spawn(A);
        entity
            .insert_pair(t1, Likes(1))
            .insert_pair(t2, Likes(2))
            .insert_pair(t1, Likes(10));
        assert_eq!(entity.get_pair::<Likes>(t1), Some(&Likes(10)));
        assert_eq!(entity.get_pair::<Likes>(t3), None);
        entity.get_pair_mut::<Likes>(t2).unwrap().0 += 1;
        let mut pairs: Vec<(Entity, u32)> = entity
            .pairs::<Likes>()
            .map(|(target, likes)| (target, likes.0))
            .collect();
        pairs.sort_by_key(|&(_, likes)| likes);
        assert_eq!(pairs, alloc::vec![(t2, 3), (t1, 10)]);
        let e = entity.id();

        let likes = world.component_id::<Likes>().unwrap();
        assert_eq!(
            world.pair_id::<Likes>(t1),
            world.components().pair_id(likes, t1).unwrap()
        );
        assert_eq!(world.entity(e).get_pair::<Likes>(t2), Some(&Likes(3)));
        assert_eq!(world.entity(e).pairs::<Likes>().count(), 2);
        let mut entity_mut = world.get_entity_mut(e).unwrap().into_mutable();
        entity_mut.get_pair_mut::<Likes>(t1).unwrap().0 = 11;
        assert_eq!(entity_mut.get_pair::<Likes>(t1), Some(&Likes(11)));
        assert_eq!(entity_mut.pairs::<Likes>().count(), 2);

        world.entity_mut(e).remove_pair::<Likes>(t1);
        assert_eq!(world.entity(e).get_pair::<Likes>(t1), None);
        assert_eq!(world.entity(e).get_pair::<Likes>(t2), Some(&Likes(3)));
        // Removing a pair that is not registered does nothing.
        world.entity_mut(e).remove_pair::<Likes>(t3);
        world.entity_mut(e).insert_pair(t3, Likes(4));
        world.entity_mut(e).remove_pairs::<Likes>();
        assert_eq!(world.entity(e).pairs::<Likes>().count(), 0);
        assert!(world.entity(e).contains::<A>());
    }

    #[test]
    fn entity_commands() {
        let mut world = World::new();
        let [t1, t2] = [(); 2].map(|()| world.spawn_empty().id());
        let e = world.spawn_empty().id();
        world
            .commands()
            .entity(e)
            .insert_pair(t1, Likes(1))
            .insert_pair(t2, Likes(2));
        world.flush();
        assert_eq!(world.entity(e).pairs::<Likes>().count(), 2);
        world.commands().entity(e).remove_pair::<Likes>(t1);
        world.flush();
        assert_eq!(world.entity(e).get_pair::<Likes>(t1), None);
        assert_eq!(world.entity(e).get_pair::<Likes>(t2), Some(&Likes(2)));
        world.commands().entity(e).remove_pairs::<Likes>();
        world.flush();
        assert_eq!(world.entity(e).pairs::<Likes>().count(), 0);
    }

    #[test]
    fn relationship_hooks_run_for_pairs() {
        #[derive(Resource, Default)]
        struct Seen(Vec<(&'static str, Entity, Entity)>);

        #[derive(Component)]
        #[component(on_add = on_add, on_remove = on_remove)]
        struct Hooked;

        fn record(mut world: DeferredWorld, context: HookContext, event: &'static str) {
            let (relationship, target) =
                world.components().pair_parts(context.component_id).unwrap();
            assert_eq!(Some(relationship), world.component_id::<Hooked>());
            world
                .resource_mut::<Seen>()
                .0
                .push((event, context.entity, target));
        }
        fn on_add(world: DeferredWorld, context: HookContext) {
            record(world, context, "add");
        }
        fn on_remove(world: DeferredWorld, context: HookContext) {
            record(world, context, "remove");
        }

        let mut world = World::new();
        world.init_resource::<Seen>();
        let t = world.spawn_empty().id();
        let e = world.spawn_empty().insert_pair(t, Hooked).id();
        world.entity_mut(e).remove_pair::<Hooked>(t);
        assert_eq!(
            world.resource::<Seen>().0,
            alloc::vec![("add", e, t), ("remove", e, t)]
        );
    }

    #[test]
    #[should_panic(expected = "once pairs of the component are registered")]
    fn changing_hooks_after_registering_pairs_panics() {
        let mut world = World::new();
        let t = world.spawn_empty().id();
        world.pair_id::<Likes>(t);
        let _ = world.register_component_hooks::<Likes>();
    }

    use alloc::sync::Arc;

    /// A table relationship that records its hooks.
    #[derive(Component, Debug, PartialEq, Eq)]
    #[component(on_add = record, on_insert = record, on_discard = record, on_remove = record)]
    struct TableRel(u32, Arc<()>);

    /// A sparse set relationship that records its hooks.
    #[derive(Component, Debug, PartialEq, Eq)]
    #[component(
        storage = "SparseSet",
        on_add = record,
        on_insert = record,
        on_discard = record,
        on_remove = record
    )]
    struct SparseRel(u32, Arc<()>);

    #[derive(Resource, Default)]
    struct Events(Vec<(&'static str, Entity)>);

    /// Records the target of the pair and the event of the last observer that ran.
    fn record(mut world: DeferredWorld, context: HookContext) {
        let Some(event) = world.get_resource::<CurrentHook>().map(|hook| hook.0) else {
            return;
        };
        let (_, target) = world.components().pair_parts(context.component_id).unwrap();
        world.resource_mut::<Events>().0.push((event, target));
    }

    #[derive(Resource, Default)]
    struct CurrentHook(&'static str);

    fn make_exclusive<R: Component>(world: &mut World) {
        let id = world.register_component::<R>();
        world.entity_mut(id.entity()).insert(Exclusive);
        assert!(world.components().is_exclusive(id));
    }

    fn exclusive_replaces<R: Component>(
        make: impl Fn(u32, Arc<()>) -> R,
        value: impl Fn(&R) -> u32,
    ) {
        let mut world = World::new();
        make_exclusive::<R>(&mut world);
        let token = Arc::new(());
        let [t1, t2] = [(); 2].map(|()| world.spawn_empty().id());
        let e = world.spawn(A).insert_pair(t1, make(1, token.clone())).id();
        world.entity_mut(e).insert_pair(t2, make(2, token.clone()));

        let entity = world.entity(e);
        assert!(entity.contains::<A>());
        let pairs: Vec<(Entity, u32)> = entity
            .pairs::<R>()
            .map(|(target, r)| (target, value(r)))
            .collect();
        assert_eq!(pairs, alloc::vec![(t2, 2)]);
        let p1 = world.pair_id::<R>(t1);
        assert!(!world.entity(e).archetype().contains(p1));
        // The replaced value was dropped once: one clone of `token` is left on the entity.
        assert_eq!(Arc::strong_count(&token), 2);

        // Inserting the same pair again replaces its value and keeps the pair.
        world.entity_mut(e).insert_pair(t2, make(3, token.clone()));
        assert_eq!(world.entity(e).get_pair::<R>(t2).map(&value), Some(3));
        assert_eq!(Arc::strong_count(&token), 2);
        world.entity_mut(e).insert_pair(t1, make(4, token.clone()));
        assert_eq!(world.entity(e).pairs::<R>().count(), 1);
        assert_eq!(Arc::strong_count(&token), 2);
        world.despawn(e);
        assert_eq!(Arc::strong_count(&token), 1);
    }

    #[test]
    fn exclusive_table_relationship_replaces_its_pair() {
        exclusive_replaces(TableRel, |r| r.0);
    }

    #[test]
    fn exclusive_sparse_relationship_replaces_its_pair() {
        exclusive_replaces(SparseRel, |r| r.0);
    }

    #[test]
    fn exclusive_replacement_runs_hooks_and_observers_in_order() {
        fn run<R: Component>(make: impl Fn(u32, Arc<()>) -> R) {
            let mut world = World::new();
            world.init_resource::<Events>();
            world.init_resource::<CurrentHook>();
            make_exclusive::<R>(&mut world);
            let [t1, t2] = [(); 2].map(|()| world.spawn_empty().id());
            let p1 = world.pair_id::<R>(t1);
            let p2 = world.pair_id::<R>(t2);
            // Observers record the event; hooks record the event set by the last observer.
            for (pair, event) in [(p1, "discard"), (p1, "remove"), (p2, "add"), (p2, "insert")] {
                let observer = match event {
                    "discard" => {
                        Observer::new(|_: On<Discard<()>>, mut hook: ResMut<CurrentHook>| {
                            hook.0 = "discard";
                        })
                    }
                    "remove" => {
                        Observer::new(|_: On<Remove<()>>, mut hook: ResMut<CurrentHook>| {
                            hook.0 = "remove";
                        })
                    }
                    "add" => Observer::new(|_: On<Add<()>>, mut hook: ResMut<CurrentHook>| {
                        hook.0 = "add";
                    }),
                    _ => Observer::new(|_: On<Insert<()>>, mut hook: ResMut<CurrentHook>| {
                        hook.0 = "insert";
                    }),
                };
                world.spawn(observer.with_component(pair));
            }
            let e = world
                .spawn_empty()
                .insert_pair(t1, make(1, Arc::new(())))
                .id();
            world.resource_mut::<Events>().0.clear();
            world.entity_mut(e).insert_pair(t2, make(2, Arc::new(())));
            // Discard and remove observers run before their hooks, add and insert observers
            // after theirs. Each hook records the event of the last observer that ran.
            assert_eq!(
                world.resource::<Events>().0,
                alloc::vec![("discard", t1), ("remove", t1), ("remove", t2), ("add", t2)]
            );
            assert_eq!(world.resource::<CurrentHook>().0, "insert");
        }
        run(TableRel);
        run(SparseRel);
    }

    #[test]
    #[should_panic(expected = "once a pair of it is registered")]
    fn making_a_paired_relationship_exclusive_panics() {
        let mut world = World::new();
        let t = world.spawn_empty().id();
        let likes = world.register_component::<Likes>();
        world.register_pair(likes, t);
        world.entity_mut(likes.entity()).insert(Exclusive);
    }

    #[test]
    #[should_panic(expected = "two pairs of the exclusive relationship")]
    fn inserting_two_pairs_of_an_exclusive_relationship_at_once_panics() {
        let mut world = World::new();
        make_exclusive::<Likes>(&mut world);
        let [t1, t2] = [(); 2].map(|()| world.spawn_empty().id());
        let pairs = [world.pair_id::<Likes>(t1), world.pair_id::<Likes>(t2)];
        let mut entity = world.spawn_empty();
        OwningPtr::make(Likes(1), |p1| {
            OwningPtr::make(Likes(2), |p2| {
                // SAFETY: pairs of `Likes` store `Likes`.
                unsafe { entity.insert_by_ids(&pairs, [p1, p2].into_iter()) };
            });
        });
    }

    #[test]
    fn removed_components_report_replaced_pairs() {
        let mut world = World::new();
        make_exclusive::<Likes>(&mut world);
        let [t1, t2] = [(); 2].map(|()| world.spawn_empty().id());
        let p1 = world.pair_id::<Likes>(t1);
        let e = world.spawn_empty().insert_pair(t1, Likes(1)).id();
        world.entity_mut(e).insert_pair(t2, Likes(2));
        let removed: Vec<Entity> = world
            .removed_components()
            .get(p1)
            .map(|messages| {
                messages
                    .iter_current_update_messages()
                    .map(|removed| removed.clone().into())
                    .collect()
            })
            .unwrap_or_default();
        assert_eq!(removed, alloc::vec![e]);
    }

    #[derive(Component)]
    struct PartOf;

    #[test]
    fn despawn_policy_cascades() {
        let mut world = World::new();
        let part_of = world.register_component::<PartOf>();
        world
            .entity_mut(part_of.entity())
            .insert(OnDespawnTarget::Despawn);
        assert_eq!(
            world.components().on_despawn_target(part_of),
            OnDespawnTarget::Despawn
        );
        let car = world.spawn_empty().id();
        let wheels = [(); 2].map(|()| world.spawn_empty().insert_pair(car, PartOf).id());
        let bolt = world.spawn_empty().insert_pair(wheels[0], PartOf).id();
        // A pair with another relationship is removed, not despawned.
        let driver = world.spawn_empty().insert_pair(car, Likes(1)).id();

        world.despawn(car);

        for entity in [wheels[0], wheels[1], bolt] {
            assert!(world.get_entity(entity).is_err());
        }
        assert_eq!(world.entity(driver).pairs::<Likes>().count(), 0);
        assert!(world.components().pairs_of_relationship(part_of).is_empty());
    }

    #[test]
    #[should_panic(expected = "`OnDespawnTarget::Panic`")]
    fn panic_policy_panics() {
        let mut world = World::new();
        let likes = world.register_component::<Likes>();
        world
            .entity_mut(likes.entity())
            .insert(OnDespawnTarget::Panic);
        let t = world.spawn_empty().id();
        world.spawn_empty().insert_pair(t, Likes(1));
        world.despawn(t);
    }

    #[test]
    fn panic_policy_allows_despawning_unused_targets() {
        let mut world = World::new();
        let likes = world.register_component::<Likes>();
        world
            .entity_mut(likes.entity())
            .insert(OnDespawnTarget::Panic);
        let t = world.spawn_empty().id();
        let e = world.spawn_empty().insert_pair(t, Likes(1)).id();
        world.entity_mut(e).remove_pair::<Likes>(t);
        world.despawn(t);
        assert!(world.components().target_wildcard(t).is_none());

        // Removing the policy restores the default.
        world.entity_mut(likes.entity()).remove::<OnDespawnTarget>();
        assert_eq!(
            world.components().on_despawn_target(likes),
            OnDespawnTarget::Remove
        );
        let t = world.spawn_empty().id();
        world.entity_mut(e).insert_pair(t, Likes(1));
        world.despawn(t);
        assert_eq!(world.entity(e).pairs::<Likes>().count(), 0);
    }

    #[test]
    fn removing_a_targets_pairs_moves_each_entity_once() {
        #[derive(Component)]
        struct Other;

        let mut world = World::new();
        let t = world.spawn_empty().id();
        let e = world
            .spawn(A)
            .insert_pair(t, Likes(1))
            .insert_pair(t, PartOf)
            .insert_pair(t, Other)
            .id();
        world.spawn(A);
        let archetypes = world.archetypes().len();
        world.despawn(t);
        assert!(world.entity(e).contains::<A>());
        assert_eq!(world.entity(e).archetype().component_count(), 1);
        // Removing the pairs one by one would have created intermediate archetypes.
        assert_eq!(world.archetypes().len(), archetypes);
    }

    #[test]
    fn observers_on_a_relationship_wildcard() {
        #[derive(Resource, Default)]
        struct Seen(Vec<(&'static str, Entity, Entity)>);

        fn record(
            world: &mut DeferredWorld,
            event: &'static str,
            entity: Entity,
            ids: &[ComponentId],
        ) {
            let targets: Vec<Entity> = ids
                .iter()
                .filter_map(|&id| world.components().pair_parts(id))
                .map(|(_, target)| target)
                .collect();
            let mut seen = world.resource_mut::<Seen>();
            for target in targets {
                seen.0.push((event, entity, target));
            }
        }

        let mut world = World::new();
        world.init_resource::<Seen>();
        let [t1, t2] = [(); 2].map(|()| world.spawn_empty().id());
        // A pair whose archetype exists before the observers are added.
        let e = world.spawn(A).insert_pair(t1, Likes(1)).id();
        let likes = world.component_id::<Likes>().unwrap();
        let wildcard = world.components().relationship_wildcard(likes).unwrap();
        let add = world
            .spawn(
                Observer::new(|add: On<Add<()>>, mut world: DeferredWorld| {
                    let ids = add.trigger().components.to_vec();
                    record(&mut world, "add", add.event_target(), &ids);
                })
                .with_component(wildcard),
            )
            .id();
        world.spawn(
            Observer::new(|remove: On<Remove<()>>, mut world: DeferredWorld| {
                let ids = remove.trigger().components.to_vec();
                record(&mut world, "remove", remove.event_target(), &ids);
            })
            .with_component(wildcard),
        );
        assert!(world.entity(e).archetype().has_add_observer());

        world.entity_mut(e).insert_pair(t2, Likes(2));
        world.entity_mut(e).remove_pair::<Likes>(t1);
        // Other components do not trigger them.
        world.entity_mut(e).remove::<A>();
        world.spawn_empty().insert_pair(t1, PartOf);
        assert_eq!(
            world.resource::<Seen>().0,
            alloc::vec![("add", e, t2), ("remove", e, t1)]
        );

        // Despawning an observer clears the archetype flags it set.
        world.despawn(add);
        assert!(!world.entity(e).archetype().has_add_observer());
        assert!(world.entity(e).archetype().has_remove_observer());
    }
}
