//! Relationship pairs.
//!
//! A pair `(R, T)` is a component made from a relationship component `R` and a target entity
//! `T`. An entity can hold one `(R, T)` for each target `T`.
//!
//! What a pair stores is derived from its parts when it is registered (see [`PairType`]): values
//! of `R` if `R` has a size, nothing if `R` is zero-sized and has [`PairIsTag`], values of the
//! component whose entity is `T` if that component has a size, and nothing otherwise. Insert
//! pairs that store their target's component with
//! [`insert_pair_second`](crate::world::EntityWorldMut::insert_pair_second), and the others with
//! [`insert_pair`](crate::world::EntityWorldMut::insert_pair).
//!
//! Each pair is a component of its own, with a [`ComponentId`] allocated the first time the pair
//! is registered and a component entity that carries [`PairOf`]. Because pairs are ordinary
//! components, tables, sparse sets, change detection and dynamic bundles store them without
//! knowing about pairs.
//!
//! Registering a pair also registers two wildcards: `(R, *)`, written
//! `(R, WILDCARD.entity())`, and `(*, T)`, written `(WILDCARD, T)`. Every world also has
//! [`WILDCARD_PAIR`], `(*, *)`, which matches every pair, and [`WILDCARD`] on its own matches
//! every component. Wildcards are never stored on an entity. Despawning `T` unregisters every
//! pair that targets it, and unregistering `R` unregisters every pair of `R`.
//!
//! [`ANY`], written `_`, stands for a part of a query term that returns at most one result, the
//! first match: `(R, _)` matches like `(R, *)` but returns one result per entity. No pair is
//! registered with `_` as a part; query terms rewrite it to `*` (see
//! [`QueryBuilder::match_pair`](crate::query::QueryBuilder::match_pair)).

use alloc::{format, string::String, vec::Vec};
use bevy_platform::collections::{HashMap, HashSet};
use core::alloc::Layout;
use fixedbitset::FixedBitSet;
#[cfg(feature = "bevy_reflect")]
use {crate::reflect::ReflectComponent, bevy_reflect::Reflect};

use crate::{
    component::{
        Component, ComponentCloneBehavior, ComponentDescriptor, ComponentId, ComponentInfo,
        Components, ComponentsRegistrator, StorageType, ANY, WILDCARD, WILDCARD_PAIR,
    },
    entity::{Entities, Entity, EntityHashMap},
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

/// Stands for any relationship or any target in a query term that returns at most one result,
/// written `_`.
///
/// Its [`ComponentId`] is [`ANY`]. Unlike [`Wildcard`], no pair is ever registered with `_` as a
/// part: query terms take the parts of a pair and rewrite `_` to `*` with a mode that keeps only
/// the first match. It cannot be stored on an entity.
#[derive(Component, Debug, Clone, Copy, PartialEq, Eq, Default)]
#[component(immutable, clone_behavior = Ignore)]
#[cfg_attr(feature = "bevy_reflect", derive(Reflect), reflect(Component, Debug))]
pub struct Any;

/// Whether a component is a plain component, a relationship pair or a wildcard.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ComponentKind {
    /// A component that is not a pair.
    Plain,
    /// The pair `(relationship, target)`.
    Pair {
        /// The relationship component.
        relationship: ComponentId,
        /// The target entity.
        target: Entity,
        /// What the pair stores.
        ty: PairType,
    },
    /// `(R, *)` with `relationship: Some(R)`, `(*, T)` with `target: Some(T)`, or `(*, *)`
    /// ([`WILDCARD_PAIR`]) with neither.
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

/// What a pair `(R, T)` stores, derived when the pair is registered.
///
/// The first rule that applies picks it:
/// 1. If `R` has a size, the pair stores `R`.
/// 2. If `R` has [`PairIsTag`], the pair is a tag.
/// 3. If `T` is the entity of a component that has a size, the pair stores that component.
/// 4. Otherwise the pair is a tag.
///
/// A component "has a size" if it is a plain component whose layout is not zero-sized. Only
/// zero-sized relationships can have [`PairIsTag`], so a tag pair's relationship is always
/// zero-sized. The derived type does not change while the pair is registered.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum PairType {
    /// The pair stores values of its relationship.
    Relationship,
    /// The pair stores values of the component whose entity is its target.
    Target,
    /// The pair stores no value. It copies its relationship's zero-sized descriptor.
    Tag,
}

/// The part of a pair `(R, T)` whose values a typed accessor reads or writes: `R` for
/// [`First`](PairPart::First), or the component whose entity is `T` for
/// [`Second`](PairPart::Second).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum PairPart {
    First,
    Second,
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
    /// The indices of the entities in `targets`, so that despawning an entity that is not a
    /// target does not hash it. A bit may stay set for an index whose target was despawned and
    /// whose `(*, T)` is not retired yet: `targets` rejects it.
    target_bits: FixedBitSet,
    /// Relationships whose entity has [`Exclusive`].
    exclusive: HashSet<ComponentId>,
    /// The [`OnDespawnTarget`] of relationships that do not use the default.
    on_despawn_target: HashMap<ComponentId, OnDespawnTarget>,
    /// Relationships whose entity has [`PairIsTag`].
    tag: HashSet<ComponentId>,
    /// Relationships whose entity has [`Traversable`].
    traversable: HashSet<ComponentId>,
    /// The indices of the targets of pairs of traversable relationships, set when such a pair is
    /// registered. A bit may stay set for an index whose target was despawned, like a bit of
    /// `target_bits`.
    traversable_target_bits: FixedBitSet,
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
        assert_not_paired(components, id, "Exclusive");
        world.commands().queue(move |world: &mut World| {
            if world.get::<Exclusive>(entity).is_none() {
                return;
            }
            // A pair may have been registered by a command queued before this one.
            assert_not_paired(world.components(), id, "Exclusive");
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
            assert_not_paired(world.components(), id, "Exclusive");
            world.components.pairs.exclusive.remove(&id);
        });
    }
}

/// Makes every pair of the relationship whose component entity it is inserted on a tag, even
/// when the pair's target is the entity of a component that has a size. See [`PairType`].
///
/// Insert this on `R`'s entity before any pair of `R` is registered.
///
/// # Panics
///
/// Inserting it panics if the entity is not a component entity, if it is a pair or a
/// wildcard, if the component has a size, or if a pair of the relationship is already
/// registered. Removing it panics while pairs of the relationship are registered.
///
/// ```
/// # use bevy_ecs::{component::{PairIsTag, PairType}, prelude::*};
/// #[derive(Component)]
/// struct ParentOf;
///
/// #[derive(Component)]
/// struct Position(f32, f32);
///
/// let mut world = World::new();
/// let parent_of = world.register_component::<ParentOf>();
/// world.entity_mut(parent_of.entity()).insert(PairIsTag);
/// let position = world.register_component::<Position>().entity();
/// // Without `PairIsTag`, `(ParentOf, Position)` would store a `Position`.
/// world.spawn_empty().insert_pair(position, ParentOf);
/// let pair = world.pair_id::<ParentOf>(position);
/// assert_eq!(world.components().pair_type(pair), Some(PairType::Tag));
/// ```
#[derive(Component, Debug, Clone, Copy, PartialEq, Eq, Default)]
#[component(immutable, on_insert, on_remove, clone_behavior = Ignore)]
#[cfg_attr(feature = "bevy_reflect", derive(Reflect), reflect(Component, Debug))]
pub struct PairIsTag;

impl PairIsTag {
    fn on_insert(mut world: DeferredWorld, context: HookContext) {
        let entity = context.entity;
        let components = world.components();
        let Some(id) = components.id_of(entity) else {
            panic!(
                "`PairIsTag` can only be inserted on a component entity, and {entity} is not one"
            );
        };
        assert_not_paired(components, id, "PairIsTag");
        let info = components.get_info(id).expect("registered");
        assert!(
            info.layout().size() == 0,
            "{} has a size, so its pairs store it and cannot be tags",
            info.name()
        );
        world.commands().queue(move |world: &mut World| {
            if world.get::<PairIsTag>(entity).is_none() {
                return;
            }
            // A pair may have been registered by a command queued before this one.
            assert_not_paired(world.components(), id, "PairIsTag");
            world.components.pairs.tag.insert(id);
        });
    }

    fn on_remove(mut world: DeferredWorld, context: HookContext) {
        let entity = context.entity;
        world.commands().queue(move |world: &mut World| {
            let Some(id) = world.components().id_of(entity) else {
                // The relationship was unregistered with its pairs.
                return;
            };
            if world.get::<PairIsTag>(entity).is_some() {
                // Inserted again.
                return;
            }
            assert_not_paired(world.components(), id, "PairIsTag");
            world.components.pairs.tag.remove(&id);
        });
    }
}

/// Makes the relationship whose component entity it is inserted on traversable: query terms
/// such as [`Up<D, Pair<R>>`](crate::query::Up) can follow its pairs from an entity to its
/// targets, then to their targets, and so on.
///
/// A traversable relationship is declared acyclic: no entity may reach itself by following its
/// pairs. This is not checked when pairs are inserted. Following a cycle panics.
///
/// Every pair of a traversable relationship must store the relationship or nothing, so the
/// relationship must have a size, or have [`PairIsTag`].
///
/// While a traversable relationship has pairs, every structural change to one of their targets
/// increments [`Archetypes::traversal_generation`](crate::archetype::Archetypes::traversal_generation),
/// which tells traversal terms to resolve their sources again.
///
/// Insert this on `R`'s entity before any pair of `R` is registered.
///
/// # Panics
///
/// Inserting it panics if the entity is not a component entity, if it is a pair or a
/// wildcard, if a pair of the relationship is already registered, or if the relationship is
/// zero-sized and has no [`PairIsTag`]. Removing it panics while pairs of the relationship are
/// registered.
///
/// ```
/// # use bevy_ecs::{component::{PairIsTag, Traversable}, prelude::*, query::{Pair, Up}};
/// #[derive(Component)]
/// struct Under;
///
/// #[derive(Component)]
/// struct Position(f32);
///
/// let mut world = World::new();
/// let under = world.register_component::<Under>();
/// world.entity_mut(under.entity()).insert((PairIsTag, Traversable));
/// let root = world.spawn(Position(1.0)).id();
/// let leaf = world.spawn_empty().insert_pair(root, Under).id();
///
/// let mut query = world.query::<(Entity, Up<&Position, Pair<Under>>)>();
/// let (entity, position) = query.single(&world).unwrap();
/// assert_eq!((entity, position.0, position.source()), (leaf, 1.0, root));
/// ```
#[derive(Component, Debug, Clone, Copy, PartialEq, Eq, Default)]
#[component(immutable, on_insert, on_remove, clone_behavior = Ignore)]
#[cfg_attr(feature = "bevy_reflect", derive(Reflect), reflect(Component, Debug))]
pub struct Traversable;

impl Traversable {
    fn on_insert(mut world: DeferredWorld, context: HookContext) {
        let entity = context.entity;
        let components = world.components();
        let Some(id) = components.id_of(entity) else {
            panic!(
                "`Traversable` can only be inserted on a component entity, and {entity} is not one"
            );
        };
        assert_not_paired(components, id, "Traversable");
        let info = components.get_info(id).expect("registered");
        assert!(
            info.layout().size() > 0 || world.entity(entity).contains::<PairIsTag>(),
            "{} is zero-sized and has no `PairIsTag`, so its pairs may store their target's component, which traversal does not support",
            info.name()
        );
        world.commands().queue(move |world: &mut World| {
            if world.get::<Traversable>(entity).is_none() {
                return;
            }
            // A pair may have been registered by a command queued before this one.
            assert_not_paired(world.components(), id, "Traversable");
            world.components.pairs.traversable.insert(id);
        });
    }

    fn on_remove(mut world: DeferredWorld, context: HookContext) {
        let entity = context.entity;
        world.commands().queue(move |world: &mut World| {
            let Some(id) = world.components().id_of(entity) else {
                // The relationship was unregistered with its pairs.
                return;
            };
            if world.get::<Traversable>(entity).is_some() {
                // Inserted again.
                return;
            }
            assert_not_paired(world.components(), id, "Traversable");
            world.components.pairs.traversable.remove(&id);
        });
    }
}

/// Panics if `relationship` is a pair or a wildcard, or if a pair of it is registered, so that
/// the relationship trait `name` cannot be inserted on it or removed from it.
fn assert_not_paired(components: &Components, relationship: ComponentId, name: &str) {
    let info = components.get_info(relationship).expect("registered");
    assert!(
        !info.kind().is_pair_or_wildcard(),
        "{} is a pair or a wildcard, which cannot have `{name}`",
        info.name()
    );
    assert!(
        components.relationship_wildcard(relationship).is_none(),
        "the relationship {} cannot gain or lose `{name}` once a pair of it is registered",
        info.name()
    );
}

impl PairIndex {
    /// Forgets the relationship traits of the unregistered component `id`.
    pub(super) fn forget_relationship(&mut self, id: ComponentId) {
        self.exclusive.remove(&id);
        self.on_despawn_target.remove(&id);
        self.tag.remove(&id);
        self.traversable.remove(&id);
    }
}

impl Components {
    /// Returns the id of the pair `(relationship, target)`, if it is registered.
    ///
    /// `(relationship, WILDCARD.entity())` returns `(R, *)`, `(WILDCARD, target)` returns
    /// `(*, T)`, and `(WILDCARD, WILDCARD.entity())` returns [`WILDCARD_PAIR`]. No pair has [`ANY`]
    /// as a part, so this returns `None` for one.
    pub fn pair_id(&self, relationship: ComponentId, target: Entity) -> Option<ComponentId> {
        if relationship == WILDCARD && target == WILDCARD.entity() {
            Some(WILDCARD_PAIR)
        } else if relationship == ANY || target == ANY.entity() {
            None
        } else if target == WILDCARD.entity() {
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
    /// wildcard parts. Returns `None` for other components.
    pub fn pair_parts(&self, id: ComponentId) -> Option<(ComponentId, Entity)> {
        match self.get_info(id)?.kind() {
            ComponentKind::Pair {
                relationship,
                target,
                ..
            } => Some((relationship, target)),
            ComponentKind::Wildcard {
                relationship: Some(relationship),
                ..
            } => Some((relationship, WILDCARD.entity())),
            ComponentKind::Wildcard {
                target: Some(target),
                ..
            } => Some((WILDCARD, target)),
            ComponentKind::Wildcard { .. } => Some((WILDCARD, WILDCARD.entity())),
            ComponentKind::Plain => None,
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

    /// Returns `true` if the relationship `R` has [`PairIsTag`].
    #[inline]
    pub fn is_pair_tag(&self, relationship: ComponentId) -> bool {
        !self.pairs.tag.is_empty() && self.pairs.tag.contains(&relationship)
    }

    /// Returns `true` if the relationship `R` has [`Traversable`].
    #[inline]
    pub fn is_traversable(&self, relationship: ComponentId) -> bool {
        !self.pairs.traversable.is_empty() && self.pairs.traversable.contains(&relationship)
    }

    /// Returns what the pair `id` stores, or `None` if `id` is not a pair.
    #[inline]
    pub fn pair_type(&self, id: ComponentId) -> Option<PairType> {
        match self.get_info(id)?.kind() {
            ComponentKind::Pair { ty, .. } => Some(ty),
            _ => None,
        }
    }

    /// Returns the component whose entity is `entity`, if it is a plain component that has a
    /// size. A pair targeting `entity` can then store values of it. See [`PairType`].
    fn sized_component_of(&self, entity: Entity) -> Option<ComponentId> {
        let id = self.id_of(entity)?;
        let info = self.get_info(id)?;
        (info.kind() == ComponentKind::Plain && info.layout().size() > 0).then_some(id)
    }

    /// Derives what the pair `(relationship, target)` stores. See [`PairType`].
    ///
    /// `relationship` must be registered.
    fn derive_pair_type(&self, relationship: ComponentId, target: Entity) -> PairType {
        let info = self.get_info(relationship).expect("registered");
        if info.layout().size() > 0 {
            PairType::Relationship
        } else if self.is_pair_tag(relationship) {
            PairType::Tag
        } else if self.sized_component_of(target).is_some() {
            PairType::Target
        } else {
            PairType::Tag
        }
    }

    /// Panics unless typed accessors can read and write the pair `pair` as values of its
    /// `part`: of its relationship for [`PairPart::First`], which needs a pair that is not
    /// [`PairType::Target`], or of the component whose entity is its target for
    /// [`PairPart::Second`], which needs a [`PairType::Target`] pair.
    ///
    /// A [`PairType::Tag`] pair's relationship is zero-sized, so writing it is a no-op.
    #[track_caller]
    pub(crate) fn assert_pair_stores(&self, pair: ComponentId, part: PairPart) {
        let ty = self.pair_type(pair).expect("a registered pair");
        let ok = match part {
            PairPart::First => ty != PairType::Target,
            PairPart::Second => ty == PairType::Target,
        };
        if ok {
            return;
        }
        let name = self.get_name(pair).expect("registered");
        let (relationship, target) = self.pair_parts(pair).expect("a pair");
        match ty {
            PairType::Target => panic!(
                "the pair {name} stores values of its target {}, not of its relationship; use the `_second` form, e.g. `insert_pair_second`",
                self.target_name(target)
            ),
            PairType::Relationship => panic!(
                "the pair {name} stores values of its relationship {}; use the first form, e.g. `insert_pair`",
                self.target_name(relationship.entity())
            ),
            PairType::Tag => panic!(
                "the pair {name} is a tag; use the first form with its relationship, e.g. `insert_pair`"
            ),
        }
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

    /// Returns `true` if registered pairs copy the descriptor and hooks of `id`: pairs of `id`
    /// as relationship, and pairs targeting `id`'s entity that store values of `id`.
    pub(crate) fn is_pair_type_source(&self, id: ComponentId) -> bool {
        !self.pairs_of_relationship(id).is_empty()
            || self
                .pairs_of_target(id.entity())
                .iter()
                .any(|&pair| self.pair_type(pair) == Some(PairType::Target))
    }

    /// Panics if `entity` cannot become a component with `layout`, because a pair targeting it
    /// was registered as a tag and would store the component under the rules of [`PairType`].
    pub(crate) fn assert_can_define_at(&self, entity: Entity, layout: Layout) {
        if layout.size() == 0 {
            return;
        }
        for &pair in self.pairs_of_target(entity) {
            let Some(ComponentKind::Pair {
                relationship,
                ty: PairType::Tag,
                ..
            }) = self.get_info(pair).map(ComponentInfo::kind)
            else {
                continue;
            };
            assert!(
                self.is_pair_tag(relationship),
                "cannot define a component that has a size at {entity}: the pair {} was registered as a tag, and would store the component",
                self.get_name(pair).expect("registered")
            );
        }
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
    /// This is a bit test for an entity that is not a target, which keeps it out of the way of
    /// despawns.
    #[inline]
    pub(crate) fn is_pair_target(&self, entity: Entity) -> bool {
        self.pairs
            .target_bits
            .contains(entity.index().index() as usize)
            && self.pairs.targets.contains_key(&entity)
    }

    /// Returns `true` if a registered pair of a [`Traversable`] relationship may target
    /// `entity`. A structural change to such an entity can change what traversal terms resolve.
    ///
    /// This may return `true` for an entity that is only the target of pairs of other
    /// relationships, if a target of a traversable relationship had its index before. It is a
    /// bit test for an entity that is not a target.
    #[inline]
    pub(crate) fn is_traversable_target(&self, entity: Entity) -> bool {
        self.pairs
            .traversable_target_bits
            .contains(entity.index().index() as usize)
            && self.pairs.targets.contains_key(&entity)
    }

    /// Removes the pair or wildcard `id` from the pair index, so that it is not found by its
    /// parts anymore.
    ///
    /// `entities` tells which entity is at the index of a forgotten target now: if it is a target
    /// too, the index stays marked.
    pub(crate) fn forget_pair(&mut self, id: ComponentId, entities: &Entities) {
        let Some(info) = self.components.get(id) else {
            return;
        };
        let index = &mut self.pairs;
        match info.kind() {
            ComponentKind::Plain => {}
            ComponentKind::Pair {
                relationship,
                target,
                ..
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
                    // The index may have been reused by a target registered before this one
                    // was retired.
                    let current = entities.resolve_from_index(target.index());
                    if !index.targets.contains_key(&current) {
                        index
                            .target_bits
                            .set(target.index().index() as usize, false);
                        // Only the targets of traversable relationships grew this one.
                        let bit = target.index().index() as usize;
                        if bit < index.traversable_target_bits.len() {
                            index.traversable_target_bits.set(bit, false);
                        }
                    }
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
    /// `(WILDCARD, target)` only `(*, T)`. `(WILDCARD, WILDCARD.entity())` returns
    /// [`WILDCARD_PAIR`], which every world registers.
    ///
    /// What the pair stores is derived from its parts (see [`PairType`]): the relationship's
    /// values, the values of the component whose entity is the target, or nothing. The pair
    /// copies the layout, drop function, storage type, mutability, clone behavior and hooks of
    /// the component it stores, or of the relationship if it is a tag. It has no
    /// [`TypeId`](core::any::TypeId), so it can be unregistered, and it has no required
    /// components even if the component it copies does.
    ///
    /// The entity of the pair is spawned by the next
    /// [`World::flush`](crate::world::World::flush).
    ///
    /// # Panics
    ///
    /// Panics if `relationship` is not a registered component, if it is a pair or a
    /// wildcard, or if either part is [`ANY`].
    pub fn register_pair(&mut self, relationship: ComponentId, target: Entity) -> ComponentId {
        assert!(
            relationship != ANY && target != ANY.entity(),
            "`_` only appears in query terms, and cannot be part of a registered pair"
        );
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

        let ty = self.derive_pair_type(relationship, target);
        let traversable = self.is_traversable(relationship);
        assert!(
            !(traversable && ty == PairType::Target),
            "the traversable relationship {} lost `PairIsTag`, so its pair with {} would store its target's component",
            self.target_name(relationship.entity()),
            self.target_name(target)
        );
        let source = match ty {
            PairType::Relationship | PairType::Tag => relationship,
            // `derive_pair_type` checked that the target is a component.
            PairType::Target => self.sized_component_of(target).unwrap(),
        };
        let name = format!(
            "({}, {})",
            self.target_name(relationship.entity()),
            self.target_name(target)
        );
        // SAFETY: `relationship` was checked above, and `source` is either it or a registered
        // component.
        let info = unsafe { self.get_info_unchecked(source) };
        let descriptor = info.descriptor.for_pair(name);
        let hooks = info.hooks.clone();
        let kind = ComponentKind::Pair {
            relationship,
            target,
            ty,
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
        if traversable {
            index
                .traversable_target_bits
                .grow_and_insert(target.index().index() as usize);
        }
        id
    }

    /// Registers `(*, *)` at [`WILDCARD_PAIR`]. Called once, by [`World`] initialization.
    pub(crate) fn register_wildcard_pair(&mut self) -> ComponentId {
        let id =
            self.register_component_with_descriptor(wildcard_descriptor(String::from("(*, *)")));
        // SAFETY: just registered.
        unsafe { self.components.components.get_mut(id).unwrap_unchecked() }.kind =
            ComponentKind::Wildcard {
                relationship: None,
                target: None,
            };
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
        let index = &mut self.components.pairs;
        index.targets.insert(
            target,
            PairRecord {
                wildcard: id,
                pairs: Vec::new(),
            },
        );
        index
            .target_bits
            .grow_and_insert(target.index().index() as usize);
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
    /// Panics if `target` is not spawned, if `relationship` is not a registered component or
    /// is a pair or a wildcard, or if either part is [`ANY`].
    pub fn register_pair(&mut self, relationship: ComponentId, target: Entity) -> ComponentId {
        if let Some(id) = self.components.pair_id(relationship, target) {
            return id;
        }
        assert!(
            relationship != ANY && target != ANY.entity(),
            "`_` only appears in query terms, and cannot be part of a registered pair"
        );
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

    /// Registers `R`, `T` and the pair `(R, T)` whose target is `T`'s component entity, and
    /// returns the pair's id.
    ///
    /// The pair stores values of `T` if `R` is zero-sized, has no [`PairIsTag`] and `T` has a
    /// size. See [`PairType`].
    pub fn typed_pair_id<R: Component, T: Component>(&mut self) -> ComponentId {
        let target = self.register_component::<T>().entity();
        self.pair_id::<R>(target)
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

/// Panics if an entity has a pair that matches `(*, T)` whose relationship has
/// [`OnDespawnTarget::Panic`]. Calls `despawned` with each entity that has a pair that matches
/// it whose relationship has [`OnDespawnTarget::Despawn`].
pub(crate) fn assert_holders_can_lose(
    world: &World,
    wildcard: ComponentId,
    mut despawned: impl FnMut(Entity),
) {
    let components = world.components();
    if components.pairs.on_despawn_target.is_empty() {
        return;
    }
    let archetypes = world.archetypes();
    let Some(record) = archetypes.component_index().get(wildcard) else {
        return;
    };
    for &archetype_id in record.archetypes() {
        let archetype = &archetypes[archetype_id];
        if archetype.is_empty() {
            continue;
        }
        let pairs = archetype.wildcard_pair_records(wildcard);
        let panicking = pairs
            .iter()
            .find(|pair| components.on_despawn_target(pair.relationship) == OnDespawnTarget::Panic);
        if let Some(pair) = panicking {
            panic!(
                "cannot despawn {}: entities have the pair {}, whose relationship has `OnDespawnTarget::Panic`",
                pair.target,
                components.get_name(pair.id).expect("registered")
            );
        }
        if pairs
            .iter()
            .any(|pair| components.on_despawn_target(pair.relationship) == OnDespawnTarget::Despawn)
        {
            archetype
                .entities()
                .iter()
                .for_each(|entity| despawned(entity.id()));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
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
                target: t,
                ty: PairType::Relationship,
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
        assert!(world.archetypes()[dead_archetype].is_vacant());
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
        assert_eq!(index.get_record(any_target, archetype).unwrap().count(), 2);
        assert_eq!(index.get_record(any_t1, archetype).unwrap().count(), 1);
    }

    /// Defines a relationship that is not a Rust type, so that it can be unregistered.
    fn define_relationship(world: &mut World) -> ComponentId {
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
        world.components().id_of(relationship).unwrap()
    }

    fn insert_u32_pair(world: &mut World, entity: Entity, pair: ComponentId) {
        OwningPtr::make(1_u32, |ptr| {
            // SAFETY: pairs of `define_relationship` store `u32`.
            unsafe { world.entity_mut(entity).insert_by_id(pair, ptr) };
        });
    }

    #[test]
    fn unregistering_the_relationship_removes_its_records() {
        let mut world = World::new();
        let a = world.register_component::<A>();
        let relationship = define_relationship(&mut world);
        let [t1, t2] = [world.spawn_empty().id(), world.spawn_empty().id()];
        let held = world.register_pair(relationship, t1);
        let unheld = world.register_pair(relationship, t2);
        let any_target = world
            .components()
            .relationship_wildcard(relationship)
            .unwrap();
        let any_t1 = world.components().target_wildcard(t1).unwrap();
        let source = world.spawn(A).id();
        insert_u32_pair(&mut world, source, held);
        let dead = world.entity(source).archetype().id();
        let live = world.spawn(A).archetype().id();

        world.despawn(relationship.entity());

        let archetypes = world.archetypes();
        let index = archetypes.component_index();
        for id in [relationship, held, unheld, any_target, any_t1] {
            assert!(index.get(id).is_none());
        }
        for id in [a, WILDCARD] {
            assert!(index.get_record(id, &archetypes[dead]).is_none());
            assert!(index.get_record(id, &archetypes[live]).is_some());
        }
        assert_eq!(world.entity(source).archetype().id(), live);
    }

    #[test]
    fn wildcard_pair_is_registered_with_the_world() {
        let mut world = World::new();
        let components = world.components();
        assert_eq!(
            components.pair_id(WILDCARD, WILDCARD.entity()),
            Some(WILDCARD_PAIR)
        );
        assert_eq!(
            components.pair_parts(WILDCARD_PAIR),
            Some((WILDCARD, WILDCARD.entity()))
        );
        assert!(components
            .get_info(WILDCARD_PAIR)
            .unwrap()
            .kind()
            .is_pair_or_wildcard());
        // Regression: this used to register a `(*, T)` whose target was `WILDCARD.entity()`.
        assert_eq!(
            world.register_pair(WILDCARD, WILDCARD.entity()),
            WILDCARD_PAIR
        );
        assert_eq!(world.components().target_wildcard(WILDCARD.entity()), None);
        assert_eq!(world.components().pair_id(ANY, WILDCARD.entity()), None);
    }

    #[test]
    #[should_panic(expected = "`_` only appears in query terms")]
    fn registering_a_pair_with_any_target_panics() {
        let mut world = World::new();
        let likes = world.register_component::<Likes>();
        world.register_pair(likes, ANY.entity());
    }

    #[test]
    #[should_panic(expected = "`_` only appears in query terms")]
    fn registering_a_pair_with_any_relationship_panics() {
        let mut world = World::new();
        let t = world.spawn_empty().id();
        world.register_pair(ANY, t);
    }

    fn insert_unit_by_id(world: &mut World, id: ComponentId) {
        let source = world.spawn_empty().id();
        OwningPtr::make((), |ptr| {
            // SAFETY: the wildcards and `Any` have the layout of `()`.
            unsafe { world.entity_mut(source).insert_by_id(id, ptr) };
        });
    }

    #[test]
    #[should_panic(expected = "cannot be stored on an entity")]
    fn inserting_wildcard_by_id_panics() {
        insert_unit_by_id(&mut World::new(), WILDCARD);
    }

    #[test]
    #[should_panic(expected = "cannot be stored on an entity")]
    fn inserting_wildcard_pair_by_id_panics() {
        insert_unit_by_id(&mut World::new(), WILDCARD_PAIR);
    }

    #[test]
    #[should_panic(expected = "cannot be stored on an entity")]
    fn inserting_any_by_id_panics() {
        insert_unit_by_id(&mut World::new(), ANY);
    }

    #[test]
    #[should_panic(expected = "cannot be stored on an entity")]
    fn inserting_the_wildcard_marker_panics() {
        World::new().spawn(Wildcard);
    }

    #[test]
    #[should_panic(expected = "cannot be stored on an entity")]
    fn inserting_the_any_marker_panics() {
        World::new().spawn((A, Any));
    }

    #[test]
    fn archetypes_match_any_component_and_any_pair() {
        let mut world = World::new();
        let likes = world.register_component::<Likes>();
        let t = world.spawn_empty().id();
        let pair = world.register_pair(likes, t);
        let plain = world.spawn(A).id();
        let paired = world.spawn(A).id();
        insert_pair(&mut world, paired, pair, Likes(1));
        let empty = world.spawn_empty().id();

        let archetype = |e: Entity| &world.archetypes()[world.entity(e).archetype().id()];
        assert!(archetype(plain).matches_id(WILDCARD));
        assert!(!archetype(plain).matches_id(WILDCARD_PAIR));
        assert!(archetype(paired).matches_id(WILDCARD));
        assert!(archetype(paired).matches_id(WILDCARD_PAIR));
        assert!(!archetype(empty).matches_id(WILDCARD));
        assert_eq!(
            archetype(paired).pairs(),
            archetype(paired).wildcard_pair_records(WILDCARD_PAIR)
        );
        assert_eq!(
            archetype(paired)
                .pairs()
                .iter()
                .map(|pair| (pair.id, pair.relationship, pair.target))
                .collect::<Vec<_>>(),
            alloc::vec![(pair, likes, t)]
        );
        assert!(archetype(plain).pairs().is_empty());
        let index = world.archetypes().component_index();
        let paired = archetype(paired);
        assert_eq!(index.get_record(WILDCARD, paired).unwrap().count(), 2);
        assert_eq!(index.get_record(WILDCARD_PAIR, paired).unwrap().count(), 1);
        assert!(index.get_record(WILDCARD_PAIR, archetype(plain)).is_none());
        assert!(index.get_record(WILDCARD, archetype(empty)).is_none());
    }

    #[test]
    fn query_by_any_component_and_any_pair() {
        let mut world = World::new();
        let likes = world.register_component::<Likes>();
        let t = world.spawn_empty().id();
        let pair = world.register_pair(likes, t);
        let mut with_any = QueryBuilder::<Entity>::new(&mut world)
            .with_id(WILDCARD)
            .build();
        let mut with_any_pair = QueryBuilder::<Entity>::new(&mut world)
            .with_id(WILDCARD_PAIR)
            .build();
        let mut without_any_pair = QueryBuilder::<Entity>::new(&mut world)
            .with::<A>()
            .without_id(WILDCARD_PAIR)
            .build();
        // `WILDCARD` is this query's only required id.
        let mut read_any = QueryBuilder::<FilteredEntityRef>::new(&mut world)
            .ref_id(WILDCARD)
            .build();
        assert!(read_any.component_access().required.contains(WILDCARD));

        let plain = world.spawn(A).id();
        let paired = world.spawn(A).id();
        insert_pair(&mut world, paired, pair, Likes(1));
        let only_pair = world.spawn_empty().id();
        insert_pair(&mut world, only_pair, pair, Likes(2));
        world.spawn_empty();

        let sorted = |mut entities: Vec<Entity>| {
            entities.sort();
            entities
        };
        assert_eq!(
            sorted(with_any.iter(&world).collect()),
            sorted(alloc::vec![plain, paired, only_pair])
        );
        assert_eq!(
            sorted(with_any_pair.iter(&world).collect()),
            sorted(alloc::vec![paired, only_pair])
        );
        assert_eq!(
            without_any_pair.iter(&world).collect::<Vec<_>>(),
            alloc::vec![plain]
        );
        assert_eq!(
            sorted(read_any.iter(&world).map(|e| e.id()).collect()),
            sorted(alloc::vec![plain, paired, only_pair])
        );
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
    #[should_panic(expected = "once pairs that copy the component are registered")]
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
    fn despawn_policies_act_on_the_holders_only() {
        let mut world = World::new();
        let part_of = world.register_component::<PartOf>();
        world
            .entity_mut(part_of.entity())
            .insert(OnDespawnTarget::Despawn);
        let likes = world.register_component::<Likes>();
        world
            .entity_mut(likes.entity())
            .insert(OnDespawnTarget::Panic);
        let t = world.spawn_empty().id();
        // Many pairs target `t`, but only some are held. The `Panic` one is not.
        let mut unheld: Vec<ComponentId> = (0..20)
            .map(|_| {
                let relationship = define_relationship(&mut world);
                world.register_pair(relationship, t)
            })
            .collect();
        unheld.push(world.register_pair(likes, t));
        let held_relationship = define_relationship(&mut world);
        let held = world.register_pair(held_relationship, t);
        let part = world.spawn(A).insert_pair(t, PartOf).id();
        let holder = world.spawn(A).id();
        insert_u32_pair(&mut world, holder, held);
        let bystander = world.spawn(A).id();

        world.despawn(t);

        assert!(world.get_entity(part).is_err());
        assert!(!world.entity(holder).contains_id(held));
        assert!(world.get_entity(bystander).is_ok());
        for pair in unheld.into_iter().chain([held]) {
            assert!(world.components().get_info(pair).is_none());
        }
        assert!(world.components().target_wildcard(t).is_none());
    }

    #[test]
    fn unregistering_the_relationship_while_a_hook_inserts_its_pair_again() {
        #[derive(Resource, Default)]
        struct Removals(usize);

        fn on_remove(mut world: DeferredWorld, context: HookContext) {
            let mut removals = world.resource_mut::<Removals>();
            removals.0 += 1;
            if removals.0 == 1 {
                world.commands().queue(move |world: &mut World| {
                    insert_u32_pair(world, context.entity, context.component_id);
                });
            }
        }

        let mut world = World::new();
        world.init_resource::<Removals>();
        let relationship = define_relationship(&mut world);
        world
            .register_component_hooks_by_id(relationship)
            .unwrap()
            .on_remove(on_remove);
        let t = world.spawn_empty().id();
        let pair = world.register_pair(relationship, t);
        let source = world.spawn_empty().id();
        insert_u32_pair(&mut world, source, pair);

        world.despawn(relationship.entity());

        assert_eq!(world.resource::<Removals>().0, 2);
        assert!(!world.entity(source).contains_id(pair));
        assert!(world.components().get_info(pair).is_none());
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
    fn only_targets_are_marked() {
        let mut world = World::new();
        let likes = world.register_component::<Likes>();
        let [t, plain] = [world.spawn_empty().id(), world.spawn_empty().id()];
        assert!(!world.components().is_pair_target(t));
        world.register_pair(likes, t);
        assert!(world.components().is_pair_target(t));
        assert!(!world.components().is_pair_target(plain));

        world.despawn(t);
        assert!(!world.components().is_pair_target(t));
        assert!(!world
            .components()
            .pairs
            .target_bits
            .contains(t.index().index() as usize));
    }

    #[test]
    fn a_reused_index_stays_marked_for_its_new_target() {
        let mut world = World::new();
        let likes = world.register_component::<Likes>();
        let t = world.spawn_empty().id();
        world.register_pair(likes, t);
        // The entity that takes `t`'s index once `t` is despawned, registered as a target before
        // the pairs of `t` are retired.
        let next = Entity::from_index_and_generation(t.index(), t.generation().after_versions(1));
        world.components_registrator().register_pair(likes, next);
        world.flush_components();

        world.despawn(t);

        assert_eq!(world.entities().resolve_from_index(t.index()), next);
        assert!(world.components().target_wildcard(t).is_none());
        assert!(world.components().is_pair_target(next));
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
        let slots = world.archetypes().archetypes.len();
        world.despawn(t);
        assert!(world.entity(e).contains::<A>());
        assert_eq!(world.entity(e).archetype().component_count(), 1);
        // Removing the pairs one by one would have created intermediate archetypes.
        assert_eq!(world.archetypes().archetypes.len(), slots);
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

    /// A zero-sized relationship.
    #[derive(Component)]
    struct Eats;

    /// A sized component used as a pair target.
    #[derive(Component, Debug, PartialEq, Eq)]
    struct Apples(u32);

    /// A zero-sized component used as a pair target.
    #[derive(Component)]
    struct Begin;

    fn pair_info(world: &World, pair: ComponentId) -> &ComponentInfo {
        world.components().get_info(pair).unwrap()
    }

    #[test]
    fn sized_relationships_store_themselves() {
        let mut world = World::new();
        let apples = world.register_component::<Apples>().entity();
        let t = world.spawn_empty().id();
        let likes = world.register_component::<Likes>();
        for target in [t, apples] {
            let pair = world.register_pair(likes, target);
            assert_eq!(
                world.components().pair_type(pair),
                Some(PairType::Relationship)
            );
            assert_eq!(pair_info(&world, pair).layout(), Layout::new::<Likes>());
        }
        assert_eq!(world.components().pair_type(likes), None);
    }

    #[test]
    fn zero_sized_relationships_store_sized_targets() {
        #[derive(Resource, Default)]
        struct Seen(Vec<(&'static str, ComponentId)>);

        #[derive(Component)]
        #[component(
            immutable,
            storage = "SparseSet",
            on_add = record_add,
            on_remove = record_remove
        )]
        struct Hooked(#[expect(dead_code, reason = "gives the component a size")] u64);

        fn record_add(mut world: DeferredWorld, context: HookContext) {
            world
                .resource_mut::<Seen>()
                .0
                .push(("add", context.component_id));
        }
        fn record_remove(mut world: DeferredWorld, context: HookContext) {
            world
                .resource_mut::<Seen>()
                .0
                .push(("remove", context.component_id));
        }

        let mut world = World::new();
        world.init_resource::<Seen>();
        let hooked = world.register_component::<Hooked>().entity();
        let pair = world.pair_id::<Eats>(hooked);
        assert_eq!(world.components().pair_type(pair), Some(PairType::Target));
        let info = pair_info(&world, pair);
        assert_eq!(info.layout(), Layout::new::<Hooked>());
        assert_eq!(info.storage_type(), StorageType::SparseSet);
        assert!(!info.mutable());
        assert_eq!(info.type_id(), None);
        let e = world.spawn_empty().id();
        OwningPtr::make(Hooked(1), |ptr| {
            // SAFETY: the pair stores `Hooked`.
            unsafe { world.entity_mut(e).insert_by_id(pair, ptr) };
        });
        // Stored like `Hooked`: in a sparse set, although `Eats` is a table component.
        assert!(world
            .storages()
            .sparse_sets
            .get(pair)
            .is_some_and(|set| set.contains(e)));
        world.entity_mut(e).remove_by_id(pair);
        assert_eq!(
            world.resource::<Seen>().0,
            alloc::vec![("add", pair), ("remove", pair)]
        );
    }

    #[test]
    fn target_typed_pairs_drop_their_values() {
        #[derive(Component)]
        struct Counted(#[expect(dead_code, reason = "dropped to count")] Arc<()>);

        let token = Arc::new(());
        let mut world = World::new();
        let counted = world.register_component::<Counted>().entity();
        let pair = world.pair_id::<Eats>(counted);
        assert_eq!(world.components().pair_type(pair), Some(PairType::Target));
        let insert = |world: &mut World| {
            let e = world.spawn_empty().id();
            OwningPtr::make(Counted(token.clone()), |ptr| {
                // SAFETY: the pair stores `Counted`.
                unsafe { world.entity_mut(e).insert_by_id(pair, ptr) };
            });
            e
        };
        let removed = insert(&mut world);
        let despawned = insert(&mut world);
        assert_eq!(Arc::strong_count(&token), 3);
        world.entity_mut(removed).remove_by_id(pair);
        assert_eq!(Arc::strong_count(&token), 2);
        world.despawn(despawned);
        assert_eq!(Arc::strong_count(&token), 1);
    }

    #[test]
    fn despawning_a_dynamic_target_drops_target_typed_values() {
        /// # Safety
        ///
        /// `ptr` must point to an `Arc<()>`.
        unsafe fn drop_arc(ptr: OwningPtr<'_>) {
            // SAFETY: ensured by the caller.
            unsafe { ptr.drop_as::<Arc<()>>() };
        }

        let token = Arc::new(());
        let mut world = World::new();
        // SAFETY: `drop_arc` drops the values of this layout, and `Arc<()>` is `Send + Sync`.
        let descriptor = unsafe {
            ComponentDescriptor::new_with_layout(
                "Counted",
                StorageType::Table,
                Layout::new::<Arc<()>>(),
                Some(drop_arc),
                true,
                false,
                ComponentCloneBehavior::Ignore,
                None,
            )
        };
        let counted = world.spawn(ComponentDefinition::new(descriptor)).id();
        let pair = world.pair_id::<Eats>(counted);
        assert_eq!(world.components().pair_type(pair), Some(PairType::Target));
        for _ in 0..2 {
            let e = world.spawn(A).id();
            OwningPtr::make(token.clone(), |ptr| {
                // SAFETY: the pair stores `Arc<()>`.
                unsafe { world.entity_mut(e).insert_by_id(pair, ptr) };
            });
        }
        assert_eq!(Arc::strong_count(&token), 3);
        world.despawn(counted);
        assert_eq!(Arc::strong_count(&token), 1);
        assert!(world.components().get_info(pair).is_none());
    }

    #[test]
    fn zero_sized_pairs_without_a_sized_part_are_tags() {
        let mut world = World::new();
        let begin = world.register_component::<Begin>().entity();
        let t = world.spawn_empty().id();
        let eats = world.register_component::<Eats>();
        for target in [t, begin] {
            let pair = world.register_pair(eats, target);
            assert_eq!(world.components().pair_type(pair), Some(PairType::Tag));
            assert_eq!(pair_info(&world, pair).layout(), Layout::new::<Eats>());
        }
    }

    #[test]
    fn pair_is_tag_makes_pairs_with_sized_targets_tags() {
        let mut world = World::new();
        let eats = world.register_component::<Eats>();
        world.entity_mut(eats.entity()).insert(PairIsTag);
        assert!(world.components().is_pair_tag(eats));
        let apples = world.register_component::<Apples>().entity();
        let pair = world.register_pair(eats, apples);
        assert_eq!(world.components().pair_type(pair), Some(PairType::Tag));
        assert_eq!(pair_info(&world, pair).layout(), Layout::new::<Eats>());
    }

    #[test]
    #[should_panic(expected = "has a size")]
    fn pair_is_tag_on_a_sized_relationship_panics() {
        let mut world = World::new();
        let likes = world.register_component::<Likes>();
        world.entity_mut(likes.entity()).insert(PairIsTag);
    }

    #[test]
    #[should_panic(expected = "cannot gain or lose `PairIsTag` once a pair of it is registered")]
    fn pair_is_tag_on_a_paired_relationship_panics() {
        let mut world = World::new();
        let apples = world.register_component::<Apples>().entity();
        let eats = world.register_component::<Eats>();
        world.register_pair(eats, apples);
        world.entity_mut(eats.entity()).insert(PairIsTag);
    }

    #[test]
    #[should_panic(expected = "cannot gain or lose `PairIsTag` once a pair of it is registered")]
    fn removing_pair_is_tag_from_a_paired_relationship_panics() {
        let mut world = World::new();
        let eats = world.register_component::<Eats>();
        world.entity_mut(eats.entity()).insert(PairIsTag);
        let t = world.spawn_empty().id();
        world.register_pair(eats, t);
        world.entity_mut(eats.entity()).remove::<PairIsTag>();
    }

    fn u32_descriptor() -> ComponentDescriptor {
        // SAFETY: `u32` needs no drop and is `Send + Sync`.
        unsafe {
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
        }
    }

    #[test]
    #[should_panic(expected = "was registered as a tag, and would store the component")]
    fn defining_a_sized_component_at_a_tag_target_panics() {
        let mut world = World::new();
        let bob = world.spawn_empty().id();
        world.pair_id::<Eats>(bob);
        world
            .entity_mut(bob)
            .insert(ComponentDefinition::new(u32_descriptor()));
    }

    #[test]
    fn defining_a_component_at_a_target_of_sized_or_tag_relationships() {
        #[derive(Component)]
        struct ParentOf;

        let mut world = World::new();
        let parent_of = world.register_component::<ParentOf>();
        world.entity_mut(parent_of.entity()).insert(PairIsTag);
        let bob = world.spawn_empty().id();
        world.pair_id::<Likes>(bob);
        world.pair_id::<ParentOf>(bob);
        world
            .entity_mut(bob)
            .insert(ComponentDefinition::new(u32_descriptor()));
        assert!(world.components().id_of(bob).is_some());
    }

    #[test]
    #[should_panic(expected = "once pairs that copy the component are registered")]
    fn changing_the_hooks_of_a_pair_type_panics() {
        let mut world = World::new();
        let apples = world.register_component::<Apples>().entity();
        world.pair_id::<Eats>(apples);
        let _ = world.register_component_hooks::<Apples>();
    }

    #[test]
    fn typed_pairs_follow_the_pair_type() {
        #[derive(Component, Debug, PartialEq)]
        struct Position(f32, f32);
        #[derive(Component)]
        struct End;
        #[derive(Component)]
        struct ParentOf;

        let mut world = World::new();
        let parent_of = world.register_component::<ParentOf>();
        world.entity_mut(parent_of.entity()).insert(PairIsTag);
        let bob = world.spawn_empty().id();
        let begin = world.register_component::<Begin>().entity();
        let end = world.register_component::<End>().entity();
        let position = world.register_component::<Position>().entity();
        let apples = world.register_component::<Apples>().entity();

        let e = world
            .spawn_empty()
            .insert_pair(begin, Position(0., 0.))
            .insert_pair(end, Position(10., 20.))
            .insert_pair_second::<Eats, Apples>(Apples(3))
            .insert_pair(bob, Eats)
            .insert_pair(position, ParentOf)
            .id();

        let components = world.components();
        let pair_type = |pair| components.pair_type(pair);
        let eats = components.component_id::<Eats>().unwrap();
        let position_id = components.component_id::<Position>().unwrap();
        assert_eq!(
            pair_type(components.pair_id(position_id, begin).unwrap()),
            Some(PairType::Relationship)
        );
        assert_eq!(
            pair_type(components.pair_id(eats, apples).unwrap()),
            Some(PairType::Target)
        );
        assert_eq!(
            pair_type(components.pair_id(eats, bob).unwrap()),
            Some(PairType::Tag)
        );
        assert_eq!(
            pair_type(components.pair_id(parent_of, position).unwrap()),
            Some(PairType::Tag)
        );

        let entity = world.entity(e);
        assert_eq!(entity.get_pair::<Position>(end), Some(&Position(10., 20.)));
        assert_eq!(entity.get_pair_second::<Eats, Apples>(), Some(&Apples(3)));
        assert!(entity.get_pair::<Eats>(apples).is_some());
        assert!(entity.get_pair::<Eats>(bob).is_some());
        assert!(entity.get_pair::<Eats>(begin).is_none());
        assert!(entity.get_pair::<ParentOf>(position).is_some());
        let mut targets: Vec<Entity> = entity.pairs::<Eats>().map(|(t, _)| t).collect();
        targets.sort();
        let mut expected = alloc::vec![apples, bob];
        expected.sort();
        assert_eq!(targets, expected);

        world
            .entity_mut(e)
            .get_pair_second_mut::<Eats, Apples>()
            .unwrap()
            .0 += 1;
        assert_eq!(
            world.entity(e).get_pair_second::<Eats, Apples>(),
            Some(&Apples(4))
        );
        let mut entity_mut = world.get_entity_mut(e).unwrap().into_mutable();
        entity_mut.get_pair_second_mut::<Eats, Apples>().unwrap().0 += 1;
        assert_eq!(
            entity_mut.get_pair_second::<Eats, Apples>(),
            Some(&Apples(5))
        );

        world.entity_mut(e).remove_pair::<Eats>(apples);
        assert_eq!(world.entity(e).get_pair_second::<Eats, Apples>(), None);
        assert!(world.entity(e).get_pair::<Eats>(bob).is_some());
    }

    #[test]
    fn insert_pair_second_with_commands() {
        let mut world = World::new();
        let e = world.spawn_empty().id();
        world
            .commands()
            .entity(e)
            .insert_pair_second::<Eats, Apples>(Apples(1));
        world.flush();
        assert_eq!(
            world.entity(e).get_pair_second::<Eats, Apples>(),
            Some(&Apples(1))
        );
    }

    #[test]
    fn zero_sized_relationships_change_target_typed_pairs() {
        let mut world = World::new();
        let apples = world.register_component::<Apples>().entity();
        let e = world
            .spawn_empty()
            .insert_pair_second::<Eats, Apples>(Apples(1))
            .id();
        world.clear_trackers();
        let pair = world.typed_pair_id::<Eats, Apples>();
        let changed = |world: &World| {
            world
                .entity(e)
                .get_change_ticks_by_id(pair)
                .unwrap()
                .is_changed(world.last_change_tick(), world.read_change_tick())
        };
        assert!(!changed(&world));
        world
            .entity_mut(e)
            .get_pair_mut::<Eats>(apples)
            .unwrap()
            .set_changed();
        assert!(changed(&world));
        assert_eq!(
            world.entity(e).get_pair_second::<Eats, Apples>(),
            Some(&Apples(1))
        );
    }

    #[test]
    fn over_aligned_zero_sized_relationships_read_target_typed_pairs() {
        #[derive(Component)]
        #[repr(align(64))]
        struct Aligned;

        let mut world = World::new();
        let apples = world.register_component::<Apples>().entity();
        let e = world
            .spawn_empty()
            .insert_pair_second::<Aligned, Apples>(Apples(1))
            .id();
        let entity = world.entity(e);
        let value: *const Aligned = entity.get_pair::<Aligned>(apples).unwrap();
        assert!(value.is_aligned());
        assert_eq!(entity.pairs::<Aligned>().count(), 1);
    }

    #[test]
    #[should_panic(expected = "not of its relationship")]
    fn insert_pair_on_a_target_typed_pair_panics() {
        let mut world = World::new();
        let apples = world.register_component::<Apples>().entity();
        world.spawn_empty().insert_pair(apples, Eats);
    }

    #[test]
    #[should_panic(expected = "stores values of its relationship")]
    fn insert_pair_second_on_a_relationship_typed_pair_panics() {
        let mut world = World::new();
        world
            .spawn_empty()
            .insert_pair_second::<Likes, Apples>(Apples(1));
    }

    #[test]
    #[should_panic(expected = "is a tag")]
    fn insert_pair_second_on_a_tag_pair_panics() {
        #[derive(Component)]
        struct ParentOf;

        let mut world = World::new();
        let parent_of = world.register_component::<ParentOf>();
        world.entity_mut(parent_of.entity()).insert(PairIsTag);
        world
            .spawn_empty()
            .insert_pair_second::<ParentOf, Apples>(Apples(1));
    }

    #[test]
    #[should_panic(expected = "stores values of its relationship")]
    fn get_pair_second_on_a_relationship_typed_pair_panics() {
        let mut world = World::new();
        let apples = world.register_component::<Apples>().entity();
        let e = world.spawn_empty().insert_pair(apples, Likes(1)).id();
        world.entity(e).get_pair_second::<Likes, Apples>();
    }
}
