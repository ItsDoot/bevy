//! Constant components included in every world.

use crate::component::ComponentId;

/// The number of component ids in the low range.
///
/// Component ids below this value are stored densely: in bitsets, in arrays indexed by id,
/// and in per-table lookup arrays. Components registered after the low range is used up
/// still work, but each lookup costs a hash or a binary search instead of an array index.
///
/// Building with `--cfg bevy_ecs_high_component_ids` shrinks the low range to the builtin
/// ids, so that every user component takes the slower path. This is for testing.
pub const LOW_COMPONENT_IDS: u32 = if cfg!(bevy_ecs_high_component_ids) {
    FIRST_USER_COMPONENT
} else {
    256
};

/// The first low component id available to components outside of `bevy_ecs`.
///
/// Ids below this value are reserved for the builtin components in this module.
pub const FIRST_USER_COMPONENT: u32 = 16;

/// [`ComponentId`] of the [`Add`](crate::lifecycle::Add) component used in lifecycle observers.
pub const ADD: ComponentId = ComponentId::from_low_index(0);
/// [`ComponentId`] of the [`Insert`](crate::lifecycle::Insert) component used in lifecycle observers.
pub const INSERT: ComponentId = ComponentId::from_low_index(1);
/// [`ComponentId`] of the [`Discard`](crate::lifecycle::Discard) component used in lifecycle observers.
pub const DISCARD: ComponentId = ComponentId::from_low_index(2);
/// [`ComponentId`] of the [`Remove`](crate::lifecycle::Remove) component used in lifecycle observers.
pub const REMOVE: ComponentId = ComponentId::from_low_index(3);
/// [`ComponentId`] of the [`Despawn`](crate::lifecycle::Despawn) component used in lifecycle observers.
pub const DESPAWN: ComponentId = ComponentId::from_low_index(4);
/// [`ComponentId`] of the [`IsResource`](crate::resource::IsResource) component used to mark entities with resources.
pub const IS_RESOURCE: ComponentId = ComponentId::from_low_index(5);
/// [`ComponentId`] of the [`ArchetypeCreated`](crate::archetype::ArchetypeCreated) component used as an observer event key.
pub(crate) const ARCHETYPE_CREATED: ComponentId = ComponentId::from_low_index(6);
/// [`ComponentId`] of the [`IsComponent`](crate::component::IsComponent) component that marks component entities.
pub const IS_COMPONENT: ComponentId = ComponentId::from_low_index(7);
/// [`ComponentId`] of the [`ComponentLayout`](crate::component::ComponentLayout) component stored on component entities.
pub const COMPONENT_LAYOUT: ComponentId = ComponentId::from_low_index(8);
/// [`ComponentId`] of the [`Name`](crate::name::Name) component.
pub const NAME: ComponentId = ComponentId::from_low_index(9);
/// [`ComponentId`] of the [`Wildcard`](crate::component::Wildcard) component, which stands for
/// any relationship or any target in a pair.
pub const WILDCARD: ComponentId = ComponentId::from_low_index(10);
/// [`ComponentId`] of the wildcard pair `(*, *)`, which matches every pair.
///
/// It is the pair `(WILDCARD, WILDCARD.entity())`. Like the other wildcards, it is never stored
/// on an entity.
pub const WILDCARD_PAIR: ComponentId = ComponentId::from_low_index(11);
/// [`ComponentId`] of the [`Any`](crate::component::Any) component, written `_`, which stands for
/// any relationship or any target in a query term that returns at most one result.
pub const ANY: ComponentId = ComponentId::from_low_index(12);
