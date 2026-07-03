use alloc::vec::Vec;

use bevy_ecs::{entity::Entity, prelude::Component, world::FromWorld, world::World};
use bevy_math::{Rect, Vec2};
use bitflags::bitflags;

#[cfg(feature = "bevy_reflect")]
use {
    bevy_ecs::prelude::ReflectComponent,
    bevy_ecs::reflect::ReflectFromWorld,
    bevy_reflect::{std_traits::ReflectDefault, Reflect},
};

#[cfg(all(feature = "serialize", feature = "bevy_reflect"))]
use bevy_reflect::{ReflectDeserialize, ReflectSerialize};

use crate::Window;

/// Marks a [`Window`] as a popup of another window entity, such as a menu, combo-box dropdown,
/// or tooltip.
///
/// A popup is a short-lived window placed relative to its parent window according to its
/// [`PopupPositioner`]. Inserting this component also inserts [`Window`] and [`PopupPositioner`]
/// if they are missing. The parent must be an entity with a [`Window`]; popups may themselves be
/// parents of other popups (for example a submenu).
///
/// Despawning the parent despawns all of its popups, see [`Popups`].
///
/// The popup's parent is only read when the backend window is created; changing it afterwards
/// has no effect.
///
/// For popups, some [`Window`] fields behave differently:
///
/// - [`Window::position`] and [`Window::mode`] are ignored: placement is controlled by
///   [`PopupPositioner`].
/// - [`Window::focused`] controls whether the popup grabs keyboard input. If `false`, the parent
///   window keeps keyboard focus.
/// - [`Window::decorations`] and [`Window::title`] are not shown.
///
/// The compositor or OS may dismiss a popup at any time (for example when the user clicks
/// outside it). This is reported as a [`WindowCloseRequested`](crate::WindowCloseRequested)
/// message.
///
/// ## Platform-specific
///
/// - **Wayland:** Created as an `xdg_popup`. The parent may be a normal window or a
///   layer-shell surface. A popup that grabs keyboard input ([`Window::focused`] is `true`) must be
///   created in response to user input (such as a click), otherwise the compositor dismisses it
///   and creation fails.
/// - **macOS:** A borderless child window. The system does not draw rounded corners; create the
///   popup with [`Window::transparent`] and draw them yourself for a native look.
/// - **Windows:** Supported.
/// - **X11, Web, Android, iOS:** Unsupported. Creating the popup fails, and its entity is despawned.
#[derive(Component, Clone, PartialEq, Eq, Debug)]
#[require(Window, PopupPositioner)]
#[cfg_attr(feature = "bevy_reflect", derive(Reflect))]
#[cfg_attr(
    feature = "bevy_reflect",
    reflect(Component, PartialEq, Debug, FromWorld, Clone)
)]
#[cfg_attr(feature = "serialize", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(
    all(feature = "serialize", feature = "bevy_reflect"),
    reflect(Serialize, Deserialize)
)]
#[relationship(relationship_target = Popups)]
pub struct PopupOf(#[entities] pub Entity);

impl PopupOf {
    /// The parent window entity of this popup.
    #[inline]
    pub fn parent(&self) -> Entity {
        self.0
    }
}

// Reflect deserialization needs `FromWorld` or `Default`. A real `PopupOf` is always created
// with a user-provided entity; this placeholder is only overwritten by the reflected patch.
impl FromWorld for PopupOf {
    #[inline(always)]
    fn from_world(_world: &mut World) -> Self {
        PopupOf(Entity::PLACEHOLDER)
    }
}

/// The popup windows whose parent is this window entity.
///
/// Populated automatically from [`PopupOf`]; do not modify it directly. Despawning this entity
/// despawns all of its popups.
#[derive(Component, Default, Debug, PartialEq, Eq)]
#[relationship_target(relationship = PopupOf, linked_spawn)]
#[cfg_attr(feature = "bevy_reflect", derive(Reflect))]
#[cfg_attr(feature = "bevy_reflect", reflect(Component, FromWorld, Default))]
pub struct Popups(Vec<Entity>);

impl<'a> IntoIterator for &'a Popups {
    type Item = &'a Entity;

    type IntoIter = core::slice::Iter<'a, Entity>;

    #[inline(always)]
    fn into_iter(self) -> Self::IntoIter {
        self.0.iter()
    }
}

impl core::ops::Deref for Popups {
    type Target = [Entity];

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

/// Controls where a popup ([`PopupOf`]) window is placed relative to its parent window.
///
/// The popup is placed against [`anchor_rect`](Self::anchor_rect), a rectangle in the parent's
/// content area. [`anchor`](Self::anchor) picks the point on that rectangle the popup is attached
/// to, and [`gravity`](Self::gravity) picks the direction the popup extends from that point.
/// If the popup would not fit on screen, [`constraint_adjustment`](Self::constraint_adjustment)
/// controls how it may be moved or resized.
///
/// For example, a dropdown below a button uses the button's rectangle as `anchor_rect`, with
/// [`PopupAnchor::BottomLeft`] and [`PopupGravity::BottomRight`]. A context menu at the cursor
/// uses a 1x1 rectangle at the cursor position, with [`PopupAnchor::TopLeft`] and
/// [`PopupGravity::BottomRight`].
///
/// Changing this component after the popup is created repositions it.
///
/// This follows the Wayland
/// [`xdg_positioner`](https://wayland.app/protocols/xdg-shell#xdg_positioner) model.
///
/// ## Platform-specific
///
/// - **Windows, macOS:** Constraint adjustment is emulated by the backend against the work area of
///   the monitor the popup is on.
#[derive(Component, Debug, Clone, Copy, PartialEq)]
#[cfg_attr(
    feature = "bevy_reflect",
    derive(Reflect),
    reflect(Component, Debug, Default, PartialEq, Clone)
)]
#[cfg_attr(feature = "serialize", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(
    all(feature = "serialize", feature = "bevy_reflect"),
    reflect(Serialize, Deserialize)
)]
pub struct PopupPositioner {
    /// The rectangle the popup is positioned against, in logical pixels relative to the top-left
    /// corner of the parent window's content area.
    ///
    /// Its size must be at least 1x1 logical pixel.
    ///
    /// Defaults to a 1x1 rectangle at the parent's origin.
    pub anchor_rect: Rect,
    /// The point on [`anchor_rect`](Self::anchor_rect) the popup is attached to.
    ///
    /// Defaults to [`PopupAnchor::Center`].
    pub anchor: PopupAnchor,
    /// The direction the popup extends away from the anchor point.
    ///
    /// Defaults to [`PopupGravity::Center`].
    pub gravity: PopupGravity,
    /// An offset in logical pixels applied after anchoring.
    ///
    /// Defaults to [`Vec2::ZERO`].
    pub offset: Vec2,
    /// How the popup may be adjusted if it would otherwise be placed (partly) off screen.
    ///
    /// Defaults to [`PopupConstraintAdjustment::empty`].
    pub constraint_adjustment: PopupConstraintAdjustment,
}

impl Default for PopupPositioner {
    fn default() -> Self {
        Self {
            anchor_rect: Rect::new(0.0, 0.0, 1.0, 1.0),
            anchor: PopupAnchor::default(),
            gravity: PopupGravity::default(),
            offset: Vec2::ZERO,
            constraint_adjustment: PopupConstraintAdjustment::empty(),
        }
    }
}

/// The point on [`PopupPositioner::anchor_rect`] a popup is attached to.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(
    feature = "bevy_reflect",
    derive(Reflect),
    reflect(Debug, Default, PartialEq, Hash, Clone)
)]
#[cfg_attr(feature = "serialize", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(
    all(feature = "serialize", feature = "bevy_reflect"),
    reflect(Serialize, Deserialize)
)]
pub enum PopupAnchor {
    /// The center of the rectangle.
    #[default]
    Center,
    /// The middle of the top edge.
    Top,
    /// The middle of the bottom edge.
    Bottom,
    /// The middle of the left edge.
    Left,
    /// The middle of the right edge.
    Right,
    /// The top-left corner.
    TopLeft,
    /// The bottom-left corner.
    BottomLeft,
    /// The top-right corner.
    TopRight,
    /// The bottom-right corner.
    BottomRight,
}

/// The direction a popup extends away from its anchor point.
///
/// For example, [`PopupGravity::BottomRight`] places the popup's top-left corner at the anchor
/// point.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(
    feature = "bevy_reflect",
    derive(Reflect),
    reflect(Debug, Default, PartialEq, Hash, Clone)
)]
#[cfg_attr(feature = "serialize", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(
    all(feature = "serialize", feature = "bevy_reflect"),
    reflect(Serialize, Deserialize)
)]
pub enum PopupGravity {
    /// The popup is centered on the anchor point.
    #[default]
    Center,
    /// The popup extends upwards.
    Top,
    /// The popup extends downwards.
    Bottom,
    /// The popup extends to the left.
    Left,
    /// The popup extends to the right.
    Right,
    /// The popup extends upwards and to the left.
    TopLeft,
    /// The popup extends downwards and to the left.
    BottomLeft,
    /// The popup extends upwards and to the right.
    TopRight,
    /// The popup extends downwards and to the right.
    BottomRight,
}

/// How a popup may be adjusted when its requested placement would put it (partly) off screen.
///
/// Flags can be combined. The backend tries flipping first, then sliding, then resizing.
#[derive(Default, Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(
    feature = "bevy_reflect",
    derive(Reflect),
    reflect(Debug, Default, PartialEq, Hash, Clone)
)]
#[cfg_attr(feature = "serialize", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(
    all(feature = "serialize", feature = "bevy_reflect"),
    reflect(Serialize, Deserialize)
)]
pub struct PopupConstraintAdjustment(u32);

bitflags! {
    impl PopupConstraintAdjustment: u32 {
        /// Move the popup horizontally until it fits.
        const SLIDE_X = 1 << 0;
        /// Move the popup vertically until it fits.
        const SLIDE_Y = 1 << 1;
        /// Mirror the anchor and gravity horizontally if that makes the popup fit.
        const FLIP_X = 1 << 2;
        /// Mirror the anchor and gravity vertically if that makes the popup fit.
        const FLIP_Y = 1 << 3;
        /// Shrink the popup horizontally until it fits.
        const RESIZE_X = 1 << 4;
        /// Shrink the popup vertically until it fits.
        const RESIZE_Y = 1 << 5;
    }
}
