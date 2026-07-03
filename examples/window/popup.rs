//! Opens popup windows, such as context menus, anchored to a parent window.
//!
//! Right-click in the main window to open a popup at the cursor. Right-click inside a popup to
//! open a nested popup. Press Escape to close all popups.
//!
//! Popups are supported on Wayland, Windows and macOS.

use bevy::{
    camera::RenderTarget,
    input::{mouse::MouseButtonInput, ButtonState},
    prelude::*,
    window::{
        PopupAnchor, PopupConstraintAdjustment, PopupGravity, Popups, PrimaryWindow, WindowRef,
    },
};

fn main() {
    App::new()
        .add_plugins(DefaultPlugins)
        .add_systems(Startup, setup)
        .add_systems(Update, (open_popup, close_popups))
        .add_observer(despawn_popup_view)
        .run();
}

/// The camera and text rendered to a popup window, despawned together with the popup.
#[derive(Component)]
struct PopupView {
    camera: Entity,
    text: Entity,
}

fn setup(mut commands: Commands) {
    let camera = commands.spawn(Camera2d).id();
    commands.spawn((
        Text::new("Right-click to open a popup.\nPress Escape to close all popups."),
        Node {
            position_type: PositionType::Absolute,
            top: px(12),
            left: px(12),
            ..default()
        },
        UiTargetCamera(camera),
    ));
}

fn open_popup(
    mut commands: Commands,
    mut mouse_button_input: MessageReader<MouseButtonInput>,
    windows: Query<&Window>,
    popup_parents: Query<&PopupOf>,
) {
    for input in mouse_button_input.read() {
        if input.button != MouseButton::Right || input.state != ButtonState::Pressed {
            continue;
        }
        let Some(cursor) = windows
            .get(input.window)
            .ok()
            .and_then(Window::cursor_position)
        else {
            continue;
        };

        // How many popups deep the new popup is, used to pick its color.
        let depth = popup_parents.iter_ancestors(input.window).count() + 1;

        let popup = commands
            .spawn((
                Window {
                    title: "Popup".to_owned(),
                    resolution: (220, 140).into(),
                    // Grab keyboard input, so Escape reaches the app while the popup is open.
                    focused: true,
                    ..default()
                },
                PopupOf(input.window),
                PopupPositioner {
                    // Attach the popup's top-left corner to the cursor.
                    anchor_rect: Rect::from_corners(cursor, cursor + Vec2::ONE),
                    anchor: PopupAnchor::TopLeft,
                    gravity: PopupGravity::BottomRight,
                    // Flip to the other side of the cursor, or slide, if it doesn't fit on screen.
                    constraint_adjustment: PopupConstraintAdjustment::FLIP_X
                        | PopupConstraintAdjustment::FLIP_Y
                        | PopupConstraintAdjustment::SLIDE_X
                        | PopupConstraintAdjustment::SLIDE_Y,
                    ..default()
                },
            ))
            .id();

        let camera = commands
            .spawn((
                Camera2d,
                Camera {
                    clear_color: ClearColorConfig::Custom(Color::hsl(
                        depth as f32 * 60.0,
                        0.5,
                        0.3,
                    )),
                    ..default()
                },
                RenderTarget::Window(WindowRef::Entity(popup)),
            ))
            .id();

        let text = commands
            .spawn((
                Text::new(format!("Popup level {depth}\nRight-click to nest")),
                Node {
                    position_type: PositionType::Absolute,
                    top: px(12),
                    left: px(12),
                    ..default()
                },
                UiTargetCamera(camera),
            ))
            .id();

        commands.entity(popup).insert(PopupView { camera, text });
    }
}

fn close_popups(
    mut commands: Commands,
    keyboard: Res<ButtonInput<KeyCode>>,
    primary_popups: Query<&Popups, With<PrimaryWindow>>,
) {
    if !keyboard.just_pressed(KeyCode::Escape) {
        return;
    }
    // Despawning a popup also despawns its nested popups.
    for popup in primary_popups.iter().flatten() {
        commands.entity(*popup).despawn();
    }
}

/// Despawns a popup's camera and text when the popup is closed, whether by the app or by the
/// system (for example when clicking outside the popup).
fn despawn_popup_view(
    remove: On<Remove<PopupView>>,
    views: Query<&PopupView>,
    mut commands: Commands,
) {
    if let Ok(view) = views.get(remove.entity) {
        commands.entity(view.camera).try_despawn();
        commands.entity(view.text).try_despawn();
    }
}
