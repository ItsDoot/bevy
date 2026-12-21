//! Delete locks keep components from being unregistered while queries use them.

use alloc::{boxed::Box, vec::Vec};
use bevy_platform::sync::atomic::{AtomicBool, Ordering};
use bevy_platform::{
    collections::{HashMap, HashSet},
    sync::{Arc, Mutex, MutexGuard, PoisonError},
};

use crate::{
    component::{ComponentId, ComponentKind, Components},
    query::FilteredAccess,
};

/// The delete locks of a [`Components`].
#[derive(Debug, Default)]
pub(crate) struct DeleteLocks {
    state: Mutex<DeleteLockState>,
    /// Whether `pending_free` may be non-empty, so that checking it needs no lock.
    any_pending_free: AtomicBool,
}

#[derive(Debug, Default)]
struct DeleteLockState {
    /// The number of delete locks on each locked component.
    counts: HashMap<ComponentId, u32>,
    /// Components that were unregistered while locked. Their storage is freed once the last
    /// lock is released.
    tombstones: HashSet<ComponentId>,
    /// Tombstones whose last lock was released, for [`World::flush`](crate::world::World::flush)
    /// to free.
    pending_free: Vec<ComponentId>,
}

impl DeleteLocks {
    fn state(&self) -> MutexGuard<'_, DeleteLockState> {
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Returns `true` if something holds a delete lock on `id`.
    pub(crate) fn is_locked(&self, id: ComponentId) -> bool {
        self.state().counts.contains_key(&id)
    }

    /// If something holds a delete lock on `id`, records `id` as a tombstone, to be freed when
    /// the last lock is released, and returns `true`.
    pub(crate) fn tombstone_if_locked(&self, id: ComponentId) -> bool {
        let mut state = self.state();
        if state.counts.contains_key(&id) {
            state.tombstones.insert(id);
            true
        } else {
            false
        }
    }

    /// Takes the tombstones that are no longer locked.
    pub(crate) fn take_pending_free(&self) -> Vec<ComponentId> {
        if !self.any_pending_free.load(Ordering::Acquire) {
            return Vec::new();
        }
        let mut state = self.state();
        self.any_pending_free.store(false, Ordering::Release);
        core::mem::take(&mut state.pending_free)
    }
}

/// Holds delete locks on components for as long as it lives.
///
/// A query that accesses a component can rely on its storage only while the component stays
/// registered, so a [`QueryState`](crate::query::QueryState) holds a lock on each component it
/// accesses by id. Only components without a Rust type can be unregistered, so only those are
/// locked.
#[derive(Debug, Default)]
pub(crate) struct DeleteLock(Option<(Arc<DeleteLocks>, Box<[ComponentId]>)>);

impl DeleteLock {
    /// Locks the components without a Rust type that `access` reads or writes by id.
    ///
    /// Access to a pair is recorded on its wildcard `(R, *)`, which is locked that way. The pairs
    /// that `access` names exactly in a `With` filter are locked too, so that a target despawned
    /// while the query lives leaves them as tombstones rather than freeing them.
    pub(crate) fn new(components: &Components, filtered_access: &FilteredAccess) -> Self {
        let access = filtered_access.access();
        let accessed = [access.reads(), access.writes()]
            .into_iter()
            .filter_map(|set| set.as_finite_set())
            .flat_map(|set| set.iter())
            .filter(|&id| {
                components
                    .get_info(id)
                    .is_some_and(|info| info.type_id().is_none())
            });
        let named_pairs = filtered_access
            .filter_sets()
            .iter()
            .flat_map(|filters| filters.with.iter())
            .filter(|&id| {
                components
                    .get_info(id)
                    .is_some_and(|info| matches!(info.kind(), ComponentKind::Pair { .. }))
            });
        let mut ids: Vec<ComponentId> = accessed.chain(named_pairs).collect();
        if ids.is_empty() {
            return Self(None);
        }
        ids.sort_unstable();
        ids.dedup();
        let locks = Arc::clone(&components.delete_locks);
        {
            let mut state = locks.state();
            for &id in &ids {
                *state.counts.entry(id).or_default() += 1;
            }
        }
        Self(Some((locks, ids.into_boxed_slice())))
    }
}

impl Drop for DeleteLock {
    fn drop(&mut self) {
        let Some((locks, ids)) = &self.0 else {
            return;
        };
        let mut state = locks.state();
        for id in ids {
            if let Some(count) = state.counts.get_mut(id) {
                *count -= 1;
                if *count == 0 {
                    state.counts.remove(id);
                    if state.tombstones.remove(id) {
                        state.pending_free.push(*id);
                        locks.any_pending_free.store(true, Ordering::Release);
                    }
                }
            }
        }
    }
}
