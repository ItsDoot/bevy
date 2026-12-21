//! Delete locks report components that are unregistered while queries use them.
//!
//! Unregistering a component that a query uses is sound: component ids are never reused, the
//! archetypes that contained the component stay empty, and every lookup by id that a query makes
//! fails cleanly for an unregistered id. The query then finds nothing for that component. Since
//! that is almost always a bug, debug builds lock the components a query accesses and log a
//! warning when one of them is unregistered. Release builds skip the bookkeeping.

#[cfg(debug_assertions)]
use {
    crate::component::ComponentId,
    alloc::{boxed::Box, vec::Vec},
    bevy_platform::{
        collections::HashMap,
        sync::{Arc, Mutex, PoisonError},
    },
};

use crate::{component::Components, query::FilteredAccess};

/// The number of delete locks on each locked component of a [`Components`].
#[cfg(debug_assertions)]
#[derive(Debug, Default)]
pub(crate) struct DeleteLocks(Mutex<HashMap<ComponentId, u32>>);

#[cfg(debug_assertions)]
impl DeleteLocks {
    /// Returns `true` if something holds a delete lock on `id`.
    pub(crate) fn is_locked(&self, id: ComponentId) -> bool {
        self.0
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .contains_key(&id)
    }
}

/// Holds delete locks on components for as long as it lives, in debug builds.
///
/// A [`QueryState`](crate::query::QueryState) holds a lock on each component it accesses by id,
/// so that unregistering one of them logs a warning instead of leaving the query silently empty. In
/// release builds this is empty and locks nothing.
#[derive(Debug, Default)]
pub(crate) struct DeleteLock(
    #[cfg(debug_assertions)] Option<(Arc<DeleteLocks>, Box<[ComponentId]>)>,
);

impl DeleteLock {
    /// Locks the registered components that `access` reads or writes.
    #[cfg(debug_assertions)]
    pub(crate) fn new(components: &Components, access: &FilteredAccess) -> Self {
        let access = access.access();
        let mut ids: Vec<ComponentId> = [access.reads(), access.writes()]
            .into_iter()
            .filter_map(|set| set.as_finite_set())
            .flat_map(|set| set.iter())
            .filter(|&id| components.get_info(id).is_some())
            .collect();
        if ids.is_empty() {
            return Self(None);
        }
        ids.sort_unstable();
        ids.dedup();
        let locks = Arc::clone(&components.delete_locks);
        {
            let mut counts = locks.0.lock().unwrap_or_else(PoisonError::into_inner);
            for &id in &ids {
                *counts.entry(id).or_default() += 1;
            }
        }
        Self(Some((locks, ids.into_boxed_slice())))
    }

    /// Locks nothing: release builds do not track delete locks.
    #[cfg(not(debug_assertions))]
    #[inline]
    pub(crate) fn new(_components: &Components, _access: &FilteredAccess) -> Self {
        Self()
    }
}

#[cfg(debug_assertions)]
impl Drop for DeleteLock {
    fn drop(&mut self) {
        let Some((locks, ids)) = &self.0 else {
            return;
        };
        let mut counts = locks.0.lock().unwrap_or_else(PoisonError::into_inner);
        for id in ids {
            if let Some(count) = counts.get_mut(id) {
                *count -= 1;
                if *count == 0 {
                    counts.remove(id);
                }
            }
        }
    }
}
