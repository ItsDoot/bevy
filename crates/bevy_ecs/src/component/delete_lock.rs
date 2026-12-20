//! Delete locks keep components from being unregistered while queries use them.

use alloc::{boxed::Box, vec::Vec};
use bevy_platform::{
    collections::HashMap,
    sync::{Arc, Mutex, PoisonError},
};

use crate::{
    component::{ComponentId, Components},
    query::FilteredAccess,
};

/// The number of delete locks on each locked component of a [`Components`].
#[derive(Debug, Default)]
pub(crate) struct DeleteLocks(Mutex<HashMap<ComponentId, u32>>);

impl DeleteLocks {
    /// Returns `true` if something holds a delete lock on `id`.
    pub(crate) fn is_locked(&self, id: ComponentId) -> bool {
        self.0
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .contains_key(&id)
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
    pub(crate) fn new(components: &Components, access: &FilteredAccess) -> Self {
        let access = access.access();
        let mut ids: Vec<ComponentId> = [access.reads(), access.writes()]
            .into_iter()
            .filter_map(|set| set.as_finite_set())
            .flat_map(|set| set.iter())
            .filter(|&id| {
                components
                    .get_info(id)
                    .is_some_and(|info| info.type_id().is_none())
            })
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
}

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
