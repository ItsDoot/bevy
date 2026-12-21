//! Collections keyed by [`ComponentId`].
//!
//! Every collection here has two tiers. Ids in the low range (see [`LOW_COMPONENT_IDS`])
//! are stored densely and looked up by array index. All other ids are stored in full,
//! in a hash map or a sorted slice. Ids are never rebuilt from an array index unless that
//! index is known to be low.

use crate::component::{ComponentId, LOW_COMPONENT_IDS};
use alloc::{boxed::Box, vec::Vec};
use bevy_platform::collections::HashMap;
use nonmax::NonMaxU32;

/// A map from [`ComponentId`] to `V`.
///
/// Low ids are stored in a `Vec<Option<V>>`, other ids in a [`HashMap`].
#[derive(Debug)]
pub struct ComponentMap<V> {
    low: Vec<Option<V>>,
    high: HashMap<ComponentId, V>,
    len: usize,
}

impl<V> Default for ComponentMap<V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<V> ComponentMap<V> {
    /// Creates an empty map.
    #[inline]
    pub fn new() -> Self {
        Self {
            low: Vec::new(),
            high: HashMap::default(),
            len: 0,
        }
    }

    /// Returns the number of entries in the map.
    #[inline]
    pub fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` if the map has no entries.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Returns `true` if the map has a value for `id`.
    #[inline]
    pub fn contains(&self, id: ComponentId) -> bool {
        self.get(id).is_some()
    }

    /// Returns a reference to the value for `id`.
    #[inline]
    pub fn get(&self, id: ComponentId) -> Option<&V> {
        match id.low_index() {
            Some(index) => self.low.get(index).and_then(Option::as_ref),
            None => self.high.get(&id),
        }
    }

    /// Returns a mutable reference to the value for `id`.
    #[inline]
    pub fn get_mut(&mut self, id: ComponentId) -> Option<&mut V> {
        match id.low_index() {
            Some(index) => self.low.get_mut(index).and_then(Option::as_mut),
            None => self.high.get_mut(&id),
        }
    }

    /// Inserts `value` for `id`, returning the previous value.
    #[inline]
    pub fn insert(&mut self, id: ComponentId, value: V) -> Option<V> {
        let previous = match id.low_index() {
            Some(index) => {
                if index >= self.low.len() {
                    self.low.resize_with(index + 1, || None);
                }
                self.low[index].replace(value)
            }
            None => self.high.insert(id, value),
        };
        if previous.is_none() {
            self.len += 1;
        }
        previous
    }

    /// Returns a mutable reference to the value for `id`, inserting one computed from `func`
    /// if not already present.
    #[inline]
    pub fn get_or_insert_with(&mut self, id: ComponentId, func: impl FnOnce() -> V) -> &mut V {
        if !self.contains(id) {
            self.insert(id, func());
        }
        // The value was present or was just inserted.
        self.get_mut(id).unwrap()
    }

    /// Removes and returns the value for `id`.
    #[inline]
    pub fn remove(&mut self, id: ComponentId) -> Option<V> {
        let removed = match id.low_index() {
            Some(index) => self.low.get_mut(index).and_then(Option::take),
            None => self.high.remove(&id),
        };
        if removed.is_some() {
            self.len -= 1;
        }
        removed
    }

    /// Removes every entry.
    pub fn clear(&mut self) {
        self.low.clear();
        self.high.clear();
        self.len = 0;
    }

    /// Iterates over all entries: low ids in ascending order, then high ids in arbitrary order.
    pub fn iter(&self) -> impl Iterator<Item = (ComponentId, &V)> + '_ {
        self.low
            .iter()
            .enumerate()
            .filter_map(|(index, value)| {
                value
                    .as_ref()
                    .map(|value| (ComponentId::from_low_index(index), value))
            })
            .chain(self.high.iter().map(|(&id, value)| (id, value)))
    }

    /// Iterates mutably over all values, in the same order as [`Self::iter`].
    pub fn values_mut(&mut self) -> impl Iterator<Item = &mut V> + '_ {
        self.low
            .iter_mut()
            .filter_map(Option::as_mut)
            .chain(self.high.values_mut())
    }
}

/// An immutable map from [`ComponentId`] to a dense index.
///
/// Low ids are stored in a boxed slice indexed by [`ComponentId::low_index`], other ids in
/// a slice sorted by id and searched by binary search.
#[derive(Debug)]
struct ImmutableComponentIndex {
    low: Box<[Option<NonMaxU32>]>,
    high: Box<[(ComponentId, NonMaxU32)]>,
}

impl ImmutableComponentIndex {
    fn new(ids: &[ComponentId]) -> Self {
        let low_len = ids
            .iter()
            .filter_map(|id| id.low_index())
            .max()
            .map_or(0, |max| max + 1);
        let mut low = alloc::vec![None; low_len].into_boxed_slice();
        let mut high = Vec::new();
        for (dense, &id) in ids.iter().enumerate() {
            let dense = NonMaxU32::new(dense as u32).unwrap();
            match id.low_index() {
                Some(index) => low[index] = Some(dense),
                None => high.push((id, dense)),
            }
        }
        high.sort_unstable_by_key(|&(id, _)| id);
        Self {
            low,
            high: high.into_boxed_slice(),
        }
    }

    #[inline]
    fn get(&self, id: ComponentId) -> Option<usize> {
        let dense = match id.low_index() {
            Some(index) => *self.low.get(index)?,
            None => {
                let position = self.high.binary_search_by_key(&id, |&(id, _)| id).ok()?;
                // SAFETY: `binary_search` returned an in-bounds position.
                Some(unsafe { self.high.get_unchecked(position) }.1)
            }
        };
        dense.map(|dense| dense.get() as usize)
    }
}

/// A map from [`ComponentId`] to `V` that stores its values densely.
///
/// This replaces `SparseSet<ComponentId, V>`: values and keys live in dense vectors,
/// and a [`ComponentMap`] maps each key to its dense index.
#[derive(Debug)]
pub struct DenseComponentMap<V> {
    dense: Vec<V>,
    indices: Vec<ComponentId>,
    sparse: ComponentMap<NonMaxU32>,
}

impl<V> Default for DenseComponentMap<V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<V> DenseComponentMap<V> {
    /// Creates an empty map.
    pub fn new() -> Self {
        Self {
            dense: Vec::new(),
            indices: Vec::new(),
            sparse: ComponentMap::new(),
        }
    }

    /// Creates an empty map with room for `capacity` values.
    pub fn with_capacity(capacity: usize) -> Self {
        Self {
            dense: Vec::with_capacity(capacity),
            indices: Vec::with_capacity(capacity),
            sparse: ComponentMap::new(),
        }
    }

    /// Returns the number of values in the map.
    #[inline]
    pub fn len(&self) -> usize {
        self.dense.len()
    }

    /// Returns `true` if the map has no values.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.dense.is_empty()
    }

    /// Returns `true` if the map has a value for `id`.
    #[inline]
    pub fn contains(&self, id: ComponentId) -> bool {
        self.sparse.contains(id)
    }

    /// Returns a reference to the value for `id`.
    #[inline]
    pub fn get(&self, id: ComponentId) -> Option<&V> {
        self.sparse.get(id).map(|&dense_index| {
            // SAFETY: every dense index stored in `sparse` is in bounds.
            unsafe { self.dense.get_unchecked(dense_index.get() as usize) }
        })
    }

    /// Returns a mutable reference to the value for `id`.
    #[inline]
    pub fn get_mut(&mut self, id: ComponentId) -> Option<&mut V> {
        let dense = &mut self.dense;
        self.sparse.get(id).map(move |&dense_index| {
            // SAFETY: every dense index stored in `sparse` is in bounds.
            unsafe { dense.get_unchecked_mut(dense_index.get() as usize) }
        })
    }

    /// Inserts `value` for `id`, overwriting any previous value.
    pub fn insert(&mut self, id: ComponentId, value: V) {
        match self.sparse.get(id) {
            Some(&dense_index) => {
                // SAFETY: every dense index stored in `sparse` is in bounds.
                *unsafe { self.dense.get_unchecked_mut(dense_index.get() as usize) } = value;
            }
            None => self.push(id, value),
        }
    }

    fn push(&mut self, id: ComponentId, value: V) {
        let dense_index = NonMaxU32::new(self.dense.len() as u32).unwrap();
        self.sparse.insert(id, dense_index);
        self.indices.push(id);
        self.dense.push(value);
    }

    /// Returns a mutable reference to the value for `id`, inserting one computed from `func`
    /// if not already present.
    pub fn get_or_insert_with(&mut self, id: ComponentId, func: impl FnOnce() -> V) -> &mut V {
        let dense_index = match self.sparse.get(id) {
            Some(&dense_index) => dense_index.get() as usize,
            None => {
                let dense_index = self.dense.len();
                self.push(id, func());
                dense_index
            }
        };
        // SAFETY: `dense_index` was either stored in `sparse` or just pushed.
        unsafe { self.dense.get_unchecked_mut(dense_index) }
    }

    /// Removes and returns the value for `id`, moving the last value into its place.
    pub fn remove(&mut self, id: ComponentId) -> Option<V> {
        let dense_index = self.sparse.remove(id)?.get() as usize;
        let value = self.dense.swap_remove(dense_index);
        self.indices.swap_remove(dense_index);
        if let Some(&moved) = self.indices.get(dense_index) {
            // The dense index of `moved` was the last one, so it is larger than `dense_index`.
            self.sparse
                .insert(moved, NonMaxU32::new(dense_index as u32).unwrap());
        }
        Some(value)
    }

    /// Removes every value.
    pub fn clear(&mut self) {
        self.dense.clear();
        self.indices.clear();
        self.sparse.clear();
    }

    /// Returns the keys, in dense order.
    #[inline]
    pub fn indices(&self) -> &[ComponentId] {
        &self.indices
    }

    /// Iterates mutably over the values, in dense order.
    #[inline]
    pub fn values_mut(&mut self) -> impl Iterator<Item = &mut V> {
        self.dense.iter_mut()
    }

    /// Iterates over `(key, value)` pairs, in dense order.
    #[inline]
    pub fn iter(&self) -> impl Iterator<Item = (ComponentId, &V)> {
        self.indices.iter().copied().zip(self.dense.iter())
    }

    /// Iterates over `(key, value)` pairs with mutable values, in dense order.
    #[inline]
    pub fn iter_mut(&mut self) -> impl Iterator<Item = (ComponentId, &mut V)> {
        self.indices.iter().copied().zip(self.dense.iter_mut())
    }

    /// Converts this map into its immutable variant.
    pub(crate) fn into_immutable(self) -> ImmutableDenseComponentMap<V> {
        ImmutableDenseComponentMap {
            sparse: ImmutableComponentIndex::new(&self.indices),
            dense: self.dense.into_boxed_slice(),
            indices: self.indices.into_boxed_slice(),
        }
    }
}

/// The immutable variant of [`DenseComponentMap`], used for table columns and archetype
/// components.
///
/// Lookups for low ids are one array index. Lookups for other ids are a binary search over
/// the high ids in this map.
#[derive(Debug)]
pub(crate) struct ImmutableDenseComponentMap<V> {
    dense: Box<[V]>,
    indices: Box<[ComponentId]>,
    sparse: ImmutableComponentIndex,
}

impl<V> ImmutableDenseComponentMap<V> {
    /// Returns the number of values in the map.
    #[inline]
    pub fn len(&self) -> usize {
        self.dense.len()
    }

    /// Returns `true` if the map has a value for `id`.
    #[inline]
    pub fn contains(&self, id: ComponentId) -> bool {
        self.sparse.get(id).is_some()
    }

    /// Returns a reference to the value for `id`.
    #[inline]
    pub fn get(&self, id: ComponentId) -> Option<&V> {
        self.sparse.get(id).map(|dense_index| {
            // SAFETY: every dense index stored in `sparse` is in bounds.
            unsafe { self.dense.get_unchecked(dense_index) }
        })
    }

    /// Returns a mutable reference to the value for `id`.
    #[inline]
    pub fn get_mut(&mut self, id: ComponentId) -> Option<&mut V> {
        self.sparse.get(id).map(|dense_index| {
            // SAFETY: every dense index stored in `sparse` is in bounds.
            unsafe { self.dense.get_unchecked_mut(dense_index) }
        })
    }

    /// Returns the keys, in dense order.
    #[inline]
    pub fn indices(&self) -> &[ComponentId] {
        &self.indices
    }

    /// Returns the value at `index` in dense order.
    #[inline]
    pub fn get_dense(&self, index: usize) -> Option<&V> {
        self.dense.get(index)
    }

    /// Iterates over the values, in dense order.
    #[inline]
    pub fn values(&self) -> impl Iterator<Item = &V> {
        self.dense.iter()
    }

    /// Iterates mutably over the values, in dense order.
    #[inline]
    pub fn values_mut(&mut self) -> impl Iterator<Item = &mut V> {
        self.dense.iter_mut()
    }

    /// Iterates over `(key, value)` pairs, in dense order.
    #[inline]
    pub fn iter(&self) -> impl Iterator<Item = (ComponentId, &V)> {
        self.indices.iter().copied().zip(self.dense.iter())
    }

    /// Returns the keys and the mutable values, both in dense order.
    #[inline]
    pub fn indices_and_values_mut(&mut self) -> (&[ComponentId], &mut [V]) {
        (&self.indices, &mut self.dense)
    }
}

const _: () = assert!(LOW_COMPONENT_IDS.is_power_of_two());

#[cfg(test)]
mod tests {
    use super::*;
    use crate::entity::{Entity, EntityGeneration, EntityIndex};

    fn low(index: usize) -> ComponentId {
        ComponentId::from_low_index(index)
    }

    fn high(index: u32, generation: u32) -> ComponentId {
        ComponentId::from_entity_unchecked(Entity::from_index_and_generation(
            EntityIndex::from_raw_u32(LOW_COMPONENT_IDS + index).unwrap(),
            EntityGeneration::FIRST.after_versions(generation),
        ))
    }

    #[test]
    fn low_index_requires_first_generation() {
        assert_eq!(low(3).low_index(), Some(3));
        assert_eq!(high(0, 0).low_index(), None);
        let low_index_later_generation =
            ComponentId::from_entity_unchecked(Entity::from_index_and_generation(
                EntityIndex::from_raw_u32(3).unwrap(),
                EntityGeneration::FIRST.after_versions(1),
            ));
        assert_eq!(low_index_later_generation.low_index(), None);
        assert!(low(LOW_COMPONENT_IDS as usize - 1) < high(0, 0));
        assert!(high(5, 0) < high(0, 1));
    }

    #[test]
    fn component_map_both_tiers() {
        let mut map = ComponentMap::new();
        assert_eq!(map.insert(low(1), "a"), None);
        assert_eq!(map.insert(high(7, 0), "b"), None);
        assert_eq!(map.insert(high(7, 1), "c"), None);
        assert_eq!(map.insert(low(1), "d"), Some("a"));
        assert_eq!(map.len(), 3);

        assert_eq!(map.get(low(1)), Some(&"d"));
        assert_eq!(map.get(high(7, 0)), Some(&"b"));
        assert_eq!(map.get(high(7, 1)), Some(&"c"));
        assert_eq!(map.get(high(7, 2)), None);
        assert_eq!(map.get(low(0)), None);

        assert_eq!(map.remove(high(7, 0)), Some("b"));
        assert_eq!(map.remove(high(7, 0)), None);
        assert_eq!(map.len(), 2);

        let mut entries: Vec<_> = map.iter().map(|(id, &v)| (id, v)).collect();
        entries.sort();
        assert_eq!(entries, [(low(1), "d"), (high(7, 1), "c")]);
    }

    #[test]
    fn dense_component_map_and_immutable_lookup() {
        let ids = [low(4), high(2, 0), low(0), high(1, 3)];
        let mut map = DenseComponentMap::with_capacity(ids.len());
        for (value, &id) in ids.iter().enumerate() {
            map.insert(id, value);
        }
        map.insert(low(0), 20);
        *map.get_or_insert_with(high(9, 0), || 30) += 1;
        assert_eq!(map.len(), 5);

        // Removing moves the last value into the hole.
        map.insert(low(7), 40);
        assert_eq!(map.remove(low(4)), Some(0));
        assert_eq!(map.remove(low(4)), None);
        assert_eq!(map.get(low(7)), Some(&40));
        assert_eq!(map.indices()[0], low(7));
        assert_eq!(map.remove(low(7)), Some(40));
        map.insert(low(4), 0);
        assert_eq!(map.get(low(0)), Some(&20));
        assert_eq!(map.get(high(9, 0)), Some(&31));

        let immutable = map.into_immutable();
        assert_eq!(immutable.len(), 5);
        assert_eq!(immutable.get(low(4)), Some(&0));
        assert_eq!(immutable.get(high(2, 0)), Some(&1));
        assert_eq!(immutable.get(low(0)), Some(&20));
        assert_eq!(immutable.get(high(1, 3)), Some(&3));
        assert_eq!(immutable.get(high(9, 0)), Some(&31));
        assert!(!immutable.contains(high(1, 0)));
        assert!(!immutable.contains(low(1)));
        assert_eq!(immutable.indices()[1], high(2, 0));
        assert_eq!(immutable.indices()[0], high(9, 0));
    }
}
