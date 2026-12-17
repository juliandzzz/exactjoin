mod dense_bound;
use super::cardinality::CardinalityOracle;
use super::model::{
    exact_result_fields, validate_plan, JoinTree, Mask, PreparedCase, SearchDeadline,
};
pub(crate) use crate::search_modes::SupportStateMode;
pub(crate) use dense_bound::greedy_witness;
use num_bigint::BigUint;
use num_traits::Zero;
use serde_json::{json, Value};
use std::borrow::Borrow;
use std::cmp::Ordering;
use std::collections::{BinaryHeap, HashMap};
use std::time::{Duration, Instant};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum HeapOrder {
    CostFirst,
    CostFirstDescSize,
    SizeFirst,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct HeapEntry {
    cost: BigUint,
    size: u32,
    support: Mask,
    sequence: u64,
    version: u64,
    order: HeapOrder,
}

impl Ord for HeapEntry {
    fn cmp(&self, other: &Self) -> Ordering {
        let primary = match self.order {
            HeapOrder::CostFirst => other
                .cost
                .cmp(&self.cost)
                .then_with(|| other.size.cmp(&self.size)),
            HeapOrder::CostFirstDescSize => other
                .cost
                .cmp(&self.cost)
                .then_with(|| self.size.cmp(&other.size)),
            HeapOrder::SizeFirst => other
                .size
                .cmp(&self.size)
                .then_with(|| other.cost.cmp(&self.cost)),
        };
        primary
            .then_with(|| other.support.cmp(&self.support))
            .then_with(|| other.sequence.cmp(&self.sequence))
            .then_with(|| other.version.cmp(&self.version))
    }
}

impl PartialOrd for HeapEntry {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

#[derive(Default)]
struct BestFirstStats {
    supports_settled: u64,
    legal_pairs_generated: u64,
    candidate_relaxations: u64,
    scan_partner_checks: u64,
    disjointness_checks: u64,
    disjointness_rejections: u64,
    crossing_checks: u64,
    crossing_rejections: u64,
    heap_pushes: u64,
    heap_pops: u64,
    stale_heap_pops: u64,
    successful_value_improvements: u64,
    equal_cost_relaxations: u64,
    worse_relaxations: u64,
    relaxations_to_settled_supports: u64,
    numeric_additions: u64,
    exact_integer_comparisons: u64,
    support_map_lookups: u64,
    support_map_lookups_avoided: u64,
    support_map_updates: u64,
    dense_mask_index_accesses: u64,
    dense_state_record_accesses: u64,
    state_insertions: u64,
    state_updates: u64,
    reconstruction_map_lookups: u64,
    reconstruction_map_lookups_avoided: u64,
    cardinality_evaluations: u64,
    bucket_pushes: u64,
    bucket_pops: u64,
    bucket_sort_operations: u64,
    bucket_sort_items: u64,
    partner_discovery_ns: u128,
    candidate_relaxation_ns: u128,
    scheduling_ns: u128,
    support_state_update_ns: u128,
    support_state_initialization_ns: u128,
    support_state_index_bytes: usize,
    support_state_record_bytes: usize,
    support_state_live_records: usize,
    maximum_tentative_supports: usize,
}

const MAX_DENSE_RELATIONS: usize = 20;
const DENSE_INDEX_BUDGET_BYTES: usize = (1 << MAX_DENSE_RELATIONS) * std::mem::size_of::<u32>();
const ESTIMATED_HASHMAP_STATE_BYTES: usize = 64;
const MAX_DENSE_INDEX_OVER_ESTIMATE_BYTES: usize = 64 * 1024;
const NO_DENSE_STATE: u32 = u32::MAX;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct DenseIndexDimensions {
    slots: usize,
    bytes: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum DenseFallbackReason {
    UnsupportedRelationCount,
    MissingSupportEstimate,
    InvalidSupportEstimate,
    IndexBudgetExceeded,
    SparseSupportEstimate,
    AllocationFailed,
}

impl DenseFallbackReason {
    fn name(self) -> &'static str {
        match self {
            Self::UnsupportedRelationCount => "unsupported_relation_count",
            Self::MissingSupportEstimate => "missing_support_estimate",
            Self::InvalidSupportEstimate => "invalid_support_estimate",
            Self::IndexBudgetExceeded => "index_budget_exceeded",
            Self::SparseSupportEstimate => "sparse_support_estimate",
            Self::AllocationFailed => "allocation_failed",
        }
    }
}

fn dense_index_dimensions(
    relation_count: usize,
    expected_support_count: Option<usize>,
) -> Result<DenseIndexDimensions, DenseFallbackReason> {
    if relation_count == 0 || relation_count >= usize::BITS as usize {
        return Err(DenseFallbackReason::UnsupportedRelationCount);
    }
    let expected_support_count =
        expected_support_count.ok_or(DenseFallbackReason::MissingSupportEstimate)?;
    if expected_support_count < relation_count {
        return Err(DenseFallbackReason::InvalidSupportEstimate);
    }
    let shift =
        u32::try_from(relation_count).map_err(|_| DenseFallbackReason::UnsupportedRelationCount)?;
    if relation_count > MAX_DENSE_RELATIONS {
        return Err(DenseFallbackReason::IndexBudgetExceeded);
    }
    let slots = 1usize << shift;
    let bytes = slots * std::mem::size_of::<u32>();
    let estimated_hashmap_bytes = expected_support_count
        .checked_mul(ESTIMATED_HASHMAP_STATE_BYTES)
        .ok_or(DenseFallbackReason::InvalidSupportEstimate)?;
    let sparse_limit_bytes =
        estimated_hashmap_bytes.saturating_add(MAX_DENSE_INDEX_OVER_ESTIMATE_BYTES);
    if bytes > sparse_limit_bytes {
        return Err(DenseFallbackReason::SparseSupportEstimate);
    }
    Ok(DenseIndexDimensions { slots, bytes })
}

#[derive(Clone, Debug)]
struct DenseSupportState {
    tentative: Option<BigUint>,
    settled: Option<BigUint>,
    version: u64,
    split: Option<(Mask, Mask)>,
}

#[derive(Default)]
struct HashMapSupportStates {
    tentative: HashMap<Mask, BigUint>,
    versions: HashMap<Mask, u64>,
    settled: HashMap<Mask, BigUint>,
    splits: HashMap<Mask, (Mask, Mask)>,
}

impl HashMapSupportStates {
    fn with_capacity(relation_count: usize) -> Self {
        Self {
            tentative: HashMap::with_capacity(relation_count * 4),
            versions: HashMap::with_capacity(relation_count * 4),
            settled: HashMap::with_capacity(relation_count * 4),
            splits: HashMap::with_capacity(relation_count * 4),
        }
    }

    fn retained_record_bytes(&self) -> usize {
        self.tentative.capacity() * std::mem::size_of::<(Mask, BigUint)>()
            + self.versions.capacity() * std::mem::size_of::<(Mask, u64)>()
            + self.settled.capacity() * std::mem::size_of::<(Mask, BigUint)>()
            + self.splits.capacity() * std::mem::size_of::<(Mask, (Mask, Mask))>()
    }
}

struct DenseSupportStates {
    mask_to_state_id: Vec<u32>,
    states: Vec<DenseSupportState>,
    settled_count: usize,
}

impl DenseSupportStates {
    fn try_new(dimensions: DenseIndexDimensions) -> Result<Self, DenseFallbackReason> {
        let mut mask_to_state_id = Vec::new();
        mask_to_state_id
            .try_reserve_exact(dimensions.slots)
            .map_err(|_| DenseFallbackReason::AllocationFailed)?;
        let allocated_bytes = mask_to_state_id
            .capacity()
            .checked_mul(std::mem::size_of::<u32>())
            .ok_or(DenseFallbackReason::IndexBudgetExceeded)?;
        if allocated_bytes < dimensions.bytes || allocated_bytes > DENSE_INDEX_BUDGET_BYTES {
            return Err(DenseFallbackReason::IndexBudgetExceeded);
        }
        mask_to_state_id.resize(dimensions.slots, NO_DENSE_STATE);
        Ok(Self {
            mask_to_state_id,
            states: Vec::new(),
            settled_count: 0,
        })
    }

    fn slot(&self, support: Mask) -> Result<usize, String> {
        let slot = usize::try_from(support)
            .map_err(|_| format!("support mask {support} does not fit dense index"))?;
        if slot >= self.mask_to_state_id.len() {
            return Err(format!("support mask {support} is outside dense index"));
        }
        Ok(slot)
    }

    fn state_id(&self, support: Mask) -> Result<Option<usize>, String> {
        let slot = self.slot(support)?;
        let raw_id = self.mask_to_state_id[slot];
        if raw_id == NO_DENSE_STATE {
            Ok(None)
        } else {
            usize::try_from(raw_id)
                .map(Some)
                .map_err(|_| format!("dense state ID {raw_id} does not fit usize"))
        }
    }

    fn insert(&mut self, support: Mask, state: DenseSupportState) -> Result<usize, String> {
        let slot = self.slot(support)?;
        if self.mask_to_state_id[slot] != NO_DENSE_STATE {
            return Err(format!("support mask {support} already has a dense state"));
        }
        let raw_id = u32::try_from(self.states.len())
            .map_err(|_| "dense support-state ID overflow".to_string())?;
        self.states.push(state);
        self.mask_to_state_id[slot] = raw_id;
        usize::try_from(raw_id).map_err(|_| format!("dense state ID {raw_id} does not fit usize"))
    }

    fn retained_record_bytes(&self) -> usize {
        self.states.capacity() * std::mem::size_of::<DenseSupportState>()
    }

    fn retained_index_bytes(&self) -> usize {
        self.mask_to_state_id.capacity() * std::mem::size_of::<u32>()
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ParentStateChange {
    SettledEqual,
    SettledWorse,
    Improved { version: u64, was_new: bool },
    TentativeEqual,
    TentativeWorse,
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
struct StateAccessCount {
    map_lookup_equivalents: u64,
    dense_mask_index_accesses: u64,
    dense_state_record_accesses: u64,
}

#[derive(Clone, Copy, Debug)]
struct ScheduledState {
    is_settled: bool,
    version: Option<u64>,
    access: StateAccessCount,
}

#[derive(Clone, Copy, Debug)]
struct BucketState<'a> {
    version: Option<u64>,
    tentative_label: Option<&'a BigUint>,
    access: StateAccessCount,
}

#[derive(Clone, Copy, Debug)]
struct StateValue<T> {
    value: T,
    access: StateAccessCount,
}

#[derive(Clone, Copy, Debug)]
struct ParentStateEffect {
    change: ParentStateChange,
    access: StateAccessCount,
    map_updates: u64,
    inserted: bool,
    updated: bool,
}

trait SupportStateStorage {
    const DENSE: bool;

    fn seed(&mut self, support: Mask) -> Result<StateAccessCount, String>;
    fn queue_state(&self, support: Mask) -> Result<ScheduledState, String>;
    fn bucket_state(&self, support: Mask) -> Result<BucketState<'_>, String>;
    fn settled_label(&self, support: Mask) -> Result<StateValue<Option<&BigUint>>, String>;
    fn settle(&mut self, support: Mask, cost: &BigUint) -> Result<StateAccessCount, String>;
    fn update_parent(
        &mut self,
        parent: Mask,
        candidate: &BigUint,
        pair: (Mask, Mask),
    ) -> Result<ParentStateEffect, String>;
    fn is_settled(&self, support: Mask) -> Result<StateValue<bool>, String>;
    fn split(&self, support: Mask) -> StateValue<Option<(Mask, Mask)>>;
    fn tentative_len(&self) -> usize;
    fn settled_len(&self) -> usize;
    fn live_record_count(&self) -> usize;
    fn retained_record_bytes(&self) -> usize;
    fn retained_index_bytes(&self) -> usize;
}

fn record_state_access<S: SupportStateStorage>(
    stats: &mut BestFirstStats,
    access: StateAccessCount,
    instrumented: bool,
) {
    if !instrumented {
        return;
    }
    if S::DENSE {
        stats.support_map_lookups_avoided += access.map_lookup_equivalents;
        stats.dense_mask_index_accesses += access.dense_mask_index_accesses;
        stats.dense_state_record_accesses += access.dense_state_record_accesses;
    } else {
        stats.support_map_lookups += access.map_lookup_equivalents;
    }
}

impl SupportStateStorage for HashMapSupportStates {
    const DENSE: bool = false;

    fn seed(&mut self, support: Mask) -> Result<StateAccessCount, String> {
        self.tentative.insert(support, BigUint::zero());
        self.versions.insert(support, 0);
        Ok(StateAccessCount::default())
    }

    fn queue_state(&self, support: Mask) -> Result<ScheduledState, String> {
        Ok(ScheduledState {
            is_settled: self.settled.contains_key(&support),
            version: self.versions.get(&support).copied(),
            access: StateAccessCount {
                map_lookup_equivalents: 2,
                ..StateAccessCount::default()
            },
        })
    }

    fn bucket_state(&self, support: Mask) -> Result<BucketState<'_>, String> {
        Ok(BucketState {
            version: self.versions.get(&support).copied(),
            tentative_label: self.tentative.get(&support),
            access: StateAccessCount {
                map_lookup_equivalents: 2,
                ..StateAccessCount::default()
            },
        })
    }

    fn settled_label(&self, support: Mask) -> Result<StateValue<Option<&BigUint>>, String> {
        Ok(StateValue {
            value: self.settled.get(&support),
            access: StateAccessCount {
                map_lookup_equivalents: 1,
                ..StateAccessCount::default()
            },
        })
    }

    fn settle(&mut self, support: Mask, cost: &BigUint) -> Result<StateAccessCount, String> {
        self.settled.insert(support, cost.clone());
        Ok(StateAccessCount::default())
    }

    fn update_parent(
        &mut self,
        parent: Mask,
        candidate: &BigUint,
        pair: (Mask, Mask),
    ) -> Result<ParentStateEffect, String> {
        let settled_value = self.settled.get(&parent);
        let mut map_lookups = 1;
        if let Some(settled_value) = settled_value {
            if candidate < settled_value {
                return Err(format!(
                    "label-setting invariant violated: candidate {candidate} < settled {settled_value} for support {parent}"
                ));
            }
            if candidate == settled_value {
                let previous = self.splits.get(&parent);
                map_lookups += 1;
                let split_updated = previous.is_some_and(|previous| pair < *previous);
                if split_updated {
                    self.splits.insert(parent, pair);
                }
                return Ok(ParentStateEffect {
                    change: ParentStateChange::SettledEqual,
                    access: StateAccessCount {
                        map_lookup_equivalents: map_lookups,
                        ..StateAccessCount::default()
                    },
                    map_updates: u64::from(split_updated),
                    inserted: false,
                    updated: split_updated,
                });
            }
            return Ok(ParentStateEffect {
                change: ParentStateChange::SettledWorse,
                access: StateAccessCount {
                    map_lookup_equivalents: map_lookups,
                    ..StateAccessCount::default()
                },
                map_updates: 0,
                inserted: false,
                updated: false,
            });
        }

        let current = self.tentative.get(&parent);
        map_lookups += 1;
        let was_new = current.is_none();
        let improved = match current {
            None => true,
            Some(old) => candidate < old,
        };
        if improved {
            let version = self.versions.get(&parent).copied().unwrap_or(0) + 1;
            map_lookups += 1;
            self.versions.insert(parent, version);
            self.tentative.insert(parent, candidate.clone());
            self.splits.insert(parent, pair);
            return Ok(ParentStateEffect {
                change: ParentStateChange::Improved { version, was_new },
                access: StateAccessCount {
                    map_lookup_equivalents: map_lookups,
                    ..StateAccessCount::default()
                },
                map_updates: 3,
                inserted: was_new,
                updated: true,
            });
        }

        if current == Some(candidate) {
            let previous = self.splits.get(&parent);
            map_lookups += 1;
            let split_updated = previous.is_none_or(|previous| pair < *previous);
            if split_updated {
                self.splits.insert(parent, pair);
            }
            Ok(ParentStateEffect {
                change: ParentStateChange::TentativeEqual,
                access: StateAccessCount {
                    map_lookup_equivalents: map_lookups,
                    ..StateAccessCount::default()
                },
                map_updates: u64::from(split_updated),
                inserted: false,
                updated: split_updated,
            })
        } else {
            Ok(ParentStateEffect {
                change: ParentStateChange::TentativeWorse,
                access: StateAccessCount {
                    map_lookup_equivalents: map_lookups,
                    ..StateAccessCount::default()
                },
                map_updates: 0,
                inserted: false,
                updated: false,
            })
        }
    }

    fn is_settled(&self, support: Mask) -> Result<StateValue<bool>, String> {
        Ok(StateValue {
            value: self.settled.contains_key(&support),
            access: StateAccessCount {
                map_lookup_equivalents: 1,
                ..StateAccessCount::default()
            },
        })
    }

    fn split(&self, support: Mask) -> StateValue<Option<(Mask, Mask)>> {
        StateValue {
            value: self.splits.get(&support).copied(),
            access: StateAccessCount {
                map_lookup_equivalents: 1,
                ..StateAccessCount::default()
            },
        }
    }

    fn tentative_len(&self) -> usize {
        self.tentative.len()
    }

    fn settled_len(&self) -> usize {
        self.settled.len()
    }

    fn live_record_count(&self) -> usize {
        self.tentative.len()
    }

    fn retained_record_bytes(&self) -> usize {
        HashMapSupportStates::retained_record_bytes(self)
    }

    fn retained_index_bytes(&self) -> usize {
        0
    }
}

impl SupportStateStorage for DenseSupportStates {
    const DENSE: bool = true;

    fn seed(&mut self, support: Mask) -> Result<StateAccessCount, String> {
        self.insert(
            support,
            DenseSupportState {
                tentative: Some(BigUint::zero()),
                settled: None,
                version: 0,
                split: None,
            },
        )?;
        Ok(StateAccessCount {
            dense_mask_index_accesses: 2,
            dense_state_record_accesses: 1,
            ..StateAccessCount::default()
        })
    }

    fn queue_state(&self, support: Mask) -> Result<ScheduledState, String> {
        let state_id = self
            .state_id(support)?
            .ok_or_else(|| format!("scheduled support {support} has no dense support state"))?;
        let state = self
            .states
            .get(state_id)
            .ok_or_else(|| format!("dense support state {state_id} is outside the state vector"))?;
        Ok(ScheduledState {
            is_settled: state.settled.is_some(),
            version: Some(state.version),
            access: StateAccessCount {
                map_lookup_equivalents: 2,
                dense_mask_index_accesses: 1,
                dense_state_record_accesses: 1,
            },
        })
    }

    fn bucket_state(&self, support: Mask) -> Result<BucketState<'_>, String> {
        let state_id = self
            .state_id(support)?
            .ok_or_else(|| format!("scheduled support {support} has no dense support state"))?;
        let state = self
            .states
            .get(state_id)
            .ok_or_else(|| format!("dense support state {state_id} is outside the state vector"))?;
        Ok(BucketState {
            version: Some(state.version),
            tentative_label: state.tentative.as_ref(),
            access: StateAccessCount {
                map_lookup_equivalents: 2,
                dense_mask_index_accesses: 1,
                dense_state_record_accesses: 1,
            },
        })
    }

    fn settled_label(&self, support: Mask) -> Result<StateValue<Option<&BigUint>>, String> {
        let Some(state_id) = self.state_id(support)? else {
            return Ok(StateValue {
                value: None,
                access: StateAccessCount {
                    map_lookup_equivalents: 1,
                    dense_mask_index_accesses: 1,
                    ..StateAccessCount::default()
                },
            });
        };
        let state = self
            .states
            .get(state_id)
            .ok_or_else(|| format!("dense support state {state_id} is outside the state vector"))?;
        Ok(StateValue {
            value: state.settled.as_ref(),
            access: StateAccessCount {
                map_lookup_equivalents: 1,
                dense_mask_index_accesses: 1,
                dense_state_record_accesses: 1,
            },
        })
    }

    fn settle(&mut self, support: Mask, cost: &BigUint) -> Result<StateAccessCount, String> {
        let state_id = self
            .state_id(support)?
            .ok_or_else(|| format!("settled support {support} has no dense support state"))?;
        let state = self
            .states
            .get_mut(state_id)
            .ok_or_else(|| format!("dense support state {state_id} is outside the state vector"))?;
        if state.settled.is_none() {
            self.settled_count += 1;
        }
        state.settled = Some(cost.clone());
        Ok(StateAccessCount {
            dense_mask_index_accesses: 1,
            dense_state_record_accesses: 2,
            ..StateAccessCount::default()
        })
    }

    fn update_parent(
        &mut self,
        parent: Mask,
        candidate: &BigUint,
        pair: (Mask, Mask),
    ) -> Result<ParentStateEffect, String> {
        let slot = self.slot(parent)?;
        let raw_id = self.mask_to_state_id[slot];
        if raw_id == NO_DENSE_STATE {
            let version = 1;
            self.insert(
                parent,
                DenseSupportState {
                    tentative: Some(candidate.clone()),
                    settled: None,
                    version,
                    split: Some(pair),
                },
            )?;
            return Ok(ParentStateEffect {
                change: ParentStateChange::Improved {
                    version,
                    was_new: true,
                },
                access: StateAccessCount {
                    map_lookup_equivalents: 3,
                    dense_mask_index_accesses: 2,
                    dense_state_record_accesses: 1,
                },
                map_updates: 3,
                inserted: true,
                updated: true,
            });
        }
        let state_id = usize::try_from(raw_id)
            .map_err(|_| format!("dense state ID {raw_id} does not fit usize"))?;
        let state = self
            .states
            .get_mut(state_id)
            .ok_or_else(|| format!("dense support state {state_id} is outside the state vector"))?;
        let mut state_record_accesses = 1;
        if let Some(settled_value) = state.settled.as_ref() {
            if candidate < settled_value {
                return Err(format!(
                    "label-setting invariant violated: candidate {candidate} < settled {settled_value} for support {parent}"
                ));
            }
            if candidate == settled_value {
                let split_updated = state.split.is_some_and(|previous| pair < previous);
                if split_updated {
                    state.split = Some(pair);
                    state_record_accesses += 1;
                }
                return Ok(ParentStateEffect {
                    change: ParentStateChange::SettledEqual,
                    access: StateAccessCount {
                        map_lookup_equivalents: 2,
                        dense_mask_index_accesses: 1,
                        dense_state_record_accesses: state_record_accesses,
                    },
                    map_updates: u64::from(split_updated),
                    inserted: false,
                    updated: split_updated,
                });
            }
            return Ok(ParentStateEffect {
                change: ParentStateChange::SettledWorse,
                access: StateAccessCount {
                    map_lookup_equivalents: 1,
                    dense_mask_index_accesses: 1,
                    dense_state_record_accesses: 1,
                },
                map_updates: 0,
                inserted: false,
                updated: false,
            });
        }

        let current = state.tentative.as_ref();
        let was_new = current.is_none();
        let improved = match current {
            None => true,
            Some(old) => candidate < old,
        };
        if improved {
            let version = state.version + 1;
            state.version = version;
            state.tentative = Some(candidate.clone());
            state.split = Some(pair);
            state_record_accesses += 1;
            return Ok(ParentStateEffect {
                change: ParentStateChange::Improved { version, was_new },
                access: StateAccessCount {
                    map_lookup_equivalents: 3,
                    dense_mask_index_accesses: 1,
                    dense_state_record_accesses: state_record_accesses,
                },
                map_updates: 3,
                inserted: was_new,
                updated: true,
            });
        }

        if current == Some(candidate) {
            let split_updated = state.split.is_none_or(|previous| pair < previous);
            if split_updated {
                state.split = Some(pair);
                state_record_accesses += 1;
            }
            Ok(ParentStateEffect {
                change: ParentStateChange::TentativeEqual,
                access: StateAccessCount {
                    map_lookup_equivalents: 3,
                    dense_mask_index_accesses: 1,
                    dense_state_record_accesses: state_record_accesses,
                },
                map_updates: u64::from(split_updated),
                inserted: false,
                updated: split_updated,
            })
        } else {
            Ok(ParentStateEffect {
                change: ParentStateChange::TentativeWorse,
                access: StateAccessCount {
                    map_lookup_equivalents: 2,
                    dense_mask_index_accesses: 1,
                    dense_state_record_accesses: 1,
                },
                map_updates: 0,
                inserted: false,
                updated: false,
            })
        }
    }

    fn is_settled(&self, support: Mask) -> Result<StateValue<bool>, String> {
        let Some(state_id) = self.state_id(support)? else {
            return Ok(StateValue {
                value: false,
                access: StateAccessCount {
                    map_lookup_equivalents: 1,
                    dense_mask_index_accesses: 1,
                    ..StateAccessCount::default()
                },
            });
        };
        let state = self
            .states
            .get(state_id)
            .ok_or_else(|| format!("dense support state {state_id} is outside the state vector"))?;
        Ok(StateValue {
            value: state.settled.is_some(),
            access: StateAccessCount {
                map_lookup_equivalents: 1,
                dense_mask_index_accesses: 1,
                dense_state_record_accesses: 1,
            },
        })
    }

    fn split(&self, support: Mask) -> StateValue<Option<(Mask, Mask)>> {
        let value = self
            .state_id(support)
            .ok()
            .flatten()
            .and_then(|state_id| self.states.get(state_id))
            .and_then(|state| state.split);
        StateValue {
            value,
            access: StateAccessCount {
                map_lookup_equivalents: 1,
                dense_mask_index_accesses: 1,
                dense_state_record_accesses: u64::from(value.is_some()),
            },
        }
    }

    fn tentative_len(&self) -> usize {
        self.states.len()
    }

    fn settled_len(&self) -> usize {
        self.settled_count
    }

    fn live_record_count(&self) -> usize {
        self.states.len()
    }

    fn retained_record_bytes(&self) -> usize {
        DenseSupportStates::retained_record_bytes(self)
    }

    fn retained_index_bytes(&self) -> usize {
        DenseSupportStates::retained_index_bytes(self)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PartnerMode {
    Scan,
    Bitmap,
}

impl PartnerMode {
    fn name(self) -> &'static str {
        match self {
            Self::Scan => "scan",
            Self::Bitmap => "bitmap",
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ScheduleMode {
    CostHeap,
    CostDescSize,
    CappedCostDescSize,
    SizeHeap,
    SizeBucket,
}

impl ScheduleMode {
    fn name(self) -> &'static str {
        match self {
            Self::CostHeap => "cost-heap",
            Self::CostDescSize | Self::CappedCostDescSize => "cost-desc-size",
            Self::SizeHeap => "size-heap",
            Self::SizeBucket => "size-bucket",
        }
    }

    fn heap_order(self) -> HeapOrder {
        match self {
            Self::CostHeap => HeapOrder::CostFirst,
            Self::CostDescSize | Self::CappedCostDescSize => HeapOrder::CostFirstDescSize,
            Self::SizeHeap => HeapOrder::SizeFirst,
            Self::SizeBucket => HeapOrder::SizeFirst,
        }
    }
}

#[derive(Default)]
struct SettledBitmapIndex {
    by_vertex: Vec<Vec<u64>>,
    support_by_id: Vec<Mask>,
    valid_ids: Vec<u64>,
    counters: BitmapCounters,
    instrumented: bool,
}

#[derive(Clone, Copy, Default)]
struct BitmapCounters {
    word_operations: u64,
    membership_updates: u64,
    query_count: u64,
    returned_ids: u64,
}
impl SettledBitmapIndex {
    fn new(vertex_count: usize, instrumented: bool) -> Self {
        Self {
            by_vertex: vec![Vec::new(); vertex_count],
            instrumented,
            ..Self::default()
        }
    }

    fn add(&mut self, support: Mask) -> Result<usize, String> {
        let support_id = self.support_by_id.len();
        let word = support_id / 64;
        let bit = 1u64 << (support_id % 64);
        if self.valid_ids.len() <= word {
            self.valid_ids.resize(word + 1, 0);
        }
        self.valid_ids[word] |= bit;
        self.support_by_id.push(support);
        let mut remaining = support;
        while remaining != 0 {
            let vertex = remaining.trailing_zeros() as usize;
            remaining &= remaining - 1;
            let membership = &mut self.by_vertex[vertex];
            if membership.len() <= word {
                membership.resize(word + 1, 0);
            }
            membership[word] |= bit;
            if self.instrumented {
                self.counters.membership_updates += 1;
            }
        }
        Ok(support_id)
    }

    /// Return only earlier settled IDs with a frontier member and no support
    /// member. A u64 word stores 64 IDs independently of relation-mask width.
    fn partners(&mut self, frontier: Mask, support: Mask) -> Vec<(usize, Mask)> {
        if self.instrumented {
            self.counters.query_count += 1;
        }
        let mut result = Vec::new();
        for word in 0..self.valid_ids.len() {
            let mut crossing = 0u64;
            let mut vertices = frontier;
            while vertices != 0 {
                let vertex = vertices.trailing_zeros() as usize;
                vertices &= vertices - 1;
                if let Some(&membership) = self.by_vertex[vertex].get(word) {
                    crossing |= membership;
                    if self.instrumented {
                        self.counters.word_operations += 1;
                    }
                }
            }
            let mut overlapping = 0u64;
            vertices = support;
            while vertices != 0 {
                let vertex = vertices.trailing_zeros() as usize;
                vertices &= vertices - 1;
                if let Some(&membership) = self.by_vertex[vertex].get(word) {
                    overlapping |= membership;
                    if self.instrumented {
                        self.counters.word_operations += 1;
                    }
                }
            }
            let eligible = crossing & !overlapping & self.valid_ids[word];
            if self.instrumented {
                self.counters.word_operations += 3;
            }
            let mut bits = eligible;
            while bits != 0 {
                let offset = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                let support_id = word * 64 + offset;
                if let Some(&other) = self.support_by_id.get(support_id) {
                    result.push((support_id, other));
                }
            }
        }
        if self.instrumented {
            self.counters.returned_ids += result.len() as u64;
        }
        result
    }

    fn retained_bytes(&self) -> usize {
        self.by_vertex.capacity() * std::mem::size_of::<Vec<u64>>()
            + self
                .by_vertex
                .iter()
                .map(|words| words.capacity() * std::mem::size_of::<u64>())
                .sum::<usize>()
            + self.support_by_id.capacity() * std::mem::size_of::<Mask>()
            + self.valid_ids.capacity() * std::mem::size_of::<u64>()
    }
}

enum PartnerSource<'a> {
    Scan { supports: &'a [Mask], next: usize },
    Bitmap(std::vec::IntoIter<(usize, Mask)>),
}

impl Iterator for PartnerSource<'_> {
    type Item = (usize, Mask);

    fn next(&mut self) -> Option<Self::Item> {
        match self {
            Self::Scan { supports, next } => {
                let id = *next;
                let support = *supports.get(id)?;
                *next += 1;
                Some((id, support))
            }
            Self::Bitmap(partners) => partners.next(),
        }
    }
}

fn pair_key(left: Mask, right: Mask) -> (Mask, Mask) {
    if left < right {
        (left, right)
    } else {
        (right, left)
    }
}

fn reconstruct_tree<S: SupportStateStorage>(
    states: &S,
    support: Mask,
) -> Result<(JoinTree, usize), String> {
    if support.count_ones() == 1 {
        return Ok((JoinTree::Leaf(support.trailing_zeros() as usize), 0));
    }
    let split = states
        .split(support)
        .value
        .ok_or_else(|| format!("no stored split for nonsingleton support {support}"))?;
    let (left, right) = split;
    let (left_tree, left_lookups) = reconstruct_tree(states, left)?;
    let (right_tree, right_lookups) = reconstruct_tree(states, right)?;
    Ok((
        JoinTree::Join(Box::new(left_tree), Box::new(right_tree)),
        left_lookups + right_lookups + 1,
    ))
}

fn algorithm_name(mode: PartnerMode, schedule: ScheduleMode) -> String {
    match schedule {
        ScheduleMode::CostHeap => format!("best-first-support-{}", mode.name()),
        ScheduleMode::CostDescSize | ScheduleMode::CappedCostDescSize => {
            format!("best-first-support-{}-desc-size", mode.name())
        }
        ScheduleMode::SizeHeap => "bitmap-size-heap".to_string(),
        ScheduleMode::SizeBucket => "bitmap-size-bucket".to_string(),
    }
}

pub fn run_best_first<O: CardinalityOracle>(
    case: &PreparedCase<O>,
    mode: PartnerMode,
    schedule: ScheduleMode,
    early_stop: bool,
    timeout: Option<Duration>,
    capture_trace: bool,
    capture_pairs: bool,
    capture_supports: bool,
    support_state_mode: SupportStateMode,
    instrument: bool,
) -> Result<Value, String> {
    if schedule != ScheduleMode::CostHeap && mode != PartnerMode::Bitmap {
        let message = if matches!(
            schedule,
            ScheduleMode::CostDescSize | ScheduleMode::CappedCostDescSize
        ) {
            "descending-size tie scheduling requires the existing bitmap partner index"
        } else {
            "size-ordered schedules require the existing bitmap partner index"
        };
        return Err(message.to_string());
    }
    if matches!(schedule, ScheduleMode::SizeHeap | ScheduleMode::SizeBucket) && early_stop {
        return Err("size-ordered schedules are exhaustive and cannot early-stop".to_string());
    }

    let started = Instant::now();
    if case.graph.n == 1 {
        return run_best_first_with_states(
            case,
            mode,
            schedule,
            early_stop,
            timeout,
            capture_trace,
            capture_pairs,
            capture_supports,
            HashMapSupportStates::default(),
            started,
            support_state_mode,
            "unused-singleton",
            None,
            0,
            instrument,
        );
    }

    let initialization_started = Instant::now();
    match support_state_mode {
        SupportStateMode::HashMap => {
            let states = HashMapSupportStates::with_capacity(case.graph.n);
            let initialization_ns = initialization_started.elapsed().as_nanos();
            run_best_first_with_states(
                case,
                mode,
                schedule,
                early_stop,
                timeout,
                capture_trace,
                capture_pairs,
                capture_supports,
                states,
                started,
                support_state_mode,
                "hashmap",
                None,
                initialization_ns,
                instrument,
            )
        }
        SupportStateMode::Dense => {
            match dense_index_dimensions(case.graph.n, case.expected_connected_support_count) {
                Ok(dimensions) => match DenseSupportStates::try_new(dimensions) {
                    Ok(states) => {
                        let initialization_ns = initialization_started.elapsed().as_nanos();
                        run_best_first_with_states(
                            case,
                            mode,
                            schedule,
                            early_stop,
                            timeout,
                            capture_trace,
                            capture_pairs,
                            capture_supports,
                            states,
                            started,
                            support_state_mode,
                            "dense",
                            None,
                            initialization_ns,
                            instrument,
                        )
                    }
                    Err(reason) => {
                        let states = HashMapSupportStates::with_capacity(case.graph.n);
                        let initialization_ns = initialization_started.elapsed().as_nanos();
                        run_best_first_with_states(
                            case,
                            mode,
                            schedule,
                            early_stop,
                            timeout,
                            capture_trace,
                            capture_pairs,
                            capture_supports,
                            states,
                            started,
                            support_state_mode,
                            "hashmap",
                            Some(reason.name()),
                            initialization_ns,
                            instrument,
                        )
                    }
                },
                Err(reason) => {
                    let states = HashMapSupportStates::with_capacity(case.graph.n);
                    let initialization_ns = initialization_started.elapsed().as_nanos();
                    run_best_first_with_states(
                        case,
                        mode,
                        schedule,
                        early_stop,
                        timeout,
                        capture_trace,
                        capture_pairs,
                        capture_supports,
                        states,
                        started,
                        support_state_mode,
                        "hashmap",
                        Some(reason.name()),
                        initialization_ns,
                        instrument,
                    )
                }
            }
        }
    }
}

fn run_best_first_with_states<O: CardinalityOracle, S: SupportStateStorage>(
    case: &PreparedCase<O>,
    mode: PartnerMode,
    schedule: ScheduleMode,
    early_stop: bool,
    timeout: Option<Duration>,
    capture_trace: bool,
    capture_pairs: bool,
    capture_supports: bool,
    mut support_states: S,
    started: Instant,
    support_state_mode: SupportStateMode,
    support_state_backend: &'static str,
    support_state_fallback_reason: Option<&'static str>,
    support_state_initialization_ns: u128,
    instrument: bool,
) -> Result<Value, String> {
    let mut deadline = SearchDeadline::new(started, timeout);
    let graph = &case.graph;
    let full = graph.full;
    let mut stats = BestFirstStats::default();
    if instrument {
        stats.maximum_tentative_supports = graph.n;
    }
    macro_rules! bump {
        ($field:ident) => {
            if instrument {
                stats.$field += 1;
            }
        };
    }
    macro_rules! finish_state_update {
        ($started:expr) => {
            if let Some(started) = $started {
                stats.support_state_update_ns += started.elapsed().as_nanos();
            }
        };
    }

    if graph.n == 1 {
        let reconstruction_started = Instant::now();
        let algorithm_pre_reconstruction_ns =
            reconstruction_started.duration_since(started).as_nanos();
        let plan = JoinTree::Leaf(0);
        let teardown_started = Instant::now();
        let reconstruction_ns = teardown_started
            .duration_since(reconstruction_started)
            .as_nanos();
        drop(support_states);
        let teardown_ns = teardown_started.elapsed().as_nanos();
        let complete_algorithm_ns = algorithm_pre_reconstruction_ns + reconstruction_ns;
        let validation_started = Instant::now();
        let validated = validate_plan(case, &plan)?;
        let validation_ns = validation_started.elapsed().as_nanos();
        if !validated.scaled_cost.is_zero() {
            return Err("singleton leaf unexpectedly has nonzero objective cost".to_string());
        }
        let (_, value) = exact_result_fields(case, &BigUint::zero());
        if instrument {
            stats.supports_settled = 1;
            stats.maximum_tentative_supports = 1;
        }
        return Ok(json!({
            "algorithm": algorithm_name(mode, schedule),
            "support_schedule": schedule.name(),
            "status": "optimal",
            "optimal": true,
            "case": case.name,
            "n": graph.n,
            "m": graph.m,
            "early_stop": early_stop,
            "partner_mode": mode.name(),
            "support_state_requested": support_state_mode.name(),
            "support_state_backend": support_state_backend,
            "cardinality_mode": O::MODE,
            "cardinality_rows": case.cardinality_rows(),
            "support_state_fallback_reason": support_state_fallback_reason,
            "support_state_initialization_ns": 0,
            "state_initialization_ns": algorithm_pre_reconstruction_ns,
            "search_plus_initialization_ns": algorithm_pre_reconstruction_ns,
            "support_state_index_bytes": 0,
            "support_state_record_bytes": 0,
            "support_state_live_records": 0,
            "value": value,
            "normalized_value": "0",
            "root_cardinality": null,
            "plan": plan.to_json(),
            "plan_valid": true,
            "plan_internal_nodes": 0,
            "counters_instrumented": instrument,
            "root_settlement_order": 0,
            "connected_supports_settled": 1,
            "legal_pairs_generated": 0,
            "candidate_relaxations": 0,
            "all_connected_supports_settled": true,
            "root_prefix_events": if capture_trace { json!(["settled:0:1:0"]) } else { Value::Null },
            "root_prefix_candidates": if capture_trace { json!([]) } else { Value::Null },
            "settled_history": if capture_trace { json!([[1, "0"]]) } else { Value::Null },
            "connected_supports": if capture_supports { json!([full]) } else { Value::Null },
            "generated_pairs": if capture_pairs { json!([]) } else { Value::Null },
            "maximum_scaled_cardinality_bits": case.maximum_scaled_card_bits,
            "maximum_intermediate_dp_label_bits": 0,
            "rational_scale": case.scale.to_string(),
            "preparation_ns": case.preparation_ns,
            "optimizer_wall_ns": started.elapsed().as_nanos(),
            "search_core_ns": 0,
            "algorithm_pre_reconstruction_ns": algorithm_pre_reconstruction_ns,
            "reconstruction_ns": reconstruction_ns,
            "teardown_ns": teardown_ns,
            "complete_algorithm_ns": complete_algorithm_ns,
            "complete_algorithm_with_teardown_ns": complete_algorithm_ns + teardown_ns,
            "validation_ns": validation_ns,
            "bitmap_index_retained_bytes": if mode == PartnerMode::Bitmap { json!(0) } else { Value::Null },
            "stats": if instrument { stats_json(&stats, None) } else { Value::Null },
        }));
    }
    let mut bound = if early_stop
        && schedule == ScheduleMode::CappedCostDescSize
        && !capture_trace
        && !capture_pairs
        && !capture_supports
        && !deadline.reached_now()
    {
        dense_bound::Bound::try_new(case)?
    } else {
        None
    };

    stats.support_state_initialization_ns = support_state_initialization_ns;
    let mut heap = BinaryHeap::<HeapEntry>::new();
    let mut buckets = (schedule == ScheduleMode::SizeBucket).then(|| {
        (0..=graph.n)
            .map(|_| Vec::<Mask>::new())
            .collect::<Vec<_>>()
    });
    let mut bucket_sorted = if buckets.is_some() {
        vec![false; graph.n + 1]
    } else {
        Vec::new()
    };
    let mut next_bucket_size = 1usize;
    let mut bucket_pending = 0usize;
    let mut sequence = 0u64;
    for vertex in 0..graph.n {
        let support = Mask::from(1u8) << vertex;
        let access = support_states.seed(support)?;
        record_state_access::<S>(&mut stats, access, instrument);
        if instrument {
            stats.state_insertions += 1;
        }
        if let Some(size_buckets) = buckets.as_mut() {
            size_buckets[1].push(support);
            bucket_pending += 1;
            bump!(bucket_pushes);
        } else {
            heap.push(HeapEntry {
                cost: BigUint::zero(),
                size: 1,
                support,
                sequence,
                version: 0,
                order: schedule.heap_order(),
            });
            sequence = sequence
                .checked_add(1)
                .ok_or_else(|| "priority queue insertion sequence overflow".to_string())?;
            bump!(heap_pushes);
        }
    }

    let mut settled_order = Vec::<Mask>::new();
    let mut bitmap = if mode == PartnerMode::Bitmap {
        Some(SettledBitmapIndex::new(graph.n, instrument))
    } else {
        None
    };
    let mut trace_active = capture_trace;
    let mut trace_events = Vec::<String>::new();
    let mut root_prefix_events: Option<Vec<String>> = None;
    let mut root_prefix_candidates = Vec::<(Mask, Mask, Mask, String)>::new();
    let mut all_candidates = Vec::<(Mask, Mask, Mask, String)>::new();
    let mut settled_history = Vec::<(Mask, String)>::new();
    let mut generated_pairs = Vec::<(Mask, Mask)>::new();
    let mut root_settlement_order = None;
    let mut timeout_hit = false;
    let mut maximum_bits = case.maximum_scaled_card_bits.unwrap_or(0);
    let mut root_value: Option<BigUint> = None;
    let search_core_started = Instant::now();
    let state_initialization_ns = search_core_started.duration_since(started).as_nanos();
    let mut search_core_ns = None;

    while let Some(entry) = {
        let scheduling_started = instrument.then(Instant::now);
        let next = if let Some(size_buckets) = buckets.as_mut() {
            while next_bucket_size <= graph.n && size_buckets[next_bucket_size].is_empty() {
                next_bucket_size += 1;
            }
            if next_bucket_size > graph.n {
                None
            } else {
                if !bucket_sorted[next_bucket_size] {
                    size_buckets[next_bucket_size].sort_unstable_by(|left, right| right.cmp(left));
                    bucket_sorted[next_bucket_size] = true;
                    if instrument {
                        stats.bucket_sort_operations += 1;
                        stats.bucket_sort_items += size_buckets[next_bucket_size].len() as u64;
                    }
                }
                let support = size_buckets[next_bucket_size]
                    .pop()
                    .ok_or_else(|| "nonempty size bucket failed to yield a support".to_string())?;
                bucket_pending = bucket_pending
                    .checked_sub(1)
                    .ok_or_else(|| "size-bucket pending count underflow".to_string())?;
                bump!(bucket_pops);
                let scheduled = support_states.bucket_state(support)?;
                record_state_access::<S>(&mut stats, scheduled.access, instrument);
                let cost = scheduled
                    .tentative_label
                    .cloned()
                    .ok_or_else(|| format!("scheduled support {support} has no tentative label"))?;
                let version = scheduled
                    .version
                    .ok_or_else(|| format!("scheduled support {support} has no version"))?;
                Some(HeapEntry {
                    cost,
                    size: support.count_ones(),
                    support,
                    sequence: 0,
                    version,
                    order: HeapOrder::SizeFirst,
                })
            }
        } else {
            heap.pop()
        };
        if let Some(started) = scheduling_started {
            stats.scheduling_ns += started.elapsed().as_nanos();
        }
        next
    } {
        if deadline.expired() {
            timeout_hit = true;
            break;
        }
        if schedule != ScheduleMode::SizeBucket {
            bump!(heap_pops);
        }
        if trace_active {
            trace_events.push(format!(
                "pop:{}:{}:{}:{}:{}",
                entry.cost, entry.size, entry.support, entry.sequence, entry.version
            ));
        }
        let current_state = support_states.queue_state(entry.support)?;
        record_state_access::<S>(&mut stats, current_state.access, instrument);
        if current_state.is_settled || current_state.version != Some(entry.version) {
            bump!(stale_heap_pops);
            if trace_active {
                trace_events.push(format!("stale:{}:{}", entry.support, entry.version));
            }
            continue;
        }
        #[cfg(debug_assertions)]
        debug_assert_eq!(
            support_states.bucket_state(entry.support)?.tentative_label,
            Some(&entry.cost)
        );
        debug_assert_eq!(entry.size, entry.support.count_ones());
        debug_assert!(graph.connected(entry.support));
        let access = support_states.settle(entry.support, &entry.cost)?;
        record_state_access::<S>(&mut stats, access, instrument);
        if instrument {
            stats.support_map_updates += 1;
            stats.state_updates += 1;
        }
        let current_id = support_states.settled_len() - 1;
        if mode == PartnerMode::Scan || capture_supports {
            settled_order.push(entry.support);
        }
        bump!(supports_settled);
        if trace_active {
            trace_events.push(format!(
                "settled:{current_id}:{}:{}",
                entry.support, entry.cost
            ));
            settled_history.push((entry.support, entry.cost.to_string()));
        }
        if entry.support == full {
            if !early_stop {
                search_core_ns = Some(search_core_started.elapsed().as_nanos());
            }
            root_settlement_order = Some(current_id);
            root_value = Some(entry.cost.clone());
            if capture_trace {
                root_prefix_events = Some(trace_events.clone());
                root_prefix_candidates = all_candidates.clone();
                trace_active = false;
            }
            if early_stop {
                break;
            }
        }

        let frontier = graph.frontier(entry.support);
        if trace_active {
            trace_events.push(format!("frontier:{}:{}", entry.support, frontier));
        }
        let partner_query_started = instrument.then(Instant::now);
        let partners = if let Some(index) = bitmap.as_mut() {
            PartnerSource::Bitmap(index.partners(frontier, entry.support).into_iter())
        } else {
            PartnerSource::Scan {
                supports: &settled_order[..current_id],
                next: 0,
            }
        };
        if let Some(started) = partner_query_started {
            stats.partner_discovery_ns += started.elapsed().as_nanos();
        }
        let relaxation_started = instrument.then(Instant::now);
        let mut fully_processed = true;
        for (partner_id, other) in partners {
            if deadline.expired() {
                timeout_hit = true;
                fully_processed = false;
                break;
            }
            if mode == PartnerMode::Scan {
                bump!(scan_partner_checks);
                bump!(disjointness_checks);
                if trace_active {
                    trace_events.push(format!("partner-check:{current_id}:{partner_id}:{other}"));
                }
                if entry.support & other != 0 {
                    bump!(disjointness_rejections);
                    if trace_active {
                        trace_events
                            .push(format!("partner-reject-overlap:{current_id}:{partner_id}"));
                    }
                    continue;
                }
                bump!(crossing_checks);
                if frontier & other == 0 {
                    bump!(crossing_rejections);
                    if trace_active {
                        trace_events.push(format!(
                            "partner-reject-no-crossing:{current_id}:{partner_id}"
                        ));
                    }
                    continue;
                }
            } else if partner_id >= current_id {
                return Err("bitmap index returned a non-earlier settled support".to_string());
            }

            let parent = entry.support | other;
            let parent_size = parent.count_ones();
            // Disjointness plus an actual frontier crossing edge is sufficient
            // to establish parent connectivity; avoid an O(n) BFS per pair.
            bump!(legal_pairs_generated);
            bump!(candidate_relaxations);
            let pair = pair_key(entry.support, other);
            if capture_pairs {
                generated_pairs.push(pair);
            }
            let other_state = support_states.settled_label(other)?;
            record_state_access::<S>(&mut stats, other_state.access, instrument);
            let other_cost = other_state
                .value
                .ok_or_else(|| format!("partner support {other} was not settled"))?;
            let mut candidate = &entry.cost + other_cost;
            bump!(numeric_additions);
            if let Some(b) = &mut bound {
                if !b.admit(case, parent, &mut candidate)? {
                    continue;
                }
            } else if parent != full {
                bump!(cardinality_evaluations);
                bump!(numeric_additions);
                candidate += case.card(parent)?.borrow();
            }
            if instrument {
                maximum_bits = maximum_bits.max(candidate.bits());
            }
            if trace_active {
                trace_events.push(format!(
                    "legal-pair:{}:{}:{}:{}",
                    entry.support, other, parent, candidate
                ));
            }
            if capture_trace {
                all_candidates.push((parent, pair.0, pair.1, candidate.to_string()));
            }

            let state_update_started = instrument.then(Instant::now);
            let effect = support_states.update_parent(parent, &candidate, pair)?;
            record_state_access::<S>(&mut stats, effect.access, instrument);
            if instrument {
                stats.support_map_updates += effect.map_updates;
                stats.state_insertions += u64::from(effect.inserted);
                stats.state_updates += u64::from(effect.updated);
                stats.exact_integer_comparisons += match effect.change {
                    ParentStateChange::SettledEqual | ParentStateChange::SettledWorse => 2,
                    ParentStateChange::Improved { was_new, .. } => u64::from(!was_new),
                    ParentStateChange::TentativeEqual | ParentStateChange::TentativeWorse => 2,
                };
            }
            match effect.change {
                ParentStateChange::SettledEqual => {
                    bump!(relaxations_to_settled_supports);
                    bump!(equal_cost_relaxations);
                    finish_state_update!(state_update_started);
                    continue;
                }
                ParentStateChange::SettledWorse => {
                    bump!(relaxations_to_settled_supports);
                    bump!(worse_relaxations);
                    finish_state_update!(state_update_started);
                    continue;
                }
                ParentStateChange::Improved { version, was_new } => {
                    if schedule == ScheduleMode::SizeBucket {
                        if was_new {
                            let size = parent_size as usize;
                            let size_buckets = buckets.as_mut().ok_or_else(|| {
                                "size-bucket schedule has no cardinality buckets".to_string()
                            })?;
                            size_buckets[size].push(parent);
                            bucket_pending += 1;
                            bump!(bucket_pushes);
                        }
                    } else {
                        let scheduling_started = instrument.then(Instant::now);
                        heap.push(HeapEntry {
                            cost: candidate.clone(),
                            size: parent_size,
                            support: parent,
                            sequence,
                            version,
                            order: schedule.heap_order(),
                        });
                        sequence = sequence.checked_add(1).ok_or_else(|| {
                            "priority queue insertion sequence overflow".to_string()
                        })?;
                        bump!(heap_pushes);
                        if let Some(started) = scheduling_started {
                            stats.scheduling_ns += started.elapsed().as_nanos();
                        }
                    }
                    bump!(successful_value_improvements);
                    if instrument {
                        stats.maximum_tentative_supports = stats.maximum_tentative_supports.max(
                            support_states
                                .tentative_len()
                                .saturating_sub(support_states.settled_len()),
                        );
                    }
                    if trace_active {
                        trace_events.push(format!("relax-improved:{parent}:{version}:{candidate}"));
                    }
                }
                ParentStateChange::TentativeEqual => {
                    bump!(equal_cost_relaxations);
                    if trace_active {
                        trace_events.push(format!("relax-equal:{parent}:{candidate}"));
                    }
                }
                ParentStateChange::TentativeWorse => {
                    bump!(worse_relaxations);
                    if trace_active {
                        trace_events.push(format!("relax-worse:{parent}:{candidate}"));
                    }
                }
            }
            finish_state_update!(state_update_started);
        }
        if let Some(started) = relaxation_started {
            stats.candidate_relaxation_ns += started.elapsed().as_nanos();
        }
        if !fully_processed {
            break;
        }
        if let Some(index) = bitmap.as_mut() {
            let inserted = index.add(entry.support)?;
            debug_assert_eq!(inserted, current_id);
        }
    }

    debug_assert_eq!(root_value.is_some(), support_states.is_settled(full)?.value);
    // A strict cap discards ties. Only exhaustion (never timeout) certifies the seed.
    if bound.is_some() && root_value.is_none() && deadline.reached_now() {
        timeout_hit = true;
    }
    let seed = bound
        .as_ref()
        .filter(|_| !timeout_hit && root_value.is_none());
    if let Some(seed) = seed {
        root_value = Some(seed.cost.clone());
    }
    let scored_at = Instant::now();
    let complete = root_value.is_some();
    let search_core_ns = search_core_ns
        .or_else(|| complete.then(|| scored_at.duration_since(search_core_started).as_nanos()));
    let algorithm_pre_reconstruction_ns = scored_at.duration_since(started).as_nanos();
    let scheduling_exhausted = if buckets.is_some() {
        bucket_pending == 0
    } else {
        heap.is_empty()
    };
    let exhaustive = complete && !early_stop && !timeout_hit && scheduling_exhausted;
    let connected_support_count = support_states.settled_len();
    stats.support_state_index_bytes = support_states.retained_index_bytes();
    stats.support_state_record_bytes = support_states.retained_record_bytes();
    stats.support_state_live_records = support_states.live_record_count();
    if exhaustive {
        if let Some(expected) = case.expected_connected_support_count {
            if expected != connected_support_count {
                return Err(format!(
                    "exhaustive Best-First settled {connected_support_count} supports, input declares {expected} for {}",
                    case.name
                ));
            }
        }
    }
    let status = if complete {
        "optimal"
    } else if timeout_hit {
        "timeout"
    } else {
        "exhausted-without-root"
    };
    let solution = if let Some(normalized) = root_value {
        let reconstruction_started = Instant::now();
        let (plan, split_lookup_count) = if let Some(seed) = seed {
            (seed.plan.clone(), 0)
        } else {
            reconstruct_tree(&support_states, full)?
        };
        let root_card = case.card(full)?;
        let optimum = &normalized + root_card.borrow();
        let reconstruction_ns = reconstruction_started.elapsed().as_nanos();
        if instrument {
            stats.cardinality_evaluations += 1;
            if S::DENSE {
                stats.reconstruction_map_lookups_avoided += split_lookup_count as u64;
                stats.dense_mask_index_accesses += split_lookup_count as u64;
                stats.dense_state_record_accesses += split_lookup_count as u64;
            } else {
                stats.reconstruction_map_lookups += split_lookup_count as u64;
            }
        }
        Some((plan, normalized, optimum, root_card, reconstruction_ns))
    } else {
        None
    };
    let tentative_supports_remaining = support_states
        .tentative_len()
        .saturating_sub(connected_support_count);
    let bitmap_index_retained_bytes = bitmap.as_ref().map(SettledBitmapIndex::retained_bytes);
    let bitmap_id_word_count = bitmap.as_ref().map(|index| index.valid_ids.len());
    let bitmap_counters = bitmap.as_ref().map(|index| index.counters);
    let connected_supports = capture_supports.then(|| settled_order.clone());
    let bound_stats = bound.as_ref().map(|b| {
        if instrument {
            stats.cardinality_evaluations += b.reads;
            stats.numeric_additions += b.charge_additions;
        }
        (b.blocked, b.quick, seed.is_some())
    });
    let teardown_started = Instant::now();
    drop(support_states);
    drop(heap);
    drop(buckets);
    drop(bucket_sorted);
    drop(settled_order);
    drop(bitmap);
    drop(bound);
    let teardown_ns = complete.then(|| teardown_started.elapsed().as_nanos());
    let reconstruction_ns = solution.as_ref().map(|solution| solution.4);
    let complete_algorithm_ns = reconstruction_ns.map(|ns| algorithm_pre_reconstruction_ns + ns);
    let complete_algorithm_with_teardown_ns = complete_algorithm_ns
        .zip(teardown_ns)
        .map(|(ns, drop_ns)| ns + drop_ns);
    let mut result = json!({
        "algorithm": algorithm_name(mode, schedule),
        "support_schedule": schedule.name(),
        "status": status,
        "optimal": complete,
        "case": case.name,
        "n": graph.n,
        "m": graph.m,
        "cardinality_rows": case.cardinality_rows(),
        "cardinality_mode": O::MODE,
        "counters_instrumented": instrument,
        "early_stop": early_stop,
        "partner_mode": mode.name(),
        "support_state_requested": support_state_mode.name(),
        "support_state_backend": support_state_backend,
        "support_state_fallback_reason": support_state_fallback_reason,
        "support_state_initialization_ns": stats.support_state_initialization_ns,
        "support_state_index_bytes": stats.support_state_index_bytes,
        "support_state_record_bytes": stats.support_state_record_bytes,
        "support_state_live_records": stats.support_state_live_records,
        "root_settlement_order": root_settlement_order,
        "connected_supports_settled": connected_support_count,
        "tentative_supports_remaining": tentative_supports_remaining,
        "legal_pairs_generated": stats.legal_pairs_generated,
        "candidate_relaxations": stats.candidate_relaxations,
        "connected_supports": connected_supports,
        "all_connected_supports_settled": if exhaustive { json!(true) } else { Value::Null },
        "maximum_scaled_cardinality_bits": case.maximum_scaled_card_bits,
        "maximum_intermediate_dp_label_bits": maximum_bits,
        "rational_scale": case.scale.to_string(),
        "preparation_ns": case.preparation_ns,
        "optimizer_wall_ns": started.elapsed().as_nanos(),
        "state_initialization_ns": state_initialization_ns,
        "search_core_ns": search_core_ns,
        "search_plus_initialization_ns": search_core_ns
            .map(|search_ns| state_initialization_ns + search_ns),
        "algorithm_pre_reconstruction_ns": algorithm_pre_reconstruction_ns,
        "complete_algorithm_ns": complete_algorithm_ns,
        "teardown_ns": teardown_ns,
        "complete_algorithm_with_teardown_ns": complete_algorithm_with_teardown_ns,
        "reconstruction_ns": reconstruction_ns,
        "validation_ns": null,
        "plan_valid": false,
        "value": null,
        "normalized_value": null,
        "root_cardinality": null,
        "plan": null,
        "plan_internal_nodes": null,
        "root_prefix_events": if capture_trace { json!(root_prefix_events) } else { Value::Null },
        "root_prefix_candidates": if capture_trace { json!(root_prefix_candidates.iter().map(|(p,a,b,c)| json!([p,a,b,c])).collect::<Vec<_>>()) } else { Value::Null },
        "settled_history": if capture_trace { json!(settled_history.iter().map(|(s,c)| json!([s,c])).collect::<Vec<_>>()) } else { Value::Null },
        "generated_pairs": if capture_pairs { json!(generated_pairs.iter().map(|(a,b)| [a,b]).collect::<Vec<_>>()) } else { Value::Null },
        "bitmap_index_retained_bytes": bitmap_index_retained_bytes,
        "bitmap_id_word_count": bitmap_id_word_count,
        "stats": if instrument { stats_json(&stats, bitmap_counters) } else { Value::Null },
    });
    if let Some((blocked, quick, seeded)) = bound_stats {
        result["bound_pruned"] = json!(blocked);
        result["bound_fast"] = json!(quick);
        result["bound_seeded"] = json!(seeded);
    }
    if let Some((plan, normalized, optimum, root_card, _)) = solution {
        let validation_started = Instant::now();
        let validated = validate_plan(case, &plan)?;
        result["validation_ns"] = json!(validation_started.elapsed().as_nanos());
        if validated.scaled_cost != optimum {
            return Err(format!(
                "Best-First root restoration mismatch: validated {}, normalized+root {}",
                validated.scaled_cost, optimum
            ));
        }
        let (_, value) = exact_result_fields(case, &optimum);
        let (_, normalized_value) = exact_result_fields(case, &normalized);
        let (_, root_cardinality) = exact_result_fields(case, root_card.borrow());
        result["value"] = json!(value);
        result["normalized_value"] = json!(normalized_value);
        result["root_cardinality"] = json!(root_cardinality);
        result["plan"] = plan.to_json();
        result["plan_valid"] = json!(validated.root_mask == full);
        result["plan_internal_nodes"] = json!(validated.internal_nodes);
    }
    result["optimizer_wall_ns"] = json!(started.elapsed().as_nanos());
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::super::model::InputCase;
    use super::*;

    fn entry(
        cost: u32,
        size: u32,
        support: Mask,
        sequence: u64,
        version: u64,
        order: HeapOrder,
    ) -> HeapEntry {
        HeapEntry {
            cost: BigUint::from(cost),
            size,
            support,
            sequence,
            version,
            order,
        }
    }

    #[test]
    fn dense_index_eligibility_respects_budget_and_support_density() {
        assert_eq!(
            dense_index_dimensions(16, Some(33_590)),
            Ok(DenseIndexDimensions {
                slots: 65_536,
                bytes: 262_144,
            })
        );
        assert_eq!(
            dense_index_dimensions(13, Some(7_823)),
            Ok(DenseIndexDimensions {
                slots: 8_192,
                bytes: 32_768,
            })
        );
        assert_eq!(
            dense_index_dimensions(16, Some(3_120)),
            Ok(DenseIndexDimensions {
                slots: 65_536,
                bytes: 262_144,
            })
        );
        assert_eq!(
            dense_index_dimensions(16, Some(3_071)),
            Err(DenseFallbackReason::SparseSupportEstimate)
        );
        assert_eq!(
            dense_index_dimensions(19, Some(3_616)),
            Err(DenseFallbackReason::SparseSupportEstimate)
        );
        assert_eq!(
            dense_index_dimensions(20, Some(210)),
            Err(DenseFallbackReason::SparseSupportEstimate)
        );
        assert_eq!(
            dense_index_dimensions(25, Some(10_000_000)),
            Err(DenseFallbackReason::IndexBudgetExceeded)
        );
        assert_eq!(
            dense_index_dimensions(16, None),
            Err(DenseFallbackReason::MissingSupportEstimate)
        );
        assert_eq!(
            dense_index_dimensions(16, Some(15)),
            Err(DenseFallbackReason::InvalidSupportEstimate)
        );
        for n in [usize::BITS as usize, Mask::BITS as usize] {
            assert_eq!(
                dense_index_dimensions(n, Some(n)),
                Err(DenseFallbackReason::UnsupportedRelationCount)
            );
        }
    }

    #[test]
    fn dense_backend_rejects_masks_outside_its_index() {
        let dimensions = dense_index_dimensions(4, Some(10)).unwrap();
        let states = DenseSupportStates::try_new(dimensions).unwrap();
        assert!(states.slot(Mask::from(1u8) << 4).is_err());
        assert!(states.slot(Mask::from(1u8) << (Mask::BITS - 1)).is_err());
    }

    #[test]
    fn bitmap_partners_preserve_high_bits_across_id_words() {
        let n = Mask::BITS as usize;
        let mut index = SettledBitmapIndex::new(n, false);
        let bit = |vertex: usize| Mask::from(1u8) << vertex;
        for vertex in 0..n {
            assert_eq!(index.add(bit(vertex)).unwrap(), vertex);
        }
        let highest = bit(n - 1);
        let disjoint = highest | bit(1);
        let overlap = highest | bit(n - 2);
        assert_eq!(index.add(disjoint).unwrap(), n);
        index.add(overlap).unwrap();
        assert_eq!(
            index.partners(highest, bit(0) | bit(n - 2)),
            vec![(n - 1, highest), (n, disjoint)]
        );
    }

    #[test]
    fn dense_backend_matches_hashmap_state_transitions() {
        fn assert_effects_match(reference: ParentStateEffect, experimental: ParentStateEffect) {
            assert_eq!(reference.change, experimental.change);
            assert_eq!(
                reference.access.map_lookup_equivalents,
                experimental.access.map_lookup_equivalents
            );
            assert_eq!(reference.map_updates, experimental.map_updates);
            assert_eq!(reference.inserted, experimental.inserted);
            assert_eq!(reference.updated, experimental.updated);
        }

        let dimensions = dense_index_dimensions(4, Some(10)).unwrap();
        let mut reference = HashMapSupportStates::default();
        let mut experimental = DenseSupportStates::try_new(dimensions).unwrap();
        for support in [1, 2, 3, 4, 5, 6] {
            assert_eq!(
                reference.seed(support).unwrap(),
                StateAccessCount::default()
            );
            let dense_access = experimental.seed(support).unwrap();
            assert_eq!(dense_access.map_lookup_equivalents, 0);
            assert_eq!(dense_access.dense_mask_index_accesses, 2);
            assert_eq!(dense_access.dense_state_record_accesses, 1);
        }

        let initial = BigUint::from(10_u8);
        let map_effect = reference.update_parent(7, &initial, (3, 4)).unwrap();
        let dense_effect = experimental.update_parent(7, &initial, (3, 4)).unwrap();
        assert_effects_match(map_effect, dense_effect);
        assert_eq!(
            map_effect.change,
            ParentStateChange::Improved {
                version: 1,
                was_new: true
            }
        );
        assert_eq!(map_effect.access.map_lookup_equivalents, 3);

        let equal = BigUint::from(10_u8);
        let map_effect = reference.update_parent(7, &equal, (2, 5)).unwrap();
        let dense_effect = experimental.update_parent(7, &equal, (2, 5)).unwrap();
        assert_effects_match(map_effect, dense_effect);
        assert_eq!(map_effect.change, ParentStateChange::TentativeEqual);
        assert!(map_effect.updated);

        let worse = BigUint::from(11_u8);
        let map_effect = reference.update_parent(7, &worse, (1, 6)).unwrap();
        let dense_effect = experimental.update_parent(7, &worse, (1, 6)).unwrap();
        assert_effects_match(map_effect, dense_effect);
        assert_eq!(map_effect.change, ParentStateChange::TentativeWorse);
        assert_eq!(map_effect.access.map_lookup_equivalents, 2);

        let map_queue = reference.queue_state(7).unwrap();
        let dense_queue = experimental.queue_state(7).unwrap();
        assert_eq!(map_queue.is_settled, dense_queue.is_settled);
        assert_eq!(map_queue.version, dense_queue.version);
        assert_eq!(map_queue.access.map_lookup_equivalents, 2);
        assert_eq!(
            map_queue.access.map_lookup_equivalents,
            dense_queue.access.map_lookup_equivalents
        );

        let cost = BigUint::from(10_u8);
        reference.settle(7, &cost).unwrap();
        experimental.settle(7, &cost).unwrap();
        assert_eq!(
            reference.is_settled(7).unwrap().value,
            experimental.is_settled(7).unwrap().value
        );
        assert_eq!(
            reference.settled_label(7).unwrap().value,
            experimental.settled_label(7).unwrap().value
        );

        let map_effect = reference.update_parent(7, &cost, (1, 6)).unwrap();
        let dense_effect = experimental.update_parent(7, &cost, (1, 6)).unwrap();
        assert_effects_match(map_effect, dense_effect);
        assert_eq!(map_effect.change, ParentStateChange::SettledEqual);
        assert_eq!(map_effect.access.map_lookup_equivalents, 2);

        let lower_pair = (1, 6);
        let map_effect = reference.update_parent(7, &cost, lower_pair).unwrap();
        let dense_effect = experimental.update_parent(7, &cost, lower_pair).unwrap();
        assert_effects_match(map_effect, dense_effect);
        assert_eq!(reference.split(7).value, experimental.split(7).value);
        assert_eq!(reference.settled_len(), experimental.settled_len());
    }

    #[test]
    fn descending_size_heap_orders_cost_then_size_then_deterministic_ties() {
        assert_eq!(
            ScheduleMode::CostDescSize.heap_order(),
            HeapOrder::CostFirstDescSize
        );
        let mut queue = BinaryHeap::new();
        queue.extend([
            entry(1, 2, 8, 3, 1, HeapOrder::CostFirstDescSize),
            entry(1, 3, 16, 2, 1, HeapOrder::CostFirstDescSize),
            entry(1, 3, 2, 9, 1, HeapOrder::CostFirstDescSize),
            entry(2, 4, 1, 0, 1, HeapOrder::CostFirstDescSize),
            entry(1, 3, 2, 4, 2, HeapOrder::CostFirstDescSize),
            entry(1, 3, 2, 4, 1, HeapOrder::CostFirstDescSize),
        ]);

        let popped = std::iter::from_fn(|| queue.pop())
            .map(|entry| {
                (
                    entry.cost,
                    entry.size,
                    entry.support,
                    entry.sequence,
                    entry.version,
                )
            })
            .collect::<Vec<_>>();
        let expected = vec![
            (BigUint::from(1_u8), 3, 2, 4, 1),
            (BigUint::from(1_u8), 3, 2, 4, 2),
            (BigUint::from(1_u8), 3, 2, 9, 1),
            (BigUint::from(1_u8), 3, 16, 2, 1),
            (BigUint::from(1_u8), 2, 8, 3, 1),
            (BigUint::from(2_u8), 4, 1, 0, 1),
        ];
        assert_eq!(popped, expected);
    }

    #[test]
    fn canonical_cost_heap_keeps_ascending_size_tiebreak() {
        let mut queue = BinaryHeap::new();
        queue.extend([
            entry(1, 3, 2, 0, 1, HeapOrder::CostFirst),
            entry(1, 2, 4, 1, 1, HeapOrder::CostFirst),
            entry(2, 1, 1, 2, 1, HeapOrder::CostFirst),
        ]);
        let popped = std::iter::from_fn(|| queue.pop())
            .map(|entry| (entry.cost, entry.size, entry.support))
            .collect::<Vec<_>>();
        assert_eq!(
            popped,
            vec![
                (BigUint::from(1_u8), 2, 4),
                (BigUint::from(1_u8), 3, 2),
                (BigUint::from(2_u8), 1, 1),
            ]
        );
    }

    #[test]
    fn timing_fields_separate_initialization_from_certified_search() {
        let input = InputCase {
            name: "timing-pair".to_string(),
            n: 2,
            m: 1,
            edges: vec![[0, 1]],
            cards: [
                (1, "11".to_string().into()),
                (2, "19".to_string().into()),
                (3, "23".to_string().into()),
            ]
            .into_iter()
            .collect(),
            connected_support_count: Some(3),
            ..InputCase::default()
        };
        let case = PreparedCase::prepare(input).unwrap();
        let result = run_best_first(
            &case,
            PartnerMode::Bitmap,
            ScheduleMode::CostHeap,
            true,
            None,
            false,
            false,
            false,
            SupportStateMode::Dense,
            false,
        )
        .unwrap();

        assert_eq!(result["status"], "optimal");
        let initialization_ns = result["state_initialization_ns"].as_u64().unwrap();
        let search_core_ns = result["search_core_ns"].as_u64().unwrap();
        assert_eq!(
            result["search_plus_initialization_ns"],
            initialization_ns + search_core_ns
        );
        assert!(result["optimizer_wall_ns"].as_u64().unwrap() >= search_core_ns);
    }
}

fn stats_json(stats: &BestFirstStats, bitmap: Option<BitmapCounters>) -> Value {
    json!({
        "supports_settled": stats.supports_settled,
        "legal_pairs_generated": stats.legal_pairs_generated,
        "candidate_relaxations": stats.candidate_relaxations,
        "scan_partner_checks": stats.scan_partner_checks,
        "disjointness_checks": stats.disjointness_checks,
        "disjointness_rejections": stats.disjointness_rejections,
        "crossing_checks": stats.crossing_checks,
        "crossing_rejections": stats.crossing_rejections,
        "heap_pushes": stats.heap_pushes,
        "heap_pops": stats.heap_pops,
        "stale_heap_pops": stats.stale_heap_pops,
        "successful_value_improvements": stats.successful_value_improvements,
        "equal_cost_relaxations": stats.equal_cost_relaxations,
        "worse_relaxations": stats.worse_relaxations,
        "relaxations_to_settled_supports": stats.relaxations_to_settled_supports,
        "bitmap_queries": bitmap.map(|index| index.query_count),
        "bitmap_word_operations": bitmap.map(|index| index.word_operations),
        "bitmap_membership_updates": bitmap.map(|index| index.membership_updates),
        "bitmap_partner_ids_returned": bitmap.map(|index| index.returned_ids),
        "numeric_additions": stats.numeric_additions,
        "exact_integer_comparisons": stats.exact_integer_comparisons,
        "support_map_lookups": stats.support_map_lookups,
        "support_map_lookups_avoided": stats.support_map_lookups_avoided,
        "support_map_updates": stats.support_map_updates,
        "dense_mask_index_accesses": stats.dense_mask_index_accesses,
        "dense_state_record_accesses": stats.dense_state_record_accesses,
        "state_insertions": stats.state_insertions,
        "state_updates": stats.state_updates,
        "reconstruction_map_lookups": stats.reconstruction_map_lookups,
        "reconstruction_map_lookups_avoided": stats.reconstruction_map_lookups_avoided,
        "support_state_initialization_ns": stats.support_state_initialization_ns,
        "support_state_index_bytes": stats.support_state_index_bytes,
        "support_state_record_bytes": stats.support_state_record_bytes,
        "support_state_live_records": stats.support_state_live_records,
        "cardinality_evaluations": stats.cardinality_evaluations,
        "cardinality_oracle_calls": stats.cardinality_evaluations,
        "bucket_pushes": stats.bucket_pushes,
        "bucket_pops": stats.bucket_pops,
        "bucket_sort_operations": stats.bucket_sort_operations,
        "bucket_sort_items": stats.bucket_sort_items,
        "partner_discovery_ns": stats.partner_discovery_ns,
        "candidate_relaxation_ns": stats.candidate_relaxation_ns,
        "scheduling_ns": stats.scheduling_ns,
        "support_state_update_ns": stats.support_state_update_ns,
        "maximum_tentative_supports": stats.maximum_tentative_supports,
    })
}
