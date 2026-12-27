use super::cardinality::CardinalityOracle;
use super::model::{
    exact_result_fields, reconstruct, validate_plan, Mask, PreparedCase, SearchDeadline,
};
pub(crate) use crate::search_modes::TieOrder;
use num_bigint::BigUint;
use num_traits::Zero;
use serde_json::{json, Value};
use std::borrow::Borrow;
use std::cmp::Ordering;
use std::collections::{hash_map::Entry, BinaryHeap, HashMap};
use std::sync::Arc;
use std::time::{Duration, Instant};

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct Partition {
    blocks: Vec<Mask>,
}

struct TraceCapture {
    limit: usize,
    written: usize,
    truncated: bool,
}

impl TraceCapture {
    fn new(limit: usize) -> Self {
        Self {
            limit,
            written: 0,
            truncated: false,
        }
    }

    #[inline]
    fn enabled(&self) -> bool {
        self.limit > 0 && self.written < self.limit
    }

    fn emit(&mut self, event: impl FnOnce() -> Value) {
        if self.limit == 0 {
            return;
        }
        if self.written < self.limit {
            let mut event = event();
            event["trace_index"] = json!(self.written);
            eprintln!("R153TRACE {event}");
            self.written += 1;
        } else {
            self.truncated = true;
        }
    }
}

impl Partition {
    fn initial(relation_count: usize) -> Self {
        Self {
            blocks: (0..relation_count)
                .map(|relation| Mask::from(1u8) << relation)
                .collect(),
        }
    }

    fn merge(&self, left_index: usize, right_index: usize, joined: Mask) -> Self {
        let mut blocks = Vec::with_capacity(self.blocks.len() - 1);
        for (index, &block) in self.blocks.iter().enumerate() {
            if index == left_index {
                continue;
            }
            blocks.push(if index == right_index { joined } else { block });
        }
        blocks.sort_unstable();
        Self { blocks }
    }
}

#[derive(Clone)]
struct StateRecord {
    cost: BigUint,
    parent: Option<Arc<Partition>>,
    merge: Option<(Mask, Mask)>,
    // This is path metadata, deliberately not part of Partition identity.
    marked: Mask,
    version: u64,
    settled: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct HeapEntry {
    cost: BigUint,
    sequence: u64,
    version: u64,
    partition: Arc<Partition>,
    tie_order: TieOrder,
}

impl Ord for HeapEntry {
    fn cmp(&self, other: &Self) -> Ordering {
        other
            .cost
            .cmp(&self.cost)
            .then_with(|| match self.tie_order {
                TieOrder::Fifo => other.sequence.cmp(&self.sequence),
                TieOrder::Lifo => self.sequence.cmp(&other.sequence),
                TieOrder::PartitionAscending => other
                    .partition
                    .blocks
                    .cmp(&self.partition.blocks)
                    .then_with(|| other.sequence.cmp(&self.sequence)),
            })
    }
}

impl PartialOrd for HeapEntry {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

#[derive(Default)]
struct PartitionBu0Stats {
    partitions_settled: u64,
    partitions_expanded: u64,
    successor_pairs_considered: u64,
    symmetry_pruned_pairs: u64,
    crossing_edge_tests: u64,
    successors_generated: u64,
    duplicate_successors: u64,
    rejected_duplicate_successors: u64,
    equal_cost_duplicate_states: u64,
    higher_cost_duplicate_states: u64,
    improved_duplicate_states: u64,
    goal_states_discovered: u64,
    goal_states_settled: u64,
    heap_pushes: u64,
    heap_pops: u64,
    stale_heap_pops: u64,
    decrease_key_requeues: u64,
    cardinality_value_queries: u64,
    exact_cost_additions: u64,
    maximum_frontier_size: usize,
}

fn update_frontier_peak(stats: &mut PartitionBu0Stats, frontier_len: usize, instrument: bool) {
    if instrument {
        stats.maximum_frontier_size = stats.maximum_frontier_size.max(frontier_len);
    }
}

fn reconstruct_partition_path(
    states: &HashMap<Arc<Partition>, StateRecord>,
    goal: &Arc<Partition>,
    initial: &Partition,
    full: Mask,
) -> Result<HashMap<Mask, (Mask, Mask)>, String> {
    let mut splits = HashMap::with_capacity(goal.blocks.len());
    let mut current = Arc::clone(goal);
    loop {
        let record = states
            .get(current.as_ref())
            .ok_or_else(|| "partition predecessor chain references an unknown state".to_string())?;
        let Some(parent) = &record.parent else {
            break;
        };
        let (left, right) = record
            .merge
            .ok_or_else(|| "partition predecessor is missing its merge pair".to_string())?;
        if left & right != 0 || left | right == 0 {
            return Err("partition predecessor contains an invalid merge pair".to_string());
        }
        let joined = left | right;
        if splits.insert(joined, (left, right)).is_some() {
            return Err(format!(
                "partition predecessor chain repeats support {joined}"
            ));
        }
        current = Arc::clone(parent);
    }
    if current.as_ref() != initial {
        return Err("partition predecessor chain does not end at the singleton state".to_string());
    }
    if goal.blocks.as_slice() != [full] {
        return Err("search goal is not the full relation support".to_string());
    }
    Ok(splits)
}

fn stats_json(stats: &PartitionBu0Stats, unique_partitions_reached: usize) -> Value {
    json!({
        "state_identity": "sorted connected-component partition; last-merge marker excluded",
        "unique_partition_states_reached": unique_partitions_reached,
        "partitions_settled": stats.partitions_settled,
        "partitions_expanded": stats.partitions_expanded,
        "successor_pairs_considered": stats.successor_pairs_considered,
        "symmetry_pruned_pairs": stats.symmetry_pruned_pairs,
        "crossing_edge_tests": stats.crossing_edge_tests,
        "successors_generated": stats.successors_generated,
        "duplicate_successors": stats.duplicate_successors,
        "rejected_duplicate_successors": stats.rejected_duplicate_successors,
        "equal_cost_duplicate_states": stats.equal_cost_duplicate_states,
        "higher_cost_duplicate_states": stats.higher_cost_duplicate_states,
        "improved_duplicate_states": stats.improved_duplicate_states,
        "goal_states_discovered": stats.goal_states_discovered,
        "goal_states_settled": stats.goal_states_settled,
        "heap_pushes": stats.heap_pushes,
        "heap_pops": stats.heap_pops,
        "stale_heap_pops": stats.stale_heap_pops,
        "decrease_key_requeues": stats.decrease_key_requeues,
        "cardinality_value_queries": stats.cardinality_value_queries,
        "cardinality_oracle_calls": stats.cardinality_value_queries,
        "exact_cost_additions": stats.exact_cost_additions,
        "maximum_frontier_size": stats.maximum_frontier_size,
    })
}

/// Run exact Dijkstra search over Mutable's BottomUpComplete partition states.
pub fn run_partition_bu0<O: CardinalityOracle>(
    case: &PreparedCase<O>,
    timeout: Option<Duration>,
    instrument: bool,
    tie_order: TieOrder,
    trace_limit: usize,
) -> Result<Value, String> {
    let started = Instant::now();
    let mut deadline = SearchDeadline::new(started, timeout);
    let graph = &case.graph;
    let initial = Arc::new(Partition::initial(graph.n));
    let mut states = HashMap::<Arc<Partition>, StateRecord>::with_capacity(graph.n);
    let mut heap = BinaryHeap::<HeapEntry>::with_capacity(1);
    let mut stats = PartitionBu0Stats::default();
    let mut trace = TraceCapture::new(trace_limit);
    let mut valid_pop_index = 0u64;

    states.insert(
        Arc::clone(&initial),
        StateRecord {
            cost: BigUint::zero(),
            parent: None,
            merge: None,
            marked: 1,
            version: 0,
            settled: false,
        },
    );
    heap.push(HeapEntry {
        cost: BigUint::zero(),
        sequence: 0,
        version: 0,
        partition: Arc::clone(&initial),
        tie_order,
    });
    trace.emit(|| {
        json!({
            "event": "new_state",
            "partition": &initial.blocks,
            "g": "0",
            "mark": 1,
            "duplicate": "new"
        })
    });
    if instrument {
        stats.heap_pushes = 1;
        stats.maximum_frontier_size = 1;
    }
    let search_started = Instant::now();
    let state_initialization_ns = search_started.duration_since(started).as_nanos();

    let mut sequence = 1u64;
    let mut timeout_hit = false;
    let mut goal: Option<(Arc<Partition>, BigUint)> = None;

    'search: loop {
        if deadline.expired() {
            timeout_hit = true;
            break;
        }
        let Some(popped) = heap.pop() else {
            break;
        };
        if instrument {
            stats.heap_pops += 1;
        }

        let Some(record) = states.get_mut(popped.partition.as_ref()) else {
            return Err("priority queue references an unknown partition".to_string());
        };
        if record.settled || record.version != popped.version {
            if instrument {
                stats.stale_heap_pops += 1;
            }
            continue;
        }
        debug_assert_eq!(record.cost, popped.cost);
        record.settled = true;
        let current_cost = record.cost.clone();
        let marked = record.marked;
        if instrument {
            stats.partitions_settled += 1;
        }
        if trace.enabled() {
            valid_pop_index += 1;
        }
        trace.emit(|| {
            json!({
                "event": "valid_pop",
                "pop_index": valid_pop_index,
                "queue_sequence": popped.sequence,
                "partition": &popped.partition.blocks,
                "g": current_cost.to_string(),
                "mark": marked,
                "goal": popped.partition.blocks.len() == 1
            })
        });

        if popped.partition.blocks.len() == 1 {
            if popped.partition.blocks[0] != graph.full {
                return Err("single-block partition does not cover all relations".to_string());
            }
            if instrument {
                stats.goal_states_settled += 1;
            }
            goal = Some((Arc::clone(&popped.partition), current_cost));
            break;
        }
        if instrument {
            stats.partitions_expanded += 1;
        }

        let blocks = &popped.partition.blocks;
        for left_index in 0..blocks.len() {
            for right_index in left_index + 1..blocks.len() {
                if deadline.expired() {
                    timeout_hit = true;
                    break 'search;
                }
                let left = blocks[left_index];
                let right = blocks[right_index];
                if instrument {
                    stats.successor_pairs_considered += 1;
                }
                if right < marked {
                    if instrument {
                        stats.symmetry_pruned_pairs += 1;
                    }
                    trace.emit(|| {
                        json!({
                            "event": "mark_skip",
                            "pop_index": valid_pop_index,
                            "partition": &popped.partition.blocks,
                            "g": current_cost.to_string(),
                            "mark": marked,
                            "pair": [left, right]
                        })
                    });
                    continue;
                }
                if instrument {
                    stats.crossing_edge_tests += 1;
                }
                if !graph.crossing(left, right) {
                    trace.emit(|| {
                        json!({
                            "event": "noncrossing_skip",
                            "pop_index": valid_pop_index,
                            "partition": &popped.partition.blocks,
                            "g": current_cost.to_string(),
                            "mark": marked,
                            "pair": [left, right]
                        })
                    });
                    continue;
                }

                let joined = left | right;
                let mut next_cost = current_cost.clone();
                if joined != graph.full {
                    if instrument {
                        stats.cardinality_value_queries += 1;
                    }
                    next_cost += case.card(joined)?.borrow();
                    if instrument {
                        stats.exact_cost_additions += 1;
                    }
                }
                if instrument {
                    stats.successors_generated += 1;
                    if joined == graph.full {
                        stats.goal_states_discovered += 1;
                    }
                }

                let next_partition =
                    Arc::new(popped.partition.merge(left_index, right_index, joined));
                let mut queue_version = None;
                let mut duplicate_status = "new";
                let mut previous_cost = None;
                let mut previous_mark = None;
                let mut previous_settled = false;
                match states.entry(Arc::clone(&next_partition)) {
                    Entry::Vacant(entry) => {
                        entry.insert(StateRecord {
                            cost: next_cost.clone(),
                            parent: Some(Arc::clone(&popped.partition)),
                            merge: Some((left, right)),
                            marked: joined,
                            version: 0,
                            settled: false,
                        });
                        queue_version = Some(0);
                    }
                    Entry::Occupied(mut entry) => {
                        if instrument {
                            stats.duplicate_successors += 1;
                        }
                        let record = entry.get_mut();
                        if trace.enabled() {
                            previous_cost = Some(record.cost.to_string());
                            previous_mark = Some(record.marked);
                            previous_settled = record.settled;
                        }
                        if record.settled {
                            if instrument || trace.enabled() {
                                match next_cost.cmp(&record.cost) {
                                    Ordering::Less => {
                                        return Err(
                                            "a settled partition received a lower exact cost"
                                                .to_string(),
                                        )
                                    }
                                    Ordering::Equal => {
                                        duplicate_status = "equal_duplicate";
                                        if instrument {
                                            stats.equal_cost_duplicate_states += 1;
                                        }
                                    }
                                    Ordering::Greater => {
                                        duplicate_status = "higher_duplicate";
                                        if instrument {
                                            stats.higher_cost_duplicate_states += 1;
                                        }
                                    }
                                }
                            } else {
                                debug_assert!(next_cost >= record.cost);
                            }
                            if instrument {
                                stats.rejected_duplicate_successors += 1;
                            }
                        } else {
                            match next_cost.cmp(&record.cost) {
                                Ordering::Less => {
                                    duplicate_status = "improved";
                                    record.cost = next_cost.clone();
                                    record.parent = Some(Arc::clone(&popped.partition));
                                    record.merge = Some((left, right));
                                    // Mutable's decrease_g updates cost/parent, not the mark.
                                    record.version =
                                        record.version.checked_add(1).ok_or_else(|| {
                                            "partition queue version overflow".to_string()
                                        })?;
                                    queue_version = Some(record.version);
                                    if instrument {
                                        stats.improved_duplicate_states += 1;
                                        stats.decrease_key_requeues += 1;
                                    }
                                }
                                order => {
                                    if instrument || trace.enabled() {
                                        if order == Ordering::Equal {
                                            duplicate_status = "equal_duplicate";
                                            if instrument {
                                                stats.equal_cost_duplicate_states += 1;
                                            }
                                        } else {
                                            duplicate_status = "higher_duplicate";
                                            if instrument {
                                                stats.higher_cost_duplicate_states += 1;
                                            }
                                        }
                                    }
                                    if instrument {
                                        stats.rejected_duplicate_successors += 1;
                                    }
                                }
                            }
                        }
                    }
                }
                if trace.enabled() {
                    let stored_record = states
                        .get(next_partition.as_ref())
                        .ok_or_else(|| "successor state disappeared after insertion".to_string())?;
                    trace.emit(|| {
                        json!({
                            "event": "successor",
                            "pop_index": valid_pop_index,
                            "parent_partition": &popped.partition.blocks,
                            "parent_g": current_cost.to_string(),
                            "parent_mark": marked,
                            "pair": [left, right],
                            "joined": joined,
                            "partition": &next_partition.blocks,
                            "candidate_g": next_cost.to_string(),
                            "candidate_mark": joined,
                            "duplicate": duplicate_status,
                            "previous_g": previous_cost,
                            "previous_mark": previous_mark,
                            "previous_settled": previous_settled,
                            "stored_g": stored_record.cost.to_string(),
                            "stored_mark": stored_record.marked
                        })
                    });
                }

                if let Some(version) = queue_version {
                    heap.push(HeapEntry {
                        cost: next_cost,
                        sequence,
                        version,
                        partition: next_partition,
                        tie_order,
                    });
                    sequence = sequence
                        .checked_add(1)
                        .ok_or_else(|| "priority queue insertion sequence overflow".to_string())?;
                    if instrument {
                        stats.heap_pushes += 1;
                        update_frontier_peak(&mut stats, heap.len(), true);
                    }
                }
            }
        }
    }

    let scored_at = Instant::now();
    let search_core_ns = scored_at.duration_since(search_started).as_nanos();
    let algorithm_pre_reconstruction_ns = scored_at.duration_since(started).as_nanos();
    let Some((goal, goal_cost)) = goal else {
        let status = if timeout_hit {
            "timeout"
        } else {
            "exhausted-without-root"
        };
        return Ok(json!({
            "algorithm": "partition-bu0",
            "status": status,
            "optimal": false,
            "case": case.name,
            "n": graph.n,
            "m": graph.m,
            "counters_instrumented": instrument,
            "cardinality_mode": O::MODE,
            "cardinality_rows": case.cardinality_rows(),
            "tie_order": tie_order.name(),
            "trace_limit": trace.limit,
            "trace_events_written": trace.written,
            "trace_truncated": trace.truncated,
            "state_initialization_ns": state_initialization_ns,
            "search_core_ns": search_core_ns,
            "search_plus_initialization_ns": algorithm_pre_reconstruction_ns,
            "algorithm_pre_reconstruction_ns": algorithm_pre_reconstruction_ns,
            "reconstruction_ns": null,
            "teardown_ns": null,
            "complete_algorithm_ns": null,
            "complete_algorithm_with_teardown_ns": null,
            "validation_ns": null,
            "optimizer_wall_ns": started.elapsed().as_nanos(),
            "value": null,
            "normalized_value": null,
            "root_cardinality": null,
            "plan": null,
            "plan_valid": false,
            "plan_internal_nodes": null,
            "unique_partition_states_reached": if instrument { json!(states.len()) } else { Value::Null },
            "stats": if instrument { stats_json(&stats, states.len()) } else { Value::Null },
        }));
    };

    let splits = reconstruct_partition_path(&states, &goal, &initial, graph.full)?;
    let plan = reconstruct(&splits, graph.full)?;
    let root_cardinality = (graph.n > 1).then(|| case.card(graph.full)).transpose()?;
    let optimum = match &root_cardinality {
        Some(root) => &goal_cost + root.borrow(),
        None => goal_cost.clone(),
    };
    let teardown_started = Instant::now();
    let reconstruction_ns = teardown_started.duration_since(scored_at).as_nanos();
    let states_len = states.len();
    drop(splits);
    drop(initial);
    drop(goal);
    drop(heap);
    drop(states);
    let teardown_ns = teardown_started.elapsed().as_nanos();
    let complete_algorithm_ns = algorithm_pre_reconstruction_ns + reconstruction_ns;
    let complete_algorithm_with_teardown_ns = complete_algorithm_ns + teardown_ns;
    if instrument && graph.n > 1 {
        stats.cardinality_value_queries += 1;
    }

    let validation_started = Instant::now();
    let validated = validate_plan(case, &plan)?;
    if validated.scaled_cost != optimum {
        return Err(format!(
            "partition-bu0 root restoration mismatch: validated {}, normalized+root {}",
            validated.scaled_cost, optimum
        ));
    }
    let validation_ns = validation_started.elapsed().as_nanos();
    let (_, value) = exact_result_fields(case, &optimum);
    let (_, normalized_value) = exact_result_fields(case, &goal_cost);
    let root_cardinality_value = root_cardinality
        .as_ref()
        .map(|root| exact_result_fields(case, root.borrow()).1);

    Ok(json!({
        "algorithm": "partition-bu0",
        "status": "optimal",
        "optimal": true,
        "case": case.name,
        "n": graph.n,
        "m": graph.m,
        "counters_instrumented": instrument,
        "cardinality_mode": O::MODE,
        "cardinality_rows": case.cardinality_rows(),
        "state_initialization_ns": state_initialization_ns,
        "search_core_ns": search_core_ns,
        "search_plus_initialization_ns": state_initialization_ns + search_core_ns,
        "algorithm_pre_reconstruction_ns": algorithm_pre_reconstruction_ns,
        "reconstruction_ns": reconstruction_ns,
        "teardown_ns": teardown_ns,
        "complete_algorithm_ns": complete_algorithm_ns,
        "complete_algorithm_with_teardown_ns": complete_algorithm_with_teardown_ns,
        "validation_ns": validation_ns,
        "optimizer_wall_ns": started.elapsed().as_nanos(),
        "value": value,
        "normalized_value": normalized_value,
        "root_cardinality": root_cardinality_value,
        "plan": plan.to_json(),
        "plan_valid": validated.root_mask == graph.full,
        "plan_internal_nodes": validated.internal_nodes,
        "unique_partition_states_reached": if instrument { json!(states_len) } else { Value::Null },
        "stats": if instrument { stats_json(&stats, states_len) } else { Value::Null },
    }))
}

#[cfg(test)]
mod tests {
    use super::super::model::InputCase;
    use super::*;
    use std::collections::HashMap;

    fn prepare(name: &str, n: usize, edges: &[[usize; 2]], cards: &[(&str, &str)]) -> PreparedCase {
        let input = InputCase {
            name: name.to_string(),
            n,
            m: edges.len(),
            edges: edges.to_vec(),
            cards: cards
                .iter()
                .map(|(mask, value)| {
                    (
                        mask.parse::<Mask>().expect("valid test support mask"),
                        value.to_string().into(),
                    )
                })
                .collect::<HashMap<_, _>>(),
            connected_support_count: None,
            ..InputCase::default()
        };
        PreparedCase::prepare(input).expect("test case should be valid")
    }

    #[test]
    fn singleton_plan_has_zero_objective_even_with_nonzero_singleton_card() {
        let case = prepare("singleton", 1, &[], &[("1", "97")]);
        let result =
            run_partition_bu0(&case, None, true, TieOrder::Fifo, 0).expect("search should succeed");
        assert_eq!(result["status"], "optimal");
        assert_eq!(result["value"], "0");
        assert_eq!(result["normalized_value"], "0");
        assert_eq!(result["plan"], 0);
        assert_eq!(result["plan_internal_nodes"], 0);
        assert_eq!(result["stats"]["partitions_expanded"], 0);
    }

    #[test]
    fn two_relation_join_restores_only_the_root_charge() {
        let case = prepare(
            "pair",
            2,
            &[[0, 1]],
            &[("1", "11"), ("2", "19"), ("3", "23")],
        );
        let result =
            run_partition_bu0(&case, None, true, TieOrder::Fifo, 0).expect("search should succeed");
        assert_eq!(result["value"], "23");
        assert_eq!(result["normalized_value"], "0");
        assert_eq!(result["root_cardinality"], "23");
        assert_eq!(result["plan"], json!([0, 1]));
        assert_eq!(result["stats"]["goal_states_discovered"], 1);
        assert_eq!(result["stats"]["goal_states_settled"], 1);
    }

    #[test]
    fn path_three_uses_only_crossing_joins_and_restores_root_cost() {
        let case = prepare(
            "path3",
            3,
            &[[0, 1], [1, 2]],
            &[
                ("1", "2"),
                ("2", "3"),
                ("4", "5"),
                ("3", "2"),
                ("6", "1"),
                ("7", "7"),
            ],
        );
        let result =
            run_partition_bu0(&case, None, true, TieOrder::Fifo, 0).expect("search should succeed");
        assert_eq!(result["value"], "8");
        assert_eq!(result["normalized_value"], "1");
        assert_eq!(result["plan_valid"], true);
        assert_eq!(result["plan_internal_nodes"], 2);
        // Search terminates at the first settled goal, so the alternative
        // three-block state is not expanded after that goal is certified.
        assert_eq!(result["stats"]["successors_generated"], 3);
    }

    #[test]
    fn zero_cost_ties_still_terminate_at_an_exact_optimal_goal() {
        let case = prepare(
            "triangle-zero",
            3,
            &[[0, 1], [1, 2], [0, 2]],
            &[
                ("1", "0"),
                ("2", "0"),
                ("4", "0"),
                ("3", "0"),
                ("5", "0"),
                ("6", "0"),
                ("7", "0"),
            ],
        );
        let result =
            run_partition_bu0(&case, None, true, TieOrder::Fifo, 0).expect("search should succeed");
        assert_eq!(result["value"], "0");
        assert_eq!(result["normalized_value"], "0");
        assert_eq!(result["plan_valid"], true);
        assert_eq!(result["stats"]["goal_states_settled"], 1);
        assert!(result["stats"]["duplicate_successors"].as_u64().unwrap() > 0);
    }

    #[test]
    fn trace_capture_skips_event_construction_when_disabled_or_full() {
        let mut disabled = TraceCapture::new(0);
        let mut disabled_constructed = false;
        disabled.emit(|| {
            disabled_constructed = true;
            json!({})
        });
        assert!(!disabled_constructed);
        assert_eq!(disabled.written, 0);
        assert!(!disabled.truncated);

        let mut limited = TraceCapture::new(1);
        limited.emit(|| json!({"event": "first"}));
        let mut overflow_constructed = false;
        limited.emit(|| {
            overflow_constructed = true;
            json!({"event": "second"})
        });
        assert!(!overflow_constructed);
        assert_eq!(limited.written, 1);
        assert!(limited.truncated);
    }
}
