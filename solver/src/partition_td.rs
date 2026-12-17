use super::cardinality::CardinalityOracle;
use super::model::{
    exact_result_fields, reconstruct, validate_plan, Graph, Mask, PreparedCase, SearchDeadline,
};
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

impl Partition {
    fn initial(full: Mask) -> Self {
        Self { blocks: vec![full] }
    }

    fn split(&self, index: usize, left: Mask, right: Mask) -> Self {
        let mut blocks = Vec::with_capacity(self.blocks.len() + 1);
        for (block_index, &block) in self.blocks.iter().enumerate() {
            if block_index == index {
                blocks.push(left);
                blocks.push(right);
            } else {
                blocks.push(block);
            }
        }
        blocks.sort_unstable();
        Self { blocks }
    }

    fn first_non_singleton(&self) -> Option<(usize, Mask)> {
        self.blocks
            .iter()
            .enumerate()
            .find(|(_, support)| support.count_ones() > 1)
            .map(|(index, &support)| (index, support))
    }
}

#[derive(Clone)]
struct StateRecord {
    cost: BigUint,
    heuristic: BigUint,
    parent: Option<Arc<Partition>>,
    split: Option<(Mask, Mask)>,
    version: u64,
    settled: bool,
}

#[derive(Clone, Copy)]
enum TopDownHeuristic {
    Zero,
    Sum,
}

impl TopDownHeuristic {
    fn algorithm(self) -> &'static str {
        match self {
            Self::Zero => "partition-td0",
            Self::Sum => "partition-tdsum",
        }
    }

    fn label(self) -> &'static str {
        match self {
            Self::Zero => "zero",
            Self::Sum => "sum-support-cost",
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct HeapEntry {
    priority: BigUint,
    sequence: u64,
    version: u64,
    partition: Arc<Partition>,
}

impl Ord for HeapEntry {
    fn cmp(&self, other: &Self) -> Ordering {
        other
            .priority
            .cmp(&self.priority)
            .then_with(|| other.sequence.cmp(&self.sequence))
    }
}

impl PartialOrd for HeapEntry {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

#[derive(Default)]
struct PartitionTdStats {
    partitions_settled: u64,
    partitions_expanded: u64,
    connected_subsets_examined: u64,
    split_extensions_attempted: u64,
    legal_splits_generated: u64,
    duplicate_successors: u64,
    rejected_duplicate_successors: u64,
    improved_duplicate_states: u64,
    goal_states_discovered: u64,
    goal_states_settled: u64,
    heuristic_evaluations: u64,
    heuristic_support_terms: u64,
    heuristic_cost_additions: u64,
    priority_additions: u64,
    cardinality_value_queries: u64,
    exact_cost_additions: u64,
    heap_pushes: u64,
    heap_pops: u64,
    stale_heap_pops: u64,
    decrease_key_requeues: u64,
    maximum_frontier_size: usize,
    split_enumeration_ns: u128,
    heuristic_evaluation_ns: u128,
}

fn update_frontier_peak(stats: &mut PartitionTdStats, frontier_len: usize, instrument: bool) {
    if instrument {
        stats.maximum_frontier_size = stats.maximum_frontier_size.max(frontier_len);
    }
}

/// Enumerate each unordered split of a connected support into two connected supports once.
/// This is the AGaT frontier/exclusion traversal with a direct exact connectivity test for
/// the complement; the anchored side contains the least relation bit.
fn connected_splits(
    graph: &Graph,
    support: Mask,
    deadline: &mut SearchDeadline,
    stats: &mut PartitionTdStats,
    instrument: bool,
) -> Result<Option<Vec<(Mask, Mask)>>, String> {
    debug_assert!(support.count_ones() >= 2 && graph.connected(support));

    let anchor = support & support.wrapping_neg();
    let support_size = support.count_ones();

    // Fast path when the induced subgraph G[support] is a tree:
    // a tree on |S| vertices has exactly |S| - 1 unordered connected splits
    // (one per bridge edge), computable in O(|S|) time via bottom-up subtree masks.
    let mut edge_double_count = 0u32;
    let mut rem_v = support;
    while rem_v != 0 {
        let u = rem_v.trailing_zeros() as usize;
        rem_v &= rem_v - 1;
        edge_double_count += (graph.adjacency[u] & support).count_ones();
    }
    if edge_double_count == 2 * (support_size - 1) {
        let root = anchor.trailing_zeros() as usize;
        let mut order = Vec::with_capacity(support_size as usize);
        let mut parent_of = vec![usize::MAX; graph.n];
        let mut visited = anchor;
        order.push(root);
        let mut head = 0;
        while head < order.len() {
            let u = order[head];
            head += 1;
            let mut nbrs = graph.adjacency[u] & support & !visited;
            while nbrs != 0 {
                let v = nbrs.trailing_zeros() as usize;
                nbrs &= nbrs - 1;
                visited |= (1 as Mask) << v;
                parent_of[v] = u;
                order.push(v);
            }
        }
        let mut subtree = vec![0 as Mask; graph.n];
        for &u in &order {
            subtree[u] = (1 as Mask) << u;
        }
        let mut splits = Vec::with_capacity((support_size - 1) as usize);
        for &u in order.iter().skip(1).rev() {
            let left = subtree[u];
            let right = support ^ left;
            let (first, second) = if left < right {
                (left, right)
            } else {
                (right, left)
            };
            splits.push((first, second));
            subtree[parent_of[u]] |= left;
            if instrument {
                stats.connected_subsets_examined += 1;
            }
        }
        return Ok(Some(splits));
    }

    let mut worklist = vec![(anchor, 0)];
    let mut splits = Vec::new();

    while let Some((left, excluded)) = worklist.pop() {
        if deadline.expired() {
            return Ok(None);
        }
        if instrument {
            stats.connected_subsets_examined += 1;
        }

        let right = support ^ left;
        if right != 0 && graph.connected(right) {
            let (first, second) = if left < right {
                (left, right)
            } else {
                (right, left)
            };
            splits.push((first, second));
        }

        if left.count_ones() + 1 >= support_size {
            continue;
        }

        let mut candidates = graph.neighbors(left) & support & !excluded;
        let mut excluded_for_children = excluded;
        while candidates != 0 {
            if deadline.expired() {
                return Ok(None);
            }
            let bit = candidates & candidates.wrapping_neg();
            candidates &= candidates - 1;
            if instrument {
                stats.split_extensions_attempted += 1;
            }
            worklist.push((left | bit, excluded_for_children));
            excluded_for_children |= bit;
        }
    }

    Ok(Some(splits))
}

fn reconstruct_topdown_path(
    states: &HashMap<Arc<Partition>, StateRecord>,
    goal: &Arc<Partition>,
    initial: &Partition,
    full: Mask,
    relation_count: usize,
) -> Result<HashMap<Mask, (Mask, Mask)>, String> {
    let mut splits = HashMap::with_capacity(relation_count.saturating_sub(1));
    let mut current = Arc::clone(goal);

    loop {
        let record = states.get(current.as_ref()).ok_or_else(|| {
            "top-down predecessor chain references an unknown partition".to_string()
        })?;
        let Some(parent) = &record.parent else {
            break;
        };
        let (left, right) = record
            .split
            .ok_or_else(|| "top-down predecessor is missing its split".to_string())?;
        let support = left | right;
        if left == 0 || right == 0 || left & right != 0 {
            return Err("top-down predecessor contains an invalid split".to_string());
        }
        if !parent.blocks.contains(&support)
            || !current.blocks.contains(&left)
            || !current.blocks.contains(&right)
        {
            return Err("top-down predecessor split does not match its states".to_string());
        }
        if splits.insert(support, (left, right)).is_some() {
            return Err(format!(
                "top-down predecessor chain repeats support {support}"
            ));
        }
        current = Arc::clone(parent);
    }

    if current.as_ref() != initial {
        return Err(
            "top-down predecessor chain does not end at the all-relations state".to_string(),
        );
    }
    if goal.blocks.len() != relation_count
        || goal.blocks.iter().any(|block| block.count_ones() != 1)
        || goal.blocks.iter().fold(0, |acc, block| acc | block) != full
    {
        return Err("top-down search goal is not the complete singleton partition".to_string());
    }
    if splits.len() != relation_count.saturating_sub(1) {
        return Err(format!(
            "top-down predecessor chain has {} splits; expected {}",
            splits.len(),
            relation_count.saturating_sub(1)
        ));
    }
    Ok(splits)
}

fn evaluate_heuristic<O: CardinalityOracle>(
    case: &PreparedCase<O>,
    partition: &Partition,
    heuristic: TopDownHeuristic,
    stats: &mut PartitionTdStats,
    instrument: bool,
) -> Result<BigUint, String> {
    let started = instrument.then(Instant::now);
    let value = match heuristic {
        TopDownHeuristic::Zero => BigUint::zero(),
        TopDownHeuristic::Sum => {
            let mut sum = BigUint::zero();
            if partition.blocks.len() > 1 {
                for &support in &partition.blocks {
                    if support.count_ones() > 1 {
                        if instrument {
                            stats.heuristic_support_terms += 1;
                            stats.cardinality_value_queries += 1;
                            stats.heuristic_cost_additions += 1;
                        }
                        sum += case.card(support)?.borrow();
                    }
                }
            }
            sum
        }
    };
    if let Some(started) = started {
        stats.heuristic_evaluations += 1;
        stats.heuristic_evaluation_ns += started.elapsed().as_nanos();
    }
    Ok(value)
}

fn queue_priority(
    cost: &BigUint,
    heuristic_value: &BigUint,
    heuristic: TopDownHeuristic,
    stats: &mut PartitionTdStats,
    instrument: bool,
) -> BigUint {
    match heuristic {
        TopDownHeuristic::Zero => cost.clone(),
        TopDownHeuristic::Sum => {
            if instrument {
                stats.priority_additions += 1;
            }
            cost + heuristic_value
        }
    }
}

fn stats_json(stats: &PartitionTdStats, unique_partitions_reached: usize) -> Value {
    json!({
        "state_identity": "sorted partition of connected subproblems; path metadata excluded",
        "search_direction": "top-down; split only the first non-singleton support",
        "equal_priority_tie_policy": "stable FIFO insertion sequence",
        "unique_partition_states_reached": unique_partitions_reached,
        "partitions_settled": stats.partitions_settled,
        "partitions_expanded": stats.partitions_expanded,
        "connected_subsets_examined": stats.connected_subsets_examined,
        "split_extensions_attempted": stats.split_extensions_attempted,
        "legal_splits_generated": stats.legal_splits_generated,
        "successors_generated": stats.legal_splits_generated,
        "duplicate_successors": stats.duplicate_successors,
        "rejected_duplicate_successors": stats.rejected_duplicate_successors,
        "improved_duplicate_states": stats.improved_duplicate_states,
        "goal_states_discovered": stats.goal_states_discovered,
        "goal_states_settled": stats.goal_states_settled,
        "heuristic_evaluations": stats.heuristic_evaluations,
        "heuristic_support_terms": stats.heuristic_support_terms,
        "heuristic_cost_additions": stats.heuristic_cost_additions,
        "priority_additions": stats.priority_additions,
        "cardinality_value_queries": stats.cardinality_value_queries,
        "cardinality_oracle_calls": stats.cardinality_value_queries,
        "exact_cost_additions": stats.exact_cost_additions,
        "heap_pushes": stats.heap_pushes,
        "heap_pops": stats.heap_pops,
        "stale_heap_pops": stats.stale_heap_pops,
        "decrease_key_requeues": stats.decrease_key_requeues,
        "maximum_frontier_size": stats.maximum_frontier_size,
        "split_enumeration_ns": stats.split_enumeration_ns,
        "heuristic_evaluation_ns": stats.heuristic_evaluation_ns,
    })
}

/// Run exact TopDownComplete with the zero heuristic and exact support costs.
pub fn run_partition_td0<O: CardinalityOracle>(
    case: &PreparedCase<O>,
    timeout: Option<Duration>,
    instrument: bool,
) -> Result<Value, String> {
    run_partition_td(case, timeout, instrument, TopDownHeuristic::Zero)
}

/// Run exact TopDownComplete with the admissible Sum support-cost heuristic.
pub fn run_partition_tdsum<O: CardinalityOracle>(
    case: &PreparedCase<O>,
    timeout: Option<Duration>,
    instrument: bool,
) -> Result<Value, String> {
    run_partition_td(case, timeout, instrument, TopDownHeuristic::Sum)
}

fn run_partition_td<O: CardinalityOracle>(
    case: &PreparedCase<O>,
    timeout: Option<Duration>,
    instrument: bool,
    heuristic: TopDownHeuristic,
) -> Result<Value, String> {
    let started = Instant::now();
    let mut deadline = SearchDeadline::new(started, timeout);
    let graph = &case.graph;
    let initial = Arc::new(Partition::initial(graph.full));
    let mut states = HashMap::<Arc<Partition>, StateRecord>::with_capacity(graph.n);
    let mut heap = BinaryHeap::<HeapEntry>::with_capacity(1);
    let mut stats = PartitionTdStats::default();

    states.insert(
        Arc::clone(&initial),
        StateRecord {
            cost: BigUint::zero(),
            heuristic: BigUint::zero(),
            parent: None,
            split: None,
            version: 0,
            settled: false,
        },
    );
    heap.push(HeapEntry {
        priority: BigUint::zero(),
        sequence: 0,
        version: 0,
        partition: Arc::clone(&initial),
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
            return Err("priority queue references an unknown top-down partition".to_string());
        };
        if record.settled || record.version != popped.version {
            if instrument {
                stats.stale_heap_pops += 1;
            }
            continue;
        }
        record.settled = true;
        let current_cost = record.cost.clone();
        if instrument {
            stats.partitions_settled += 1;
        }

        if popped.partition.blocks.len() == graph.n {
            if popped
                .partition
                .blocks
                .iter()
                .any(|block| block.count_ones() != 1)
                || popped
                    .partition
                    .blocks
                    .iter()
                    .fold(0, |acc, block| acc | block)
                    != graph.full
            {
                return Err("top-down goal is not the complete singleton partition".to_string());
            }
            if instrument {
                stats.goal_states_settled += 1;
            }
            goal = Some((popped.partition, current_cost));
            break;
        }
        if instrument {
            stats.partitions_expanded += 1;
        }

        let (split_index, support) = popped
            .partition
            .first_non_singleton()
            .ok_or_else(|| "non-goal top-down partition has no nonsingleton support".to_string())?;
        let split_started = instrument.then(Instant::now);
        let splits = connected_splits(graph, support, &mut deadline, &mut stats, instrument)?;
        if let Some(split_started) = split_started {
            stats.split_enumeration_ns += split_started.elapsed().as_nanos();
        }
        let Some(splits) = splits else {
            timeout_hit = true;
            break 'search;
        };
        if splits.is_empty() {
            return Err(format!(
                "connected support {support} has no legal connected split"
            ));
        }

        // Every split of this support pays the same exact charge.
        let mut next_cost = current_cost;
        if support != graph.full {
            next_cost += case.card(support)?.borrow();
            if instrument {
                stats.cardinality_value_queries += 1;
                stats.exact_cost_additions += 1;
            }
        }
        for (left, right) in splits {
            if deadline.expired() {
                timeout_hit = true;
                break 'search;
            }
            if instrument {
                stats.legal_splits_generated += 1;
                if popped.partition.blocks.len() + 1 == graph.n {
                    stats.goal_states_discovered += 1;
                }
            }

            let next_partition = Arc::new(popped.partition.split(split_index, left, right));
            let mut queue_entry = None;
            match states.entry(Arc::clone(&next_partition)) {
                Entry::Vacant(entry) => {
                    let next_heuristic = evaluate_heuristic(
                        case,
                        next_partition.as_ref(),
                        heuristic,
                        &mut stats,
                        instrument,
                    )?;
                    let priority = queue_priority(
                        &next_cost,
                        &next_heuristic,
                        heuristic,
                        &mut stats,
                        instrument,
                    );
                    entry.insert(StateRecord {
                        cost: next_cost.clone(),
                        heuristic: next_heuristic,
                        parent: Some(Arc::clone(&popped.partition)),
                        split: Some((left, right)),
                        version: 0,
                        settled: false,
                    });
                    queue_entry = Some((0, priority));
                }
                Entry::Occupied(mut entry) => {
                    if instrument {
                        stats.duplicate_successors += 1;
                    }
                    let record = entry.get_mut();
                    if record.settled {
                        debug_assert!(next_cost >= record.cost);
                        if instrument {
                            stats.rejected_duplicate_successors += 1;
                        }
                    } else if next_cost < record.cost {
                        let priority = queue_priority(
                            &next_cost,
                            &record.heuristic,
                            heuristic,
                            &mut stats,
                            instrument,
                        );
                        record.cost = next_cost.clone();
                        record.parent = Some(Arc::clone(&popped.partition));
                        record.split = Some((left, right));
                        record.version = record
                            .version
                            .checked_add(1)
                            .ok_or_else(|| "top-down queue version overflow".to_string())?;
                        queue_entry = Some((record.version, priority));
                        if instrument {
                            stats.improved_duplicate_states += 1;
                            stats.decrease_key_requeues += 1;
                        }
                    } else if instrument {
                        stats.rejected_duplicate_successors += 1;
                    }
                }
            }

            if let Some((version, priority)) = queue_entry {
                heap.push(HeapEntry {
                    priority,
                    sequence,
                    version,
                    partition: next_partition,
                });
                sequence = sequence
                    .checked_add(1)
                    .ok_or_else(|| "top-down priority queue sequence overflow".to_string())?;
                if instrument {
                    stats.heap_pushes += 1;
                    update_frontier_peak(&mut stats, heap.len(), true);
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
            "algorithm": heuristic.algorithm(),
            "search_direction": "top-down",
            "heuristic": heuristic.label(),
            "status": status,
            "optimal": false,
            "case": case.name,
            "n": graph.n,
            "m": graph.m,
            "counters_instrumented": instrument,
            "cardinality_mode": O::MODE,
            "cardinality_rows": case.cardinality_rows(),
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

    let splits = reconstruct_topdown_path(&states, &goal, &initial, graph.full, graph.n)?;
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
            "{} root restoration mismatch: validated {}, normalized+root {}",
            heuristic.algorithm(),
            validated.scaled_cost,
            optimum
        ));
    }
    let validation_ns = validation_started.elapsed().as_nanos();
    let (_, value) = exact_result_fields(case, &optimum);
    let (_, normalized_value) = exact_result_fields(case, &goal_cost);
    let root_cardinality_value = root_cardinality
        .as_ref()
        .map(|root| exact_result_fields(case, root.borrow()).1);

    Ok(json!({
        "algorithm": heuristic.algorithm(),
        "search_direction": "top-down",
        "heuristic": heuristic.label(),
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
    use std::borrow::Cow;
    use std::collections::{HashMap, HashSet};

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
                        mask.parse::<Mask>().expect("valid mask"),
                        Cow::Borrowed(*value),
                    )
                })
                .collect::<HashMap<_, _>>(),
            connected_support_count: None,
            ..InputCase::default()
        };
        PreparedCase::prepare(input).expect("test case should be valid")
    }

    fn topology_case(name: &str, n: usize, edges: &[[usize; 2]]) -> PreparedCase {
        let graph = Graph::new(n, edges, edges.len()).expect("test graph should be valid");
        let cards = (1..=graph.full)
            .filter(|&support| graph.connected(support))
            .map(|support| (support, Cow::Borrowed("1")))
            .collect();
        PreparedCase::prepare(InputCase {
            name: name.to_string(),
            n,
            m: edges.len(),
            edges: edges.to_vec(),
            cards,
            connected_support_count: None,
            ..InputCase::default()
        })
        .expect("topology fixture should contain every connected support cost")
    }

    fn brute_splits(case: &PreparedCase, support: Mask) -> HashSet<(Mask, Mask)> {
        let anchor = support & support.wrapping_neg();
        let mut expected = HashSet::new();
        let mut subset = support;
        loop {
            if subset & anchor != 0 && subset != support {
                let other = support ^ subset;
                if case.graph.connected(subset) && case.graph.connected(other) {
                    let pair = if subset < other {
                        (subset, other)
                    } else {
                        (other, subset)
                    };
                    expected.insert(pair);
                }
            }
            if subset == 0 {
                break;
            }
            subset = subset.wrapping_sub(1) & support;
        }
        expected
    }

    #[test]
    fn ag_at_split_generator_matches_exhaustive_connected_cuts() {
        let fixtures = [
            topology_case("path4", 4, &[[0, 1], [1, 2], [2, 3]]),
            topology_case("cycle4", 4, &[[0, 1], [1, 2], [2, 3], [3, 0]]),
            topology_case("star4", 4, &[[0, 1], [0, 2], [0, 3]]),
            topology_case(
                "complete4",
                4,
                &[[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]],
            ),
        ];
        for case in fixtures {
            let mut stats = PartitionTdStats::default();
            let actual = connected_splits(
                &case.graph,
                case.graph.full,
                &mut SearchDeadline::new(Instant::now(), None),
                &mut stats,
                true,
            )
            .expect("connected cut enumeration should succeed")
            .expect("no deadline is installed")
            .into_iter()
            .collect::<HashSet<_>>();
            assert_eq!(actual.len(), brute_splits(&case, case.graph.full).len());
            assert_eq!(
                actual,
                brute_splits(&case, case.graph.full),
                "{}",
                case.name
            );
        }
    }

    #[test]
    fn split_generator_matches_every_connected_graph_through_five_vertices() {
        for n in 2..=5 {
            let possible_edges = (0..n)
                .flat_map(|left| ((left + 1)..n).map(move |right| [left, right]))
                .collect::<Vec<_>>();
            let graph_count = 1usize << possible_edges.len();
            for graph_code in 0..graph_count {
                let edges = possible_edges
                    .iter()
                    .enumerate()
                    .filter_map(|(index, edge)| ((graph_code >> index) & 1 != 0).then_some(*edge))
                    .collect::<Vec<_>>();
                let Ok(graph) = Graph::new(n, &edges, edges.len()) else {
                    continue;
                };
                let cards = (1..=graph.full)
                    .filter(|&support| graph.connected(support))
                    .map(|support| (support, Cow::Borrowed("1")))
                    .collect();
                let case = PreparedCase::prepare(InputCase {
                    name: format!("connected-{n}-{graph_code}"),
                    n,
                    m: edges.len(),
                    edges,
                    cards,
                    connected_support_count: None,
                    ..InputCase::default()
                })
                .expect("connected graph fixture should have every connected support cost");
                for support in 1..=graph.full {
                    if support.count_ones() < 2 || !graph.connected(support) {
                        continue;
                    }
                    let mut stats = PartitionTdStats::default();
                    let actual = connected_splits(
                        &case.graph,
                        support,
                        &mut SearchDeadline::new(Instant::now(), None),
                        &mut stats,
                        false,
                    )
                    .expect("split enumeration should succeed")
                    .expect("no deadline is installed");
                    let actual_set = actual.iter().copied().collect::<HashSet<_>>();
                    assert_eq!(
                        actual.len(),
                        actual_set.len(),
                        "duplicate split in {n}/{graph_code}/{support}"
                    );
                    assert_eq!(
                        actual_set,
                        brute_splits(&case, support),
                        "split mismatch in {n}/{graph_code}/{support}"
                    );
                }
            }
        }
    }

    #[test]
    fn singleton_and_pair_restore_root_cost_correctly() {
        let singleton = prepare("singleton", 1, &[], &[("1", "97")]);
        let singleton_result =
            run_partition_td0(&singleton, None, true).expect("search should succeed");
        assert_eq!(singleton_result["value"], "0");
        assert_eq!(singleton_result["normalized_value"], "0");
        assert_eq!(singleton_result["plan"], 0);
        assert_eq!(singleton_result["plan_internal_nodes"], 0);

        let pair = prepare(
            "pair",
            2,
            &[[0, 1]],
            &[("1", "11"), ("2", "19"), ("3", "23")],
        );
        let pair_result = run_partition_td0(&pair, None, true).expect("search should succeed");
        assert_eq!(pair_result["value"], "23");
        assert_eq!(pair_result["normalized_value"], "0");
        assert_eq!(pair_result["root_cardinality"], "23");
        assert_eq!(pair_result["plan"], json!([0, 1]));
        assert_eq!(pair_result["stats"]["partitions_expanded"], 1);
    }

    #[test]
    fn topdown_sum_normalizes_root_and_ignores_singleton_and_zero_terms() {
        let case = prepare(
            "path-positive-sum",
            3,
            &[[0, 1], [1, 2]],
            &[
                ("1", "7"),
                ("2", "11"),
                ("4", "13"),
                ("3", "0"),
                ("6", "4"),
                ("7", "19"),
            ],
        );
        let initial = Partition::initial(case.graph.full);
        let mut stats = PartitionTdStats::default();
        assert_eq!(
            evaluate_heuristic(&case, &initial, TopDownHeuristic::Sum, &mut stats, false,)
                .expect("root heuristic should be defined"),
            BigUint::zero()
        );
        let after_zero_pair = Partition {
            blocks: vec![0b001, 0b110],
        };
        assert_eq!(
            evaluate_heuristic(
                &case,
                &after_zero_pair,
                TopDownHeuristic::Sum,
                &mut stats,
                false,
            )
            .expect("successor heuristic should be defined"),
            BigUint::from(4u8)
        );

        let result = run_partition_tdsum(&case, None, true).expect("search should succeed");
        assert_eq!(result["algorithm"], "partition-tdsum");
        assert_eq!(result["heuristic"], "sum-support-cost");
        assert_eq!(result["value"], "19");
        assert_eq!(result["normalized_value"], "0");
        assert_eq!(result["root_cardinality"], "19");
        assert_eq!(result["plan_valid"], true);
        assert_eq!(result["stats"]["heuristic_evaluations"], 3);
        assert_eq!(result["stats"]["priority_additions"], 3);
    }

    #[test]
    fn topdown_zero_finds_legal_bushy_optimum_with_zero_cost_ties() {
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
        let result = run_partition_td0(&case, None, true).expect("search should succeed");
        assert_eq!(result["value"], "0");
        assert_eq!(result["normalized_value"], "0");
        assert_eq!(result["plan_valid"], true);
        assert_eq!(result["plan_internal_nodes"], 2);
        assert_eq!(result["stats"]["goal_states_settled"], 1);
    }
}
