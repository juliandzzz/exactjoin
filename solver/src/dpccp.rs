use super::cardinality::CardinalityOracle;
use super::model::{
    exact_result_fields, full_mask, reconstruct, validate_plan, Graph, JoinTree, Mask,
    PreparedCase, SearchDeadline,
};
use num_bigint::BigUint;
use num_traits::Zero;
use serde_json::{json, Value};
use std::borrow::Borrow;
use std::collections::{hash_map::Entry, HashMap, HashSet};
use std::time::{Duration, Instant};

#[derive(Default)]
struct DpccpStats {
    csg_recursive_calls: u64,
    csg_frontier_subset_emissions: u64,
    cmp_recursive_calls: u64,
    cmp_frontier_subset_emissions: u64,
    cmp_seed_emissions: u64,
    cmp_boundary_vertices: u64,
    pair_generation_calls: u64,
    legal_pairs_generated: u64,
    candidate_relaxations: u64,
    dp_updates: u64,
    numeric_additions: u64,
    exact_integer_comparisons: u64,
    cardinality_evaluations: u64,
    support_map_lookups: u64,
    support_map_updates: u64,
    csg_cmp_wall_ns: u128,
    candidate_relaxation_ns: u128,
    support_state_update_ns: u128,
    scheduling_ns: u128,
    maximum_intermediate_label_bits: u64,
}

fn enumerate_csg_rec(
    graph: &Graph,
    support: Mask,
    excluded: Mask,
    buckets: &mut [Vec<Mask>],
    stats: &mut DpccpStats,
    deadline: &mut SearchDeadline,
    instrument: bool,
) -> bool {
    if deadline.expired() {
        return false;
    }
    if instrument {
        stats.csg_recursive_calls += 1;
    }
    let frontier = graph.neighbors(support) & !excluded & graph.full;
    let mut subset = frontier;
    while subset != 0 {
        if deadline.expired() {
            return false;
        }
        let extension = support | subset;
        buckets[extension.count_ones() as usize].push(extension);
        if instrument {
            stats.csg_frontier_subset_emissions += 1;
        }
        subset = subset.wrapping_sub(1) & frontier;
    }

    subset = frontier;
    while subset != 0 {
        if deadline.expired()
            || !enumerate_csg_rec(
                graph,
                support | subset,
                excluded | frontier,
                buckets,
                stats,
                deadline,
                instrument,
            )
        {
            return false;
        }
        subset = subset.wrapping_sub(1) & frontier;
    }
    true
}

fn enumerate_cmp_rec<F>(
    graph: &Graph,
    primary: Mask,
    complement: Mask,
    excluded: Mask,
    target_size: usize,
    emit: &mut F,
    stats: &mut DpccpStats,
    deadline: &mut SearchDeadline,
    instrument: bool,
) -> Result<bool, String>
where
    F: FnMut(Mask, Mask) -> Result<(), String>,
{
    if deadline.expired() {
        return Ok(false);
    }
    if instrument {
        stats.cmp_recursive_calls += 1;
    }
    let frontier = graph.neighbors(complement) & !excluded & graph.full;
    let mut subset = frontier;
    while subset != 0 {
        if deadline.expired() {
            return Ok(false);
        }
        let enlarged = complement | subset;
        let size = enlarged.count_ones() as usize;
        if size == target_size {
            if instrument {
                stats.cmp_frontier_subset_emissions += 1;
            }
            emit(primary, enlarged)?;
        } else if size < target_size {
            if instrument {
                stats.cmp_frontier_subset_emissions += 1;
            }
            if !enumerate_cmp_rec(
                graph,
                primary,
                enlarged,
                excluded | frontier,
                target_size,
                emit,
                stats,
                deadline,
                instrument,
            )? {
                return Ok(false);
            }
        }
        subset = subset.wrapping_sub(1) & frontier;
    }
    Ok(true)
}

/// Enumerate corrected canonical CSG/CMP complements of one exact cardinality.
/// Size-bounding only prunes branches that cannot contribute to this parent-size
/// pass; the 2018 CMP exclusion `X ∪ B_i(N)` is preserved.
fn enumerate_complements_of_size<F>(
    graph: &Graph,
    primary: Mask,
    target_size: usize,
    emit: &mut F,
    stats: &mut DpccpStats,
    deadline: &mut SearchDeadline,
    instrument: bool,
) -> Result<bool, String>
where
    F: FnMut(Mask, Mask) -> Result<(), String>,
{
    if target_size == 0 {
        return Ok(true);
    }
    let minimum_rank = primary.trailing_zeros() as usize;
    let excluded = full_mask(minimum_rank + 1) | primary;
    let boundary = graph.neighbors(primary) & !excluded & graph.full;
    let mut remaining_roots = boundary;
    while remaining_roots != 0 {
        if deadline.expired() {
            return Ok(false);
        }
        let seed_rank = (Mask::BITS - 1 - remaining_roots.leading_zeros()) as usize;
        let seed = Mask::from(1u8) << seed_rank;
        remaining_roots ^= seed;
        if instrument {
            stats.cmp_boundary_vertices += 1;
        }
        if target_size == 1 {
            if instrument {
                stats.cmp_seed_emissions += 1;
            }
            emit(primary, seed)?;
        } else {
            // Corrected erratum exclusion: exclude X and boundary nodes through
            // the current seed, but retain higher boundary nodes for extensions.
            let boundary_prefix = boundary & full_mask(seed_rank + 1);
            if !enumerate_cmp_rec(
                graph,
                primary,
                seed,
                excluded | boundary_prefix,
                target_size,
                emit,
                stats,
                deadline,
                instrument,
            )? {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

fn reconstruct_tree(
    splits: &HashMap<Mask, (Mask, Mask)>,
    support: Mask,
) -> Result<JoinTree, String> {
    reconstruct(splits, support)
}

pub fn run_dpccp<O: CardinalityOracle>(
    case: &PreparedCase<O>,
    timeout: Option<Duration>,
    capture_pairs: bool,
    capture_supports: bool,
    instrument: bool,
) -> Result<Value, String> {
    let started = Instant::now();
    let mut deadline = SearchDeadline::new(started, timeout);
    let mut stats = DpccpStats::default();
    let n = case.graph.n;
    let mut buckets = vec![Vec::<Mask>::new(); n + 1];
    let mut captured_pairs = Vec::<(Mask, Mask)>::new();
    let mut captured_pair_set = HashSet::<(Mask, Mask)>::new();
    let search_started = Instant::now();
    let state_initialization_ns = search_started.duration_since(started).as_nanos();

    let mut timed_out = false;
    for root in (0..n).rev() {
        if deadline.expired() {
            timed_out = true;
            break;
        }
        let singleton = Mask::from(1u8) << root;
        buckets[1].push(singleton);
        if !enumerate_csg_rec(
            &case.graph,
            singleton,
            full_mask(root + 1),
            &mut buckets,
            &mut stats,
            &mut deadline,
            instrument,
        ) {
            timed_out = true;
            break;
        }
    }
    let scheduling_started = instrument.then(Instant::now);
    for bucket in &mut buckets {
        bucket.sort_unstable();
        debug_assert!(bucket.windows(2).all(|pair| pair[0] != pair[1]));
    }
    if let Some(started) = scheduling_started {
        stats.scheduling_ns += started.elapsed().as_nanos();
    }
    let connected_support_count = buckets.iter().map(Vec::len).sum();
    let mut dp = HashMap::<Mask, BigUint>::with_capacity(connected_support_count);
    let mut splits = HashMap::<Mask, (Mask, Mask)>::with_capacity(connected_support_count);
    for vertex in 0..n {
        dp.insert(Mask::from(1u8) << vertex, BigUint::zero());
    }

    if !timed_out {
        'parent_size: for parent_size in 2..=n {
            for left_size in 1..parent_size {
                let right_size = parent_size - left_size;
                for &primary in &buckets[left_size] {
                    if deadline.expired() {
                        timed_out = true;
                        break 'parent_size;
                    }
                    if instrument {
                        stats.pair_generation_calls += 1;
                    }
                    let mut emit = |left: Mask, right: Mask| -> Result<(), String> {
                        let relaxation_started = instrument.then(Instant::now);
                        let parent = left | right;
                        debug_assert_eq!(parent.count_ones() as usize, parent_size);
                        let pair = if left < right {
                            (left, right)
                        } else {
                            (right, left)
                        };
                        if instrument {
                            stats.legal_pairs_generated += 1;
                            stats.candidate_relaxations += 1;
                        }
                        if capture_pairs && !captured_pair_set.insert(pair) {
                            return Err(format!("corrected DPccp emitted duplicate pair {pair:?}"));
                        }
                        if capture_pairs {
                            captured_pairs.push(pair);
                        }
                        let left_cost = dp.get(&left).ok_or_else(|| {
                            format!(
                                "DPccp primary child {left} was not solved before parent {parent}"
                            )
                        })?;
                        let right_cost = dp.get(&right).ok_or_else(|| {
                            format!("DPccp complement child {right} was not solved before parent {parent}")
                        })?;
                        if instrument {
                            stats.support_map_lookups += 2;
                            stats.cardinality_evaluations += 1;
                        }
                        let mut candidate = left_cost + right_cost;
                        candidate += case.card(parent)?.borrow();
                        if instrument {
                            stats.numeric_additions += 2;
                            stats.maximum_intermediate_label_bits =
                                stats.maximum_intermediate_label_bits.max(candidate.bits());
                        }
                        let state_update_started = instrument.then(Instant::now);
                        let parent_entry = dp.entry(parent);
                        if instrument {
                            stats.support_map_lookups += 1;
                        }
                        let changed = match parent_entry {
                            Entry::Vacant(previous) => {
                                previous.insert(candidate);
                                true
                            }
                            Entry::Occupied(mut previous) => {
                                if instrument {
                                    stats.exact_integer_comparisons += 1;
                                }
                                if candidate < *previous.get() {
                                    previous.insert(candidate);
                                    true
                                } else {
                                    false
                                }
                            }
                        };
                        if changed {
                            splits.insert(parent, pair);
                            if instrument {
                                stats.dp_updates += 1;
                                stats.support_map_updates += 2;
                            }
                        }
                        if let Some(started) = state_update_started {
                            stats.support_state_update_ns += started.elapsed().as_nanos();
                        }
                        if let Some(started) = relaxation_started {
                            stats.candidate_relaxation_ns += started.elapsed().as_nanos();
                        }
                        Ok(())
                    };
                    let mut cmp_stats = DpccpStats::default();
                    let enumeration_started = instrument.then(Instant::now);
                    let complete = enumerate_complements_of_size(
                        &case.graph,
                        primary,
                        right_size,
                        &mut emit,
                        &mut cmp_stats,
                        &mut deadline,
                        instrument,
                    )?;
                    if let Some(started) = enumeration_started {
                        stats.csg_cmp_wall_ns += started.elapsed().as_nanos();
                    }
                    drop(emit);
                    if instrument {
                        stats.cmp_recursive_calls += cmp_stats.cmp_recursive_calls;
                        stats.cmp_frontier_subset_emissions +=
                            cmp_stats.cmp_frontier_subset_emissions;
                        stats.cmp_seed_emissions += cmp_stats.cmp_seed_emissions;
                        stats.cmp_boundary_vertices += cmp_stats.cmp_boundary_vertices;
                    }
                    if !complete {
                        timed_out = true;
                        break 'parent_size;
                    }
                }
            }
        }
    }

    let scored_at = Instant::now();
    let search_core_ns = scored_at.duration_since(search_started).as_nanos();
    let algorithm_pre_reconstruction_ns = scored_at.duration_since(started).as_nanos();
    let dp_states_retained = dp.len();
    let status = if timed_out { "timeout" } else { "optimal" };
    let (
        plan_and_optimum,
        reconstruction_ns,
        teardown_ns,
        complete_algorithm_ns,
        complete_algorithm_with_teardown_ns,
    );
    let connected_supports = if capture_supports {
        json!(buckets.iter().flatten().copied().collect::<Vec<_>>())
    } else {
        Value::Null
    };
    if timed_out {
        (
            plan_and_optimum,
            reconstruction_ns,
            teardown_ns,
            complete_algorithm_ns,
            complete_algorithm_with_teardown_ns,
        ) = (None, None, None, None, None);
    } else {
        let reconstruction_started = Instant::now();
        let optimum = dp
            .remove(&case.graph.full)
            .ok_or_else(|| format!("connected input {} has no legal full DPccp plan", case.name))?;
        let plan = reconstruct_tree(&splits, case.graph.full)?;
        let teardown_started = Instant::now();
        let reconstruct_elapsed = teardown_started
            .duration_since(reconstruction_started)
            .as_nanos();
        drop(dp);
        drop(splits);
        drop(buckets);
        let teardown_elapsed = teardown_started.elapsed().as_nanos();
        reconstruction_ns = Some(reconstruct_elapsed);
        teardown_ns = Some(teardown_elapsed);
        complete_algorithm_ns = Some(algorithm_pre_reconstruction_ns + reconstruct_elapsed);
        complete_algorithm_with_teardown_ns = complete_algorithm_ns.map(|ns| ns + teardown_elapsed);
        plan_and_optimum = Some((plan, optimum));
    }
    let mut result = json!({
        "algorithm": "corrected-csg-cmp-dpccp",
        "status": status,
        "optimal": plan_and_optimum.is_some(),
        "case": case.name,
        "n": n,
        "m": case.graph.m,
        "cardinality_rows": case.cardinality_rows(),
        "cardinality_mode": O::MODE,
        "counters_instrumented": instrument,
        "connected_support_count": connected_support_count,
        "legal_pairs_generated": stats.legal_pairs_generated,
        "candidate_relaxations": stats.candidate_relaxations,
        "dp_updates": stats.dp_updates,
        "dp_states_retained": dp_states_retained,
        "csg_recursive_calls": stats.csg_recursive_calls,
        "csg_frontier_subset_emissions": stats.csg_frontier_subset_emissions,
        "cmp_recursive_calls": stats.cmp_recursive_calls,
        "cmp_frontier_subset_emissions": stats.cmp_frontier_subset_emissions,
        "cmp_seed_emissions": stats.cmp_seed_emissions,
        "cmp_boundary_vertices": stats.cmp_boundary_vertices,
        "pair_generation_calls": stats.pair_generation_calls,
        "numeric_additions": stats.numeric_additions,
        "exact_integer_comparisons": stats.exact_integer_comparisons,
        "cardinality_evaluations": stats.cardinality_evaluations,
        "cardinality_oracle_calls": stats.cardinality_evaluations,
        "support_map_lookups": stats.support_map_lookups,
        "support_map_updates": stats.support_map_updates,
        "csg_cmp_wall_ns": stats.csg_cmp_wall_ns,
        "candidate_relaxation_ns": stats.candidate_relaxation_ns,
        "support_state_update_ns": stats.support_state_update_ns,
        "scheduling_ns": stats.scheduling_ns,
        "maximum_scaled_cardinality_bits": case.maximum_scaled_card_bits,
        "maximum_intermediate_dp_label_bits": stats.maximum_intermediate_label_bits.max(case.maximum_scaled_card_bits.unwrap_or(0)),
        "rational_scale": case.scale.to_string(),
        "preparation_ns": case.preparation_ns,
        "state_initialization_ns": state_initialization_ns,
        "search_core_ns": search_core_ns,
        "search_plus_initialization_ns": algorithm_pre_reconstruction_ns,
        "algorithm_pre_reconstruction_ns": algorithm_pre_reconstruction_ns,
        "optimizer_wall_ns": started.elapsed().as_nanos(),
        "reconstruction_ns": reconstruction_ns,
        "teardown_ns": teardown_ns,
        "complete_algorithm_ns": complete_algorithm_ns,
        "complete_algorithm_with_teardown_ns": complete_algorithm_with_teardown_ns,
        "validation_ns": null,
        "plan_valid": false,
        "value": null,
        "normalized_value": null,
        "plan": null,
        "plan_internal_nodes": null,
    });
    if let Some(expected) = case.expected_connected_support_count {
        if !timed_out && expected != connected_support_count {
            return Err(format!(
                "CSG support count mismatch for {}: enumerated {connected_support_count}, input declares {expected}",
                case.name
            ));
        }
    }
    if capture_supports {
        result["connected_supports"] = connected_supports;
    }
    if capture_pairs {
        captured_pairs.sort_unstable();
        result["generated_pairs"] = json!(captured_pairs
            .iter()
            .map(|(a, b)| [a, b])
            .collect::<Vec<_>>());
    }

    if let Some((plan, optimum)) = plan_and_optimum {
        let validation_started = Instant::now();
        let validated = validate_plan(case, &plan)?;
        result["validation_ns"] = json!(validation_started.elapsed().as_nanos());
        if validated.scaled_cost != optimum {
            return Err(format!(
                "DPccp reconstructed cost {} differs from exact DP value {}",
                validated.scaled_cost, optimum
            ));
        }
        let (_, value) = exact_result_fields(case, &optimum);
        let normalized = if case.graph.n == 1 {
            optimum.clone()
        } else {
            &optimum - case.card(case.graph.full)?.borrow()
        };
        let (_, normalized_value) = exact_result_fields(case, &normalized);
        result["value"] = json!(value);
        result["normalized_value"] = json!(normalized_value);
        result["plan"] = plan.to_json();
        result["plan_valid"] = json!(validated.root_mask == case.graph.full);
        result["plan_internal_nodes"] = json!(validated.internal_nodes);
    }
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cmp_enumerates_at_the_top_relation_bit() {
        let n = Mask::BITS as usize;
        let edges: Vec<_> = (1..n).map(|vertex| [vertex - 1, vertex]).collect();
        let graph = Graph::new(n, &edges, edges.len()).unwrap();
        let second_highest = Mask::from(1u8) << (n - 2);
        let highest = Mask::from(1u8) << (n - 1);
        let mut pairs = Vec::new();
        let mut emit = |left, right| {
            pairs.push((left, right));
            Ok(())
        };
        let mut stats = DpccpStats::default();
        let mut deadline = SearchDeadline::new(Instant::now(), None);
        for primary in [second_highest, highest] {
            assert!(enumerate_complements_of_size(
                &graph,
                primary,
                1,
                &mut emit,
                &mut stats,
                &mut deadline,
                false,
            )
            .unwrap());
        }
        assert_eq!(pairs, vec![(second_highest, highest)]);
    }
}
