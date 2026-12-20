use super::best_first::{run_best_first, PartnerMode, ScheduleMode};
use super::cardinality::CardinalityOracle;
use super::model::{
    validate_plan, InputCase, JoinTree, PreparedCase, PreparedInput, SearchDeadline,
};
use super::{cyclic_wings, dpccp, mt_dp, partition_bu0, partition_td, support_bnb, weighted_twin};
#[cfg(feature = "allocation-stats")]
use crate::allocator_stats;
use crate::search_modes::SupportStateMode;
use crate::{bnb_config, Options};
use num_bigint::BigUint;
use serde_json::{json, Value};
use std::borrow::Borrow;
use std::time::{Duration, Instant};

pub(crate) fn run_case(input: InputCase<'_>, options: &Options) -> Result<Vec<Value>, String> {
    match PreparedInput::prepare(input)? {
        PreparedInput::Table(case) => run_one(&case, options),
        PreparedInput::Factorized(case) => run_one(&case, options),
    }
}

fn dyadic_rational(val: f64) -> Option<super::model::Rational> {
    if !val.is_finite() || val < 0.0 {
        return None;
    }
    if val == 0.0 {
        return Some(super::model::Rational::zero());
    }
    let bits = val.to_bits();
    let exponent = (bits >> 52) as i32;
    let fraction = bits & ((1u64 << 52) - 1);
    let significand = if exponent == 0 {
        fraction
    } else {
        fraction | (1 << 52)
    };
    let twos = significand.trailing_zeros();
    let odd = significand >> twos;
    let power = exponent.max(1) - 1023 - 52 + twos as i32;
    Some(if power >= 0 {
        super::model::Rational {
            numerator: BigUint::from(odd) << power.unsigned_abs(),
            denominator: BigUint::from(1u8),
        }
    } else {
        super::model::Rational {
            numerator: BigUint::from(odd),
            denominator: BigUint::from(1u8) << power.unsigned_abs(),
        }
    })
}

pub(crate) fn run_factorized_exact_auto(
    n: usize,
    edges: &[[usize; 2]],
    base_cards: &[f64],
    edge_sels: &[f64],
    card_floor: f64,
    timeout: Option<Duration>,
) -> Result<Value, String> {
    let bases: Vec<super::model::Rational> = base_cards
        .iter()
        .copied()
        .map(dyadic_rational)
        .collect::<Option<Vec<_>>>()
        .ok_or_else(|| "invalid base cardinality".to_string())?;
    let sels: Vec<super::model::Rational> = edge_sels
        .iter()
        .copied()
        .map(dyadic_rational)
        .collect::<Option<Vec<_>>>()
        .ok_or_else(|| "invalid edge selectivity".to_string())?;
    let floor = if !card_floor.is_finite() || card_floor < 0.0 {
        return Err("invalid card_floor".to_string());
    } else if card_floor > 0.0 {
        Some(dyadic_rational(card_floor).ok_or_else(|| "invalid card_floor".to_string())?)
    } else {
        None
    };
    let case = PreparedCase::from_factorized_rationals(
        "pg-query".to_string(),
        n,
        edges,
        bases,
        sels,
        floor,
    )?;
    let options = Options {
        input: "-".to_string(),
        case_name: None,
        algorithm: "exact-auto".to_string(),
        mt_eps: None,
        early_stop: true,
        timeout,
        bushy_config: bnb_config::BUSHY_IKKBZ,
        trace: false,
        trace_limit: 0,
        tie_order: crate::search_modes::TieOrder::Fifo,
        instrument: false,
        phase_counters: false,
        capture_pairs: false,
        capture_supports: false,
        support_state_mode: SupportStateMode::Dense,
    };
    run_exact_auto(&case, &options, false)
}

#[cfg(feature = "allocation-stats")]
pub(super) fn run_one<O: CardinalityOracle>(
    case: &PreparedCase<O>,
    options: &Options,
) -> Result<Vec<Value>, String> {
    let count_allocations = options.instrument;
    if count_allocations {
        allocator_stats::start_tracking();
    }
    let result = run_one_inner(case, options);
    let allocation_snapshot = count_allocations.then(allocator_stats::stop_tracking);
    result.map(|mut outputs| {
        if let Some(snapshot) = allocation_snapshot {
            for output in &mut outputs {
                output["allocation_events"] = json!(snapshot.allocation_events);
                output["reallocation_events"] = json!(snapshot.reallocation_events);
                output["deallocation_events"] = json!(snapshot.deallocation_events);
                output["allocated_bytes_requested"] = json!(snapshot.allocated_bytes_requested);
                output["deallocated_bytes"] = json!(snapshot.deallocated_bytes);
            }
        }
        outputs
    })
}

#[cfg(not(feature = "allocation-stats"))]
pub(super) use run_one_inner as run_one;

pub(super) fn run_one_inner<O: CardinalityOracle>(
    case: &PreparedCase<O>,
    options: &Options,
) -> Result<Vec<Value>, String> {
    let instrument = options.instrument
        || options.phase_counters
        || options.trace
        || options.capture_pairs
        || options.capture_supports;
    let support_state_mode = options.support_state_mode;
    match options.algorithm.as_str() {
        "exact-auto" => Ok(vec![run_exact_auto(case, options, instrument)?]),
        "mt-exact" | "mt-fptas" => {
            let started = Instant::now();
            let eps = (options.algorithm == "mt-fptas")
                .then(|| options.mt_eps.as_deref().unwrap_or("1/2"));
            Ok(vec![mt_dp::run(
                case,
                eps,
                started,
                SearchDeadline::new(started, options.timeout),
                instrument,
            )?])
        }
        "dpccp" => Ok(vec![dpccp::run_dpccp(
            case,
            options.timeout,
            options.capture_pairs,
            options.capture_supports,
            instrument,
        )?]),
        "bf-scan" => Ok(vec![run_best_first(
            case,
            PartnerMode::Scan,
            ScheduleMode::CostHeap,
            options.early_stop,
            options.timeout,
            options.trace,
            options.capture_pairs,
            options.capture_supports,
            support_state_mode,
            instrument,
        )?]),
        "bf-bitmap" => Ok(vec![run_best_first(
            case,
            PartnerMode::Bitmap,
            ScheduleMode::CostHeap,
            options.early_stop,
            options.timeout,
            options.trace,
            options.capture_pairs,
            options.capture_supports,
            support_state_mode,
            instrument,
        )?]),
        "bf-bitmap-desc-size" => Ok(vec![run_best_first(
            case,
            PartnerMode::Bitmap,
            ScheduleMode::CostDescSize,
            options.early_stop,
            options.timeout,
            options.trace,
            options.capture_pairs,
            options.capture_supports,
            support_state_mode,
            instrument,
        )?]),
        "partition-bu0" => Ok(vec![partition_bu0::run_partition_bu0(
            case,
            options.timeout,
            instrument,
            options.tie_order,
            options.trace_limit,
        )?]),
        "partition-td0" => Ok(vec![partition_td::run_partition_td0(
            case,
            options.timeout,
            instrument,
        )?]),
        "partition-tdsum" => Ok(vec![partition_td::run_partition_tdsum(
            case,
            options.timeout,
            instrument,
        )?]),
        "cyclic-bnb" => Ok(vec![support_bnb::run_support_bnb(
            case,
            bnb_config::SupportBnbConfig {
                cyclic_wings: options.bushy_config.cyclic_wings,
                ..bnb_config::CYCLIC_BNB
            },
            options.timeout,
            instrument,
        )?]),
        "cyclic-bnb-local" => Ok(vec![support_bnb::run_support_bnb(
            case,
            bnb_config::CYCLIC_BNB_LOCAL,
            options.timeout,
            instrument,
        )?]),
        "support-bnb" => Ok(vec![support_bnb::run_support_bnb(
            case,
            bnb_config::SUPPORT_BNB,
            options.timeout,
            instrument,
        )?]),
        "support-bnb-plain" => Ok(vec![support_bnb::run_support_bnb(
            case,
            bnb_config::SUPPORT_BNB_PLAIN,
            options.timeout,
            instrument,
        )?]),
        "bushy-ikkbz" => Ok(vec![support_bnb::run_support_bnb(
            case,
            options.bushy_config,
            options.timeout,
            instrument,
        )?]),
        "bf-bitmap-size-heap" => Ok(vec![run_best_first(
            case,
            PartnerMode::Bitmap,
            ScheduleMode::SizeHeap,
            false,
            options.timeout,
            options.trace,
            options.capture_pairs,
            options.capture_supports,
            support_state_mode,
            instrument,
        )?]),
        "bf-bitmap-size-bucket" => Ok(vec![run_best_first(
            case,
            PartnerMode::Bitmap,
            ScheduleMode::SizeBucket,
            false,
            options.timeout,
            options.trace,
            options.capture_pairs,
            options.capture_supports,
            support_state_mode,
            instrument,
        )?]),
        "all" => {
            let mut results = Vec::with_capacity(7);
            results.push(dpccp::run_dpccp(
                case,
                options.timeout,
                options.capture_pairs,
                options.capture_supports,
                instrument,
            )?);
            for mode in [PartnerMode::Scan, PartnerMode::Bitmap] {
                for stop in [true, false] {
                    results.push(run_best_first(
                        case,
                        mode,
                        ScheduleMode::CostHeap,
                        stop,
                        options.timeout,
                        options.trace,
                        options.capture_pairs,
                        options.capture_supports,
                        support_state_mode,
                        instrument,
                    )?);
                }
            }
            results.push(run_best_first(
                case,
                PartnerMode::Bitmap,
                ScheduleMode::SizeHeap,
                false,
                options.timeout,
                options.trace,
                options.capture_pairs,
                options.capture_supports,
                support_state_mode,
                instrument,
            )?);
            results.push(run_best_first(
                case,
                PartnerMode::Bitmap,
                ScheduleMode::SizeBucket,
                false,
                options.timeout,
                options.trace,
                options.capture_pairs,
                options.capture_supports,
                support_state_mode,
                instrument,
            )?);
            Ok(results)
        }
        other => Err(format!("unknown algorithm {other:?}")),
    }
}

/// Tables use BF Dense; products try bounded symmetry reductions before general search.
fn run_exact_auto<O: CardinalityOracle>(
    case: &PreparedCase<O>,
    options: &Options,
    instrument: bool,
) -> Result<Value, String> {
    if O::MODE == "exact-table" {
        let mut out = run_best_first(
            case,
            PartnerMode::Bitmap,
            ScheduleMode::CostDescSize,
            true,
            options.timeout,
            options.trace,
            options.capture_pairs,
            options.capture_supports,
            SupportStateMode::Dense,
            instrument,
        )?;
        out["algorithm"] = json!("exact-auto");
        out["dispatch_engine"] = json!("bf-dense-table");
        return Ok(out);
    }
    let started = Instant::now();
    let mut deadline = SearchDeadline::new(started, options.timeout);
    if let Some(layout) = weighted_twin::Layout::admit(case) {
        let mut stats = weighted_twin::Stats::default();
        let solution = layout.solve(case, &mut deadline, &mut stats)?;
        return finish_specialized(
            case,
            "weighted-twin",
            started,
            &deadline,
            solution,
            instrument.then_some(stats),
        );
    }
    let tree = case.factorized_tree().is_some();
    let has_pendant = !tree && case.graph.adjacency.iter().any(|&m| m.count_ones() == 1);
    let mut wing_seed = None;
    if has_pendant {
        let (outcome, stats) = cyclic_wings::solve(case, &mut deadline)?;
        match outcome {
            cyclic_wings::Outcome::Certified { cost, plan } => {
                return finish_specialized(
                    case,
                    "cyclic-wings",
                    started,
                    &deadline,
                    Some((cost, plan)),
                    instrument.then_some(stats),
                );
            }
            cyclic_wings::Outcome::TimedOut => {
                return finish_specialized(
                    case,
                    "cyclic-wings",
                    started,
                    &deadline,
                    None,
                    instrument.then_some(stats),
                );
            }
            cyclic_wings::Outcome::Feasible { cost, plan } => {
                wing_seed = Some((cost, plan));
            }
            cyclic_wings::Outcome::Skipped => {}
        }
    }
    if tree || case.graph.n > 20 {
        let (cfg, engine) = if tree {
            let config = if case.graph.n > 64 {
                bnb_config::EXACT_AUTO_WIDE_TREE
            } else {
                bnb_config::EXACT_AUTO_TREE
            };
            (config, "tree-bnb-quotient")
        } else if has_pendant {
            (bnb_config::EXACT_AUTO_CYCLIC_BNB, "cyclic-wings-bnb")
        } else {
            (
                bnb_config::SupportBnbConfig {
                    algorithm: "exact-auto",
                    ..bnb_config::SUPPORT_BNB
                },
                "support-bnb-cyclic",
            )
        };
        let elapsed = started.elapsed();
        let remaining = options.timeout.map(|t| t.saturating_sub(elapsed));
        let (mut out, engine) =
            match support_bnb::run_stage(case, cfg, remaining, instrument, wing_seed)? {
                support_bnb::Stage::Finished(mut row) => {
                    add_dispatch_time(&mut row, elapsed);
                    (row, engine)
                }
                support_bnb::Stage::MaximumTouch => (
                    mt_dp::run(case, None, started, deadline, instrument)?,
                    "mt-exact",
                ),
            };
        out["algorithm"] = json!("exact-auto");
        out["dispatch_engine"] = json!(engine);
        return Ok(out);
    }
    let elapsed = started.elapsed();
    let remaining_timeout = options.timeout.map(|t| t.saturating_sub(elapsed));
    let mut out = run_best_first(
        case,
        PartnerMode::Bitmap,
        ScheduleMode::CappedCostDescSize,
        true,
        remaining_timeout,
        options.trace,
        options.capture_pairs,
        options.capture_supports,
        SupportStateMode::Dense,
        instrument,
    )?;
    add_dispatch_time(&mut out, elapsed);
    out["algorithm"] = json!("exact-auto");
    out["dispatch_engine"] = json!("bf-dense-cyclic");
    Ok(out)
}

fn add_dispatch_time(out: &mut Value, elapsed: Duration) {
    for field in [
        "complete_algorithm_ns",
        "complete_algorithm_with_teardown_ns",
        "optimizer_wall_ns",
    ] {
        if let Some(prev) = out.get(field).and_then(|v| v.as_u64()) {
            out[field] = json!(u128::from(prev) + elapsed.as_nanos());
        }
    }
}

fn finish_specialized<O: CardinalityOracle>(
    case: &PreparedCase<O>,
    engine: &str,
    started: Instant,
    deadline: &SearchDeadline,
    solution: Option<(BigUint, JoinTree)>,
    stats: Option<impl serde::Serialize>,
) -> Result<Value, String> {
    let elapsed = started.elapsed().as_nanos();
    let completed = if let Some((cost, plan)) = solution {
        let validation_started = Instant::now();
        let verified = validate_plan(case, &plan)?;
        if verified.scaled_cost != cost {
            return Err(format!(
                "exact-auto: {engine} value {cost} differs from plan {}",
                verified.scaled_cost
            ));
        }
        let validation_ns = validation_started.elapsed().as_nanos();
        let root_card = case.card(case.graph.full)?;
        let normalized = &cost - root_card.borrow();
        Some(json!({
            "status": "optimal",
            "optimal": true,
            "complete_algorithm_ns": elapsed,
            "teardown_ns": 0u128,
            "complete_algorithm_with_teardown_ns": elapsed,
            "validation_ns": validation_ns,
            "value": case.original_value(&cost).to_string_exact(),
            "normalized_value": case.original_value(&normalized).to_string_exact(),
            "root_cardinality": case.original_value(root_card.borrow()).to_string_exact(),
            "plan": plan.to_json(),
            "plan_valid": true,
            "plan_internal_nodes": verified.internal_nodes,
        }))
    } else {
        None
    };
    // Recosting and exact value formatting can themselves exhaust the budget.
    let mut out = match completed {
        Some(row) if !deadline.reached_now() => row,
        _ => json!({
            "status": "timeout",
            "optimal": false,
            "optimizer_wall_ns": started.elapsed().as_nanos(),
            "complete_algorithm_ns": null,
            "complete_algorithm_with_teardown_ns": null,
            "teardown_ns": null,
            "validation_ns": null,
            "value": null,
            "normalized_value": null,
            "root_cardinality": null,
            "plan": null,
            "plan_valid": false,
            "plan_internal_nodes": null,
        }),
    };
    out["algorithm"] = json!("exact-auto");
    out["dispatch_engine"] = json!(engine);
    out["case"] = json!(case.name);
    out["n"] = json!(case.graph.n);
    out["m"] = json!(case.graph.m);
    out["counters_instrumented"] = json!(stats.is_some());
    out["cardinality_mode"] = json!(O::MODE);
    out["cardinality_rows"] = json!(case.cardinality_rows());
    out["stats"] = json!(stats);
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn specialized_completion_discards_a_late_witness() {
        let raw = InputCase {
            n: 4,
            m: 6,
            edges: vec![[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]],
            base_cards: Some(["2", "1", "1", "1"].map(str::to_owned).into()),
            edge_selectivities: Some(vec!["1e-300".into(); 6]),
            card_floor: Some("1".into()),
            ..InputCase::default()
        };
        let PreparedInput::Factorized(case) = PreparedInput::prepare(raw).unwrap() else {
            unreachable!()
        };
        let mut stats = weighted_twin::Stats::default();
        let started = Instant::now();
        let mut unlimited = SearchDeadline::new(started, None);
        let solution = weighted_twin::Layout::admit(&case)
            .unwrap()
            .solve(&case, &mut unlimited, &mut stats)
            .unwrap();
        assert!(solution.is_some());
        let expired = SearchDeadline::new(started, Some(Duration::ZERO));
        let row = finish_specialized(
            &case,
            "weighted-twin",
            started,
            &expired,
            solution,
            Some(stats),
        )
        .unwrap();
        assert_eq!(row["status"], "timeout");
        assert_eq!(row["optimal"], false);
        assert_eq!(row["plan_valid"], false);
        assert!(row["value"].is_null() && row["plan"].is_null());
    }
}
