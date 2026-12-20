#!/usr/bin/env python3
"""Analyze algorithm-only R174 timings with paired session statistics and Polars."""
from __future__ import annotations

import argparse
import itertools
import json
import math
import random
import statistics
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path
from typing import Any

import polars as pl

ROOT = Path(__file__).resolve().parents[2]
CONFIGS = ("N-R172", "M-BU0", "M-TDS")
MUTABLE_CONFIGS = ("M-BU0", "M-TDS")
PAIRS = 5
REQUESTS = 5
BOOTSTRAP_REPLICATES = 10_000
EQUIVALENCE_BAND = (0.90, 1.10)


def read_jsonl(path: Path) -> list[dict[str, Any]]:
    with path.open(encoding="utf-8") as source:
        return [json.loads(line) for line in source if line.strip()]


def write_json(path: Path, value: Any) -> None:
    with path.open("w", encoding="utf-8") as target:
        json.dump(value, target, ensure_ascii=False, sort_keys=True, indent=2, allow_nan=False)
        target.write("\n")


def write_jsonl(path: Path, rows: list[dict[str, Any]]) -> None:
    with path.open("w", encoding="utf-8") as target:
        for row in rows:
            target.write(json.dumps(row, ensure_ascii=False, sort_keys=True, separators=(",", ":")) + "\n")


def quantile(values: list[float], probability: float) -> float:
    ordered = sorted(values)
    if not ordered:
        raise ValueError("cannot compute a quantile of an empty sample")
    position = (len(ordered) - 1) * probability
    low = int(position)
    high = min(low + 1, len(ordered) - 1)
    fraction = position - low
    return ordered[low] * (1.0 - fraction) + ordered[high] * fraction


def distribution(values: list[float]) -> dict[str, Any]:
    return {
        "count": len(values),
        "median": statistics.median(values),
        "q25": quantile(values, 0.25),
        "q75": quantile(values, 0.75),
        "min": min(values),
        "max": max(values),
    }


def int_counters(value: Any) -> dict[str, int]:
    if not isinstance(value, dict):
        return {}
    return {
        key: int(item)
        for key, item in value.items()
        if isinstance(item, int) and not isinstance(item, bool) and not key.endswith("_ns")
    }


def request_measurement(config: str, request: dict[str, Any]) -> dict[str, Any]:
    if config == "N-R172":
        internal = request["internal_phase_ns"]
        phases = internal["solver_result_phase_ns"]
        complete = phases.get("complete_algorithm_ns")
        core = phases.get("search_core_ns")
        if not isinstance(complete, int) or not isinstance(core, int):
            raise ValueError("Native success response lacks complete-algorithm/search-core timings")
        counters = int_counters(request.get("validation", {}).get("native_stats"))
        if not counters:
            counters = int_counters(internal.get("search_work_counters"))
        phase_values = {
            key: phases.get(key)
            for key in ("algorithm_pre_reconstruction_ns", "state_initialization_ns",
                        "search_core_ns", "reconstruction_ns")
        }
    else:
        events = request.get("events", [])
        optimizer = next((event for event in events if event.get("event") == "optimizer"), None)
        astar = next((event for event in events if event.get("event") == "astar"), None)
        if optimizer is None or astar is None:
            raise ValueError(f"{config} response lacks optimizer/AStar diagnostic events")
        fields = ("plan_table_init_ns", "source_state_seed_ns", "join_order_enumeration_ns", "join_plan_build_ns")
        if any(not isinstance(optimizer.get(key), int) for key in fields):
            raise ValueError(f"{config} response lacks a required complete-algorithm phase")
        complete = sum(optimizer[key] for key in fields)
        core = astar.get("search_ns")
        if not isinstance(core, int):
            raise ValueError(f"{config} response lacks AStar search-core time")
        counters = int_counters(astar)
        phase_values = {
            "plan_table_init_ns": optimizer["plan_table_init_ns"],
            "source_state_seed_ns": optimizer["source_state_seed_ns"],
            "source_plan_ns_excluded": optimizer.get("source_plan_ns"),
            "search_setup_ns": astar.get("setup_ns"),
            "search_state_init_ns": astar.get("state_init_ns"),
            "search_core_ns": core,
            "astar_reconstruction_ns": astar.get("reconstruction_ns"),
            "join_order_enumeration_ns": optimizer["join_order_enumeration_ns"],
            "join_plan_build_ns": optimizer["join_plan_build_ns"],
            "remaining_plan_ns_excluded": optimizer.get("remaining_plan_ns"),
        }
    if complete <= 0 or core < 0:
        raise ValueError(f"invalid timing values: complete={complete}, search_core={core}")
    validation = request.get("validation", {})
    if validation.get("independent_plan_valid") is not True:
        raise ValueError("independent plan validation failed or is absent")
    if config == "N-R172":
        objective = validation.get("reported_optimum_original_units")
    else:
        objective = validation.get("exact_witness_objective_original_units")
    if objective is None:
        raise ValueError(f"{config} response has no validated exact objective")
    return {
        "complete_algorithm_ns": complete,
        "search_core_ns": core,
        "phase_ns": phase_values,
        "counters": counters,
        "objective": str(objective),
        "parent_request_ns": request.get("external_request_write_to_complete_response_ns"),
    }


def canonical_objective(value: str) -> str:
    rational = Fraction(value)
    return f"{rational.numerator}/{rational.denominator}"


def counter_medians(requests: list[dict[str, Any]]) -> dict[str, int]:
    keys = sorted({key for row in requests for key in row["measurement"]["counters"]})
    result = {}
    for key in keys:
        values = [row["measurement"]["counters"][key] for row in requests
                  if key in row["measurement"]["counters"]]
        if values:
            result[key] = int(statistics.median(values))
    return result


def rank_values(values: list[float]) -> list[float]:
    order = sorted(range(len(values)), key=values.__getitem__)
    ranks = [0.0] * len(values)
    start = 0
    while start < len(order):
        end = start + 1
        while end < len(order) and values[order[end]] == values[order[start]]:
            end += 1
        rank = (start + 1 + end) / 2.0
        for position in range(start, end):
            ranks[order[position]] = rank
        start = end
    return ranks


def pearson(left: list[float], right: list[float]) -> float | None:
    if len(left) != len(right) or len(left) < 2:
        return None
    ml = statistics.mean(left)
    mr = statistics.mean(right)
    dl = [value - ml for value in left]
    dr = [value - mr for value in right]
    denom = math.sqrt(sum(value * value for value in dl) * sum(value * value for value in dr))
    return None if denom == 0 else sum(a * b for a, b in zip(dl, dr, strict=True)) / denom


def spearman(left: list[float], right: list[float]) -> float | None:
    return pearson(rank_values(left), rank_values(right))


def paired_ratio_report(ratios: list[float]) -> dict[str, Any]:
    if len(ratios) != PAIRS:
        raise ValueError(f"expected {PAIRS} paired session ratios, got {len(ratios)}")
    bootstrap = [statistics.median(draw) for draw in itertools.product(ratios, repeat=PAIRS)]
    return {
        "paired_session_ratios": ratios,
        "median_speedup": statistics.median(ratios),
        "min_session_ratio": min(ratios),
        "max_session_ratio": max(ratios),
        "paired_session_bootstrap_95_percentile_ci": [quantile(bootstrap, 0.025), quantile(bootstrap, 0.975)],
        "bootstrap_resamples": len(bootstrap),
        "ratio_gt_1_favors_native": True,
    }


def fixed_workload_bootstrap(per_query_ratios: list[list[float]], seed: int) -> list[float]:
    rng = random.Random(seed)
    estimates = []
    for _ in range(BOOTSTRAP_REPLICATES):
        query_estimates = [statistics.median(rng.choice(ratios) for _ in range(PAIRS))
                           for ratios in per_query_ratios]
        estimates.append(statistics.median(query_estimates))
    return estimates


def validate_sessions(rows: list[dict[str, Any]]) -> None:
    if len(rows) != 49 * len(CONFIGS) * PAIRS:
        raise ValueError(f"expected 735 sessions; found {len(rows)}")
    if any(row.get("status") != "complete" for row in rows):
        raise ValueError("campaign contains incomplete sessions")
    keys = [(row["query_id"], row["configuration"], row["paired_round"]) for row in rows]
    if len(set(keys)) != len(keys):
        raise ValueError("duplicate query/configuration/session-round record")
    query_ids = {row["query_id"] for row in rows}
    if len(query_ids) != 49 or {row["configuration"] for row in rows} != set(CONFIGS):
        raise ValueError("session file does not contain exactly 49 queries and all 3 configurations")
    for query_id in query_ids:
        for config in CONFIGS:
            rounds = sorted(row["paired_round"] for row in rows
                            if row["query_id"] == query_id and row["configuration"] == config)
            if rounds != list(range(1, PAIRS + 1)):
                raise ValueError(f"missing paired rounds for {query_id}/{config}: {rounds}")


def analyze(results_dir: Path) -> None:
    raw_sessions = read_jsonl(results_dir / "sessions.jsonl")
    validate_sessions(raw_sessions)
    feature_payload = json.loads((results_dir / "query_features.json").read_text(encoding="utf-8"))
    features = {row["query_id"]: row for row in feature_payload["queries"]}
    if len(features) != 49:
        raise ValueError("expected exactly 49 frozen query feature records")

    request_rows: list[dict[str, Any]] = []
    session_rows: list[dict[str, Any]] = []
    by_query: dict[str, dict[str, dict[int, dict[str, Any]]]] = defaultdict(lambda: defaultdict(dict))
    objective_sets: dict[str, dict[str, set[str]]] = defaultdict(lambda: defaultdict(set))
    backend_counts: Counter[str] = Counter()
    validation_counts = Counter()

    for record in raw_sessions:
        query_id = record["query_id"]
        config = record["configuration"]
        session = record["session"]
        if session.get("warmup_count") != REQUESTS or session.get("timed_request_count") != REQUESTS:
            raise ValueError(f"bad request counts in {query_id}/{config}")
        backend = session.get("actual_support_state_backend") if config == "N-R172" else None
        if backend is not None:
            backend_counts[backend] += 1
        requests = []
        for request in session["timed"]:
            measurement = request_measurement(config, request)
            objective_sets[query_id][config].add(canonical_objective(measurement["objective"]))
            validation_counts["timed"] += 1
            requests.append({"request": request, "measurement": measurement})
            request_rows.append({
                "query_id": query_id, "configuration": config,
                "paired_round": record["paired_round"], "position": request["position"],
                "complete_algorithm_ns": measurement["complete_algorithm_ns"],
                "search_core_ns": measurement["search_core_ns"],
                "parent_request_ns_diagnostic": measurement["parent_request_ns"],
                "actual_support_state_backend": backend,
                "phase_ns": measurement["phase_ns"],
                "search_counters": measurement["counters"],
                "plan_valid": request["validation"].get("independent_plan_valid"),
            })
        for request in session["warmups"]:
            measurement = request_measurement(config, request)
            objective_sets[query_id][config].add(canonical_objective(measurement["objective"]))
            validation_counts["warmup"] += 1

        phase_keys = sorted({key for item in requests for key in item["measurement"]["phase_ns"]})
        phase_medians = {
            key: int(statistics.median([item["measurement"]["phase_ns"][key] for item in requests
                                        if isinstance(item["measurement"]["phase_ns"].get(key), int)]))
            for key in phase_keys
            if any(isinstance(item["measurement"]["phase_ns"].get(key), int) for item in requests)
        }
        complete_values = [item["measurement"]["complete_algorithm_ns"] for item in requests]
        core_values = [item["measurement"]["search_core_ns"] for item in requests]
        session_row = {
            "query_id": query_id,
            "configuration": config,
            "paired_round": record["paired_round"],
            "complete_algorithm_ns": int(statistics.median(complete_values)),
            "search_core_ns": int(statistics.median(core_values)),
            "complete_request_ns_diagnostic": int(statistics.median([
                item["measurement"]["parent_request_ns"] for item in requests
                if isinstance(item["measurement"]["parent_request_ns"], int)
            ])) if any(isinstance(item["measurement"]["parent_request_ns"], int) for item in requests) else None,
            "phase_medians_ns": phase_medians,
            "counter_medians": counter_medians(requests),
            "actual_support_state_backend": backend,
            "timed_request_count": len(requests),
            "warmup_count": len(session["warmups"]),
        }
        session_rows.append(session_row)
        by_query[query_id][config][record["paired_round"]] = session_row

    for query_id in sorted(by_query):
        by_config = objective_sets[query_id]
        objectives = {value for config in CONFIGS for value in by_config[config]}
        if any(len(by_config[config]) != 1 for config in CONFIGS) or len(objectives) != 1:
            raise ValueError(f"validated objectives differ across configurations for {query_id}: {by_config}")

    query_summaries: list[dict[str, Any]] = []
    complete_ratio_lists: dict[str, list[list[float]]] = {config: [] for config in MUTABLE_CONFIGS}
    core_ratio_lists: dict[str, list[list[float]]] = {config: [] for config in MUTABLE_CONFIGS}
    ratio_rows: list[dict[str, Any]] = []
    query_timing_dist: dict[str, dict[str, list[int]]] = defaultdict(lambda: defaultdict(list))
    for query_id in sorted(by_query):
        query = {"query_id": query_id, **features[query_id]}
        for config in CONFIGS:
            sessions = [by_query[query_id][config][round_index] for round_index in range(1, PAIRS + 1)]
            complete = [row["complete_algorithm_ns"] for row in sessions]
            core = [row["search_core_ns"] for row in sessions]
            query[config] = {
                "complete_algorithm_session_medians_ns": complete,
                "complete_algorithm_median_ns": int(statistics.median(complete)),
                "search_core_session_medians_ns": core,
                "search_core_median_ns": int(statistics.median(core)),
                "phase_medians_by_session_ns": [row["phase_medians_ns"] for row in sessions],
                "counter_medians_by_session": [row["counter_medians"] for row in sessions],
                "actual_support_state_backends": sorted({row["actual_support_state_backend"] for row in sessions
                                                          if row["actual_support_state_backend"] is not None}),
            }
            query_timing_dist[config]["complete_algorithm_ns"].append(query[config]["complete_algorithm_median_ns"])
            query_timing_dist[config]["search_core_ns"].append(query[config]["search_core_median_ns"])

        for mutable in MUTABLE_CONFIGS:
            complete_ratios = [by_query[query_id][mutable][r]["complete_algorithm_ns"] /
                               by_query[query_id]["N-R172"][r]["complete_algorithm_ns"]
                               for r in range(1, PAIRS + 1)]
            core_ratios = [by_query[query_id][mutable][r]["search_core_ns"] /
                           by_query[query_id]["N-R172"][r]["search_core_ns"]
                           for r in range(1, PAIRS + 1)]
            complete_ratio_lists[mutable].append(complete_ratios)
            core_ratio_lists[mutable].append(core_ratios)
            query["paired_speedups"] = query.get("paired_speedups", {})
            query["paired_speedups"][mutable] = {
                "complete_algorithm": paired_ratio_report(complete_ratios),
                "search_core": paired_ratio_report(core_ratios),
            }
            ratio_rows.append({
                "query_id": query_id,
                "comparison": f"{mutable}/N-R172",
                "speedup": statistics.median(complete_ratios),
                "core_speedup": statistics.median(core_ratios),
                "n": features[query_id]["n"],
                "connected_support_count": features[query_id]["connected_support_count"],
                "density_bin": features[query_id]["density_bin"],
                "size_band": ("6-8" if features[query_id]["n"] <= 8 else
                              "9-12" if features[query_id]["n"] <= 12 else "13-16"),
            })
        query_summaries.append(query)

    comparison_summaries = {}
    for mutable in MUTABLE_CONFIGS:
        complete_values = [statistics.median(ratios) for ratios in complete_ratio_lists[mutable]]
        core_values = [statistics.median(ratios) for ratios in core_ratio_lists[mutable]]
        complete_boot = fixed_workload_bootstrap(complete_ratio_lists[mutable], 174 + (0 if mutable == "M-BU0" else 1))
        core_boot = fixed_workload_bootstrap(core_ratio_lists[mutable], 176 + (0 if mutable == "M-BU0" else 1))
        comparison_summaries[mutable] = {
            "ratio_definition": f"{mutable} complete algorithm time / N-R172 complete algorithm time; >1 favors Native",
            "complete_algorithm_speedup_distribution_across_49_queries": distribution(complete_values),
            "complete_algorithm_fixed_workload_hierarchical_session_bootstrap_95_ci": [
                quantile(complete_boot, 0.025), quantile(complete_boot, 0.975)],
            "complete_algorithm_bootstrap_replicates": BOOTSTRAP_REPLICATES,
            "complete_algorithm_query_counts": {
                "native_at_least_10_percent_faster_point_estimate": sum(value > 1.10 for value in complete_values),
                "mutable_at_least_10_percent_faster_point_estimate": sum(value < 0.90 for value in complete_values),
                "within_10_percent_equivalence_band": sum(0.90 <= value <= 1.10 for value in complete_values),
                "per_query_ci_excludes_1_favoring_native": sum(
                    query_summaries[i]["paired_speedups"][mutable]["complete_algorithm"][
                        "paired_session_bootstrap_95_percentile_ci"][0] > 1.0
                    for i in range(len(query_summaries))),
                "per_query_ci_excludes_1_favoring_mutable": sum(
                    query_summaries[i]["paired_speedups"][mutable]["complete_algorithm"][
                        "paired_session_bootstrap_95_percentile_ci"][1] < 1.0
                    for i in range(len(query_summaries))),
            },
            "search_core_speedup_distribution_across_49_queries": distribution(core_values),
            "search_core_fixed_workload_hierarchical_session_bootstrap_95_ci": [
                quantile(core_boot, 0.025), quantile(core_boot, 0.975)],
            "per_query_complete_algorithm_speedups": {
                query["query_id"]: query["paired_speedups"][mutable]["complete_algorithm"]
                for query in query_summaries
            },
        }

    config_summaries = {}
    for config in CONFIGS:
        algorithm = query_timing_dist[config]["complete_algorithm_ns"]
        core = query_timing_dist[config]["search_core_ns"]
        session_algorithm = [row["complete_algorithm_ns"] for row in session_rows if row["configuration"] == config]
        request_algorithm = [row["complete_algorithm_ns"] for row in request_rows if row["configuration"] == config]
        config_summaries[config] = {
            "primary_complete_algorithm_time_median_of_49_query_medians_ns": int(statistics.median(algorithm)),
            "primary_complete_algorithm_time_distribution_of_query_medians_ns": distribution(algorithm),
            "search_core_time_median_of_49_query_medians_ns": int(statistics.median(core)),
            "search_core_time_distribution_of_query_medians_ns": distribution(core),
            "pooled_session_median_complete_algorithm_ns": distribution(session_algorithm),
            "pooled_timed_request_complete_algorithm_ns": distribution(request_algorithm),
            "session_count": sum(row["configuration"] == config for row in session_rows),
            "timed_request_count": sum(row["configuration"] == config for row in request_rows),
        }

    ratio_df = pl.DataFrame(ratio_rows).lazy()
    structural = {
        "by_density_bin": ratio_df.group_by(["comparison", "density_bin"]).agg(
            pl.col("query_id").count().alias("query_count"),
            pl.col("speedup").median().alias("median_complete_algorithm_speedup"),
            pl.col("speedup").quantile(0.25).alias("q25"),
            pl.col("speedup").quantile(0.75).alias("q75"),
            pl.col("core_speedup").median().alias("median_search_core_speedup"),
        ).sort(["comparison", "density_bin"]).collect().to_dicts(),
        "by_size_band": ratio_df.group_by(["comparison", "size_band"]).agg(
            pl.col("query_id").count().alias("query_count"),
            pl.col("speedup").median().alias("median_complete_algorithm_speedup"),
            pl.col("speedup").quantile(0.25).alias("q25"),
            pl.col("speedup").quantile(0.75).alias("q75"),
            pl.col("core_speedup").median().alias("median_search_core_speedup"),
        ).sort(["comparison", "size_band"]).collect().to_dicts(),
    }
    structural["spearman_correlations_with_log_complete_algorithm_speedup"] = {}
    for mutable in MUTABLE_CONFIGS:
        rows = [row for row in ratio_rows if row["comparison"] == f"{mutable}/N-R172"]
        logs = [math.log(row["speedup"]) for row in rows]
        structural["spearman_correlations_with_log_complete_algorithm_speedup"][mutable] = {
            "n": spearman([float(row["n"]) for row in rows], logs),
            "connected_support_count": spearman([float(row["connected_support_count"]) for row in rows], logs),
        }

    backends = sorted(backend_counts)
    if not backends or sum(backend_counts.values()) != 49 * PAIRS:
        raise ValueError(f"Native backend selection evidence incomplete: {backend_counts}")
    objectives_checked = sum(len(values) for per_config in objective_sets.values() for values in per_config.values())
    analysis = {
        "schema_version": 1,
        "task": "QJ-R174",
        "query_count": 49,
        "session_count": len(session_rows),
        "timed_request_count": len(request_rows),
        "validation": {
            "validated_timed_requests": validation_counts["timed"],
            "validated_warmup_requests": validation_counts["warmup"],
            "all_plans_independently_valid": True,
            "exact_objectives_agree_across_configurations": True,
            "unique_query_configuration_objective_values": objectives_checked,
            "Native_actual_support_state_backend_session_counts": dict(backend_counts),
            "Native_actual_support_state_backends": backends,
        },
        "timing_boundary": {
            "primary": "complete algorithm time; input parsing and generic input representations excluded",
            "N-R172": "algorithm_pre_reconstruction_ns (from run_best_first entry through algorithm state initialization, full early-stop search and root completion check) + reconstruction_ns; ends after reconstruct_tree and before plan validation, exact result formatting, stats serialization and JSON output",
            "M-BU0/M-TDS": "plan_table_init_ns + source_state_seed_ns + join_order_enumeration_ns + join_plan_build_ns; excludes generic source scan/filter Producer construction and remaining non-join plan work",
            "search_core": "Native search_core_ns; Mutable AStar event search_ns",
            "ratios": "Mutable/N-R172; ratios above 1 favor Native",
        },
        "configuration_summaries": config_summaries,
        "paired_comparisons": comparison_summaries,
        "structure_relationships": structural,
        "counter_semantics": {
            "Native": "Best-First settled support states, candidate relaxations/legal connected pairs, and support-state/heap/index counters describe Native operations.",
            "Mutable": "AStar expanded search states, generated successors, duplicate/pruning outcomes and queue events describe Mutable operations.",
            "interpretation": "Do not treat similarly named counters as equivalent work units; compare within-solver counts and the elapsed phase measurements.",
        },
        "uncertainty": {
            "per_query": "exact resampling of five paired session ratios with replacement (5^5 = 3,125 draws)",
            "workload": "10,000 fixed-workload hierarchical bootstrap replicates; session pairs resampled within each of the same 49 queries, then the median query speedup; query set not resampled",
            "scope": "uncertainty describes repeated sessions on the fixed stratified R166 pilot, not the full 13,646-query population",
        },
    }
    write_jsonl(results_dir / "request_metrics.jsonl", request_rows)
    write_jsonl(results_dir / "session_metrics.jsonl", session_rows)
    write_jsonl(results_dir / "query_summary.jsonl", query_summaries)
    write_json(results_dir / "analysis.json", analysis)
    print(json.dumps({
        "queries": 49,
        "sessions": len(session_rows),
        "timed_requests": len(request_rows),
        "native_backends": dict(backend_counts),
        "complete_algorithm_medians_ns": {
            config: config_summaries[config]["primary_complete_algorithm_time_median_of_49_query_medians_ns"]
            for config in CONFIGS
        },
        "paired_speedup_medians": {
            config: comparison_summaries[config]["complete_algorithm_speedup_distribution_across_49_queries"]["median"]
            for config in MUTABLE_CONFIGS
        },
        "results_dir": str(results_dir),
    }, sort_keys=True), flush=True)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--results-dir", type=Path, default=ROOT / "analysis/qj-r174/results")
    args = parser.parse_args()
    analyze(args.results_dir.resolve())
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
