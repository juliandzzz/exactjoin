"""Relate exact NR50/60 root structure to the full ablation run's probe count."""

from __future__ import annotations

import argparse
import gzip
import json
import sys
from collections.abc import Iterator
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import prod
from pathlib import Path
from typing import Any

from bench_suite_io import SUITE_ROOT, read_suite, validate_case

NR_INPUT = SUITE_ROOT / "neumann-radke-trees/nr-trees-n20-60.jsonl.gz"
ROOT_FEATURES = (
    "leaves",
    "max_degree",
    "diameter",
    "connected_supports",
    "contracting_arcs",
    "kernel_size",
    "root_cardinality",
    "cheap_edges_at_seed",
    "active_core_at_seed",
    "d2_over_seed_budget",
    "root_lb_over_seed",
)
TERMINAL_FEATURES = (
    "seed_over_terminal",
    "seed_budget_over_terminal_budget",
    "active_core_at_terminal",
)
FEATURES = ROOT_FEATURES + TERMINAL_FEATURES


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "full_run", type=Path, help="One solver configuration’s capped grid JSONL(.gz)"
    )
    parser.add_argument(
        "--reference",
        type=Path,
        help="Reference objectives across masks; probe counts only from the same mask as the grid",
    )
    parser.add_argument(
        "--summary",
        action="store_true",
        help="Print Spearman summary instead of joined JSONL",
    )
    parser.add_argument(
        "--exclude-terminal",
        action="append",
        default=[],
        metavar="CASE",
        help="Omit a contradicted terminal value from post-search diagnostics, not the probe counts",
    )
    args = parser.parse_args()
    rows = list(joined_rows(args.full_run, args.reference, set(args.exclude_terminal)))
    if args.summary:
        json.dump(rank_summary(rows), sys.stdout, indent=2, allow_nan=False)
        print()
    else:
        for row in rows:
            print(json.dumps(row, default=str, sort_keys=True))


def joined_rows(
    path: Path, reference_path: Path | None, exclude_terminal: set[str]
) -> Iterator[dict[str, Any]]:
    cases = {
        case["name"]: case for case in read_suite(NR_INPUT) if case["n"] in (50, 60)
    }
    if unknown := exclude_terminal - cases.keys():
        raise ValueError(f"unknown exclusions: {sorted(unknown)}")
    solves = read_solve_rows(path, cases)
    reference_solves = (
        read_solve_rows(reference_path, cases) if reference_path is not None else {}
    )
    if solves.keys() != cases.keys():
        raise ValueError(
            f"expected one full-run row for each of the {len(cases)} NR50/60 cases"
        )
    for name, grid in solves.items():
        case = cases[name]
        reference = reference_solves.get(name)
        same = (
            reference
            if reference is not None and reference.get("mask") == grid.get("mask")
            else None
        )
        reference_complete = reference is not None and reference["status"] == "optimal"
        grid_complete = grid["status"] == "optimal"
        if (
            reference_complete
            and grid_complete
            and Fraction(reference["opt_cost"]) != Fraction(grid["opt_cost"])
        ):
            raise ValueError(f"reference objective differs from the grid for {name}")
        ref_probes = (
            same["probes"] if same is not None and same["status"] == "optimal" else None
        )
        if ref_probes is not None:
            if grid_complete and ref_probes != grid["probes"]:
                raise ValueError(
                    f"same-mask reference probe count differs from the grid for {name}"
                )
            if ref_probes < grid["probes"]:
                raise ValueError(
                    f"same-mask reference finished below the grid cap for {name}"
                )
        solve = same if ref_probes is not None else grid
        value_row = reference if reference_complete else solve
        seed = Fraction(grid["initial_incumbent"])
        completed = solve["status"] == "optimal"
        terminal = (
            Fraction(value_row["opt_cost"])
            if value_row["status"] == "optimal" and name not in exclude_terminal
            else None
        )
        probe_lower = solve["probes"]
        if same is not None and ref_probes is None:
            if completed and same["probes"] > probe_lower:
                raise ValueError(
                    f"same-mask prefix exceeds completed probe count for {name}"
                )
            probe_lower = max(probe_lower, same["probes"])
        yield {
            "case": name,
            "n": case["n"],
            "status": solve["status"],
            "probes": solve["probes"] if completed else None,
            "probe_lower_bound": probe_lower,
            "reference_probes": ref_probes,
            "grid_status": grid["status"],
            "grid_probes": grid["probes"],
            "initial_incumbent": seed,
            "terminal_value": terminal,
            **root_features(case, seed, terminal),
        }


def read_solve_rows(path: Path, cases: dict[str, Any]) -> dict[str, Any]:
    opener = gzip.open if path.suffix == ".gz" else open
    solves = {}
    with opener(path, "rt", encoding="utf-8") as file:
        for line in file:
            row = json.loads(line)
            name = row["case"]
            if name not in cases:
                continue
            if name in solves:
                raise ValueError(f"duplicate solve for {name} in {path}")
            n = cases[name]["n"]
            if (row["n"], row["workload"]) != (n, f"NR{n}"):
                raise ValueError(f"wrong workload metadata for {name}")
            status, probes = row["status"], row["probes"]
            if status not in ("optimal", "probe-limit", "timeout"):
                raise ValueError(f"unexpected solve status for {name}: {status}")
            if not isinstance(probes, int) or probes < 0:
                raise ValueError(f"expected a nonnegative probe count for {name}")
            if (row["opt_cost"] is not None) != (status == "optimal"):
                raise ValueError(f"optimum/status mismatch for {name}")
            solves[name] = row
    return solves


def root_features(
    case: dict[str, Any], seed: Fraction, terminal: Fraction | None
) -> dict[str, Any]:
    validate_case(case)
    n = case["n"]
    edges = [tuple(edge) for edge in case["edges"]]
    if len(edges) != n - 1 or n < 3 or case.get("card_floor") is not None:
        raise ValueError(f"expected an unclamped factorized tree, got {case['name']}")
    bases = [Fraction(card) for card in case["base_cards"]]
    selectivities = dict(zip(edges, map(Fraction, case["edge_selectivities"])))
    adjacency = [set() for _ in range(n)]
    q = {}
    cherries = {}
    for (u, v), selectivity in selectivities.items():
        adjacency[u].add(v)
        adjacency[v].add(u)
        q[u, v] = bases[u] * selectivity
        q[v, u] = bases[v] * selectivity
        cherries[u, v] = bases[u] * bases[v] * selectivity

    @cache
    def rooted_count(u: int, parent: int) -> int:
        return prod(1 + rooted_count(v, u) for v in adjacency[u] if v != parent)

    @cache
    def min_multiplier(u: int, parent: int) -> Fraction:
        return q[u, parent] * prod(
            min(Fraction(1), min_multiplier(v, u)) for v in adjacency[u] if v != parent
        )

    # The edge separates two independent optional-branch minima.
    lambdas = {
        (u, v): cherry
        * prod(
            min(Fraction(1), min_multiplier(w, end))
            for end, other in ((u, v), (v, u))
            for w in adjacency[end]
            if w != other
        )
        for (u, v), cherry in cherries.items()
    }
    # Fix distinct preimages for the root and a cherry in the edge-bijection bound.
    root = prod(bases) * prod(selectivities.values())
    cmin = min(cherries.values())
    root_lb = root + max(
        cmin,
        sum(lambdas.values())
        + min(
            cherries[e] - lambdas[e] - lambdas[f]
            for e in edges
            for f in edges
            if e != f
        ),
    )
    d2 = min(
        (
            cherries[e] + cherries[f]
            for e, f in combinations(edges, 2)
            if set(e).isdisjoint(f)
        ),
        default=None,
    )
    if seed < root_lb or (terminal is not None and not root_lb <= terminal <= seed):
        raise ValueError(
            f"invalid root lower bound, terminal value or seed for {case['name']}"
        )

    def cheap_edges(cap: Fraction) -> list[tuple[int, int]]:
        return [edge for edge, cherry in cherries.items() if cherry < cap - root]

    seed_cheap = cheap_edges(seed)
    return {
        "leaves": sum(len(neighbors) == 1 for neighbors in adjacency),
        "max_degree": max(map(len, adjacency)),
        "diameter": tree_diameter(adjacency),
        # Sum by unique topmost vertex in the tree rooted at vertex zero.
        "connected_supports": sum(rooted_count(u, p) for u, p, _ in walk(adjacency, 0)),
        "contracting_arcs": sum(factor < 1 for factor in q.values()),
        "kernel_size": expanding_kernel_size(adjacency, q),
        "root_cardinality": root,
        "root_lb": root_lb,
        "d2": d2,
        "cheap_edges_at_seed": len(seed_cheap),
        "active_core_at_seed": active_core_size(adjacency, seed_cheap),
        "d2_over_seed_budget": d2 / (seed - root)
        if d2 is not None and seed > root
        else None,
        "root_lb_over_seed": root_lb / seed if seed else None,
        "seed_over_terminal": seed / terminal if terminal else None,
        "seed_budget_over_terminal_budget": (seed - root) / (terminal - root)
        if terminal is not None and terminal > root
        else None,
        "active_core_at_terminal": active_core_size(adjacency, cheap_edges(terminal))
        if terminal is not None
        else None,
    }


def walk(adjacency: list[set[int]], start: int) -> Iterator[tuple[int, int, int]]:
    pending = [(start, -1, 0)]
    while pending:
        u, parent, distance = pending.pop()
        yield u, parent, distance
        pending.extend((v, u, distance + 1) for v in adjacency[u] if v != parent)


def tree_diameter(adjacency: list[set[int]]) -> int:
    end, _, _ = max(walk(adjacency, 0), key=lambda visit: visit[2])
    return max(distance for _, _, distance in walk(adjacency, end))


def active_core_size(
    adjacency: list[set[int]], cheap_edges: list[tuple[int, int]]
) -> int:
    terminals = {v for edge in cheap_edges for v in edge}
    if not terminals:
        return 0
    core = set(range(len(adjacency)))
    while peeled := {v for v in core - terminals if len(adjacency[v] & core) <= 1}:
        core -= peeled
    return len(core)


def expanding_kernel_size(
    adjacency: list[set[int]], q: dict[tuple[int, int], Fraction]
) -> int:
    remaining = set(range(len(adjacency)))
    while len(remaining) > 2:
        peeled = []
        for u in sorted(remaining):
            neighbors = adjacency[u] & remaining
            if len(neighbors) == 1 and q[u, next(iter(neighbors))] >= 1:
                peeled.append(u)
                if len(remaining) - len(peeled) == 2:
                    break
        if not peeled:
            break
        remaining.difference_update(peeled)
    return len(remaining)


def rank_summary(rows: list[dict[str, Any]]) -> list[dict[str, Any]]:
    import polars as pl

    if any(row["grid_status"] not in ("optimal", "probe-limit") for row in rows):
        raise ValueError(
            "grid observations must be completions or share a deterministic probe limit"
        )
    capped = {row["grid_probes"] for row in rows if row["grid_status"] == "probe-limit"}
    if len(capped) > 1 or (
        capped and max(row["grid_probes"] for row in rows) > max(capped)
    ):
        raise ValueError("full-run rows do not share a common probe limit")
    summary = []
    for n in ("pooled", 50, 60):
        group = [row for row in rows if n == "pooled" or row["n"] == n]
        completed = [row for row in group if row["status"] == "optimal"]
        censored = [row for row in group if row["status"] != "optimal"]
        same_mask_reference = [
            row for row in group if row.get("reference_probes") is not None
        ]
        cohorts = [
            ("clipped", group, "grid_probes"),
            ("clipped_terminal", group, "grid_probes"),
            ("completed", completed, "probes"),
        ]
        if same_mask_reference:
            cohorts.append(
                ("same_mask_reference", same_mask_reference, "reference_probes")
            )
        # An unknown magnitude can still have an exact rank: a lone censored
        # observation strictly beyond the largest completion is unambiguously last.
        if not censored or (
            len(censored) == 1
            and completed
            and censored[0]["probe_lower_bound"]
            > max(row["probes"] for row in completed)
        ):
            cohorts.append(("identified", group, "probe_lower_bound"))
        for cohort, data, response in cohorts:
            columns = {"probes": [row[response] for row in data]}
            for feature in FEATURES:
                values = [row[feature] for row in data]
                ordered = {
                    value: i for i, value in enumerate(sorted(set(values) - {None}))
                }
                columns[feature] = [ordered.get(value) for value in values]
            lf = pl.LazyFrame(columns)
            if cohort == "clipped_terminal":
                usable = TERMINAL_FEATURES
            elif cohort in ("clipped", "identified"):
                usable = ROOT_FEATURES
            else:
                usable = FEATURES
            expressions = []
            for feature in usable:
                x = pl.col(feature).drop_nulls()
                y = pl.col("probes").filter(pl.col(feature).is_not_null())
                expressions.extend(
                    (
                        x.len().alias(f"{feature}_pairs"),
                        x.n_unique().alias(f"{feature}_distinct_feature"),
                        y.n_unique().alias(f"{feature}_distinct_probes"),
                        pl.corr(x.rank("average"), y.rank("average")).alias(
                            f"{feature}_rho"
                        ),
                    )
                )
            agg = lf.select(expressions).collect().row(0, named=True)
            for feature in usable:
                result = {
                    key: agg[f"{feature}_{key}"]
                    for key in (
                        "pairs",
                        "distinct_feature",
                        "distinct_probes",
                        "rho",
                    )
                }
                if result["distinct_feature"] < 2 or result["distinct_probes"] < 2:
                    result["rho"] = None
                summary.append({"n": n, "cohort": cohort, "feature": feature, **result})
    return summary


if __name__ == "__main__":
    main()
