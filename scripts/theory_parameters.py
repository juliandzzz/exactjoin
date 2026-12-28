"""Measure strict root-budget parameters on the frozen join-order suites.

Requires Python >=3.10 and Cargo nightly single-file scripts. The sibling Rust
adapter calls the actual SupportBnB GOO and LinDP seed (up to six exact IKKBZ
root orders, interval DP on the best two, and up to six one-cut seeds for
n >= 16). Exact path interval DP and the native exact star order are explicit
alternatives; an opaque table is measured with GOO and is never factorized.

U is a root-inclusive feasible cost, not a timeout or necessarily an optimum.
The native stored label is used even if a later shared-subplan update makes
its reconstructed witness cheaper. Each measured witness is validated and
must be no more expensive than U.
Raw threshold D = U - C(V). On factorized trees, also measure the expanding
kernel R at D_R = min(U - C(V) + C(R), max(0, U - sum_peeled lambda_V)) - C(R).
This is the static entry-cap projection of the native lower-bound probe,
not a trace of later search; it is computed even on path/star fast paths.
A nonpositive threshold yields an empty cheap-edge graph.
A contracting undirected edge has at least one oriented q = b_child*f < 1;
contracting arcs count the individual orientations.

Protected core is the Steiner hull of the cheap endpoints on a tree (0 if
none); on a cyclic graph it is the cheap-endpoint-protected 2-core and is
not a Steiner hull. Active core additionally restores floor-unsafe attached
branches of a factorized tree. Its prefix box multiplies 1 + the number of
native normalized heavy blocks at each anchor; its exact size and the
ceiling of its base-2 logarithm are reported (empty product = 1).
"""

import argparse
import json
import subprocess
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import prod
from pathlib import Path

from bench_suite_io import read_suite

BENCHMARKS = Path(__file__).resolve().parents[1] / "benchmarks"
SUITES = (
    "NR20",
    "NR30",
    "NR40",
    "NR50",
    "NR60",
    "SQLite64",
    "QG-star",
    "QG-snowflake",
    "JOB-113",
    "CEB-49",
)
METRICS = (
    "n",
    "leaves",
    "cheap_edges",
    "cheap_vertices",
    "cheap_matching",
    "protected_core",
    "active_core",
    "contracting_edges",
    "contracting_arcs",
    "prefix_box_ceil_log2",
)
SMALL = (2, 4, 8, 12, 16)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--suite", nargs="+", choices=SUITES, default=SUITES)
    parser.add_argument(
        "--cases", action="store_true", help="emit exact per-case rows as JSON Lines"
    )
    args = parser.parse_args()
    suites = load_suites(args.suite)
    for suite, rows in measure_suites(suites).items():
        if args.cases:
            for row in rows:
                print(json.dumps({"suite": suite, **row}))
        else:
            print(json.dumps({"suite": suite, **summarize(rows)}))


def measure_suites(suites):
    source = Path(__file__).with_name("theory_parameters_native.rs").resolve()
    cases = [(suite, case) for suite, group in suites.items() for case in group]
    native = subprocess.run(
        ["cargo", "+nightly", "-Zscript", str(source)],
        cwd=BENCHMARKS.parent,
        input="".join(
            json.dumps(case, separators=(",", ":")) + "\n" for _, case in cases
        ),
        encoding="utf-8",
        stdout=subprocess.PIPE,
        check=True,
    )
    rows = {suite: [] for suite in suites}
    for (suite, case), line in zip(cases, native.stdout.splitlines(), strict=True):
        snapshot = json.loads(line)
        if snapshot["name"] != case["name"]:
            raise ValueError(f"missing or misordered native output for {case['name']}")
        rows[suite].append(measure(case, snapshot))
    return rows


def load_suites(requested):
    suites = {key: [] for key in requested}
    files = (
        (
            SUITES[:5],
            "neumann-radke-trees/nr-trees-n20-60.jsonl.gz",
            lambda c: f"NR{c['n']}",
        ),
        (
            ("SQLite64",),
            "sqlite-select5/select5-trees.jsonl.gz",
            lambda c: f"SQLite{c['n']}",
        ),
        (
            SUITES[6:8],
            "qgrael-stress/stress-suite.jsonl.gz",
            lambda c: f"QG-{c['name'].split('-')[1]}",
        ),
        (("JOB-113",), "job-113/native-inputs.jsonl.gz", lambda _: "JOB-113"),
        (("CEB-49",), "ceb-pilot-49/inputs/native-inputs.jsonl.gz", lambda _: "CEB-49"),
    )
    for relevant, path, label in files:
        if not any(key in suites for key in relevant):
            continue
        for case in read_suite(BENCHMARKS / path):
            suite = label(case)
            if suite in suites:
                suites[suite].append(case)
    for key, cases in suites.items():
        if not cases:
            raise ValueError(f"empty or missing benchmark suite: {key}")
    return suites


def measure(case, snapshot):
    n = case["n"]
    full = (1 << n) - 1
    adj = [0] * n
    for u, v in case["edges"]:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    is_tree = len(case["edges"]) == n - 1
    cherries = [(mask, Fraction(value)) for mask, value in snapshot["cherries"]]
    upper = Fraction(snapshot["upper"])
    root = Fraction(snapshot["root_cardinality"])
    raw = core_metrics(adj, is_tree, cherries, full, upper - root, snapshot["core"])
    residual = None
    if (r := snapshot["residual"]) is not None:
        budget = Fraction(r["cap"]) - Fraction(r["root_cardinality"])
        residual = {
            **core_metrics(adj, is_tree, cherries, r["support"], budget, r["core"]),
            "support": hex(r["support"]),
            "cap": r["cap"],
            "root_cardinality": r["root_cardinality"],
            "peeled_lambda_sum": r["peeled_lambda_sum"],
        }
    return {
        "name": case["name"],
        "budget_source": snapshot["budget_source"],
        "topology": "tree" if is_tree else "cyclic",
        "upper": str(upper),
        "seed_plan_value": snapshot["seed_plan_value"],
        "root_cardinality": str(root),
        "raw": raw,
        "residual": residual,
    }


def summarize(rows):
    result = {
        "n_cases": len(rows),
        "seed_label_above_plan": sum(
            row["seed_plan_value"] != row["upper"] for row in rows
        ),
        "budget_sources": dict(Counter(row["budget_source"] for row in rows)),
        "topologies": dict(Counter(row["topology"] for row in rows)),
    }
    for phase in ("raw", "residual"):
        measurements = [row[phase] for row in rows if row[phase] is not None]
        stats = {"n_cases": len(measurements)}
        for metric in METRICS:
            values = sorted(m[metric] for m in measurements if m[metric] is not None)
            n = len(values)
            stats[metric] = (
                None
                if not n
                else {
                    "n": n,
                    "min_p50_p90_max": [
                        values[0],
                        values[(n - 1) // 2],
                        values[(9 * n - 1) // 10],
                        values[-1],
                    ],
                    "histogram": dict(Counter(values)),
                    "at_most": {k: sum(v <= k for v in values) for k in SMALL},
                }
            )
        stats["d2_no_strict_bushy"] = sum(m["d2_no_strict_bushy"] for m in measurements)
        result[phase] = stats
    return result


def core_metrics(adj, is_tree, cherries, support, budget, tree_core):
    cheap = [
        (edge, cost)
        for edge, cost in cherries
        if cost < budget and edge & support == edge
    ]
    cheap_adj = [0] * len(adj)
    endpoints = 0
    for edge, _ in cheap:
        u, v = vertices(edge)
        cheap_adj[u] |= 1 << v
        cheap_adj[v] |= 1 << u
        endpoints |= edge
    kernel = protected_core(adj, support, endpoints)
    d2_has_pair = any(
        c0 + c1 < budget and e0 & e1 == 0
        for (e0, c0), (e1, c1) in combinations(cheap, 2)
    )
    box = (
        None
        if tree_core is None
        else prod(1 + blocks for blocks in tree_core["chain_lengths"])
    )
    return {
        "n": support.bit_count(),
        "leaves": sum((adj[u] & support).bit_count() == 1 for u in vertices(support)),
        "budget": str(budget),
        "cheap_edges": len(cheap),
        "cheap_vertices": endpoints.bit_count(),
        "cheap_matching": max_matching(cheap_adj, endpoints, is_tree),
        "protected_core": kernel.bit_count(),
        "active_core": None if tree_core is None else tree_core["size"],
        "contracting_edges": None
        if tree_core is None
        else tree_core["contracting_edges"],
        "contracting_arcs": None
        if tree_core is None
        else tree_core["contracting_arcs"],
        "chain_lengths": None if tree_core is None else tree_core["chain_lengths"],
        "prefix_box_states": box,
        "prefix_box_ceil_log2": None if box is None else (box - 1).bit_length(),
        "d2_no_strict_bushy": not d2_has_pair,
    }


def protected_core(adj, support, protected):
    while True:
        leaves = sum(
            1 << u
            for u in vertices(support & ~protected)
            if (adj[u] & support).bit_count() <= 1
        )
        if not leaves:
            return support
        support ^= leaves


def max_matching(adj, endpoints, is_forest):
    if is_forest:

        def dp(u, parent):
            children = [dp(v, u) for v in vertices(adj[u]) if v != parent]
            unmatched = sum(free for _, free in children)
            gain = max((1 + blocked - free for blocked, free in children), default=0)
            return unmatched, unmatched + max(0, gain)

        result = 0
        while endpoints:
            bit = endpoints & -endpoints
            result += dp(bit.bit_length() - 1, -1)[1]
            endpoints ^= component(adj, endpoints, bit)
        return result

    # Exact general graph matching by subset recurrence: frozen tables have n <= 17.
    @cache
    def dp(mask):
        if not mask:
            return 0
        bit = mask & -mask
        rest = mask ^ bit
        u = bit.bit_length() - 1
        return max(
            dp(rest),
            max((1 + dp(rest ^ (1 << v)) for v in vertices(rest & adj[u])), default=0),
        )

    return dp(endpoints)


def component(adj, allowed, seed):
    seen = 0
    pending = seed
    while pending:
        seen |= pending
        pending = neighbors(adj, pending) & allowed & ~seen
    return seen


def neighbors(adj, mask):
    result = 0
    for u in vertices(mask):
        result |= adj[u]
    return result


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


if __name__ == "__main__":
    main()
