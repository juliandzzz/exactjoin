"""Import the lfd/vldb26 artifacts into frozen factorized JSONL suites.

Source (read-only): https://github.com/lfd/vldb26 at commit
efbf5e378a0350ee156e1e24e48160c5f2aa6526.

  base/Experiments/Problems/synthetic/TREE_graph/{N}relations/{i}/
      cardinalities.json   n base cardinalities (post-filter, integers)
      selectivities.json   n x n join-selectivity matrix, 1.0 means "no edge"
  base/Experiments/Problems/benchmarks/{job,ldbc,tpcds,tpch}/{q}/
      cardinalities.json   n base cardinalities
      pred.json            m edges
      pred_sel.json        m join selectivities

Cost model taken verbatim from base/Scripts/JOUtil.py:73-120
(get_costs_for_bushy_tree): every subplan S with 2 <= |S| < n contributes
prod_{v in S} b_v * prod_{e in E(S)} f_e, summed, in exact Decimal arithmetic;
the root plan (|S| = n) is skipped and no max(1, .) clamp is applied.  That is
the raw factorized C_out with the root excluded, so the suites carry no
card_floor.
"""

import argparse
import itertools
import json
import sys
from decimal import Decimal
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from bench_suite_io import (
    SUITE_ROOT,
    n_histogram,
    number_string,
    parse_number,
    root_log10_stats,
    validate_case,
    write_manifest,
    write_suite,
)

SOURCE_COMMIT = "efbf5e378a0350ee156e1e24e48160c5f2aa6526"
SOURCE_REPO = "https://github.com/lfd/vldb26"
CONVENTIONAL_BENCHMARKS = ("job", "ldbc", "tpcds", "tpch")


def number_text(value):
    """Render a JSON number as an exact, compact string."""
    if isinstance(value, bool):
        raise ValueError("boolean is not a number")
    if isinstance(value, int):
        return str(value)
    decimal = Decimal(str(value))
    if not decimal.is_finite():
        raise ValueError(f"non-finite number {value!r}")
    if decimal == decimal.to_integral_value():
        return str(int(decimal))
    return str(value)


def snapped_selectivity(base_u, base_v, raw):
    """Round a stored join selectivity when that recovers an integral two-way size.

    The source stores double selectivities, so the exact decimal product
    b_u * b_v * f_e lands a few ulps off the integer cardinality the source
    derived it from.  Snapping within 1e-9 relative recovers that integer.
    """
    value = parse_number(raw)
    product = base_u * base_v * value
    snapped = Fraction(round(product))
    if snapped > 0 and abs(product - snapped) <= product * Fraction(1, 10 ** 9):
        return number_string(snapped / (base_u * base_v))
    return number_string(value)


def load_json(path):
    with Path(path).open(encoding="utf-8") as handle:
        return json.load(handle)


def tree_case(source, size, index):
    """One Neumann-Radke tree instance, n = size."""
    directory = source / "base/Experiments/Problems/synthetic/TREE_graph" / f"{size}relations" / str(index)
    cards = load_json(directory / "cardinalities.json")
    matrix = load_json(directory / "selectivities.json")
    bases = [parse_number(number_text(value)) for value in cards]
    edges = []
    selectivities = []
    for u, v in itertools.combinations(range(len(matrix)), 2):
        value = matrix[u][v]
        if value != 1:
            edges.append([u, v])
            selectivities.append(snapped_selectivity(bases[u], bases[v], number_text(value)))
    if len(cards) != size:
        raise ValueError(f"{directory}: expected {size} cardinalities, got {len(cards)}")
    if len(edges) != size - 1:
        raise ValueError(f"{directory}: expected a tree with {size - 1} edges, got {len(edges)}")
    case = {
        "name": f"nr-tree-n{size:03d}-{index:03d}",
        "n": size,
        "m": len(edges),
        "edges": edges,
        "base_cards": [number_text(value) for value in cards],
        "edge_selectivities": selectivities,
    }
    validate_case(case, max_n=max(64, size))
    return case


def conventional_case(source, benchmark, query):
    """One conventional benchmark instance (TPC-H / TPC-DS / LDBC / JOB)."""
    directory = source / "base/Experiments/Problems/benchmarks" / benchmark / query
    cards = load_json(directory / "cardinalities.json")
    edges = load_json(directory / "pred.json")
    selectivities = load_json(directory / "pred_sel.json")
    if len(edges) != len(selectivities):
        raise ValueError(f"{directory}: {len(edges)} edges vs {len(selectivities)} selectivities")
    case = {
        "name": f"lfd-{benchmark}-{query}",
        "n": len(cards),
        "m": len(edges),
        "edges": [[int(u), int(v)] for u, v in edges],
        "base_cards": [number_text(value) for value in cards],
        "edge_selectivities": [
            snapped_selectivity(parse_number(number_text(cards[u])), parse_number(number_text(cards[v])), number_text(value))
            for (u, v), value in zip(edges, selectivities)
        ],
    }
    validate_case(case)
    return case


def import_trees(source):
    primary = []
    oversized = []
    for size in range(20, 110, 10):
        for index in range(100):
            case = tree_case(source, size, index)
            (primary if size <= 64 else oversized).append(case)
    files = {}
    files["primary"] = write_suite(
        SUITE_ROOT / "neumann-radke-trees/nr-trees-n20-60.jsonl.gz",
        primary,
        {"source": f"{SOURCE_REPO}@{SOURCE_COMMIT}",
         "paths": "base/Experiments/Problems/synthetic/TREE_graph/{20,30,40,50,60}relations/*"},
        max_n=64,
    )
    files["over_64"] = write_suite(
        SUITE_ROOT / "neumann-radke-trees/nr-trees-n70-100.jsonl.gz",
        oversized,
        {"source": f"{SOURCE_REPO}@{SOURCE_COMMIT}",
         "paths": "base/Experiments/Problems/synthetic/TREE_graph/{70,80,90,100}relations/*"},
        max_n=1000,
    )
    manifest = {
        "suite": "neumann-radke-trees",
        "description": "Neumann-Radke random FK trees as shipped by lfd/vldb26, factorized (b_v, f_e).",
        "source_repository": SOURCE_REPO,
        "source_commit": SOURCE_COMMIT,
        "source_paths": {
            "primary": "base/Experiments/Problems/synthetic/TREE_graph/{20,30,40,50,60}relations/",
            "over_64": "base/Experiments/Problems/synthetic/TREE_graph/{70,80,90,100}relations/",
        },
        "case_counts": {"primary": len(primary), "over_64": len(oversized)},
        "n_distribution": {"primary": n_histogram(primary), "over_64": n_histogram(oversized)},
        "root_cardinality_log10": {"primary": root_log10_stats(primary), "over_64": root_log10_stats(oversized)},
        "query_construction": "100 independent instances per tree size; edges are pairs (u,v) with selectivity matrix entry != 1; each graph is a tree (m = n - 1).",
        "cardinality_model": "C(S) = prod_{v in S} b_v * prod_{e in E(S)} f_e, raw product, no clamp, card_floor omitted.",
        "cardinality_evidence": "base b_v are the post-filter base cardinalities of the source file. f_e are the source selectivity entries (stored as doubles) snapped within 1e-9 relative so that every two-way C({u,v}) = b_u*b_v*f_e is an exact integer, which is what the source derived them from; all 19,500 tree edges are integral after snapping.",
        "cost_model_verified_from": "base/Scripts/JOUtil.py:73-120 get_costs_for_bushy_tree: sum over 2 <= |S| < n of the raw Decimal product; root plan excluded; no max(1, .) clamp.",
        "root_cost_convention": "root excluded by the source cost function; including the root shifts every plan by the same constant and does not change the optimum.",
        "files": files,
        "bitset_note": "nr-trees-n70-100.jsonl.gz requires n > 64 bitsets and is excluded from the primary u64 corpus.",
    }
    write_manifest(SUITE_ROOT / "neumann-radke-trees/manifest.json", manifest)
    return manifest


def import_conventional(source):
    cases = []
    for benchmark in CONVENTIONAL_BENCHMARKS:
        directory = source / "base/Experiments/Problems/benchmarks" / benchmark
        for query_dir in sorted(directory.iterdir(), key=lambda p: p.name):
            if query_dir.is_dir():
                cases.append(conventional_case(source, benchmark, query_dir.name))
    files = {"instances": write_suite(
        SUITE_ROOT / "lfd-conv-388/conv-instances.jsonl.gz",
        cases,
        {"source": f"{SOURCE_REPO}@{SOURCE_COMMIT}",
         "paths": "base/Experiments/Problems/benchmarks/{job,ldbc,tpcds,tpch}/*"},
    )}
    degenerate = {"zero_root": [], "below_1e-6": 0}
    for case in cases:
        value = Fraction(1)
        for base in case["base_cards"]:
            value *= parse_number(base)
        for selectivity in case["edge_selectivities"]:
            value *= parse_number(selectivity)
        if value == 0:
            degenerate["zero_root"].append(case["name"])
        elif value < Fraction(1, 10 ** 6):
            degenerate["below_1e-6"] += 1

    per_benchmark = {}
    for case in cases:
        key = case["name"].split("-")[1]
        per_benchmark[key] = per_benchmark.get(key, 0) + 1
    manifest = {
        "suite": "lfd-conv-388",
        "description": "TPC-H / TPC-DS / LDBC / JOB instances as (b_v, f_e) factorized by lfd/vldb26.",
        "source_repository": SOURCE_REPO,
        "source_commit": SOURCE_COMMIT,
        "source_paths": "base/Experiments/Problems/benchmarks/{job,ldbc,tpcds,tpch}/",
        "case_counts": per_benchmark,
        "case_count_total": len(cases),
        "n_distribution": n_histogram(cases),
        "root_cardinality_log10": root_log10_stats(cases),
        "degenerate_cases": degenerate,
        "degenerate_note": "A zero root means one stored selectivity is exactly 0, so every plan has cost 0 in the source model; 5 such instances (job q15/q16, tpcds q188-190) are kept for fidelity and should be dropped by any experiment that needs strict cost separation.",
        "root_cardinality_note": "C(V) is the raw product the source cost function uses; some TPC-DS instances have tiny roots (down to 1e-80) because their per-edge selectivities are estimates. Exact rationals keep them well defined; f64 consumers must not rely on float range.",
        "naming": "lfd-<benchmark>-<query directory>",
        "cardinality_model": "C(S) = prod_{v in S} b_v * prod_{e in E(S)} f_e, raw product, no clamp, card_floor omitted.",
        "cardinality_evidence": "b_v come from cardinalities.json (filtered base cardinalities), f_e from pred_sel.json; pred.json gives the edges. The source repo does not publish true cardinalities for these benchmarks: the instance is a factorized reconstruction of the benchmark's joins, not a re-execution.",
        "cost_model_verified_from": "base/Scripts/JOUtil.py:73-120 get_costs_for_bushy_tree.",
        "naming_note": "Requested as lfd-conv-282; the repository contains 388 conventional instances (job 113, ldbc 44, tpcds 210, tpch 21). 282 is not reproducible from the artifact and no occurrence of it exists in the repo.",
        "files": files,
    }
    write_manifest(SUITE_ROOT / "lfd-conv-388/manifest.json", manifest)
    return manifest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", default="/tmp/join-order-ext/lfd-vldb26",
                        help="checkout of lfd/vldb26")
    args = parser.parse_args()
    source = Path(args.source)
    if not (source / "base/Scripts/JOUtil.py").is_file():
        raise SystemExit(f"not an lfd/vldb26 checkout: {source}")
    trees = import_trees(source)
    conventional = import_conventional(source)
    print(json.dumps({
        "trees": trees["case_counts"],
        "trees_n": trees["n_distribution"],
        "conventional": conventional["case_counts"],
        "conventional_n": conventional["n_distribution"],
    }, sort_keys=True))


if __name__ == "__main__":
    main()

