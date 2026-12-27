"""Generate the QGraEL-style topology stress suite as frozen factorized JSONL.

Families: cliques n = 12,14,16,18,20; stars n = 14..24; 2D grids 3x4..5x5;
snowflakes n = 18,24,30,36.  Four selectivity regimes contrast the shape of
C(S) as the support grows:

  pkfk-contracting     f_e slightly below the PK/FK baseline (sizes shrink)
  correlated-mixed     f_e correlated with the larger endpoint's degree
  expanding            f_e above the PK/FK baseline (sizes grow)
  tie-uniform          all b_v equal, f_e = 1/max(b_u,b_v): exact ties

Every instance is rescaled by one exact rational factor s so that the result
cardinality C(V) lands near 1e6; that keeps costs in a numerically usable band
without destroying the regime's shape.  All arithmetic is exact (Fraction).

C(S) = prod_{v in S} b_v * prod_{e in E(S)} f_e.  No floor: values stay away
from zero by construction, and the sampled distribution is recorded in the
manifest so consumers can see the range.

The generator is seeded and deterministic: identical output on every run.
"""

import argparse
import itertools
import json
import math
import random
import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from bench_suite_io import (
    SUITE_ROOT,
    case_subset_stats,
    n_histogram,
    number_string,
    rescale_to_root,
    root_log10_stats,
    validate_case,
    write_manifest,
    write_suite,
)

SEED = 20261210
REGIMES = ("pkfk-contracting", "correlated-mixed", "expanding", "tie-uniform")
INSTANCES_PER_REGIME = 2
TARGET_ROOT_LOG10 = 6.0


def clique(n):
    return n, [[u, v] for u, v in itertools.combinations(range(n), 2)]


def star(n):
    return n, [[0, v] for v in range(1, n)]


def grid(rows, cols):
    index = lambda r, c: r * cols + c
    edges = []
    for r in range(rows):
        for c in range(cols):
            if r + 1 < rows:
                edges.append([index(r, c), index(r + 1, c)])
            if c + 1 < cols:
                edges.append([index(r, c), index(r, c + 1)])
    return rows * cols, edges


def snowflake(n, branching=3):
    """Fact table 0 with a balanced dimension hierarchy (BFS fan-out)."""
    edges = []
    parents = [0]
    next_node = 1
    cursor = 0
    while next_node < n:
        parent = parents[cursor % len(parents)]
        for _ in range(branching):
            if next_node >= n:
                break
            edges.append([parent, next_node])
            parents.append(next_node)
            next_node += 1
        cursor += 1
    return n, edges


TOPOLOGIES = {}
for n in (12, 14, 16, 18, 20):
    TOPOLOGIES[f"clique-{n:02d}"] = clique(n)
for n in (14, 16, 18, 20, 22, 24):
    TOPOLOGIES[f"star-{n:02d}"] = star(n)
for rows, cols in ((3, 4), (4, 4), (4, 5), (5, 5)):
    TOPOLOGIES[f"grid-{rows}x{cols}"] = grid(rows, cols)
for n in (18, 24, 30, 36):
    TOPOLOGIES[f"snowflake-{n:02d}"] = snowflake(n)


def base_cards(rng, n, regime):
    if regime == "tie-uniform":
        return [100000] * n
    values = []
    for _ in range(n):
        exponent = rng.uniform(4.0, 6.0)
        values.append(int(round(10 ** exponent)))
    return values


def coefficients(rng, n, edges, regime):
    """Per-edge multipliers on the PK/FK baseline 1/max(b_u, b_v)."""
    degree = [0] * n
    for u, v in edges:
        degree[u] += 1
        degree[v] += 1
    mean_degree = sum(degree) / n
    out = []
    for u, v in edges:
        if regime == "tie-uniform":
            out.append(Fraction(1))
        elif regime == "pkfk-contracting":
            out.append(Fraction(max(1, round(10 ** rng.uniform(-0.5, -0.05) * 1000)), 1000))
        elif regime == "expanding":
            out.append(Fraction(max(1, round(10 ** rng.uniform(0.05, 0.35) * 1000)), 1000))
        else:
            ratio = max(degree[u], degree[v]) / mean_degree
            out.append(Fraction(max(1, round(10 ** (rng.uniform(-0.4, 0.3) - 0.25 * ratio) * 1000)), 1000))
    return out




def make_case(name, n, edges, rng, regime):
    bases = base_cards(rng, n, regime)
    coeffs = rescale_to_root(bases, edges, coefficients(rng, n, edges, regime), TARGET_ROOT_LOG10)
    selectivities = []
    for (u, v), coefficient in zip(edges, coeffs):
        selectivities.append(number_string(coefficient / max(bases[u], bases[v])))
    case = {
        "name": f"qg-{name}-{regime}",
        "n": n,
        "m": len(edges),
        "edges": edges,
        "base_cards": [str(value) for value in bases],
        "edge_selectivities": selectivities,
    }
    validate_case(case)
    return case


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", default=str(SUITE_ROOT / "qgrael-stress/stress-suite.jsonl.gz"))
    args = parser.parse_args()

    cases = []
    stats = []
    for topo_name, (n, edges) in TOPOLOGIES.items():
        for regime in REGIMES:
            for instance in range(INSTANCES_PER_REGIME):
                rng = random.Random(f"{SEED}:{topo_name}:{regime}:{instance}")
                case = make_case(topo_name, n, edges, rng, regime)
                case["name"] = f"{case['name']}-{instance}"
                cases.append(case)
                probe = random.Random(f"{SEED}:probe:{case['name']}")
                stats.append(case_subset_stats(case, probe, samples=128))

    record = write_suite(args.out, cases, {"generator": "scripts/gen_stress_workloads.py", "seed": SEED})
    floor_bite = [s["floor_bite_fraction"] for s in stats if s]
    mins = [s["log10_min"] for s in stats if s]
    medians = [s["log10_median"] for s in stats if s]
    manifest = {
        "suite": "qgrael-stress",
        "description": "Topology x selectivity-regime stress suite in the factorized (b_v, f_e) model.",
        "generator": "scripts/gen_stress_workloads.py",
        "seed": SEED,
        "families": {
            "clique": [12, 14, 16, 18, 20],
            "star": [14, 16, 18, 20, 22, 24],
            "grid_rows_x_cols": ["3x4", "4x4", "4x5", "5x5"],
            "snowflake": [18, 24, 30, 36],
        },
        "regimes": {
            "pkfk-contracting": "f_e = c/max(b_u,b_v), c in [0.32, 0.89]",
            "correlated-mixed": "c depends on the larger endpoint's degree relative to the mean",
            "expanding": "c in [1.12, 2.24]",
            "tie-uniform": "all b_v = 100000, all c = 1 (exact ties)",
        },
        "topology_count": len(TOPOLOGIES),
        "instances_per_topology_regime": INSTANCES_PER_REGIME,
        "case_count": len(cases),
        "n_distribution": n_histogram(cases),
        "root_cardinality_log10": root_log10_stats(cases),
        "cardinality_model": "C(S) = prod_{v in S} b_v * prod_{e in E(S)} f_e, exact rationals, no clamp (card_floor omitted).",
        "rescaling": "one exact rational factor per instance brings C(V) to about 1e6 so costs stay in a numerically usable band.",
        "sampled_subset_range": {
            "log10_min_of_case_minimum": round(min(mins), 2),
            "log10_median_of_case_median": round(sorted(medians)[len(medians) // 2], 2),
            "max_floor_bite_fraction": max(floor_bite) if floor_bite else 0.0,
            "samples_per_case": 128,
        },
        "provenance_note": "QGraEL is a landscape, not a published query set (Haffner-Dittrich SIGMOD 2023, SS7.3). These instances explore it; they are not a reproduction of the authors' data.",
        "files": {"instances": record},
    }
    write_manifest(SUITE_ROOT / "qgrael-stress/manifest.json", manifest)
    print(json.dumps({k: manifest[k] for k in ("case_count", "n_distribution", "sampled_subset_range")}, sort_keys=True))


if __name__ == "__main__":
    main()

