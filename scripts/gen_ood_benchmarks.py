#!/usr/bin/env python3
"""Generate fresh-seed out-of-distribution (OOD) benchmark suites for VLDB/SIGMOD evaluation.

All random seeds are strictly disjoint from development benchmarks (R1-R174).
Produces three deterministic gzipped JSONL suites under `benchmarks/ood-blind/`:
  1. ood-nr-trees.jsonl.gz      Fresh-seed Neumann-Radke FK-style trees (n=20..100, unfloored & floor=1)
  2. ood-topologies.jsonl.gz    Diverse topologies (Prufer trees, caterpillars, spiders, snowflakes,
                                sparse cyclic-wings, grids, cliques) across selectivity regimes
  3. ood-sweeps.jsonl.gz        Controlled structural parameter sweeps:
                                  - expanding-attachment fraction p_exp in {0.0, 0.25, 0.5, 0.75, 1.0}
                                  - pendant-leaf fraction p_leaf in {0.2, 0.4, 0.6, 0.8}
                                  - cyclomatic number c in {0, 1, 2, 4, 8, 16} at n=20
"""

import argparse
import itertools
import math
import random
import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from bench_suite_io import (
    SUITE_ROOT,
    number_string,
    rescale_to_root,
    validate_case,
    write_manifest,
    write_suite,
)

OOD_DIR = SUITE_ROOT / "ood-blind"


def prufer_tree(rng, n):
    """Uniform random labeled tree on n vertices via Prufer sequence."""
    if n <= 2:
        return [[0, 1]] if n == 2 else []
    seq = [rng.randrange(n) for _ in range(n - 2)]
    deg = [1] * n
    for v in seq:
        deg[v] += 1
    edges = []
    for v in seq:
        for u in range(n):
            if deg[u] == 1:
                edges.append([min(u, v), max(u, v)])
                deg[u] -= 1
                deg[v] -= 1
                break
    rem = [u for u in range(n) if deg[u] == 1]
    edges.append([min(rem[0], rem[1]), max(rem[0], rem[1])])
    return sorted(edges)


def nr_random_tree(rng, n):
    """Neumann-Radke style random attachment tree (each new vertex joins a random existing vertex)."""
    edges = []
    for v in range(1, n):
        u = rng.randrange(v)
        edges.append([u, v])
    return sorted(edges)


def caterpillar(rng, n, spine_frac=0.4):
    spine_len = max(2, min(n - 1, int(round(n * spine_frac))))
    edges = [[i, i + 1] for i in range(spine_len - 1)]
    for v in range(spine_len, n):
        anchor = rng.randrange(spine_len)
        edges.append([anchor, v])
    return sorted(edges)


def spider(n, arms=5):
    edges = []
    nxt = 1
    tails = [0] * arms
    for i in range(arms):
        if nxt < n:
            edges.append([0, nxt])
            tails[i] = nxt
            nxt += 1
    idx = 0
    while nxt < n:
        arm = idx % arms
        edges.append([tails[arm], nxt])
        tails[arm] = nxt
        nxt += 1
        idx += 1
    return sorted(edges)


def snowflake(n, branching=3):
    edges = []
    parents = [0]
    nxt = 1
    cur = 0
    while nxt < n:
        p = parents[cur % len(parents)]
        for _ in range(branching):
            if nxt >= n:
                break
            edges.append([p, nxt])
            parents.append(nxt)
            nxt += 1
        cur += 1
    return sorted(edges)


def cyclic_wing_graph(rng, n, core_size=6, extra_core_edges=3):
    """Connected cyclic core on 0..core_size-1 with random pendant trees attached."""
    core_size = min(core_size, n)
    edges = set()
    for i in range(core_size):
        u, v = i, (i + 1) % core_size
        edges.add((min(u, v), max(u, v)))
    all_pairs = [(u, v) for u in range(core_size) for v in range(u + 1, core_size) if (u, v) not in edges]
    rng.shuffle(all_pairs)
    for pair in all_pairs[:extra_core_edges]:
        edges.add(pair)
    # Attach remaining vertices as pendant subtrees rooted at core anchors
    for v in range(core_size, n):
        if rng.random() < 0.7 or v == core_size:
            parent = rng.randrange(core_size)
        else:
            parent = rng.randrange(core_size, v)
        edges.add((min(parent, v), max(parent, v)))
    return [list(e) for e in sorted(edges)]


def grid_graph(rows, cols):
    edges = []
    for r in range(rows):
        for c in range(cols):
            u = r * cols + c
            if r + 1 < rows:
                edges.append([u, (r + 1) * cols + c])
            if c + 1 < cols:
                edges.append([u, r * cols + c + 1])
    return sorted(edges)


def clique_graph(n):
    return [[u, v] for u, v in itertools.combinations(range(n), 2)]


def make_nr_case(rng, name, n, card_floor=None):
    """Neumann-Radke SIGMOD'18 FK-like tree: log-uniform base cardinalities 10..10^6,
    FK join selectivities ~ c / max(b_u, b_v) with c in [0.1, 1.5], exact rationals."""
    edges = nr_random_tree(rng, n)
    # Log-uniform base cardinalities 10^1 .. 10^6 (following Neumann & Radke 2018)
    bases = [Fraction(int(round(10 ** rng.uniform(1.0, 6.0)))) for _ in range(n)]
    # Mix of FK-like (1/max) with jitter: 80% near-PK/FK, 20% broader fanout/filter
    coeffs = []
    for _ in edges:
        if rng.random() < 0.8:
            c = Fraction(int(round(rng.uniform(0.15, 1.35) * 1000)), 1000)
        else:
            c = Fraction(int(round(10 ** rng.uniform(-1.5, 0.8) * 1000)), 1000)
        coeffs.append(max(Fraction(1, 10000), c))
    sels = [c / max(bases[u], bases[v]) for (u, v), c in zip(edges, coeffs)]
    case = {
        "name": name,
        "n": n,
        "m": len(edges),
        "edges": edges,
        "base_cards": [number_string(b) for b in bases],
        "edge_selectivities": [number_string(f) for f in sels],
    }
    if card_floor is not None:
        case["card_floor"] = str(card_floor)
    validate_case(case, max_n=128)
    return case


def make_regime_case(rng, name, n, edges, regime, card_floor=None):
    if regime == "tie-uniform":
        bases = [Fraction(100000)] * n
        coeffs = [Fraction(1)] * len(edges)
    else:
        bases = [Fraction(int(round(10 ** rng.uniform(3.0, 6.0)))) for _ in range(n)]
        coeffs = []
        for _ in edges:
            if regime == "pkfk-contracting":
                val = 10 ** rng.uniform(-1.2, -0.05)
            elif regime == "expanding":
                val = 10 ** rng.uniform(0.05, 0.8)
            else:  # mixed
                val = 10 ** rng.uniform(-1.0, 0.6)
            coeffs.append(Fraction(max(1, int(round(val * 1000))), 1000))
    if regime != "tie-uniform":
        coeffs = rescale_to_root(bases, edges, coeffs, target_log10=6.0)
    sels = [c / max(bases[u], bases[v]) for (u, v), c in zip(edges, coeffs)]
    case = {
        "name": name,
        "n": n,
        "m": len(edges),
        "edges": edges,
        "base_cards": [number_string(b) for b in bases],
        "edge_selectivities": [number_string(f) for f in sels],
    }
    if card_floor is not None:
        case["card_floor"] = str(card_floor)
    validate_case(case, max_n=128)
    return case


def build_ood_nr():
    rng = random.Random(20261211)
    cases = []
    # 50 fresh-seed trees per size for n=20..100 (unfloored) + 25 per size for n=20..60 (floor=1, PG model)
    for n in (20, 30, 40, 50, 60, 70, 80, 90, 100):
        for i in range(50):
            cases.append(make_nr_case(rng, f"ood-nr-n{n:03d}-{i:03d}", n, card_floor=None))
    for n in (20, 30, 40, 50, 60):
        for i in range(25):
            cases.append(make_nr_case(rng, f"ood-nr-f1-n{n:03d}-{i:03d}", n, card_floor="1"))
    return cases


def build_ood_topologies():
    rng = random.Random(20261212)
    cases = []
    regimes = ("pkfk-contracting", "mixed", "expanding", "tie-uniform")
    # 1. Prufer trees n=30, 50, 70
    for n in (30, 50, 70):
        for reg in regimes:
            for i in range(5):
                cases.append(make_regime_case(rng, f"ood-prufer-n{n:02d}-{reg}-{i}", n, prufer_tree(rng, n), reg))
    # 2. Caterpillars n=30, 50, 70
    for n in (30, 50, 70):
        for reg in regimes:
            for i in range(5):
                cases.append(make_regime_case(rng, f"ood-caterpillar-n{n:02d}-{reg}-{i}", n, caterpillar(rng, n), reg))
    # 3. Spiders n=30, 50, 70
    for n in (30, 50, 70):
        for reg in regimes:
            for i in range(5):
                cases.append(make_regime_case(rng, f"ood-spider-n{n:02d}-{reg}-{i}", n, spider(n, arms=6), reg))
    # 4. Snowflakes n=24, 36, 48
    for n in (24, 36, 48):
        for reg in regimes:
            for i in range(5):
                cases.append(make_regime_case(rng, f"ood-snowflake-n{n:02d}-{reg}-{i}", n, snowflake(n), reg))
    # 5. Sparse cyclic-wing graphs n=20, 35, 50
    for n in (20, 35, 50):
        for reg in ("pkfk-contracting", "mixed", "expanding"):
            for i in range(5):
                edges = cyclic_wing_graph(rng, n, core_size=6, extra_core_edges=3)
                cases.append(make_regime_case(rng, f"ood-cwing-n{n:02d}-{reg}-{i}", n, edges, reg))
    # 6. Dense cyclic cores: grids & cliques
    for r, c in ((3, 4), (4, 4), (4, 5)):
        n = r * c
        for reg in regimes:
            for i in range(3):
                cases.append(make_regime_case(rng, f"ood-grid-{r}x{c}-{reg}-{i}", n, grid_graph(r, c), reg))
    for n in (12, 14, 16, 18):
        for reg in regimes:
            for i in range(3):
                cases.append(make_regime_case(rng, f"ood-clique-n{n:02d}-{reg}-{i}", n, clique_graph(n), reg))
    return cases


def build_ood_sweeps():
    rng = random.Random(20261213)
    cases = []
    # Sweep 1: Expanding-edge fraction p_exp at fixed n=40 random trees
    n = 40
    for p_exp in (0.0, 0.25, 0.50, 0.75, 1.0):
        tag = int(round(p_exp * 100))
        for i in range(20):
            edges = nr_random_tree(rng, n)
            bases = [Fraction(int(round(10 ** rng.uniform(2.0, 5.0)))) for _ in range(n)]
            sels = []
            for u, v in edges:
                # Choose selectivity so min(b_u*f, b_v*f) >= 1 when expanding, < 1 when contracting
                if rng.random() < p_exp:
                    mult = Fraction(int(round(rng.uniform(1.1, 3.0) * 1000)), 1000)
                    f = mult / min(bases[u], bases[v])
                else:
                    mult = Fraction(int(round(rng.uniform(0.1, 0.85) * 1000)), 1000)
                    f = mult / max(bases[u], bases[v])
                sels.append(f)
            case = {
                "name": f"sweep-exp{tag:03d}-n40-{i:02d}",
                "n": n, "m": len(edges), "edges": edges,
                "base_cards": [number_string(b) for b in bases],
                "edge_selectivities": [number_string(f) for f in sels],
            }
            validate_case(case, max_n=128)
            cases.append(case)

    # Sweep 2: Pendant-leaf fraction at fixed n=40 caterpillars
    for leaf_frac in (0.20, 0.40, 0.60, 0.80):
        tag = int(round(leaf_frac * 100))
        spine_frac = 1.0 - leaf_frac
        for i in range(20):
            edges = caterpillar(rng, n, spine_frac=spine_frac)
            cases.append(make_regime_case(rng, f"sweep-leaf{tag:03d}-n40-{i:02d}", n, edges, "mixed"))

    # Sweep 3: Cyclomatic number c in {0, 1, 2, 4, 8, 16} at fixed n=20
    n_cyc = 20
    for c in (0, 1, 2, 4, 8, 16):
        for i in range(20):
            base_edges = set(tuple(e) for e in nr_random_tree(rng, n_cyc))
            non_edges = [
                (u, v) for u in range(n_cyc) for v in range(u + 1, n_cyc)
                if (u, v) not in base_edges
            ]
            rng.shuffle(non_edges)
            for e in non_edges[:c]:
                base_edges.add(e)
            edges = [list(e) for e in sorted(base_edges)]
            cases.append(make_regime_case(rng, f"sweep-cyc{c:02d}-n20-{i:02d}", n_cyc, edges, "mixed"))
    return cases


def main():
    OOD_DIR.mkdir(parents=True, exist_ok=True)
    suites = [
        ("ood-nr-trees.jsonl.gz", build_ood_nr()),
        ("ood-topologies.jsonl.gz", build_ood_topologies()),
        ("ood-sweeps.jsonl.gz", build_ood_sweeps()),
    ]
    files_meta = {}
    for fname, cases in suites:
        out = OOD_DIR / fname
        info = write_suite(out, cases, provenance=f"scripts/gen_ood_benchmarks.py:{fname}", max_n=128)
        info["cases"] = len(cases)
        files_meta[fname] = info
        print(f"Wrote {out.relative_to(SUITE_ROOT.parent)}: {len(cases)} cases")
    write_manifest(OOD_DIR / "manifest.json", {
        "suite": "ood-blind",
        "description": "Fresh-seed out-of-distribution suites and controlled parameter sweeps (seeds 20261211-20261213).",
        "files": files_meta,
    })


if __name__ == "__main__":
    main()
