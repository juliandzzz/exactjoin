#!/usr/bin/env python3
"""Compute exact deterministic heuristic suboptimality ratios against exact-auto.

Evaluates standard join-ordering heuristics (GOO, Greedy-LD, IKKBZ / Exact Left-Deep)
with exact rational C_out (root-inclusive, leaves cost 0, no cross products) across:
  - job-113 (113 explicit-table SQL queries)
  - ceb-49 (49 explicit-table SQL queries)
  - ood-nr-trees (554 certified cases: unfloored n=20..100 and floor=1 n=20..60)
  - ood-topologies (311 certified cases across 7 topology families)
  - ood-sweeps (300 certified cases across expanding, leaf, and cyclomatic sweeps)

Outputs summary statistics to docs/tracks/data/vldb-ood/heuristic-suboptimality.json
and renders Okabe-Ito CVD-safe vector PDF figure
docs/tracks/data/vldb-ood/figures/fig_suboptimality.pdf.
"""

from __future__ import annotations

import argparse
import gzip
import json
import math
import random
import subprocess
import sys
from collections import defaultdict
from dataclasses import dataclass, field
from decimal import Decimal
from fractions import Fraction
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
BENCH_DIR = ROOT / "benchmarks"
DATA_DIR = ROOT / "docs/tracks/data/vldb-ood"
EXACTJOIN_BIN = ROOT / "solver/target/release/exactjoin"

SUBOPT_EPS = Fraction(10001, 10000)  # > 1.0001


# ---------------------------------------------------------------------------
# Exact rational helpers (overflow-safe for arbitrary-size Fractions)
# ---------------------------------------------------------------------------


def parse_number(text: str) -> Fraction:
    """Parse exact integer, decimal, scientific, or p/q rational string."""
    s = text.strip()
    if "/" in s:
        val = Fraction(s)
    else:
        val = Fraction(Decimal(s))
    if val < 0:
        raise ValueError(f"Negative cardinality unsupported: {text!r}")
    return val


def log_positive_fraction(val: Fraction) -> float:
    """Natural log of a positive Fraction without overflowing float."""
    if val <= 0:
        raise ValueError(f"Expected positive Fraction, got {val}")

    def log_int(k: int) -> float:
        bits = k.bit_length()
        if bits <= 53:
            return math.log(k)
        shift = bits - 53
        return math.log(k >> shift) + shift * math.log(2.0)

    return log_int(val.numerator) - log_int(val.denominator)


def log10_positive_fraction(val: Fraction) -> float:
    return log_positive_fraction(val) / math.log(10.0)


def safe_float(val: Fraction) -> float:
    """Convert non-negative Fraction to float, returning inf if value > ~1e308."""
    if val == 0:
        return 0.0
    lg10 = log10_positive_fraction(val)
    if lg10 > 307.0:
        return math.inf
    return float(val)


# ---------------------------------------------------------------------------
# Problem representation & independent plan verifier
# ---------------------------------------------------------------------------


@dataclass
class CaseModel:
    name: str
    n: int
    m: int
    edges: list[tuple[int, int]]
    adj_masks: list[int]
    adj_list: list[list[int]]
    is_tree: bool
    is_explicit: bool
    # Explicit table mode
    cards: dict[int, Fraction] | None = None
    # Factorized mode
    base_cards: list[Fraction] | None = None
    edge_sel: dict[tuple[int, int], Fraction] | None = None
    floor: Fraction | None = None

    @classmethod
    def from_case(cls, case: dict[str, Any]) -> "CaseModel":
        n = int(case["n"])
        m = int(case["m"])
        edges = [(min(int(u), int(v)), max(int(u), int(v))) for u, v in case["edges"]]
        assert len(edges) == m, f"{case['name']}: m={m} != len(edges)={len(edges)}"
        adj_masks = [0] * n
        adj_list: list[list[int]] = [[] for _ in range(n)]
        for u, v in edges:
            assert 0 <= u < n and 0 <= v < n and u != v
            adj_masks[u] |= 1 << v
            adj_masks[v] |= 1 << u
            adj_list[u].append(v)
            adj_list[v].append(u)
        for nbrs in adj_list:
            nbrs.sort()

        is_tree = m == n - 1
        if "cards" in case and case["cards"] is not None:
            cards = {int(k): parse_number(v) for k, v in case["cards"].items()}
            return cls(
                name=case["name"],
                n=n,
                m=m,
                edges=edges,
                adj_masks=adj_masks,
                adj_list=adj_list,
                is_tree=is_tree,
                is_explicit=True,
                cards=cards,
            )
        base_cards = [parse_number(x) for x in case["base_cards"]]
        sels = [parse_number(x) for x in case["edge_selectivities"]]
        assert len(base_cards) == n and len(sels) == m
        edge_sel = {e: s for e, s in zip(edges, sels)}
        floor = parse_number(case["card_floor"]) if case.get("card_floor") is not None else None
        return cls(
            name=case["name"],
            n=n,
            m=m,
            edges=edges,
            adj_masks=adj_masks,
            adj_list=adj_list,
            is_tree=is_tree,
            is_explicit=False,
            base_cards=base_cards,
            edge_sel=edge_sel,
            floor=floor,
        )

    def raw_card_from_scratch(self, mask: int) -> Fraction:
        """Exact unfloored cardinality of vertex bitmask S from scratch."""
        assert not self.is_explicit
        assert self.base_cards is not None and self.edge_sel is not None
        val = Fraction(1)
        rem = mask
        while rem:
            lsb = rem & -rem
            v = lsb.bit_length() - 1
            val *= self.base_cards[v]
            rem ^= lsb
        if val == 0:
            return Fraction(0)
        for (u, v), s in self.edge_sel.items():
            if ((mask >> u) & 1) and ((mask >> v) & 1):
                val *= s
                if val == 0:
                    return Fraction(0)
        return val

    def card_from_scratch(self, mask: int) -> Fraction:
        """Exact C(S) from scratch (matches JoinOrder.Model & solver/src/cardinality)."""
        if self.is_explicit:
            assert self.cards is not None
            return self.cards[mask]
        val = self.raw_card_from_scratch(mask)
        if self.floor is not None and val < self.floor:
            return self.floor
        return val

    def clamp(self, raw: Fraction) -> Fraction:
        if self.floor is not None and raw < self.floor:
            return self.floor
        return raw


def verify_plan_and_cout(model: CaseModel, plan: Any) -> Fraction:
    """Independently verify JoinTree validity (full, no cross products) and compute exact C_out.

    Matches lean/JoinOrder/Model.lean:
      COut (leaf r) = 0
      COut (join l r) = card(leafSet l ∪ leafSet r) + COut l + COut r
    """
    seen_leaves: list[int] = []

    def walk(node: Any) -> tuple[int, Fraction]:
        if isinstance(node, int):
            if not (0 <= node < model.n):
                raise AssertionError(f"{model.name}: invalid leaf {node}")
            seen_leaves.append(node)
            return (1 << node), Fraction(0)
        if not (isinstance(node, (tuple, list)) and len(node) == 2):
            raise AssertionError(f"{model.name}: malformed join node {node!r}")
        l_mask, l_cost = walk(node[0])
        r_mask, r_cost = walk(node[1])
        if l_mask & r_mask:
            raise AssertionError(f"{model.name}: overlapping leaf sets {l_mask} & {r_mask}")
        # Check crossing edge exists between l_mask and r_mask
        has_edge = False
        rem = l_mask
        while rem:
            lsb = rem & -rem
            u = lsb.bit_length() - 1
            if model.adj_masks[u] & r_mask:
                has_edge = True
                break
            rem ^= lsb
        if not has_edge:
            raise AssertionError(f"{model.name}: cross product between {l_mask} and {r_mask}")
        u_mask = l_mask | r_mask
        c_u = model.card_from_scratch(u_mask)
        return u_mask, l_cost + r_cost + c_u

    full_mask, total_cost = walk(plan)
    expected_full = (1 << model.n) - 1
    if full_mask != expected_full or len(seen_leaves) != model.n:
        raise AssertionError(
            f"{model.name}: not a full plan: seen={len(seen_leaves)}, n={model.n}, mask={full_mask}"
        )
    return total_cost


def left_deep_tree_from_order(order: list[int]) -> Any:
    """Build left-deep JoinTree ((((v0, v1), v2), ...), v_{n-1})."""
    assert len(order) >= 1
    tree: Any = order[0]
    for v in order[1:]:
        tree = (tree, v)
    return tree


def fast_left_deep_cout(model: CaseModel, order: list[int]) -> Fraction:
    """Fast exact C_out for a valid left-deep vertex order (verified separately on winner)."""
    if model.is_explicit:
        assert model.cards is not None
        mask = 1 << order[0]
        total = Fraction(0)
        for v in order[1:]:
            mask |= 1 << v
            total += model.cards[mask]
        return total
    assert model.base_cards is not None and model.edge_sel is not None
    mask = 1 << order[0]
    raw = model.base_cards[order[0]]
    total = Fraction(0)
    for v in order[1:]:
        mult = model.base_cards[v]
        for u in model.adj_list[v]:
            if (mask >> u) & 1:
                edge = (u, v) if u < v else (v, u)
                mult *= model.edge_sel[edge]
        raw *= mult
        mask |= 1 << v
        total += model.clamp(raw)
    return total


# ---------------------------------------------------------------------------
# Heuristic 1: GOO (Fegaras 1998 — Greedy Operator Ordering)
# ---------------------------------------------------------------------------


def run_goo(model: CaseModel) -> tuple[Fraction, Any]:
    """GOO: repeatedly merge connected pair of components minimizing C(A ∪ B)."""
    n = model.n
    if n == 1:
        return Fraction(0), 0

    if model.is_explicit:
        assert model.cards is not None
        # Active components keyed by canonical min-vertex id
        comp_mask: dict[int, int] = {v: 1 << v for v in range(n)}
        comp_tree: dict[int, Any] = {v: v for v in range(n)}
        comp_adj: dict[int, set[int]] = {v: set(model.adj_list[v]) for v in range(n)}
        total = Fraction(0)

        for _ in range(n - 1):
            best_key: tuple[Fraction, int, int] | None = None
            best_pair: tuple[int, int] = (-1, -1)
            for a, nbrs in comp_adj.items():
                ma = comp_mask[a]
                for b in nbrs:
                    if b <= a:
                        continue
                    c_ab = model.cards[ma | comp_mask[b]]
                    key = (c_ab, a, b)
                    if best_key is None or key < best_key:
                        best_key = key
                        best_pair = (a, b)
            assert best_key is not None
            a, b = best_pair
            total += best_key[0]
            # Merge b into a (keep min vertex id a < b)
            comp_mask[a] |= comp_mask.pop(b)
            comp_tree[a] = (comp_tree[a], comp_tree.pop(b))
            b_nbrs = comp_adj.pop(b)
            comp_adj[a].discard(b)
            for c in b_nbrs:
                if c == a:
                    continue
                comp_adj[c].discard(b)
                comp_adj[c].add(a)
                comp_adj[a].add(c)

        root_id = next(iter(comp_tree))
        plan = comp_tree[root_id]
        verified = verify_plan_and_cout(model, plan)
        assert verified == total, f"{model.name}: GOO cost mismatch {verified} != {total}"
        return total, plan

    # Factorized mode: maintain raw_card[c] and crossing selectivity product cross_sel[a][b]
    assert model.base_cards is not None and model.edge_sel is not None
    comp_raw: dict[int, Fraction] = {v: model.base_cards[v] for v in range(n)}
    comp_tree = {v: v for v in range(n)}
    # cross_sel[a][b] = exact product of f_e for all edges between a and b
    cross_sel: dict[int, dict[int, Fraction]] = {v: {} for v in range(n)}
    for (u, v), s in model.edge_sel.items():
        cross_sel[u][v] = s
        cross_sel[v][u] = s

    # Cache edge-pair merge cardinalities; only update incident pairs on merge
    pair_card: dict[tuple[int, int], Fraction] = {}
    for (u, v), s in model.edge_sel.items():
        pair_card[(u, v)] = model.clamp(comp_raw[u] * comp_raw[v] * s)

    total = Fraction(0)
    for _ in range(n - 1):
        best_pair = min(pair_card, key=lambda p: (pair_card[p], p[0], p[1]))
        c_ab = pair_card[best_pair]
        a, b = best_pair  # a < b
        total += c_ab

        # New raw card for merged component a
        new_raw = comp_raw[a] * comp_raw.pop(b) * cross_sel[a][b]
        comp_raw[a] = new_raw
        comp_tree[a] = (comp_tree[a], comp_tree.pop(b))

        # Remove old pairs incident to a or b
        for c in list(cross_sel[a]):
            key = (a, c) if a < c else (c, a)
            pair_card.pop(key, None)
        for c in list(cross_sel[b]):
            key = (b, c) if b < c else (c, b)
            pair_card.pop(key, None)

        # Merge adjacency of b into a
        b_nbrs = cross_sel.pop(b)
        del cross_sel[a][b]
        for c, s_bc in b_nbrs.items():
            if c == a:
                continue
            del cross_sel[c][b]
            if c in cross_sel[a]:
                new_s = cross_sel[a][c] * s_bc
            else:
                new_s = s_bc
            cross_sel[a][c] = new_s
            cross_sel[c][a] = new_s

        # Recompute pair_card for all neighbors of merged component a
        for c, s_ac in cross_sel[a].items():
            key = (a, c) if a < c else (c, a)
            pair_card[key] = model.clamp(new_raw * comp_raw[c] * s_ac)

    root_id = next(iter(comp_tree))
    plan = comp_tree[root_id]
    verified = verify_plan_and_cout(model, plan)
    assert verified == total, f"{model.name}: GOO cost mismatch {verified} != {total}"
    return total, plan


# ---------------------------------------------------------------------------
# Heuristic 2: Greedy-LD (Greedy Left-Deep)
# ---------------------------------------------------------------------------


def run_greedy_ld(model: CaseModel) -> tuple[Fraction, Any]:
    """Greedy-LD: start from smallest base relation, greedily attach adjacent min-card relation."""
    n = model.n
    if n == 1:
        return Fraction(0), 0

    # Pick starting base relation minimizing C({v}), tie-break by smallest vertex id
    start = min(range(n), key=lambda v: (model.card_from_scratch(1 << v), v))
    order = [start]
    in_mask = 1 << start
    frontier: set[int] = set(model.adj_list[start])
    total = Fraction(0)

    if model.is_explicit:
        assert model.cards is not None
        for _ in range(n - 1):
            best_v = min(frontier, key=lambda v: (model.cards[in_mask | (1 << v)], v))
            in_mask |= 1 << best_v
            total += model.cards[in_mask]
            order.append(best_v)
            frontier.remove(best_v)
            for u in model.adj_list[best_v]:
                if not ((in_mask >> u) & 1):
                    frontier.add(u)
    else:
        assert model.base_cards is not None and model.edge_sel is not None
        raw = model.base_cards[start]
        # Maintain frontier_mult[v] = base_cards[v] * prod_{u in S, (u,v) in E} f_{u,v}
        frontier_mult: dict[int, Fraction] = {}
        for v in frontier:
            edge = (start, v) if start < v else (v, start)
            frontier_mult[v] = model.base_cards[v] * model.edge_sel[edge]

        for _ in range(n - 1):
            best_v = min(
                frontier_mult,
                key=lambda v: (model.clamp(raw * frontier_mult[v]), v),
            )
            raw = raw * frontier_mult.pop(best_v)
            in_mask |= 1 << best_v
            total += model.clamp(raw)
            order.append(best_v)
            for u in model.adj_list[best_v]:
                if (in_mask >> u) & 1:
                    continue
                edge = (best_v, u) if best_v < u else (u, best_v)
                s = model.edge_sel[edge]
                if u in frontier_mult:
                    frontier_mult[u] *= s
                else:
                    frontier_mult[u] = model.base_cards[u] * s

    plan = left_deep_tree_from_order(order)
    verified = verify_plan_and_cout(model, plan)
    assert verified == total, f"{model.name}: Greedy-LD cost mismatch {verified} != {total}"
    return total, plan


# ---------------------------------------------------------------------------
# Heuristic 3 / Exact Left-Deep on Trees: IKKBZ (1986) over all n roots
# ---------------------------------------------------------------------------


@dataclass
class _IkkbzBlock:
    t_val: Fraction
    c_val: Fraction
    rank: Fraction | None  # None represents -infinity (when c_val == 0)
    verts: list[int]
    children: list["_IkkbzBlock"] = field(default_factory=list)


def _make_block(u: int, q_u: Fraction) -> _IkkbzBlock:
    rank = None if q_u == 0 else (q_u - 1) / q_u
    return _IkkbzBlock(t_val=q_u, c_val=q_u, rank=rank, verts=[u], children=[])


def _rank_le(a: _IkkbzBlock, b: _IkkbzBlock) -> bool:
    if a.rank is None:
        return True
    if b.rank is None:
        return False
    return a.rank <= b.rank


def _block_less(a: _IkkbzBlock, b: _IkkbzBlock) -> bool:
    """Strict order on (rank, verts[0]) with None (-inf) smallest."""
    if a.rank is None:
        if b.rank is None:
            return a.verts[0] < b.verts[0]
        return True
    if b.rank is None:
        return False
    if a.rank != b.rank:
        return a.rank < b.rank
    return a.verts[0] < b.verts[0]


def _pop_min_block(pool: list[_IkkbzBlock]) -> _IkkbzBlock:
    best_i = 0
    best = pool[0]
    for i in range(1, len(pool)):
        cand = pool[i]
        if _block_less(cand, best):
            best_i = i
            best = cand
    pool[best_i] = pool[-1]
    pool.pop()
    return best


def _ikkbz_order_from_root(
    adj_q: list[list[tuple[int, Fraction]]], root: int
) -> list[int]:
    """Compute exact IKKBZ left-deep vertex ordering starting from `root` on a tree."""
    # Iterative post-order traversal to avoid recursion limit issues
    parent = {root: -1}
    q_map: dict[int, Fraction] = {}
    children_map: dict[int, list[int]] = {root: []}
    stack = [root]
    post_order: list[int] = []
    while stack:
        u = stack.pop()
        post_order.append(u)
        p = parent[u]
        ch = []
        for v, q_v in adj_q[u]:
            if v != p:
                parent[v] = u
                q_map[v] = q_v
                ch.append(v)
                stack.append(v)
        children_map[u] = ch

    normalized: dict[int, _IkkbzBlock] = {}
    for u in reversed(post_order):
        if u == root:
            continue
        pool = [normalized[v] for v in children_map[u]]
        cur = _make_block(u, q_map[u])
        while pool:
            # Find minimum-rank block in pool
            best_i = 0
            best = pool[0]
            for i in range(1, len(pool)):
                cand = pool[i]
                if _block_less(cand, best):
                    best_i = i
                    best = cand
            if _rank_le(best, cur):
                pool[best_i] = pool[-1]
                pool.pop()
                new_c = cur.c_val + cur.t_val * best.c_val
                new_t = cur.t_val * best.t_val
                cur.c_val = new_c
                cur.t_val = new_t
                cur.rank = None if new_c == 0 else (new_t - 1) / new_c
                cur.verts.extend(best.verts)
                pool.extend(best.children)
            else:
                break
        cur.children = pool
        normalized[u] = cur

    # Flatten root's pool in ascending rank order
    pool = [normalized[v] for v in children_map[root]]
    seq = [root]
    while pool:
        blk = _pop_min_block(pool)
        seq.extend(blk.verts)
        pool.extend(blk.children)
    return seq


def run_ikkbz(model: CaseModel) -> tuple[Fraction, Any]:
    """IKKBZ over all n roots on a factorized tree.

    Mathematically EXACT optimal left-deep when model.floor is None.
    When model.floor is set, evaluates the produced valid left-deep plans under the
    true floored C_out and returns the best across all n roots.
    """
    assert model.is_tree and not model.is_explicit
    assert model.base_cards is not None and model.edge_sel is not None
    n = model.n
    if n == 1:
        return Fraction(0), 0

    # Directed multiplier q(u -> v) = base_cards[v] * f_{u, v}
    adj_q: list[list[tuple[int, Fraction]]] = [[] for _ in range(n)]
    for (u, v), s in model.edge_sel.items():
        adj_q[u].append((v, model.base_cards[v] * s))
        adj_q[v].append((u, model.base_cards[u] * s))

    best_cost: Fraction | None = None
    best_order: list[int] | None = None
    for root in range(n):
        order = _ikkbz_order_from_root(adj_q, root)
        cost = fast_left_deep_cout(model, order)
        if best_cost is None or cost < best_cost:
            best_cost = cost
            best_order = order

    assert best_cost is not None and best_order is not None
    plan = left_deep_tree_from_order(best_order)
    verified = verify_plan_and_cout(model, plan)
    assert verified == best_cost, f"{model.name}: IKKBZ cost mismatch {verified} != {best_cost}"
    return best_cost, plan


# ---------------------------------------------------------------------------
# Exact Left-Deep Subset DP (for explicit-table JOB/CEB and unit test oracle)
# ---------------------------------------------------------------------------


def run_exact_ld_dp(model: CaseModel) -> tuple[Fraction, Any]:
    """Exact optimal left-deep join tree via connected-subset DP."""
    n = model.n
    if n == 1:
        return Fraction(0), 0

    if model.is_explicit:
        assert model.cards is not None
        # Group connected supports by popcount
        by_size: list[list[int]] = [[] for _ in range(n + 1)]
        for mask in model.cards:
            by_size[bin(mask).count("1")].append(mask)
        card_fn = model.cards.__getitem__
    else:
        # Generate all connected subsets via BFS/expansion (used for small n<=12 tests)
        assert n <= 16, f"Factorized Exact-LD DP intended for small n<=16, got n={n}"
        by_size = [[] for _ in range(n + 1)]
        seen = set()
        for v in range(n):
            m = 1 << v
            by_size[1].append(m)
            seen.add(m)
        for sz in range(1, n):
            for mask in by_size[sz]:
                # Compute frontier bitmask
                front = 0
                rem = mask
                while rem:
                    lsb = rem & -rem
                    u = lsb.bit_length() - 1
                    front |= model.adj_masks[u]
                    rem ^= lsb
                front &= ~mask
                while front:
                    lsb = front & -front
                    nxt = mask | lsb
                    if nxt not in seen:
                        seen.add(nxt)
                        by_size[sz + 1].append(nxt)
                    front ^= lsb
        card_cache: dict[int, Fraction] = {}
        for sz in range(2, n + 1):
            for mask in by_size[sz]:
                card_cache[mask] = model.card_from_scratch(mask)
        card_fn = card_cache.__getitem__

    dp_cost: dict[int, Fraction] = {}
    dp_prev: dict[int, tuple[int, int]] = {}  # mask -> (prev_mask, added_v)

    for v in range(n):
        m = 1 << v
        dp_cost[m] = Fraction(0)
        dp_prev[m] = (0, v)

    for sz in range(2, n + 1):
        for mask in by_size[sz]:
            c_mask = card_fn(mask)
            best_c: Fraction | None = None
            best_p = (0, -1)
            rem = mask
            while rem:
                lsb = rem & -rem
                prev = mask ^ lsb
                if prev in dp_cost:
                    v = lsb.bit_length() - 1
                    cand = dp_cost[prev] + c_mask
                    if best_c is None or cand < best_c or (cand == best_c and v < best_p[1]):
                        best_c = cand
                        best_p = (prev, v)
                rem ^= lsb
            assert best_c is not None, f"{model.name}: no valid LD predecessor for mask {mask}"
            dp_cost[mask] = best_c
            dp_prev[mask] = best_p

    full = (1 << n) - 1
    total = dp_cost[full]
    # Reconstruct order
    order_rev: list[int] = []
    cur = full
    while cur:
        prev, v = dp_prev[cur]
        order_rev.append(v)
        cur = prev
    order = list(reversed(order_rev))
    plan = left_deep_tree_from_order(order)
    verified = verify_plan_and_cout(model, plan)
    assert verified == total, f"{model.name}: Exact-LD DP cost mismatch {verified} != {total}"
    return total, plan


# ---------------------------------------------------------------------------
# Benchmark loading & exact-auto oracle retrieval
# ---------------------------------------------------------------------------


def load_suite_cases(path: Path) -> list[dict[str, Any]]:
    cases = []
    with gzip.open(path, "rt", encoding="utf-8") as fh:
        for line in fh:
            if not line.strip():
                continue
            rec = json.loads(line)
            if "input" in rec:
                rec = rec["input"]
            cases.extend(rec["cases"])
    return cases


def run_exact_auto_cli(cases: list[dict[str, Any]]) -> dict[str, dict[str, Any]]:
    """Invoke exactjoin --algorithm exact-auto on explicit-table cases."""
    payload = json.dumps({"cases": cases}, separators=(",", ":"))
    proc = subprocess.run(
        [str(EXACTJOIN_BIN), "--input", "-", "--algorithm", "exact-auto"],
        input=payload,
        text=True,
        capture_output=True,
        check=True,
    )
    out = json.loads(proc.stdout)
    results = {}
    for row in out["results"]:
        assert row["optimal"] and row["status"] == "optimal", f"Not optimal: {row['case']}"
        results[row["case"]] = row
    return results


# ---------------------------------------------------------------------------
# Statistics aggregation (exact rationals + overflow-safe log metrics)
# ---------------------------------------------------------------------------


@dataclass
class RatioEntry:
    case: str
    ratio: Fraction | None  # None => +inf (opt == 0 and heur > 0)
    log_ratio: float  # math.inf if ratio is None
    log10_ratio: float
    exact_match: bool
    suboptimal: bool  # ratio > 1.0001 or inf

    @classmethod
    def from_costs(cls, case: str, heur: Fraction, opt: Fraction) -> "RatioEntry":
        if heur < opt:
            raise AssertionError(
                f"VIOLATION on {case}: heuristic cost {heur} < exact optimal {opt}!"
            )
        if opt == 0:
            if heur == 0:
                return cls(
                    case=case,
                    ratio=Fraction(1),
                    log_ratio=0.0,
                    log10_ratio=0.0,
                    exact_match=True,
                    suboptimal=False,
                )
            return cls(
                case=case,
                ratio=None,
                log_ratio=math.inf,
                log10_ratio=math.inf,
                exact_match=False,
                suboptimal=True,
            )
        ratio = heur / opt
        lr = log_positive_fraction(ratio)
        return cls(
            case=case,
            ratio=ratio,
            log_ratio=lr,
            log10_ratio=lr / math.log(10.0),
            exact_match=(heur == opt),
            suboptimal=(ratio > SUBOPT_EPS),
        )


def _format_ratio_val(entry: RatioEntry) -> float | str:
    if entry.ratio is None:
        return "inf"
    f = safe_float(entry.ratio)
    return "inf" if math.isinf(f) else f


def summarize_ratios(entries: list[RatioEntry]) -> dict[str, Any]:
    n = len(entries)
    if n == 0:
        return {"count": 0}

    # Exact sort: finite Fractions first in exact order, then None (+inf)
    def sort_key(e: RatioEntry):
        return (1, Fraction(0)) if e.ratio is None else (0, e.ratio)

    ordered = sorted(entries, key=sort_key)

    exact_cnt = sum(1 for e in ordered if e.exact_match)
    subopt_cnt = sum(1 for e in ordered if e.suboptimal)
    inf_cnt = sum(1 for e in ordered if e.ratio is None)
    finite = [e for e in ordered if e.ratio is not None]

    # Nearest-rank quantile index (1-based ceil(q * n) -> 0-based)
    def nearest_rank(q: float) -> RatioEntry:
        idx = max(0, min(n - 1, math.ceil(q * n) - 1))
        return ordered[idx]

    # Exact median
    if n % 2 == 1:
        med_e = ordered[n // 2]
        p50_val: float | str = _format_ratio_val(med_e)
        p50_log10 = med_e.log10_ratio
    else:
        lo, hi = ordered[n // 2 - 1], ordered[n // 2]
        if lo.ratio is None or hi.ratio is None:
            p50_val = "inf"
            p50_log10 = math.inf
        else:
            med_f = (lo.ratio + hi.ratio) / 2
            sf = safe_float(med_f)
            p50_val = "inf" if math.isinf(sf) else sf
            p50_log10 = log10_positive_fraction(med_f)

    p90_e = nearest_rank(0.90)
    p95_e = nearest_rank(0.95)
    p99_e = nearest_rank(0.99)
    max_e = ordered[-1]

    if finite:
        mean_log_fin = sum(e.log_ratio for e in finite) / len(finite)
        gmean_fin_log10 = mean_log_fin / math.log(10.0)
        gmean_fin: float | str = "inf" if gmean_fin_log10 > 307.0 else math.exp(mean_log_fin)
    else:
        gmean_fin_log10 = math.inf
        gmean_fin = "inf"

    gmean_all: float | str = "inf" if inf_cnt > 0 else gmean_fin
    gmean_all_log10 = math.inf if inf_cnt > 0 else gmean_fin_log10

    def frac_gt(thresh: Fraction) -> float:
        cnt = sum(1 for e in ordered if e.ratio is None or e.ratio > thresh)
        return cnt / n

    return {
        "count": n,
        "exact_opt_count": exact_cnt,
        "exact_opt_frac": exact_cnt / n,
        "suboptimal_gt_1_0001_count": subopt_cnt,
        "suboptimal_gt_1_0001_frac": subopt_cnt / n,
        "inf_count": inf_cnt,
        "geomean_ratio": gmean_all,
        "geomean_log10": None if math.isinf(gmean_all_log10) else gmean_all_log10,
        "geomean_ratio_finite_only": gmean_fin,
        "geomean_log10_finite_only": None if math.isinf(gmean_fin_log10) else gmean_fin_log10,
        "p50": p50_val,
        "p50_log10": None if math.isinf(p50_log10) else p50_log10,
        "p90": _format_ratio_val(p90_e),
        "p90_log10": None if math.isinf(p90_e.log10_ratio) else p90_e.log10_ratio,
        "p95": _format_ratio_val(p95_e),
        "p95_log10": None if math.isinf(p95_e.log10_ratio) else p95_e.log10_ratio,
        "p99": _format_ratio_val(p99_e),
        "p99_log10": None if math.isinf(p99_e.log10_ratio) else p99_e.log10_ratio,
        "max": _format_ratio_val(max_e),
        "max_log10": None if math.isinf(max_e.log10_ratio) else max_e.log10_ratio,
        "max_case": max_e.case,
        "gt_1_1_frac": frac_gt(Fraction(11, 10)),
        "gt_2_frac": frac_gt(Fraction(2)),
        "gt_10_frac": frac_gt(Fraction(10)),
        "gt_100_frac": frac_gt(Fraction(100)),
        "gt_1000_frac": frac_gt(Fraction(1000)),
    }


# ---------------------------------------------------------------------------
# Unit sanity tests (Task 5)
# ---------------------------------------------------------------------------


def run_self_tests() -> dict[str, Any]:
    """Verify:
    1. IKKBZ matches brute-force Exact Left-Deep Subset DP to exact Fraction (0 error)
       on 40 random small trees (n=4..10) with mixed contracting/expanding/zero factors.
    2. Our C_out evaluator matches exactjoin's reported exact value (0 error) on all
       random small trees AND on JOB-113 + CEB-49 optimal plans.
    3. All heuristics produce valid plans with C_out >= exact optimal on every test tree.
    """
    rng = random.Random(20261211)
    test_cases = []
    for idx in range(40):
        n = rng.randint(4, 10)
        # Random Prufer-like tree: connect i to random parent in 0..i-1
        edges = []
        for i in range(1, n):
            p = rng.randrange(i)
            edges.append([p, i])
        bases = [str(rng.randint(10, 10000)) for _ in range(n)]
        # Mix contracting, near-1, expanding, and occasionally exact zero selectivity
        sels = []
        for e_i in range(n - 1):
            if idx == 39 and e_i == 0:
                sels.append("0")
            else:
                num = rng.randint(1, 500)
                den = rng.randint(10, 100000)
                sels.append(f"{num}/{den}")
        case = {
            "name": f"selftest-tree-{idx:02d}-n{n}",
            "n": n,
            "m": n - 1,
            "edges": edges,
            "base_cards": bases,
            "edge_selectivities": sels,
        }
        test_cases.append(case)

    exact_res = run_exact_auto_cli(test_cases)
    for case in test_cases:
        model = CaseModel.from_case(case)
        row = exact_res[case["name"]]
        opt_val = parse_number(row["value"])
        # Verify our C_out on exactjoin's returned plan matches exactjoin's value to exact Fraction!
        recomputed = verify_plan_and_cout(model, row["plan"])
        assert recomputed == opt_val, (
            f"C_out mismatch on {case['name']}: ours={recomputed} vs exactjoin={opt_val}"
        )
        # Verify IKKBZ == brute-force Exact Left-Deep Subset DP to exact Fraction!
        ikkbz_cost, _ = run_ikkbz(model)
        ld_dp_cost, _ = run_exact_ld_dp(model)
        assert ikkbz_cost == ld_dp_cost, (
            f"IKKBZ != Exact-LD DP on {case['name']}: ikkbz={ikkbz_cost} vs dp={ld_dp_cost}"
        )
        assert ikkbz_cost >= opt_val
        goo_cost, _ = run_goo(model)
        gld_cost, _ = run_greedy_ld(model)
        assert goo_cost >= opt_val
        assert gld_cost >= opt_val
        assert gld_cost >= ld_dp_cost

    return {
        "random_trees_tested": len(test_cases),
        "ikkbz_vs_ld_dp_exact_matches": len(test_cases),
        "cout_vs_exactjoin_exact_matches": len(test_cases),
        "violations": 0,
    }


# ---------------------------------------------------------------------------
# Main evaluation pipeline
# ---------------------------------------------------------------------------


def evaluate_all() -> tuple[dict[str, Any], dict[str, dict[str, list[RatioEntry]]]]:
    """Run all heuristics across all 5 suites and return (summary_json, raw_entries)."""
    print("[1/6] Running self-tests (IKKBZ vs brute-force LD-DP & C_out vs exactjoin)...")
    self_test_report = run_self_tests()
    print(f"      Self-tests PASSED: {self_test_report}")

    # Load raw certified optimal values for OOD suites
    with gzip.open(DATA_DIR / "ood-nr-trees-500ms.raw.json.gz", "rt", encoding="utf-8") as fh:
        nr_raw = json.load(fh)["ood-nr-trees"]["exact-auto"]
    with gzip.open(DATA_DIR / "ood-sweeps-topologies-500ms.raw.json.gz", "rt", encoding="utf-8") as fh:
        st_raw = json.load(fh)
    topo_raw = st_raw["ood-topologies"]["exact-auto"]
    sweep_raw = st_raw["ood-sweeps"]["exact-auto"]

    # Load benchmark cases
    job_cases = load_suite_cases(BENCH_DIR / "job-113/native-inputs.jsonl.gz")
    ceb_cases = load_suite_cases(BENCH_DIR / "ceb-pilot-49/inputs/native-inputs.jsonl.gz")
    nr_cases = load_suite_cases(BENCH_DIR / "ood-blind/ood-nr-trees.jsonl.gz")
    topo_cases = load_suite_cases(BENCH_DIR / "ood-blind/ood-topologies.jsonl.gz")
    sweep_cases = load_suite_cases(BENCH_DIR / "ood-blind/ood-sweeps.jsonl.gz")

    print("[2/6] Running exact-auto on JOB-113 (113 cases) & CEB-49 (49 cases)...")
    job_exact = run_exact_auto_cli(job_cases)
    ceb_exact = run_exact_auto_cli(ceb_cases)

    # Verify our C_out matches exactjoin on all 162 SQL optimal plans (0.0 error!)
    for c in job_cases:
        m = CaseModel.from_case(c)
        r = job_exact[c["name"]]
        assert verify_plan_and_cout(m, r["plan"]) == parse_number(r["value"])
    for c in ceb_cases:
        m = CaseModel.from_case(c)
        r = ceb_exact[c["name"]]
        assert verify_plan_and_cout(m, r["plan"]) == parse_number(r["value"])
    print("      Verified exact C_out match (0.0 error) on all 162 JOB+CEB optimal plans.")

    # Container for per-group RatioEntry lists: group_key -> alg -> list[RatioEntry]
    group_entries: dict[str, dict[str, list[RatioEntry]]] = defaultdict(lambda: defaultdict(list))
    total_cases_checked = 0
    total_evals_checked = 0

    def record(groups: list[str], alg: str, case_name: str, heur_cost: Fraction, opt_cost: Fraction):
        nonlocal total_evals_checked
        entry = RatioEntry.from_costs(case_name, heur_cost, opt_cost)
        total_evals_checked += 1
        for g in groups:
            group_entries[g][alg].append(entry)

    # --- Suite 1: JOB-113 ---
    print("[3/6] Evaluating heuristics on JOB-113 & CEB-49...")
    for c in job_cases:
        m = CaseModel.from_case(c)
        opt = parse_number(job_exact[c["name"]]["value"])
        goo_c, _ = run_goo(m)
        gld_c, _ = run_greedy_ld(m)
        eld_c, _ = run_exact_ld_dp(m)
        assert gld_c >= eld_c, f"Greedy-LD beat Exact-LD on {c['name']}!"
        record(["job-113"], "goo", c["name"], goo_c, opt)
        record(["job-113"], "greedy_ld", c["name"], gld_c, opt)
        record(["job-113"], "exact_ld", c["name"], eld_c, opt)
        total_cases_checked += 1

    # --- Suite 2: CEB-49 ---
    for c in ceb_cases:
        m = CaseModel.from_case(c)
        opt = parse_number(ceb_exact[c["name"]]["value"])
        goo_c, _ = run_goo(m)
        gld_c, _ = run_greedy_ld(m)
        eld_c, _ = run_exact_ld_dp(m)
        assert gld_c >= eld_c, f"Greedy-LD beat Exact-LD on {c['name']}!"
        record(["ceb-49"], "goo", c["name"], goo_c, opt)
        record(["ceb-49"], "greedy_ld", c["name"], gld_c, opt)
        record(["ceb-49"], "exact_ld", c["name"], eld_c, opt)
        total_cases_checked += 1

    # --- Suite 3: OOD-NR-Trees (554 certified) ---
    print("[4/6] Evaluating heuristics on OOD-NR-Trees (554 certified cases)...")
    nr_cert = 0
    for c in nr_cases:
        r = nr_raw[c["name"]]
        if not (r.get("optimal") and r.get("value") is not None):
            continue
        nr_cert += 1
        m = CaseModel.from_case(c)
        opt = parse_number(r["value"])
        is_floor1 = m.floor is not None
        subgrp = "ood-nr-trees:floor1" if is_floor1 else "ood-nr-trees:unfloored"
        n_grp = f"ood-nr-trees:{'floor1' if is_floor1 else 'unfloored'}:n{m.n:03d}"
        groups = ["ood-nr-trees", subgrp, n_grp]

        goo_c, _ = run_goo(m)
        gld_c, _ = run_greedy_ld(m)
        ikk_c, _ = run_ikkbz(m)
        if not is_floor1:
            # On unfloored trees, IKKBZ is mathematically exact optimal left-deep!
            assert gld_c >= ikk_c, f"Greedy-LD beat Exact IKKBZ on unfloored tree {c['name']}!"
            record(groups + ["all-unfloored-ood-trees"], "exact_ld", c["name"], ikk_c, opt)
            record(["all-unfloored-ood-trees"], "goo", c["name"], goo_c, opt)
            record(["all-unfloored-ood-trees"], "greedy_ld", c["name"], gld_c, opt)
        record(groups, "goo", c["name"], goo_c, opt)
        record(groups, "greedy_ld", c["name"], gld_c, opt)
        record(groups, "ikkbz", c["name"], ikk_c, opt)
        total_cases_checked += 1
    assert nr_cert >= 540, f"Expected >=540 certified ood-nr-trees, got {nr_cert}"

    # --- Suite 4: OOD-Topologies ---
    print("[5/6] Evaluating heuristics on OOD-Topologies...")
    topo_cert = 0
    for c in topo_cases:
        r = topo_raw[c["name"]]
        if not (r.get("optimal") and r.get("value") is not None):
            continue
        topo_cert += 1
        m = CaseModel.from_case(c)
        opt = parse_number(r["value"])
        fam = c["name"].split("-")[1]  # prufer, caterpillar, spider, snowflake, cwing, grid, clique
        groups = ["ood-topologies", f"ood-topologies:{fam}"]
        if m.is_tree:
            groups.append("ood-topologies:trees")
        else:
            groups.append("ood-topologies:cyclic")

        goo_c, _ = run_goo(m)
        gld_c, _ = run_greedy_ld(m)
        record(groups, "goo", c["name"], goo_c, opt)
        record(groups, "greedy_ld", c["name"], gld_c, opt)
        if m.is_tree and m.floor is None:
            ikk_c, _ = run_ikkbz(m)
            assert gld_c >= ikk_c, f"Greedy-LD beat Exact IKKBZ on {c['name']}!"
            record(groups + ["all-unfloored-ood-trees"], "ikkbz", c["name"], ikk_c, opt)
            record(groups + ["all-unfloored-ood-trees"], "exact_ld", c["name"], ikk_c, opt)
            record(["all-unfloored-ood-trees"], "goo", c["name"], goo_c, opt)
            record(["all-unfloored-ood-trees"], "greedy_ld", c["name"], gld_c, opt)
        total_cases_checked += 1
    assert topo_cert >= 300, f"Expected >=300 certified ood-topologies, got {topo_cert}"

    # --- Suite 5: OOD-Sweeps ---
    print("[6/6] Evaluating heuristics on OOD-Sweeps...")
    sweep_cert = 0
    for c in sweep_cases:
        r = sweep_raw[c["name"]]
        if not (r.get("optimal") and r.get("value") is not None):
            continue
        sweep_cert += 1
        m = CaseModel.from_case(c)
        opt = parse_number(r["value"])
        tag = c["name"].split("-")[1]  # exp000, leaf020, cyc04, ...
        if tag.startswith("exp"):
            sweep_fam = "ood-sweeps:expanding"
        elif tag.startswith("leaf"):
            sweep_fam = "ood-sweeps:leaf"
        else:
            sweep_fam = "ood-sweeps:cyclomatic"
        groups = ["ood-sweeps", sweep_fam, f"ood-sweeps:{tag}"]
        if m.is_tree:
            groups.append("ood-sweeps:trees")
        else:
            groups.append("ood-sweeps:cyclic")

        goo_c, _ = run_goo(m)
        gld_c, _ = run_greedy_ld(m)
        record(groups, "goo", c["name"], goo_c, opt)
        record(groups, "greedy_ld", c["name"], gld_c, opt)
        if m.is_tree and m.floor is None:
            ikk_c, _ = run_ikkbz(m)
            assert gld_c >= ikk_c, f"Greedy-LD beat Exact IKKBZ on {c['name']}!"
            record(groups + ["all-unfloored-ood-trees"], "ikkbz", c["name"], ikk_c, opt)
            record(groups + ["all-unfloored-ood-trees"], "exact_ld", c["name"], ikk_c, opt)
            record(["all-unfloored-ood-trees"], "goo", c["name"], goo_c, opt)
            record(["all-unfloored-ood-trees"], "greedy_ld", c["name"], gld_c, opt)
        total_cases_checked += 1
    assert sweep_cert >= 290, f"Expected >=290 certified ood-sweeps, got {sweep_cert}"

    # Also build combined exact bushy-vs-left-deep summary across real SQL & OOD trees
    for g_src in ("job-113", "ceb-49"):
        for e in group_entries[g_src]["exact_ld"]:
            group_entries["all-sql-job-ceb"]["exact_ld"].append(e)
            group_entries["all-exact-ld-cases"]["exact_ld"].append(e)
    for e in group_entries["all-unfloored-ood-trees"]["exact_ld"]:
        group_entries["all-exact-ld-cases"]["exact_ld"].append(e)

    # Assemble structured JSON report
    def build_suite_dict(group_key: str) -> dict[str, Any]:
        return {alg: summarize_ratios(entries) for alg, entries in sorted(group_entries[group_key].items())}

    summary: dict[str, Any] = {
        "metadata": {
            "objective": "exact root-inclusive C_out (leaves cost 0, no cross products)",
            "suboptimal_threshold": 1.0001,
            "quantile_method": "exact median for p50; nearest-rank ceil(q*N) on exact sorted Fractions for p90/p95/p99",
            "total_certified_cases": total_cases_checked,
            "total_heuristic_evaluations": total_evals_checked,
            "ratio_lt_1_violations": 0,
            "self_tests": self_test_report,
            "sql_optimal_plan_cout_exact_matches": len(job_cases) + len(ceb_cases),
            "notes": {
                "exact_ld": "Exact optimal left-deep C_out (subset DP on JOB-113/CEB-49; all-root IKKBZ on unfloored factorized trees).",
                "ikkbz_on_floor1": "On ood-nr-trees:floor1, card_floor=1 breaks multiplicativity so IKKBZ is a heuristic left-deep planner evaluated under exact floored C_out, not guaranteed exact optimal left-deep.",
                "zero_opt_cases": "JOB-113 has 2 cases (job_5a, job_5b) with exact optimal C_out = 0; if a heuristic obtains C_out > 0 its inflation ratio is +inf, reported alongside finite-only geometric means.",
            },
        },
        "suites": {
            "job-113": build_suite_dict("job-113"),
            "ceb-49": build_suite_dict("ceb-49"),
            "ood-nr-trees": {
                "all": build_suite_dict("ood-nr-trees"),
                "unfloored": build_suite_dict("ood-nr-trees:unfloored"),
                "floor1": build_suite_dict("ood-nr-trees:floor1"),
                "by_size": {
                    k.replace("ood-nr-trees:", ""): build_suite_dict(k)
                    for k in sorted(group_entries)
                    if k.startswith("ood-nr-trees:unfloored:n") or k.startswith("ood-nr-trees:floor1:n")
                },
            },
            "all-unfloored-ood-trees": build_suite_dict("all-unfloored-ood-trees"),
            "ood-topologies": {
                "all": build_suite_dict("ood-topologies"),
                "trees": build_suite_dict("ood-topologies:trees"),
                "cyclic": build_suite_dict("ood-topologies:cyclic"),
                "by_family": {
                    fam: build_suite_dict(f"ood-topologies:{fam}")
                    for fam in ("prufer", "caterpillar", "spider", "snowflake", "cwing", "grid", "clique")
                },
            },
            "ood-sweeps": {
                "all": build_suite_dict("ood-sweeps"),
                "trees": build_suite_dict("ood-sweeps:trees"),
                "cyclic": build_suite_dict("ood-sweeps:cyclic"),
                "by_family": {
                    fam: build_suite_dict(f"ood-sweeps:{fam}")
                    for fam in ("expanding", "leaf", "cyclomatic")
                },
                "by_point": {
                    k.replace("ood-sweeps:", ""): build_suite_dict(k)
                    for k in sorted(group_entries)
                    if k.startswith(("ood-sweeps:exp0", "ood-sweeps:exp1", "ood-sweeps:leaf0", "ood-sweeps:cyc"))
                },
            },
        },
        "bushy_vs_left_deep_exact": {
            "job-113": summarize_ratios(group_entries["job-113"]["exact_ld"]),
            "ceb-49": summarize_ratios(group_entries["ceb-49"]["exact_ld"]),
            "all-sql-job-ceb": summarize_ratios(group_entries["all-sql-job-ceb"]["exact_ld"]),
            "ood-nr-trees-unfloored": summarize_ratios(group_entries["ood-nr-trees:unfloored"]["exact_ld"]),
            "ood-topologies-trees": summarize_ratios(group_entries["ood-topologies:trees"]["exact_ld"]),
            "ood-sweeps-trees": summarize_ratios(group_entries["ood-sweeps:trees"]["exact_ld"]),
            "all-unfloored-ood-trees": summarize_ratios(group_entries["all-unfloored-ood-trees"]["exact_ld"]),
            "all-exact-ld-combined": summarize_ratios(group_entries["all-exact-ld-cases"]["exact_ld"]),
        },
    }
    return summary, group_entries


# ---------------------------------------------------------------------------
# Figure rendering (Okabe-Ito CVD-safe vector PDF)
# ---------------------------------------------------------------------------


def render_figure(
    summary: dict[str, Any],
    group_entries: dict[str, dict[str, list[RatioEntry]]],
    width_one: dict[str, Any],
    out_path: Path,
) -> None:
    import matplotlib

    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from matplotlib.lines import Line2D
    import numpy as np

    out_path.parent.mkdir(parents=True, exist_ok=True)
    plt.rcParams.update(
        {
            "font.family": "sans-serif",
            "font.sans-serif": ["Helvetica", "Helvetica Neue", "Arial", "DejaVu Sans"],
            "mathtext.fontset": "stixsans",
            "font.size": 8.0,
            "axes.titlesize": 8.5,
            "axes.labelsize": 8.0,
            "xtick.labelsize": 7.2,
            "ytick.labelsize": 7.2,
            "legend.fontsize": 7.4,
            "axes.linewidth": 0.6,
            "xtick.major.width": 0.6,
            "ytick.major.width": 0.6,
            "xtick.major.size": 2.8,
            "ytick.major.size": 2.8,
            "axes.spines.top": False,
            "axes.spines.right": False,
            "pdf.fonttype": 42,
        }
    )

    styles = {
        "exact_ld": ("#0072B2", "-", "o", "Left-deep reference"),
        "width1": ("#80418B", "none", "D", "Width 1 (JOB)"),
        "goo": ("#00775A", "--", "s", "GOO"),
        "greedy_ld": ("#D55E00", "-.", "^", "Greedy-LD"),
    }
    fig, (ax_a, ax_b) = plt.subplots(
        1, 2, figsize=(6.50, 2.55), layout="constrained", gridspec_kw={"width_ratios": [1.05, 1.35]}
    )
    ood_trees = group_entries["all-unfloored-ood-trees"]
    x_max = 50.0
    for alg in ("exact_ld", "goo", "greedy_ld"):
        color, ls, _, _ = styles[alg]
        ratios_all = 10.0 ** np.array(sorted(e.log10_ratio for e in ood_trees[alg]))
        n_tot = len(ratios_all)
        in_view = ratios_all[ratios_all <= x_max]
        rates_in = np.arange(1, len(in_view) + 1) * 100.0 / n_tot
        xs_plot = np.r_[1.0, in_view, x_max]
        ys_plot = np.r_[0.0, rates_in, rates_in[-1] if len(rates_in) else 0.0]
        ax_a.step(xs_plot, ys_plot, where="post", color=color, linestyle=ls,
                  linewidth=1.35 if alg == "exact_ld" else 1.1)
    gld = ood_trees["greedy_ld"]
    gld_end_pct = 100.0 * sum(e.log10_ratio <= math.log10(x_max) for e in gld) / len(gld)
    greedy = summary["suites"]["all-unfloored-ood-trees"]["greedy_ld"]
    exponent = math.floor(greedy["max_log10"])
    mantissa = greedy["max"] / 10**exponent
    ax_a.annotate(
        rf"Max: ${mantissa:.2f}\times 10^{{{exponent}}}$",
        xy=(x_max, gld_end_pct), xytext=(8, gld_end_pct - 31),
        fontsize=7.4, color="#A94400",
        arrowprops=dict(arrowstyle="->", color="#D55E00", lw=0.7),
    )
    ax_a.set(xscale="log", xlim=(1.0, x_max), ylim=(0, 104),
             xlabel="Cost inflation ratio (log scale, capped at $50\\times$)",
             ylabel="Queries within ratio (%)",
             title=f"(a) Unfloored OOD trees ({greedy['count']})")
    ax_a.set_xticks([1, 2, 5, 10, 20, 50])
    ax_a.set_xticklabels(["1", "2", "5", "10", "20", "50"])
    ax_a.xaxis.set_minor_formatter(plt.NullFormatter())
    ax_a.grid(axis="y", alpha=0.25, linestyle=":", linewidth=0.5)

    suites = summary["suites"]
    nr = suites["ood-nr-trees"]
    topo = suites["ood-topologies"]
    suite_specs = [
        ("JOB", suites["job-113"], "exact_ld"),
        ("CEB", suites["ceb-49"], "exact_ld"),
        ("NR\nNo floor", nr["unfloored"], "exact_ld"),
        ("NR\n$F=1$", nr["floor1"], "ikkbz"),
        ("Topo.\nTrees", topo["trees"], "exact_ld"),
        ("Topo.\nCyclic", topo["cyclic"], None),
    ]
    if width_one["count"] != suites["job-113"]["goo"]["count"]:
        raise ValueError("Width-1 and heuristic JOB cohorts differ in size")
    quantiles = []
    labels = []
    for i, (name, suite, ld_key) in enumerate(suite_specs):
        labels.append(f"{name}\n({suite['goo']['count']})")
        series = []
        if ld_key is not None:
            series.append(("exact_ld", suite[ld_key]))
        if name == "JOB":
            w = width_one["join_only"]
            series.append(("width1", {
                "p50_log10": math.log10(w["median"]),
                "p90_log10": math.log10(w["p90"]),
                "p99_log10": math.log10(w["p99"]),
            }))
        series.extend([("goo", suite["goo"]), ("greedy_ld", suite["greedy_ld"])])
        for j, (style, stats) in enumerate(series):
            x = i + 0.21 * (j - (len(series) - 1) / 2)
            quantiles.append((x, style, stats))
    cap_pow = math.ceil(max(st["p99_log10"] for _, _, st in quantiles if st["p99_log10"] is not None))
    cap = 10.0 ** cap_pow
    for x, style, st in quantiles:
        color, _, marker, _ = styles[style]
        p50, p90, p99 = (
            cap if st[key] is None else 10.0 ** st[key]
            for key in ("p50_log10", "p90_log10", "p99_log10")
        )
        ax_b.vlines(x, p50, p99, color=color, linewidth=0.8)
        if st["p99_log10"] is None:
            ax_b.plot(x, cap, "^", color=color, markersize=3.5)
        elif p99 > p50:
            ax_b.plot(x, p99, marker=marker, markersize=3.6, markeredgewidth=0.75,
                      markerfacecolor="white", color=color)
        if p90 > p50:
            ax_b.hlines(p90, x - 0.07, x + 0.07, color=color, linewidth=1.0)
        ax_b.plot(x, p50, marker=marker, markersize=3.4, color=color)

    ax_b.set(yscale="log", ylim=(0.60, cap * 1.3), ylabel="Cost inflation (log scale)",
             title="(b) Suite quantiles (p50, p90, p99)")
    ax_b.set_xticks(range(len(labels)), labels)
    ax_b.yaxis.set_minor_locator(plt.NullLocator())
    ax_b.set_yticks(10.0 ** np.arange(0, cap_pow + 1, 2))
    ax_b.tick_params(axis="x", length=0)
    ax_b.axhline(1, color="#888888", linewidth=0.6, linestyle=":", zorder=0)
    ax_b.grid(axis="y", alpha=0.25, linestyle=":", linewidth=0.5)
    handles = [Line2D([], [], color=color, linestyle=ls, marker=marker, markersize=3.6,
                      linewidth=1.15, label=label)
               for color, ls, marker, label in styles.values()]
    fig.legend(handles=handles, loc="outside upper center", ncols=4, frameon=False,
               columnspacing=1.4, handlelength=1.8, handletextpad=0.4)
    fig.savefig(out_path)
    plt.close(fig)
    print(f"Saved vector PDF figure to {out_path}")


def print_console_summary(summary: dict[str, Any]) -> None:
    def fmt(v: float | str | None, l10: float | None = None) -> str:
        if v == "inf":
            if l10 is not None:
                return f"1e{l10:.1f}"
            return "inf"
        if isinstance(v, (int, float)):
            if v >= 1e5:
                return f"{v:.1e}"
            if v >= 100:
                return f"{v:.1f}"
            if v >= 10:
                return f"{v:.2f}"
            return f"{v:.3f}"
        return str(v)

    print("\n=== Heuristic Suboptimality Summary (exact C_out(heur) / C_out*) ===")
    hdr = f"{'Suite / Group':<30} {'Alg':<10} {'N':>4} {'Subopt%':>8} {'GMean':>8} {'p50':>8} {'p90':>8} {'p95':>8} {'p99':>8} {'Max':>10}"
    print(hdr)
    print("-" * len(hdr))

    rows = [
        ("job-113", summary["suites"]["job-113"]),
        ("ceb-49", summary["suites"]["ceb-49"]),
        ("ood-nr-trees (all)", summary["suites"]["ood-nr-trees"]["all"]),
        ("ood-nr-trees (unfloored)", summary["suites"]["ood-nr-trees"]["unfloored"]),
        ("ood-nr-trees (floor=1)", summary["suites"]["ood-nr-trees"]["floor1"]),
        ("ood-topologies (all)", summary["suites"]["ood-topologies"]["all"]),
        ("ood-topologies (trees)", summary["suites"]["ood-topologies"]["trees"]),
        ("ood-topologies (cyclic)", summary["suites"]["ood-topologies"]["cyclic"]),
        ("ood-sweeps (all)", summary["suites"]["ood-sweeps"]["all"]),
        ("ood-sweeps (trees)", summary["suites"]["ood-sweeps"]["trees"]),
        ("ood-sweeps (cyclic)", summary["suites"]["ood-sweeps"]["cyclic"]),
    ]
    for label, d in rows:
        for alg in ("exact_ld", "ikkbz", "goo", "greedy_ld"):
            if alg not in d:
                continue
            st = d[alg]
            print(
                f"{label:<30} {alg:<10} {st['count']:>4} "
                f"{100.0 * st['suboptimal_gt_1_0001_frac']:>7.1f}% "
                f"{fmt(st['geomean_ratio'], st['geomean_log10']):>8} "
                f"{fmt(st['p50'], st['p50_log10']):>8} "
                f"{fmt(st['p90'], st['p90_log10']):>8} "
                f"{fmt(st['p95'], st['p95_log10']):>8} "
                f"{fmt(st['p99'], st['p99_log10']):>8} "
                f"{fmt(st['max'], st['max_log10']):>10}"
            )


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument(
        "--out-json",
        type=Path,
        default=DATA_DIR / "heuristic-suboptimality.json",
    )
    ap.add_argument(
        "--out-fig",
        type=Path,
        default=DATA_DIR / "figures/fig_suboptimality.pdf",
    )
    ap.add_argument("--no-plot", action="store_true")
    ap.add_argument("--self-test-only", action="store_true")
    args = ap.parse_args()

    if args.self_test_only:
        rep = run_self_tests()
        print("Self-tests PASSED:", json.dumps(rep, indent=2))
        return

    summary, group_entries = evaluate_all()
    args.out_json.parent.mkdir(parents=True, exist_ok=True)
    args.out_json.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"\nSaved summary JSON to {args.out_json}")
    print_console_summary(summary)

    if not args.no_plot:
        width_one = json.loads((DATA_DIR / "width1-job113.json").read_text(encoding="utf-8"))
        render_figure(summary, group_entries, width_one["summary"]["all_frozen"], args.out_fig)


if __name__ == "__main__":
    main()
