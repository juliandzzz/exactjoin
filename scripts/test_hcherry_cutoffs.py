"""Exact floor-free source oracles and falsifiers for global optional rank prefixes.

Run ``census()`` separately from the unit tests for the seeded 512-tree comparison.
"""

from __future__ import annotations

from collections import Counter
from collections.abc import Iterator
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product
from math import factorial, prod
from random import Random
from typing import Union
import unittest

from hcherry_census import Distribution, Side, Tree, census as structural_census, side
from test_theory_tree import tree_plans


Plan = Union[int, tuple["Plan", "Plan"]]
Cherries = tuple[int, ...]
Edge = tuple[int, int, Fraction]


@dataclass(frozen=True)
class Witness:
    cost: Fraction
    plan: Plan


@dataclass(frozen=True)
class CountedOptimum:
    witness: Witness
    legal_plans: int
    optimal_plans: int


@dataclass(frozen=True)
class Block:
    vertices: tuple[int, ...]
    size: Fraction
    cost: Fraction

    @property
    def rank(self) -> Fraction:
        return (self.size - 1) / self.cost

    def then(self, other: "Block") -> "Block":
        return Block(self.vertices + other.vertices, self.size * other.size,
                     self.cost + self.size * other.cost)


class Source:
    """Connected tree with positive cardinality factors; no floor or rounding."""

    def __init__(self, bases: tuple[int, ...], edges: tuple[Edge, ...]):
        self.bases = bases
        self.full = (1 << len(bases)) - 1
        self.edges = edges
        self.adj: list[list[tuple[int, Fraction]]] = [[] for _ in bases]
        for u, v, f in edges:
            self.adj[u].append((v, f))
            self.adj[v].append((u, f))
        self.splits = tuple((1 << u | 1 << v, self._component(u, v))
                            for u, v, _ in edges)
        self.cards: dict[int, Fraction] = {}

    def card(self, mask: int) -> Fraction:
        if mask not in self.cards:
            vertex_product = prod(self.bases[v] for v in vertices(mask))
            self.cards[mask] = vertex_product * prod(
                (f for (e, _), (_, _, f) in zip(self.splits, self.edges)
                 if e & mask == e), start=Fraction(1),
            )
        return self.cards[mask]

    def cuts(self, mask: int) -> Iterator[tuple[int, int, int]]:
        for edge, side in self.splits:
            if edge & mask == edge:
                left = mask & side
                yield edge, left, mask ^ left

    def hull(self, required: int) -> int:
        hull = required
        for edge, side in self.splits:
            if side & required and required & ~side:
                hull |= edge
        return hull

    def normalize(self, mask: int, roots: int) -> tuple[Block, ...]:
        """Contract the least-rank remaining block into its real predecessor, or emit."""
        parent: dict[int, int] = {}
        blocks: dict[int, Block] = {}
        seen, todo = roots, list(vertices(roots))
        for p in todo:
            for v, f in self.adj[p]:
                bit = 1 << v
                if mask & ~seen & bit:
                    seen |= bit
                    todo.append(v)
                    parent[v] = p
                    q = self.bases[v] * f
                    blocks[v] = Block((v,), q, q)
        result = []
        while blocks:
            ranks = {v: (block.rank, v) for v, block in blocks.items()}
            v = min(ranks, key=ranks.__getitem__)
            p, block = parent[v], blocks.pop(v)
            if p not in blocks:
                result.append(block)
                continue
            blocks[p] = blocks[p].then(block)
            for child in blocks:
                if parent[child] == v:
                    parent[child] = p
        return tuple(result)

    def append(self, witness: Witness, support: int, blocks: tuple[Block, ...]) -> Witness:
        cost, plan = witness.cost, witness.plan
        size = self.card(support)
        for block in blocks:
            cost += size * block.cost
            size *= block.size
            for v in block.vertices:
                plan = (plan, v)
        return Witness(cost, plan)

    def _component(self, start: int, blocked: int) -> int:
        seen, todo = 1 << blocked | 1 << start, [start]
        for u in todo:
            for v, _ in self.adj[u]:
                if not seen & (1 << v):
                    seen |= 1 << v
                    todo.append(v)
        return seen ^ (1 << blocked)


class ExactDP:
    """All connected binary splits, with costs and counts by exact cherry matching."""

    def __init__(self, source: Source):
        self.source = source
        self.memo: dict[int, dict[Cherries, CountedOptimum]] = {}

    def profile(self, mask: int) -> dict[Cherries, CountedOptimum]:
        if mask not in self.memo:
            self.memo[mask] = self._solve(mask)
        return self.memo[mask]

    def _solve(self, mask: int) -> dict[Cherries, CountedOptimum]:
        if popcount(mask) == 1:
            return {(): CountedOptimum(Witness(Fraction(0), mask.bit_length() - 1), 1, 1)}
        result: dict[Cherries, CountedOptimum] = {}
        for _, left, right in self.source.cuts(mask):
            for (lc, a), (rc, b) in product(self.profile(left).items(),
                                             self.profile(right).items()):
                matching = (mask,) if popcount(mask) == 2 else tuple(sorted(lc + rc))
                witness = Witness(a.witness.cost + b.witness.cost + self.source.card(mask),
                                  (a.witness.plan, b.witness.plan))
                legal, optimal = a.legal_plans * b.legal_plans, a.optimal_plans * b.optimal_plans
                if matching in result:
                    old = result[matching]
                    legal += old.legal_plans
                    if old.witness.cost < witness.cost:
                        witness, optimal = old.witness, old.optimal_plans
                    elif old.witness.cost == witness.cost:
                        optimal += old.optimal_plans
                result[matching] = CountedOptimum(witness, legal, optimal)
        return result


@dataclass(frozen=True)
class Junction:
    edge: int
    left_prefix: int
    right_prefix: int
    witness: Witness


class CutoffSearch:
    """At each junction choose global optional block prefixes of its two sides."""

    def __init__(self, source: Source):
        self.source = source
        self.memo: dict[tuple[int, Cherries], Witness] = {}

    def best(self, mask: int, matching: Cherries) -> Witness:
        key = (mask, matching)
        if key not in self.memo:
            if len(matching) == 1:
                (cherry,) = matching
                a, b = vertices(cherry)
                starter = Witness(self.source.card(cherry), (a, b))
                self.memo[key] = self.source.append(starter, cherry,
                                                    self.source.normalize(mask, cherry))
            else:
                self.memo[key] = min((c.witness for c in self.junctions(mask, matching)),
                                     key=lambda witness: witness.cost)
        return self.memo[key]

    def junctions(self, mask: int, matching: Cherries) -> Iterator[Junction]:
        for edge, left, right in self.source.cuts(mask):
            lc = tuple(c for c in matching if c & left == c)
            rc = tuple(c for c in matching if c & right == c)
            if not lc or not rc or len(lc) + len(rc) != len(matching):
                continue
            for (lmask, lp, ls), (rmask, rp, rs) in product(
                self._prefixes(left, edge & left, lc), self._prefixes(right, edge & right, rc),
            ):
                a, b = self.best(lmask, lc), self.best(rmask, rc)
                support = lmask | rmask
                merge = Witness(a.cost + b.cost + self.source.card(support), (a.plan, b.plan))
                tail = tuple(sorted(ls + rs, key=lambda block: block.rank))
                yield Junction(edge, lp, rp, self.source.append(merge, support, tail))

    def _prefixes(self, side: int, end: int, matching: Cherries
                  ) -> Iterator[tuple[int, int, tuple[Block, ...]]]:
        required = self.source.hull(end | sum(matching))
        blocks = self.source.normalize(side, required)
        support = required
        for count in range(len(blocks) + 1):
            yield support, count, blocks[count:]
            if count < len(blocks):
                support |= sum(1 << v for v in blocks[count].vertices)


def popcount(mask: int) -> int:
    return bin(mask).count("1")


def vertices(mask: int) -> Iterator[int]:
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def gate_instance(*, third_cherry: bool = False) -> Source:
    # a–b–c–d–e = 0..4, y@b = 5, x@c = 6, optional g@d–h = 7,8.
    bases = (1, 1_000, 10_000, 1_000, 1, 1, 1)
    edges = ((0, 1, Fraction(1, 1_000)), (1, 2, Fraction(1, 1_000)),
             (2, 3, Fraction(1, 100)), (3, 4, Fraction(1, 1_000)),
             (1, 5, Fraction(1, 2)), (2, 6, Fraction(1, 4)))
    if third_cherry:
        bases += (1_000, 1)
        edges += ((3, 7, Fraction(1)), (7, 8, Fraction(1, 1_000)))
    return Source(bases, edges)


def brute_profile(source: Source) -> dict[Cherries, tuple[Fraction, int, int]]:
    edges = [(u, v) for u, v, _ in source.edges]
    grouped: dict[Cherries, list[Fraction]] = {}
    for plan in tree_plans(len(source.bases), edges):
        matching = tuple(sorted(mask for mask in plan if popcount(mask) == 2))
        grouped.setdefault(matching, []).append(sum(map(source.card, plan), Fraction(0)))
    return {matching: (min(costs), len(costs), costs.count(min(costs)))
            for matching, costs in grouped.items()}


def verify_witness(source: Source, plan: Plan) -> tuple[int, Cherries, Fraction]:
    if isinstance(plan, int):
        return 1 << plan, (), Fraction(0)
    (left, lc, a), (right, rc, b) = (verify_witness(source, p) for p in plan)
    assert left & right == 0
    mask = left | right
    assert any({left, right} == {l, r} for _, l, r in source.cuts(mask))
    matching = (mask,) if popcount(mask) == 2 else tuple(sorted(lc + rc))
    return mask, matching, a + b + source.card(mask)


def extreme_sources() -> Iterator[Source]:
    """512 distinct increasing labeled topologies, half using planted matchings if possible."""
    rng = Random(20261210)
    for n in range(7, 11):
        for i, index in enumerate(rng.sample(range(factorial(n - 1)), 128)):
            edges = []
            for v in range(1, n):
                index, parent = divmod(index, v)
                edges.append((parent, v))
            masks = [1 << u | 1 << v for u, v in edges]
            triples = [] if i < 64 else [
                (a, b, c) for a, b, c in combinations(masks, 3)
                if not (a & b or a & c or b & c)
            ]
            if not triples:
                bases = tuple(1 << rng.choice((0, 1, 4, 8, 16, 24)) for _ in range(n))
                factors = [Fraction(1, 1 << rng.choice((0, 1, 4, 8, 16, 24)))
                           for _ in edges]
            else:
                chosen = rng.choice(triples)
                marked = sum(chosen)
                scale = 1 << 50
                bases = (scale,) * n
                factors = [
                    Fraction(rng.choice((1, 2, 4)), scale ** 2) if e in chosen
                    else Fraction(1, rng.choice((1, 2, 4))) if e & marked == e
                    else rng.choice((Fraction(1, 4), Fraction(1, 2), Fraction(2), Fraction(4)))
                    / scale for e in masks
                ]
            yield Source(bases, tuple((u, v, f) for (u, v), f in zip(edges, factors)))


def census() -> Counter[tuple[int, str]]:
    """Compare source OPT with the recursive cutoff grammar for at most three cherries."""
    counts: Counter[tuple[int, str]] = Counter()
    for source in extreme_sources():
        profile = ExactDP(source).profile(source.full)
        opt = min(row.witness.cost for row in profile.values())
        h = min(len(m) for m, row in profile.items() if row.witness.cost == opt)
        cutoff = CutoffSearch(source)
        candidate = min((cutoff.best(source.full, m) for m in profile if len(m) <= 3),
                        key=lambda candidate: candidate.cost)
        support, matching, cost = verify_witness(source, candidate.plan)
        assert support == source.full and len(matching) <= 3 and cost == candidate.cost >= opt
        counts[h, "equal" if cost == opt else "miss"] += 1
    return counts


class TestGlobalRankCutoffs(unittest.TestCase):
    def test_two_cherry_gate_reverses_cutoff(self):
        source = gate_instance()
        profile = self.assert_exact_profile(source, (158, 112, 10))
        search = CutoffSearch(source)
        optimum = profile[3, 24]
        self.assertEqual(optimum.witness.cost, Fraction(121, 16))
        self.assertEqual(optimum.optimal_plans, 1)
        self.assertEqual(optimum.witness.plan, (((((0, 1), 5), 2), (3, 4)), 6))
        self.assertEqual(min(row.witness.cost for row in profile.values()), optimum.witness.cost)
        self.assertEqual(self.cheap_edges(source, Fraction(8)), (3, 24))

        cuts = {}
        for j in search.junctions(source.full, (3, 24)):
            self.assertEqual(verify_witness(source, j.witness.plan),
                             (source.full, (3, 24), j.witness.cost))
            cuts[j.edge, j.left_prefix, j.right_prefix] = j.witness.cost
        self.assertEqual(cuts, {
            (6, 0, 0): Fraction(8171, 80), (6, 0, 1): Fraction(10163, 80),
            (6, 1, 0): Fraction(8205, 80), (6, 1, 1): Fraction(10201, 80),
            (12, 0, 0): Fraction(971, 80), (12, 1, 0): Fraction(1163, 80),
            (12, 2, 0): Fraction(701, 80),
        })
        self.assertEqual(self.best_cutoff(source, profile, 2), Fraction(701, 80))

    def test_three_cherry_graft_preserves_the_lower_gate(self):
        source = gate_instance(third_cherry=True)
        profile = self.assert_exact_profile(source, (2442, 2996, 624))
        optimum = profile[3, 24, 384]
        self.assertEqual(optimum.witness.cost, Fraction(343, 40))
        self.assertEqual(optimum.optimal_plans, 1)
        self.assertEqual(optimum.witness.plan, ((((((0, 1), 5), 2), (3, 4)), 6), (7, 8)))
        self.assertEqual(min(row.witness.cost for row in profile.values()), optimum.witness.cost)
        self.assertEqual(self.cheap_edges(source, Fraction(43, 5)), (3, 24, 384))
        self.assertEqual(self.best_cutoff(source, profile, 3), Fraction(391, 40))
        search = CutoffSearch(source)
        fixed_top = [j.witness.cost for j in search.junctions(source.full, (3, 24, 384))
                     if j.edge == 136]  # d–g
        self.assertEqual(min(fixed_top), Fraction(391, 40))

        # At this cap even the stronger fixed-skeleton reading must represent this lone plan.
        cheap_plans = [p for p in tree_plans(len(source.bases), [(u, v) for u, v, _ in source.edges])
                       if sum(map(source.card, p)) < Fraction(43, 5)]
        self.assertEqual(cheap_plans, [(511, 127, 63, 39, 35, 3, 24, 384)])

    def assert_exact_profile(self, source: Source, counts: tuple[int, ...]
                             ) -> dict[Cherries, CountedOptimum]:
        profile = ExactDP(source).profile(source.full)
        self.assertEqual(brute_profile(source), {m: (row.witness.cost, row.legal_plans,
                                                   row.optimal_plans) for m, row in profile.items()})
        self.assertEqual(tuple(sum(row.legal_plans for m, row in profile.items() if len(m) == h)
                               for h in range(1, len(counts) + 1)), counts)
        for matching, row in profile.items():
            self.assertEqual(verify_witness(source, row.witness.plan),
                             (source.full, matching, row.witness.cost))
        return profile

    @staticmethod
    def cheap_edges(source: Source, cap: Fraction) -> tuple[int, ...]:
        residual = cap - source.card(source.full)
        return tuple(sorted(e for e, _ in source.splits if source.card(e) < residual))

    def best_cutoff(self, source: Source, profile: dict[Cherries, CountedOptimum],
                    h: int) -> Fraction:
        search = CutoffSearch(source)
        costs = []
        for matching, row in profile.items():
            if len(matching) > h:
                continue
            candidate = search.best(source.full, matching)
            self.assertEqual(verify_witness(source, candidate.plan),
                             (source.full, matching, candidate.cost))
            self.assertGreaterEqual(candidate.cost, row.witness.cost)
            if len(matching) == 1:
                self.assertEqual(candidate.cost, row.witness.cost)
            costs.append(candidate.cost)
        return min(costs)


class TestCensus(unittest.TestCase):
    def test_strict_matching_census(self):
        source = gate_instance(third_cherry=True)
        tree = Tree({"name": "gate", "n": len(source.bases),
                     "edges": [(u, v) for u, v, _ in source.edges],
                     "base_cards": list(map(str, source.bases)),
                     "edge_selectivities": [str(f) for _, _, f in source.edges]})
        boundary = tree.root + 3
        below = structural_census(tree, boundary)
        above = structural_census(tree, boundary + Fraction(1, 100))
        self.assertEqual((below.cheap_edges, below.pairs, below.cuts), (3, 3, 6))
        self.assertEqual((below.triples, above.triples), (0, 1))

    def test_ideals_and_rank_prefixes_are_different_counts(self):
        tree = Tree({"name": "one anchor", "n": 4,
                     "edges": [(0, 1), (1, 2), (0, 3)],
                     "base_cards": ["1", "2", "1", "1"],
                     "edge_selectivities": ["1", "1/4", "1"]})
        local = side(tree.full, tree.groups(1))
        self.assertEqual((local.outside, local.vertex_box, local.ideals, local.prefix_box),
                         (3, 4, 6, 3))
        self.assertEqual(local.blocks_by_anchor, (2,))

    def test_side_policy_uses_vertex_prefix_box_not_ideal_count(self):
        records = Distribution()
        a = Side(6, 4, 5, 16, (4,))
        b = Side(6, 4, 9, 9, (1, 1))
        records.observe(a, b)
        self.assertEqual(records.metrics["ideal_count"], {16: 1})
        self.assertEqual(records.metrics["min_ideal_count_either_side"], {9: 1})
        self.assertEqual(records.metrics["prefix_box"], {5: 1})
