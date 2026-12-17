"""Independent exact subset oracle and falsifiers for matching excess."""

import unittest
from fractions import Fraction
from itertools import combinations
from math import prod
from random import Random

from strong_matching import bounds
from strong_tree import Tree
from validate_native import adjacency, connected


class TestMatchingExcess(unittest.TestCase):
    def test_uniform_path_residual_strictly_exceeds_d3(self):
        edges = [(v, v + 1) for v in range(5)]
        result = bounds(_tree(edges, (2,) * 6, (1,) * 5, 0), 63, split_local=True)
        self.assertEqual(result.d, (0, 4, 8, 12))
        self.assertEqual(result.by_root, {0: None, 1: 16, 2: None, 3: 16, 4: None})
        self.assertEqual(result.split_by_root, result.by_root)
        self.assertEqual(result.residual, 16)

    def test_random_trees_against_three_cherry_oracle(self):
        rng = Random(20261210)
        pool = (Fraction(1, 200), Fraction(2, 3), 1, 3, 10, 10**17)
        for i in range(512):
            n = rng.randrange(6, 10)
            order = rng.sample(range(n), n)
            edges = [(order[v], order[rng.randrange(v)]) for v in range(1, n)]
            weights = pool + (0,) if i % 4 == 0 else pool
            base = [rng.choice(weights) for _ in range(n)]
            factor = [rng.choice(weights) for _ in edges]
            for floor in (0, Fraction(7, 5)):
                with self.subTest(i=i, floor=floor):
                    self.check_oracle(edges, base, factor, floor)

    def test_extreme_tree_shapes_and_numeric_scales(self):
        shapes = (
            [(v, v + 1) for v in range(8)],
            [(0, v) for v in range(1, 9)],
            [(0, 1), (0, 2), (2, 3), (0, 4), (0, 5), (5, 6), (0, 7), (0, 8)],
            [((v - 1) // 2, v) for v in range(1, 9)],
        )
        for i, edges in enumerate(shapes):
            for floor in (0, Fraction(1, 97), 10**180):
                with self.subTest(i=i, floor=floor):
                    base = [Fraction(10) ** ((v - 4) * 70) for v in range(9)]
                    factor = [Fraction(11) ** ((e - 4) * 61) for e in range(8)]
                    self.check_oracle(edges, base, factor, floor)

    def check_oracle(self, edges, base, factor, floor):
        tree = _tree(edges, base, factor, floor)
        result = bounds(tree, tree.full, split_local=True)
        adj = adjacency(len(base), edges)
        pairs = [(1 << a) | (1 << b) for a, b in edges]
        cards = {
            s: max(
                floor,
                prod(b for v, b in enumerate(base) if s >> v & 1)
                * prod(f for e, f in zip(pairs, factor) if s & e == e),
            )
            for s in range(1, tree.full + 1)
            if connected(s, adj)
        }
        oracle = exact_subset_dp(cards, 3)
        matchings = [list(_matchings(pairs, j)) for j in range(4)]
        d = tuple(
            min((sum(cards[e] for e in m) for m in choices), default=None)
            for choices in matchings
        )
        self.assertEqual(result.d, d)
        by_root, split_by_root = {}, {}
        for left, right in _splits(tree.full, cards):
            r = next(i for i, e in enumerate(pairs) if left & e and right & e)
            other_edges = [e for i, e in enumerate(pairs) if i != r]
            local_matchings = [
                m
                for m in matchings[3]
                if pairs[r] not in m
                and (left & (left - 1) == 0 or any(left & e == e for e in m))
                and (right & (right - 1) == 0 or any(right & e == e for e in m))
            ]
            by_root[r] = _excess(cards, other_edges, local_matchings, [tree.full])
            split_by_root[r] = _excess(
                cards, other_edges, local_matchings, [left, right]
            )
            optimum = min(
                (
                    a + b
                    for i, a in oracle[left].items()
                    for j, b in oracle[right].items()
                    if i + j >= 3
                ),
                default=None,
            )
            if optimum is None:
                self.assertIsNone(split_by_root[r])
            else:
                self.assertLessEqual(result.d[3], by_root[r])
                self.assertLessEqual(by_root[r], split_by_root[r])
                self.assertLessEqual(split_by_root[r], optimum)
        self.assertEqual(result.by_root, by_root)
        self.assertEqual(result.split_by_root, split_by_root)


def exact_subset_dp(cards, cherry_cap=0):
    """Exhaustive connected binary splits, with an optionally saturated cherry count."""
    dp = {}
    for parent, charge in sorted(cards.items()):
        if parent & (parent - 1) == 0:
            dp[parent] = {0: Fraction(0)}
            continue
        values = {}
        adds_cherry = int(bin(parent).count("1") == 2)
        for left, right in _splits(parent, cards):
            for i, a in dp[left].items():
                for j, b in dp[right].items():
                    count = min(cherry_cap, i + j + adds_cherry)
                    value = charge + a + b
                    if count not in values or value < values[count]:
                        values[count] = value
        dp[parent] = values
    return dp


def _splits(parent, cards):
    left = (parent - 1) & parent
    while left:
        right = parent ^ left
        if left < right and left in cards and right in cards:
            yield left, right
        left = (left - 1) & parent


def _matchings(pairs, j):
    for chosen in combinations(pairs, j):
        if all(not e & f for e, f in combinations(chosen, 2)):
            yield chosen


def _excess(cards, edges, matchings, supports):
    if not matchings:
        return None
    minima = {
        e: min(
            c
            for s, c in cards.items()
            if s & e == e and any(s & u == s for u in supports)
        )
        for e in edges
    }
    return sum(minima.values()) + min(
        sum(cards[e] - minima[e] for e in m) for m in matchings
    )


def _tree(edges, base, factor, floor):
    return Tree(
        {
            "edges": edges,
            "base_cards": list(map(str, base)),
            "edge_selectivities": list(map(str, factor)),
            "card_floor": str(floor),
        }
    )
