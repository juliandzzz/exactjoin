"""Falsification against the independent arbitrary-table bushy DP."""

import unittest
from fractions import Fraction
from random import Random

from bench_suite_io import subset_cardinality
from strong_projection import bounds
from strong_tree import Tree
from test_strong_matching import exact_subset_dp
from validate_native import adjacency, connected


class TestProjection(unittest.TestCase):
    def test_strict_gain_on_uniform_expanding_path(self):
        edges = [(v, v + 1) for v in range(5)]
        tree = Tree(_case(edges, [2] * 6, [1] * 5, 0))
        self.assertEqual(
            bounds(tree, tree.full),
            {
                "projection_pair": 80,
                "projection_triples": 84,
                "projection_mass8": 88,
                "projection_gain8": 88,
            },
        )

    def test_singleton_and_pair_pay_only_actual_joins(self):
        single = Tree(_case([], [99], [], 1))
        pair = Tree(_case([(0, 1)], [3, 5], [0], 7))
        self.assertEqual(set(bounds(single, single.full).values()), {0})
        self.assertEqual(set(bounds(pair, pair.full).values()), {7})

    def test_against_random_tree_oracle_with_and_without_floor(self):
        rng = Random(174)
        bases = (0, Fraction(1, 4), 1, 2, 4, 33)
        factors = (0, Fraction(1, 8), Fraction(2, 3), 1, 9)
        for i in range(512):
            n = rng.randrange(3, 10)
            order = rng.sample(range(n), n)
            edges = [(order[v], order[rng.randrange(v)]) for v in range(1, n)]
            base_pool, factor_pool = (
                (bases, factors) if i % 4 == 0 else (bases[1:], factors[1:])
            )
            base = [rng.choice(base_pool) for _ in range(n)]
            factor = [rng.choice(factor_pool) for _ in edges]
            for floor in (0, Fraction(7, 5)):
                with self.subTest(i=i, floor=floor):
                    self.check_oracle(edges, base, factor, floor)
                    if i % 8 == 0:
                        tree = Tree(_case(edges, base, factor, floor))
                        sides = (
                            side for l, r, _ in tree.cuts(tree.full) for side in (l, r)
                        )
                        support = max(sides, key=lambda s: bin(s).count("1"))
                        self.check_oracle(edges, base, factor, floor, support)

    def test_extreme_tree_shapes_and_numeric_scales(self):
        shapes = (
            [(v, v + 1) for v in range(9)],
            [(0, v) for v in range(1, 10)],
            [(0, 1), (0, 2), (2, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9)],
            [((v - 1) // 2, v) for v in range(1, 10)],
        )
        for i, edges in enumerate(shapes):
            for floor in (0, Fraction(1, 97), 10**120):
                with self.subTest(i=i, floor=floor):
                    base = [Fraction(10) ** ((v - 5) * 70) for v in range(10)]
                    factor = [Fraction(11) ** ((e - 4) * 61) for e in range(9)]
                    self.check_oracle(edges, base, factor, floor)

    def check_oracle(self, edges, base, factor, floor, mask=None):
        tree = Tree(_case(edges, base, factor, floor))
        if mask is None:
            mask = tree.full
        vertices = [v for v in range(len(base)) if mask >> v & 1]
        index = {v: i for i, v in enumerate(vertices)}
        reindexed = [
            (index[u], index[v]) for u, v in edges if u in index and v in index
        ]
        sub_base = [base[v] for v in vertices]
        sub_factor = [
            f for (u, v), f in zip(edges, factor) if u in index and v in index
        ]
        adj = adjacency(len(vertices), reindexed)
        cards = {
            s: subset_cardinality(
                len(vertices),
                reindexed,
                sub_base,
                sub_factor,
                [v for v in range(len(vertices)) if s >> v & 1],
                floor,
            )
            for s in range(1, 1 << len(vertices))
            if connected(s, adj)
        }
        optimum = exact_subset_dp(cards)[max(cards)][0]
        result = bounds(tree, mask)
        pair_lb = _edge_baseline(reindexed, cards, optimum)
        self.assertEqual(result["projection_pair"], pair_lb)
        for key, bound in result.items():
            self.assertLessEqual(pair_lb, bound, key)
            self.assertLessEqual(bound, optimum, key)
        if len(vertices) <= 8:
            self.assertEqual(result["projection_mass8"], optimum)
            self.assertEqual(result["projection_gain8"], optimum)


def _case(edges, base, factors, floor):
    return {
        "name": "projection-falsifier",
        "n": len(base),
        "m": len(edges),
        "edges": edges,
        "base_cards": list(map(str, base)),
        "edge_selectivities": list(map(str, factors)),
        "card_floor": str(floor),
    }


def _edge_baseline(edges, cards, optimum):
    if len(edges) < 2:
        return optimum
    pair_masks = [(1 << u) | (1 << v) for u, v in edges]
    minima = {
        pair: min(c for s, c in cards.items() if s & pair == pair)
        for pair in pair_masks
    }
    return cards[max(cards)] + min(
        cards[cherry]
        + sum(c for pair, c in minima.items() if pair not in (root, cherry))
        for root in pair_masks
        for cherry in pair_masks
        if root != cherry
    )
