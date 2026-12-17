"""Exact regional allocation certificates against closed forms and a bushy oracle."""

from __future__ import annotations

import unittest
from fractions import Fraction
from random import Random

from strong_dual import _tiny_regions, allocation_certificate, greedy_allocation
from strong_tree import Tree


class TestRegionalAllocation(unittest.TestCase):
    def test_overlapping_regions_have_a_fractional_ceiling(self):
        tree = _tree([(0, 1), (0, 2), (0, 3)], [2] * 4, [1] * 3)
        c = allocation_certificate(tree, tree.full)
        self.assertEqual((c.edge_lambda, c.lower, c.ceiling_upper), (12, 18, 18))
        self.assertEqual((c.edge_lambda_root_cherry, c.root_cherry_lower), (24, 26))
        self.assertEqual(tuple(t for _, _, t in c.packages), (2, 2, 2))
        self.assertEqual(tree.exact(tree.full), 28)

    def test_greedy_visits_the_denser_asymmetric_window_first(self):
        tree = _tree([(0, 1), (1, 2), (2, 3)], [1] * 4, [2, 2, 5])
        self.assertEqual(greedy_allocation(tree, tree.full), Fraction(59, 4))

    def test_greedy_can_leave_a_gap_to_the_certified_ceiling(self):
        tree = _tree([(0, 1), (0, 2), (0, 3)], [2] * 4, [1] * 3)
        c = allocation_certificate(tree, tree.full)
        self.assertEqual(greedy_allocation(tree, tree.full), 16)
        self.assertEqual(c.ceiling_upper, 18)

    def test_cutoff_produces_two_valid_distinct_endpoints(self):
        tree = _tree([(0, 1), (0, 2), (0, 3)], [2] * 4, [1] * 3)
        stopped = allocation_certificate(tree, tree.full, pivot_limit=0)
        self.assertEqual(stopped.lower, 12)
        self.assertLessEqual(18, stopped.ceiling_upper)

    def test_one_window_prices_both_contracting_joins(self):
        tree = _tree([(0, 1), (1, 2)], [1] * 3, [Fraction(1, 2)] * 2)
        c = allocation_certificate(tree, tree.full)
        self.assertEqual(
            (c.edge_lambda, c.lower, c.ceiling_upper),
            (Fraction(1, 2), Fraction(3, 4), Fraction(3, 4)),
        )

    def test_one_window_without_a_tradeoff(self):
        tree = _tree([(0, 1), (1, 2)], [1] * 3, [2, Fraction(1, 2)])
        c = allocation_certificate(tree, tree.full)
        self.assertEqual(
            (c.edge_lambda, c.lower, c.ceiling_upper), (Fraction(3, 2),) * 3
        )

    def test_outside_contraction_is_available_only_at_an_included_boundary(self):
        tree = _tree([(0, 1), (1, 2), (2, 3)], [1] * 4, [2, 3, Fraction(1, 4)])
        _, windows = _tiny_regions(tree, tree.full)
        left_window = next(w for w in windows if (w.e, w.f) == (0, 1))
        self.assertEqual(
            (left_window.a, left_window.b, left_window.c),
            (2, Fraction(3, 4), Fraction(3, 2)),
        )

    def test_singleton_and_pair_use_no_phantom_charges(self):
        tree = _tree([(0, 1)], [3, 5], [0], 7)
        self.assertEqual(allocation_certificate(tree, 1).lower, 0)
        c = allocation_certificate(tree, tree.full)
        self.assertEqual((c.edge_lambda, c.lower, c.ceiling_upper), (7, 7, 7))
        self.assertEqual((c.edge_lambda_root_cherry, c.root_cherry_lower), (7, 7))

    def test_small_trees_and_proper_supports_against_exact_join_dp(self):
        rng = Random(53)
        bases = (0, Fraction(1, 1000), Fraction(1, 4), 1, 2, 7, 1000)
        factors = (0, Fraction(1, 1000), Fraction(2, 3), 1, 5, 1000)
        for i in range(512):
            n = rng.randrange(3, 9)
            edges = [(rng.randrange(v), v) for v in range(1, n)]
            pos = int(i % 4 != 0)
            base = rng.choices(bases[pos:], k=n)
            factor = rng.choices(factors[pos:], k=n - 1)
            for floor in (0, Fraction(7, 5)):
                tree = _tree(edges, base, factor, floor)
                left, right, _ = rng.choice(list(tree.cuts(tree.full)))
                for mask in (
                    tree.full,
                    max(left, right, key=lambda x: bin(x).count("1")),
                ):
                    with self.subTest(i=i, mask=mask, floor=floor):
                        c = allocation_certificate(tree, mask)
                        self.assertLessEqual(c.edge_lambda, c.lower)
                        self.assertEqual(c.lower, c.ceiling_upper)
                        greedy = greedy_allocation(tree, mask)
                        self.assertLessEqual(c.edge_lambda, greedy)
                        self.assertLessEqual(greedy, c.lower)
                        exact = tree.exact(mask)
                        self.assertLessEqual(
                            c.edge_lambda_root_cherry, c.root_cherry_lower
                        )
                        self.assertLessEqual(c.lower, c.root_cherry_lower)
                        self.assertLessEqual(c.root_cherry_lower, exact)


def _tree(edges, bases, factors, floor=0):
    return Tree(
        {
            "edges": edges,
            "base_cards": bases,
            "edge_selectivities": factors,
            "card_floor": floor,
        }
    )
