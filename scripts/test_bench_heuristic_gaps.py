"""Boundary cases for pairing seed witnesses with exact reference results."""

import unittest
from fractions import Fraction

from bench_heuristic_gaps import geometric_mean, plan_supports, select_exact


class HeuristicGapTest(unittest.TestCase):
    def test_exact_status_and_replacement(self):
        case = {"name": "fixture", "n": 2}
        capped = {
            "status": "probe-limit",
            "n": 2,
            "value": None,
            "plan": None,
            "probes": 5,
        }
        exact = {
            **capped,
            "status": "optimal",
            "value": "2/3",
            "plan": [0, 1],
            "probes": 8,
        }
        self.assertEqual(
            select_exact(case, [{"fixture": capped}])["status"], "probe-limit"
        )
        self.assertEqual(
            select_exact(case, [{"fixture": capped}, {"fixture": exact}])["value"],
            "2/3",
        )

    def test_independent_plan_validation(self):
        case = {"name": "path", "n": 3, "edges": [[0, 1], [1, 2]]}
        self.assertEqual(plan_supports([[0, 1], 2], case), {3, 7})
        with self.assertRaisesRegex(ValueError, "Cartesian"):
            plan_supports([[0, 2], 1], case)
        with self.assertRaisesRegex(ValueError, "repeated"):
            plan_supports([[0, 1], 0], case)

    def test_geometric_mean_is_not_the_arithmetic_mean(self):
        self.assertEqual(Fraction(geometric_mean([Fraction(1), Fraction(4)])), 2)
