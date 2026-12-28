import unittest
from fractions import Fraction

from theory_parameters import core_metrics, measure_suites, protected_core


class TheoryParametersTest(unittest.TestCase):
    def test_strict_budget_and_disjoint_cherries(self):
        adj = [0b0010, 0b0101, 0b1010, 0b0100]
        cherries = [(0b0011, Fraction(2)), (0b0110, Fraction(5)), (0b1100, Fraction(3))]
        equality = core_metrics(adj, True, cherries, 15, Fraction(5), None)
        self.assertEqual(equality["cheap_edges"], 2)
        self.assertEqual(equality["cheap_matching"], 2)
        self.assertEqual(equality["protected_core"], 4)
        self.assertTrue(equality["d2_no_strict_bushy"])
        above = core_metrics(adj, True, cherries, 15, Fraction(51, 10), None)
        self.assertEqual(above["cheap_edges"], 3)
        self.assertFalse(above["d2_no_strict_bushy"])

    def test_protected_cyclic_core_is_not_a_steiner_hull(self):
        adj = [0b00110, 0b00101, 0b01011, 0b10100, 0b01000]
        self.assertEqual(protected_core(adj, 31, 0), 0b00111)
        self.assertEqual(protected_core(adj, 31, 0b01000), 0b01111)

    def test_native_path_cost_and_residual_root_budget(self):
        path = {
            "name": "expanding-path",
            "n": 4,
            "m": 3,
            "edges": [[0, 1], [1, 2], [2, 3]],
            "base_cards": ["1", "2", "3", "4"],
            "edge_selectivities": ["1", "1", "1"],
        }
        row = measure_suites({"test": [path]})["test"][0]
        self.assertEqual(row["budget_source"], "path-optimum")
        self.assertEqual(row["upper"], "32")
        self.assertEqual(row["root_cardinality"], "24")
        self.assertEqual(row["raw"]["budget"], "8")
        self.assertEqual(row["raw"]["cheap_edges"], 2)
        self.assertEqual(row["raw"]["active_core"], 3)
        self.assertEqual(row["raw"]["contracting_edges"], 0)
        self.assertEqual(row["raw"]["prefix_box_states"], 2)
        residual = row["residual"]
        self.assertEqual(residual["support"], "0x6")
        self.assertEqual(residual["peeled_lambda_sum"], "14")
        self.assertEqual(residual["cap"], "14")
        self.assertEqual(residual["root_cardinality"], "6")
        self.assertEqual(residual["budget"], "8")
        self.assertEqual(residual["prefix_box_states"], 1)


if __name__ == "__main__":
    unittest.main()
