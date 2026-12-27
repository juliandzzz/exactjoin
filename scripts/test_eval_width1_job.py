"""Small exact witnesses independent of the external JOB SQL checkout."""

import unittest
from fractions import Fraction
from math import prod
from pathlib import Path

import eval_width1_job as oracle


class WidthOneTests(unittest.TestCase):
    def test_path_gap_grows_without_bound(self):
        edges = [(0, 1), (1, 2), (2, 3)]
        classes = [(1 << i) | (1 << j) for i, j in edges]
        self.assertFalse(oracle.width_one(0b0110, classes))
        for scale in (2, 100, 10**30):
            with self.subTest(scale=scale):
                bases = [1, scale, scale, 1]
                factors = [1, Fraction(1, scale**2), 1]
                cards = {}
                for mask in oracle.connected_supports(4, set(edges)):
                    card = prod(b for i, b in enumerate(bases) if mask & (1 << i))
                    card *= prod(f for pair, f in zip(classes, factors) if mask & pair == pair)
                    self.assertEqual(card.denominator, 1)
                    cards[mask] = card.numerator
                self.assertEqual(oracle.optimal_costs(4, cards, classes), (3, scale + 2))

    def test_star_center_covers_every_nontrivial_interface(self):
        classes = [0b0011, 0b0101, 0b1001]
        cards = {1: 9, 2: 5, 4: 6, 8: 7, 3: 4, 5: 1, 9: 2, 7: 3, 11: 4, 13: 5, 15: 1}
        self.assertTrue(all(oracle.width_one(s, classes) for s in cards))
        self.assertEqual(oracle.optimal_costs(4, cards, classes), (5, 5))

    def test_same_triangle_different_interfaces(self):
        aliases = {"a": 0, "b": 1, "c": 2}
        sql = "a.x = b.x AND b.x = c.x AND a.x = c.x"
        edges, laminar = oracle.equalities(sql, aliases)
        same, crossing = oracle.equalities(sql + " AND a.a = c.a AND b.b = c.b", aliases)
        self.assertEqual(edges, same)
        self.assertEqual(laminar, [0b111])
        self.assertCountEqual(crossing, [0b111, 0b101, 0b110])
        self.assertTrue(oracle.gyo(3, crossing))
        self.assertFalse(oracle.width_one(0b011, crossing))
        cards = {1: 3, 2: 5, 4: 6, 3: 1, 5: 7, 6: 9, 7: 2}
        self.assertEqual(oracle.optimal_costs(3, cards, laminar), (3, 3))
        self.assertEqual(oracle.optimal_costs(3, cards, crossing), (3, 9))

    def test_gyo_tree_and_cycle(self):
        path = [0b0011, 0b0110, 0b1100]
        self.assertTrue(oracle.gyo(4, path))
        self.assertFalse(oracle.gyo(4, path + [0b1001]))

    def test_transitive_equality_does_not_add_frozen_edges(self):
        edges, classes = oracle.equalities("a.x=b.x AND b.x=c.x", {"a": 0, "b": 1, "c": 2})
        self.assertEqual(edges, {(0, 1), (1, 2)})
        self.assertEqual(classes, [0b111])
        self.assertNotIn(0b101, oracle.connected_supports(3, edges))

    def test_digest_check_rejects_modified_sql(self):
        with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
            oracle.verified_bytes(Path(__file__), "0" * 64)

    def test_zero_ties_and_strict_threshold(self):
        summary = oracle.summarize([
            oracle.Result("zero", True, 0, 0, 1),
            oracle.Result("epsilon", True, 10000, 10001, 1),
            oracle.Result("loss", True, 1, 4, 2),
        ])
        self.assertEqual(summary["exact_matches"], 1)
        self.assertEqual(summary["strict_losses"], 2)
        joins = summary["join_only"]
        self.assertEqual(joins["zero_ties"], ["zero"])
        self.assertEqual(joins["ratio_count"], 2)
        self.assertEqual(joins["suboptimal_gt_1_0001"], 1)
        self.assertAlmostEqual(joins["suboptimal_pct"], 100 / 3)
        self.assertAlmostEqual(joins["gmean"], (4 * 1.0001) ** 0.5)
        self.assertEqual(summary["leaf_inclusive"]["ratio_count"], 3)
        self.assertEqual(summary["leaf_inclusive"]["max"], 2)


if __name__ == "__main__":
    unittest.main()
