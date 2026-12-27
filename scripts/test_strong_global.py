"""Check a single whole-tree shape chart reused on all connected subproblems."""

import unittest
from fractions import Fraction
from random import Random

from strong_fixed import proper as fixed_proper
from strong_shape import _cut_proper, _Support
from strong_tree import Tree


class FrozenShapeTest(unittest.TestCase):
    def test_all_subproblems_of_512_extreme_random_trees(self):
        rng = Random(31)
        weights = [
            Fraction(0),
            Fraction(1, 1000),
            Fraction(1, 10),
            Fraction(2, 3),
            Fraction(1),
            Fraction(7, 5),
            Fraction(10),
            Fraction(1000),
        ]
        for i in range(512):
            n = 3 + i % 6
            case = {
                "edges": [[rng.randrange(v), v] for v in range(1, n)],
                "base_cards": rng.choices(weights, k=n),
                "edge_selectivities": rng.choices(weights, k=n - 1),
            }
            for clamp in (0, Fraction(7, 3)):
                tree = Tree(dict(case, card_floor=clamp))
                proper = _cut_proper(_Support(tree, tree.full).cut_child_costs())
                fixed = fixed_proper(tree)
                self.assertTrue(all(f <= q for f, q in zip(fixed, proper)))
                tree.exact(tree.full)
                for mask, opt in tree._exact.items():
                    self.assertLessEqual(
                        tree.card(mask) + proper[bin(mask).count("1")], opt
                    )
