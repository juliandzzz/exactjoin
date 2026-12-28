"""Exact rational oracles for the cut-centered suffix relaxation."""

from __future__ import annotations

import unittest
from fractions import Fraction
from random import Random

from strong_suffix import _directed_trims, bounds
from strong_tree import Tree


class SuffixTests(unittest.TestCase):
    def test_exact_oracle_520_random_and_extreme_trees_for_each_floor(self):
        rng = Random(29901)
        for trial in range(520):
            n = 2 + trial % 8
            shape = trial % 4
            edges = tuple((self.parent(rng, v, shape), v) for v in range(1, n))
            profile = (
                tuple(Fraction(v, 7) for v in range(1, 21)),
                (Fraction(0), Fraction(1, 10**55), Fraction(1), Fraction(10**65)),
                (Fraction(1, 11), Fraction(2, 3), Fraction(1), Fraction(3)),
            )[trial % 3]
            bases = tuple(rng.choice(profile) for _ in range(n))
            factors = tuple(rng.choice(profile) for _ in edges)
            floor = (Fraction(1), Fraction(10**34), Fraction(1, 29))[trial % 3]
            caps = (0, 1, 2, 4, 8, n + 2)
            for clamp in (Fraction(0), floor):
                with self.subTest(trial=trial, size=n, floor=clamp):
                    tree = self.tree(bases, edges, factors, clamp)
                    masks = [tree.full]
                    if trial < 12:
                        masks.extend(
                            mask
                            for mask in range(1, tree.full)
                            if self.connected(tree, mask)
                        )
                    for mask in masks:
                        self.check_oracle(tree, mask, caps)

    def test_directed_trim_profiles_are_exact_with_zeros_and_a_floor(self):
        tree = self.tree(
            (7, 2, 1, 4, 1, 3, 5),
            ((0, 1), (0, 2), (1, 3), (3, 4), (4, 5), (1, 6)),
            tuple(Fraction(x, 11) for x in (4, 0, 11, 12, 3, 7)),
            Fraction(1, 9),
        )
        for cap in (0, 1, 3, 8):
            messages = _directed_trims(tree, tree.full, cap)
            for left, right, edge in tree.cuts(tree.full):
                u, v = tree.edges[edge]
                for side, root, excluded in ((left, u, v), (right, v, u)):
                    size = bin(side).count("1")
                    actual = messages[root, excluded]
                    self.assertEqual(actual.size, size)
                    expected = tuple(
                        min(
                            tree.raw(mask)
                            for mask in range(1, side + 1)
                            if mask & side == mask
                            and mask & (1 << root)
                            and bin(mask).count("1") == size - i
                            and self.connected(tree, mask)
                        )
                        for i in range(min(cap + 1, size))
                    )
                    self.assertEqual(actual.raw, expected)

    def test_star_cherry_can_stop_only_after_enough_singleton_peels(self):
        tree = self.tree((1,) * 5, tuple((0, v) for v in range(1, 5)), (2,) * 4)
        self.assertEqual(
            bounds(tree, tree.full, caps=(0, 1, 2, 3, 10)),
            {
                "suffix_one_cut": 24,
                "suffix_k0": 24,
                "suffix_k1": 24,
                "suffix_k2": 28,
                "suffix_k3": 30,
                "suffix_k10": 30,
            },
        )

    def test_balanced_root_can_stop_before_the_cap(self):
        tree = self.tree((2,) * 4, ((0, 1), (1, 2), (2, 3)), (1,) * 3)
        self.assertEqual(set(bounds(tree, tree.full).values()), {24})

    def check_oracle(self, tree: Tree, mask: int, caps: tuple[int, ...]):
        exact = tree.exact(mask)
        result = bounds(tree, mask, caps=caps)
        if bin(mask).count("1") == 1:
            one_cut = Fraction(0)
        else:
            one_cut = tree.card(mask) + min(
                sum(tree.card(side) for side in (a, b) if side & (side - 1))
                for a, b, _ in tree.cuts(mask)
            )
        self.assertEqual(result["suffix_one_cut"], one_cut)
        previous = one_cut
        for cap in sorted(caps):
            lower = result[f"suffix_k{cap}"]
            self.assertLessEqual(previous, lower)
            self.assertLessEqual(lower, exact)
            previous = lower
        self.assertEqual(result["suffix_k1"], one_cut)

    @staticmethod
    def tree(bases, edges, factors, floor=0):
        return Tree(
            {
                "base_cards": bases,
                "edges": edges,
                "edge_selectivities": factors,
                "card_floor": floor,
            }
        )

    @staticmethod
    def connected(tree: Tree, mask: int) -> bool:
        return sum(1 for _ in tree.cuts(mask)) == bin(mask).count("1") - 1

    @staticmethod
    def parent(rng: Random, vertex: int, shape: int) -> int:
        if shape == 0:
            return vertex - 1
        if shape == 1:
            return 0
        if shape == 2:
            return (vertex - 1) // 2
        return rng.randrange(vertex)


if __name__ == "__main__":
    unittest.main()
