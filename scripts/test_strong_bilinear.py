"""Independent exact subset and signed-corner checks for raw potentials."""

from __future__ import annotations

import unittest
from fractions import Fraction
from random import Random

from strong_bilinear import ALPHAS, _directed_ranges, _terms, bounds
from strong_tree import Tree


class BilinearTests(unittest.TestCase):
    def test_exact_oracle_520_random_and_extreme_trees_for_each_floor(self):
        rng = Random(49607)
        for trial in range(520):
            n = 2 + trial % 7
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
                        self.check_oracle(tree, mask)

    def test_raw_extrema_and_unfloored_corner_envelopes_match_enumeration(self):
        tree = self.tree(
            (7, 2, 1, 4, 1, 3, 5),
            ((0, 1), (0, 2), (1, 3), (3, 4), (4, 5), (1, 6)),
            tuple(Fraction(x, 11) for x in (4, 0, 11, 12, 3, 7)),
            Fraction(1, 9),
        )
        ranges = _directed_ranges(tree, tree.full)
        for left, right, edge in tree.cuts(tree.full):
            u, v = tree.edges[edge]
            samples = []
            for side, root, excluded in ((left, u, v), (right, v, u)):
                raw = [
                    (tree.raw(mask), bool(mask & (mask - 1)))
                    for mask in range(1, side + 1)
                    if mask & side == mask
                    and mask & (1 << root)
                    and self.connected(tree, mask)
                ]
                nonleaf = [value for value, paid in raw if paid]
                expected = [(tree.base[root], tree.base[root], False)]
                if nonleaf:
                    expected.append((min(nonleaf), max(nonleaf), True))
                actual = ranges[root, excluded]
                self.assertEqual([(a.low, a.high, a.paid) for a in actual], expected)
                samples.append(raw)

            factor = tree.factor[edge]
            variants = _terms(ranges[u, v], ranges[v, u], factor)
            for alpha in ALPHAS:
                expected = min(
                    (1 - alpha) * factor * a * b
                    + alpha * ((a if pa else 0) + (b if pb else 0))
                    for a, pa in samples[0]
                    for b, pb in samples[1]
                )
                self.assertEqual(
                    min(term.minimum(alpha, None) for term in variants), expected
                )

    def test_six_vertex_geometric_multiplier_is_not_a_valid_lower_bound(self):
        tree = self.tree(
            (1, 1, 1, 1, 2, 2),
            ((0, 1), (0, 2), (1, 3), (0, 4), (1, 5)),
            (100, 1, 1, 1, 1),
        )
        early = [[[0, 2], 4], [[1, 3], 5]]
        late = [[[[0, 2], [1, 3]], 4], 5]
        self.assertEqual(tree.card(tree.full), 400)
        self.assertEqual(tree.witness(early)[:2], (tree.full, 406))
        self.assertEqual(tree.witness(late)[:2], (tree.full, 702))
        self.assertEqual(tree.exact(tree.full), 406)
        self.assertGreater(
            Fraction("2.404") * tree.card(tree.full), tree.exact(tree.full)
        )
        self.check_oracle(tree, tree.full)

    def test_negative_edge_corrections_cannot_be_clamped_individually(self):
        tree = self.tree((2,) * 4, ((0, 1), (1, 2), (2, 3)), (1,) * 3)
        alpha = Fraction(3)
        ranges = _directed_ranges(tree, tree.full)
        for u, v in tree.edges:
            flags = _terms(ranges[u, v], ranges[v, u], Fraction(1))
            self.assertLessEqual(min(t.minimum(alpha, None) for t in flags), -8)
        clamped = tree.card(tree.full) + alpha * sum((4, 4))
        self.assertGreater(clamped, tree.exact(tree.full))
        self.assertEqual(tree.exact(tree.full), 24)
        self.assertLessEqual(bounds(tree, tree.full, alphas=(alpha,))["bilinear"], 24)

    def test_strict_cap_can_certify_an_unattained_threshold(self):
        tree = self.tree(
            (3, 2, 7, 6, 4),
            ((0, 1), (0, 2), (2, 3), (1, 4)),
            tuple(Fraction(x, 4) for x in (3, 3, 2, 2)),
        )
        upper = Fraction(34447, 200)
        self.assertEqual(tree.exact(tree.full), Fraction(703, 4))
        self.assertEqual(
            bounds(tree, tree.full, upper=upper),
            {"bilinear": Fraction(172), "bilinear_cap": upper},
        )

    def check_oracle(self, tree: Tree, mask: int):
        exact = tree.exact(mask)
        root = tree.card(mask) if mask & (mask - 1) else Fraction(0)
        unconditional = bounds(tree, mask)["bilinear"]
        self.assertLessEqual(root, unconditional)
        self.assertLessEqual(unconditional, exact)
        for upper in {exact * Fraction(19, 20), exact, exact * Fraction(6, 5)}:
            result = bounds(tree, mask, upper=upper)
            self.assertEqual(result["bilinear"], unconditional)
            self.assertLessEqual(min(upper, unconditional), result["bilinear_cap"])
            self.assertLessEqual(result["bilinear_cap"], min(upper, exact))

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
