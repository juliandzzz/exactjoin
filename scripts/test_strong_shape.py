"""Independent exact subset oracle for the factorized-tree shape bounds."""

from __future__ import annotations

import unittest
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from math import prod
from random import Random

from strong_shape import ChildCosts, _Support, bounds, minimum_cards


@dataclass(frozen=True)
class Fixture:
    base: tuple[Fraction, ...]
    edges: tuple[tuple[int, int], ...]
    factor: tuple[Fraction, ...]
    floor: Fraction = Fraction(0)


class ShapeTests(unittest.TestCase):
    def test_exact_oracle_544_random_and_extreme_trees_for_each_floor(self):
        rng = Random(73717)
        for i in range(544):
            n = 2 + i % 8
            edges = _tree_edges(rng, n, i % 4)
            weights = _weights(i)
            base = tuple(rng.choice(weights) for _ in range(n))
            factor = tuple(rng.choice(weights) for _ in edges)
            floor = (Fraction(1, 37), Fraction(1), Fraction(10**45))[i % 3]
            for clamp in (Fraction(0), floor):
                with self.subTest(case=i, n=n, floor=clamp):
                    self.check_oracle(Fixture(base, edges, factor, clamp), i < 16)

    def test_branch_local_compatibility_improves_both_unpaired_relaxations(self):
        tree = Fixture(
            tuple(map(Fraction, (2, 7, 8, 6, 6, 1, 3))),
            ((0, 1), (0, 2), (1, 3), (3, 4), (4, 5), (1, 6)),
            tuple(Fraction(x, 8) for x in (4, 2, 4, 2, 5, 6)),
        )
        full = (1 << len(tree.base)) - 1
        result = bounds(tree, full)
        expected = {
            "shape": Fraction(4005, 32),
            "shape_anchor": Fraction(4329, 32),
            "shape_cut": Fraction(4443, 32),
            "shape_anchor_cut": Fraction(4711, 32),
        }
        self.assertEqual(result, expected)
        self.assertEqual(bounds(tree, full, level="size"), {"shape": result["shape"]})
        for mode in ("anchor", "cut"):
            self.assertEqual(
                bounds(tree, full, level=mode),
                {"shape": result["shape"], f"shape_{mode}": result[f"shape_{mode}"]},
            )

    def test_paired_child_charges_are_exact_for_every_anchor_and_size(self):
        tree = Fixture(
            tuple(map(Fraction, (3, 5, 1, 6, 7, 2, 11))),
            ((0, 1), (0, 2), (1, 3), (3, 4), (4, 5), (1, 6)),
            tuple(Fraction(x, 37) for x in (24, 3, 12, 12, 1, 22)),
            Fraction(1, 3),
        )
        n = len(tree.base)
        support = _Support(tree, (1 << n) - 1)
        connected = _connected_cards(tree)
        for anchor in (None, *range(n)):
            expected: ChildCosts = [[None] * k for k in range(n + 1)]
            for left, a in connected.items():
                if anchor is not None and not left & (1 << anchor):
                    continue
                for right, b in connected.items():
                    if left & right or (left | right) not in connected:
                        continue
                    i, j = bin(left).count("1"), bin(right).count("1")
                    candidate = (Fraction(0) if i == 1 else a) + (
                        Fraction(0) if j == 1 else b
                    )
                    previous = expected[i + j][i]
                    if previous is None or candidate < previous:
                        expected[i + j][i] = candidate
            self.assertEqual(support.cut_child_costs(anchor), expected)

    def test_singleton_plan_charges_zero_even_with_positive_floor(self):
        tree = Fixture((Fraction(3),), (), (), Fraction(4))
        self.assertEqual(minimum_cards(tree, 1), (Fraction(4),))
        self.assertEqual(set(bounds(tree, 1).values()), {Fraction(0)})

    def check_oracle(self, tree: Fixture, check_proper_supports: bool):
        n = len(tree.base)
        full = (1 << n) - 1
        connected = _connected_cards(tree)

        @cache
        def exact(mask: int) -> Fraction:
            if bin(mask).count("1") == 1:
                return Fraction(0)
            child = (mask - 1) & mask
            cheapest = None
            while child > mask ^ child:
                other = mask ^ child
                if child in connected and other in connected:
                    candidate = exact(child) + exact(other)
                    cheapest = (
                        candidate if cheapest is None else min(cheapest, candidate)
                    )
                child = (child - 1) & mask
            assert cheapest is not None
            return connected[mask] + cheapest

        for support in connected if check_proper_supports else (full,):
            size = bin(support).count("1")
            contained = {s: card for s, card in connected.items() if s & support == s}
            for v in (None, *(v for v in range(n) if support & (1 << v))):
                want = tuple(
                    min(
                        card
                        for s, card in contained.items()
                        if bin(s).count("1") == k and (v is None or s & (1 << v))
                    )
                    for k in range(1, size + 1)
                )
                self.assertEqual(minimum_cards(tree, support, anchor=v), want)

            lower = bounds(tree, support)
            upper = exact(support)
            self.assertLessEqual(
                lower["shape"], min(lower["shape_anchor"], lower["shape_cut"])
            )
            self.assertLessEqual(
                max(lower["shape_anchor"], lower["shape_cut"]),
                lower["shape_anchor_cut"],
            )
            self.assertLessEqual(lower["shape_anchor_cut"], upper)


def _connected_cards(tree: Fixture) -> dict[int, Fraction]:
    cards = {}
    for mask in range(1, 1 << len(tree.base)):
        edges = [
            f
            for (u, v), f in zip(tree.edges, tree.factor)
            if mask & (1 << u) and mask & (1 << v)
        ]
        if len(edges) == bin(mask).count("1") - 1:
            bases = (b for v, b in enumerate(tree.base) if mask & (1 << v))
            raw = prod(bases, start=Fraction(1)) * prod(edges, start=Fraction(1))
            cards[mask] = max(tree.floor, raw)
    return cards


def _tree_edges(rng: Random, n: int, shape: int) -> tuple[tuple[int, int], ...]:
    if shape == 0:
        return tuple((v - 1, v) for v in range(1, n))
    if shape == 1:
        return tuple((0, v) for v in range(1, n))
    if shape == 2:
        return tuple(((v - 1) // 2, v) for v in range(1, n))
    return tuple((rng.randrange(v), v) for v in range(1, n))


def _weights(i: int) -> tuple[Fraction, ...]:
    if i % 3 == 0:
        return (Fraction(0), Fraction(1, 10**70), Fraction(1), Fraction(10**60))
    if i % 3 == 1:
        return tuple(Fraction(r, 7) for r in range(1, 16))
    return (Fraction(1, 3), Fraction(1), Fraction(3), Fraction(81))


if __name__ == "__main__":
    unittest.main()
