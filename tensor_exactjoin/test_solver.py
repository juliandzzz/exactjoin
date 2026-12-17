"""Finite witnesses, malformed-plan checks, and exact differential tests."""

from __future__ import annotations

import unittest
from dataclasses import replace
from fractions import Fraction
from itertools import product
from math import prod
from typing import TYPE_CHECKING

if __package__ or TYPE_CHECKING:
    from . import solver as s
    from .bench import instance
else:
    from bench import instance

    import solver as s


def tree(t: s.TTN, shape) -> s.JoinPlan:
    if isinstance(shape, int):
        return t.leaves[shape]
    a, b = (tree(t, x) for x in shape)
    return s.JoinPlan.join(a, b, t.W(a.mask, b.mask))


def all_plans(t: s.TTN, x: int):
    """Exhaustive, without minimization. A fixed side per cut removes child swaps."""
    if not x & (x - 1):
        yield t.leaves[x.bit_length() - 1]
    for e in t.bonds:
        if e.pair & x == e.pair:
            a = x & e.side
            for left, right in product(all_plans(t, a), all_plans(t, x ^ a)):
                yield s.JoinPlan.join(left, right, t.W(a, x ^ a))


class Witnesses(unittest.TestCase):
    def test_ordinal_no_go(self):
        t = s.TTN([2, 2, 1, 2, 5], [(0, 1, 2), (1, 2, 2), (2, 3, 3), (3, 4, 2)])
        shapes = [
            ((0, ((1, (2, 3)), 4)), (0, (1, ((2, 3), 4)))),
            ((((0, (1, 2)), 3), 4), ((0, ((1, 2), 3)), 4)),
            ((((0, 1), 2), (3, 4)), ((0, 1), (2, (3, 4)))),
        ]
        costs = [(t.verify(tree(t, a)), t.verify(tree(t, b))) for a, b in shapes]
        self.assertEqual(costs, [(216, 224), (176, 184), (220, 216)])
        self.assertEqual([a - b for a, b in costs], [-8, -8, 4])

    def test_release_obstruction(self):
        t = s.TTN(
            [1] * 7, [(0, 1, 8), (1, 2, 5), (2, 3, 4), (3, 4, 8), (1, 5, 2), (2, 6, 3)]
        )
        plans = list(all_plans(t, t.full))
        by_h = s.dp_exact_oms_by_cherry(t)
        self.assertEqual({h: p.cost for h, p in by_h.items()}, {1: 202, 2: 197, 3: 204})
        for h, p in by_h.items():
            values = [t.verify(q) for q in plans if q.cherries == h]
            self.assertEqual(len(values), {1: 158, 2: 112, 3: 10}[h])
            self.assertEqual((min(values), values.count(p.cost)), (p.cost, 1))

        def supports(p):
            if p.left is None:
                return set()
            return {p.mask} | supports(p.left) | supports(p.right)

        ab, rs, abm = 0b11, 0b11000, 0b111
        for below, minimum in ((0, 264), (1 << 6, 222), (1 << 5, 197), (3 << 5, 198)):
            left = abm | below
            required = {ab, rs, left, left | rs}
            self.assertEqual(
                min(p.cost for p in plans if required <= supports(p)), minimum
            )
        expected = tree(t, (((((0, 1), 5), 2), (3, 4)), 6))
        self.assertEqual([p for p in plans if p.cost == 197], [expected])
        self.assertLess(Fraction(1, 3) - 1, Fraction(1, 2) - 1)
        self.assertEqual(s.tensor_ikkbz(t).cost, 202)
        self.assertEqual(s.tensor_lindp(t).cost, 198)
        self.assertEqual(s.width_one(t).cost, 197)
        stats = s.SearchStats()
        self.assertEqual(s.tensor_exact_join(t, stats=stats).cost, 197)
        self.assertGreater(stats.wings, 0)

    def test_q_alone_loses_oms_cost(self):
        t = s.TTN([1, 4, 6], [(0, 1, 2), (0, 2, 3)])
        self.assertEqual(t.S(3), t.S(5))
        self.assertEqual(t.verify(tree(t, ((0, 1), 2))), 96)
        self.assertEqual(t.verify(tree(t, ((0, 2), 1))), 84)
        self.assertEqual(s.tensor_exact_join(t).cost, 84)

    def test_subcubic_selector_cap_is_essential(self):
        for target, expected in enumerate((True, False, True, True), 1):
            with self.subTest(target=target):
                t, cap = self.selector_instance([[0, 1], [0, 3]], target)
                by_h = s.dp_exact_oms_by_cherry(t)
                self.assertEqual(
                    min(p.cost for h, p in by_h.items() if h <= 2) < cap, expected
                )
                self.assertEqual(by_h[2].cost < cap, expected)
                self.assertGreaterEqual(by_h[1].cost, cap)
                self.assertLess(t.verify(by_h[3]), cap)
                if target == 2:
                    second = ((8, 9), (10, 11))
                    spine = ((2, (3, second)), (4, 5))
                    bypass = tree(t, (((0, (1, spine)), 6), 7))
                    self.assertEqual(bypass.cherries, 3)
                    self.assertLess(t.verify(bypass), cap)
                    self.assertEqual(
                        s.tensor_exact_join(t).cost, min(p.cost for p in by_h.values())
                    )

    def test_multiblock_gap_products_and_empty_selector(self):
        lists = [[0, 2, 5], [0], [0, 4]]
        sums = {sum(choice) for choice in product(*lists)}
        for target in (1, 4, 7, 9):
            t, cap = self.selector_instance(lists, target)
            best = min(p.cost for p in s.dp_exact_oms_by_cherry(t, h=3).values())
            self.assertEqual(best < cap, target in sums)

    def selector_instance(
        self, lists: list[list[int]], target: int
    ) -> tuple[s.TTN, int]:
        """Instantiate the reduction; check every division and scale separation exactly."""

        def divide(a, b):
            q, r = divmod(a, b)
            self.assertEqual(r, 0)
            return q

        k = len(lists)
        total = sum(row[-1] for row in lists)
        n = 2 + 3 * k + 2 * sum(len(row) - 1 for row in lists)
        E = 1000 * (1 + total) ** 3
        L = 10**6 * (n + 1) * E**3
        X = 10 * L * (2 * E**2) ** n
        K = X**k
        R = 4 * K
        d = L * K**2
        t = L * d
        paths = []
        for row in lists:
            self.assertEqual(row[0], 0)
            path = []
            before = X
            for j, hi in enumerate(row[1:]):
                gap = hi - row[j]
                self.assertGreater(gap, 0)
                after = divide(before * (2 * E**2 - 2 * E * gap + gap**2), 2 * E**2)
                self.assertTrue(X < 2 * after <= 2 * before)
                path.append((before, after, gap))
                before = after
            paths.append(path)
        F = L * t**2 * E**2 * d * prod(a + b for path in paths for a, b, _ in path)
        Z = F * t * K
        B = divide(F * K, X)
        self.assertEqual(B, divide(Z, L * d * X))
        self.assertGreaterEqual(B, F)
        self.assertEqual(d * X * B * L, Z)
        self.assertGreater(B * d * X**2, 4 * Z)
        self.assertGreater(min(d, t, F), 2 * K)
        self.assertLessEqual(max(d * t**2 * X, t**3 * K, F * R * K) * L, Z)
        opens = [R, 1] + [1] * k
        edges = [(0, 1, F)] + [(v - 1, v, t) for v in range(2, 2 + k)]
        block_pairs = 0
        for y, path in enumerate(paths, 2):
            z = len(opens)
            opens.extend([1, 1])
            edges.extend([(y, z, d), (z, z + 1, B)])
            end = z
            for before, after, gap in path:
                M = divide(Z * (E - target) * gap, E**2 * d * (before + after))
                block_pairs += before * M * after
                self.assertGreater(M, 4 * B)
                self.assertLessEqual(M * d * X, Z)
                self.assertGreaterEqual(M, B)
                self.assertGreater(t * X * M, 4 * Z)
                self.assertGreater(d * t * M, 2 * Z)
                self.assertLessEqual(L * R * K * M, Z)
                a = len(opens)
                edges.extend([(end, a, before), (a, a + 1, M)])
                opens.extend([1, 1])
                end = a + 1
            opens[end] = path[-1][1] if path else X
        network = s.TTN(opens, edges)
        self.assertEqual(network.n, n)
        self.assertLessEqual(max(map(len, network.adj)), 3)
        cap = divide(Z * (4 * E**2 - 2 * target**2 + 1), 4 * E**2)
        self.assertLess(1000 * n * E**2, L)
        self.assertTrue(0 < cap < Z)
        root_floor = min(dim for _, _, dim in edges) * network.S(network.full)
        self.assertLessEqual(root_floor * L, Z)
        self.assertLess(root_floor + k * (Z // L) + block_pairs, cap)
        self.assertLess(block_pairs * L, Z)
        return network, cap


class SolverContract(unittest.TestCase):
    def test_illegal_instances(self):
        for opens, edges in [
            ([], []),
            ([0], []),
            ([True], []),
            ([1, 1], []),
            ([1, 1], [(0, 0, 1)]),
            ([1, 1], [(0, 2, 1)]),
            ([1, 1], [(0, 1, 0)]),
            ([1, 1], [(0, 1, True)]),
            ([1, 1, 1], [(0, 1, 1), (1, 0, 2)]),
            ([1] * 4, [(0, 1, 2), (1, 2, 3), (2, 0, 4)]),
        ]:
            with self.subTest(opens=opens, edges=edges), self.assertRaises(ValueError):
                s.TTN(opens, edges)

    def test_masks_costs_and_verifier(self):
        t = s.TTN([3, 5, 7], [(0, 1, 2), (1, 2, 13)])
        self.assertEqual(t.S(3), 3 * 5 * 13)
        self.assertEqual(t.W(1, 2), t.S(1) * t.S(2) // 2)
        self.assertEqual(t.W(3, 4), 13 * 3 * 5 * 7)
        for x in (-1, 0, 8):
            with self.assertRaises(ValueError):
                t.S(x)
        for x, y in ((1, 4), (5, 2), (1, 3), (0, 1)):
            with self.assertRaises(ValueError):
                t.W(x, y)
        valid = tree(t, ((0, 1), 2))
        a, b, c = t.leaves
        forged = s.JoinPlan.join(s.JoinPlan.join(a, c, 0), b, 0)
        for invalid in [
            a,
            forged,
            replace(valid, left=None),
            replace(valid, right=b),
            replace(valid, cost=valid.cost + 1),
            replace(valid, cherries=2),
            replace(valid, mask=3),
            replace(valid, cost=float(valid.cost)),
        ]:
            with self.assertRaises(ValueError):
                t.verify(invalid)

    def test_singleton_unit_bonds_and_large_integers(self):
        d = (1 << 257) + 1
        for t, cost in [
            (s.TTN([7], []), 0),
            (s.TTN([d, d], [(1, 0, d)]), d**3),
            (s.TTN([1] * 6, [(v, v + 1, 1) for v in range(5)]), 5),
        ]:
            for solve in (
                s.tensor_exact_join,
                s.dp_exact_oms,
                s.tensor_ikkbz,
                s.tensor_lindp,
                s.width_one,
            ):
                self.assertEqual(t.verify(solve(t)), cost)
        self.assertEqual(s.dp_exact_oms_by_cherry(s.TTN([1], []), 0)[0].cost, 0)

    def test_strict_improvement_over_every_seed(self):
        t = s.TTN(
            [1] * 8,
            [
                (0, 4, 8),
                (3, 2, 6),
                (2, 6, 9),
                (4, 1, 9),
                (5, 1, 7),
                (1, 6, 16),
                (6, 7, 1),
            ],
        )
        seeds = (s.tensor_ikkbz(t), s.tensor_lindp(t), s.width_one(t))
        self.assertEqual([p.cost for p in seeds], [1350, 1350, 1364])
        self.assertEqual(s.dp_exact_oms(t).cost, 1349)
        self.assertEqual(t.verify(s.tensor_exact_join(t)), 1349)

    def test_star_certifies_without_split_enumeration(self):
        t = instance("star", 28, 2026, True)
        stats = s.SearchStats()
        self.assertEqual(
            s.tensor_exact_join(t, stats=stats).cost, s.tensor_ikkbz(t).cost
        )
        self.assertEqual((stats.nodes, stats.linear_closures), (0, 1))

    def test_timeout_does_not_claim_a_certificate(self):
        t = instance("binary", 8, 152, True)
        with self.assertRaises(TimeoutError):
            s.tensor_exact_join(t, timeout_s=0)
        for bad in (-1, float("nan"), float("inf")):
            with self.assertRaises(ValueError):
                s.tensor_exact_join(t, timeout_s=bad)

    def test_differential_open_closed(self):
        dimensions = set()
        cases = 0
        for family in ("path", "star", "binary", "spider", "pruefer"):
            for n, opened, trial in product(range(4, 13), (False, True), range(2)):
                seed = 317 * n + 31 * opened + trial
                with self.subTest(family=family, n=n, opened=opened, seed=seed):
                    t = instance(family, n, seed, opened)
                    dimensions.update(d for _, _, d in t.edges)
                    oracle = s.dp_exact_oms(t)
                    exact = s.tensor_exact_join(t)
                    linear = s.tensor_ikkbz(t)
                    intervals = s.tensor_lindp(t)
                    self.assertEqual(t.verify(exact), oracle.cost)
                    self.assertEqual(
                        t.verify(linear), s.dp_exact_oms_by_cherry(t, h=1)[1].cost
                    )
                    self.assertLessEqual(oracle.cost, t.verify(intervals))
                    self.assertLessEqual(intervals.cost, linear.cost)
                    self.assertLessEqual(oracle.cost, t.verify(s.width_one(t)))
                    cases += 1
        self.assertEqual(cases, 180)
        self.assertEqual(dimensions, set(range(1, 17)))


if __name__ == "__main__":
    unittest.main()
