"""Finite certificates for worst-case IKKBZ and LinearizedDP gaps.

A base or edge exponent e denotes a factor M**e, with zero cardinality floor.
A cost is the descending tuple of its internal-support exponents. For M >= n,
each exponent appears at most n-1 times, so after shifting to nonnegative
exponents the multiplicities are carry-free base-M digits. Tuple comparison
is therefore exact for every integer M >= n, not just for sampled values.
"""

from __future__ import annotations

import unittest
from fractions import Fraction
from functools import cache
from itertools import permutations

Cost = tuple[int, ...]
Sequence = tuple[int, ...]


def connected_exponents(
    bases: tuple[int, ...], edges: tuple[tuple[int, int, int], ...]
) -> dict[int, int]:
    cards = {}
    for mask in range(1, 1 << len(bases)):
        contained = [e for u, v, e in edges if mask & (1 << u) and mask & (1 << v)]
        vertices = [e for u, e in enumerate(bases) if mask & (1 << u)]
        # An induced subgraph of a tree is connected iff it has |S|-1 edges.
        if len(contained) == len(vertices) - 1:
            cards[mask] = sum(vertices) + sum(contained)
    return cards


def optimal_left_deep_orders(
    cards: dict[int, int], n: int
) -> dict[int, tuple[Cost, set[Sequence]]]:
    best: dict[int, tuple[Cost, set[Sequence]]] = {}
    for order in permutations(range(n)):
        mask = 1 << order[0]
        exponents = []
        for vertex in order[1:]:
            mask |= 1 << vertex
            if mask not in cards:
                break
            exponents.append(cards[mask])
        else:
            cost = tuple(sorted(exponents, reverse=True))
            root = order[0]
            if root not in best or cost < best[root][0]:
                best[root] = (cost, {order})
            elif cost == best[root][0]:
                best[root][1].add(order)
    return best


def optimal_bushy_cost(
    cards: dict[int, int], full: int, order: Sequence | None = None
) -> Cost:
    supports = set(cards)
    if order is not None:
        intervals: set[int] = set()
        for start in range(len(order)):
            mask = 0
            for vertex in order[start:]:
                mask |= 1 << vertex
                intervals.add(mask)
        supports.intersection_update(intervals)

    @cache
    def solve(mask: int) -> Cost | None:
        if not mask & (mask - 1):
            return ()
        best = None
        # Two connected children partitioning a connected support share a cut edge.
        for left in supports:
            if left & mask != left:
                continue
            right = mask ^ left
            if left >= right or right not in supports:
                continue
            lhs, rhs = solve(left), solve(right)
            if lhs is not None and rhs is not None:
                cost = tuple(sorted((*lhs, *rhs, cards[mask]), reverse=True))
                if best is None or cost < best:
                    best = cost
        return best

    result = solve(full)
    assert result is not None  # The full set has a plan in every tested order.
    return result


def evaluate(cost: Cost, parameter: int) -> Fraction:
    return sum((Fraction(parameter) ** e for e in cost), Fraction(0))


class TheoryGapTest(unittest.TestCase):
    def test_four_vertex_path_separates_ikkbz_from_bushy_optimum(self):
        n = 4
        edges = ((0, 1, -2), (1, 2, 0), (2, 3, -2))
        cards = connected_exponents((0, 1, 1, 0), edges)
        best = optimal_left_deep_orders(cards, n)
        self.assertEqual(len(best), n)
        self.assertEqual({cost for cost, _ in best.values()}, {(0, -1, -2)})
        optimum = optimal_bushy_cost(cards, (1 << n) - 1)
        self.assertEqual(optimum, (-1, -1, -2))
        self.assertEqual(evaluate(optimum, 16), Fraction(33, 256))
        self.assertEqual(evaluate(best[0][0], 16), Fraction(273, 256))

    def test_eight_vertex_tree_separates_even_all_root_linearized_dp(self):
        n = 8
        edges = (
            (0, 1, -3),
            (1, 2, 0),
            (2, 3, 0),
            (3, 4, 0),
            (4, 5, -3),
            (2, 6, -1),
            (3, 7, -1),
        )
        cards = connected_exponents((0, 0, 2, 2, 0, 0, 0, 0), edges)
        full = (1 << n) - 1
        best = optimal_left_deep_orders(cards, n)
        expected = (
            "01263745",
            "10263745",
            "26103745",
            "37452610",
            "45372610",
            "54372610",
            "62103745",
            "73452610",
        )
        self.assertEqual(
            {r: orders for r, (_, orders) in best.items()},
            {r: {tuple(map(int, order))} for r, order in enumerate(expected)},
        )
        intervals = {
            order: optimal_bushy_cost(cards, full, order)
            for _, orders in best.values()
            for order in orders
        }
        left_deep = min(cost for cost, _ in best.values())
        single_best_order_costs = {
            intervals[order]
            for cost, orders in best.values()
            if cost == left_deep
            for order in orders
        }
        optimum = optimal_bushy_cost(cards, full)
        linearized = min(intervals.values())
        self.assertEqual(optimum, (-1, -1, -2, -3, -3, -3, -4))
        self.assertEqual(left_deep, (0, -1, -1, -1, -2, -3, -4))
        self.assertEqual(linearized, (0, -1, -1, -2, -3, -3, -4))
        self.assertEqual(single_best_order_costs, {linearized})
        self.assertEqual(evaluate(optimum, 16), Fraction(8497, 65536))
        self.assertEqual(evaluate(left_deep, 16), Fraction(78097, 65536))
        self.assertEqual(evaluate(linearized, 16), Fraction(74017, 65536))
