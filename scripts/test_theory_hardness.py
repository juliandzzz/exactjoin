from __future__ import annotations

import unittest
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, permutations
from math import prod


@dataclass(frozen=True)
class FactorizedCase:
    bases: tuple[int, ...]
    factors: dict[tuple[int, int], Fraction]
    floor: int

    @property
    def full(self) -> int:
        return (1 << len(self.bases)) - 1

    def raw_card(self, mask: int) -> Fraction:
        return Fraction(prod(base for v, base in enumerate(self.bases) if mask & (1 << v))) * prod(
            factor
            for (u, v), factor in self.factors.items()
            if mask & (1 << u) and mask & (1 << v)
        )

    def card(self, mask: int) -> Fraction:
        return max(Fraction(self.floor), self.raw_card(mask))

    def cheap_edges(self, bound: Fraction) -> set[tuple[int, int]]:
        remaining = bound - self.card(self.full)
        return {
            (u, v) for u, v in self.factors if self.card((1 << u) | (1 << v)) < remaining
        }


def crosses(case: FactorizedCase, left: int, right: int) -> bool:
    return any(
        (left & (1 << u) and right & (1 << v)) or (left & (1 << v) and right & (1 << u))
        for u, v in case.factors
    )


def bushy_optimum(case: FactorizedCase) -> Fraction:
    """Exhaustive exact DP; an entry exists iff the support has a legal plan."""
    best: dict[int, Fraction] = {}
    for mask in range(1, case.full + 1):
        if mask & (mask - 1) == 0:
            best[mask] = Fraction(0)
            continue
        smallest = mask & -mask
        left = (mask - 1) & mask
        costs = []
        while left:
            right = mask ^ left
            if left & smallest and left in best and right in best and crosses(case, left, right):
                costs.append(best[left] + best[right])
            left = (left - 1) & mask
        if costs:
            best[mask] = case.card(mask) + min(costs)
    return best[case.full]


def incumbent_cost(case: FactorizedCase, order: tuple[int, ...]) -> Fraction:
    if sorted(order) != list(range(len(case.bases))):
        raise ValueError("incumbent must contain every vertex exactly once")
    mask = 1 << order[0]
    cost = Fraction(0)
    for vertex in order[1:]:
        bit = 1 << vertex
        if not crosses(case, mask, bit):
            raise ValueError("incumbent contains a Cartesian product")
        mask |= bit
        cost += case.card(mask)
    return cost


def clique_case(
    count: int, edges: set[tuple[int, int]], target: int, *, attained_cap: bool
) -> tuple[FactorizedCase, Fraction, tuple[int, ...]]:
    a, b, gate = 0, 1, 2
    originals = tuple(range(3, count + 3))
    z, w = count + 3, count + 4
    d = 2 * target - 1
    q = target**2 + 2 * target + 3
    h = q * target - target**2
    peak = target**2 + 1
    spacing = (count + 1) * (q + 2) + 1
    ranks = tuple(-(count + 1 - index) * spacing for index in range(count + 1))
    penalties = tuple(power - rank for power, rank in zip((d,) * count + (h,), ranks))
    w_base = sum(penalties) + target**2 + 3
    kill = peak + 2
    large = w_base + q + d * count + h + kill + target**2 + 3
    unit = Fraction(count + 6)
    bases = [int(unit**large)] * (count + 3)
    bases[b] = 1
    factors = {(a, b): unit**-large, (a, gate): unit ** (h - large)}
    factors.update({(a, v): unit ** (d - large) for v in originals})
    factors.update({(gate, v): unit**-q for v in originals})
    factors.update({(originals[u], originals[v]): unit**-2 for u, v in edges})
    if attained_cap:
        bases.extend((bases[a], int(unit**w_base)))
        factors[a, z] = unit ** (peak - large)
        factors[z, w] = unit ** (-w_base - kill)
        factors.update({(v, w): unit**-p for v, p in zip((*originals, gate), penalties)})
        # After the bypass, the prescribed suffix has strictly increasing marginal factors.
        exponent = peak - kill
        cap = unit**peak + 1 + unit**exponent
        for vertex, rank in enumerate(ranks[:-1]):
            exponent += rank - 2 * sum(v == vertex for _, v in edges)
            cap += unit**exponent
        cap += unit ** (exponent + ranks[-1] - q * count)
        return FactorizedCase(tuple(bases), factors, 0), cap, (a, b, z, w, *originals, gate)
    return FactorizedCase(tuple(bases), factors, 0), unit**peak, (a, b, *originals, gate)


def tardiness_case(
    jobs: tuple[tuple[int, int], ...], limit: int
) -> tuple[FactorizedCase, Fraction, tuple[int, ...]]:
    count = len(jobs)
    total = sum(duration for duration, _ in jobs)
    epsilon = Fraction(1, 8 * count * total**2)
    large = 8 * count + 8
    bases = [large, 1]
    factors = {(0, 1): Fraction(1, large)}
    for duration, deadline in jobs:
        first = len(bases)
        expand = 1 + epsilon * (total - min(deadline, total))
        bases.extend((large, 1))
        factors[0, first] = expand / large
        factors[first, first + 1] = 1 / ((1 + epsilon * duration) * expand)
    cap = 2 * count + 1 + epsilon * (limit + Fraction(1, 2))
    return FactorizedCase(tuple(bases), factors, 1), cap, tuple(range(len(bases)))


def tardiness(jobs: tuple[tuple[int, int], ...]) -> int:
    completion = 0
    total = 0
    for duration, deadline in jobs:
        completion += duration
        total += max(0, completion - deadline)
    return total


class OneCheapCherryHardnessTests(unittest.TestCase):
    def assert_reduction(
        self, case: FactorizedCase, cap: Fraction, order: tuple[int, ...], yes: bool
    ) -> Fraction:
        incumbent = incumbent_cost(case, order)
        optimum = bushy_optimum(case)
        self.assertLessEqual(optimum, incumbent)
        self.assertEqual(optimum < cap, yes)
        self.assertEqual(case.cheap_edges(cap), {(0, 1)})
        self.assertEqual(case.cheap_edges(incumbent), {(0, 1)})
        self.assertTrue(all(0 < factor <= 1 for factor in case.factors.values()))
        return incumbent

    def test_cyclic_clique_with_floor_free_and_attained_cap_variants(self) -> None:
        for edges in ({(0, 1), (0, 2), (1, 2)}, {(0, 1), (1, 2), (2, 3), (0, 3)}):
            for target in (2, 3):
                yes = any(
                    all(pair in edges for pair in combinations(vertices, 2))
                    for vertices in combinations(range(4), target)
                )
                for attained_cap in (False, True):
                    with self.subTest(edges=edges, target=target, attained_cap=attained_cap):
                        case, cap, order = clique_case(4, edges, target, attained_cap=attained_cap)
                        incumbent = self.assert_reduction(case, cap, order, yes)
                        if attained_cap:
                            self.assertEqual(incumbent, cap)

    def test_floored_tree_matches_single_machine_total_tardiness(self) -> None:
        for jobs in (((1, 1), (3, 3), (2, 6)), ((2, 1), (1, 2), (3, 7)), ((2, 10), (3, 10))):
            minimum = min(map(tardiness, permutations(jobs)))
            for limit in sorted({max(0, minimum - 1), minimum}):
                with self.subTest(jobs=jobs, limit=limit):
                    case, cap, order = tardiness_case(jobs, limit)
                    self.assertLess(case.raw_card(case.full), 1)
                    self.assert_reduction(case, cap, order, minimum <= limit)


if __name__ == "__main__":
    unittest.main()
