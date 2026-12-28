"""Exact counterexamples to a rank-prefix cutoff along fixed cherry skeletons.

An optional forest at a bushy junction is obtained by stripping the mandatory
vertices separately on each side. The proposed restriction allows every prefix
of each independently rank-normalized forest below the junction. This oracle
keeps actual release times: a singleton cannot attach before its parent is in
the current operand. Testing just one junction relaxes any all-junction rule.
"""

from __future__ import annotations

import unittest
from collections.abc import Callable, Iterator
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import product
from math import prod
from typing import Union

Plan = Union[str, tuple["Plan", "Plan"]]
Support = frozenset[str]
Early = tuple[Support, Support]


@dataclass(frozen=True)
class Fixture:
    bases: dict[str, int | Fraction]
    factors: dict[tuple[str, str], Fraction]
    skeleton: Plan
    junction: tuple[Plan, Plan]
    cap: int


@dataclass(frozen=True)
class Report:
    h: int
    global_cost: Fraction
    global_ties: int
    fixed_cost: Fraction
    fixed_ties: int
    cutoff_cost: Fraction
    global_relaxed_cost: Fraction
    schedules: int
    cutoff_schedules: int
    table: dict[Early, Fraction]
    witness: Plan


def evaluate(fixture: Fixture) -> Report:
    tree = _Tree(fixture)
    global_cost, global_ties = _global_optimum(tree, lambda _left, _right: True)
    core = _support(fixture.skeleton)
    sides = (_support(fixture.junction[0]), _support(fixture.junction[1]))
    allowed = set(product(*[tree.rank_prefixes(side, core) for side in sides]))

    def permits(left: Support, right: Support) -> bool:
        early = _early_at_split(left, right, core, sides)
        return early is None or early in allowed

    global_relaxed_cost, _ = _global_optimum(tree, permits)
    seeds = set(_cherries(fixture.skeleton))
    _check_budget(tree, seeds, fixture.cap)
    _check_budget(tree, seeds, global_relaxed_cost)

    table: dict[Early, Fraction] = {}
    schedules = cutoff_schedules = fixed_ties = 0
    fixed_cost = None
    for plan in _interleavings(tree, fixture.skeleton, tree.full):
        support, cost, early = _measure(tree, plan, core, sides)
        assert support == tree.full and early is not None
        schedules += 1
        cutoff_schedules += int(early in allowed)
        table[early] = min(cost, table.get(early, cost))
        if fixed_cost is None or cost < fixed_cost:
            fixed_cost, fixed_ties, witness = cost, 0, plan
        fixed_ties += int(cost == fixed_cost)

    assert fixed_cost is not None
    return Report(
        len(seeds),
        global_cost,
        global_ties,
        fixed_cost,
        fixed_ties,
        min(cost for early, cost in table.items() if early in allowed),
        global_relaxed_cost,
        schedules,
        cutoff_schedules,
        table,
        witness,
    )


def fixtures() -> Iterator[Fixture]:
    left = (("a", "b"), "m")
    junction = (left, ("r", "s"))
    bases: dict[str, int | Fraction] = {
        "a": 1,
        "b": 10_000,
        "m": 10_000,
        "r": 10_000,
        "s": 1,
        "A": 1,
        "B": 2_500,
    }
    factors = {
        ("a", "b"): Fraction(1, 10_000),
        ("b", "m"): Fraction(1, 100),
        ("m", "r"): Fraction(1, 100),
        ("r", "s"): Fraction(1, 10_000),
        ("b", "A"): Fraction(1, 2),
        ("m", "B"): Fraction(1, 10_000),
    }
    yield Fixture(bases, factors, junction, junction, 54)
    yield Fixture(
        bases | {"A": Fraction(6, 5), "B": Fraction(11, 10)},
        factors
        | {
            ("r", "s"): Fraction(1, 5_000),
            ("b", "m"): Fraction(1, 1_000),
            ("m", "r"): Fraction(21, 40),
            ("b", "A"): Fraction(1),
            ("m", "B"): Fraction(1),
        },
        junction,
        junction,
        43,
    )

    bases = bases | {"C": 1, "E": 1, "t": 10_000, "w": 1}
    factors = factors | {
        ("B", "C"): Fraction(3, 4),
        ("r", "E"): Fraction(3, 4),
        ("r", "t"): Fraction(1),
        ("t", "w"): Fraction(1, 5_000),
    }
    third = (junction, ("t", "w"))
    yield Fixture(bases, factors, third, junction, 56)

    bases = bases | {"n": 10_000, "D": 1, "u": 10_000, "v": 1}
    factors = factors | {
        ("t", "n"): Fraction(1, 5_000),
        ("n", "D"): Fraction(1, 3),
        ("n", "u"): Fraction(1),
        ("u", "v"): Fraction(1, 5_000),
    }
    yield Fixture(bases, factors, ((third, "n"), ("u", "v")), junction, 59)


class _Tree:
    def __init__(self, fixture: Fixture) -> None:
        self.full = frozenset(fixture.bases)
        self.edges = frozenset(fixture.factors)
        self._fixture = fixture
        self._cards: dict[Support, Fraction] = {}
        neighbors = {v: set() for v in self.full}
        self._multipliers: dict[tuple[str, str], Fraction] = {}
        for (u, v), factor in fixture.factors.items():
            neighbors[u].add(v)
            neighbors[v].add(u)
            self._multipliers[u, v] = fixture.bases[v] * factor
            self._multipliers[v, u] = fixture.bases[u] * factor
        self._neighbors = neighbors
        self._cuts: dict[tuple[str, str], Support] = {}
        for u, v in fixture.factors:
            seen = {u}
            stack = [u]
            while stack:
                for w in neighbors[stack.pop()] - seen - {v}:
                    seen.add(w)
                    stack.append(w)
            self._cuts[u, v] = frozenset(seen)

    def card(self, support: Support) -> Fraction:
        if support not in self._cards:
            self._cards[support] = Fraction(
                prod(self._fixture.bases[v] for v in support)
            ) * prod(
                factor
                for (u, v), factor in self._fixture.factors.items()
                if u in support and v in support
            )
        return self._cards[support]

    def cuts(self, support: Support) -> Iterator[tuple[Support, Support]]:
        # Every legal split of a connected tree cuts its unique crossing edge.
        for (u, v), side in self._cuts.items():
            if u in support and v in support:
                yield support & side, support - side

    def rank_prefixes(self, anchors: Support, core: Support) -> Iterator[Support]:
        actions: list[tuple[Fraction, int, str]] = []

        def visit(previous: str, parent: str, parent_q: Fraction, depth: int) -> None:
            for child in self._neighbors[parent] - core - {previous}:
                q = self._multipliers[parent, child]
                # These fixtures have no inversions within any optional chain.
                assert q >= parent_q
                actions.append((q, depth, child))
                visit(parent, child, q, depth + 1)

        for anchor in anchors:
            visit(anchor, anchor, Fraction(0), 0)
        # Atomic rank (q − 1)/q increases in q; depth resolves precedence ties.
        order = [child for _, _, child in sorted(actions)]
        for i in range(len(order) + 1):
            yield frozenset(order[:i])


def _global_optimum(
    tree: _Tree,
    permits: Callable[[Support, Support], bool],
) -> tuple[Fraction, int]:
    @cache
    def solve(support: Support) -> tuple[Fraction, int]:
        if len(support) == 1:
            return Fraction(0), 1
        best = None
        ties = 0
        for left, right in tree.cuts(support):
            if not permits(left, right):
                continue
            lcost, lways = solve(left)
            rcost, rways = solve(right)
            candidate = lcost + rcost
            if best is None or candidate < best:
                best, ties = candidate, 0
            if candidate == best:
                ties += lways * rways
        assert best is not None
        return tree.card(support) + best, ties

    return solve(tree.full)


def _interleavings(tree: _Tree, skeleton: Plan, support: Support) -> Iterator[Plan]:
    """Lift a skeleton via legal leaf appends, without creating any new cherry."""
    if isinstance(skeleton, str):
        if support == {skeleton}:
            yield skeleton
        return
    left_core, right_core = map(_support, skeleton)
    core = left_core | right_core
    for left, right in tree.cuts(support):
        if right & core == left_core or (len(left) == 1 and left.isdisjoint(core)):
            left, right = right, left
        if len(right) == 1 and right.isdisjoint(core):
            (leaf,) = right
            for subplan in _interleavings(tree, skeleton, left):
                yield subplan, leaf
        elif left & core == left_core and right & core == right_core:
            for lplan in _interleavings(tree, skeleton[0], left):
                for rplan in _interleavings(tree, skeleton[1], right):
                    yield lplan, rplan


def _measure(
    tree: _Tree,
    plan: Plan,
    core: Support,
    junction: Early,
) -> tuple[Support, Fraction, Early | None]:
    if isinstance(plan, str):
        return frozenset({plan}), Fraction(0), None
    (left, lc, le), (right, rc, re) = (_measure(tree, p, core, junction) for p in plan)
    support = left | right
    early = le or re or _early_at_split(left, right, core, junction)
    return support, tree.card(support) + lc + rc, early


def _support(plan: Plan) -> Support:
    if isinstance(plan, str):
        return frozenset({plan})
    return _support(plan[0]) | _support(plan[1])


def _early_at_split(
    left: Support, right: Support, core: Support, junction: Early
) -> Early | None:
    if (left & core, right & core) == junction:
        return left - core, right - core
    if (right & core, left & core) == junction:
        return right - core, left - core
    return None


def _cherries(plan: Plan) -> Iterator[Support]:
    if not isinstance(plan, str):
        left, right = plan
        if isinstance(left, str) and isinstance(right, str):
            yield frozenset({left, right})
        else:
            yield from _cherries(left)
            yield from _cherries(right)


def _check_budget(tree: _Tree, seeds: set[Support], cap: int | Fraction) -> None:
    residual = cap - tree.card(tree.full)
    cheap = {
        frozenset(edge) for edge in tree.edges if tree.card(frozenset(edge)) < residual
    }
    assert cheap == seeds
    assert len(set().union(*seeds)) == 2 * len(seeds)
    assert sum(map(tree.card, seeds)) < residual


class CherryCutoffTests(unittest.TestCase):
    def test_independent_prefixes_lose_fixed_skeleton_and_global_optima(self) -> None:
        # h, global ties, unrestricted, fixed-prefix, globally relaxed, legal, retained.
        expected = {
            54: (2, 1, Fraction(425, 8), Fraction(521, 8), Fraction(521, 8), 8, 6),
            43: (
                2,
                1,
                Fraction(2133, 50),
                Fraction(2163, 50),
                Fraction(2163, 50),
                8,
                6,
            ),
            56: (
                3,
                2,
                Fraction(7095, 128),
                Fraction(8631, 128),
                Fraction(3701, 64),
                176,
                138,
            ),
            59: (
                4,
                2,
                Fraction(7423, 128),
                Fraction(8959, 128),
                Fraction(3865, 64),
                3178,
                2628,
            ),
        }
        cases = tuple(fixtures())
        self.assertCountEqual([fixture.cap for fixture in cases], expected.keys())
        for fixture in cases:
            with self.subTest(cap=fixture.cap):
                for value in (*fixture.bases.values(), *fixture.factors.values()):
                    self.assertLessEqual(Fraction(1, 10_000), value)
                    self.assertLessEqual(value, 10_000)
                report = evaluate(fixture)
                self.assertEqual(
                    (
                        report.h,
                        report.global_ties,
                        report.global_cost,
                        report.cutoff_cost,
                        report.global_relaxed_cost,
                        report.schedules,
                        report.cutoff_schedules,
                    ),
                    expected[fixture.cap],
                )
                self.assertLess(report.fixed_cost, fixture.cap)
                self.assertEqual(report.global_cost, report.fixed_cost)
                self.assertEqual(report.global_ties, report.fixed_ties)
                self.assertLess(report.fixed_cost, report.cutoff_cost)
                self.assertLess(report.global_cost, report.global_relaxed_cost)
                self.assertEqual(
                    {
                        early
                        for early, cost in report.table.items()
                        if cost == report.fixed_cost
                    },
                    {(frozenset({"A"}), frozenset())},
                )


if __name__ == "__main__":
    unittest.main()
