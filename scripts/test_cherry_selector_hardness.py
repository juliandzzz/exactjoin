"""Bounded exact checks of the affordable-cherry selector reduction."""

from __future__ import annotations

import unittest
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import product
from typing import Union

from test_theory_hardness import FactorizedCase, bushy_optimum, crosses

_Edge = tuple[int, int]
_Plan = Union[int, tuple["_Plan", "_Plan"]]
_Lists = tuple[tuple[int, ...], ...]


@dataclass(frozen=True)
class _Selector:
    seed: _Edge
    arm: tuple[int, ...]


@dataclass(frozen=True)
class _Gadget:
    case: FactorizedCase
    hub: _Edge
    selectors: tuple[_Selector, ...]
    gate: _Edge
    epsilon: Fraction
    target: int
    scale: int

    @property
    def cap(self) -> Fraction:
        return self.scale * (
            1 - (self.epsilon * self.target) ** 2 / 2 + self.epsilon**2 / 4
        )

    def witness(self, choices: tuple[int, ...]) -> _Plan:
        """Build local prefixes, join them to the hub, then append the gate and tails."""
        hub: _Plan = self.hub
        tails: list[int] = []
        for blocks, selector in zip(choices, self.selectors):
            branch: _Plan = selector.seed
            for v in selector.arm[: 2 * blocks]:
                branch = (branch, v)
            hub = (hub, branch)
            tails.extend(selector.arm[2 * blocks :])
        for v in (*self.gate, *tails):
            hub = (hub, v)
        return hub


def _make_gadget(
    lists: _Lists, target: int, *, bounded_factors: bool = False
) -> _Gadget:
    """Encode strictly increasing zero-based source lists as a floor-free tree."""
    if not lists or any(
        not a or a[0] != 0 or any(x >= y for x, y in zip(a, a[1:])) for a in lists
    ):
        raise ValueError("expected strictly increasing lists starting at zero")
    width = sum(a[-1] for a in lists)
    if width < 1 or not 0 <= target <= width:
        raise ValueError("expected a nontrivial source instance with target in range")

    k = len(lists)
    n = 4 + 2 * sum(map(len, lists))
    e = 1000 * (1 + width) ** 3
    epsilon = Fraction(1, e)
    alpha = epsilon * (1 - epsilon * target)
    q = 1000 * (n + 1) * 4**k * e**2
    hub_raw = Fraction(4**k, q)
    seed_raw = Fraction(1, 100 * q * e)
    bridge = 25 * q * e
    gate_denominator = e**2 * 1000 * (n + 1) * (1 + 200 * q * width)
    # Every arm multiplier is at most 200*q*width and at least 1/gate_denominator.
    heavy = 100 * (1 + q + 200 * q * width + gate_denominator)
    scale = bridge if bounded_factors else 1

    bases = [heavy, 1]
    edges = {(0, 1): hub_raw / heavy}
    selectors = []
    for options in lists:
        anchor = len(bases)
        bases.extend((heavy, 1))
        edges[anchor, anchor + 1] = seed_raw / heavy
        edges[0, anchor] = Fraction(bridge)
        preceding = anchor
        prefix = Fraction(1)
        for a, b in zip(options, options[1:]):
            delta = b - a
            step = epsilon * delta
            net = 1 - step + step**2 / 2
            first = alpha * delta / (seed_raw * prefix) - net
            v = len(bases)
            bases.extend((heavy, heavy))
            edges[preceding, v] = first / heavy
            edges[v, v + 1] = net / (first * heavy)
            preceding = v + 1
            prefix *= net
        selectors.append(
            _Selector((anchor, anchor + 1), tuple(range(anchor + 2, len(bases))))
        )

    gate = (len(bases), len(bases) + 1)
    bases.extend((heavy, heavy))
    edges[0, gate[0]] = Fraction(q, heavy)
    edges[gate] = Fraction(1, gate_denominator * heavy)
    case = FactorizedCase(
        tuple(b * scale for b in bases), {uv: f / scale for uv, f in edges.items()}, 0
    )
    return _Gadget(case, (0, 1), tuple(selectors), gate, epsilon, target, scale)


def _bushy_tree_optimum(case: FactorizedCase) -> Fraction:
    """Unrestricted exact DP: each connected split cuts one tree edge, and vice versa."""
    adjacency: list[list[int]] = [[] for _ in case.bases]
    for u, v in case.factors:
        adjacency[u].append(v)
        adjacency[v].append(u)

    cuts = []
    for u, v in case.factors:
        side = 0
        stack = [(u, v)]
        while stack:
            x, parent = stack.pop()
            side |= 1 << x
            stack.extend((w, x) for w in adjacency[x] if w != parent)
        cuts.append(((1 << u) | (1 << v), side))

    @cache
    def best(support: int) -> Fraction:
        if support & (support - 1) == 0:
            return Fraction(0)
        return case.card(support) + min(
            best(support & side) + best(support & ~side)
            for edge, side in cuts
            if edge & support == edge
        )

    value = best(case.full)
    best.cache_clear()
    return value


def _plan_cost(case: FactorizedCase, plan: _Plan) -> Fraction:
    def evaluate(node: _Plan) -> tuple[int, Fraction]:
        if isinstance(node, int):
            return 1 << node, Fraction(0)
        left, left_cost = evaluate(node[0])
        right, right_cost = evaluate(node[1])
        assert not left & right and crosses(case, left, right), "invalid witness join"
        return left | right, left_cost + right_cost + case.card(left | right)

    mask, cost = evaluate(plan)
    assert mask == case.full, "witness does not cover the graph"
    return cost


def _mask(vertices: tuple[int, ...]) -> int:
    return sum(1 << v for v in vertices)


class CherrySelectorHardnessTests(unittest.TestCase):
    def _assert_budget_and_bits(self, gadget: _Gadget, lists: _Lists) -> None:
        case = gadget.case
        k = len(lists)
        n = len(case.bases)
        width = sum(a[-1] for a in lists)
        self.assertEqual(n, 4 + 2 * sum(map(len, lists)))
        self.assertEqual(len(case.factors), n - 1)
        self.assertEqual(case.floor, 0)
        self.assertTrue(all(b > 0 for b in case.bases))
        self.assertTrue(all(f > 0 for f in case.factors.values()))
        root = case.card(case.full)
        incumbent = _plan_cost(case, gadget.witness((0,) * k))
        self.assertLessEqual(gadget.scale, incumbent)
        self.assertLess(incumbent, 2 * gadget.scale)
        seeds = {gadget.hub, *(s.seed for s in gadget.selectors)}
        self.assertEqual(len(seeds), k + 1)
        self.assertEqual(len({v for edge in seeds for v in edge}), 2 * (k + 1))
        seed_total = sum(case.card(_mask(edge)) for edge in seeds)
        for cap in (gadget.cap, incumbent):
            # All individually affordable pairs form one jointly affordable matching.
            self.assertEqual(case.cheap_edges(cap), seeds)
            self.assertLess(seed_total, cap - root)
        for edge in case.factors.keys() - seeds:
            self.assertGreater(case.card(_mask(edge)), 2 * gadget.scale)

        # Heights multiply/add by at most addition (plus a carry for a sum). Each
        # prefix factor contributes at most 3 primitive widths; the remaining
        # construction, including scaling, contributes at most 32 such widths.
        primitive_bits = (
            32 + 6 * (1 + width).bit_length() + 2 * k + (n + 1).bit_length()
        )
        budget_bits = (3 * n + 32) * primitive_bits

        def height(v: int | Fraction) -> int:
            return max(v.numerator.bit_length(), v.denominator.bit_length())

        encoded = (*case.bases, *case.factors.values(), gadget.cap)
        self.assertLessEqual(max(map(height, encoded)), budget_bits)
        # One common denominator suffices for all paid supports: the product
        # of all edge denominators. Each numerator then has at most 2n−1 factors.
        self.assertLessEqual(height(incumbent), 2 * n * budget_bits + n.bit_length())

    def _assert_early_join_guards(self, gadget: _Gadget) -> None:
        case = gadget.case
        pre_gate = case.full ^ _mask(gadget.gate)
        forbid = 2 * gadget.scale
        for selector in gadget.selectors:
            branch = _mask(selector.seed + selector.arm)
            others = pre_gate ^ branch
            anchor = 1 << selector.seed[0]
            # Completed later prefixes only decrease raw sizes, so full prefixes
            # of the other branches give the smallest charges for these joins.
            self.assertGreater(case.card(branch | (1 << gadget.hub[0])), forbid)
            self.assertGreater(case.card(others | anchor), forbid)
            self.assertGreaterEqual(case.card(others | (1 << gadget.gate[0])), forbid)
            prefix = others | _mask(selector.seed)
            for v, w in zip(selector.arm[::2], selector.arm[1::2]):
                open_block = prefix | (1 << v)
                completed = open_block | (1 << w)
                self.assertGreater(case.card(open_block), forbid)
                self.assertLess(case.card(completed), case.card(prefix))
                prefix = completed

    def _assert_witness_gap(
        self, gadget: _Gadget, choices: tuple[int, ...], total: int
    ) -> Fraction:
        case = gadget.case
        gate_support = _mask(gadget.hub) | (1 << gadget.gate[0])
        local_charge = Fraction(0)
        for blocks, selector in zip(choices, gadget.selectors):
            branch = _mask(selector.seed)
            for v in selector.arm[: 2 * blocks]:
                branch |= 1 << v
                local_charge += case.card(branch)
            gate_support |= branch
        epsilon, target, scale = gadget.epsilon, gadget.target, gadget.scale
        self.assertEqual(local_charge / scale, epsilon * (1 - epsilon * target) * total)
        main = local_charge + case.card(gate_support)
        parabola = (
            1 - (epsilon * target) ** 2 / 2 + (epsilon * (total - target)) ** 2 / 2
        )
        self.assertLess(abs(main / scale - parabola), epsilon**2 / 1000)
        witness = _plan_cost(case, gadget.witness(choices))
        self.assertGreater(witness, main)
        self.assertLess(witness - main, scale * epsilon**2 / 50)
        self.assertEqual(witness < gadget.cap, total == target)
        return witness

    def test_clique_incidence_digits_survive_shifting(self) -> None:
        # Each color chooses id 1 or 2. AB and BC demand equality. AC is
        # either compatible (two cliques) or demands inequality (no clique).
        ids = (1, 2)
        pairs = ((0, 1), (0, 2), (1, 2))
        slots = {
            ij: 5**slot
            for slot, ij in enumerate(
                (i, j) for i in range(3) for j in range(3) if i != j
            )
        }
        for unequal in (False, True):
            edge_lists = [
                [
                    (u, v)
                    for u, v in product(ids, repeat=2)
                    if (u != v) == (unequal and ij == (0, 2))
                ]
                for ij in pairs
            ]
            cliques = {
                vertices
                for vertices in product(ids, repeat=3)
                if all(
                    (vertices[i], vertices[j]) in edges
                    for (i, j), edges in zip(pairs, edge_lists)
                )
            }
            entries = [
                [sum(p * slots[i, j] for j in range(3) if i != j) for p in ids]
                for i in range(3)
            ]
            entries += [
                [(2 - u) * slots[i, j] + (2 - v) * slots[j, i] for u, v in edges]
                for (i, j), edges in zip(pairs, edge_lists)
            ]
            minima = list(map(min, entries))
            lists = tuple(
                tuple(sorted({u - low for u in row}))
                for row, low in zip(entries, minima)
            )
            target = 2 * sum(slots.values()) - sum(minima)
            choices = [choice for choice in product(*lists) if sum(choice) == target]
            self.assertEqual(len(choices), len(cliques))
            self.assertEqual(len(choices), 0 if unequal else 2)
            gadget = _make_gadget(lists, target, bounded_factors=True)
            self._assert_budget_and_bits(gadget, lists)
            # Check every one of the 64 canonical schedules, without assuming
            # a successful optimum search for the full six-selector graph.
            for indices in product(*(range(len(row)) for row in lists)):
                value = sum(row[i] for row, i in zip(lists, indices))
                self._assert_witness_gap(gadget, indices, value)

    def test_small_yes_and_no_match_all_bipartitions(self) -> None:
        lists = ((0, 3), (0,))
        for target, yes in ((3, True), (2, False)):
            with self.subTest(target=target):
                gadget = _make_gadget(lists, target)
                optimum = _bushy_tree_optimum(gadget.case)
                self.assertEqual(optimum, bushy_optimum(gadget.case))
                self.assertEqual(optimum < gadget.cap, yes)
                scaled = _make_gadget(lists, target, bounded_factors=True)
                self.assertTrue(all(0 < f <= 1 for f in scaled.case.factors.values()))
                self.assertEqual(scaled.cap, scaled.scale * gadget.cap)
                self.assertEqual(
                    _bushy_tree_optimum(scaled.case), scaled.scale * optimum
                )
                self._assert_budget_and_bits(scaled, lists)

    def test_multi_option_yes_and_no_match_unrestricted_bushy_dp(self) -> None:
        examples = (
            (((0, 3, 8), (0, 4, 10)), 12, 9),
            (((0, 2, 7), (0, 5, 11), (0, 13)), 25, 23),
        )
        for lists, yes_target, no_target in examples:
            for target, yes in ((yes_target, True), (no_target, False)):
                with self.subTest(k=len(lists), target=target):
                    gadget = _make_gadget(lists, target)
                    self._assert_budget_and_bits(gadget, lists)
                    optimum = _bushy_tree_optimum(gadget.case)
                    self._assert_early_join_guards(gadget)
                    for choices in product(*(range(len(a)) for a in lists)):
                        total = sum(a[i] for a, i in zip(lists, choices))
                        witness = self._assert_witness_gap(gadget, choices, total)
                        self.assertLessEqual(optimum, witness)
                    if yes:
                        self.assertLess(
                            optimum, gadget.cap - 229 * gadget.epsilon**2 / 1000
                        )
                    else:
                        self.assertGreater(
                            optimum, gadget.cap + 249 * gadget.epsilon**2 / 1000
                        )

    def test_large_weights_preserve_encoding_bound_and_attained_budget(self) -> None:
        big = 1 << 257
        lists = ((0, big, 3 * big + 5), (0, big + 9, 2 * big + 15), (0, 4 * big + 1))
        target = 8 * big + 15
        gadget = _make_gadget(lists, target, bounded_factors=True)
        self._assert_budget_and_bits(gadget, lists)
        self._assert_early_join_guards(gadget)
        self._assert_witness_gap(gadget, (2, 1, 1), target)


if __name__ == "__main__":
    unittest.main()
