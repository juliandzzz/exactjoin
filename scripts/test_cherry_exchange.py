"""Check affine cut calculations with exact connected-support costs."""

import unittest
from fractions import Fraction as Q
from itertools import permutations
from math import prod


def card(bases, edges, support):
    return prod(bases[v] for v in support) * prod(
        factor for (u, v), factor in edges.items() if {u, v} <= support
    )


def spine_cost(bases, edges, seed, order):
    support = set(seed)
    value = card(bases, edges, support)
    for v in order:
        support.add(v)
        value += card(bases, edges, support)
    return value


class CherryExchangeTests(unittest.TestCase):
    def test_strict_expansion_does_not_sort_across_releases(self):
        bases = {
            "a": 10,
            "b": 10,
            "m": 90,
            "r": 2,
            "s": 2,
            "A": Q(6, 5),
            "B": Q(11, 10),
        }
        edges = {
            ("a", "b"): Q(101, 1000),
            ("b", "m"): Q(1, 9),
            ("m", "r"): Q(35, 68),
            ("r", "s"): Q(51, 100),
            ("b", "A"): 1,
            ("m", "B"): 1,
        }
        self.assertTrue(
            all(bases[v] * f > 1 for edge, f in edges.items() for v in edge)
        )
        # Contract the fixed rs operand. All orders must schedule m before X and B.
        right = card(bases, edges, {"r", "s"})
        contracted = {v: b for v, b in bases.items() if v not in "rs"} | {"X": right}
        tree = {e: f for e, f in edges.items() if "r" not in e} | {
            ("m", "X"): edges["m", "r"]
        }
        values = {}
        for order in permutations("AmBX"):
            if order.index("m") > min(order.index("B"), order.index("X")):
                continue
            contracted_cost = right + spine_cost(contracted, tree, "ab", order)
            support = set("ab")
            source_cost = card(bases, edges, support) + right
            for v in order:
                support.update("rs" if v == "X" else v)
                source_cost += card(bases, edges, support)
            self.assertEqual(contracted_cost, source_cost)
            values["".join(order)] = source_cost
        self.assertEqual(len(values), 8)
        opt = min(values.values())
        self.assertEqual([o for o in values if values[o] == opt], ["AmXB"])
        self.assertEqual(opt, Q(206353, 500))
        prefix = min(
            c
            for o, c in values.items()
            if not (o.index("A") < o.index("X") < o.index("B"))
        )
        self.assertGreater(prefix, opt)

    def test_two_prefix_coordinates_are_neither_monge_nor_anti_monge(self):
        # Unit seeds and bridge; sorted atomic multipliers. Each prefix index
        # counts operations performed on that side before the bridge.
        left, right = [Q(1, 4)], [Q(1, 2), Q(2)]

        def increments(qs):
            return sum(prod(qs[:j]) for j in range(1, len(qs) + 1))

        table = [
            [
                2
                + increments(left[:i])
                + increments(right[:j])
                + prod(left[:i] + right[:j])
                * (1 + increments(sorted(left[i:] + right[j:])))
                for j in range(3)
            ]
            for i in range(2)
        ]
        self.assertEqual(
            table, [[Q(x, 8) for x in row] for row in [[29, 27, 38], [23, 25, 32]]]
        )
        self.assertEqual(
            [
                table[0][j] + table[1][j + 1] - table[1][j] - table[0][j + 1]
                for j in range(2)
            ],
            [Q(1, 2), Q(-1, 2)],
        )


if __name__ == "__main__":
    unittest.main()
