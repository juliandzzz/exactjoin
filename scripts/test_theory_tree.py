"""Exact falsifiers for the tree-search reduction and the exponential state family."""

from fractions import Fraction
from functools import cache
from itertools import product
from math import prod
import unittest


def popcount(mask):
    return bin(mask).count("1")


def tree_plans(n, edges):
    """All connected binary cut trees, up to left/right exchange, as internal masks."""
    adjacency = [0] * n
    for u, v in edges:
        adjacency[u] |= 1 << v
        adjacency[v] |= 1 << u

    @cache
    def trees(mask):
        if popcount(mask) == 1:
            return ((),)
        result = []
        for u, v in edges:
            if not (mask >> u & mask >> v & 1):
                continue
            left, todo = 1 << u, 1 << u
            while todo:
                bit = todo & -todo
                todo ^= bit
                more = adjacency[bit.bit_length() - 1] & mask & ~left & ~(1 << v)
                todo |= more
                left |= more
            for a in trees(left):
                for b in trees(mask ^ left):
                    result.append((mask,) + a + b)
        return tuple(result)

    return trees((1 << n) - 1)


class TestBudgetTheory(unittest.TestCase):
    def test_expanding_is_not_linear(self):
        plans = tree_plans(4, [(0, 1), (1, 2), (2, 3)])
        cost = lambda p: sum(2 ** popcount(m) for m in p)
        linear = [p for p in plans if sum(popcount(m) == 2 for m in p) == 1]
        self.assertEqual((min(map(cost, plans)), min(map(cost, linear))), (24, 28))

    def test_tree_search_perturbation(self):
        # All increasing rooted trees on five vertices; tied, zero and asymmetric weights.
        n = 5
        for parents in product(*(range(v) for v in range(1, n))):
            plans = tree_plans(n, [(p, v) for v, p in enumerate(parents, 1)])
            for weights in [(0, 1, 2, 3, 5), (9, 0, 0, 0, 0), (1,) * n]:
                den = 8 * n * (1 + sum(weights)) ** 2
                card, linear = {}, {}
                for m in {s for p in plans for s in p}:
                    ws = [w for v, w in enumerate(weights) if m >> v & 1]
                    card[m] = den * prod(Fraction(den + w, den) for w in ws)
                    linear[m] = sum(ws)
                opt = min(sum(linear[s] for s in p) for p in plans)
                costs = []
                for p in plans:
                    value = sum(card[s] for s in p)
                    wpl = sum(linear[s] for s in p)
                    err = value - (n - 1) * den - wpl
                    self.assertLessEqual(0, err)
                    self.assertLess(err, Fraction(1, 2))
                    costs.append((value, wpl))
                self.assertEqual(min(costs)[1], opt)

    def test_numeric_suffix_under_nonpositive_core_join_ranks(self):
        # Both core pairs cost 4; the intervening edge and heavy pairs cost >=32.
        # A forced 4,1/2 precedence pair normalizes to one rank-positive block.
        n = 7
        core = 15
        edges = [(0, 1), (1, 2), (2, 3), (1, 4), (4, 5), (2, 6)]
        plans = tree_plans(n, edges)
        for q4, q5, q6 in [(4, Fraction(1, 2), 2), (1, 2, 3), (2, 2, 1)]:
            factors = [Fraction(1, 1024), Fraction(1, 64), Fraction(1, 1024),
                       Fraction(q4, 64), Fraction(q5, 64), Fraction(q6, 64)]
            @cache
            def value(mask):
                return 64 ** popcount(mask) * prod(
                    f for (u, v), f in zip(edges, factors) if mask >> u & mask >> v & 1
                )
            def cost(plan):
                return sum(map(value, plan))
            tail = min(cost(p) for p in plans if core in p)
            cheap = [e for e in edges if value(sum(1 << v for v in e)) < tail - value(127)]
            self.assertEqual(cheap, [edges[0], edges[2]])
            self.assertEqual(min(map(cost, plans)), tail)

    def test_opposing_prefix_decisions(self):
        # After the two cheap endpoint pairs, early contractions anti-coordinate.
        x = Fraction(3, 5)
        q = Fraction(1, 2)
        def cost(i, j):
            a, b = x * q**i, x * q**j
            root = a * b
            return 2*x + i*a + j*b + sum(root*q**t for t in range(3-i-j))
        self.assertEqual([[cost(i, j) * 100 for j in (0, 1)] for i in (0, 1)],
                         [[183, 177], [177, 189]])

    def test_broom_active_core_and_states(self):
        # Center 0, cheap leaf 1; regular arm 0-2-3, plus r free leaves.
        for r in range(1, 5):
            n = r + 4
            edges = [(0, 1), (0, 2), (2, 3)] + [(0, j) for j in range(4, n)]
            m = n + 1
            card = lambda s: 1 if s & 2 else m
            plans = tree_plans(n, edges)
            u = min(sum(map(card, p)) for p in plans)
            cheap = [e for e in edges if card(sum(1 << v for v in e)) < u - 1]
            self.assertEqual((u, cheap), (n - 1, [(0, 1)]))
            # Enumerate reachable masks of the unique nonsingleton component
            # by legal top-down peels. The fixed four-vertex arm remains intact.
            full = (1 << n) - 1
            stack, visited = [full], {full}
            while stack:
                s = stack.pop()
                t = n - popcount(s)
                self.assertEqual(card(s), 1)
                self.assertLess(t, u - 1)  # g+h=t, strictly before goal
                for v in range(4, n):
                    child = s & ~(1 << v)
                    if child != s and child not in visited:
                        self.assertTrue(any(0 in e and v in e for e in edges))
                        visited.add(child)
                        stack.append(child)
            self.assertEqual(len(visited), 2 ** r)


if __name__ == "__main__":
    unittest.main()
