#!/usr/bin/env python3
"""Exact rational verification tests for Strong NP-Hardness and Subcubic W[1]-Hardness reductions."""

from __future__ import annotations

from fractions import Fraction
from functools import cache
from itertools import combinations, product
import unittest


def exact_tree_cout_dp(
    n: int,
    edges: list[tuple[int, int]],
    bases: list[Fraction],
    selectivities: dict[tuple[int, int], Fraction],
) -> Fraction:
    """Exhaustive root-inclusive C_out over connected splits, with exact arithmetic."""
    neighbors = [[] for _ in range(n)]
    for u, v in edges:
        neighbors[u].append(v)
        neighbors[v].append(u)
    assert len(edges) == n - 1

    # An internal edge cuts any connected mask exactly as it cuts the whole tree.
    cuts: list[tuple[int, int, Fraction]] = []

    def subtree(u: int, parent: int) -> int:
        mask = 1 << u
        for v in neighbors[u]:
            if v != parent:
                side = subtree(v, u)
                cuts.append(((1 << u) | (1 << v), side, selectivities[min(u, v), max(u, v)]))
                mask |= side
        return mask

    full = subtree(0, -1)
    assert full == (1 << n) - 1

    @cache
    def optimum(mask: int) -> Fraction:
        if mask & (mask - 1) == 0:
            return Fraction(0)
        card = Fraction(1)
        for i, base in enumerate(bases):
            if mask & (1 << i):
                card *= base
        splits = []
        for endpoints, side, factor in cuts:
            if mask & endpoints == endpoints:
                card *= factor
                splits.append(optimum(mask & side) + optimum(mask & ~side))
        return card + min(splits)

    return optimum(full)


def build_3part_additive_spider(
    items: list[int], bound: int,
) -> tuple[list[tuple[int, int, int]], list[int], int, int, int]:
    """Return the leg weights, offsets, marker count and weight, and target cost."""
    # Double inputs so all weights and B are even
    p = [2 * x for x in items]
    B = 2 * bound
    k = len(p) // 3
    assert len(p) == 3 * k and sum(p) == k * B
    assert all(B < 4 * x and 2 * x < B for x in p)
    triples = [
        (i, j, r)
        for i, j, r in combinations(range(3 * k), 3)
        if p[i] + p[j] + p[r] == B
    ]
    m = len(triples)
    K = 10 * B
    R = 2 * K
    W = 3 * K + B
    L = 10 * (m + 1)

    leg_weights: list[tuple[int, int, int]] = []
    for i, j, r in triples:
        w = tuple(sorted((K + p[i], K + p[j], K + p[r])))
        leg_weights.append(w)

    def suffix_vec(vals: list[int]) -> list[int]:
        # 1-indexed t in 1..W stored at index t-1
        return [sum(1 for x in vals if x >= t) for t in range(1, W + 1)]

    u_legs = [suffix_vec(list(w)) for w in leg_weights]
    u_orig = suffix_vec([K + x for x in p])
    v_full = [1] * W
    b_mark = [L if t <= R else 0 for t in range(1, W + 1)]
    c0 = [b_mark[t] + sum(u_legs[i][t] for i in range(m)) for t in range(W)]
    c_star = [c0[t] - u_orig[t] + k * v_full[t] for t in range(W)]
    assert all(x >= 0 for x in c_star)

    def F_val(c: list[int]) -> int:
        return sum(x * (x + 1) // 2 for x in c)

    D_legs = [
        sum(c_star[t] * (u_legs[i][t] - v_full[t]) for t in range(W))
        for i in range(m)
    ]
    a_legs = []
    for i in range(m):
        w1, w2, w3 = leg_weights[i]
        num = D_legs[i] - 2 * w2 - w3
        assert num >= 0 and num % 2 == 0
        a_legs.append(num // 2)

    A_star = F_val(c_star) + sum(c_star[t] * (c0[t] - c_star[t]) for t in range(W))
    return leg_weights, a_legs, L, R, A_star


def build_near_one_multiplicative(
    n: int,
    parent: list[int],
    a_vals: list[int],
    w_vals: list[int],
) -> tuple[int, list[tuple[int, int]], list[Fraction], dict[tuple[int, int], Fraction]]:
    """Near-one linearization with M = 16 * n * (Z + 1)^2."""
    Z = sum(a_vals[v] + abs(w_vals[v]) for v in range(n))
    M = 16 * n * (Z + 1) ** 2
    edges = []
    bases = [Fraction(M + a_vals[v]) for v in range(n)]
    sels: dict[tuple[int, int], Fraction] = {}
    for v in range(1, n):
        p = parent[v]
        e = (p, v) if p < v else (v, p)
        edges.append(e)
        f = Fraction(M + w_vals[v], M * (M + a_vals[v]))
        assert Fraction(0) < f <= Fraction(1)
        sels[e] = f
    return M, edges, bases, sels


def build_subcubic_w1_instance(
    lists: list[list[int]],
    target: int,
) -> tuple[int, list[tuple[int, int]], list[Fraction], dict[tuple[int, int], Fraction], Fraction]:
    """Hub-split Delta <= 3 upgrade of Theorem thm:w1-hard (unscaled coordinates)."""
    k = len(lists)
    norm_lists = [sorted(set(x - min(L) for x in L)) for L in lists]
    T = target - sum(min(L) for L in lists)
    W = sum(max(L) for L in norm_lists)
    # Vertices: hub ports u0=0, v1..vk (1..k), s0 (k+1), g1 (k+2), g2 (k+3),
    # then for each selector i: u_i, s_i, and 2*(|L_i|-1) block vertices.
    n = (k + 1) + 3 + sum(2 + 2 * (len(L) - 1) for L in norm_lists)
    eps = Fraction(1, 1000 * (1 + W) ** 3)
    alpha = eps * (1 - eps * T)
    r = Fraction(1, 4)
    Q = Fraction(1000 * (n + 1) * (4 ** k), 1) / (eps ** 2)
    H = Fraction(4 ** k, 1) / Q
    x = eps / (100 * Q)
    gamma = (eps ** 2) / (1000 * (n + 1) * (1 + 200 * Q * W))

    # First collect all pendant/gate multipliers q to choose B
    qs = [Q, gamma]
    block_qs: list[list[tuple[Fraction, Fraction]]] = []
    for L in norm_lists:
        p_prev = Fraction(1)
        sel_blocks = []
        for j in range(1, len(L)):
            delta = L[j] - L[j - 1]
            t = 1 - eps * delta + (eps * delta) ** 2 / 2
            c = alpha * delta / (x * p_prev)
            a = c - t
            b = t / a
            sel_blocks.append((a, b))
            qs.extend([a, b])
            p_prev *= t
        block_qs.append(sel_blocks)

    max_q = max(qs)
    min_q = min(qs)
    # Ceil integer B
    B_frac = 100 * (1 + Q + max_q + Fraction(1, 1) / min_q)
    B = int(B_frac.numerator // B_frac.denominator) + 1

    edges: list[tuple[int, int]] = []
    bases = [Fraction(B)] * n
    sels: dict[tuple[int, int], Fraction] = {}

    def add_edge(u: int, v: int, f: Fraction) -> None:
        e = (u, v) if u < v else (v, u)
        edges.append(e)
        sels[e] = f

    # Hub port path: 0 - 1 - ... - k (internal f = 1/B so q = 1)
    for j in range(k):
        add_edge(j, j + 1, Fraction(1, B))
    # Seed s0 attached to u0=0; gate g1-g2 attached to vk=k
    s0, g1, g2 = k + 1, k + 2, k + 3
    bases[s0] = Fraction(1)
    add_edge(0, s0, H / B)
    add_edge(k, g1, Q / B)
    add_edge(g1, g2, gamma / B)

    cur = k + 4
    for idx, sel_blocks in enumerate(block_qs):
        port = idx + 1  # v_{idx+1}
        u_i = cur
        s_i = cur + 1
        cur += 2
        bases[s_i] = Fraction(1)
        add_edge(port, u_i, r / x)
        add_edge(u_i, s_i, x / B)
        prev = u_i
        for a, b in sel_blocks:
            va, vb = cur, cur + 1
            cur += 2
            add_edge(prev, va, a / B)
            add_edge(va, vb, b / B)
            prev = vb
    assert cur == n

    # Verify max degree <= 3
    deg = [0] * n
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
    assert max(deg) <= 3, f"max degree {max(deg)} > 3"

    U = Fraction(1) - (eps * T) ** 2 / 2 + (eps ** 2) / 4
    return n, edges, bases, sels, U


def additive_optimum(
    legs: list[tuple[int, int, int]], offsets: list[int], markers: int, marker_weight: int,
) -> int:
    """Enumerate all four interval partitions per leg and order spine jobs by weight."""
    choices = []
    assert len(legs) == len(offsets)
    for (x, y, z), a in zip(legs, offsets):
        assert x <= y <= z
        choices.append((
            (0, (x, y, z)),
            (a + y, (x + y, z)),
            (a + z, (x, y + z)),
            (2 * a + 2 * y + z, (x + y + z,)),
        ))

    def cost(plan: tuple) -> int:
        jobs = [marker_weight] * markers
        local = 0
        for charge, weights in plan:
            local += charge
            jobs.extend(weights)
        jobs.sort(reverse=True)
        return local + sum(rank * weight for rank, weight in enumerate(jobs, 1))

    # Sorting relaxes the precedence of (x+y, z). Certify a minimizing plan
    # whose legs are already ordered, so a stable sort gives a feasible spine.
    best = min(product(*choices), key=cost)
    assert all(list(weights) == sorted(weights) for _, weights in best)
    return cost(best)


class TestStrongAndSubcubicHardness(unittest.TestCase):
    def test_3partition_additive_yes_and_no(self) -> None:
        # B=35. YES: (9,9,17), (10,10,15), (11,12,12). Every NO triple needs the sole 11.
        for items, m, expected_yes in [
            ([9, 9, 10, 10, 11, 12, 12, 15, 17], 5, True),
            ([9, 9, 9, 10, 11, 14, 14, 14, 15], 6, False),
        ]:
            legs, offsets, count, weight, target = build_3part_additive_spider(items, 35)
            self.assertEqual(len(legs), m)
            best_cost = additive_optimum(legs, offsets, count, weight)
            if expected_yes:
                self.assertEqual(best_cost, target)
            else:
                self.assertGreaterEqual(best_cost, target + 1)

    def test_near_one_exact_dp_spider_and_subcubic_port_path(self) -> None:
        # Small synthetic additive spider (hub 0, 2 legs of length 3, 2 markers = 9 vertices)
        # Verify exact multiplicative C_out DP agrees with (n-1)*M + A_opt within < 1/4
        # BOTH on the spider AND on its Delta <= 3 port-path replacement!
        # Spider: hub 0; leg1: 1-2-3 (a=40,40,0, w=20,22,24); leg2: 4-5-6 (a=30,30,0, w=18,22,26); markers 7,8 (w=40,40)
        n_sp = 9
        parent_sp = [-1, 0, 1, 2, 0, 4, 5, 0, 0]
        a_sp = [0, 40, 40, 0, 30, 30, 0, 0, 0]
        w_sp = [0, 20, 22, 24, 18, 22, 26, 40, 40]
        M_sp, edges_sp, bases_sp, sels_sp = build_near_one_multiplicative(n_sp, parent_sp, a_sp, w_sp)
        opt_mult_sp = exact_tree_cout_dp(n_sp, edges_sp, bases_sp, sels_sp)
        best_add = additive_optimum([(20, 22, 24), (18, 22, 26)], [40, 30], 2, 40)
        err_sp = opt_mult_sp - ((n_sp - 1) * M_sp + best_add)
        self.assertGreaterEqual(err_sp, Fraction(0))
        self.assertLess(err_sp, Fraction(1, 4))

        # Now replace hub 0 by s=4 port path p0-p1-p2-p3 (indices 0,1,2,3), attaching leg1@p0, leg2@p1, m1@p2, m2@p3
        # Total n_sub = 12, max degree = 3!
        s = 4
        P = best_add + 1
        n_sub = 12
        parent_sub = [-1, 0, 1, 2, 0, 4, 5, 1, 7, 8, 2, 3]
        a_sub = [(s - 1) * P] * s + [40, 40, 0, 30, 30, 0, 0, 0]
        w_sub = [0] + [-P] * (s - 1) + [20, 22, 24, 18, 22, 26, 40, 40]
        M_sub, edges_sub, bases_sub, sels_sub = build_near_one_multiplicative(n_sub, parent_sub, a_sub, w_sub)
        # Verify max degree <= 3
        deg = [0] * n_sub
        for u, v in edges_sub:
            deg[u] += 1
            deg[v] += 1
        self.assertLessEqual(max(deg), 3)
        opt_mult_sub = exact_tree_cout_dp(n_sub, edges_sub, bases_sub, sels_sub)
        A_port = P * (s - 1) * (s - 2) // 2
        err_sub = abs(opt_mult_sub - ((n_sub - 1) * M_sub + A_port + best_add))
        self.assertLess(err_sub, Fraction(1, 4))

    def test_subcubic_w1_hub_split_exact_dp(self) -> None:
        # k=2, L1={0,1}, L2={0,3}: reachable sums are {0, 1, 3, 4}; T=1,3,4 YES, T=2 NO
        for target, expected_yes in [(1, True), (2, False), (3, True), (4, True)]:
            n, edges, bases, sels, U = build_subcubic_w1_instance([[0, 1], [0, 3]], target)
            self.assertEqual(n, 14)
            opt = exact_tree_cout_dp(n, edges, bases, sels)
            if expected_yes:
                self.assertLess(opt, U, f"T={target} should be < U")
            else:
                self.assertGreater(opt, U, f"T={target} should be > U")


if __name__ == "__main__":
    unittest.main()
