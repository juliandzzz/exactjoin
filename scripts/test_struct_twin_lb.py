"""Exhaustive small-support and split checks for the structural twin relaxation."""
import random
import unittest
from fractions import Fraction as Q
from itertools import combinations

import proto_struct_twin_lb as st


def product_query(bases, triples, floor=0):
    return st.Query({
        "name": "fixture", "n": len(bases), "base_cards": bases,
        "edges": [(u, v) for u, v, f in triples],
        "edge_selectivities": [f for u, v, f in triples], "card_floor": floor,
    })


def table_query(q, values):
    return st.Query({"name": "table", "n": q.n, "edges": q.edges, "cards": values})


def connected(q, mask):
    reached = {next(st.bits(mask))}
    for _ in range(q.n):
        for i, j in q.edges:
            if i in reached and mask & (1 << j):
                reached.add(j)
            if j in reached and mask & (1 << i):
                reached.add(i)
    return sum(1 << x for x in reached) == mask


def physical(q):
    """Independent exact optimum stratified by cherry count; expose all legal splits."""
    costs, cuts = {}, {}
    for s in range(1, q.full + 1):
        if not connected(q, s):
            continue
        cuts[s] = []
        if not s & (s - 1):
            costs[s] = {0: 0}
            continue
        best = {}
        price = q.card(s)
        for a in range(1, s // 2 + 1):
            b = s ^ a
            if s & a != a or a not in costs or b not in costs:
                continue
            cuts[s].append((a, b))
            for i, x in costs[a].items():
                for j, y in costs[b].items():
                    h = i + j or 1
                    value = x + y + price
                    if h not in best or value < best[h]:
                        best[h] = value
        costs[s] = best
    return costs, cuts


def random_query(rng, index):
    n = rng.randint(2, 8)
    edges = {(rng.randrange(i), i) for i in range(1, n)}
    if index % 5 == 0:
        edges = set(combinations(range(n), 2))
    elif index % 5 == 1:
        half = rng.randint(1, n - 1)
        edges = {(u, v) for u in range(half) for v in range(half, n)}
    elif index % 5 == 2:
        edges = {(0, i) for i in range(1, n)}
    elif index % 5 == 3:
        edges.update(e for e in combinations(range(n), 2) if rng.random() < 0.43)
    values = [Q(1, 13), Q(1, 2), 1, Q(3, 2), 5, 23]
    if index % 3 == 0:
        values.append(0)
    return product_query([rng.choice(values) for _ in range(n)],
                         [(u, v, rng.choice(values)) for u, v in sorted(edges)],
                         rng.choice([0, 0, 1, Q(4, 3)]))


class Relaxation(unittest.TestCase):
    def check_all(self, q):
        exact, cuts = physical(q)
        opt = min(exact[q.full].values())
        layout = st.Layout(q)
        chart = st.bound(q, layout)
        vals = chart.root
        self.assertEqual(st.subset_dp(q), {s: min(row.values()) for s, row in exact.items()})
        self.assertEqual(st.bound(q, st.Layout(q, identity=True)).root["local"], opt)
        keys = {s: layout.project(s) for s in exact}
        self.assertEqual(layout.counts(), (len(exact), len(set(keys.values()))))
        self.assertEqual(set(layout.states()), set(keys.values()))
        self.assertEqual(set(chart.inside), set(keys.values()))
        abstract = {}
        minimum = {}
        for s, key in keys.items():
            minimum[key] = min(q.card(s), minimum.get(key, q.card(s)))
            self.assertLessEqual(chart.inside[key], min(exact[s].values()))
            choices = abstract.setdefault(key, set())
            for a, b in cuts[s]:
                self.assertEqual(key, keys[a] + keys[b])
                choices.add(tuple(sorted((keys[a], keys[b]))))
        charge = st.charges(q, layout, subset_limit=8)
        for key in chart.inside:
            k = layout.decode(key)
            transitions = {tuple(sorted(pair)) for pair in layout.splits(key, k, chart.inside)}
            self.assertEqual(abstract[key], transitions)
            if sum(k) > 1:
                a, b, c = charge(key, k)
                self.assertLessEqual(a, b)
                self.assertLessEqual(b, c)
                self.assertLessEqual(c, minimum[key])
                if q.table is not None or len(layout.groups) == 1:
                    self.assertEqual(c, minimum[key])
        self.assertLessEqual(vals["local"], opt)
        self.assertLessEqual(st.edge_bound(q), opt)
        self.assertGreaterEqual(st.greedy(q), opt)
        if q.table is None and layout.pendants_only:
            self.assertEqual(vals["local"], opt)
        if q.table is None and q.tree:
            self.assertLessEqual(st.leaf_bound(q)[0], opt)
            self.assertEqual(st.tree_reference(q), opt)
        if q.table is None and len(layout.groups) == 1:
            self.assertEqual(st.clique_reference(q), opt)
        if "match" in vals:
            self.assertLessEqual(vals["local"], vals["reuse"])
            self.assertLessEqual(vals["reuse"], vals["match"])
            self.assertLessEqual(vals["match"], opt)
        if max(exact[q.full]) >= 2:
            two = min(v for h, v in exact[q.full].items() if h >= 2)
            self.assertLessEqual(vals["two"], vals.get("two_match", two))
            self.assertLessEqual(vals.get("two_match", 0), two)
        else:
            self.assertNotIn("two", vals)

    def test_240_random_factorized_and_80_explicit(self):
        rng = random.Random(42017)
        for i in range(240):
            with self.subTest(case=i):
                q = random_query(rng, i)
                self.check_all(q)
                if i % 3 == 0:
                    values = {s: Q(rng.randrange(12), rng.randint(1, 6))
                              for s in range(1, q.full + 1) if connected(q, s)}
                    self.check_all(table_query(q, values))

    def test_heterogeneous_adjacent_twin_classes(self):
        # Clique A={0,1}, independent B={2,3}, singleton 4 attached to B.
        q = product_query([7, 3, 19, 0, 1], [(0, 1, 2), (0, 2, 1), (0, 3, Q(1, 13)),
                                             (1, 2, 5), (1, 3, 0), (2, 4, 1), (3, 4, 2)], Q(1, 11))
        self.assertEqual(st.twins(q.adj), ((0, 1), (2, 3), (4,)))
        self.check_all(q)

    def test_active_floor_is_not_recursive(self):
        q = product_query([1, 1, 4], [(0, 1, 0), (1, 2, 2)], 3)
        self.assertEqual(q.card(7), 3)
        self.check_all(q)

    def test_decoupling_can_lose_arbitrarily_much(self):
        for m in (2, 100, 10000):
            q = product_query([1, 1, m], [(0, 1, Q(1, m)), (0, 2, Q(1, m * m))])
            vals = st.bound(q, st.Layout(q)).root
            self.assertEqual(Q(vals["dec"], vals["local"]), Q(2, m + 1))
            self.check_all(q)

    def test_disjoint_reuse_vs_nested_inconsistency(self):
        clique = product_query([1] * 4, [(i, j, 1) for i, j in combinations(range(4), 2)])
        table = {s: 100 for s in range(1, 16)}
        table[3] = 1
        table[15] = 0
        for triple, optimum, match in [(100, 101, 101), (1, 101, 2)]:
            table[13] = triple
            q = table_query(clique, table)
            vals = st.bound(q, st.Layout(q)).root
            self.assertEqual(vals["local"], 2)
            self.assertEqual(vals["match"], match)
            self.assertEqual(vals["two_match"], 101)
            self.assertEqual(st.subset_dp(q)[15], optimum)
            self.check_all(q)

    def test_singleton_and_no_cartesian_products(self):
        self.check_all(product_query([5], [], 7))
        q = product_query([1] * 4, [(0, 1, 1), (0, 2, 1), (0, 3, 1)])
        layout = st.Layout(q)
        self.assertNotIn(layout.project(6), layout.states())
        self.assertNotIn("two", st.bound(q, layout).root)

    def test_star_with_mixed_selectivities_and_ties(self):
        q = product_query([2, 11, 0, 7, 5], [(0, 1, 1), (0, 2, 1), (0, 3, 0), (0, 4, 3)])
        self.check_all(q)
        self.assertEqual(st.bound(q, st.Layout(q)).root["star"], 0)

    def test_signed_potential_telescopes_for_every_abstract_cut(self):
        q = product_query([1, 2, 3, 4], [(0, 1, 1), (0, 2, 1), (1, 2, 1), (2, 3, 1)])
        layout = st.Layout(q)
        chart = st.bound(q, layout)
        shifted = {}

        def psi(key):
            a, b, c = layout.decode(key)
            return -7 * a * b + 3 * a * (a - 1) // 2 - 9 * a * b * c

        for s in sorted(chart.inside):
            if s in layout.leaves:
                shifted[s] = 0
            else:
                shifted[s] = min(chart.charge[s] + shifted[x] + shifted[y] - psi(s) + psi(x) + psi(y)
                                 for x, y in layout.splits(s, layout.decode(s), shifted))
            self.assertEqual(shifted[s] + psi(s), chart.inside[s])

    def test_strict_search_reproduces_reference_under_both_bounds(self):
        rng = random.Random(738)
        for i in range(60):
            q = random_query(rng, i)
            if i % 4 == 2:
                q = table_query(q, {s: rng.randrange(200) for s in st.connected_sets(q.adj, q.full)})
            opt = st.subset_dp(q)[q.full]
            chart = st.bound(q, st.Layout(q))
            for oracle in (None, chart):
                for cap in (opt, opt + 1, st.greedy(q)):
                    value, stats = st.search(q, cap, oracle)
                    self.assertTrue(stats["complete"])
                    self.assertEqual(value, opt)

    def test_sibling_disjointness_and_exact_clique_oracle(self):
        rng = random.Random(812)
        for i in range(20):
            q = random_query(rng, 5 * i)
            cards = st.clique_cards(q)
            for s in range(1, q.full + 1):
                self.assertEqual(cards[s], q.card(s) if s & (s - 1) else 0)
            opt = st.subset_dp(q)[q.full]
            ideal, root_pair = st.clique_diagnostic(q, cards)
            every_pair = st.sibling_cost(q, cards)
            self.assertEqual(ideal, st.bound(q, st.Layout(q)).root["local"])
            self.assertLessEqual(ideal, root_pair)
            self.assertLessEqual(root_pair, every_pair)
            self.assertLessEqual(every_pair, opt)
            if len(set(q.b)) > 1:
                self.assertIsNone(st.clique_reference(q, max_splits=0))

    def test_no_missing_orbit_member_in_explicit_table(self):
        q = product_query([1, 2, 3], [(0, 1, 1), (0, 2, 1)])
        with self.assertRaises(ValueError):
            table_query(q, {1: 1, 2: 2, 4: 3, 3: 2, 7: 6})


    def test_input_rejection(self):
        for edges in ([], [(0, 1, -1)], [(1, 1, 2)], [(0, 1, 1), (1, 0, 1)]):
            with self.assertRaises(ValueError):
                product_query([1, 2], edges)


if __name__ == "__main__":
    unittest.main()
