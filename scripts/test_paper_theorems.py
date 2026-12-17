"""Independent exact oracles for the four paper upgrades. No solver or Lean dependencies."""

from __future__ import annotations

import unittest
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, permutations, product
from math import ceil, prod
from random import Random


def mask(vertices):
    return sum(1 << v for v in vertices)


def vertices(s):
    while s:
        bit = s & -s
        yield bit.bit_length() - 1
        s ^= bit


def size(s):
    return bin(s).count("1")  # The repository also runs on Python 3.9.


def factors(bases, edges, floor=0):
    """Use induced edges, including chords, and clamp the raw product only once."""
    internal = [(mask(e), f) for e, f in edges.items()]

    def card(s):
        raw = prod(bases[v] for v in vertices(s))
        raw *= prod(f for e, f in internal if s & e == e)
        return max(floor, raw)

    return card


def profile_dp(n, edges, card, key=lambda s: s):
    """Enumerate all physical cuts. Optionally forget identities *before* minimizing.

    Quotient charges and projected cuts are independent minima/unions. This lets
    the same oracle expose both reusing one representative and non-nesting.
    The result gives the minimum in every achievable exact cherry-count bin.
    """
    full = (1 << n) - 1
    adjacency = [0] * n
    for i, j in edges:
        adjacency[i] |= 1 << j
        adjacency[j] |= 1 << i
    labels, price = {}, {}
    rows = defaultdict(set)
    for s in range(1, full + 1):
        state = key(s)
        if s & (s - 1) == 0:
            labels[s] = state
            price[state] = 0
            continue
        left = (s - 1) & s
        while left > (right := s ^ left):
            if left in labels and right in labels:
                if any(adjacency[v] & right for v in vertices(left)):
                    rows[state].add((labels[left], labels[right]))
                    labels[s] = state
            left = (left - 1) & s
        if s in labels:
            c = card(s)
            price[state] = min(price.get(state, c), c)

    @cache
    def solve(state):
        if not rows[state]:
            return {0: 0}
        costs = {}
        for l, r in rows[state]:
            for i, x in solve(l).items():
                for j, y in solve(r).items():
                    h = i + j or 1
                    value = x + y + price[state]
                    costs[h] = min(costs.get(h, value), value)
        return costs

    return solve(labels[full])


def counts(*classes):
    blocks = [mask(group) for group in classes]
    pooled = sum(blocks)
    return lambda s: (s & ~pooled, *(size(s & h) for h in blocks))


def matching(edges, card=lambda s: 0, budget=1):
    """Maximum matching with strict budget, or ordinary matching by default."""
    pairs = [mask(e) for e in edges]

    def visit(start, used, remaining):
        best = 0
        for i in range(start, len(pairs)):
            e = pairs[i]
            if not used & e and card(e) < remaining:
                best = max(best, 1 + visit(i + 1, used | e, remaining - card(e)))
        return best

    return visit(0, 0, budget)


def tree_optima(parent, charges):
    """Unrestricted tree DP. Each coordinate has its own independent minimizing split."""
    sides = [1 << i for i in range(len(parent))]
    cuts = []
    for v in range(len(parent) - 1, 0, -1):
        cuts.append((mask((v, parent[v])), sides[v]))
        sides[parent[v]] |= sides[v]
    zero = (0,) * len(charges(1))

    @cache
    def solve(s):
        if s & (s - 1) == 0:
            return zero
        splits = [(solve(s & side), solve(s & ~side))
                  for edge, side in cuts if s & edge == edge]
        return tuple(c + min(l[i] + r[i] for l, r in splits)
                     for i, c in enumerate(charges(s)))

    result = solve(sides[0])
    solve.cache_clear()
    return result


# Two unary YES/NO pairs: the NO cases have only even items and an odd target.
PARTITIONS = (
    (15, (4, 5, 6) * 2, True),
    (15, (4, 4, 4, 6, 6, 6), False),
    (21, (6, 7, 8) * 2, True),
    (21, (6, 6, 6, 8, 8, 8), False),
)


def to_nmts(items, bound):
    k = len(items) // 3
    x = items + (0,) * (k * bound - len(items))
    return x, tuple(range(bound)) * k, tuple(range(1, bound + 1)) * k


def numerical_matching(x, y, b):
    """Match multisets directly, suppressing the many interchangeable zero items."""
    source, target = Counter(y), Counter(b)

    def search(steps):
        if not steps:
            return +source == +target
        # Some surplus source must take a positive step; zero loops cannot use it up.
        start = next(v for v in source if source[v] > target[v])
        for step in set(steps):
            end = start + step
            if target[end]:
                source[start] -= 1
                target[end] -= 1
                rest = list(steps)
                rest.remove(step)
                if search(rest):
                    return True
                target[end] += 1
                source[start] += 1
        return False

    return search([p for p in x if p])


def suffix(jobs, limit):
    freq = Counter(jobs)
    count = len(jobs)
    result = []
    for t in range(limit):
        count -= freq[t]
        result.append(count)
    return result


def spider(x, y, b, bound):
    """Tangent-pricing construction on all indexed pairs, no marker leaves."""
    n = len(x)
    k = bound + 1
    xs = [k + v for v in x]
    ys = [3 * k + v for v in y]
    ws = [4 * k + v for v in b]
    c0 = suffix((xs + ys) * n, 6 * k)
    star = suffix((xs + ys) * (n - 1) + ws, 6 * k)
    # Write twice the half-integral inner products so integrality is tested.
    tangent = [2 * c + 1 for c in star]
    target = Q(sum(c * (c + 1) + d * (z - c)
                   for z, c, d in zip(c0, star, tangent)), 2)
    prefix = [0]
    for d in tangent:
        prefix.append(prefix[-1] + d)
    legs = []
    for u, v in product(xs, ys):
        saving = Q(prefix[u] + prefix[v] - prefix[u + v], 2)
        legs.append((u, v, saving - v))
    return legs, star, target


def additive_score(legs, bundled):
    jobs, local = [], 0
    for i, (x, y, a) in enumerate(legs):
        if i in bundled:
            local += a + y
            jobs.append(x + y)
        else:
            jobs.extend((x, y))
    cost = local + sum(i * z for i, z in enumerate(sorted(jobs, reverse=True), 1))
    return jobs, cost


class DiameterFourTests(unittest.TestCase):
    def check_spider(self, nmts, bound):
        legs, star, target = spider(*nmts, bound)
        n, k = len(nmts[0]), bound + 1
        self.assertEqual(len(legs), n * n)
        self.assertEqual(star[0], 2 * n * n - n)
        self.assertEqual(target.denominator, 1)
        self.assertEqual(sum(star), sum(u + v for u, v, _ in legs))
        for u, v, a in legs:
            self.assertTrue(k <= u < 2 * k and 3 * k <= v < 4 * k)
            self.assertEqual(a.denominator, 1)
            self.assertGreaterEqual(a + v, n * (n - 1) * k)
            self.assertGreater(n * (n - 1) * k, v)
        return [(u, v, int(a)) for u, v, a in legs], star, int(target)

    def test_partition_to_numerical_matching(self):
        for bound, items, yes in PARTITIONS:
            with self.subTest(items=items):
                self.assertTrue(all(bound < 4 * p and 2 * p < bound for p in items))
                self.assertEqual(sum(items), 2 * bound)
                self.assertEqual(any(sum(a) == bound for a in combinations(items, 3)), yes)
                nmts = to_nmts(items, bound)
                self.assertEqual(tuple(map(len, nmts)), (2 * bound,) * 3)
                self.assertEqual(numerical_matching(*nmts), yes)
                legs, star, target = self.check_spider(nmts, bound)
                # Explicit full-size certificates, including the NO optimum:
                # the two NO paths end at B-1 and B+1 instead of B twice. The
                # squared suffix distance is 2, the smallest nonzero value
                # since the signed differences sum to zero. Fill by zero loops.
                groups = ((0, 1, 2), (3, 4, 5)) if yes else ((0, 1, 3), (2, 4, 5))
                x, y, _ = nmts
                slots = defaultdict(list)
                for j, start in enumerate(y):
                    slots[start].append(j)
                chosen = set()
                for group in groups:
                    start = 0
                    for i in group:
                        chosen.add(i * len(y) + slots[start].pop())
                        start += x[i]
                remaining = [j for indices in slots.values() for j in indices]
                chosen.update(i * len(y) + j for i, j in enumerate(remaining, len(items)))
                self.assertEqual(len(chosen), len(x))
                jobs, cost = additive_score(legs, chosen)
                c = suffix(jobs, len(star))
                self.assertEqual(sum((z - t) ** 2 for z, t in zip(c, star)), 2 * int(not yes))
                self.assertEqual(cost, target + int(not yes))

    def test_all_bundles_and_unrestricted_spider_and_port_optima(self):
        # A full unary YES instance and a tiny standalone NMTS NO instance.
        # Both have nine legs: 19 vertices or 27 after the subcubic replacement.
        cases = [(3, to_nmts((1, 1, 1), 3), True),
                 (4, ((0, 0, 3), (0, 1, 2), (2, 2, 2)), False)]
        for bound, nmts, yes in cases:
            with self.subTest(nmts=nmts):
                x, y, b = nmts
                self.assertEqual(any(sorted(u + v for u, v in zip(x, order)) == sorted(b)
                                     for order in permutations(y)), yes)
                legs, star, target = self.check_spider(nmts, bound)
                costs = []
                for subset in range(1 << len(legs)):
                    jobs, charge = additive_score(legs, set(vertices(subset)))
                    c = suffix(jobs, len(star))
                    self.assertEqual(2 * (charge - target), sum((z - t) ** 2 for z, t in zip(c, star)))
                    costs.append(charge)
                self.assertEqual(min(costs) == target, yes)
                self.assertGreaterEqual(min(costs), target + int(not yes))
                for split in (False, True):
                    self.check_near_one(legs, target, min(costs), split, yes)

    def check_near_one(self, legs, target, optimum, split, yes):
        s = len(legs) if split else 1
        penalty = target + 1
        ports = (s - 1) * (s - 2) * penalty // 2
        parent = list(range(-1, s - 1))
        a, w = [(s - 1) * penalty] * s, [0] + [-penalty] * (s - 1)
        for j, (u, v, top) in enumerate(legs):
            parent.extend((j if split else 0, len(parent)))
            a.extend((top, 0))
            w.extend((u, v))
        n = len(parent)
        degrees = Counter(parent[1:]) + Counter(range(1, n))
        self.assertEqual(max(degrees.values()), 3 if split else len(legs))
        z = sum(a) + sum(map(abs, w))
        m = 16 * n * (z + 1) ** 2
        bases = [m + t for t in a]
        self.assertTrue(all(isinstance(t, int) and t >= 1 for t in bases))
        numerators = [0]
        for i in range(1, n):
            f = Q(m + w[i], m * bases[i])
            self.assertTrue(0 < f <= 1)
            self.assertEqual(bases[i] * f, 1 + Q(w[i], m))
            numerators.append(int(m * bases[i] * f))

        # A common exact denominator avoids Fraction gcds at every tree cut.
        scale = m ** (n - 1)

        @cache
        def support(support_mask):
            # Labels increase away from the root, so the largest is a leaf.
            v = support_mask.bit_length() - 1
            smaller = support_mask ^ (1 << v)
            if not smaller:
                return a[v], scale * bases[v]
            additive, raw = support(smaller)
            self.assertEqual(raw % m, 0)
            return additive + w[v], (raw // m) * numerators[v]

        def charges(support_mask):
            additive, raw = support(support_mask)
            error = raw - (m + additive) * scale
            self.assertGreaterEqual(additive, 0)
            self.assertLess(16 * n * abs(error), 3 * scale)
            return additive, raw, -error, error

        add, scaled, negative_max, minimum = tree_optima(parent, charges)
        support.cache_clear()
        self.assertLess(4 * max(-negative_max, -minimum), scale)  # all plans, not only optima
        self.assertEqual(add, ports + optimum)
        baseline = (n - 1) * m + ports + target
        delta = Q(scaled, scale) - baseline
        self.assertLess(abs(delta - (optimum - target)), Q(1, 4))
        self.assertTrue(delta < Q(1, 4) if yes else delta > Q(3, 4))
        self.assertEqual(delta < Q(1, 2), yes)
        eta = Q(1, 8 * (baseline + 1))
        self.assertLess((1 + eta) * (baseline + Q(1, 4)), baseline + Q(1, 2))


class FloorPhaseTests(unittest.TestCase):
    def test_seed_block_hinges_against_unrestricted_optimum(self):
        for bound, items, yes in PARTITIONS:
            with self.subTest(items=items):
                self.check_floor(bound, items, yes)

    def test_two_markers_including_reversed_marker_order(self):
        # Eleven arms: compare all normalized schedules via the subset DP.
        self.check_floor(15, (4, 5, 6) * 3, True)
        self.check_floor(15, (4, 4, 4, 6, 6, 6, 4, 5, 6), False)

    def check_floor(self, bound, items, yes):
        k, total = len(items) // 3, sum(items)
        eps = Q(1, 128 * k * (total + 1) ** 2)
        alpha = 128 * k**2 / eps
        n, h = 4 * k - 1, 128 * k**2 * total
        m = 16 * (n + 2) * (h + 1) ** 2
        arms = [(alpha * eps * p, 1 + eps * p) for p in items]
        markers = [(1 + eps * j * bound) / 2 for j in range(1, k)]
        arms.extend((1 / y, 1 + 1 / alpha) for y in markers)
        self.assertEqual(len(arms), n)
        self.assertEqual(alpha.denominator, 1)
        parent = [-1, 0, 1]  # center, seed, dummy
        edges = {(0, 1): Q(1, 2 * m**2), (1, 2): Q(1, m)}
        for a, t in arms:
            self.assertTrue(1 < t <= a <= h)
            v = len(parent)
            parent.extend((0, v))
            edges[0, v] = a / m
            edges[v, v + 1] = t / (a * m)
        bases = [m] * len(parent)
        self.assertEqual(len(parent), 1 + 2 * (n + 1))
        self.assertTrue(isinstance(m, int) and m > 0)
        self.assertTrue(all(0 < f <= 1 for f in edges.values()))
        self.assertEqual(m**2 * edges[0, 1], Q(1, 2))
        self.assertEqual(m * edges[1, 2], 1)
        card = factors(bases, edges, 1)
        full = (1 << len(parent)) - 1
        self.assertEqual(card(full), 1)
        final = Q(1, 2) * prod(t for _, t in arms)
        baseline = 2 + n + alpha * (final - Q(1, 2)) + sum(1 - y for y in markers)
        grid = eps / 64
        rounded = ceil(baseline / grid) * grid
        cap = rounded + eps / 8
        self.assertTrue(0 <= rounded - baseline < grid)
        self.assertTrue(eps / 128 < cap - baseline < eps / 5)
        self.assertLessEqual(cap.denominator, 64 / eps)
        self.assertLess(cap, 2 + n * (h + 1))
        self.assertLess(2 + n * (h + 1), Q(m, h))
        for edge in edges:
            if edge != (0, 1):
                self.assertGreater(card(mask(edge)), Q(m, h))
        self.assertEqual(matching(edges, card, cap - card(full)), 1)

        self.check_normalization(arms)
        # All permutations via subset DP. Track each reachable prefix product,
        # including prefixes with markers out of their intended order.
        count = 1 << n
        raw = [Q(1, 2)] * count
        best = {0: Q(2)}
        slopes = [t - 1 for _, t in arms]
        self.assertLessEqual(sum(slopes), eps * (total + 1))
        self.assertLess(eps * (total + 1), Q(1, 4))
        for s in range(count):
            x = raw[s]
            self.assertTrue(Q(1, 2) <= x < 1)
            z = sum(slopes[i] for i in vertices(s))
            self.assertTrue(0 <= 2 * x - 1 - z <= z**2)
            amount = sum(p for i, p in enumerate(items) if s & (1 << i))
            err = x - (1 + eps * amount) / 2
            self.assertTrue(0 <= err <= (k / alpha + (eps * (total + 1)) ** 2) / 2 <= eps / (128 * k))
            for i, (a, t) in enumerate(arms):
                nxt = s | (1 << i)
                if nxt == s:
                    continue
                raw[nxt] = x * t
                self.assertLess(raw[nxt], 1)
                peak = max(1, a * x)
                if i < len(items):
                    self.assertGreater(a * x, 1)
                    self.assertEqual(peak, alpha * (raw[nxt] - x))
                else:
                    y = markers[i - len(items)]
                    self.assertTrue(Q(1, 2) < y <= Q(2, 3))
                    self.assertEqual(alpha * (raw[nxt] - x), x)
                    loss = peak - x - (1 - y)
                    self.assertTrue(abs(x - y) / 2 <= loss <= abs(x - y))
                    if amount != (i - len(items) + 1) * bound:
                        self.assertGreater(loss, eps / 5)
                value = best[s] + peak + 1
                best[nxt] = min(best.get(nxt, value), value)
        self.assertEqual(raw[-1], final)
        optimum = best[count - 1]
        if k == 2:  # 17 vertices, unrestricted physical DP on all four fixtures
            self.assertEqual(tree_optima(parent, lambda s: (card(s),)), (optimum,))
        self.assertTrue(optimum < cap if yes else optimum > cap + eps / 20)
        if yes:
            # These YES fixtures list triples consecutively; separate by markers.
            order = []
            for i in range(k):
                order.extend(range(3 * i, 3 * i + 3))
                if i < k - 1:
                    order.append(len(items) + i)
            cost = Q(2)
            x = Q(1, 2)
            for i in order:
                a, t = arms[i]
                cost += max(1, a * x) + max(1, x * t)
                x *= t
            self.assertEqual(x, final)
            self.assertTrue(optimum <= cost < cap)
            self.assertTrue(0 <= cost - baseline <= eps / 128)
            eta = eps / (40 * (cap + 1))
            self.assertLess((1 + eta) * cost, cap)
        else:
            self.assertGreater(optimum - baseline, eps / 5)

    def check_normalization(self, arms):
        # Signed arm numbers denote tops (+) and tips (-); zero is the dummy.
        multipliers = {0: 1}
        for i, (a, t) in enumerate(arms, 1):
            multipliers[i], multipliers[-i] = a, t / a

        def products(order):
            x, values = Q(1, 2), []
            for job in order:
                x *= multipliers[job]
                values.append(x)
            return values

        rng = Random(107)
        tops = list(range(1, len(arms) + 1))
        for trial in range(20):
            if trial == 0:
                order = tops + [-i for i in tops] + [0]
            else:
                order, ready = [], tops + [0]
                while ready:
                    job = ready.pop(rng.randrange(len(ready)))
                    order.append(job)
                    if job > 0:
                        ready.append(-job)
            # The dummy can move first. Then normalize each successive arm.
            for pos in range(0, len(order), 2):
                at = order.index(-order[pos - 1] if pos else 0)
                self.assertGreaterEqual(at, pos)
                before = products(order)
                order.insert(pos, order.pop(at))
                after = products(order)
                self.assertLess(after[pos], 1)
                self.assertTrue(all(after[j + 1] <= before[j] for j in range(pos, at)))
                self.assertEqual(after[at + 1:], before[at + 1:])
                self.assertLessEqual(sum(max(1, x) for x in after), sum(max(1, x) for x in before))


class ExpansionTests(unittest.TestCase):
    def test_nonleaf_bound_and_all_leaf_quotient(self):
        rng = Random(251)
        for n in range(3, 9):
            for trial in range(12):
                pairs = {(rng.randrange(i), i) for i in range(1, n)}
                if trial % 2:
                    missing = sorted(set(combinations(range(n), 2)) - pairs)
                    pairs.update(rng.sample(missing, min(1 + trial % 3, len(missing))))
                # In cyclic graphs enforce the stronger all-incident-edges condition.
                edges = {e: rng.choice((Q(1, 2), 1, 2)) for e in sorted(pairs)}
                bases = [rng.randint(1, 3) * 2 ** sum(v in e and f < 1 for e, f in edges.items())
                         for v in range(n)]
                card = factors(bases, edges, rng.choice((0, 1, 20, 1000)))
                neighbors = [[j for j in range(n) if (min(i, j), max(i, j)) in edges] for i in range(n)]
                core = [i for i in range(n) if len(neighbors[i]) > 1]
                groups = [[j for j in neighbors[i] if len(neighbors[j]) == 1] for i in core]
                exact = profile_dp(n, edges, card)
                self.assertEqual(exact, profile_dp(n, edges, card, counts(*groups)))
                cap = min(exact.values()) + Q(1, 7)
                budget = matching(edges, card, cap - card((1 << n) - 1))
                mu = len(edges) - n + 1
                self.assertLessEqual(len(core), 2 * budget + 2 * mu)
                if not mu:
                    self.assertLessEqual(len(core), 2 * matching(edges) - 1)
                    # The matching-number theorem itself needs no expansion.
                    unlike = {e: rng.choice((0, Q(1, 3), 1, 2)) for e in edges}
                    charge = factors(bases, unlike, rng.choice((0, 1, 5)))
                    self.assertEqual(profile_dp(n, unlike, charge),
                                     profile_dp(n, unlike, charge, counts(*groups)))

    def test_root_edge_must_be_excluded_from_the_matching(self):
        edges = {(i, i + 1): 100 if i == 2 else 1 for i in range(5)}
        card = factors([1] * 6, edges)
        self.assertEqual(min(profile_dp(6, edges, card).values()), 104)
        self.assertEqual(matching(edges), 3)
        self.assertEqual(matching(edges, card, 105 - card(63)), 2)  # four nonleaves = 2h_D

    def test_two_hub_partition_wall(self):
        for items, yes in [((1, 2, 3, 4), True), ((1, 2, 3, 6), False),
                           ((1, 1, 1, 1, 2, 2), True), ((1, 1, 1, 1, 1, 5), False),
                           ((2, 4, 6, 0, 0, 0), True), ((2, 4, 8, 0, 0, 0), False)]:
            with self.subTest(items=items):
                self.check_two_hubs(items, yes)

    def check_two_hubs(self, items, yes):
        m, total = len(items) // 2, sum(items)
        self.assertEqual(total % 2, 0)
        eps = Q(1, 32 * (total + 1) ** 3)
        q = int(128 * m / eps**2)
        self.assertEqual(q * eps**2, 128 * m)
        hub = (2 * q) ** (2 * m + 1)
        values = [q * (1 + eps * p) for p in items]
        self.assertTrue(all(v.denominator == 1 and q <= v < 2 * q for v in values))
        bases = [hub, hub] + list(map(int, values))
        n = len(bases)
        edges = dict.fromkeys(product(range(2), range(2, n)), 1)
        card = factors(bases, edges)
        root = card((1 << n) - 1)
        quadratic = Q(total**2, 4) - Q(sum(p**2 for p in items), 2)
        center = 2 + eps * total + eps**2 * quadratic
        scale = hub * q**m
        residual = scale * (center + eps**2 / 2)
        self.assertTrue(2 * hub * 2 * q < residual < min(hub**2, scale * q))
        self.assertEqual(matching(edges, card, residual), 2)
        self.assertEqual(matching(edges), 2)
        self.assertLess(2 * (eps * total) ** 3 + Q(4 * m, q), eps**2 / 2)
        self.assertLess(2 * (eps * total) ** 3, eps**2 / 16)
        self.assertEqual(Q(4 * m, q), eps**2 / 32)
        balanced = False
        costs = []
        for side in combinations(range(2 * m), m):
            deviation = sum(items[i] for i in side) - total // 2
            balanced |= deviation == 0
            finals = prefixes = 0
            for take in (True, False):
                group = [i for i in range(2 * m) if (i in side) == take]
                subtotal = sum(items[i] for i in group)
                squared = sum(items[i] ** 2 for i in group)
                series = 1 + eps * subtotal + eps**2 * (subtotal**2 - squared) / 2
                x, nonfinal = hub, 0
                for v in sorted(int(values[i]) for i in group):
                    x *= v
                    nonfinal += x
                self.assertTrue(0 <= Q(x, scale) - series <= (eps * total) ** 3)
                self.assertLessEqual(Q(nonfinal - x, scale), Q(2 * m, q))
                prefixes += nonfinal
                finals += x
            remainder = Q(finals, scale) - center - eps**2 * deviation**2
            self.assertTrue(0 <= remainder <= 2 * (eps * total) ** 3)
            self.assertLessEqual(Q(prefixes - finals, scale), Q(4 * m, q))
            self.assertEqual(prefixes < residual, deviation == 0)
            costs.append(prefixes)
        self.assertEqual(balanced, yes)
        profiles = profile_dp(n, edges, card)
        self.assertEqual(set(profiles), {1, 2})
        # A comb either merges hubs early (cost >= hub²), or finishes one
        # star on all 2m items and appends the other singleton hub at the root.
        one_star = 0
        prefix = hub
        for value in sorted(values):
            prefix *= value
            one_star += prefix
        self.assertTrue(residual < one_star < hub**2)
        self.assertEqual(profiles[1] - root, one_star)
        self.assertEqual(min(profiles.values()) - root, min(costs))
        self.assertEqual({h for h, z in profiles.items() if z < root + residual}, {2} if yes else set())
        if not yes:
            self.assertGreater(min(costs), residual)


class TwinTests(unittest.TestCase):
    def check_gap(self, n, edges, card, key, opt, lower):
        self.assertEqual(min(profile_dp(n, edges, card).values()), opt)
        self.assertEqual(min(profile_dp(n, edges, card, key).values()), lower)

    def test_incident_matching_one_including_shared_triangle_anchors(self):
        rng = Random(914)
        for n, groups, pairs in [
            (2, [(0, 1)], [(0, 1)]),
            (3, [(0, 1, 2)], list(combinations(range(3), 2))),
            (5, [(1, 2)], [(0, 1), (0, 2), (1, 2), (0, 3), (3, 4)]),
            (7, [(1, 2), (3, 4), (5, 6)], [(0, v) for v in range(1, 7)] + [(1, 2), (3, 4)]),
        ]:
            for group in groups:
                self.assertEqual(matching([e for e in pairs if set(e).intersection(group)]), 1)
            for trial in range(24):
                weights = [Q(1, 3), 1, 2, 5] + [0] * (trial % 2)
                bases = [rng.choice(weights) for _ in range(n)]
                edges = {e: rng.choice(weights) for e in pairs}
                card = factors(bases, edges, (0, 1, Q(7, 3))[trial % 3])
                self.assertEqual(profile_dp(n, edges, card), profile_dp(n, edges, card, counts(*groups)))

    def test_arbitrary_host_witness(self):
        # False and true twins, including a chord and a path outside the witness.
        cycle = list(product((0, 1), (2, 3)))
        n, witness = 7, mask(range(4))
        b = 8 ** (n + 1)
        for chords, floor in product(([], [(0, 1), (2, 3)]), (0, 1)):
            edges = dict.fromkeys(cycle, Q(1, b))
            edges.update(dict.fromkeys(chords + [(2, 4), (4, 5), (5, 6)], 1))
            self.assertEqual(matching([e for e in edges if e[0] < 2]), 2)
            card = factors([b, 2 * b, 2 * b, 2 * b, 8, 8, 8], edges, floor)
            for s in range(1, 1 << n):
                if s & ~witness and 0 < (s & witness) < witness:
                    self.assertGreaterEqual(card(s), 8 * b)
            self.assertEqual(card(witness), 8)
            self.assertGreaterEqual(min(profile_dp(n, edges, card).values()), 6 * b)
            bound = min(profile_dp(n, edges, card, counts((0, 1))).values())
            self.assertLessEqual(bound, 4 * b + sum(8**j for j in range(1, n - 2)))
            self.assertLess(bound, 6 * b)

    def test_four_vertex_sibling_reuse_and_nonnesting(self):
        clique = list(combinations(range(4), 2))
        for pairs, groups in [(list(product((0, 1), (2, 3))), [(0, 1), (2, 3)]),
                              (clique, [range(4)])]:
            card = factors([1, 2, 2, 2], dict.fromkeys(pairs, 1))
            self.check_gap(4, pairs, card, counts(*groups), 14, 12)
        # In a star the only cheap pair cannot nest in the only cheap triple.
        def table(s):
            return {0b0011: 1, 0b1101: 1, 0b1111: 0}.get(s, 100)

        self.check_gap(4, [(0, 1), (0, 2), (0, 3)], table, counts((1, 2, 3)), 101, 2)
        self.check_gap(4, clique, table, counts(range(4)), 101, 2)
        # Even imposing one disjoint physical cherry in the h=1 bin fails.
        self.assertEqual(profile_dp(4, clique, table, counts(range(4)))[1], 2)
        self.assertEqual(min(table(mask(e)) for e in clique), 1)

    def test_two_leg_histogram_failures(self):
        def orbit(s):
            # Vertices: center, two tops, then two tips. Swap both legs at once.
            swap = (0, 2, 1, 4, 3)
            return min(s, mask(swap[v] for v in vertices(s)))

        edges = {(0, 1): Q(1, 16), (0, 2): Q(1, 8), (1, 3): 1, (2, 4): Q(1, 2)}
        for floor in (0, 1):
            card = factors([1, 16, 16, 3, 1], edges, floor)
            self.check_gap(5, edges, card, orbit, 7, 6)
            self.assertEqual(profile_dp(5, edges, card, orbit)[1], 6)
        card = factors([2, 2, 2, 1, 2], dict.fromkeys(edges, 1))
        self.check_gap(5, edges, card, orbit, 26, 24)

    def test_cross_anchor_pooling(self):
        for s in (2, 3, 31, 10**6):
            edges = {(0, 1): 1, (1, 2): Q(1, s), (2, 3): Q(1, s)}
            card = factors([1, 1, s**2, 1], edges)
            self.check_gap(4, edges, card, counts((0, 3)), s + 2, 3)
        edges = {(0, 1): Q(1, 10000), (1, 2): Q(1, 100), (2, 3): Q(1, 100),
                 (3, 4): Q(1, 10000), (1, 5): Q(1, 2), (2, 6): Q(1, 4)}
        card = factors([1, 10000, 10000, 10000, 1, 1, 1], edges)
        self.check_gap(7, edges, card, counts((5, 6)), Q(425, 8), Q(223, 8))


if __name__ == "__main__":
    unittest.main()
