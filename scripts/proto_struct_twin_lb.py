#!/usr/bin/env python3
"""Structural twin count relaxation; exact rational experiments, no solver dependencies."""
from __future__ import annotations

import argparse
import gzip
import json
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from itertools import accumulate, combinations, product
from math import ceil, isqrt, lcm, prod
from pathlib import Path
from statistics import median
from time import perf_counter


ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "docs/tracks/data/vldb-ood"
SUITES = {
    "JOB": "job-113/native-inputs.jsonl.gz",
    "LFD": "lfd-conv-388/conv-instances.jsonl.gz",
    "QG": "qgrael-stress/stress-suite.jsonl.gz",
    "Topo": "ood-blind/ood-topologies.jsonl.gz",
    "NR": "ood-blind/ood-nr-trees.jsonl.gz",
}


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def connected_sets(adj, allowed):
    """Unique connected masks by minimum vertex, excluding earlier frontier choices."""
    def grow(s, frontier, available):
        yield s
        while frontier:
            v = frontier & -frontier
            frontier ^= v
            available ^= v
            yield from grow(s | v, frontier | (adj[v.bit_length() - 1] & available), available)

    for i in bits(allowed):
        allowed ^= 1 << i
        yield from grow(1 << i, adj[i] & allowed, allowed)


def adjacency(n, edges):
    adj = [0] * n
    for i, j in edges:
        if not (0 <= i < j < n) or adj[i] >> j & 1:
            raise ValueError("bad or duplicate edge")
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    return tuple(adj)


class Query:
    """Use a single denominator D for physical and abstract integer charges."""
    def __init__(self, row):
        self.name = row["name"]
        self.n = n = row["n"]
        self.full = (1 << n) - 1
        self.edges = [tuple(sorted(e)) for e in row["edges"]]
        self.adj = adjacency(n, self.edges)
        if n < 1:
            raise ValueError("empty graph")
        reach = frontier = 1
        while frontier:
            v = frontier & -frontier
            added = self.adj[v.bit_length() - 1] & ~reach
            reach |= added
            frontier = (frontier ^ v) | added
        if reach != self.full:
            raise ValueError("expected a connected graph")
        self.tree = len(self.edges) == n - 1
        self.floor = Q(row.get("card_floor", 0))
        if "cards" in row:
            table = {int(k): Q(v) for k, v in row["cards"].items()}
            if set(table) != set(connected_sets(self.adj, self.full)):
                raise ValueError("explicit table must contain exactly the connected supports")
            if any(v < 0 for v in table.values()):
                raise ValueError("negative charge")
            self.scale = lcm(*(x.denominator for x in table.values()))
            self.table = {k: int(v * self.scale) for k, v in table.items()}
            return
        self.table = None
        self.b = tuple(map(Q, row["base_cards"]))
        f = tuple(map(Q, row["edge_selectivities"]))
        if len(self.b) != n or len(f) != len(self.edges) or min(self.floor, *self.b, *f) < 0:
            raise ValueError("invalid factors")
        self.f = dict(zip(self.edges, f))
        self.scale = self.floor.denominator * prod(x.denominator for x in (*self.b, *f))

    def edge(self, u, v):
        return self.f[(u, v) if u < v else (v, u)]

    def raw(self, mask):
        return prod(self.b[i] for i in bits(mask)) * prod(
            x for (i, j), x in self.f.items() if mask >> i & mask >> j & 1
        )

    def card(self, mask):
        if self.table is not None:
            return self.table[mask]
        return int(max(self.floor, self.raw(mask)) * self.scale)


def twins(adj):
    groups = {}
    for i, a in enumerate(adj):
        key = next((v for v in groups if adj[v] & ~(1 << i) == a & ~(1 << v)), i)
        groups.setdefault(key, []).append(i)
    return tuple(tuple(g) for g in groups.values())


@lru_cache(maxsize=256)
def support_counts(adj, sizes, clique):
    """Count both connected physical supports and reachable quotient states exactly."""
    def weighted_count(weights, singletons):
        # Peel leaves of the class graph; the residual 2-core can be exponential.
        total = sum(singletons) - sum(weights)
        active = (1 << len(adj)) - 1
        while True:
            i = next((i for i in bits(active) if not ((a := adj[i] & active) & (a - 1))), None)
            if i is None:
                break
            total += weights[i]
            active ^= 1 << i
            if adj[i] & active:
                weights[(adj[i] & active).bit_length() - 1] *= 1 + weights[i]
        if all(x == 1 for x in weights):
            return total + sum(1 for _ in connected_sets(adj, active))
        return total + sum(prod(weights[i] for i in bits(s)) for s in connected_sets(adj, active))

    physical = [(1 << m) - 1 for m in sizes]
    a = weighted_count(physical.copy(), [x if c else m for x, c, m in zip(physical, clique, sizes)])
    b = weighted_count(list(sizes), [m if c else 1 for c, m in zip(clique, sizes)])
    return a, b


class Layout:
    """Packed counts in disjoint bit fields; child addition cannot carry."""
    def __init__(self, q, *, identity=False):
        self.groups = tuple((i,) for i in range(q.n)) if identity else twins(q.adj)
        self.sizes = tuple(map(len, self.groups))
        self.clique = tuple(len(g) > 1 and bool(q.adj[g[0]] >> g[1] & 1) for g in self.groups)
        self.masks = [sum(1 << v for v in g) for g in self.groups]
        self.adj = tuple(sum(1 << j for j, mask in enumerate(self.masks)
                             if i != j and q.adj[g[0]] & mask) for i, g in enumerate(self.groups))
        offsets = list(accumulate((m.bit_length() for m in self.sizes), initial=0))
        self.units = [1 << x for x in offsets[:-1]]
        self.full = sum(u * m for u, m in zip(self.units, self.sizes))
        self.fields = [y - x for x, y in zip(self.units, self.units[1:] + [1 << offsets[-1]])]
        self.dense = prod(m + 1 for m in self.sizes)
        self.pendants_only = all(len(g) == 1 or (not c and bin(q.adj[g[0]]).count("1") == 1)
                                 for g, c in zip(self.groups, self.clique))
        self.leaves = set(self.units)
        self.cuts, self.blocks = [], []
        if self.pendants_only:
            # Peel pendant branches. A split either cuts a single peeled edge,
            # or keeps every surviving branch with its vertex of the 2-core.
            blocks = self.fields.copy()
            active = (1 << len(self.groups)) - 1
            while active:
                i = next((v for v in bits(active) if bin(self.adj[v] & active).count("1") == 1), None)
                if i is None:
                    break
                j = (self.adj[i] & active).bit_length() - 1
                self.cuts.append((i, j, blocks[i]))
                blocks[j] |= blocks[i]
                active ^= 1 << i
            self.blocks = [(i, blocks[i]) for i in bits(active)]

    def counts(self):
        return support_counts(self.adj, self.sizes, self.clique)

    def project(self, s):
        return sum(bin(s & mask).count("1") * u for mask, u in zip(self.masks, self.units))

    def states(self):
        states = []
        for active in connected_sets(self.adj, (1 << len(self.groups)) - 1):
            if not active & (active - 1) and not self.clique[active.bit_length() - 1]:
                states.append(self.units[active.bit_length() - 1])
                continue
            vals = [0]
            for i in bits(active):
                vals = [v + self.units[i] * k for k in range(1, self.sizes[i] + 1) for v in vals]
            states.extend(vals)
        return sorted(states)

    def decode(self, key):
        return tuple((key & m) // u for u, m in zip(self.units, self.fields))

    def splits(self, key, k, previous):
        if self.pendants_only:
            for i, j, side in self.cuts:
                if k[i] and k[j]:
                    a = self.units[i] if self.sizes[i] > 1 else (
                        self.units[j] if self.sizes[j] > 1 else key & side)
                    yield a, key - a
            if len(self.blocks) == 1:
                return
            parts = [0]
            for i, block in self.blocks:
                if k[i]:
                    parts += [p + (key & block) for p in parts]
        else:
            parts = [0]
            for count, unit in zip(k, self.units):
                if count:
                    parts += [p + unit * t for t in range(1, count + 1) for p in parts]
        # Complementary assignments appear in reverse order.
        for a in parts[1:(len(parts) + 1) // 2]:
            if a in previous and key - a in previous:
                yield a, key - a


def tree_cuts(adj, fields):
    cuts = []

    def visit(i, parent):
        side = fields[i]
        for j in bits(adj[i]):
            if j != parent:
                child = visit(j, i)
                cuts.append((i, j, child))
                side |= child
        return side

    visit(0, -1)
    return cuts


def prefixes(values):
    return list(accumulate(sorted(values), lambda x, y: x * y, initial=Q(1)))


def class_cost(q, layout, i, subset_limit):
    """Assign complete cross blocks to the larger endpoint (index breaks ties)."""
    vs = layout.groups[i]
    targets = [j for j in bits(layout.adj[i]) if (len(vs), i) > (layout.sizes[j], j)]
    internal = list(combinations(vs, 2)) if layout.clique[i] else []
    factors = [q.edge(u, v) for u, v in internal]
    denom = prod(q.b[v].denominator for v in vs) * prod(f.denominator for f in factors)
    base, inside = prefixes(q.b[v] for v in vs), prefixes(factors)
    rows = {v: [] for v in vs}
    blocks = []
    for j in targets:
        block = []
        for v in vs:
            values = [q.edge(v, w) for w in layout.groups[j]]
            rows[v].append(prefixes(values))
            block.extend(values)
        denom *= prod(x.denominator for x in block)
        blocks.append(prefixes(block))
    stars = {v: prefixes(q.edge(v, w) for w in vs if w != v) for v in vs} if internal else {}

    @lru_cache(maxsize=None)
    def cost(k, ext):
        loose = int(denom * base[k] * inside[k * (k - 1) // 2 if internal else 0]
                    * prod(p[k * t] for p, t in zip(blocks, ext)))
        if not k or len(vs) == 1:
            return loose, loose, loose
        weights = {v: q.b[v] * prod(p[t] for p, t in zip(rows[v], ext)) for v in vs}
        if not internal or k == 1:
            coupled = int(denom * prod(sorted(weights.values())[:k]))
            return loose, coupled, coupled
        # Each selected internal edge appears in two vertex stars. Round sqrt
        # UP on the exact local product lattice, not on a floating-point grid.
        z = denom**2 * prod(sorted(w**2 * stars[v][k - 1] for v, w in weights.items())[:k])
        coupled = max(loose, 1 + isqrt((z.numerator - 1) // z.denominator) if z else 0)
        if k != 2 and len(vs) > subset_limit:
            return loose, coupled, coupled
        best = min(prod(weights[v] for v in group) * prod(q.edge(u, v) for u, v in combinations(group, 2))
                   for group in combinations(vs, k))
        return loose, coupled, int(denom * best)

    return lambda k: cost(k[i], tuple(k[j] for j in targets))


def charges(q, layout, subset_limit=8):
    """Return a function mapping (packed state, decoded counts) to three bounds."""
    if q.table is not None:
        minimum = {}
        for mask, value in q.table.items():
            key = layout.project(mask)
            if key not in minimum or minimum[key] > value:
                minimum[key] = value
        return lambda key, k: (minimum[key],) * 3
    costs = [class_cost(q, layout, i, subset_limit) for i in range(len(layout.groups))]
    floor = int(q.floor * q.scale)

    def evaluate(key, k):
        a = b = c = q.floor.denominator
        for cost in costs:
            x, y, z = cost(k)
            a *= x
            b *= y
            c *= z
        return max(floor, a), max(floor, b), max(floor, c)

    return evaluate


def pair_costs(q):
    return {(i, j): q.card((1 << i) | (1 << j)) for i, j in q.edges}


def matching(q, pairs):
    """Minimum sum of h disjoint physical cherry charges for every feasible h."""
    @lru_cache(maxsize=None)
    def solve(s):
        if not s:
            return (0,)
        u = (s & -s).bit_length() - 1
        rest = s ^ (1 << u)
        best = list(solve(rest))
        for v in bits(rest & q.adj[u]):
            for h, sub in enumerate(solve(rest ^ (1 << v)), 1):
                x = sub + pairs[u, v]
                if h == len(best):
                    best.append(x)
                elif x < best[h]:
                    best[h] = x
        return tuple(best)

    result = solve(q.full)
    solve.cache_clear()
    return result


@dataclass
class Chart:
    layout: Layout
    inside: dict[int, int]
    charge: dict[int, int]
    root: dict[str, int]
    splits: int


def bound(q, layout, *, subset_limit=8, track_matching=True):
    """Exact count DP. Only track all h where disjointness could tighten the root."""
    evaluate = charges(q, layout, subset_limit)
    loose, star, inside, charge, bushy = {}, {}, {}, {}, {}
    profiles = {}
    # For exact pendant sorting, cherry matching cannot improve the unrestricted
    # optimum. On other graphs the exponential matching experiment is capped.
    track = track_matching and q.n <= 20 and (
        not layout.pendants_only or (q.table is not None and len(layout.groups) < q.n)
    )
    probes = 0
    for key in layout.states():
        k = layout.decode(key)
        n = sum(k)
        if n == 1:
            loose[key] = star[key] = inside[key] = charge[key] = 0
            if track:
                profiles[key] = {0: (0, 0)}
            continue
        a, b, c = evaluate(key, k)
        charge[key] = c
        best_a = best_b = best_c = best_two = None
        by_h = {}
        for x, y in layout.splits(key, k, inside):
            probes += 1
            ca, cb, cc = loose[x] + loose[y], star[x] + star[y], inside[x] + inside[y]
            if best_a is None or ca < best_a:
                best_a = ca
            if best_b is None or cb < best_b:
                best_b = cb
            if best_c is None or cc < best_c:
                best_c = cc
            if x not in layout.leaves and y not in layout.leaves:
                two = cc
            elif x in bushy:
                two = bushy[x]
            else:
                two = bushy.get(y)
            if two is not None and (best_two is None or two < best_two):
                best_two = two
            if track:
                for i, (s1, t1) in profiles[x].items():
                    for j, (s2, t2) in profiles[y].items():
                        h = i + j + (n == 2)
                        s, t = s1 + s2 + c, t1 + t2 + (c if n != 2 else 0)
                        if h in by_h:
                            s, t = min(s, by_h[h][0]), min(t, by_h[h][1])
                        by_h[h] = s, t
        if best_c is None:
            raise AssertionError(f"unreachable state {k}")
        loose[key], star[key], inside[key] = best_a + a, best_b + b, best_c + c
        if best_two is not None:
            bushy[key] = best_two + c
        if track:
            profiles[key] = by_h
    full = layout.full
    root = {"dec": loose[full], "star": star[full], "local": inside[full]}
    if full in bushy:
        root["two"] = bushy[full]
    if track:
        pairs = pair_costs(q)
        prices = matching(q, pairs)
        by_h = profiles[full]
        assert min(s for s, t in by_h.values()) == inside[full]
        assert max(by_h) == len(prices) - 1
        cheap = min(pairs.values())
        values = {h: max(s, t + prices[h]) for h, (s, t) in by_h.items()}
        root["reuse"] = min(max(s, t + h * cheap) for h, (s, t) in by_h.items())
        root["match"] = min(values.values())
        if max(values) >= 2:
            root["two_match"] = min(v for h, v in values.items() if h >= 2)
    return Chart(layout, inside, charge, root, probes)


def edge_prices(q):
    pairs = pair_costs(q)
    if q.table is not None:
        lam = {}
        for i, j in q.edges:
            mask = (1 << i) | (1 << j)
            lam[i, j] = min(v for s, v in q.table.items() if s & mask == mask)
    elif q.tree:
        @lru_cache(maxsize=None)
        def side(i, parent):
            return q.b[i] * prod(min(1, q.edge(i, j) * side(j, i)) for j in bits(q.adj[i]) if j != parent)
        lam = {(i, j): int(q.scale * max(q.floor, side(i, j) * side(j, i) * q.edge(i, j)))
               for i, j in q.edges}
    else:
        envelope = prod(min(x, 1) for x in (*q.b, *q.f.values()))
        lam = {(i, j): int(q.scale * max(q.floor, envelope * max(1, q.b[i]) * max(1, q.b[j])
                                         * max(1, q.edge(i, j)))) for i, j in q.edges}
    delta = {e: pairs[e] - lam[e] for e in q.edges}
    return lam, delta


def edge_excess(q, s, prices):
    """Proper-cost lower bound using the global edge minima on this support."""
    n = bin(s).count("1")
    if n <= 2:
        return 0
    lam, delta = prices
    edges = [(i, j) for i, j in q.edges if s >> i & s >> j & 1]
    if q.tree:
        first, second = sorted(edges, key=lam.get, reverse=True)[:2]
        return sum(lam[e] for e in edges) + min(
            delta[e] - lam[first if e != first else second] for e in edges
        )
    components = list(range(q.n))
    total = min(delta[e] for e in edges)
    needed = n - 2
    for i, j in sorted(edges, key=lam.get):
        if components[i] != components[j]:
            total += lam[i, j]
            components = [components[i] if v == components[j] else v for v in components]
            needed -= 1
            if not needed:
                break
    return total


def edge_bound(q):
    if q.n == 1:
        return 0
    return q.card(q.full) + edge_excess(q, q.full, edge_prices(q))


def leaf_bound(q):
    """Exact-arithmetic baseline: pool all tree leaves into one eligible count."""
    if not q.tree or q.table is not None:
        raise ValueError("requires a factorized tree")
    if q.n <= 2:
        return edge_bound(q), q.n
    leaves = sorted((q.b[v] * q.edge(v, a.bit_length() - 1), a, v)
                    for v, a in enumerate(q.adj) if not a & (a - 1))
    core = q.full ^ sum(1 << v for _, _, v in leaves)
    cuts = tree_cuts(q.adj, [1 << i for i in range(q.n)])
    dp = {}
    for s in sorted(connected_sets(q.adj, core)):
        raw = q.raw(s)
        prices = [raw]
        for mult, anchor, v in leaves:
            if anchor & s:
                prices.append(prices[-1] * mult)
        row = [None] * len(prices)
        if not s & (s - 1):
            row[0] = 0
        for i, j, side in cuts:
            if s >> i & s >> j & 1:
                for a, x in enumerate(dp[s & side]):
                    for b, y in enumerate(dp[s & ~side]):
                        if row[a + b] is None or x + y < row[a + b]:
                            row[a + b] = x + y
        for h, price in enumerate(prices):
            if h == 0 and not s & (s - 1):
                continue
            if h and (row[h] is None or row[h - 1] < row[h]):
                row[h] = row[h - 1]
            row[h] += int(q.scale * max(q.floor, price))
        dp[s] = row
    return dp[core][-1], sum(map(len, dp.values()))


def subset_dp(q):
    """Independent physical-mask reference. Return costs for every connected support."""
    dp = {}
    for s in sorted(connected_sets(q.adj, q.full)):
        if not s & (s - 1):
            dp[s] = 0
            continue
        a = (s - 1) & s
        best = None
        while a > (s ^ a):
            b = s ^ a
            if a in dp and b in dp:
                val = dp[a] + dp[b]
                if best is None or val < best:
                    best = val
            a = (a - 1) & s
        dp[s] = best + q.card(s)
    return dp


def queries(suite):
    with gzip.open(ROOT / "benchmarks" / SUITES[suite]) as stream:
        for line in stream:
            row, = json.loads(line)["input"]["cases"]
            yield Query(row)


def labels(suite):
    if suite == "JOB":
        with (DATA / "width1-job113.json").open() as f:
            return {x["query"]: Q(x["join_only"]["opt"]) for x in json.load(f)["queries"]}
    if suite not in {"Topo", "NR"}:
        return {}
    stem, key = (("ood-nr-trees", "ood-nr-trees") if suite == "NR"
                 else ("ood-sweeps-topologies", "ood-topologies"))
    result = {}
    with gzip.open(DATA / f"{stem}-500ms.raw.json.gz") as f:
        for rows in json.load(f)[key].values():
            for name, row in rows.items():
                if row["optimal"]:
                    value = Q(row["value"])
                    if result.setdefault(name, value) != value:
                        raise ValueError(f"optimum disagreement: {name}")
    return result


def clique_cards(q):
    """All physical charges from two half-mask factor tables per vertex."""
    if len(q.edges) != q.n * (q.n - 1) // 2 or q.table is not None:
        raise ValueError("requires a factorized clique")
    cards = [q.scale] * (q.full + 1)
    for i in reversed(range(q.n)):
        width = (q.n - i) // 2
        tables = []
        for start, end, initial in [(i + 1, i + 1 + width, q.b[i]), (i + 1 + width, q.n, Q(1))]:
            factors = [(initial.numerator, initial.denominator)]
            for j in range(start, end):
                f = q.edge(i, j)
                factors += [(a * f.numerator, b * f.denominator) for a, b in factors]
            tables.append(factors)
        lo, hi = tables
        step = 1 << (i + 1)
        mask = (1 << width) - 1
        for k, s in enumerate(range(0, q.full, step)):
            a, b = lo[k & mask]
            c, d = hi[k >> width]
            cards[s | (1 << i)] = cards[s] // (b * d) * (a * c)
    if q.floor:
        floor = int(q.scale * q.floor)
        cards = [max(x, floor) for x in cards]
    for v in range(q.n):
        cards[1 << v] = 0
    return cards


def sibling_cost(q, cards):
    """Exponential diagnostic: both child charges must arise on disjoint masks."""
    ranked = [[] for _ in range(q.n + 1)]
    for s in range(1, q.full + 1):
        ranked[bin(s).count("1")].append(s)
    for group in ranked:
        group.sort(key=cards.__getitem__)
    # For each vertex, a bitset of positions of masks not using that vertex.
    allow = []
    for group in ranked:
        row = [(1 << len(group)) - 1] * q.n
        for index, mask in enumerate(group):
            bit = 1 << index
            for v in bits(mask):
                row[v] ^= bit
        allow.append(row)

    def disjoint(i, j):
        best = None
        right = ranked[j]
        for s in ranked[i]:
            if best is not None and cards[s] + cards[right[0]] >= best:
                break
            ok = (1 << len(right)) - 1
            for v in bits(s):
                ok &= allow[j][v]
            t = right[(ok & -ok).bit_length() - 1]
            score = cards[s] + cards[t]
            if best is None or score < best:
                best = score
        return best

    proper = [0, 0]
    for n in range(2, q.n + 1):
        proper.append(min(proper[i] + proper[n - i] + disjoint(i, n - i)
                          for i in range(1, n // 2 + 1)))
    return cards[q.full] + proper[-1]


def clique_diagnostic(q, cards):
    """Ideal per-size prices; then also force *both* real root children."""
    best = [None] * (q.n + 1)
    for s, price in enumerate(cards):
        k = bin(s).count("1")
        if best[k] is None or price < best[k]:
            best[k] = price
    inside = [0, 0]
    for n in range(2, q.n + 1):
        inside.append(best[n] + min(inside[i] + inside[n - i] for i in range(1, n)))
    proper = [d - b for d, b in zip(inside, best)]
    pair = min(cards[s] + cards[q.full ^ s] + proper[k] + proper[q.n - k]
               for s in range(1, (q.full + 1) // 2) for k in (bin(s).count("1"),))
    return inside[-1], cards[q.full] + pair


def clique_reference(q, max_splits=8_000_000, *, cards=None):
    """Independent physical-mask reference. Return None if the split budget runs out."""
    if len(set(q.b)) == len(set(q.f.values())) == 1:
        # All supports of equal size have identical costs.
        dp = [0, 0]
        for n in range(2, q.n + 1):
            dp.append(q.card((1 << n) - 1) + min(dp[k] + dp[n - k] for k in range(1, n)))
        return dp[-1]
    if cards is None:
        cards = clique_cards(q)
    remaining = max_splits

    @lru_cache(maxsize=None)
    def cost(s):
        nonlocal remaining
        if not s & (s - 1):
            return 0
        remaining -= (1 << (bin(s).count("1") - 1)) - 1
        if remaining < 0:
            raise StopIteration
        a = (s - 1) & s
        first = a
        cheap = cards[a] + cards[s ^ a]
        while a > (s ^ a):
            lb = cards[a] + cards[s ^ a]
            if lb < cheap:
                cheap, first = lb, a
            a = (a - 1) & s
        best = cost(first) + cost(s ^ first)
        a = (s - 1) & s
        while a > (s ^ a):
            if cards[a] + cards[s ^ a] < best:
                best = min(best, cost(a) + cost(s ^ a))
            a = (a - 1) & s
        return cards[s] + best

    try:
        return cost(q.full)
    except StopIteration:
        return None
    finally:
        cost.cache_clear()


def greedy(q):
    """Feasible incumbent: repeatedly merge the cheapest adjacent cluster pair."""
    clusters = {1 << i: a for i, a in enumerate(q.adj)}
    choices = {(1 << i, 1 << j): c for (i, j), c in pair_costs(q).items()}
    total = 0
    while choices:
        a, b = min(choices, key=lambda e: (choices[e], e))
        total += choices[a, b]
        nbrs = (clusters.pop(a) | clusters.pop(b)) & ~(a | b)
        choices = {e: x for e, x in choices.items() if not (a | b) & (e[0] | e[1])}
        for s in clusters:
            if s & nbrs:
                choices[tuple(sorted((s, a | b)))] = q.card(s | a | b)
        clusters[a | b] = nbrs
    return total


def tree_reference(q):
    """Exact physical supports and physical one-edge cuts for small trees."""
    cuts = tree_cuts(q.adj, [1 << i for i in range(q.n)])
    dp = {}
    raw = {}
    for s in sorted(connected_sets(q.adj, q.full)):
        if not s & (s - 1):
            dp[s] = 0
            raw[s] = int(q.scale * q.b[s.bit_length() - 1])
            continue
        candidates = []
        for i, j, side in cuts:
            if s >> i & s >> j & 1:
                a, b = s & side, s & ~side
                if not candidates:
                    f = q.edge(i, j)
                    raw[s] = raw[a] * raw[b] * f.numerator // (q.scale * f.denominator)
                candidates.append(dp[a] + dp[b])
        dp[s] = min(candidates) + max(raw[s], int(q.floor * q.scale))
    return dp[q.full]


def reference(q, frozen, clique_limit):
    if q.name in frozen:
        z = frozen[q.name] * q.scale
        if z.denominator != 1:
            raise ValueError(f"optimum outside lattice: {q.name}")
        return int(z)
    if q.name.startswith("qg-star-"):
        center = max(range(q.n), key=lambda i: bin(q.adj[i]).count("1"))
        multipliers = sorted(q.b[i] * q.edge(i, center) for i in bits(q.adj[center]))
        return sum(int(q.scale * max(q.floor, x)) for x in accumulate(
            multipliers, lambda x, y: x * y, initial=q.b[center])) - int(q.scale * max(q.floor, q.b[center]))
    if q.tree:
        return tree_reference(q)
    if "clique" in q.name:
        if q.n <= clique_limit or "tie-uniform" in q.name:
            return clique_reference(q)
        return None
    return subset_dp(q)[q.full]


def symmetric_pair(q, i, j):
    """For a structural twin pair, is swapping them also weight preserving?"""
    if q.table is not None:
        flip = (1 << i) | (1 << j)
        return all(v == q.table[s ^ flip] for s, v in q.table.items() if s >> i & 1 and not s >> j & 1)
    return q.b[i] == q.b[j] and all(q.edge(i, k) == q.edge(j, k) for k in bits(q.adj[i] & ~(1 << j)))


def measure(q, frozen, limit, clique_limit, subset_limit):
    layout = Layout(q)
    p, c = layout.counts()
    high = [c for g, c in zip(layout.groups, layout.clique)
            if len(g) > 1 and bin(q.adj[g[0]]).count("1") >= 2]
    weighted = q.n > 2 and any(symmetric_pair(q, i, j) for g in layout.groups for i, j in combinations(g, 2))
    row = {"name": q.name, "n": q.n, "tree": q.tree, "twins": len(layout.groups) < q.n,
           "nonleaf": bool(high), "true": any(high), "false": False in high, "weighted": weighted,
           "dense": layout.dense, "physical": p, "states": c, "frozen": q.name in frozen}
    if p < c or (q.table is not None and len(q.table) != p):
        raise AssertionError(q.name)
    if c > limit:
        return row
    t = perf_counter()
    chart = bound(q, layout, subset_limit=subset_limit)
    row["ms"] = (perf_counter() - t) * 1000
    row["splits"] = chart.splits
    assert c == len(chart.inside)
    vals = chart.root.copy()
    vals["root"] = q.card(q.full)
    vals["edge"] = edge_bound(q)
    if q.tree and q.table is None:
        vals["leaf"], row["leaf_states"] = leaf_bound(q)
    vals["U"] = greedy(q)
    opt = reference(q, frozen, clique_limit)
    if opt is not None:
        vals["opt"] = opt
    cap = min(vals["U"], vals.get("opt", vals["U"]))
    if any(v > cap for k, v in vals.items() if k not in {"U", "two", "two_match"}):
        raise AssertionError(f"lower bound or label violation: {q.name}")
    assert vals["dec"] <= vals["star"] <= vals["local"] <= vals.get("match", cap)
    if "leaf" in vals:
        assert vals["leaf"] <= vals["local"]
    if layout.pendants_only and q.table is None and opt is not None:
        assert vals["local"] == opt
    row["values"] = vals
    row["scale"] = q.scale
    return row


def distribution(xs):
    if not xs:
        return None
    xs.sort()
    return [float(x) for x in (xs[ceil(len(xs) / 10) - 1], median(xs), xs[ceil(9 * len(xs) / 10) - 1])]


def summarize(rows, limit):
    def count(fn):
        return sum(fn(r) for r in rows)
    dense = count(lambda r: r["dense"] <= limit)
    large = [r for r in rows if r["physical"] > limit]
    sampled = [r for r in rows if "values" in r]
    vals = [r["values"] for r in sampled]
    exact = [v for v in vals if "opt" in v]
    result = {
        "N/twins/nonleaf/frozen": [len(rows), count(lambda r: r["twins"]), count(lambda r: r["nonleaf"]),
                                   count(lambda r: r["frozen"])],
        "dense/sparse/large/rescue_dense/rescue_sparse": [dense, len(vals), len(large),
            sum(r["dense"] <= limit for r in large), sum(r["states"] <= limit for r in large)],
        "true/false/weighted_above_n2": [count(lambda r: r[k]) for k in ("true", "false", "weighted")],
        "above_500k/dense_rescue/sparse_rescue": [count(lambda r: r["physical"] > 500_000),
            count(lambda r: r["physical"] > 500_000 and r["dense"] <= limit),
            count(lambda r: r["physical"] > 500_000 and r["states"] <= limit)],
        "state_ratio": distribution([Q(r["physical"], r["states"]) for r in rows]),
        "states": distribution([r["states"] for r in rows]),
        "setup_ms": distribution([r["ms"] for r in sampled]),
        "labels/positive/proper_positive": [len(exact), sum(v["opt"] > 0 for v in exact),
                                             sum(v["opt"] > v["root"] for v in exact)],
    }
    for key in ("dec", "star", "local", "reuse", "match", "edge", "leaf"):
        eligible = [v for v in exact if key in v]
        if not eligible:
            continue
        result[key] = {
            "ratio": distribution([Q(v[key], v["opt"]) for v in eligible if v["opt"]]),
            "proper": distribution([Q(v[key] - v["root"], v["opt"] - v["root"])
                                    for v in eligible if v["opt"] > v["root"]]),
            "N/tight/U_all": [len(eligible), sum(v[key] == v["opt"] for v in eligible),
                               sum(v[key] == v["U"] for v in vals if key in v)],
        }
    result["two/at_opt/at_U"] = [sum("two" in v for v in exact),
        sum(v["two"] >= v["opt"] for v in exact if "two" in v),
        sum(v["two"] >= v["U"] for v in vals if "two" in v)]
    for a, b in [("local", "edge"), ("local", "leaf"), ("star", "dec"), ("local", "star"),
                 ("match", "reuse"), ("match", "local"), ("two_match", "two")]:
        both = [v for v in vals if a in v and b in v]
        if both:
            result[a + " vs " + b] = [len(both), sum(v[a] > v[b] for v in both),
                                       sum(v[a] < v[b] for v in both),
                                       sum(v[a] >= v["U"] > v[b] for v in both)]
    if any("match" in v for v in exact):
        result["match_gap_recovered"] = distribution([Q(v["match"] - v["local"], v["opt"] - v["local"])
            for v in exact if "match" in v and v["local"] < v["opt"]])
    if any("leaf_states" in r for r in sampled):
        result["leaf_state_ratio"] = distribution([Q(r["states"], r["leaf_states"])
            for r in sampled if "leaf_states" in r])
    return result


def groups(suite, rows):
    yield suite, rows
    yield suite + "/nonleaf", [r for r in rows if r["nonleaf"]]
    yield suite + "/twins", [r for r in rows if r["twins"]]
    if suite in {"Topo", "QG", "LFD"}:
        for family in sorted({r["name"].split("-")[1] for r in rows}):
            sub = [r for r in rows if r["name"].split("-")[1] == family]
            yield suite + "/" + family, sub
            if family == "clique":
                yield suite + "/heterogeneous", [r for r in sub if "tie-uniform" not in r["name"]]
    if suite == "NR":
        yield "NR/F1", [r for r in rows if "-f1-" in r["name"]]
        yield "NR/F0", [r for r in rows if "-f1-" not in r["name"]]


def diagnose_cliques(suite, frozen, limit, pattern):
    rows = []
    for q in queries(suite):
        if ("clique" not in q.name or "tie-uniform" in q.name
                or q.n > limit or pattern not in q.name):
            continue
        cards = clique_cards(q)
        ideal, pair = clique_diagnostic(q, cards)
        sibling = sibling_cost(q, cards)
        opt = (int(frozen[q.name] * q.scale) if q.name in frozen else clique_reference(q, cards=cards))
        del cards
        if opt is None:
            print(json.dumps({"capped": q.name}), flush=True)
            continue
        local = bound(q, Layout(q)).root["local"]
        assert local <= ideal <= pair <= sibling <= opt
        rows.append((local, ideal, pair, sibling, opt))
    print(json.dumps({suite: {
        "exact": len(rows),
        "ratios": [distribution([Q(row[i], row[-1]) for row in rows]) for i in range(4)],
        "sibling_gain": distribution([Q(s - b, opt - b) for a, b, p, s, opt in rows if opt > b]),
        "strict_sibling/tight_sibling": [sum(s > b for a, b, p, s, opt in rows),
                                         sum(s == opt for a, b, p, s, opt in rows)],
        "gap_after_ideal": distribution([Q(p - b, opt - b) for a, b, p, s, opt in rows if opt > b]),
        "strict_ideal/strict_pair/tight_pair": [sum(b > a for a, b, p, s, opt in rows),
            sum(p > b for a, b, p, s, opt in rows), sum(p == opt for a, b, p, s, opt in rows)],
    }}), flush=True)


class SplitLimit(Exception):
    """The deterministic split budget was exhausted without a certificate."""


def search(q, cap, chart=None, split_limit=250_000):
    """Memoized strict top-down BnB, optionally strengthened by the quotient."""
    prices = edge_prices(q)
    physical = Layout(q, identity=True)
    connected = set(connected_sets(q.adj, q.full)) if not q.tree else None
    exact = {1 << i: 0 for i in range(q.n)}
    failed = {}
    probes = 0

    @lru_cache(maxsize=None)
    def info(s):
        if not s & (s - 1):
            return 0, 0
        card = q.card(s)
        excess = edge_excess(q, s, prices)
        if chart is not None:
            key = chart.layout.project(s)
            excess = max(excess, chart.inside[key] - chart.charge[key])
        return card, card + excess

    def lower(s):
        if s in exact:
            return exact[s]
        return max(info(s)[1], failed.get(s, 0))

    def solve(s, budget):
        nonlocal probes
        if s in exact:
            return min(budget, exact[s])
        card, lb = info(s)
        if max(lb, failed.get(s, 0)) >= budget:
            return budget
        best = budget
        for a, b in physical.splits(s, physical.decode(s), connected):
            if probes == split_limit:
                raise SplitLimit
            probes += 1
            rest = best - card
            l, r = lower(a), lower(b)
            if l + r >= rest:
                continue
            left = solve(a, rest - r)
            if left + r >= rest:
                continue
            right = solve(b, rest - left)
            best = min(best, card + left + right)
            if best == lb:
                break
        if best < budget:
            exact[s] = best
        else:
            failed[s] = budget
        return best

    try:
        value = solve(q.full, cap)
    except SplitLimit:
        value = None
    stats = {"probes": probes, "priced": info.cache_info().currsize, "complete": value is not None}
    info.cache_clear()
    return value, stats


def in_panel(suite, q):
    if suite == "LFD":
        return q.n >= 17 or (q.n == 12 and not Layout(q).pendants_only)
    if suite == "JOB":
        return q.n == 12 and not Layout(q).pendants_only
    if suite == "NR":
        return q.name in {"ood-nr-n020-000", "ood-nr-f1-n020-000", "ood-nr-n030-046"}
    return (q.name.endswith("-0") and (
        ("clique" in q.name and q.n == 12) or ("cwing" in q.name and q.n == 20)
    ))


def probe_panel(suite, frozen, pattern, repeats):
    for q in queries(suite):
        if not in_panel(suite, q) or pattern not in q.name:
            continue
        cap = greedy(q)
        opt = reference(q, frozen, 16)
        times = {"setup": [], "base": [], "twin": []}
        result = {"name": q.name, "optimal_seed": cap == opt}
        for i in range(repeats):
            start = perf_counter()
            chart = bound(q, Layout(q), track_matching=False)
            times["setup"].append(1000 * (perf_counter() - start))
            result["chart_splits"] = chart.splits
            for mode in (["base", "twin"] if i % 2 == 0 else ["twin", "base"]):
                start = perf_counter()
                value, stats = search(q, cap, chart if mode == "twin" else None)
                times[mode].append(1000 * (perf_counter() - start))
                if value is not None and value != opt:
                    raise AssertionError((q.name, mode, value, opt))
                result[mode] = stats
        result["ms"] = {k: median(v) for k, v in times.items()}
        print(json.dumps(result), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--suite", nargs="+", choices=SUITES, default=list(SUITES))
    parser.add_argument("--limit", type=int, default=50_000, help="maximum connected quotient states")
    parser.add_argument("--clique-limit", type=int, default=16, help="physical clique oracle n cap")
    parser.add_argument("--subset-limit", type=int, default=8, help="exact local subset class size cap")
    parser.add_argument("--filter", default="", help="query name substring")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--rows", action="store_true", help="emit per-query exact rational values")
    mode.add_argument("--clique-orbit", action="store_true", help="exponential sibling-reuse diagnostic")
    mode.add_argument("--bnb", action="store_true", help="fixed top-down probe panel")
    parser.add_argument("--repeats", type=int, default=3, help="timing repetitions for BnB")
    args = parser.parse_args()
    if args.repeats < 1 or min(args.limit, args.clique_limit, args.subset_limit) < 0:
        parser.error("repeats must be positive and caps nonnegative")
    for suite in args.suite:
        frozen = labels(suite)
        if args.bnb:
            probe_panel(suite, frozen, args.filter, args.repeats)
            continue
        if args.clique_orbit:
            diagnose_cliques(suite, frozen, args.clique_limit, args.filter)
            continue
        rows = []
        for q in queries(suite):
            if args.filter not in q.name:
                continue
            row = measure(q, frozen, args.limit, args.clique_limit, args.subset_limit)
            if args.rows:
                if "values" in row:
                    row["values"] = {k: str(Q(x, row["scale"])) for k, x in row["values"].items()}
                    del row["scale"]
                print(json.dumps(row), flush=True)
            else:
                rows.append(row)
        for name, group in groups(suite, rows):
            if group:
                print(json.dumps({name: summarize(group, args.limit)}), flush=True)


if __name__ == "__main__":
    main()
