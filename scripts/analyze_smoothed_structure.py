"""Exact structural audit for docs/tracks/smoothed-average-theory.md (Python >=3.9)."""

from __future__ import annotations

import gzip
import json
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import ceil, prod
from pathlib import Path
from random import Random

ROOT = Path(__file__).resolve().parents[1]
SUITES = {
    "OOD": "ood-blind/ood-nr-trees.jsonl.gz",
    "Topo": "ood-blind/ood-topologies.jsonl.gz",
    "NR": "neumann-radke-trees/nr-trees-n20-60.jsonl.gz",
}
RUN = ROOT / "docs/tracks/data/vldb-ood/ood-nr-trees-500ms.raw.json.gz"
SIGMA = Q(1, 100)
Edge = tuple[int, int]


@dataclass(frozen=True)
class Graph:
    b: tuple[Q, ...]
    f: dict[Edge, Q]
    floor: Q

    @property
    def n(self) -> int:
        return len(self.b)

    def adjacency(self) -> list[dict[int, Q]]:
        adj = [{} for _ in self.b]
        for (u, v), factor in self.f.items():
            adj[u][v] = adj[v][u] = factor
        return adj

    def pairs(self) -> dict[Edge, Q]:
        return {(u, v): self.b[u] * self.b[v] * f for (u, v), f in self.f.items()}


def load(suite: str) -> dict[str, Graph]:
    cases = {}
    with gzip.open(
        ROOT / "benchmarks" / SUITES[suite], "rt", encoding="utf-8"
    ) as source:
        for line in source:
            (c,) = json.loads(line)["input"]["cases"]
            b = tuple(map(Q, c["base_cards"]))
            factors = list(map(Q, c["edge_selectivities"]))
            edges = [tuple(sorted(e)) for e in c["edges"]]
            g = Graph(b, dict(zip(edges, factors)), Q(c.get("card_floor", 0)))
            if not (
                c["name"] not in cases
                and g.n == c["n"] >= 4
                and len(g.f) == len(edges) == len(factors) == c["m"]
                and all(0 <= u < v < g.n for u, v in edges)
                and min(b) >= 1
                and min(factors) > 0
                and g.floor in (0, 1)
            ):
                raise ValueError(f"invalid case: {c['name']}")
            cases[c["name"]] = g
    return cases


def greedy(g: Graph) -> tuple[Q, Q, Q]:
    """Proper cost D, upper envelope D+ for a tree, and unperturbed root charge."""
    adj = g.adjacency()
    pairs = g.pairs()
    u, v = min(pairs, key=lambda e: (pairs[e], e))
    joined = {u, v}
    frontier = {}

    def expose(i: int) -> None:
        for j, f in adj[i].items():
            if j not in joined:
                frontier[j] = frontier.get(j, g.b[j]) * f

    expose(u)
    expose(v)
    raw = pairs[u, v]
    d = plus = Q(0)
    while len(joined) < g.n:
        if not frontier:
            raise ValueError("disconnected graph")
        d += max(g.floor, raw)
        if len(g.f) == g.n - 1:
            plus += max(g.floor, raw * (1 + SIGMA) ** (2 * len(joined) - 1))
        w = min(frontier, key=lambda j: (frontier[j], j))
        raw *= frontier.pop(w)
        joined.add(w)
        expose(w)
    return d, plus, max(g.floor, raw)


def matching(g: Graph) -> dict[int, Q]:
    """Minimum matching cost by exact edge count; the flag records use of u."""
    adj = g.adjacency()

    def visit(u: int, parent: int) -> dict[tuple[int, bool], Q]:
        best = {(0, False): Q(0)}
        for v, f in adj[u].items():
            if v == parent:
                continue
            pair = max(g.floor, g.b[u] * g.b[v] * f)
            child = visit(v, u)
            merged = {}
            for (i, used), a in best.items():
                for (j, blocked), b in child.items():
                    cost = a + b
                    key = (i + j, used)
                    merged[key] = min(merged.get(key, cost), cost)
                    if not (used or blocked):
                        key = (i + j + 1, True)
                        merged[key] = min(merged.get(key, cost + pair), cost + pair)
            best = merged
        return best

    prices = {}
    for (count, _), value in visit(0, -1).items():
        prices[count] = min(prices.get(count, value), value)
    return prices


def hull(g: Graph, active: set[Edge]) -> set[int]:
    keep = {v for e in active for v in e}
    adj = g.adjacency()
    alive = set(range(g.n))
    while leaves := {u for u in alive - keep if len(adj[u].keys() & alive) <= 1}:
        alive -= leaves
    return alive


def kernel(g: Graph) -> int:
    """Mirror expanding_kernel_mask including the stop at two vertices."""
    adj = g.adjacency()
    alive = set(range(g.n))
    while len(alive) > 2:
        leaves = []
        for u in sorted(alive):
            nb = adj[u].keys() & alive
            if len(nb) == 1 and g.b[u] * adj[u][nb.pop()] >= 1:
                leaves.append(u)
        if not leaves:
            break
        alive.difference_update(leaves[: len(alive) - 2])
    return len(alive)


def safe_size(g: Graph) -> int:
    """Largest k for which every connected set of size <= k is floor-free."""
    adj = g.adjacency()
    limit = g.n

    def visit(u: int, parent: int) -> dict[int, Q]:
        nonlocal limit
        best = {1: g.b[u]}
        for v, f in adj[u].items():
            if v == parent:
                continue
            child = visit(v, u)
            merged = best.copy()
            for i, a in best.items():
                for j, b in child.items():
                    raw = a * b * f
                    merged[i + j] = min(merged.get(i + j, raw), raw)
            best = merged
        for size, value in best.items():
            if value < g.floor:
                limit = min(limit, size - 1)
        return best

    visit(0, -1)
    return limit


def floor_audit(g: Graph, core: set[int]) -> tuple[int, int, Counter]:
    """Return globally safe count, guarded core size, and exact cut-side counts."""
    adj = g.adjacency()

    @lru_cache(None)
    def side(u: int, parent: int) -> tuple[Q, Q, frozenset[int]]:
        through = anywhere = g.b[u]
        vertices = {u}
        for v, f in adj[u].items():
            if v != parent:
                child, low, vs = side(v, u)
                through *= min(1, f * child)
                anywhere = min(anywhere, low)
                vertices.update(vs)
        return through, min(through, anywhere), frozenset(vertices)

    safe = {u for u in range(g.n) if side(u, -1)[0] >= g.floor}
    guarded = set(core)
    counts = Counter()
    for u in range(g.n):
        for v in adj[u]:
            _, low, vs = side(v, u)
            if u in core - safe and v not in core:
                guarded.update(vs)
            if len(vs) >= 2:
                group = min(len(vs).bit_length() - 1, 4)
                counts[group, "all"] += 1
                counts[group, "local"] += low >= g.floor
                counts[group, "global"] += vs <= safe
    return len(safe), len(guarded), counts


@dataclass(frozen=True)
class Stats:
    n: int
    h: int
    k: Q
    guarded: Q
    kernel: Q
    robust_one: bool
    robust_k: Q
    global_safe: int
    threshold: int
    sides: Counter
    exact_h: int | None
    exact_k: Q | None
    shifted_h: int


def tree_stats(g: Graph, opt: Q | None) -> Stats:
    residual, upper, root = greedy(g)
    prices = matching(g)
    pairs = g.pairs()

    def budget(d: Q) -> int:
        return max(i for i, c in prices.items() if c < d)

    def active(d: Q, scale: Q = Q(1)) -> set[int]:
        return hull(g, {e for e, p in pairs.items() if max(g.floor, scale * p) < d})

    core = active(residual)
    if g.floor:
        safe, guarded, counts = floor_audit(g, core)
        threshold = safe_size(g)
    else:
        safe, guarded, counts, threshold = g.n, len(core), Counter(), g.n
    exact_h = exact_k = None
    if opt is not None:
        if not 0 < opt - root <= residual:
            raise ValueError("frozen optimum inconsistent with feasible incumbent")
        exact_h = budget(opt - root)
        exact_k = Q(len(active(opt - root)), g.n)
    low = (1 - SIGMA) ** 3
    spare = residual - (g.n - 2) * g.floor
    shifted = max((i for i, c in prices.items() if c - i * g.floor < spare), default=0)
    if shifted == 0 and opt is not None and opt != residual + root:
        raise AssertionError("floor-adjusted zero budget must certify the incumbent")
    return Stats(
        g.n,
        budget(residual),
        Q(len(core), g.n),
        Q(guarded, g.n),
        Q(kernel(g), g.n),
        2 not in prices or low * prices[2] >= upper,
        Q(len(active(upper, low)), g.n),
        safe,
        threshold,
        counts,
        exact_h,
        exact_k,
        shifted,
    )


def support_count(g: Graph) -> int:
    """Count all connected supports by their unique shallowest vertex."""
    adj = g.adjacency()
    total = 0

    def visit(u: int, parent: int) -> int:
        nonlocal total
        rooted = prod(1 + visit(v, u) for v in adj[u] if v != parent)
        total += rooted
        return rooted

    visit(0, -1)
    return total


def check_small_trees() -> None:
    """Exhaustive oracle independent of DP: two laws on a six-vertex tree."""
    edges = [(0, 1), (0, 2), (0, 3), (3, 4), (4, 5)]
    for high, floor in ((3, 0), (5, 1)):
        sums = Counter()
        for tokens in product((1, high), repeat=5):
            f = {e: Q(t, 16) for e, t in zip(edges, tokens)}
            g = Graph((Q(4),) * 6, f, Q(floor))
            row = tree_stats(g, None)
            d, _, _ = greedy(g)
            prices = g.pairs()
            affordable = []
            connected = {}
            for j in range(1, g.n + 1):
                for es in combinations(edges, j):
                    vertices = frozenset(v for e in es for v in e)
                    if len(vertices) == 2 * j and sum(prices[e] for e in es) < d:
                        affordable.append(j)
                for vs in combinations(range(g.n), j):
                    inside = [f[e] for e in edges if set(e) <= set(vs)]
                    if len(inside) == j - 1:
                        connected[frozenset(vs)] = 4**j * prod(inside)

            def span(e_set: set[Edge], supports=connected) -> int:
                terminals = {v for e in e_set for v in e}
                return (
                    min(len(s) for s in supports if terminals <= s) if terminals else 0
                )

            bad = [s for s, p in connected.items() if p < floor]
            fixed = span({e for e in edges if prices[e] < 2})
            ideal_kernel = max(2, span({e for e in edges if prices[e] < 4}))
            if not (
                row.h == max(affordable)
                and len(connected) == support_count(g)
                and row.k * g.n == span({e for e in edges if prices[e] < d})
                and row.kernel * g.n == ideal_kernel
                and row.global_safe == g.n - len(set().union(*bad))
                and row.threshold == min(map(len, bad), default=g.n + 1) - 1
            ):
                raise AssertionError((tokens, row))
            sums.update(
                h=row.h,
                one=int(row.h == 1),
                k=row.k * g.n,
                kernel=ideal_kernel,
                fixed=fixed,
            )
        # Removing each edge leaves 0/4, 0/4, 2/2, 3/1 or 4/0 other edges.
        half = Q(1, 2)
        expected = (
            1
            - half**5
            + 5 * half
            + half * sum((1 - half**a) * (1 - half ** (4 - a)) for a in (0, 0, 2, 3, 4))
        )
        if sums["fixed"] != 32 * expected:
            raise AssertionError("independent active hull formula")
        print(
            f"oracle 32 F{floor} q=1/4,{high}/4",
            *(f"{name}={value / Q(32)}" for name, value in sums.items()),
        )


def check_spider_constants() -> None:
    """Endpoint comparisons for k=2, B=15, YES and NO unary spiders."""
    k, b = 2, 15
    t, shift = k * b, b + 1
    eps = Q(1, 128 * k * (t + 1) ** 2)
    alpha = 128 * k**2 / eps
    for label, items in (("YES", [5] * 6), ("NO", [4] * 3 + [6] * 3)):
        xs = [shift + x for x in items + [0] * (t - 6)]
        ys = [3 * shift + j for j in range(b)] * k
        ws = [4 * shift + j for j in range(1, b + 1)] * k
        target = (xs + ys) * (t - 1) + ws
        suffix = [sum(z >= i for z in target) for i in range(1, 6 * shift + 1)]
        base = [t * sum(z >= i for z in xs + ys) for i in range(1, 6 * shift + 1)]
        additive = sum(c * (c + 1) // 2 + c * (r - c) for c, r in zip(suffix, base))
        z = sum(x + sum(suffix[:x]) - sum(suffix[y : y + x]) for x in xs for y in ys)
        n = 1 + 2 * t**2
        u0 = (n - 1) * 16 * n * (z + 1) ** 2 + additive + Q(1, 2)
        marker = (1 + eps * b) / 2
        end = Q(1, 2) * prod(1 + eps * x for x in items) * (1 + 1 / alpha)
        c0 = 2 + (4 * k - 1) + alpha * (end - Q(1, 2)) + 1 - marker
        u1 = -(c0 // (-eps / 64)) * eps / 64 + eps / 8
        prefixes = (
            Q(1, 2) * prod(1 + eps * x for x in subset)
            for i in range(len(items) + 1)
            for subset in combinations(items, i)
        )
        best = c0 + min(max(1, x / marker) - x - (1 - marker) for x in prefixes)
        if not (best < u1 - eps / 20 if label == "YES" else best > u1 + eps / 20):
            raise AssertionError("one-marker margin")
        for floor, size, cap, gap in (
            (0, n, u0, Q(1, 4)),
            (1, 8 * k + 1, u1, eps / 20),
        ):
            power = 2 * size - 1
            radius = gap / (power * (cap + gap))
            if not (
                (1 + radius) ** power * (cap - gap)
                < cap
                < (1 - radius) ** power * (cap + gap)
            ):
                raise AssertionError("gap lost at rational radius")
            print(f"spider {label} F{floor} n={size} radius={radius} endpoints=pass")


def four_costs(g: Graph) -> list[Q]:
    """All unordered four-leaf plans: one cherry plus a third, or two cherries."""

    def charge(s: set[int]) -> Q:
        raw = prod(g.b[v] for v in s) * prod(f for e, f in g.f.items() if set(e) <= s)
        return max(g.floor, raw)

    vertices = set(range(4))
    root = charge(vertices)
    costs = []
    for e in g.f:
        pair = set(e)
        other = tuple(sorted(vertices - pair))
        if other in g.f and e < other:
            costs.append(root + charge(pair) + charge(set(other)))
        for v in other:
            if any(v in edge and pair.intersection(edge) for edge in g.f):
                costs.append(root + charge(pair) + charge(pair | {v}))
    return sorted(costs)


def recursive_tree_grid() -> None:
    """Finite-grid illustration, not continuous sampling or frozen generator replay."""
    rng = Random(971)
    repeats = 64
    for n, rho in product((20, 100), (Q(1, 3), Q(3, 4))):
        h = k = one = robust = 0
        for _ in range(repeats):
            f = {
                (rng.randrange(v), v): rho * Q(rng.randint(1, 2**20), 2**21)
                for v in range(1, n)
            }
            g = Graph((Q(2),) * n, f, Q(0))
            s = tree_stats(g, None)
            ceiling = 1 / (1 - rho)
            cutoff = min(f.values()) * ceiling
            possible = {e for e, v in f.items() if v < cutoff}
            if not (
                s.h < ceiling and n * s.k <= len(hull(g, possible)) and s.kernel == 1
            ):
                raise AssertionError("contraction bound")
            h += s.h
            k += n * s.k
            one += s.h == 1
            robust += s.robust_one
        print(
            f"grid {repeats} n={n} rho={rho} h={Q(h, repeats)} K={k / repeats}"
            f" h1={one} robust-h1={robust}"
        )


def diagnostics(cycles: dict[str, Graph]) -> None:
    check_small_trees()
    check_spider_constants()
    recursive_tree_grid()
    name = min(k for k in cycles if k.startswith("ood-clique-") and "tie-uniform" in k)
    case = cycles[name]
    clique = Graph(case.b[:4], {e: f for e, f in case.f.items() if max(e) < 4}, Q(0))
    path = {(i, i + 1): Q(1, 2) for i in range(3)}
    for label, g in (
        (name, clique),
        ("path", Graph((Q(2),) * 4, path, Q(0))),
        ("clamped", Graph((Q(1),) * 4, path, Q(1))),
    ):
        rng = Random(23)
        noise = [Q(rng.randrange(-1000, 1001), 1000) for _ in range(4 + len(g.f))]
        for sigma in (Q(0), SIGMA, SIGMA / 10):
            factors = iter(1 + sigma * z for z in noise)
            perturbed = Graph(
                tuple(b * next(factors) for b in g.b),
                {e: f * next(factors) for e, f in sorted(g.f.items())},
                g.floor,
            )
            costs = four_costs(perturbed)
            gap = min(costs[i] - costs[i - 1] for i in range(1, len(costs)))
            print(
                f"four {label} sigma={sigma} distinct={len(set(costs))}/{len(costs)} gap={gap}"
            )


def hist(values) -> str:
    return ",".join(f"{v}:{c}" for v, c in sorted(Counter(values).items()))


def quantiles(values) -> str:
    xs = sorted(values)
    return ",".join(str(xs[(p * len(xs) - 1) // 100]) for p in (50, 90, 100))


def summary(label: str, rows: list[Stats]) -> None:
    print(
        label,
        len(rows),
        sum(s.h == 1 for s in rows),
        quantiles(s.h for s in rows),
        quantiles(s.k for s in rows),
        quantiles(s.guarded for s in rows),
        quantiles(s.kernel for s in rows),
        sum(s.robust_one for s in rows),
        quantiles(s.robust_k for s in rows),
    )
    exact = [s for s in rows if s.exact_h is not None]
    if len(exact) == len(rows):
        print(
            "  OPT",
            sum(s.exact_h == 1 for s in rows),
            quantiles(s.exact_h for s in rows),
            quantiles(s.exact_k for s in rows),
        )


def floor_summary(label: str, rows: list[Stats]) -> None:
    safe = sum(s.global_safe for s in rows)
    total = sum(s.n for s in rows)
    sides = sum((s.sides for s in rows), Counter())
    print(label, "h", hist(s.h for s in rows))
    print("  floor-adjusted h", hist(s.shifted_h for s in rows))
    print("  K/n deciles", hist(ceil(10 * s.k) for s in rows))
    print(
        "  safe",
        f"{safe}/{total}",
        "empty",
        sum(s.global_safe == 0 for s in rows),
        "all",
        sum(s.global_safe == s.n for s in rows),
        "k*",
        hist(s.threshold for s in rows),
    )
    print(
        "  sides",
        *(
            "/".join(str(sides[i, t]) for t in ("global", "local", "all"))
            for i in range(1, 5)
        ),
    )


def cyclic_summary(cases: dict[str, Graph]) -> None:
    for family in ("clique", "grid", "cwing"):
        graphs = [g for name, g in cases.items() if name.startswith(f"ood-{family}-")]
        one = tied = 0
        for g in graphs:
            d, _, _ = greedy(g)
            pairs = g.pairs()
            tied += len(set(pairs.values())) < len(pairs)
            one += not any(
                a + b < d and set(e).isdisjoint(f)
                for (e, a), (f, b) in combinations(pairs.items(), 2)
            )
        print(family, len(graphs), "h1", one, "pair-ties", tied)


def main() -> None:
    with gzip.open(RUN, "rt", encoding="utf-8") as source:
        raw = json.load(source)["ood-nr-trees"]["exact-auto"]
    ood = load("OOD")
    topo = load("Topo")
    nr = load("NR")
    if ood.keys() != raw.keys() or (len(ood), len(topo), len(nr)) != (575, 369, 500):
        raise ValueError("unexpected frozen cohorts")
    floored = []
    free = []
    times = []
    no_floor = {"optimal": [], "timeout": []}
    for name, g in ood.items():
        r = raw[name]
        solved = r["status"] == "optimal"
        if not (
            r["n"] == g.n
            and r["m"] == len(g.f) == g.n - 1
            and r["status"] in ("optimal", "timeout")
            and r["optimal"] is solved
            and solved == (r["value"] is not None)
        ):
            raise ValueError(f"inconsistent status: {name}")
        row = tree_stats(g, Q(r["value"]) if solved else None)
        (floored if g.floor else free).append(row)
        if g.floor:
            group = "optimal" if solved else "timeout"
            no_floor[group].append(tree_stats(Graph(g.b, g.f, Q(0)), None))
        if not g.floor and g.n == 100:
            times.append(r["complete_algorithm_ns"])
    solved = [s for s in floored if s.exact_h is not None]
    open_rows = [s for s in floored if s.exact_h is None]
    if (len(solved), len(open_rows)) != (104, 21) or any(
        s.exact_h is None for s in free
    ):
        raise ValueError("unexpected run outcomes")
    print("trees N h1 h K/n guarded/n kernel/n robust-h1 robust-K/n (p50,p90,max)")
    summary("OOD-F0", free)
    summary("OOD-F0-n100", [s for s in free if s.n == 100])
    print("  complete_algorithm_ns", quantiles(times))
    print(
        "  connected_supports",
        quantiles(support_count(g) for g in ood.values() if g.n == 100 and not g.floor),
    )
    summary("OOD-F1", floored)
    summary("OOD-F1-optimal", solved)
    summary("OOD-F1-timeout", open_rows)
    for label, rows in no_floor.items():
        summary(f"F1-as-F0-{label}", rows)
    for n in sorted({s.n for s in floored}):
        summary(f"F1-n{n}", [s for s in floored if s.n == n])
    if any(len(g.f) != g.n - 1 or g.floor for g in nr.values()):
        raise ValueError("unexpected NR tree format")
    summary("NR", [tree_stats(g, None) for g in nr.values()])
    trees = {k: g for k, g in topo.items() if len(g.f) == g.n - 1}
    cycles = {k: g for k, g in topo.items() if k not in trees}
    if len(trees) != 240 or any(g.floor for g in topo.values()):
        raise ValueError("unexpected Topo cohort")
    for regime in ("pkfk-contracting", "mixed", "expanding", "tie-uniform"):
        summary(regime, [tree_stats(g, None) for k, g in trees.items() if regime in k])
    print("F1 counts; sides=global/local/total by size 2-3 4-7 8-15 16+")
    for label, rows in (("all", floored), ("optimal", solved), ("timeout", open_rows)):
        floor_summary(label, rows)
    cyclic_summary(cycles)
    diagnostics(cycles)


if __name__ == "__main__":
    main()
