"""Count small-side choices at one fixed strict cap per NR60 tree, without running a solver.

Emit one JSON line per case and one pooled line. For each metric ``le`` holds
counts meeting the inclusive thresholds and ``n`` is the denominator. This counts
structural choices at the initial cap, not actual solver visits or join timing.
"""

from __future__ import annotations

import argparse
from collections import Counter
from collections.abc import Iterator
from dataclasses import dataclass
from fractions import Fraction
import gzip
import json
from math import prod
from pathlib import Path

from bench_suite_io import parse_number, read_suite, validate_case


ROOT = Path(__file__).resolve().parents[1]
NR_INPUT = ROOT / "benchmarks/neumann-radke-trees/nr-trees-n20-60.jsonl.gz"
LIMITS = (16, 128, 2048)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cases", nargs="+", type=int, help="NR60 case numbers (at most seven)")
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--cap", nargs="+", metavar="U", help="one exact initial cap per case, in order")
    group.add_argument("--baseline", type=Path, help="instrumented JSONL[.gz] with initial_incumbent")
    group.add_argument("--goo", action="store_true", help="use an offline GOO feasible UB, not OPT")
    args = parser.parse_args()
    names = [f"nr-tree-n060-{i:03d}" for i in args.cases]
    if len(names) != len(set(names)) or len(names) > 7:
        parser.error("expected one to seven distinct case IDs")
    cases = {case["name"]: case for case in read_suite(NR_INPUT) if case["name"] in names}
    if missing := set(names) - cases.keys():
        parser.error(f"unknown cases: {sorted(missing)}")
    if args.baseline is not None:
        caps = baseline_caps(args.baseline, names)
        cap_source = str(args.baseline)
    elif args.goo:
        caps = {}
        cap_source = "offline-goo-feasible-upper-bound"
    else:
        if len(args.cap) != len(names):
            parser.error("expected one --cap value per case")
        caps = dict(zip(names, map(parse_number, args.cap)))
        cap_source = "supplied-initial-incumbent"

    aggregate = Distribution()
    for name in names:
        tree = Tree(validate_case(cases[name]))
        cap = tree.goo_upper_bound() if args.goo else caps[name]
        report = census(tree, cap)
        aggregate.update(report)
        print(json.dumps({"case": name, "cap_source": cap_source, "U": str(cap),
                          "C(V)": str(tree.root), "D": str(cap - tree.root), **report.summary()}))
    print(json.dumps({"cases": len(names), "cap_source": cap_source, **aggregate.summary()}))


def baseline_caps(path: Path, names: list[str]) -> dict[str, Fraction]:
    caps: dict[str, Fraction] = {}
    opener = gzip.open if path.suffix == ".gz" else open
    with opener(path, "rt", encoding="utf-8") as handle:
        for line in handle:
            row = json.loads(line)
            name = row["case"]
            if row.get("role", "baseline") != "baseline":
                continue
            if name in names:
                stats = row["stats"] if "stats" in row else row
                if "initial_incumbent" not in stats:
                    continue
                cap = parse_number(stats["initial_incumbent"])
                if name in caps and caps[name] != cap:
                    raise ValueError(f"different instrumented caps for {name}")
                caps[name] = cap
    if missing := set(names) - caps.keys():
        raise ValueError(f"no initial incumbents in {path} for {sorted(missing)}")
    return caps


def census(tree: Tree, cap: Fraction) -> Distribution:
    """Use only the initial residual D; do not tighten from any hypothetical witness."""
    residual = cap - tree.root
    edges = sorted((cost, edge) for edge, cost in tree.edge_costs.items() if cost < residual)
    result = Distribution()
    result.cheap_edges = len(edges)
    for i, (ca, a) in enumerate(edges):
        for j in range(i + 1, len(edges)):
            cb, b = edges[j]
            pair_cost = ca + cb
            if pair_cost >= residual:
                break
            if a & b:
                continue
            result.pairs += 1
            for cc, c in edges[j + 1:]:
                if pair_cost + cc >= residual:
                    break
                if not c & (a | b):
                    result.triples += 1
            cuts = list(tree.biparts(a, b))
            hull = a | b
            for edge, _, _ in cuts:
                hull |= edge
            groups = tree.groups(hull)
            for _, left, right in cuts:
                result.observe(side(left, groups), side(right, groups))
    return result


@dataclass(frozen=True)
class Side:
    vertices: int
    outside: int
    vertex_box: int
    ideals: int
    blocks_by_anchor: tuple[int, ...]

    @property
    def prefix_box(self) -> int:
        return prod(1 + blocks for blocks in self.blocks_by_anchor)


@dataclass(frozen=True)
class Group:
    anchor: int
    outside: int
    ideals: int
    blocks: int


def side(support: int, groups: tuple[Group, ...]) -> Side:
    local = [g for g in groups if support & (1 << g.anchor)]
    return Side(bin(support).count("1"), sum(g.outside for g in local),
                prod(1 + g.outside for g in local), prod(g.ideals for g in local),
                tuple(sorted(g.blocks for g in local)))


class Tree:
    """Floor-free exact product with both orientations of each singleton multiplier."""

    def __init__(self, case: dict):
        n = case["n"]
        self.full = (1 << n) - 1
        if "card_floor" in case or "cards" in case or len(case["edges"]) != n - 1:
            raise ValueError(f"not a floor-free factorized tree: {case['name']}")
        self.bases = tuple(map(parse_number, case["base_cards"]))
        self.adj: list[dict[int, Fraction]] = [{} for _ in range(n)]
        edge_factors = tuple(map(parse_number, case["edge_selectivities"]))
        self.edge_costs = {}
        for (u, v), f in zip(case["edges"], edge_factors):
            self.adj[u][v] = self.adj[v][u] = f
            self.edge_costs[1 << u | 1 << v] = self.bases[u] * self.bases[v] * f
        self.root = prod(self.bases) * prod(edge_factors)
        self.components: dict[int, int] = {}
        if self._subtree(0, -1) != self.full:
            raise ValueError(f"disconnected tree: {case['name']}")
        self.branches: dict[tuple[int, int], Branch] = {}

    def biparts(self, a: int, b: int) -> Iterator[tuple[int, int, int]]:
        for edge, part in self.components.items():
            if part & a == a and not part & b:
                yield edge, part, self.full ^ part
            elif part & b == b and not part & a:
                yield edge, self.full ^ part, part

    def groups(self, hull: int) -> tuple[Group, ...]:
        """Group optional pendant components by structural (not temporal) anchor."""
        result = []
        for u, adj in enumerate(self.adj):
            if not hull & (1 << u):
                continue
            children = [self._branch(u, v) for v in adj if not hull & (1 << v)]
            if children:
                result.append(Group(u, sum(c.outside for c in children),
                                    prod(1 + c.ideals for c in children),
                                    sum(c.head.blocks for c in children)))
        return tuple(result)

    def goo_upper_bound(self) -> Fraction:
        """Greedily contract the connected component pair with smallest output."""
        owner = [1 << u for u in range(len(self.adj))]
        values = {mask: b for mask, b in zip(owner, self.bases)}
        edges = [(u, v, f) for u, adj in enumerate(self.adj) for v, f in adj.items() if u < v]
        total = Fraction(0)
        while len(values) > 1:
            value, a, b = min((values[owner[u]] * values[owner[v]] * f, owner[u], owner[v])
                              for u, v, f in edges if owner[u] != owner[v])
            total += value
            del values[a], values[b]
            values[a | b] = value
            owner = [a | b if m in (a, b) else m for m in owner]
        assert total >= self.root == values[self.full]
        return total

    def _subtree(self, u: int, parent: int) -> int:
        part = 1 << u
        for v in self.adj[u]:
            if v != parent:
                part |= self._subtree(v, u)
        if parent >= 0:
            self.components[1 << u | 1 << parent] = part
        return part

    def _branch(self, parent: int, u: int) -> Branch:
        key = (parent, u)
        if key not in self.branches:
            children = [self._branch(u, v) for v in sorted(self.adj[u]) if v != parent]
            q = self.bases[u] * self.adj[u][parent]
            self.branches[key] = Branch(1 + sum(c.outside for c in children),
                                        prod(1 + c.ideals for c in children),
                                        normalize(u, q, [c.head for c in children]))
        return self.branches[key]


@dataclass(frozen=True)
class Block:
    first: int
    t: Fraction
    c: Fraction
    rank: tuple[bool, Fraction]
    children: tuple[Block, ...]
    blocks: int


@dataclass(frozen=True)
class Branch:
    outside: int
    ideals: int
    head: Block


def normalize(u: int, q: Fraction, pool: list[Block]) -> Block:
    """Native bottom-up IKKBZ fusion: merge while child rank <= parent rank."""
    t = c = q
    rank = affine_rank(t, c)
    while pool:
        i = min(range(len(pool)), key=lambda j: (pool[j].rank, pool[j].first))
        child = pool[i]
        if child.rank > rank:
            break
        pool[i] = pool[-1]
        pool.pop()
        c += t * child.c
        t *= child.t
        rank = affine_rank(t, c)
        pool.extend(child.children)
    return Block(u, t, c, rank, tuple(pool), 1 + sum(child.blocks for child in pool))


def affine_rank(t: Fraction, c: Fraction) -> tuple[bool, Fraction]:
    return c != 0, (t - 1) / c if c else Fraction(0)


class Distribution:
    def __init__(self):
        self.cheap_edges = self.pairs = self.triples = self.cuts = 0
        self.metrics: dict[str, Counter[int]] = {k: Counter() for k in (
            "ideal_count", "min_ideal_count_either_side", "vertex_box", "prefix_box",
            "min_prefix_box_either_side", "anchors",
            "outside_vertices", "total_blocks", "blocks_per_anchor",
        )}
        self.signatures: Counter[tuple[int, ...]] = Counter()
        self.attachment_patterns: Counter[str] = Counter()

    def observe(self, a: Side, b: Side) -> None:
        # Match the solver; the first side carries the cheaper cherry (bitmask breaks ties).
        chosen = min((a, b), key=lambda s: (s.vertex_box, s.vertices))
        assert 1 <= chosen.prefix_box <= min(chosen.vertex_box, chosen.ideals)
        self.cuts += 1
        self.signatures[chosen.blocks_by_anchor] += 1
        anchors = len(chosen.blocks_by_anchor)
        if anchors == 0:
            pattern = "none"
        elif chosen.outside == 1:
            pattern = "one_vertex"
        elif anchors == 1:
            pattern = "one_shared_anchor"
        elif anchors == chosen.outside:
            pattern = "all_distinct_anchors"
        else:
            pattern = "multiple_with_shared_anchor"
        self.attachment_patterns[pattern] += 1
        for k, value in (
            ("ideal_count", chosen.ideals), ("vertex_box", chosen.vertex_box),
            ("min_ideal_count_either_side", min(a.ideals, b.ideals)),
            ("prefix_box", chosen.prefix_box),
            ("min_prefix_box_either_side", min(a.prefix_box, b.prefix_box)),
            ("anchors", anchors), ("outside_vertices", chosen.outside),
            ("total_blocks", sum(chosen.blocks_by_anchor)),
        ):
            self.metrics[k][value] += 1
        self.metrics["blocks_per_anchor"].update(chosen.blocks_by_anchor)

    def update(self, other: Distribution) -> None:
        self.cheap_edges += other.cheap_edges
        self.pairs += other.pairs
        self.triples += other.triples
        self.cuts += other.cuts
        for name, counts in self.metrics.items():
            counts.update(other.metrics[name])
        self.signatures.update(other.signatures)
        self.attachment_patterns.update(other.attachment_patterns)

    def summary(self) -> dict:
        groups = self.metrics["anchors"]
        return {
            "cheap_edges": self.cheap_edges, "affordable_pairs": self.pairs,
            "affordable_triples": self.triples, "pair_cuts": self.cuts,
            "anchor_classes": {"none": groups[0], "one": groups[1],
                               "multiple": self.cuts - groups[0] - groups[1]},
            "attachment_patterns": dict(sorted(self.attachment_patterns.items())),
            "block_signatures": [(key, count) for key, count in sorted(self.signatures.items())],
            **{name: summarize(hist) for name, hist in self.metrics.items()},
        }


def summarize(hist: Counter[int]) -> dict:
    n = sum(hist.values())
    if n == 0:
        return {"n": 0}
    middle = ((n - 1) // 2, n // 2)
    values = []
    cumulative = 0
    for value, count in sorted(hist.items()):
        values.extend(value for index in middle if cumulative <= index < cumulative + count)
        cumulative += count
    med = Fraction(sum(values), 2)
    return {"n": n, "min": min(hist), "median": str(med), "max": max(hist),
            "le": {limit: sum(count for val, count in hist.items() if val <= limit)
                   for limit in LIMITS}}


if __name__ == "__main__":
    main()
