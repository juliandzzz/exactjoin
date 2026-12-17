"""Exact tree-product charges and frozen witnesses for strong-bound experiments."""

import gzip
import json
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
HARD = {
    *(f"nr-tree-n050-{i:03}" for i in [23, 51, 1, 17, 16]),
    *(f"nr-tree-n060-{i:03}" for i in [4, 66, 67, 68, 73, 74, 80]),
}


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


class Tree:
    def __init__(self, case):
        self.base = tuple(map(Fraction, case["base_cards"]))
        self.factor = tuple(map(Fraction, case["edge_selectivities"]))
        self.edges = tuple(map(tuple, case["edges"]))
        self.floor = Fraction(case.get("card_floor", 0))
        self.full = (1 << len(self.base)) - 1
        self.adj = [[] for _ in self.base]
        for i, (u, v) in enumerate(self.edges):
            self.adj[u].append((v, i))
            self.adj[v].append((u, i))
        self.sides = tuple(self.component(u, v) for u, v in self.edges)
        self._raw = {}
        self._exact = {}

    def component(self, root, excluded):
        stack = [(root, excluded)]
        mask = 0
        while stack:
            at, parent = stack.pop()
            mask |= 1 << at
            stack.extend((v, at) for v, _ in self.adj[at] if v != parent)
        return mask

    def cuts(self, mask):
        for i, (u, v) in enumerate(self.edges):
            if (mask >> u) & (mask >> v) & 1:
                left = mask & self.sides[i]
                yield left, mask ^ left, i

    def raw(self, mask):
        result = self._raw.get(mask)
        if result is None:
            result = Fraction(1)
            for v in vertices(mask):
                result *= self.base[v]
            for i, (u, v) in enumerate(self.edges):
                if (mask >> u) & (mask >> v) & 1:
                    result *= self.factor[i]
            self._raw[mask] = result
        return result

    def card(self, mask):
        return max(self.floor, self.raw(mask))

    def exact(self, mask):
        if bin(mask).count("1") == 1:
            return Fraction(0)
        if mask not in self._exact:
            self._exact[mask] = self.card(mask) + min(
                self.exact(a) + self.exact(b) for a, b, _ in self.cuts(mask)
            )
        return self._exact[mask]

    def witness(self, plan):
        """Return (support, cost, largest-child path); reject invalid frozen witnesses."""
        if isinstance(plan, int):
            mask = 1 << plan
            return mask, Fraction(0), [(mask, Fraction(0))]
        left, right = (self.witness(branch) for branch in plan)
        a, b = left[0], right[0]
        assert a & b == 0 and any((x == a or y == a) for x, y, _ in self.cuts(a | b))
        cost = self.card(a | b) + left[1] + right[1]
        larger = max((left, right), key=lambda row: (bin(row[0]).count("1"), -row[0]))
        return a | b, cost, [(a | b, cost)] + larger[2]


def hard_supports():
    corpus = ROOT / "benchmarks/neumann-radke-trees/nr-trees-n20-60.jsonl.gz"
    with gzip.open(corpus, "rt") as stream:
        cases = {
            case["name"]: case
            for line in stream
            for case in json.loads(line)["input"]["cases"]
            if case["name"] in HARD
        }
    with gzip.open(ROOT / "docs/tracks/gaps-cases.jsonl.gz", "rt") as stream:
        for line in stream:
            row = json.loads(line)
            name = row["case"]
            if name not in cases:
                continue
            tree = Tree(cases[name])
            proven = row["opt"]["status"] == "optimal"
            ref = (
                row["opt"]
                if proven
                else min(
                    (
                        entry
                        for entry in row.values()
                        if isinstance(entry, dict) and entry.get("plan") is not None
                    ),
                    key=lambda entry: Fraction(entry["value"]),
                )
            )
            full, value, path = tree.witness(ref["plan"])
            assert full == tree.full and value == Fraction(ref["value"])
            for depth, (mask, cost) in enumerate(path[:5]):
                yield name, depth, tree, mask, cost, proven
