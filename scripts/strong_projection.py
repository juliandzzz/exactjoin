"""Exact-rational lower bounds from edge-disjoint projections of a factorized tree.

Intersecting connected subtrees of a tree gives a connected subtree or the empty
set. Deleting noncore leaves from a valid plan and suppressing unary nodes thus
yields a valid plan on a connected core. A join survives iff its unique split
edge is in that core. Partitioning edges into connected blocks counts each join
exactly once, even when two blocks share a vertex.

For a connected projected support U, each component outside its core attaches
to one core vertex. Optional product-minimizing branches can be chosen
independently, and applying the cardinality floor after minimization is exact.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import prod
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from strong_tree import Tree


@dataclass(frozen=True)
class _State:
    raw: Fraction
    free: Fraction
    cherry: Fraction | None


@dataclass(frozen=True)
class _Block:
    free: Fraction
    cherry: Fraction
    roots: tuple[tuple[Fraction, Fraction | None], ...]


_VARIANTS = {
    "projection_pair": (2, False),
    "projection_triples": (3, True),
    "projection_mass8": (8, False),
    "projection_gain8": (8, True),
}


def bounds(
    tree: Tree,
    mask: int,
    variants: tuple[str, ...] = tuple(_VARIANTS),
) -> dict[str, Fraction]:
    """Evaluate edge-block projections on a nonempty connected tree support.

    The pair partition is the support-local edge-λ/root/cherry bound. The
    optional variant selection controls which charts are built and timed.
    """
    settings = {key: _VARIANTS[key] for key in variants}
    size = bin(mask).count("1")
    if size <= 2:
        return dict.fromkeys(settings, tree.card(mask) if size == 2 else Fraction(0))
    p = _Projection(tree, mask)
    return {
        key: p.value(p.partition(size, gain)) for key, (size, gain) in settings.items()
    }


class _Projection:
    def __init__(self, tree: Tree, mask: int):
        self.tree = tree
        self.mask = mask
        self.adj: list[list[tuple[int, int]]] = [[] for _ in tree.base]
        self.splits = {}
        self.pair_masks = {}
        self.pair_costs = {}
        self.messages: dict[tuple[int, int], Fraction] = {}
        self.blocks: dict[int, _Block] = {}
        self.gains: dict[int, Fraction] = {}
        for left, _, e in tree.cuts(mask):
            u, v = tree.edges[e]
            self.splits[e] = left
            self.adj[u].append((v, e))
            self.adj[v].append((u, e))
            self.pair_masks[e] = (1 << u) | (1 << v)
            self.pair_costs[e] = max(
                tree.floor, tree.base[u] * tree.base[v] * tree.factor[e]
            )

    def partition(self, size: int, gain: bool) -> list[_Block]:
        remaining = set(self.splits)
        blocks = []
        gains = self._edge_gains() if gain else {}
        priority = {
            e: (gains.get(e, Fraction(0)), self.pair_costs[e], -e) for e in remaining
        }
        for e in sorted(priority, key=priority.__getitem__, reverse=True):
            if e not in remaining:
                continue
            edges = [e]
            core = self.pair_masks[e]
            remaining.remove(e)
            frontier = self._incident(core) & remaining if size > 2 else set()
            while frontier and len(edges) < size - 1:
                e = max(frontier, key=priority.__getitem__)
                added = self.pair_masks[e] & ~core
                core |= added
                edges.append(e)
                remaining.remove(e)
                frontier.remove(e)
                frontier.update(self._incident(added) & remaining)
            blocks.append(self._block(core, edges))
        return blocks

    def value(self, blocks: list[_Block]) -> Fraction:
        """Charge the true root; allocate one actual proper cherry to a block."""
        regular = sum(b.free for b in blocks)
        extras = sorted((b.cherry - b.free, i) for i, b in enumerate(blocks))[:2]
        best = None
        for i, b in enumerate(blocks):
            other_cherry = next((delta for delta, j in extras if j != i), None)
            for proper, proper_cherry in b.roots:
                choices = []
                if proper_cherry is not None:
                    choices.append(proper_cherry)
                if other_cherry is not None:
                    choices.append(proper + other_cherry)
                if choices:
                    candidate = regular - b.free + min(choices)
                    best = candidate if best is None else min(best, candidate)
        assert best is not None  # The support has at least three vertices.
        return self.tree.card(self.mask) + best

    def _incident(self, mask: int) -> set[int]:
        return {e for u in _vertices(mask) for _, e in self.adj[u]}

    def _edge_gains(self) -> dict[int, Fraction]:
        """Score edges by their best three-vertex relaxation gain over separate pairs."""
        if self.gains:
            return self.gains
        self.gains = dict.fromkeys(self.splits, Fraction(0))
        for neighbors in self.adj:
            # Cap selector work at six adjacent pairs per vertex, even at hubs.
            edges = sorted(
                (e for _, e in neighbors), key=lambda e: (-self.pair_costs[e], e)
            )[:4]
            for e, f in combinations(edges, 2):
                a, b = self.pair_masks[e], self.pair_masks[f]
                gain = (
                    self._block(a | b, [e, f]).free
                    - self._block(a, [e]).free
                    - self._block(b, [f]).free
                )
                self.gains[e] = max(self.gains[e], gain)
                self.gains[f] = max(self.gains[f], gain)
        return self.gains

    def _block(self, core: int, edges: list[int]) -> _Block:
        if core in self.blocks:
            return self.blocks[core]
        factors = self.tree.factor
        floor = self.tree.floor
        base = {
            v: self.tree.base[v]
            * prod(
                self._incoming(v, u, e) for u, e in self.adj[v] if not (core >> u & 1)
            )
            for v in _vertices(core)
        }

        def options(mask: int):
            for e in edges:
                if mask & self.pair_masks[e] == self.pair_masks[e]:
                    left = mask & self.splits[e]
                    yield e, chart(left), chart(mask ^ left)

        @cache
        def chart(mask: int) -> _State:
            if not (mask & (mask - 1)):
                return _State(base[mask.bit_length() - 1], Fraction(0), None)
            choices = list(options(mask))
            e, left, right = choices[0]
            raw = left.raw * right.raw * factors[e]
            charge = max(floor, raw)
            if bin(mask).count("1") == 2:
                return _State(raw, charge, self.pair_costs[e])
            free = min(l.free + r.free for _, l, r in choices)
            cherry = min(
                c for _, l, r in choices if (c := _proper_cherry(l, r)) is not None
            )
            return _State(raw, charge + free, charge + cherry)

        root = chart(core)
        assert root.cherry is not None
        roots = tuple(
            (l.free + r.free, _proper_cherry(l, r)) for _, l, r in options(core)
        )
        block = _Block(root.free, root.cherry, roots)
        chart.cache_clear()
        self.blocks[core] = block
        return block

    def _incoming(self, parent: int, vertex: int, edge: int) -> Fraction:
        """Minimum multiplier of the optional component beyond parent→vertex."""
        key = parent, vertex
        if key not in self.messages:
            attach = (
                self.tree.base[vertex]
                * self.tree.factor[edge]
                * prod(
                    self._incoming(vertex, u, e)
                    for u, e in self.adj[vertex]
                    if u != parent
                )
            )
            self.messages[key] = min(Fraction(1), attach)
        return self.messages[key]


def _proper_cherry(left: _State, right: _State) -> Fraction | None:
    left_cherry = None if left.cherry is None else left.cherry + right.free
    right_cherry = None if right.cherry is None else right.cherry + left.free
    if left_cherry is None:
        return right_cherry
    if right_cherry is None:
        return left_cherry
    return min(left_cherry, right_cherry)


def _vertices(mask: int):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit
