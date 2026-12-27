"""Exact-rational lower bounds from size-indexed relaxations on a factorized tree."""

from __future__ import annotations

from collections.abc import Iterable
from fractions import Fraction
from typing import Literal, Optional, Protocol

Profile = tuple[Fraction, ...]
ChildCosts = list[list[Optional[Fraction]]]
ZERO = Fraction(0)
ONE = Fraction(1)


class FactorizedTree(Protocol):
    @property
    def base(self) -> tuple[Fraction, ...]: ...

    @property
    def edges(self) -> tuple[tuple[int, int], ...]: ...

    @property
    def factor(self) -> tuple[Fraction, ...]: ...

    @property
    def floor(self) -> Fraction: ...


def bounds(
    tree: FactorizedTree,
    mask: int,
    *,
    level: Literal["size", "anchor", "cut", "all"] = "all",
) -> dict[str, Fraction]:
    """Return root-inclusive lower bounds for the given connected support.

    The inputs are a tree with nonnegative factors/charges and a nonempty
    connected vertex mask. `level` selects independent cost/strength variants:
    `size` computes only size profiles; `anchor` adds all-vertex spine bounds;
    `cut` adds compatible immediate-child charges; `all` also combines the
    latter two, using the best anchor from the cheaper spine bound.

    Every DP entry excludes its own root: the parent charges both child roots
    once. The size DP minimizes those charges separately; the cut DP minimizes
    their sum over compatible directed component profiles before adding relaxed
    descendant costs. For an anchored state, exactly one child keeps the anchor.
    """
    support = _Support(tree, mask)
    costs = _charges(support.minimum(), tree.floor)
    n = len(costs)
    proper = _size_proper(costs)
    out = {"shape": costs[-1] + proper[n]}

    if level in ("anchor", "all"):
        anchor_proper, anchor, sibling_proper = max(
            (support.spine(v) for v in support.vertices), key=lambda choice: choice[0]
        )
        out["shape_anchor"] = costs[-1] + anchor_proper
    if level in ("cut", "all"):
        cut_proper = _cut_proper(support.cut_child_costs())
        out["shape_cut"] = costs[-1] + cut_proper[n]
    if level == "all":
        sibling = [max(a, b) for a, b in zip(cut_proper, sibling_proper)]
        anchored = _cut_proper(support.cut_child_costs(anchor), sibling)
        out["shape_anchor_cut"] = costs[-1] + anchored[n]
    return out


def minimum_cards(
    tree: FactorizedTree, mask: int, *, anchor: int | None = None
) -> Profile:
    """Exact minimum C(X) by size (index k−1 for size k), including singleton C.

    X ranges over connected sub-supports of mask, optionally containing anchor.
    Unlike C(X), the cost of a singleton plan is always zero.
    """
    support = _Support(tree, mask)
    if anchor is not None and anchor not in support.vertices:
        raise ValueError("anchor must belong to support")
    raw = support.minimum() if anchor is None else support.rooted(anchor)
    return tuple(max(tree.floor, card) for card in raw)


class _Support:
    def __init__(self, tree: FactorizedTree, mask: int):
        if not 0 < mask < 1 << len(tree.base):
            raise ValueError("support must be a nonempty mask in the tree")
        self.tree = tree
        self.vertices = tuple(v for v in range(len(tree.base)) if mask & (1 << v))
        self.adjacency: dict[int, list[tuple[int, Fraction]]] = {
            v: [] for v in self.vertices
        }
        self.edges: list[tuple[int, int]] = []
        for (u, v), factor in zip(tree.edges, tree.factor):
            if u in self.adjacency and v in self.adjacency:
                self.edges.append((u, v))
                self.adjacency[u].append((v, factor))
                self.adjacency[v].append((u, factor))
        if len(self.edges) != len(self.vertices) - 1:
            raise ValueError("support must be connected")
        self._rooted: dict[tuple[int, int], Profile] = {}

    def minimum(self) -> Profile:
        # Each connected subtree has one shallowest vertex in this orientation.
        return _pointwise_min(
            self.rooted(u, p) for u, p, _ in self.orient(self.vertices[0])
        )

    def spine(self, anchor: int) -> tuple[Fraction, int, list[Fraction]]:
        # Siblings may be anywhere in a component of S−anchor, not just at
        # the boundary neighbor. Every non-anchor topmost vertex is allowed.
        nonanchor = _pointwise_min(
            self.rooted(u, p) for u, p, _ in self.orient(anchor)[1:]
        )
        sibling_cards = _charges(nonanchor, self.tree.floor)
        sibling_proper = _size_proper(sibling_cards)
        sibling_total = [a + b for a, b in zip(sibling_proper[1:], sibling_cards)]
        anchor_cards = _charges(self.rooted(anchor), self.tree.floor)
        anchor_total = [ZERO]
        proper = ZERO
        for k, card in enumerate(anchor_cards[1:], 2):
            proper = min(
                anchor_total[k - j - 1] + other
                for j, other in enumerate(sibling_total[: k - 1], 1)
            )
            anchor_total.append(card + proper)
        return proper, anchor, sibling_proper

    def cut_child_costs(self, anchor: int | None = None) -> ChildCosts:
        n = len(self.vertices)
        rows: ChildCosts = [[None] * k for k in range(n + 1)]
        floor = self.tree.floor
        if anchor is None:
            for u, v in self.edges:
                left = _charges(self.rooted(u, v), floor)
                right = _charges(self.rooted(v, u), floor)
                _record_cuts(rows, left, right, 1, symmetric=True)
            return rows

        # Carry raw profiles containing the anchor through each outward edge.
        # The path is mandatory: its length fixes the first feasible size.
        required: dict[int, tuple[int, Profile]] = {}
        for u, parent, factor in self.orient(anchor):
            if u != anchor:
                start, prefix = required.pop(u)
                start += 1
                prefix = _merge((self.tree.base[u],), prefix, factor, optional=False)
            for v, _ in self.adjacency[u]:
                if v == parent:
                    continue
                if u == anchor:
                    start, left = 1, self.rooted(u, v)
                else:
                    left = prefix
                    for w, fw in self.adjacency[u]:
                        if w != parent and w != v:
                            left = _merge(left, self.rooted(w, u), fw)
                required[v] = (start, left)
                right = _charges(self.rooted(v, u), floor)
                _record_cuts(rows, _charges(left, floor, start), right, start)
        return rows

    def orient(self, root: int) -> list[tuple[int, int, Fraction]]:
        order = [(root, -1, ONE)]
        for u, parent, _ in order:
            order.extend(
                (v, u, factor) for v, factor in self.adjacency[u] if v != parent
            )
        return order

    def rooted(self, root: int, exclude: int = -1) -> Profile:
        key = root, exclude
        if key not in self._rooted:
            profile = (self.tree.base[root],)
            for neighbor, factor in self.adjacency[root]:
                if neighbor != exclude:
                    profile = _merge(profile, self.rooted(neighbor, root), factor)
            self._rooted[key] = profile
        return self._rooted[key]


def _size_proper(costs: Profile) -> list[Fraction]:
    proper = [ZERO] * (min(len(costs), 1) + 1)
    total = proper.copy()
    for k, charge in enumerate(costs[1:], 2):
        lower = min(total[i] + total[k - i] for i in range(1, k // 2 + 1))
        proper.append(lower)
        total.append(charge + lower)
    return proper


def _cut_proper(
    cuts: ChildCosts, sibling: list[Fraction] | None = None
) -> list[Fraction]:
    proper = [ZERO, ZERO]
    if sibling is None:
        sibling = proper
    for k, row in enumerate(cuts[2:], 2):
        proper.append(
            min(
                charge + proper[i] + sibling[k - i]
                for i, charge in enumerate(row)
                if charge is not None
            )
        )
    return proper


def _record_cuts(
    rows: ChildCosts,
    left: Profile,
    right: Profile,
    start: int,
    *,
    symmetric: bool = False,
) -> None:
    for i, a in enumerate(left, start):
        for j, b in enumerate(right, 1):
            row = rows[i + j]
            value = a + b
            best = row[i]
            if best is None or value < best:
                row[i] = value
                if symmetric:
                    row[j] = value


def _charges(raw: Profile, floor: Fraction, start: int = 1) -> Profile:
    return tuple(ZERO if k == 1 else max(floor, v) for k, v in enumerate(raw, start))


def _pointwise_min(profiles: Iterable[Profile]) -> Profile:
    result: list[Fraction] = []
    for row in profiles:
        overlap = min(len(result), len(row))
        for i in range(overlap):
            result[i] = min(result[i], row[i])
        result.extend(row[overlap:])
    return tuple(result)


def _merge(
    a: Profile, b: Profile, factor: Fraction, *, optional: bool = True
) -> Profile:
    # Keep raw products here: clamping partial products is not compositional.
    products = tuple(v * factor for v in b)
    if optional:
        products = (ONE, *products)
    out = [x * products[0] for x in a]
    out.extend(a[-1] * y for y in products[1:])
    for i, x in enumerate(a[:-1]):
        for k, y in enumerate(products[1:], i + 1):
            out[k] = min(out[k], x * y)
    return tuple(out)
