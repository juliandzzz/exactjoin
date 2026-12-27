"""Lower bounds on the proper-join cost of plans with at least three cherries."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from math import prod
from typing import TYPE_CHECKING, Optional

if TYPE_CHECKING:
    from strong_tree import Tree

Adjacency = list[list[tuple[int, int]]]
Profile = tuple[Optional[Fraction], ...]
ZERO = Fraction(0)
ONE = Fraction(1)
EMPTY = (ZERO, None, None, None)
UNREACHABLE = (None,) * 4


@dataclass(frozen=True)
class CherryBounds:
    d: Profile  # d[j]: exact minimum raw cherry charge over size-j matchings.
    by_root: dict[int, Fraction | None]
    split_by_root: dict[int, Fraction | None] | None

    @property
    def residual(self) -> Fraction | None:
        """Proper-join lower bound; None means no root admits three cherries."""
        return min((v for v in self.by_root.values() if v is not None), default=None)


def bounds(tree: Tree, mask: int, *, split_local: bool = False) -> CherryBounds:
    """Root-conditioned matching excess on a nonempty connected tree support.

    Each proper join cuts a different edge e and costs at least λ(e), the
    minimum charge of a connected extension of e. A cherry pays the excess
    C(e)−λ(e) in addition. Choose an exact size-three matching of cherries
    excluding the root edge, with one on each nonsingleton side of that cut.
    The optional split-local variant also computes λ within each root side.
    Neither result includes C(mask): compare the residual to U−C(mask).
    """
    cuts = tuple(tree.cuts(mask))
    adj: Adjacency = [[] for _ in tree.base]
    pair = {}
    for _, _, e in cuts:
        u, v = tree.edges[e]
        adj[u].append((v, e))
        adj[v].append((u, e))
        pair[e] = tree.base[u] * tree.base[v] * tree.factor[e]
    cards = {e: max(tree.floor, p) for e, p in pair.items()}
    root = (mask & -mask).bit_length() - 1
    pair_profiles = _profiles(adj, cards)
    d, _ = pair_profiles(root, -1)
    pair_profiles.cache_clear()
    minima = _edge_minima(tree, adj, pair)
    excess = _profiles(adj, {e: cards[e] - minima[e] for e in cards})
    lambda_total = sum(minima.values(), ZERO)
    by_root = {}
    split_by_root = {} if split_local else None
    for left, right, e in cuts:
        u, v = tree.edges[e]
        side_u, side_v = (left, right) if left >> u & 1 else (right, left)
        need_u, need_v = (
            int(bool(side_u & (side_u - 1))),
            int(bool(side_v & (side_v - 1))),
        )
        candidate = _root_excess(excess, u, v, need_u, need_v)
        by_root[e] = None if candidate is None else lambda_total - minima[e] + candidate
        if split_by_root is not None:
            if candidate is None:
                split_by_root[e] = None
                continue
            local = _edge_minima(tree, adj, pair, omit=e)
            profile = _profiles(adj, {f: cards[f] - q for f, q in local.items()})
            split_excess = _root_excess(profile, u, v, need_u, need_v)
            profile.cache_clear()
            assert split_excess is not None
            split_by_root[e] = sum(local.values(), ZERO) + split_excess
    excess.cache_clear()
    return CherryBounds(d, by_root, split_by_root)


def _edge_minima(tree: Tree, adj: Adjacency, pair: dict[int, Fraction], omit: int = -1):
    @cache
    def attach(v: int, parent: int, e: int) -> Fraction:
        take = (
            tree.base[v]
            * tree.factor[e]
            * prod(attach(u, v, f) for u, f in adj[v] if u != parent and f != omit)
        )
        return min(ONE, take)

    minima = {}
    for e, raw in pair.items():
        if e == omit:
            continue
        v, u = tree.edges[e]
        branch_v = prod(attach(w, v, f) for w, f in adj[v] if w != u and f != omit)
        branch_u = prod(attach(w, u, f) for w, f in adj[u] if w != v and f != omit)
        minima[e] = max(tree.floor, raw * branch_v * branch_u)
    attach.cache_clear()
    return minima


def _profiles(adj: Adjacency, weights: dict[int, Fraction]):
    @cache
    def subtree(v: int, parent: int) -> tuple[Profile, Profile]:
        # Track whether v has already used a matching edge to a child.
        unused, used = EMPTY, UNREACHABLE
        for u, e in adj[v]:
            if u == parent:
                continue
            available, reserved = subtree(u, v)
            merged = _convolve(unused, reserved)
            take = (None, *(None if q is None else q + weights[e] for q in merged[:3]))
            used = _minimum(take, _convolve(used, available))
            unused = _convolve(unused, available)
        return _minimum(unused, used), unused

    return subtree


def _root_excess(profile, u: int, v: int, need_u: int, need_v: int) -> Fraction | None:
    lhs, _ = profile(u, v)
    rhs, _ = profile(v, u)
    return min(
        (
            lhs[i] + rhs[3 - i]
            for i in range(need_u, 4 - need_v)
            if lhs[i] is not None and rhs[3 - i] is not None
        ),
        default=None,
    )


def _convolve(left: Profile, right: Profile) -> Profile:
    return tuple(
        min(
            (
                left[i] + right[j - i]
                for i in range(j + 1)
                if left[i] is not None and right[j - i] is not None
            ),
            default=None,
        )
        for j in range(4)
    )


def _minimum(left: Profile, right: Profile) -> Profile:
    return tuple(
        a if b is None or (a is not None and a <= b) else b for a, b in zip(left, right)
    )
