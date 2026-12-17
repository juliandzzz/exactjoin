"""Lower bounds from a cut-centered relaxation of the final join suffix."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction

from strong_tree import Tree

ZERO = Fraction(0)
ONE = Fraction(1)


def bounds(
    tree: Tree, mask: int, *, caps: tuple[int, ...] = (2, 4, 8)
) -> dict[str, Fraction]:
    """Return the unconditioned one-cut bound and capped suffix bounds.

    The center is the highest join with two nonsingleton children, or the
    first cherry if all joins lie on a spine. Every ancestor of the center
    attaches one singleton. On a query tree the unique center cut edge stays
    present through all those joins. Along this suffix we relax the identities
    of the peeled leaves, but keep the center edge and both deletion counts.
    Each cap limits the number of peeled leaves, not the number of charges:
    at depth K we still charge the remaining support and discard its interior.
    """
    if any(cap < 0 for cap in caps):
        raise ValueError("suffix caps must be nonnegative")
    if mask <= 0 or mask & ~tree.full:
        raise ValueError("support must be a nonempty mask in the tree")
    size = bin(mask).count("1")
    if size == 1:
        return {"suffix_one_cut": ZERO, **{f"suffix_k{k}": ZERO for k in caps}}
    cuts = [(tree.edges[e], tree.factor[e]) for _, _, e in tree.cuts(mask)]
    if len(cuts) != size - 1:
        raise ValueError("support must be connected")

    depths = {min(cap, size - 2) for cap in caps}
    directed = _directed_trims(tree, mask, max(depths, default=0))
    first_cut = []
    suffix: dict[int, list[Fraction]] = {cap: [] for cap in depths}
    for (u, v), factor in cuts:
        left, right = directed[u, v], directed[v, u]
        fixed = _EdgeSuffix(left, right, factor, tree.floor)
        first_cut.append(fixed.card[0][0] + fixed.left[0] + fixed.right[0])
        for cap in depths:
            suffix[cap].append(fixed.lower(cap))
    one_cut = min(first_cut)
    return {
        "suffix_one_cut": one_cut,
        **{f"suffix_k{k}": max(one_cut, min(suffix[min(k, size - 2)])) for k in caps},
    }


@dataclass(frozen=True)
class _Trim:
    size: int
    raw: tuple[Fraction, ...]

    def paid(self, floor: Fraction) -> tuple[Fraction, ...]:
        return tuple(
            ZERO if self.size - i == 1 else max(floor, value)
            for i, value in enumerate(self.raw)
        )


class _EdgeSuffix:
    def __init__(self, left: _Trim, right: _Trim, factor: Fraction, floor: Fraction):
        self.left = left.paid(floor)
        self.right = right.paid(floor)
        self.sizes = left.size, right.size
        # One independent raw minimum on each cut side also minimizes the
        # parent charge and both child charges, including with a floor.
        right_raw = tuple(factor * b for b in right.raw)
        self.card = tuple(tuple(max(floor, a * b) for b in right_raw) for a in left.raw)

    def lower(self, cap: int) -> Fraction:
        next_row: dict[int, Fraction] = {}
        for depth in range(cap, -1, -1):
            row = {}
            for i in range(
                max(0, depth - len(self.right) + 1), min(depth + 1, len(self.left))
            ):
                j = depth - i
                card = self.card[i][j]
                if depth == cap:
                    row[i] = card
                    continue

                moves = [next_row[k] for k in (i, i + 1) if k in next_row]
                child_a, child_b = self.sizes[0] - i, self.sizes[1] - j
                if (child_a == 1) == (child_b == 1):
                    moves.append(self.left[i] + self.right[j])
                row[i] = card + min(moves)
            next_row = row
        return next_row[0]


def _directed_trims(tree: Tree, mask: int, cap: int) -> dict[tuple[int, int], _Trim]:
    """Raw minima by number of deletions, with the cut endpoint retained."""
    messages: dict[tuple[int, int], _Trim] = {}

    def get(root: int, parent: int) -> _Trim:
        key = root, parent
        if key in messages:
            return messages[key]
        size = 1
        raw = (tree.base[root],)
        for child, edge in tree.adj[root]:
            if child == parent or not (mask & (1 << child)):
                continue
            branch = get(child, root)
            factors = tuple(tree.factor[edge] * b for b in branch.raw)
            if branch.size <= cap:
                factors = (*factors, ONE)
            raw = _min_product(raw, factors, cap)
            size += branch.size
        answer = _Trim(size, raw)
        messages[key] = answer
        return answer

    for _, _, edge in tree.cuts(mask):
        u, v = tree.edges[edge]
        get(u, v)
        get(v, u)
    return messages


def _min_product(
    a: tuple[Fraction, ...], b: tuple[Fraction, ...], cap: int
) -> tuple[Fraction, ...]:
    return tuple(
        min(a[i] * b[d - i] for i in range(max(0, d - len(b) + 1), min(d + 1, len(a))))
        for d in range(min(cap + 1, len(a) + len(b) - 1))
    )
