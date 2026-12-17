"""Signed cut envelopes from telescoping raw product potentials on a tree."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from itertools import product

from strong_tree import Tree

ZERO = Fraction(0)
ONE = Fraction(1)
ALPHAS = (Fraction(1, 2), ONE, Fraction(3, 2), Fraction(2), Fraction(3))


def bounds(
    tree: Tree,
    mask: int,
    *,
    alphas: tuple[Fraction, ...] = ALPHAS,
    upper: Fraction | None = None,
) -> dict[str, Fraction]:
    """Return root-inclusive lower bounds, maximized over fixed potentials.

    For phi(X)=alpha*P_raw(X) at nonleaves and zero at leaves, a join has
    adjusted charge C(X)-phi(X)+phi(A)+phi(B). The adjusted charges for
    proper joins sum to their actual charges minus the root-child potentials.
    The exact root charge and those two potentials are restored for each
    possible root cut. Every tree edge labels exactly one join.

    An optional `upper` is a nonnegative strict probe cap, not assumed attained.
    `bilinear_cap` is capped at upper even when no strict improvement exists.
    """
    if not alphas or any(alpha < 0 for alpha in alphas):
        raise ValueError("provide nonnegative potentials")
    if upper is not None and upper < 0:
        raise ValueError("the strict cap must be nonnegative")
    if mask <= 0 or mask & ~tree.full:
        raise ValueError("support must be a nonempty mask in the tree")
    n = bin(mask).count("1")
    if n <= 2:
        if n == 2 and not any(tree.cuts(mask)):
            raise ValueError("support must be connected")
        root = ZERO if n == 1 else tree.card(mask)
        result = {"bilinear": root}
        if upper is not None:
            result["bilinear_cap"] = min(upper, root)
        return result

    cuts = tuple(tree.cuts(mask))
    if len(cuts) != n - 1:
        raise ValueError("support must be connected")
    root = tree.card(mask)
    ranges = _directed_ranges(tree, mask)
    roots = []
    envelopes = []
    for left, right, edge in cuts:
        u, v = tree.edges[edge]
        edge_ranges = ranges[u, v], ranges[v, u], tree.factor[edge]
        potentials = tuple(
            tree.raw(side) for side in (left, right) if side & (side - 1)
        )
        payment = sum((max(tree.floor, p) for p in potentials), ZERO)
        roots.append((sum(potentials, ZERO), payment))
        envelopes.append(edge_ranges)

    raw_terms = [_terms(*args) for args in envelopes]
    unconditional = max(_combined(raw_terms, roots, alpha) for alpha in alphas)
    result = {"bilinear": root + unconditional}
    if upper is None:
        return result

    residual = upper - root
    if residual <= tree.floor:
        result["bilinear_cap"] = upper
        return result

    cap_terms = [_terms(*args, residual) for args in envelopes]
    conditional = max(_combined(cap_terms, roots, alpha, residual) for alpha in alphas)
    result["bilinear_cap"] = min(upper, max(result["bilinear"], root + conditional))
    return result


@dataclass(frozen=True)
class _Range:
    low: Fraction
    high: Fraction
    paid: bool

    def clip(self, residual: Fraction | None) -> _Range | None:
        if residual is None or not self.paid:
            return self
        if self.low >= residual:
            return None
        return _Range(self.low, min(residual, self.high), self.paid)


@dataclass(frozen=True)
class _FlagTerms:
    corners: tuple[tuple[Fraction, Fraction], ...]
    child_min: Fraction

    def minimum(self, alpha: Fraction, residual: Fraction | None) -> Fraction:
        lower = min(raw + alpha * delta for raw, delta in self.corners)
        if residual is not None and alpha >= ONE:
            lower = max(lower, alpha * self.child_min - (alpha - ONE) * residual)
        return lower


def _terms(
    left: tuple[_Range, ...],
    right: tuple[_Range, ...],
    factor: Fraction,
    residual: Fraction | None = None,
) -> tuple[_FlagTerms, ...]:
    flags = []
    for a0, b0 in product(left, right):
        a, b = a0.clip(residual), b0.clip(residual)
        if a is None or b is None:
            continue
        if residual is not None and factor * a.low * b.low >= residual:
            continue
        child_min = (a.low if a.paid else ZERO) + (b.low if b.paid else ZERO)
        corners = []
        # Separately affine: minimize at an endpoint in each coordinate.
        for x, y in product(_extrema(a), _extrema(b)):
            raw = factor * x * y
            delta = (x if a.paid else ZERO) + (y if b.paid else ZERO) - raw
            corners.append((raw, delta))
        flags.append(_FlagTerms(tuple(corners), child_min))
    return tuple(flags)


def _extrema(side: _Range) -> tuple[Fraction, ...]:
    return (side.low,) if side.low == side.high else (side.low, side.high)


def _combined(
    terms: list[tuple[_FlagTerms, ...]],
    roots: list[tuple[Fraction, Fraction]],
    alpha: Fraction,
    residual: Fraction | None = None,
) -> Fraction:
    gamma = [
        min((variant.minimum(alpha, residual) for variant in edge), default=None)
        for edge in terms
    ]
    missing = sum(value is None for value in gamma)
    total = sum((value for value in gamma if value is not None), ZERO)
    candidates = []
    for (potential, payment), value in zip(roots, gamma):
        if missing != (value is None) or (residual is not None and payment >= residual):
            continue
        # Exclude only the root edge; proper-edge corrections may be negative.
        candidates.append(
            alpha * potential + total - (ZERO if value is None else value)
        )
    if candidates:
        return max(ZERO, min(candidates))
    assert residual is not None
    return residual


def _directed_ranges(
    tree: Tree, mask: int
) -> dict[tuple[int, int], tuple[_Range, ...]]:
    ranges: dict[tuple[int, int], tuple[_Range, ...]] = {}

    def get(root: int, outside: int) -> tuple[_Range, ...]:
        key = root, outside
        if key in ranges:
            return ranges[key]
        single = tree.base[root]
        nonleaf: _Range | None = None
        for child, edge in tree.adj[root]:
            if child == outside or not mask & (1 << child):
                continue
            attached = get(child, root)
            low = tree.factor[edge] * min(flag.low for flag in attached)
            high = tree.factor[edge] * max(flag.high for flag in attached)
            opt_low, opt_high = single * low, single * high
            if nonleaf is not None:
                opt_low = min(opt_low, nonleaf.low * min(ONE, low))
                opt_high = max(opt_high, nonleaf.high * max(ONE, high))
            nonleaf = _Range(opt_low, opt_high, True)
        singleton = _Range(single, single, False)
        result = (singleton,) if nonleaf is None else (singleton, nonleaf)
        ranges[key] = result
        return result

    for _, _, edge in tree.cuts(mask):
        u, v = tree.edges[edge]
        get(u, v)
        get(v, u)
    return ranges
