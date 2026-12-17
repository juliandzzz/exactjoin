"""Exact certificates for the singleton/three-vertex regional allocation LP.

This is an offline relaxation of the factorized-tree objective. It neither
optimizes a join tree nor certifies the unrestricted regional LP ceiling.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import prod

from strong_tree import Tree

ZERO = Fraction(0)
ONE = Fraction(1)


@dataclass(frozen=True)
class AllocationCertificate:
    edge_lambda: Fraction
    lower: Fraction
    ceiling_upper: Fraction
    edge_lambda_root_cherry: Fraction
    root_cherry_lower: Fraction
    windows: int
    pivots: int
    # Each nonzero package records (edge, edge, gain assigned to this window).
    packages: tuple[tuple[int, int, Fraction], ...]
    edge_prices: tuple[tuple[int, Fraction], ...]


def greedy_allocation(tree: Tree, mask: int) -> Fraction:
    """Raw regional lower bound from one density-ordered pass, with no LP solve."""
    lambdas, windows = _tiny_regions(tree, mask)
    active = tuple(w for w in windows if w.has_interaction)
    return sum(lambdas.values(), ZERO) + sum(_greedy_packages(active), ZERO)


def allocation_certificate(
    tree: Tree, mask: int, *, pivot_limit: int = 128
) -> AllocationCertificate:
    """Return a replayed allocation bound and a checked ceiling upper bound."""
    if pivot_limit < 0:
        raise ValueError("pivot_limit must be nonnegative")
    lambdas, windows = _tiny_regions(tree, mask)
    baseline = sum(lambdas.values(), ZERO)
    active = tuple(w for w in windows if w.has_interaction)
    packages, prices, pivots = _pack(active, pivot_limit)
    lower, upper, root_prices, cherry_prices = _check_certificate(
        lambdas,
        baseline,
        windows,
        packages,
        prices,
    )
    root = tree.card(mask) if len(lambdas) >= 2 else ZERO
    cherries = {
        e: tree.card((1 << u) | (1 << v)) for e in lambdas for u, v in (tree.edges[e],)
    }
    return AllocationCertificate(
        edge_lambda=baseline,
        lower=lower,
        ceiling_upper=upper,
        edge_lambda_root_cherry=_root_cherry_bound(
            root, cherries, baseline, lambdas, lambdas
        ),
        root_cherry_lower=_root_cherry_bound(
            root, cherries, lower, root_prices, cherry_prices
        ),
        windows=len(windows),
        pivots=pivots,
        packages=tuple((w.e, w.f, t) for w, t in zip(active, packages) if t),
        edge_prices=tuple((e, v) for e, v in prices.items() if v),
    )


@dataclass(frozen=True)
class _Window:
    e: int
    f: int
    a: Fraction
    b: Fraction
    c: Fraction

    @property
    def has_interaction(self) -> bool:
        return (self.a > self.c and self.b > self.c) or (
            self.a < self.c and self.b < self.c
        )

    @property
    def penalties(self) -> tuple[Fraction, Fraction]:
        return abs(self.a - self.c), abs(self.b - self.c)


def _tiny_regions(
    tree: Tree, mask: int
) -> tuple[dict[int, Fraction], tuple[_Window, ...]]:
    # Restrict the outside envelope to the support being bounded, not full V.
    adj = [
        tuple((u, e) for u, e in row if mask >> u & 1) if mask >> v & 1 else ()
        for v, row in enumerate(tree.adj)
    ]

    @cache
    def message(parent: int, v: int, edge: int) -> Fraction:
        return min(ONE, tree.factor[edge] * outside_base(v, parent))

    def outside_base(v: int, *omit: int) -> Fraction:
        return tree.base[v] * prod(message(v, u, e) for u, e in adj[v] if u not in omit)

    def charge(raw: Fraction) -> Fraction:
        return max(tree.floor, raw)

    incoming = {(u, v): outside_base(u, v) for u, row in enumerate(adj) for v, _ in row}
    lambdas = {
        e: charge(incoming[u, v] * incoming[v, u] * tree.factor[e])
        for _, _, e in tree.cuts(mask)
        for u, v in (tree.edges[e],)
    }
    windows = []
    for v, row in enumerate(adj):
        for (u, e), (w, f) in combinations(row, 2):
            middle = outside_base(v, u, w)
            left = incoming[u, v] * tree.factor[e]
            right = incoming[w, v] * tree.factor[f]
            windows.append(
                _Window(
                    e,
                    f,
                    charge(middle * left),
                    charge(middle * right),
                    charge(middle * left * right),
                )
            )
    message.cache_clear()
    return lambdas, tuple(windows)


def _greedy_packages(active: tuple[_Window, ...]) -> tuple[Fraction, ...]:
    """Allocate as much as possible in descending gain per unit of capacity."""
    remaining = {e: ONE for w in active for e in (w.e, w.f)}
    demands = [(i, w.e, w.f, *w.penalties) for i, w in enumerate(active)]
    order = sorted(
        demands, key=lambda row: row[3] * row[4] / (row[3] + row[4]), reverse=True
    )
    packages = [ZERO] * len(active)
    for i, e, f, p, q in order:
        gain = min(p * remaining[e], q * remaining[f])
        if gain:
            remaining[e] -= gain / p
            remaining[f] -= gain / q
            packages[i] = gain
    return tuple(packages)


def _pack(
    windows: tuple[_Window, ...], pivot_limit: int
) -> tuple[tuple[Fraction, ...], dict[int, Fraction], int]:
    """Pack tied regional allocations into one unit of budget per edge.

    With opposite minimizing rows, the surplus is min(p*x, q*y). A package
    of gain t therefore consumes t/p and t/q. Moving unused allocations back
    to singleton regions does not change the payoff. With the same minimizing
    row, the surplus is zero for all allocations.
    """
    edges = sorted({e for w in windows for e in (w.e, w.f)})
    rows: dict[int, tuple[Fraction, dict[int, Fraction]]] = {
        slack: (ONE, {}) for slack in range(len(windows), len(windows) + len(edges))
    }
    slacks = {e: len(windows) + i for i, e in enumerate(edges)}
    reduced = {}
    for i, w in enumerate(windows):
        p, q = w.penalties
        # Normalize the package so a full unit saturates at least one edge.
        gain = min(p, q)
        reduced[i] = gain
        rows[slacks[w.e]][1][i] = gain / p
        rows[slacks[w.f]][1][i] = gain / q

    pivots = 0
    for _ in range(pivot_limit):
        enter = min((i for i, value in reduced.items() if value > 0), default=None)
        if enter is None:
            break
        # Bland ordering includes both package variables and slacks.
        _, leave = min(
            (rhs / row[enter], i)
            for i, (rhs, row) in rows.items()
            if row.get(enter, ZERO) > 0
        )
        rhs, row = rows.pop(leave)
        pivot = row.pop(enter)
        new_rhs = rhs / pivot
        new_row = {j: value / pivot for j, value in row.items()} | {leave: ONE / pivot}
        for i, (bound, coeffs) in rows.items():
            amount = coeffs.pop(enter, ZERO)
            if amount:
                _subtract(coeffs, amount, new_row)
                rows[i] = bound - amount * new_rhs, coeffs
        _subtract(reduced, reduced.pop(enter), new_row)
        rows[enter] = new_rhs, new_row
        pivots += 1

    packages = tuple(
        rows[i][0] * min(w.penalties) if i in rows else ZERO
        for i, w in enumerate(windows)
    )
    prices = {e: max(ZERO, -reduced.get(slack, ZERO)) for e, slack in slacks.items()}
    # A truncated simplex may have dual deficits; monotone repair preserves
    # previously satisfied inequalities, with no numerical tolerances.
    for w in windows:
        p, q = w.penalties
        deficit = ONE - prices[w.e] / p - prices[w.f] / q
        if deficit > 0:
            edge, penalty = (w.e, p) if p <= q else (w.f, q)
            prices[edge] += deficit * penalty
    return packages, prices, pivots


def _subtract(
    target: dict[int, Fraction], amount: Fraction, row: dict[int, Fraction]
) -> None:
    for j, value in row.items():
        new = target.get(j, ZERO) - amount * value
        if new:
            target[j] = new
        else:
            target.pop(j, None)


def _check_certificate(
    lambdas: dict[int, Fraction],
    baseline: Fraction,
    windows: tuple[_Window, ...],
    packages: tuple[Fraction, ...],
    prices: dict[int, Fraction],
) -> tuple[Fraction, Fraction, dict[int, Fraction], dict[int, Fraction]]:
    remainder = dict.fromkeys(lambdas, ONE)
    root_prices = lambdas.copy()
    cherry_prices = lambdas.copy()
    lower = ZERO
    packages_iter = iter(packages)
    for w in windows:
        lam_e, lam_f = lambdas[w.e], lambdas[w.f]
        if (min(w.a, w.c), min(w.b, w.c)) != (lam_e, lam_f):
            raise ArithmeticError("regional minima disagree with edge lambdas")
        if not w.has_interaction:
            continue
        p, q = w.penalties
        gain = next(packages_iter)
        x, y = gain / p, gain / q
        if gain < 0:
            raise ArithmeticError("negative regional package")
        remainder[w.e] -= x
        remainder[w.f] -= y
        lower += min(w.a * x + w.c * y, w.c * x + w.b * y)
        root_prices[w.e] += x * (w.c - lam_e)
        root_prices[w.f] += y * (w.c - lam_f)
        cherry_prices[w.e] += x * (w.a - lam_e)
        cherry_prices[w.f] += y * (w.b - lam_f)
        # Verify the dual against a mixture of the original regional rows.
        de, df = prices[w.e], prices[w.f]
        theta = max(ZERO, ONE - df / q)
        first = theta if w.a > w.c else ONE - theta
        if not ZERO <= first <= ONE or (
            first * w.a + (ONE - first) * w.c > lam_e + de
            or first * w.c + (ONE - first) * w.b > lam_f + df
        ):
            raise ArithmeticError("invalid dual window prices")
    if any(v < 0 for v in remainder.values()) or any(v < 0 for v in prices.values()):
        raise ArithmeticError("negative remaining capacity or dual price")
    lower += sum((lambdas[e] * x for e, x in remainder.items()), ZERO)
    upper = baseline + sum(prices.values(), ZERO)
    if not baseline <= lower <= upper:
        raise ArithmeticError("invalid allocation certificate interval")
    return lower, upper, root_prices, cherry_prices


def _root_cherry_bound(
    root: Fraction,
    cherries: dict[int, Fraction],
    lower: Fraction,
    root_prices: dict[int, Fraction],
    cherry_prices: dict[int, Fraction],
) -> Fraction:
    if len(cherries) < 2:
        return lower  # Zero/one edge is already exact; do not charge a merge twice.
    # The true root edge and any true cherry are distinct for at least 3 vertices.
    first, second = sorted(
        (cost - cherry_prices[e], e) for e, cost in cherries.items()
    )[:2]
    return (
        lower
        + root
        + min(
            (first[0] if first[1] != e else second[0]) - price
            for e, price in root_prices.items()
        )
    )
