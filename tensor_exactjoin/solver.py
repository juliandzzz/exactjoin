"""Exact dense tree-tensor contraction with no outer products (Python 3.9+).

Vertices are numbered from zero. A support is a nonempty vertex bit mask.
Optimizers return an immutable JoinPlan; its cost is the integer OMS total.
"""

from __future__ import annotations

from collections.abc import Iterable, Iterator
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from math import isfinite, prod
from time import monotonic
from typing import NamedTuple


@dataclass(frozen=True)
class JoinPlan:
    mask: int
    cost: int
    cherries: int
    left: JoinPlan | None = None
    right: JoinPlan | None = None

    @classmethod
    def leaf(cls, v: int) -> JoinPlan:
        return cls(1 << v, 0, 0)

    @classmethod
    def join(cls, left: JoinPlan, right: JoinPlan, charge: int) -> JoinPlan:
        cherry = left.left is None and right.left is None
        return cls(
            left.mask | right.mask,
            left.cost + right.cost + charge,
            left.cherries + right.cherries + cherry,
            left,
            right,
        )


@dataclass
class SearchStats:
    """One run’s expanded non-singleton supports, not bound probes or seeder work."""

    nodes: int = 0
    linear_closures: int = 0
    wing_closures: int = 0
    wings: int = 0


class _Bond(NamedTuple):
    u: int
    v: int
    dim: int
    pair: int
    side: int  # Component of u after deleting this bond.


def _bits(mask: int) -> Iterator[int]:
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


class TTN:
    """A simple tree with positive integer open-leg products and bond dimensions."""

    def __init__(self, opens: Iterable[int], edges: Iterable[tuple[int, int, int]]):
        self.opens = tuple(opens)
        self.n = len(self.opens)
        self.full = (1 << self.n) - 1
        self.edges = tuple((u, v, d) for u, v, d in edges)
        if not self.n or any(type(o) is not int or o < 1 for o in self.opens):
            raise ValueError(
                "need at least one tensor and positive integer open-leg products"
            )
        if len(self.edges) != self.n - 1:
            raise ValueError("a tree must have n - 1 bonds")
        adj: list[list[tuple[int, int]]] = [[] for _ in self.opens]
        for u, v, d in self.edges:
            if any(type(w) is not int or not 0 <= w < self.n for w in (u, v)) or u == v:
                raise ValueError("invalid endpoints")
            if type(d) is not int or d < 1:
                raise ValueError("bond dimensions must be positive integers")
            adj[u].append((v, d))
            adj[v].append((u, d))
        self.adj = tuple(map(tuple, adj))
        self.sizes = tuple(
            o * prod(d for _, d in row) for o, row in zip(self.opens, adj)
        )
        self.leaves = tuple(JoinPlan.leaf(v) for v in range(self.n))
        self.bonds = self._orient()

    def _orient(self) -> tuple[_Bond, ...]:
        order = [0]
        parent = {0: -1}
        for v in order:
            for w, _ in self.adj[v]:
                if w not in parent:
                    parent[w] = v
                    order.append(w)
        if len(order) != self.n:
            raise ValueError("bonds must form a connected tree")
        sides = [1 << v for v in range(self.n)]
        for v in reversed(order[1:]):
            sides[parent[v]] |= sides[v]
        return tuple(
            _Bond(
                u,
                v,
                d,
                (1 << u) | (1 << v),
                sides[u] if parent[u] == v else self.full ^ sides[v],
            )
            for u, v, d in self.edges
        )

    def S(self, mask: int) -> int:
        """Size from open and boundary legs, also for a disconnected set."""
        if type(mask) is not int or not 0 < mask <= self.full:
            raise ValueError("invalid support")
        size = prod(self.opens[b.bit_length() - 1] for b in _bits(mask))
        for e in self.bonds:
            inside = e.pair & mask
            if inside and inside != e.pair:
                size *= e.dim
        return size

    def W(self, left: int, right: int) -> int:
        """Contraction work; reject disconnected, overlapping or nonadjacent operands."""
        size = self.S(left | right)
        if not left or not right or left & right:
            raise ValueError("operands must be disjoint and nonempty")
        for child in (left, right):
            if sum(e.pair & child == e.pair for e in self.bonds) + 1 != sum(
                1 for _ in _bits(child)
            ):
                raise ValueError("disconnected operand")
        for e in self.bonds:
            if e.pair & left and e.pair & right:
                return e.dim * size
        raise ValueError("outer product")

    def verify(self, plan: JoinPlan) -> int:
        """Rebuild all metadata from leaves, pricing child sizes instead of outputs."""

        def visit(p: JoinPlan) -> tuple[int, int, int, int]:
            if type(p.mask) is not int or not 0 < p.mask <= self.full:
                raise ValueError("invalid plan mask")
            if type(p.cost) is not int or type(p.cherries) is not int:
                raise ValueError("noninteger plan metadata")
            if p.left is None or p.right is None:
                if (
                    p.left is not None
                    or p.right is not None
                    or p.mask & (p.mask - 1)
                    or p.cost
                    or p.cherries
                ):
                    raise ValueError("malformed leaf")
                return p.mask, self.sizes[p.mask.bit_length() - 1], 0, 0
            a, x, ca, ha = visit(p.left)
            b, y, cb, hb = visit(p.right)
            if a & b or p.mask != a | b:
                raise ValueError("overlap or wrong union")
            bridges = [
                d
                for u, v, d in self.edges
                if (a >> u & 1 and b >> v & 1) or (a >> v & 1 and b >> u & 1)
            ]
            if len(bridges) != 1:
                raise ValueError("need a unique bridge")
            d = bridges[0]
            cost = ca + cb + x * y // d
            h = ha + hb + (ha == hb == 0)
            if (cost, h) != (p.cost, p.cherries):
                raise ValueError("incorrect cost or cherry count")
            return a | b, x * y // (d * d), cost, h

        mask, size, cost, _ = visit(plan)
        if mask != self.full or size != prod(self.opens):
            raise ValueError("incomplete contraction")
        return cost


def dp_exact_oms(ttn: TTN, *, stats: SearchStats | None = None) -> JoinPlan:
    """Unpruned exact oracle: delete every internal edge of every reached support."""

    @lru_cache(None)
    def solve(x: int) -> JoinPlan:
        if not x & (x - 1):
            return ttn.leaves[x.bit_length() - 1]
        if stats is not None:
            stats.nodes += 1
        size = ttn.S(x)
        best = None
        for e in ttn.bonds:
            if e.pair & x != e.pair:
                continue
            a = x & e.side
            left, right = solve(a), solve(x ^ a)
            step = size * e.dim
            if best is None or left.cost + right.cost + step < best.cost:
                best = JoinPlan.join(left, right, step)
        assert best is not None
        return best

    result = solve(ttn.full)
    solve.cache_clear()
    ttn.verify(result)
    return result


def dp_exact_oms_by_cherry(ttn: TTN, h: int | None = None) -> dict[int, JoinPlan]:
    """Minimum for each feasible exact cherry count up to the optional cap h."""
    if h is not None and (type(h) is not int or h < 0):
        raise ValueError("invalid cherry cap")

    @lru_cache(None)
    def solve(x: int) -> dict[int, JoinPlan]:
        if not x & (x - 1):
            return {0: ttn.leaves[x.bit_length() - 1]}
        best: dict[int, JoinPlan] = {}
        size = ttn.S(x)
        for e in ttn.bonds:
            if e.pair & x != e.pair:
                continue
            a = x & e.side
            step = e.dim * size
            for l in solve(a).values():
                for r in solve(x ^ a).values():
                    count = l.cherries + r.cherries + (x == e.pair)
                    if h is not None and count > h:
                        continue
                    if count not in best or l.cost + r.cost + step < best[count].cost:
                        best[count] = JoinPlan.join(l, r, step)
        return best

    result = solve(ttn.full)
    solve.cache_clear()
    for plan in result.values():
        ttn.verify(plan)
    return result


def tensor_ikkbz(ttn: TTN) -> JoinPlan:
    """Best linear contraction over every starting tensor, including rank ties."""
    result = min((_fold(order) for order in _orders(ttn)), key=lambda p: p.cost)
    ttn.verify(result)
    return result


def tensor_lindp(ttn: TTN) -> JoinPlan:
    """Optimize each TensorIKKBZ permutation in cubic time; quartic for all roots."""
    result = min(
        (_intervals(ttn, order) for order in _orders(ttn)), key=lambda p: p.cost
    )
    ttn.verify(result)
    return result


class _Step(NamedTuple):
    operand: JoinPlan
    size: int
    dim: int


class _Block(NamedTuple):
    scale: Fraction
    work: Fraction
    steps: tuple[_Step, ...]

    @property
    def rank(self) -> Fraction:
        return (self.scale - 1) / self.work

    def then(self, other: _Block) -> _Block:
        return _Block(
            self.scale * other.scale,
            self.work + self.scale * other.work,
            self.steps + other.steps,
        )


def _orders(
    ttn: TTN, atoms: tuple[JoinPlan, ...] | None = None, fixed_root: bool = False
) -> Iterator[tuple[_Step, ...]]:
    """Normalize directed branches of the minor. Fixed-root mode starts at atoms[0]."""
    if atoms is None:
        atoms = ttn.leaves
    owner = {b: i for i, p in enumerate(atoms) for b in _bits(p.mask)}
    sizes = [ttn.S(p.mask) for p in atoms]
    adj: list[list[tuple[int, int]]] = [[] for _ in atoms]
    for u, v, d in ttn.edges:
        i, j = owner.get(1 << u), owner.get(1 << v)
        if i is not None and j is not None and i != j:
            adj[i].append((j, d))
            adj[j].append((i, d))

    def interleave(v: int, parent: int) -> list[_Block]:
        branches = [
            block for w, d in adj[v] if w != parent for block in branch(w, v, d)
        ]
        return sorted(branches, key=lambda b: b.rank)

    @lru_cache(None)
    def branch(v: int, parent: int, d: int) -> list[_Block]:
        step = _Step(atoms[v], sizes[v], d)
        head = _Block(Fraction(sizes[v], d * d), Fraction(sizes[v], d), (step,))
        tail = interleave(v, parent)
        for i, block in enumerate(tail):
            if head.rank <= block.rank:
                return [head, *tail[i:]]
            head = head.then(block)
        return [head]

    for root in range(1 if fixed_root else len(atoms)):
        initial = _Step(atoms[root], sizes[root], 1)
        yield (initial, *(s for b in interleave(root, -1) for s in b.steps))
    branch.cache_clear()


def _fold(order: tuple[_Step, ...]) -> JoinPlan:
    plan, size, _ = order[0]
    for operand, other, d in order[1:]:
        charge = size * other // d
        plan = JoinPlan.join(plan, operand, charge)
        size = charge // d
    return plan


def _intervals(ttn: TTN, order: tuple[_Step, ...]) -> JoinPlan:
    # The first tensor k of a connected right interval has the only earlier parent
    # outside that interval. Its original incoming bond therefore prices this split.
    n = len(order)
    table = {(i, i + 1): step.operand for i, step in enumerate(order)}
    for i in reversed(range(n)):
        mask = order[i].operand.mask
        for j in range(i + 2, n + 1):
            mask |= order[j - 1].operand.mask
            if sum(e.pair & mask == e.pair for e in ttn.bonds) != j - i - 1:
                continue
            size = ttn.S(mask)
            best = None
            for k in range(i + 1, j):
                left, right = table.get((i, k)), table.get((k, j))
                if left is None or right is None:
                    continue
                step = order[k].dim * size
                if best is None or left.cost + right.cost + step < best.cost:
                    best = JoinPlan.join(left, right, step)
            assert best is not None
            table[i, j] = best
    return table[0, n]


def width_one(ttn: TTN) -> JoinPlan:
    """Reroot a postorder plan, sorting finished neighbor components by OMS rank."""

    @lru_cache(None)
    def side(v: int, parent: int) -> JoinPlan:
        steps = []
        for w, d in ttn.adj[v]:
            if w != parent:
                child = side(w, v)
                steps.append(_Step(child, ttn.S(child.mask), d))
        steps.sort(key=lambda s: Fraction(1, s.dim) - Fraction(s.dim, s.size))
        return _fold((_Step(ttn.leaves[v], ttn.sizes[v], 1), *steps))

    best = min((side(v, -1) for v in range(ttn.n)), key=lambda p: p.cost)
    side.cache_clear()
    ttn.verify(best)
    return best


def tensor_exact_join(
    ttn: TTN, timeout_s: float | None = None, *, stats: SearchStats | None = None
) -> JoinPlan:
    """Certify the minimum or raise TimeoutError; never return an unproved incumbent.

    The optional deadline is cooperative, checked between roots and search states.
    """
    if timeout_s is not None and (not isfinite(timeout_s) or timeout_s < 0):
        raise ValueError("timeout must be finite and nonnegative")
    deadline = None if timeout_s is None else monotonic() + timeout_s
    search = _Certifier(ttn, deadline, stats if stats is not None else SearchStats())
    result = search.run()
    ttn.verify(result)
    search.check_time()
    return result


class _Region(NamedTuple):
    size: int
    edges: tuple[_Bond, ...]
    base: int  # Edge and first-touch prices, plus a non-cherry root surcharge.
    lower: int  # Includes the cheapest possible cherry surcharge.


class _Certifier:
    def __init__(self, ttn: TTN, deadline: float | None, stats: SearchStats):
        self.ttn = ttn
        self.deadline = deadline
        self.stats = stats
        self.exact = {leaf.mask: leaf for leaf in ttn.leaves}
        self.hints: dict[int, JoinPlan] = {}
        self.cutoffs: dict[int, int] = {}
        self.regions = {
            leaf.mask: _Region(size, (), 0, 0)
            for leaf, size in zip(ttn.leaves, ttn.sizes)
        }
        self.pair_cost = {
            e.pair: ttn.sizes[e.u] * ttn.sizes[e.v] // e.dim for e in ttn.bonds
        }
        self.edge_price, self.touch, self.surcharge = _prices(ttn, self.pair_cost)

    def check_time(self) -> None:
        if self.deadline is not None and monotonic() >= self.deadline:
            raise TimeoutError("OMS optimum not certified within deadline")

    def run(self) -> JoinPlan:
        self.check_time()
        t = self.ttn
        orders = []
        for order in _orders(t):
            self.check_time()
            orders.append(order)
            self._remember(_fold(order))
        self.linear = self.hints[t.full]
        if t.n < 4 or self._active_pairs(t.full, self.linear.cost) == []:
            self.stats.linear_closures += 1
            return self.linear
        self._remember(width_one(t))
        for order in orders:
            self.check_time()
            self._remember(_intervals(t, order))
        incumbent = self.hints[t.full]
        return self._solve(t.full, incumbent.cost) or incumbent

    def _remember(self, p: JoinPlan) -> None:
        if p.mask not in self.hints or p.cost < self.hints[p.mask].cost:
            self.hints[p.mask] = p
        if p.left is not None and p.right is not None:
            self._remember(p.left)
            self._remember(p.right)

    def _solve(self, x: int, cap: int) -> JoinPlan | None:
        self.check_time()
        if x in self.exact:
            plan = self.exact[x]
            return plan if plan.cost < cap else None
        if self._lower(x) >= cap:
            return None
        self.stats.nodes += 1
        hint = self.hints.get(x)
        best = hint if hint is not None and hint.cost < cap else None
        limit = best.cost if best is not None else cap
        if self._lower(x) < limit:
            pairs = self._active_pairs(x, limit)
            if pairs is None:
                better = self._branch(x, limit)
            else:
                better = self._close_core(x, limit, pairs)
            if better is not None:
                best = better
        if best is None:
            # Failure certifies only OPT(x) >= cap, not the value of OPT(x).
            self.cutoffs[x] = cap
        else:
            self.exact[x] = best
        return best

    def _branch(self, x: int, cap: int) -> JoinPlan | None:
        region = self._region(x)
        rows = []
        for e in region.edges:
            a = x & e.side
            b = x ^ a
            step = e.dim * region.size
            if step >= cap:
                continue
            la, lb = self._lower(a), self._lower(b)
            if step + la + lb < cap:
                if la < lb:
                    a, b = b, a
                rows.append((step + la + lb, step, a, b))
        best = None
        for bound, step, a, b in sorted(rows):
            if bound >= cap:
                break
            left = self._solve(a, cap - step - self._lower(b))
            if left is None:
                continue
            right = self._solve(b, cap - step - left.cost)
            if right is not None:
                best = JoinPlan.join(left, right, step)
                cap = best.cost
        return best

    def _lower(self, x: int) -> int:
        if x in self.exact:
            return self.exact[x].cost
        if x in self.cutoffs:
            return self.cutoffs[x]
        return self._region(x).lower

    def _region(self, x: int) -> _Region:
        if x in self.regions:
            return self.regions[x]
        size = self.ttn.S(x)
        edges = tuple(e for e in self.ttn.bonds if x & e.pair == e.pair)
        base = sum(self.touch[b] for b in _bits(x))
        root = None
        for e in edges:
            price = self.edge_price[e.pair]
            base += price
            a = x & e.side
            residual = (
                e.dim * size - price - self.touch.get(a, 0) - self.touch.get(x ^ a, 0)
            )
            if root is None or residual < root:
                root = residual
        assert root is not None
        if len(edges) > 1:
            base += root
        lower = base + min(self.surcharge[e.pair] for e in edges)
        region = self.regions[x] = _Region(size, edges, base, lower)
        return region

    def _active_pairs(self, x: int, cap: int) -> list[tuple[int, int]] | None:
        """[] excludes bushy improvements. None requests general split search."""
        region = self._region(x)
        slack = cap - region.base
        active = sorted(
            (self.surcharge[e.pair], e.pair)
            for e in region.edges
            if self.surcharge[e.pair] < slack
        )
        pairs = []
        for i, (p, a) in enumerate(active):
            for j in range(i + 1, len(active)):
                q, b = active[j]
                if p + q >= slack:
                    break
                if a & b:
                    continue
                # Bound explicit wing enumeration, not the class of admissible plans.
                if len(region.edges) > 9 or len(pairs) == 3:
                    return None
                if any(
                    p + q + r < slack and not (a | b) & c for r, c in active[j + 1 :]
                ):
                    return None
                pairs.append((a, b))
        return pairs

    def _close_core(
        self, x: int, cap: int, pairs: list[tuple[int, int]]
    ) -> JoinPlan | None:
        if x == self.ttn.full:
            best = self.linear
        else:
            atoms = tuple(self.ttn.leaves[b.bit_length() - 1] for b in _bits(x))
            best = min(
                (_fold(order) for order in _orders(self.ttn, atoms)),
                key=lambda p: p.cost,
            )
        if not pairs:
            self.stats.linear_closures += 1
        else:
            self.stats.wing_closures += 1
            for a, b in pairs:
                for w in self._wings(x, a, b):
                    self.check_time()
                    if self._lower(w) + self.pair_cost[b] >= min(cap, best.cost):
                        continue
                    self.stats.wings += 1
                    wing = self._seeded(w, a)
                    candidate = self._seeded(x, b, wing)
                    if candidate.cost < best.cost:
                        best = candidate
        return best if best.cost < cap else None

    def _wings(self, x: int, a: int, b: int) -> Iterator[int]:
        """Connected supersets of seed a avoiding b, via frontier include/exclude."""

        def extend(w: int, free: int) -> Iterator[int]:
            for e in self.ttn.bonds:
                if e.pair & free and e.pair & w:
                    v = e.pair & free
                    yield from extend(w | v, free ^ v)
                    yield from extend(w, free ^ v)
                    return
            yield w

        yield from extend(a, x ^ a ^ b)

    def _seeded(self, x: int, pair: int, wing: JoinPlan | None = None) -> JoinPlan:
        left, right = (self.ttn.leaves[v.bit_length() - 1] for v in _bits(pair))
        atoms = [JoinPlan.join(left, right, self.pair_cost[pair])]
        rest = x ^ pair
        if wing is not None:
            atoms.append(wing)
            rest ^= wing.mask
        atoms.extend(self.ttn.leaves[v.bit_length() - 1] for v in _bits(rest))
        (order,) = _orders(self.ttn, tuple(atoms), fixed_root=True)
        return _fold(order)


def _prices(
    ttn: TTN, pairs: dict[int, int]
) -> tuple[dict[int, int], dict[int, int], dict[int, int]]:
    """Price each edge once and each vertex on its first contraction."""

    @lru_cache(None)
    def arm(v: int, parent: int) -> int:
        return ttn.opens[v] * prod(
            min(d, arm(w, v)) for w, d in ttn.adj[v] if w != parent
        )

    edge = {e.pair: e.dim * arm(e.u, e.v) * arm(e.v, e.u) for e in ttn.bonds}
    touch: dict[int, int] = {}
    for v in sorted(range(ttn.n), key=ttn.sizes.__getitem__, reverse=True):
        limits = []
        for w, _ in ttn.adj[v]:
            pair = (1 << v) | (1 << w)
            limits.append(ttn.sizes[v] * arm(w, v) - edge[pair])
            limits.append(pairs[pair] - edge[pair] - touch.get(1 << w, 0))
        touch[1 << v] = min(limits, default=0)
    surcharge = {
        e.pair: pairs[e.pair] - edge[e.pair] - touch[1 << e.u] - touch[1 << e.v]
        for e in ttn.bonds
    }
    return edge, touch, surcharge
