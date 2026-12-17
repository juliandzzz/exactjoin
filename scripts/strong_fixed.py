"""Down-rounded Q32.32 specialization of the compatible-size shape chart."""

from fractions import Fraction
from functools import lru_cache

from strong_shape import _cut_proper

UNIT = 1 << 32
MAX = (1 << 64) - 1


def _down(value):
    return min(MAX, value.numerator * UNIT // value.denominator)


def _mul(a, b):
    return min(MAX, a * b // UNIT)


def proper(tree):
    """One global connected-cut chart, applicable to every connected support."""
    n = len(tree.base)
    charges = [[None] * size for size in range(n + 1)]
    bases = list(map(_down, tree.base))
    floor = _down(tree.floor)
    adjacency = [
        [(v, _down(tree.base[v] * tree.factor[e])) for v, e in row] for row in tree.adj
    ]

    @lru_cache(None)
    def tail(u, parent):
        result = [UNIT]
        for v, q in adjacency[u]:
            if v == parent:
                continue
            branch = [_mul(q, z) for z in tail(v, u)]
            merged = result + [MAX] * len(branch)
            for i, a in enumerate(result):
                for j, b in enumerate(branch, 1):
                    merged[i + j] = min(merged[i + j], _mul(a, b))
            result = merged
        return result

    for u, v in tree.edges:
        left = [0] + [max(floor, _mul(bases[u], z)) for z in tail(u, v)[1:]]
        right = [0] + [max(floor, _mul(bases[v], z)) for z in tail(v, u)[1:]]
        for i, a in enumerate(left, 1):
            for j, b in enumerate(right, 1):
                row = charges[i + j]
                val = a + b
                if row[i] is None or val < row[i]:
                    row[i] = row[j] = val
    return [Fraction(x, UNIT) for x in _cut_proper(charges)]
