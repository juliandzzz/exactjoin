"""Reproducible, single-process TTN optimizer comparison; no third-party packages."""

from __future__ import annotations

import gc
import platform
from collections.abc import Iterator
from functools import partial
from heapq import heapify, heappop, heappush
from random import Random
from statistics import median
from time import perf_counter_ns
from typing import TYPE_CHECKING

if __package__ or TYPE_CHECKING:
    from .solver import (
        TTN,
        SearchStats,
        dp_exact_oms,
        tensor_exact_join,
        tensor_ikkbz,
        tensor_lindp,
    )
else:
    from solver import (
        TTN,
        SearchStats,
        dp_exact_oms,
        tensor_exact_join,
        tensor_ikkbz,
        tensor_lindp,
    )


def instance(family: str, n: int, seed: int, opened: bool) -> TTN:
    """Use a private stream per case. Dimensions are independent draws, including 1."""
    rng = Random(seed)
    pairs = list(_edges(family, n, rng))
    opens = [rng.randint(1, 4) if opened else 1 for _ in range(n)]
    return TTN(opens, [(u, v, rng.randint(1, 16)) for u, v in pairs])


def _edges(family: str, n: int, rng: Random) -> Iterator[tuple[int, int]]:
    if family == "pruefer":
        code = [rng.randrange(n) for _ in range(n - 2)]
        degree = [1] * n
        for v in code:
            degree[v] += 1
        leaves = [v for v in range(n) if degree[v] == 1]
        heapify(leaves)
        for v in code:
            yield heappop(leaves), v
            degree[v] -= 1
            if degree[v] == 1:
                heappush(leaves, v)
        yield leaves[0], leaves[1]
        return
    for v in range(1, n):
        if family == "binary":
            yield (v - 1) // 2, v
        elif family == "spider":
            yield max(0, v - 4), v
        elif family == "star":
            yield 0, v
        elif family == "path":
            yield v - 1, v
        else:
            raise ValueError(f"unknown family: {family}")


def measure(t: TTN, repetitions: int) -> str:
    samples: list[list[int]] = [[] for _ in range(4)]
    values: dict[int, tuple[int, int]] = {}
    for run in range(repetitions):
        for i in range(4) if run % 2 == 0 else reversed(range(4)):
            stats = SearchStats()
            optimize = (
                tensor_ikkbz,
                tensor_lindp,
                partial(dp_exact_oms, stats=stats),
                partial(tensor_exact_join, stats=stats),
            )[i]
            gc.collect()
            start = perf_counter_ns()
            plan = optimize(t)
            samples[i].append(perf_counter_ns() - start)
            value = (t.verify(plan), stats.nodes)
            if i in values and value != values[i]:
                raise AssertionError("nondeterministic result")
            values[i] = value
    linear, intervals, opt, exact = (values[j] for j in range(4))
    if not (linear[0] >= intervals[0] >= opt[0] == exact[0]):
        raise AssertionError(f"inconsistent costs: {values}")
    timing = [median(group) / 1e6 for group in samples]
    times = " | ".join(f"{ms:.2f}" for ms in timing)
    ratio = f"{opt[1] / exact[1]:.2f}" if exact[1] else "—"
    return (
        f"{opt[0]} | {linear[0] - opt[0]} | {intervals[0] - opt[0]} | {times} | "
        f"{opt[1]} | {exact[1]} | {ratio} | {timing[2] / timing[3]:.2f}"
    )


def main() -> None:
    print(
        f"{platform.python_implementation()} {platform.python_version()}, {platform.platform()}; "
        "median of 3 runs, milliseconds"
    )
    print()
    print(
        "| Family | n | Legs | Seed | OPT | IK Δ | LinDP Δ | IK ms | LinDP ms | DP ms | "
        "EJ ms | DP nodes | EJ nodes | Nodes × | Time × |"
    )
    print("|:---|---:|:---|" + "---:|" * 12)
    for i, family in enumerate(("spider", "binary", "pruefer")):
        for n, opened in ((16, False), (20, True), (24, False), (27, True)):
            seed = 12400 + 100 * i + n
            t = instance(family, n, seed, opened)
            row = measure(t, 3)
            print(
                f"| {family} | {n} | {'open' if opened else 'closed'} | {seed} | {row} |",
                flush=True,
            )


if __name__ == "__main__":
    main()
