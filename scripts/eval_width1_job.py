#!/usr/bin/env python3
"""Compare unrestricted and formal width-1 binary plans on frozen JOB-113.

Run: python3 scripts/eval_width1_job.py --sql-dir /path/to/queries
Only the interface constraint comes from Jiang et al. (arXiv:2603.15465).
Both DPs use the same connected supports and root-inclusive cardinalities,
not projected cardinalities or an implementation of their optimizer.
"""

from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import math
import re
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from statistics import median

ROOT = Path(__file__).resolve().parents[1]
JOB = ROOT / "benchmarks/job-113"
SQL_DIR = Path("/tmp/join-order-ext/reminiscent-job/join-order-benchmark/queries")
OUTPUT = ROOT / "docs/tracks/data/vldb-ood/width1-job113.json"
SUBOPT_EPS = Fraction(10001, 10000)
METRICS = (("join_only", False), ("leaf_inclusive", True))


@dataclass(frozen=True)
class Result:
    query: str
    closure_match: bool
    opt: int
    width1: int
    leaves: int

    def costs(self, include_leaves: bool) -> tuple[int, int]:
        base = self.leaves if include_leaves else 0
        return self.opt + base, self.width1 + base

    def ratio(self, include_leaves: bool) -> Fraction | None:
        opt, width1 = self.costs(include_leaves)
        return None if opt == width1 == 0 else Fraction(width1, opt)

    def record(self) -> dict:
        row = {"query": self.query, "closure_match": self.closure_match}
        for metric, leaves in METRICS:
            opt, width1 = self.costs(leaves)
            ratio = self.ratio(leaves)
            row[metric] = {
                "opt": opt,
                "width1": width1,
                "ratio": str(ratio) if ratio is not None else None,
            }
        return row


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sql-dir", type=Path, default=SQL_DIR, help="directory of JOB .sql files")
    parser.add_argument("--output", type=Path, default=OUTPUT)
    args = parser.parse_args()
    manifest = json.loads((JOB / "manifest.json").read_bytes())
    native = verified_bytes(JOB / "native-inputs.jsonl.gz", manifest["native_inputs"]["sha256"])
    records = gzip.decompress(native).splitlines()
    queries = manifest["queries"]
    if not len(records) == len(queries) == manifest["population_count"] == 113:
        raise ValueError("expected 113 JOB queries in both inputs")
    results = []
    for line, meta in zip(records, queries):
        (case,) = json.loads(line)["input"]["cases"]
        results.append(evaluate(case, meta, args.sql_dir))
    matched = [r for r in results if r.closure_match]
    report = {
        "native_sha256": manifest["native_inputs"]["sha256"],
        "objective": "Root-inclusive C_out on frozen connected supports; width1 / opt",
        "statistics": "All queries for counts; omit 0/0 for gmean, median and nearest-rank tails",
        "verified_sql_graphs": len(results),
        "alpha_acyclic": len(results),
        "closure_mismatches": [r.query for r in results if not r.closure_match],
        "summary": {"closure_matched": summarize(matched), "all_frozen": summarize(results)},
        "queries": [r.record() for r in results],
    }
    args.output.write_text(json.dumps(report, indent=2, allow_nan=False) + "\n", encoding="utf-8")
    print(json.dumps(report["summary"], indent=2))


def verified_bytes(path: Path, digest: str) -> bytes:
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"{path}: SHA-256 mismatch")
    return data


def evaluate(case: dict, meta: dict, sql_dir: Path) -> Result:
    query, n = case["name"], case["n"]
    if query != meta["query_id"] or case["relation_aliases"] != meta["table_alias_mapping"]:
        raise ValueError(f"{query}: manifest query or alias mapping mismatch")
    source = meta["source"]
    sql_path = sql_dir / Path(source["job_sql_path"]).name
    sql = verified_bytes(sql_path, source["job_sql_sha256"]).decode("utf-8")
    aliases = {r["alias"]: r["bit"] for r in case["relation_aliases"]}
    edges, classes = equalities(sql, aliases)
    if edges != set(map(tuple, case["edges"])) or edges != set(map(tuple, meta["edges"])):
        raise ValueError(f"{query}: SQL predicates differ from frozen edges")
    closure = {
        (i, j)
        for i, j in combinations(range(n), 2)
        if any(mask & (1 << i) and mask & (1 << j) for mask in classes)
    }
    if not gyo(n, classes):
        raise ValueError(f"{query}: no running-intersection join tree")
    cards = {int(mask): int(card) for mask, card in case["cards"].items()}
    if cards.keys() != connected_supports(n, edges) or min(cards.values()) < 0:
        raise ValueError(f"{query}: invalid connected support table")
    opt, width1 = optimal_costs(n, cards, classes)
    leaves = sum(cards[1 << i] for i in range(n))
    return Result(query, edges == closure, opt, width1, leaves)


def equalities(sql: str, aliases: dict[str, int]) -> tuple[set[tuple[int, int]], list[int]]:
    """Frozen JOB syntax only. Close predicates on columns, not on relations."""
    graph: dict[str, set[str]] = {}
    edges = set()

    def bit(column: str) -> int:
        return aliases[column.split(".")[0]]

    for a, b in re.findall(r"(\w+\.\w+)\s*=\s*(\w+\.\w+)", sql):
        graph.setdefault(a, set()).add(b)
        graph.setdefault(b, set()).add(a)
        i, j = bit(a), bit(b)
        edges.add((min(i, j), max(i, j)))
    classes = []
    while graph:
        pending = {next(iter(graph))}
        mask = 0
        while pending:
            column = pending.pop()
            mask |= 1 << bit(column)
            pending.update(graph.pop(column).intersection(graph))
        classes.append(mask)
    return edges, classes


def gyo(n: int, classes: list[int]) -> bool:
    """Remove a join-tree leaf iff one remaining bag covers all its shared keys."""
    bags = [{j for j, mask in enumerate(classes) if mask & (1 << i)} for i in range(n)]
    while len(bags) > 1:
        for i, bag in enumerate(bags):
            others = bags[:i] + bags[i + 1:]
            shared = bag & set().union(*others)
            if any(shared <= parent for parent in others):
                bags = others
                break
        else:
            return False
    return True


def connected_supports(n: int, edges: set[tuple[int, int]]) -> set[int]:
    neighbors = [0] * n
    for i, j in edges:
        neighbors[i] |= 1 << j
        neighbors[j] |= 1 << i
    pending = [1 << i for i in range(n)]
    seen = set(pending)
    while pending:
        support = pending.pop()
        frontier = 0
        for i, adjacent in enumerate(neighbors):
            if support & (1 << i):
                frontier |= adjacent
        frontier &= ~support
        while frontier:
            larger = support | (frontier & -frontier)
            if larger not in seen:
                seen.add(larger)
                pending.append(larger)
            frontier &= frontier - 1
    return seen


def width_one(support: int, classes: list[int]) -> bool:
    witnesses = support
    for mask in classes:
        if mask & support and mask & ~support:
            witnesses &= mask
    return bool(witnesses)


def optimal_costs(n: int, cards: dict[int, int], classes: list[int]) -> tuple[int, int]:
    """Root-inclusive, join-only DP on a verified connected-support table."""
    # No support occurs twice in one plan, so this bounds every feasible cost.
    infinity = 1 + sum(cards.values())
    opt = [infinity] * (1 << n)
    restricted = [infinity] * (1 << n)
    for support in sorted(cards):
        if support & (support - 1) == 0:
            opt[support] = restricted[support] = 0
            continue
        allowed = width_one(support, classes)
        best = best_one = infinity
        # Each unordered split once; disconnected children retain infinity.
        left = (support - 1) & support
        while left > support // 2:
            right = support ^ left
            cost = opt[left] + opt[right]
            if cost < best:
                best = cost
            if allowed:
                cost = restricted[left] + restricted[right]
                if cost < best_one:
                    best_one = cost
            left = (left - 1) & support
        opt[support] = best + cards[support]
        if best_one < infinity:
            restricted[support] = best_one + cards[support]
    if not opt[-1] <= restricted[-1] < infinity:
        raise ValueError("missing feasible width-1 plan or invalid optimum")
    return opt[-1], restricted[-1]


def summarize(rows: list[Result]) -> dict:
    summary = {
        "count": len(rows),
        "exact_matches": sum(r.opt == r.width1 for r in rows),
        "strict_losses": sum(r.opt < r.width1 for r in rows),
    }
    for metric, leaves in METRICS:
        ratios = {r.query: r.ratio(leaves) for r in rows}
        values = sorted(x for x in ratios.values() if x is not None)
        n = len(values)
        # Subopt. uses all instances; only distribution statistics drop 0/0 ties.
        count = sum(x > SUBOPT_EPS for x in values)
        summary[metric] = {
            "zero_ties": [q for q, x in ratios.items() if x is None],
            "ratio_count": n,
            "suboptimal_gt_1_0001": count,
            "suboptimal_pct": 100 * count / len(rows),
            "gmean": math.exp(math.fsum(math.log(x) for x in values) / n),
            "median": float(median(values)),
            **{f"p{q}": float(values[(q * n - 1) // 100]) for q in (90, 95, 99)},
            "max": float(values[-1]),
            "max_queries": [q for q, x in ratios.items() if x == values[-1]],
        }
    return summary


if __name__ == "__main__":
    main()
