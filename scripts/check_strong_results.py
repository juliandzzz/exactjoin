"""Replay paired status/work/memory invariants and the integer scale of the Rust chart."""

import gzip
import json
from collections import Counter, defaultdict
from fractions import Fraction
from math import lcm
from statistics import median

from bench_strong_shape import cases
from strong_fixed import proper
from strong_tree import ROOT, Tree


def product_scale(tree):
    scale = tree.base[0].denominator
    queue = [(0, -1)]
    for u, parent in queue:
        for v, e in tree.adj[u]:
            if v != parent:
                q = tree.base[v] * tree.factor[e]
                scale *= lcm(tree.base[v].denominator, q.denominator)
                queue.append((v, u))
    return lcm(scale, tree.floor.denominator)


def main():
    tracks = ROOT / "docs/tracks"
    with gzip.open(tracks / "ablation-reference.jsonl.gz", "rt") as stream:
        refs = {
            r["case"]: Fraction(r["value"])
            for line in stream
            for r in [json.loads(line)]
            if r["status"] == "optimal"
        }
    with (tracks / "strong-lb-timing.jsonl").open() as stream:
        primary = [json.loads(line) for line in stream]
    with (tracks / "strong-lb-control.jsonl").open() as stream:
        controls = [json.loads(line) for line in stream]
    assert len(primary) == 446 and len(controls) == 20
    pairs = defaultdict(dict)
    verified = Counter()
    for r in primary + controls:
        assert 0 < r["peak_rss_bytes"] < 100_000_000
        assert r["probes"] <= (256 if r["group"] == "NR60-prefix" else 100_000)
        assert (r["value"] is not None) == (r["status"] == "optimal")
        if r["value"] is not None and r["case"] in refs:
            assert Fraction(r["value"]) == refs[r["case"]]
            verified[r["group"]] += 1
    for r in primary:
        assert r["variant"] not in pairs[r["case"]]
        pairs[r["case"]][r["variant"]] = r
    for group, c in cases("all"):
        a, b = (pairs[c["name"]][key] for key in ("base", "shape"))
        assert a["group"] == b["group"] == group and not a["shape_bound_used"]
        if a["value"] is not None and b["value"] is not None:
            assert Fraction(a["value"]) == Fraction(b["value"])
        if group.startswith("NR"):
            t = Tree(c)
            sc = product_scale(t)
            n = len(t.base)
            assert b["shape_bound_used"]
            assert Fraction(b["shape_bound_root_proper"]) == Fraction(
                proper(t)[n] * sc // 1, sc
            )
        else:
            assert not b["shape_bound_used"] and a["probes"] == b["probes"]
    print(
        f"{len(pairs)} primary pairs; {len(controls)} hard-control observations; "
        f"{dict(sorted(verified.items()))} independent frozen-value agreements"
    )
    print(
        "group | pairs | solved baseline / shape | matched probes | median algorithm ms | median paired speed | peak RSS bytes"
    )
    for group in ("NR20", "NR30", "NR40", "NR50", "NR60", "JOB", "CEB"):
        xs = [
            (x["base"], x["shape"])
            for x in pairs.values()
            if x["base"]["group"] == group
        ]
        print_cohort(group, xs)


def print_cohort(group, xs):
    both = [pair for pair in xs if all(r["status"] == "optimal" for r in pair)]

    def fmt(fn):
        return " / ".join(str(fn(i)) for i in (0, 1))

    print(
        group,
        len(xs),
        fmt(lambda i: sum(p[i]["status"] == "optimal" for p in xs)),
        fmt(lambda i: sum(p[i]["probes"] for p in both)),
        fmt(lambda i: round(median(p[i]["algorithm_ns"] for p in both) / 1e6, 3)),
        round(median(a["algorithm_ns"] / b["algorithm_ns"] for a, b in both), 3),
        fmt(lambda i: max(p[i]["peak_rss_bytes"] for p in xs)),
        sep=" | ",
    )


if __name__ == "__main__":
    main()
