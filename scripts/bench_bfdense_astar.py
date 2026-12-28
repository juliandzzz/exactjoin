#!/usr/bin/env python3
"""Paired exact-auto experiment. See docs/tracks/algo-bfdense-astar-pricing.md.

Use -B to leave no bytecode. Requires only stdlib and bench_exact_auto beside this script.
Run --instrument separately; --random is independent of the paired clocks.
"""

import argparse
import gzip
import hashlib
import json
import math
import random
import time
from collections import Counter
from contextlib import ExitStack, closing
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from statistics import median

from bench_exact_auto import (
    FROZEN_SUITES,
    ROOT,
    PersistentWorker,
    load_suite,
    shifted_geomean_ms,
)

DATA = ROOT / "docs/tracks/data/vldb-ood"
SIZES = {"tree": 240, "wing": 45, "dense": 84, "job-113": 113, "ceb-49": 49}


def references(cases, baseline):
    # Only archived optimal rows count. Cross-check all overlaps, not just exact-auto.
    refs = {}
    with gzip.open(DATA / "ood-sweeps-topologies-500ms.raw.json.gz", "rt") as f:
        for run in json.load(f)["ood-topologies"].values():
            for name, row in run.items():
                if row["optimal"]:
                    check_value(refs, name, Fraction(row["value"]))
    job = json.loads((DATA / "width1-job113.json").read_text())
    for row in job["queries"]:
        check_value(refs, row["query"], Fraction(row["join_only"]["opt"]))
    with (ROOT / "benchmarks/ceb-pilot-49/validation.jsonl").open() as f:
        for line in f:
            row = json.loads(line)
            if "fraction_oracle" not in row:
                continue
            check_value(
                refs,
                row["query_id"],
                Fraction(row["fraction_oracle"]["optimal_root_inclusive_objective"]),
            )
    # Only eight CEB rows ship objective labels. Complete and cross-check both
    # captured-table suites with an independent DP traversal before any timings.
    with closing(PersistentWorker(baseline, "dpccp", 15000)) as oracle:
        for group, payload, c in cases:
            if group in ("job-113", "ceb-49"):
                validate(c, oracle.run_case(payload), refs)
    return refs


def check_value(refs, name, value):
    known = refs.setdefault(name, value)
    if known != value:
        raise ValueError(f"{name}: exact C_out {value} differs from {known}")


def all_cases():
    for suite in ["ood-topologies", "job-113", "ceb-49"]:
        for name, payload, c in load_suite(FROZEN_SUITES[suite]):
            group = suite
            if suite == "ood-topologies":
                group = (
                    "tree"
                    if c["m"] == c["n"] - 1
                    else "wing"
                    if name.startswith("ood-cwing-")
                    else "dense"
                )
            yield group, payload, c


def validate(c, row, refs):
    name = c["name"]
    if (
        row["case"] != name
        or row["status"] != "optimal"
        or not row["optimal"]
        or not row["plan_valid"]
    ):
        raise ValueError(f"invalid solution: {name}, {row.get('status')}")
    edge_masks = [(1 << u) | (1 << v) for u, v in c["edges"]]
    if "cards" not in c:
        base = list(map(Fraction, c["base_cards"]))
        sel = list(map(Fraction, c["edge_selectivities"]))
        floor = Fraction(c.get("card_floor", 0))

    def visit(t):
        if type(t) is int and 0 <= t < c["n"]:
            return 1 << t, Fraction(0)
        if not isinstance(t, list) or len(t) != 2:
            raise ValueError(f"{name}: invalid tree node {t}")
        a, x = visit(t[0])
        b, y = visit(t[1])
        s = a | b
        if a & b or not any(e & a and e & b for e in edge_masks):
            raise ValueError(f"{name}: illegal join {t}")
        if "cards" in c:
            card = Fraction(c["cards"][str(s)])
        else:
            product = math.prod(x for i, x in enumerate(base) if s >> i & 1)
            product *= math.prod(x for e, x in zip(edge_masks, sel) if e & s == e)
            card = max(floor, product)
        return s, x + y + card

    support, value = visit(row["plan"])
    if support != (1 << c["n"]) - 1 or value != Fraction(row["value"]):
        raise ValueError(f"{name}: invalid reported objective or missing vertex")
    check_value(refs, name, value)


def random_case(rng, i):
    family = i % 5
    n = rng.randrange(5, 10)
    # Ring + chords; the final two families force a depth-two pendant and arbitrary wings.
    core = rng.randrange(3, n - 1) if family >= 3 else n
    edges = {(v, v + 1) for v in range(core - 1)} | {(0, core - 1)}
    edges.update(e for e in combinations(range(core), 2) if rng.random() < 0.45)
    if core < n:
        edges.add((rng.randrange(core), core))
        edges.add((core, core + 1))
        edges.update((rng.randrange(v), v) for v in range(core + 2, n))
    edges = sorted(edges)
    c = {"name": f"random-{i}", "n": n, "m": len(edges), "edges": edges}
    if family == 0:
        cards = {}
        for s in range(1, 1 << n):
            reached = s & -s
            while True:
                before = reached
                for u, v in edges:
                    e = (1 << u) | (1 << v)
                    if reached & e:
                        reached |= s & e
                if before == reached:
                    break
            if reached == s:
                cards[str(s)] = rng.choice(["0", "1/7", "3", "3", "8/5", "77"])
        return dict(c, cards=cards)
    pool = ["1/9", "1/2", "1", "1", "4/3", "3", "16"]
    if family == 2:
        pool += ["0"]
    c.update(
        base_cards=rng.choices(pool, k=n),
        edge_selectivities=rng.choices(pool, k=len(edges)),
    )
    if family == 2 or i % 3 == 0:
        c["card_floor"] = str((i // 5) % 2)
    return c


def differential(args):
    rng = random.Random(args.seed)
    hits = Counter()
    with (
        closing(PersistentWorker(args.baseline, "dpccp", 5000)) as oracle,
        closing(PersistentWorker(args.candidate, "exact-auto", 5000)) as solver,
    ):
        for i in range(args.random):
            c = random_case(rng, i)
            p = json.dumps({"cases": [c]}).encode()
            refs = {}
            validate(c, oracle.run_case(p), refs)
            row = solver.run_case(p)
            validate(c, row, refs)
            hits[row["dispatch_engine"]] += 1
            if "cards" not in c:
                hits["floor=" + c.get("card_floor", "absent")] += 1
                if "0" in c["base_cards"] + c["edge_selectivities"]:
                    hits["zeros"] += 1
            if row.get("bound_pruned") is not None:
                hits["dense_bound"] += 1
            if row.get("bound_seeded"):
                hits["seed_certified"] += 1
    print("dpccp", args.random, "mismatches=0", dict(hits), flush=True)


def solved(row, ms):
    return row["optimal"] and row["complete_algorithm_ns"] <= ms * 1_000_000


def compare(both, field):
    values = [p["b"][field] / p["a"][field] for p in both if p["a"][field]]
    return round(median(values), 5) if values else None


def summary(rows, ms):
    for group in ["ood", *SIZES]:
        part = [
            p
            for p in rows
            if p["group"] == group
            or (group == "ood" and p["group"] in ("tree", "wing", "dense"))
        ]
        if not part:
            continue

        def ok(pair, arm):
            return solved(pair[arm], ms)

        both = [p for p in part if ok(p, "a") and ok(p, "b")]
        bf = [
            p for p in both if all("connected_supports_settled" in p[k] for k in "ab")
        ]
        gains = [p["a"]["case"] for p in part if ok(p, "b") and not ok(p, "a")]
        losses = [p["a"]["case"] for p in part if ok(p, "a") and not ok(p, "b")]

        result = {
            "group": group,
            "n": len(part),
            "both": len(both),
            "gains": gains,
            "losses": losses,
            "median_b_a": compare(both, "complete_algorithm_ns"),
            "wall_b_a": compare(both, "wall_ns"),
            "bf_joint": len(bf),
        }
        for arm in "ab":
            times = [
                p[arm]["complete_algorithm_ns"] / 1e6 if ok(p, arm) else ms
                for p in part
            ]
            result[arm] = {
                "solved": sum(ok(p, arm) for p in part),
                "sgm": round(shifted_geomean_ms(times), 5),
                "settled": sum(p[arm]["connected_supports_settled"] for p in bf),
                "live": sum(p[arm]["support_state_live_records"] for p in bf),
            }
        print(json.dumps(result), flush=True)


def paired(args):
    cases = list(all_cases())
    frozen = references(cases, args.baseline)
    refs = frozen.copy()
    if Counter(g for g, _, _ in cases) != SIZES or len(
        {c["name"] for _, _, c in cases}
    ) != len(cases):
        raise ValueError("unexpected suite sizes or names")
    covered = Counter(g for g, _, c in cases if c["name"] in frozen)
    if covered != dict(SIZES, tree=230, wing=15, dense=73) or sum(
        covered.values()
    ) != len(frozen):
        raise ValueError(f"unexpected reference coverage: {covered}")
    if args.groups:
        cases = [x for x in cases if x[0] in args.groups]
    paths = {"a": args.baseline, "b": args.candidate}
    extra = ["--instrument"] if args.instrument else []
    pairs = []
    checked = {k: set() for k in paths}
    with ExitStack() as stack:
        output = stack.enter_context(args.output.open("x"))
        print(
            json.dumps(
                {
                    "binary_sha256": {
                        k: hashlib.sha256(v.read_bytes()).hexdigest()
                        for k, v in paths.items()
                    },
                    "ms": args.ms,
                    "instrument": args.instrument,
                    "reverse": args.reverse,
                }
            ),
            file=output,
        )
        workers = {
            k: stack.enter_context(
                closing(PersistentWorker(path, "exact-auto", args.ms, extra))
            )
            for k, path in paths.items()
        }
        for w in workers.values():
            w.run_case(cases[0][1])
        for index, (group, payload, c) in enumerate(cases):
            order = "ba" if (index + int(args.reverse)) % 2 else "ab"
            pair = {"group": group, "order": order}
            for k in order:
                start = time.perf_counter_ns()
                row = workers[k].run_case(payload)
                row["wall_ns"] = time.perf_counter_ns() - start
                pair[k] = row
            for k in order:
                row = pair[k]
                if row["optimal"]:
                    validate(c, row, refs)
                    checked[k].add(c["name"])
                elif row["status"] != "timeout" or row["case"] != c["name"]:
                    raise ValueError(row)
            pairs.append(pair)
            print(json.dumps(pair, separators=(",", ":")), file=output, flush=True)
    summary(pairs, args.ms)
    # Recheck missing archived optima outside the timed pairs, never impute a timeout.
    for k, path in paths.items():
        target = {c["name"] for _, _, c in cases if c["name"] in frozen}
        missing = target - checked[k]
        print(
            k,
            "frozen",
            len(target),
            "checked in timed pass",
            len(target) - len(missing),
            "missing",
            sorted(missing),
            flush=True,
        )
        if missing and args.recheck_ms:
            with closing(PersistentWorker(path, "exact-auto", args.recheck_ms)) as w:
                for _, p, c in cases:
                    if c["name"] in missing:
                        validate(c, w.run_case(p), refs)
            print(k, "rechecked", len(missing), "outside timing")
    if args.audit_dense:
        with closing(PersistentWorker(args.baseline, "exact-auto", 30_000)) as w:
            for (group, payload, c), pair in zip(cases, pairs):
                if (
                    group == "dense"
                    and not pair["a"]["optimal"]
                    and pair["b"]["optimal"]
                ):
                    row = w.run_case(payload)
                    validate(c, row, refs)
                    print(
                        "extended-baseline",
                        c["name"],
                        row["complete_algorithm_ns"],
                        row["connected_supports_settled"],
                        pair["b"]["connected_supports_settled"],
                    )
    print("mismatches=0", flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("baseline", type=Path)
    cli.add_argument("candidate", type=Path)
    cli.add_argument("--output", type=Path, help="write paired JSONL to a new file")
    cli.add_argument("--groups", nargs="+", choices=SIZES)
    cli.add_argument("--ms", type=int, default=500)
    cli.add_argument("--recheck-ms", type=int, default=15000)
    cli.add_argument("--random", type=int, default=0, metavar="N")
    cli.add_argument("--seed", type=int, default=20261213)
    cli.add_argument(
        "--audit-dense",
        action="store_true",
        help="recheck newly solved dense instances at 30 s on baseline",
    )
    cli.add_argument("--instrument", action="store_true")
    cli.add_argument("--reverse", action="store_true")
    args = cli.parse_args()
    if not (args.output or args.random) or args.ms <= 0 or args.random < 0:
        cli.error("supply --output and/or --random N with positive budgets")
    if args.random:
        differential(args)
    if args.output:
        paired(args)


if __name__ == "__main__":
    main()
