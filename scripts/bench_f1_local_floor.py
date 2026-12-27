"""Paired exact-auto experiment on frozen factorized trees (stdlib only).

Build the two isolated executables as described in algo-f1-local-floor.md.
No subprocess overlap. Diagnostics, cross-checks and oracle retries are not timed pairs.
"""

from __future__ import annotations

import argparse
import gzip
import json
import math
import os
import random
import statistics
import subprocess
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

from eval_heuristics import CaseModel, load_suite_cases, verify_plan_and_cout

ROOT = Path(__file__).resolve().parents[1]
SUITES = ROOT / "benchmarks/ood-blind"
DATA = ROOT / "docs/tracks/data/vldb-ood"
MODES = ("floor", "edge", "seed", "all")
CAP = 500


def frozen():
    groups = defaultdict(list)
    oracle = {}
    old = set()
    for suite, archive in [
        ("ood-nr-trees", "ood-nr-trees"),
        ("ood-topologies", "ood-sweeps-topologies"),
    ]:
        with gzip.open(DATA / f"{archive}-500ms.raw.json.gz", "rt") as stream:
            raw = json.load(stream)[suite]
        for c in load_suite_cases(SUITES / f"{suite}.jsonl.gz"):
            if c["m"] != c["n"] - 1:
                continue
            key = c["name"]
            group = (
                "topo"
                if suite == "ood-topologies"
                else "f1"
                if c.get("card_floor") == "1"
                else "f0"
            )
            groups[group].append(c)
            if not raw["exact-auto"][key]["optimal"]:
                old.add(key)
            for records in raw.values():
                row = records[key]
                if (row["n"], row["m"]) != (c["n"], c["m"]):
                    raise ValueError(f"frozen shape mismatch: {key}")
                if row["optimal"]:
                    value = Fraction(row["value"])
                    if oracle.setdefault(key, value) != value:
                        raise ValueError(f"conflicting frozen optima: {key}")
    if {k: len(v) for k, v in groups.items()} != {"f0": 450, "f1": 125, "topo": 240} or len(
        oracle
    ) != 785:
        raise ValueError("unexpected frozen coverage")
    return groups, oracle, old


def invoke(work, mode, cases, *, algorithm="exact-auto", ms=CAP, instrument=False):
    binary = "baseline" if mode == "base" else "candidate"
    cmd = [str(work / binary), "--input", "-", "--algorithm", algorithm, "--timeout-ms", str(ms)]
    if instrument:
        cmd.append("--instrument")
    env = {**os.environ, "F1_MODE": mode, "QJ_R169_PERSISTENT_STDIN": "0"}
    result = subprocess.run(
        cmd,
        input=json.dumps({"cases": cases}),
        stdout=subprocess.PIPE,
        text=True,
        env=env,
        check=True,
    )
    rows = json.loads(result.stdout)["results"]
    if [r["case"] for r in rows] != [c["name"] for c in cases]:
        raise ValueError(f"incomplete run: {mode}")
    for row in rows:
        if row["status"] != ("optimal" if row["optimal"] else "timeout"):
            raise ValueError(f"unexpected status: {row}")
    return rows


def verify(c, row, known):
    if not row["optimal"]:
        return
    key = c["name"]
    cost = verify_plan_and_cout(CaseModel.from_case(c), row["plan"])
    if (
        not row["plan_valid"]
        or cost != Fraction(row["value"])
        or known.setdefault(key, cost) != cost
    ):
        raise ValueError(f"Fraction mismatch: {key}, {cost}, {row['value']}, {known.get(key)}")


def small(work):
    rng = random.Random(175)
    cases = []
    for i in range(512):
        n = rng.randrange(3, 12)
        vertices = rng.sample(range(n), n)
        edges = [[v, vertices[rng.randrange(k)]] for k, v in enumerate(vertices[1:], 1)]
        vals = ["1/7", "1/2", "1", "2/3", "2", "7", "9/2"]
        b = rng.choices(vals, k=n)
        f = rng.choices(vals, k=n - 1)
        if i % 7 == 0:
            b[vertices[0]] = "0"
        elif i % 7 == 1:
            f[-1] = "0"
        elif i % 7 == 2:
            b[vertices[0]], b[vertices[1]], f[0] = "2", "1", "1/2"
        elif i % 7 == 3:
            b = ["1"] * n
            f = ["1"] * (n - 1)
        for floor in ("0", "1"):
            cases.append(
                {
                    "name": f"small-{i}-{floor}",
                    "n": n,
                    "m": n - 1,
                    "edges": edges,
                    "base_cards": b,
                    "edge_selectivities": f,
                    "card_floor": floor,
                }
            )
    known = {}
    for mode, algo in [("base", "dpccp")] + [
        (m, a) for m in ("base", *MODES) for a in ("exact-auto", "bushy-ikkbz")
    ]:
        rows = invoke(work, mode, cases, algorithm=algo, ms=5000)
        for c, row in zip(cases, rows):
            if not row["optimal"]:
                raise RuntimeError(f"small timeout: {row['case']}")
            verify(c, row, known)
        print("verified", mode, algo, len(rows), flush=True)


def pairs(work, groups):
    with (work / "pairs.jsonl").open("w") as stream:
        for mode in MODES:
            for group, cases in groups.items():
                for i, c in enumerate(cases):
                    order = ("base", mode) if i % 2 == 0 else (mode, "base")
                    runs = {m: invoke(work, m, [c])[0] for m in order}
                    stream.write(json.dumps([group, mode, runs]) + "\n")
                stream.flush()
                print("paired", mode, group, len(cases), flush=True)


def time_ms(row):
    if row["optimal"] and row["complete_algorithm_ns"] <= CAP * 1000000:
        return row["complete_algorithm_ns"] / 1e6
    return None


def sgm(times):
    return math.expm1(statistics.mean(math.log1p(CAP if t is None else t) for t in times))


def summarize(work, groups, oracle, old):
    known = oracle.copy()
    data = defaultdict(list)
    wanted = [(g, m, c) for m in MODES for g, cs in groups.items() for c in cs]
    coverage = defaultdict(set)
    verified = 0
    with (work / "pairs.jsonl").open() as stream:
        for i, (group, mode, c) in enumerate(wanted):
            g, m, runs = json.loads(next(stream))
            order = ["base", mode] if len(data[group, mode]) % 2 == 0 else [mode, "base"]
            if (group, mode, order) != (g, m, list(runs)):
                raise ValueError(f"incorrect pair order on row {i}")
            name = c["name"]
            for arm, r in runs.items():
                if name != r["case"] or r["counters_instrumented"]:
                    raise ValueError(f"invalid timed run: {name}")
                verify(c, r, known)
                if r["optimal"]:
                    coverage[arm].add(name)
                    verified += 1
            result = (name, time_ms(runs["base"]), time_ms(runs[mode]))
            data[group, mode].append(result)
            if name in old:
                data[group + "-old", mode].append(result)
        if next(stream, None) is not None:
            raise ValueError("extra pairs")
    print(
        "Fraction-verified plans",
        verified,
        "of",
        len(wanted) * 2,
        "timed calls; new optima",
        sorted(known.keys() - oracle.keys()),
    )
    for (group, mode), samples in data.items():
        both = [b / a for _, a, b in samples if a is not None and b is not None]
        print(
            group,
            mode,
            *(sum(s[j] is not None for s in samples) for j in (1, 2)),
            *(round(sgm([s[j] for s in samples]), 4) for j in (1, 2)),
            len(both),
            round(statistics.median(both), 4) if both else None,
            "gained",
            [k for k, a, b in samples if a is None and b is not None],
            "lost",
            [k for k, a, b in samples if a is not None and b is None],
            "old solved",
            [k for k, a, b in samples if k in old and b is not None],
        )
    pending = {arm: sorted(oracle.keys() - coverage[arm]) for arm in ("base", *MODES)}
    print("untimed replay required", pending)
    return pending


def retry(work, groups, oracle, missing):
    cases = {c["name"]: c for cs in groups.values() for c in cs}
    with (work / "replay.jsonl").open("w") as stream:
        for mode, keys in missing.items():
            for key in keys:
                c = cases[key]
                row = invoke(work, mode, [c], ms=15000)[0]
                if not row["optimal"]:
                    raise RuntimeError(f"oracle replay timeout: {key} {mode}")
                verify(c, row, oracle)
                stream.write(json.dumps([mode, row]) + "\n")
                print(
                    "replayed", mode, key, round(row["complete_algorithm_ns"] / 1e6, 2), flush=True
                )


def root_sides(case):
    """Independent exact census of both connected sides of every single-edge cut."""
    model = CaseModel.from_case(case)
    adj = model.adj_list

    def walk(v, parent):
        result = {v}
        for u in adj[v]:
            if u != parent:
                result.update(walk(u, v))
        return result

    def minima(side):
        @lru_cache(None)
        def product(v, parent):
            p = model.base_cards[v]
            for u in adj[v]:
                if u in side and u != parent:
                    factor = model.edge_sel[min(u, v), max(u, v)]
                    p *= min(1, factor * product(u, v))
            return p

        return {v for v in side if product(v, -1) >= 1}

    globally = minima(set(range(model.n)))
    total = Counter(global_empty=not globally, global_full=len(globally) == model.n)
    for a, b in model.edges:
        for v, p in [(a, b), (b, a)]:
            s = walk(v, p)
            if len(s) < 3:
                continue
            local = minima(s)
            total.update(
                sides=1,
                unsafe=not s <= globally,
                any_gain=bool(local - globally),
                rescued_sides=local == s and not s <= globally,
            )
    return total


def cherry_budget(model, cap, *, subtract_floor=False):
    """Exact min-weight k-matching of a tree, with strict root-residual cutoff."""

    def visit(v, parent):
        # Key: (number of matching edges, v already matched to a child).
        t = {(0, False): Fraction(0)}
        for w in model.adj_list[v]:
            if w == parent:
                continue
            z = visit(w, v)
            weight = model.card_from_scratch((1 << v) | (1 << w))
            if subtract_floor:
                weight -= model.floor
            updated = {}
            for (k, busy), x in t.items():
                for (j, used), y in z.items():
                    cost = x + y
                    key = (k + j, busy)
                    updated[key] = min(cost, updated.get(key, cost))
                    if not (busy or used):
                        key = (k + j + 1, True)
                        updated[key] = min(cost + weight, updated.get(key, cost + weight))
            t = updated
        return t

    residual = cap - model.card_from_scratch((1 << model.n) - 1)
    if subtract_floor:
        residual -= (model.n - 2) * model.floor
    return max((k for (k, _), w in visit(0, -1).items() if w < residual), default=0)


def prefix_certificate(case, cap):
    """Offline F=1 diagnostic. A short lower certificate plus a fully verified witness."""
    model = CaseModel.from_case(case)
    if model.n <= 6 or model.floor != 1:
        raise ValueError("requires a proper six-vertex prefix and unit floor")
    full = (1 << model.n) - 1
    fixed = model.card_from_scratch(full) + model.n - 2
    budget = cap - fixed

    def extend(mask):
        return {
            mask | (1 << w)
            for v in range(model.n)
            if mask & (1 << v)
            for w in model.adj_list[v]
            if not mask & (1 << w)
        }

    def excess(mask):
        return model.card_from_scratch(mask) - 1

    # Two or more cherries must pay for a disjoint pair. Every skipped prefix
    # already costs more than the cap. The bound stops at equality or size six;
    # a floor hit alone does not promise a free continuation.
    seeds = [((1 << v) | (1 << w), [v, w]) for v, w in model.edges]
    active = [(s, plan, excess(s)) for s, plan in seeds if excess(s) <= budget]
    lower = min([budget] + [x + y for a, _, x in active for b, _, y in active if not a & b])
    best = None
    stack = [(s, plan, paid, 2) for s, plan, paid in active]
    while stack:
        s, plan, paid, size = stack.pop()
        if size < 6 and paid < budget:
            for t in extend(s):
                nxt = paid + excess(t)
                if nxt <= budget:
                    stack.append((t, [plan, (t ^ s).bit_length() - 1], nxt, size + 1))
            continue
        lower = min(lower, paid)
        while s != full:
            t = min(extend(s), key=lambda q: (model.raw_card_from_scratch(q), q))
            plan = [plan, (t ^ s).bit_length() - 1]
            s = t
        cost = verify_plan_and_cout(model, plan)
        best = cost if best is None else min(best, cost)
    if best != fixed + lower:
        raise ValueError(f"{model.name}: budget certificate did not close")
    return best


def diagnose(work, groups):
    with (work / "diagnostics.jsonl").open("w") as stream:
        for group, cases in groups.items():
            modes = (
                ("base", "seed", "edge", "floor", "census")
                if group == "f1"
                else ("base", "seed", "edge")
            )
            for mode in modes:
                for c in cases:
                    row = invoke(work, mode, [c], instrument=True)[0]
                    stream.write(json.dumps([group, mode, row]) + "\n")
                stream.flush()
                print("profiled", group, mode, flush=True)


def explain(work, groups, oracle, old):
    runs = defaultdict(dict)
    known = oracle.copy()
    cases = {c["name"]: c for cs in groups.values() for c in cs}
    with (work / "diagnostics.jsonl").open() as stream:
        for line in stream:
            group, mode, r = json.loads(line)
            verify(cases[r["case"]], r, known)
            runs[group, mode][r["case"]] = r
    for group, cs in groups.items():
        if group == "f1":
            side = {c["name"]: root_sides(c) for c in cs}
            for subset in [set(side), old.intersection(side)]:
                print(
                    "sides",
                    len(subset),
                    sum((side[k] for k in subset), Counter()),
                    "trees with gains",
                    sum(side[k]["any_gain"] > 0 for k in subset),
                    "trees with whole gains",
                    sum(side[k]["rescued_sides"] > 0 for k in subset),
                )
        base = runs[group, "base"]
        if group == "f1":
            proof = Counter()
            for key in sorted(old.intersection(base)):
                model = CaseModel.from_case(cases[key])
                cap = Fraction(base[key]["stats"]["initial_incumbent"])
                answer = prefix_certificate(cases[key], cap)
                if known.setdefault(key, answer) != answer:
                    raise ValueError(f"prefix optimum mismatch: {key}")
                h = cherry_budget(model, cap)
                h_floor = cherry_budget(model, cap, subtract_floor=True)
                proof[h, h_floor] += 1
                print("opening", key, "h", h, h_floor, "cap/opt", str(cap), str(answer))
            print("old F1 exact opening certificates", sum(proof.values()), proof)
        for (g, mode), rows in runs.items():
            if g != group or mode == "base":
                continue
            if len(rows) != len(cs) or len(base) != len(cs):
                raise ValueError(f"incomplete diagnostics: {group} {mode}")
            for subset in [set(rows), old.intersection(rows)]:
                if not subset:
                    continue
                totals, hits = Counter(), Counter()
                seed_ns = []
                wins = []
                probes = []
                for name in sorted(subset):
                    r, b = rows[name], base[name]
                    stats, baseline = r["stats"] or {}, b["stats"] or {}
                    if "local" not in stats:
                        continue
                    info = stats["local"]
                    if time_ms(r) is not None and time_ms(b) is not None:
                        probes.append((baseline["probes"], stats["probes"]))
                    for k, v in info.items():
                        if k not in ("seed_ns", "before_seed"):
                            totals[k] += v
                            hits[k] += int(v > 0)
                    if info["before_seed"] is not None:
                        seed_ns.append(info["seed_ns"])
                        u, v = Fraction(info["before_seed"]), Fraction(stats["initial_incumbent"])
                        if u != Fraction(baseline["initial_incumbent"]) or v > u:
                            raise ValueError(f"unexpected incumbent: {name}")
                        if v < u:
                            model = CaseModel.from_case(cases[name])
                            wins.append(
                                (
                                    name,
                                    cherry_budget(model, u),
                                    cherry_budget(model, v),
                                    float(v / u),
                                )
                            )
                print(
                    group,
                    mode,
                    len(subset),
                    "joint probes",
                    len(probes),
                    sum(x for x, _ in probes),
                    sum(y for _, y in probes),
                    "fewer/more",
                    sum(y < x for x, y in probes),
                    sum(y > x for x, y in probes),
                )
                if seed_ns:
                    print(
                        "seed_us n,median,max,over_1ms",
                        len(seed_ns),
                        statistics.median(seed_ns) / 1000,
                        max(seed_ns) / 1000,
                        sum(t >= 1000000 for t in seed_ns),
                        "wins",
                        len(wins),
                        "h drops",
                        sum(v < u for _, u, v, _ in wins),
                        wins,
                    )
                else:
                    print("events", +totals, "cases", +hits)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "stage",
        choices=["small", "pairs", "summary", "replay", "diagnose", "explain", "full"],
        nargs="?",
        default="full",
    )
    parser.add_argument("--work", type=Path, default=Path("/tmp/wt-f1-proto"))
    args = parser.parse_args()
    groups, oracle, old = frozen()
    if args.stage in ("small", "full"):
        small(args.work)
    if args.stage in ("pairs", "full"):
        pairs(args.work, groups)
    if args.stage in ("summary", "replay", "full"):
        missing = summarize(args.work, groups, oracle, old)
        if args.stage != "summary":
            retry(args.work, groups, oracle, missing)
    if args.stage in ("diagnose", "full"):
        diagnose(args.work, groups)
    if args.stage in ("diagnose", "explain", "full"):
        explain(args.work, groups, oracle, old)


if __name__ == "__main__":
    main()
