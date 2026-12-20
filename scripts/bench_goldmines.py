"""Sequential 500 ms exact-auto pairs or small-graph differential checks.

Both commands create new JSONL files. Only on-time, validated optima count as
solves. Longer rechecks only audit frozen labels; they never change a pair.
"""

from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import random
import time
from collections import Counter, defaultdict
from contextlib import ExitStack, closing
from fractions import Fraction
from itertools import combinations
from pathlib import Path

from bench_exact_auto import (
    DEFAULT_BINARY,
    FROZEN_SUITES,
    ROOT,
    PersistentWorker,
    load_suite,
)
from eval_heuristics import CaseModel, verify_plan_and_cout
from validate_native import adjacency, connected

DATA = ROOT / "docs/tracks/data/vldb-ood"
OUTPUT = ROOT / "docs/tracks/data/vldb-goldmines"
CAP_MS = 500
AUDIT_MS = 15_000
ORACLE_MS = 5_000
SIZES = {
    "ood-nr-trees": 575,
    "ood-topologies": 369,
    "job-113": 113,
    "ceb-49": 49,
    "ood-sweeps": 300,
}
LABELS = {**SIZES, "ood-nr-trees": 555, "ood-topologies": 318}
BF = "bf-bitmap-desc-size"
ALGORITHMS = {
    "dpccp": "corrected-csg-cmp-dpccp",
    BF: "best-first-support-bitmap-desc-size",
}


def check_value(refs, name, value):
    known = refs.setdefault(name, value)
    if known != value:
        raise ValueError(f"{name}: exact C_out {value} differs from {known}")


def frozen(wings_only: bool):
    cases = [
        (suite, payload, c)
        for suite in SIZES
        for _, payload, c in load_suite(FROZEN_SUITES[suite])
    ]
    by_name = {c["name"]: c for _, _, c in cases}
    if len(by_name) != len(cases) or Counter(s for s, _, _ in cases) != SIZES:
        raise ValueError("unexpected suite sizes or duplicate case IDs")

    refs = {}
    for archive, suites in (
        ("ood-nr-trees", {"ood-nr-trees"}),
        ("ood-sweeps-topologies", {"ood-sweeps", "ood-topologies"}),
    ):
        with gzip.open(DATA / f"{archive}-500ms.raw.json.gz", "rt") as stream:
            raw = json.load(stream)
        if raw.keys() != suites:
            raise ValueError(f"unexpected suites in {archive}")
        for suite, runs in raw.items():
            names = {c["name"] for s, _, c in cases if s == suite}
            if runs.keys() != {"exact-auto", "bushy-ikkbz", "dpccp", "partition-tdsum"}:
                raise ValueError(f"unexpected algorithms for {suite}")
            for algorithm, rows in runs.items():
                if rows.keys() != names:
                    raise ValueError(f"incomplete archive: {suite}/{algorithm}")
                for name, row in rows.items():
                    c = by_name[name]
                    if (row["n"], row["m"]) != (c["n"], c["m"]):
                        raise ValueError(f"archive shape mismatch: {name}")
                    if row["optimal"]:
                        check_value(refs, name, Fraction(row["value"]))

    # The ablation reference covers all 162 tables, including the 41 CEB
    # cases without a fraction_oracle in the CEB validation manifest.
    job_names = {c["name"] for s, _, c in cases if s == "job-113"}
    ceb_names = {c["name"] for s, _, c in cases if s == "ceb-49"}
    with gzip.open(ROOT / "docs/tracks/ablation-reference.jsonl.gz", "rt") as stream:
        tables = [
            row
            for row in map(json.loads, stream)
            if row["workload"] in {"JOB-113", "CEB-49"}
        ]
    if Counter(row["case"] for row in tables) != Counter(job_names | ceb_names):
        raise ValueError("unexpected ablation reference IDs")
    for row in tables:
        name = row["case"]
        if row["status"] != "optimal" or not row["best_first_checked"]:
            raise ValueError(f"unverified ablation reference: {name}")
        check_value(refs, name, Fraction(row["value"]))
        check_value(refs, name, Fraction(row["opt_cost"]))
    job = json.loads((DATA / "width1-job113.json").read_text())["queries"]
    if Counter(row["query"] for row in job) != Counter(job_names):
        raise ValueError("unexpected JOB validation IDs")
    for row in job:
        check_value(refs, row["query"], Fraction(row["join_only"]["opt"]))
    with (ROOT / "benchmarks/ceb-pilot-49/validation.jsonl").open() as stream:
        ceb = list(map(json.loads, stream))
    if Counter(row["query_id"] for row in ceb) != Counter(ceb_names):
        raise ValueError("unexpected CEB validation IDs")
    for row in ceb:
        if "fraction_oracle" in row:
            value = row["fraction_oracle"]["optimal_root_inclusive_objective"]
            check_value(refs, row["query_id"], Fraction(value))

    covered = Counter(s for s, _, c in cases if c["name"] in refs)
    if covered != LABELS or len(refs) != sum(covered.values()):
        raise ValueError(f"unexpected frozen label coverage: {covered}")
    wings = [
        item
        for item in cases
        if item[0] == "ood-topologies" and item[2]["name"].startswith("ood-cwing-")
    ]
    if len(wings) != 45 or sum(c["name"] in refs for _, _, c in wings) != 15:
        raise ValueError("unexpected wing population or label coverage")
    return (wings if wings_only else cases), refs


def emit(stream, **record):
    print(json.dumps(record, separators=(",", ":")), file=stream, flush=True)


def evaluate(worker, payload, case, refs, *, allow_timeout=False):
    """Keep the raw row even when its witness, route or reported value fails."""
    result = {}
    started = time.perf_counter_ns()
    try:
        row = worker.run_case(payload)
        result["wall_ns"] = time.perf_counter_ns() - started
        result["raw"] = row
        algorithm = worker.algorithm
        if row["algorithm"] != ALGORITHMS.get(algorithm, algorithm):
            raise ValueError(f"wrong algorithm: {row['algorithm']}")
        if (row["case"], row["n"], row["m"]) != (case["name"], case["n"], case["m"]):
            raise ValueError("case ID or graph shape mismatch")
        if algorithm == "exact-auto" and not row["dispatch_engine"]:
            raise ValueError("missing exact-auto route")
        if allow_timeout and row["status"] == "timeout" and row["optimal"] is False:
            if row["plan"] is not None or row["value"] is not None:
                raise ValueError("timeout returned a witness")
            result["solved"] = False
            return result
        if algorithm == BF and row["support_state_backend"] != "dense":
            raise ValueError("dense best-first unexpectedly fell back")
        if (
            algorithm == "dpccp"
            and row["connected_support_count"] != case["connected_support_count"]
        ):
            raise ValueError("connected support count mismatch")
        if algorithm == "support-bnb":
            stats = row["stats"]
            if stats["probes"] and Fraction(stats["initial_incumbent"]) < Fraction(
                row["value"]
            ):
                raise ValueError("initial incumbent below optimum")
        # Recursive Fraction reconstruction checks disjointness, crossing edges,
        # full support, the root-inclusive sum and the shared optimum, in order.
        if row["status"] != "optimal" or not row["optimal"] or not row["plan_valid"]:
            raise ValueError(f"invalid solution: {row['status']}")
        cost = verify_plan_and_cout(CaseModel.from_case(case), row["plan"])
        if cost != Fraction(row["value"]):
            raise ValueError(f"witness costs {cost}, not {row['value']}")
        check_value(refs, case["name"], cost)
        result["fraction"] = str(cost)
        result["solved"] = row["complete_algorithm_ns"] <= worker.timeout_ms * 1_000_000
        if not allow_timeout and not result["solved"]:
            raise ValueError("over-budget verification")
    except (
        AssertionError,
        OSError,
        RuntimeError,
        KeyError,
        IndexError,
        TypeError,
        ValueError,
        ZeroDivisionError,
    ) as exc:
        result["error"] = f"{type(exc).__name__}: {exc}"
    return result


def workers(stack, specs, ms):
    return {
        key: stack.enter_context(closing(PersistentWorker(path, algorithm, ms, flags)))
        for key, (path, algorithm, flags) in specs.items()
    }


def paired(args, stream):
    cases, frozen_refs = frozen(args.wings_only)
    refs = frozen_refs.copy()
    specs = {
        arm: (getattr(args, arm), "exact-auto", []) for arm in ("baseline", "candidate")
    }
    counts = defaultdict(Counter)
    changes = {"gains": [], "losses": []}
    errors = {}
    missing = defaultdict(list)
    with ExitStack() as stack:
        pool = workers(stack, specs, CAP_MS)
        for index, (suite, payload, case) in enumerate(cases):
            name = case["name"]
            order = list(pool)
            if (index + args.reverse) % 2:
                order.reverse()
            runs = {
                arm: evaluate(pool[arm], payload, case, refs, allow_timeout=True)
                for arm in order
            }
            known = frozen_refs.get(name)
            emit(
                stream,
                kind="pair",
                suite=suite,
                case=name,
                order=order,
                frozen=str(known) if known is not None else None,
                runs=runs,
            )
            count = counts[suite]
            count["cases"] += 1
            count["frozen"] += known is not None
            for arm, result in runs.items():
                if "error" in result:
                    errors[f"{name}/{arm}"] = result["error"]
                else:
                    count[arm] += result["solved"]
                    if known is not None and "fraction" not in result:
                        missing[arm].append((payload, case))
            if any("error" in r for r in runs.values()):
                continue
            before, after = (runs[k]["solved"] for k in specs)
            if before != after:
                change = "gains" if after else "losses"
                changes[change].append(name)
                count[change] += 1

    # Never substitute these witnesses into the 500 ms counts.
    for arm, pending in missing.items():
        with closing(
            PersistentWorker(getattr(args, arm), "exact-auto", AUDIT_MS)
        ) as worker:
            for payload, case in pending:
                name = case["name"]
                result = evaluate(worker, payload, case, refs)
                emit(stream, kind="audit", arm=arm, case=name, result=result)
                if "error" in result:
                    errors[f"{name}/{arm}/audit"] = result["error"]
    return dict(
        suites=counts,
        **changes,
        audits={k: len(v) for k, v in missing.items()},
        errors=errors,
    )


def random_case(rng, family, i):
    cyclic = family == "cyclic"
    n = rng.randint(6, 10 if cyclic else 12)
    edges = [(0, 1), (1, 2), (2, 3)]
    if cyclic:
        # Alternate no wings, direct pendants and a guaranteed depth-two wing.
        shape = (i // 2) % 3
        core = n if not shape else rng.randint(4, n - 2)
        edges.extend((v - 1, v) for v in range(4, core))
        edges.append((0, core - 1))
        for e in combinations(range(core), 2):
            if e not in edges and e not in ((0, 2), (1, 3)) and rng.random() < 0.35:
                edges.append(e)
        if shape == 2:
            edges.extend([(rng.randrange(core), core), (core, core + 1)])
        for v in range(core + (2 if shape == 2 else 0), n):
            edges.append((rng.randrange(core), v))
    else:
        edges.extend((rng.randrange(v), v) for v in range(4, n))

    pool = ["1/7", "1/2", "1", "1", "3/2", "2", "7"]
    base = rng.choices(pool, k=n)
    sel = rng.choices(pool, k=len(edges))
    # For either floor, C(012) < C(12) < C(123); tie C(23) = C(12)
    # in a subset. Neither zeros nor extra chords can touch these triples.
    base[:4] = ["1", str(rng.randint(2, 7)), str(rng.randint(2, 7)), "1"]
    variant = (i // 2) % 5
    sel[:3] = ["1/4", "1", base[1] if variant == 0 else str(rng.randint(2, 7))]
    if variant == 1:
        base[-1] = "0"
    elif variant == 2:
        sel[-1] = "0"

    vertices = rng.sample(range(n), n)
    edges = [[vertices[u], vertices[v]] for u, v in edges]
    adj = adjacency(n, edges)
    if not connected((1 << n) - 1, adj) or (len(edges) >= n) != cyclic:
        raise ValueError(f"incorrect generator family: {family}/{i}")
    # Without the estimate the CLI silently falls back to a hashmap. DPccp
    # checks this independent enumeration against its connected subgraphs.
    supports = sum(connected(mask, adj) for mask in range(1, 1 << n))
    return {
        "name": f"{family}-{i}",
        "n": n,
        "m": len(edges),
        "edges": edges,
        "base_cards": [x for _, x in sorted(zip(vertices, base))],
        "edge_selectivities": sel,
        "card_floor": str(i % 2),
        "connected_support_count": supports,
    }


def differential(args, stream):
    rng = random.Random(args.seed)
    errors = {}
    coverage = defaultdict(Counter)
    specs = {
        "dpccp": (args.baseline, "dpccp", []),
        "exact-auto": (args.candidate, "exact-auto", []),
        BF: (args.candidate, BF, ["--support-state", "dense"]),
        "support-bnb": (args.candidate, "support-bnb", ["--instrument"]),
        "bushy-ikkbz": (
            args.candidate,
            "bushy-ikkbz",
            ["--instrument", "--local-shape-bound", "--max-probes", "1000000"],
        ),
        "cyclic-bnb": (
            args.candidate,
            "cyclic-bnb",
            ["--instrument", "--cyclic-wings"],
        ),
    }
    with ExitStack() as stack:
        pool = workers(stack, specs, ORACLE_MS)
        for family, direct in (("tree", "bushy-ikkbz"), ("cyclic", "cyclic-bnb")):
            count = coverage[family]
            for i in range(args.count):
                case = random_case(rng, family, i)
                payload = json.dumps({"cases": [case]}).encode()
                refs = {}
                runs = {}
                count["F=" + case["card_floor"]] += 1
                count["zeros"] += "0" in case["base_cards"] + case["edge_selectivities"]
                for key in ("dpccp", "exact-auto", BF, "support-bnb", direct):
                    result = runs[key] = evaluate(pool[key], payload, case, refs)
                    if "error" in result:
                        errors[f"{case['name']}/{key}"] = result["error"]
                        continue
                    row = result["raw"]
                    count[key] += 1
                    if key == "exact-auto":
                        count[row["dispatch_engine"]] += 1
                    elif key == "support-bnb" and row["stats"]["probes"]:
                        count["cases_with_finite_cap_probes"] += 1
                emit(stream, kind="oracle", case=case["name"], input=case, runs=runs)
            if not count["cases_with_finite_cap_probes"]:
                errors[family] = "no support-bnb probes exercised"
    return {"coverage": coverage, "errors": errors}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    commands = cli.add_subparsers(dest="command", required=True)
    pair = commands.add_parser(
        "paired", help="alternate baseline and candidate per case"
    )
    pair.add_argument(
        "--wings-only", action="store_true", help="only the 45 cyclic wings"
    )
    pair.add_argument("--reverse", action="store_true", help="start with the candidate")
    diff = commands.add_parser(
        "differential", help="verify random trees and cyclic graphs"
    )
    diff.add_argument("--seed", type=int, default=20261213)
    diff.add_argument(
        "--count", type=int, default=1000, help="cases per family, minimum 1000"
    )
    for parser in (pair, diff):
        parser.add_argument(
            "--baseline", type=Path, default=Path("/tmp/baseline-exactjoin")
        )
        parser.add_argument("--candidate", type=Path, default=DEFAULT_BINARY)
        parser.add_argument(
            "--output", type=Path, help="new JSONL file; never overwritten"
        )
    args = cli.parse_args()
    if args.command == "differential" and args.count < 1000:
        cli.error("--count must be at least 1000 per family")
    name = "wings" if args.command == "paired" and args.wings_only else args.command
    suffix = ".jsonl.gz" if args.command == "differential" else ".jsonl"
    output = args.output or OUTPUT / f"{name}{suffix}"
    binaries = {}
    for arm in ("baseline", "candidate"):
        binary = getattr(args, arm).resolve(strict=True)
        setattr(args, arm, binary)
        binaries[arm] = {
            "path": str(binary),
            "sha256": hashlib.sha256(binary.read_bytes()).hexdigest(),
        }
    output.parent.mkdir(parents=True, exist_ok=True)
    open_log = gzip.open if output.suffix == ".gz" else open
    with open_log(output, "xt", encoding="utf-8") as stream:
        options = {k: v for k, v in vars(args).items() if not isinstance(v, Path)}
        emit(
            stream,
            kind="meta",
            binaries=binaries,
            options=options,
            cap_ms=CAP_MS,
            audit_ms=AUDIT_MS,
            oracle_ms=ORACLE_MS,
        )
        run = paired if args.command == "paired" else differential
        summary = run(args, stream)
        emit(stream, kind="summary", **summary)
    print(json.dumps({"output": str(output), **summary}, indent=2))
    return int(bool(summary["errors"] or summary.get("losses")))


if __name__ == "__main__":
    raise SystemExit(main())
