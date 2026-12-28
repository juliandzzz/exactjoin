"""Measure validated seeds, join exact bushy results, and summarize exact gaps."""

from __future__ import annotations

import argparse
import gzip
import io
import json
import math
import subprocess
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
from functools import cache
from pathlib import Path

from bench_suite_io import SUITE_ROOT, parse_number, read_suite, subset_cardinality

ALGORITHMS = (
    "goo",
    "ikkbz",
    "ikkbz_six",
    "linearized_dp",
    "sampled_linearized_dp",
    "all_root_interval_dp",
    "cut_linearized_dp",
    "linearized_dp_1cut",
    "sampled_linearized_dp_1cut",
    "seed_portfolio",
    "table_left_deep_dp",
    "table_interval_dp",
)
COUNTS = {
    "NR20": 100,
    "NR30": 100,
    "NR40": 100,
    "NR50": 100,
    "NR60": 100,
    "QG-snowflake": 32,
    "SQLite64": 12,
    "JOB113": 113,
    "CEB49": 49,
}
SOURCES = {
    "NR": "neumann-radke-trees/nr-trees-n20-60.jsonl.gz",
    "QG-snowflake": "qgrael-stress/stress-suite.jsonl.gz",
    "SQLite64": "sqlite-select5/select5-trees.jsonl.gz",
    "JOB113": "job-113/native-inputs.jsonl.gz",
    "CEB49": "ceb-pilot-49/inputs/native-inputs.jsonl.gz",
}


def workload_cases():
    census = Counter()
    for suite, source in SOURCES.items():
        for case in read_suite(SUITE_ROOT / source):
            if suite == "QG-snowflake" and not case["name"].startswith("qg-snowflake-"):
                continue
            if suite == "SQLite64" and case["n"] != 64:
                continue
            group = f"NR{case['n']}" if suite == "NR" else suite
            census[group] += 1
            yield group, case
    if census != COUNTS:
        raise ValueError(f"frozen benchmark census changed: {census}")


def measure(binary: Path, output: Path) -> None:
    with (
        output.open("w", encoding="utf-8") as handle,
        subprocess.Popen(
            [binary.resolve()],
            stdin=subprocess.PIPE,
            stdout=handle,
            text=True,
            encoding="utf-8",
        ) as process,
    ):
        assert process.stdin is not None
        with process.stdin as stdin:
            for _, case in workload_cases():
                print(json.dumps({"cases": [case]}, separators=(",", ":")), file=stdin)
        if status := process.wait():
            raise subprocess.CalledProcessError(status, process.args)


def load_rows(path: Path) -> dict:
    opener = gzip.open if path.suffix == ".gz" else Path.open
    with opener(path, "rt", encoding="utf-8") as handle:
        rows = {}
        for line in handle:
            row = json.loads(line)
            case = row["case"]
            if case in rows:
                raise ValueError(f"duplicate case {case} in {path}")
            rows[case] = row
    return rows


def select_exact(case: dict, exact_sources: list[dict]) -> dict:
    candidates = [data[case["name"]] for data in exact_sources if case["name"] in data]
    for row in candidates:
        if row["n"] != case["n"]:
            raise ValueError(f"exact row cardinality mismatch for {case['name']}")
    solved = [row for row in candidates if row["status"] == "optimal"]
    if solved:
        values = {parse_number(row["value"]) for row in solved}
        if len(values) != 1:
            raise ValueError(f"conflicting exact costs for {case['name']}: {values}")
        winner = solved[0]
        if winner["plan"] is None:
            raise ValueError(f"missing optimal plan for {case['name']}")
    elif candidates:
        winner = candidates[-1]
        if winner["status"] not in {
            "timeout",
            "probe-limit",
            "probe_limit",
            "probe_budget",
            "capped",
            "uncertified",
        }:
            raise ValueError(
                f"unknown exact status {winner['status']!r} for {case['name']}"
            )
    else:
        return {"status": "not_run", "value": None, "plan": None, "probes": None}
    result = {key: winner[key] for key in ("status", "value", "plan", "probes")}
    result.update(
        {key: winner[key] for key in ("mask", "best_first_checked") if key in winner}
    )
    return result


def merge(seeds_path: Path, exact_paths: list[Path], output: Path) -> None:
    seeds = load_rows(seeds_path)
    exact = [load_rows(path) for path in exact_paths]
    with (
        output.open("wb") as raw,
        gzip.GzipFile(fileobj=raw, filename="", mode="wb", mtime=0) as compressed,
        io.TextIOWrapper(compressed, encoding="utf-8") as lines,
    ):
        for suite, case in workload_cases():
            row = seeds.pop(case["name"])
            row["suite"] = suite
            row["opt"] = select_exact(case, exact)
            finish_row(row, case)
            print(json.dumps(row, sort_keys=True, separators=(",", ":")), file=lines)
        if seeds:
            raise ValueError(f"unexpected seed rows: {sorted(seeds)}")


def finish_row(row: dict, case: dict) -> None:
    production_fields = ["goo"]
    if row["max_degree"] > 2 and row["n"] >= 8:
        production_fields.append("sampled_linearized_dp")
        if row["n"] >= 16:
            production_fields.append("cut_linearized_dp")
    values = {
        label: parse_number(row[label]["value"])
        for label in ALGORITHMS
        if label in row and row[label]["status"] == "evaluated"
    }
    portfolios = {
        "linearized_dp_1cut": ("linearized_dp", "cut_linearized_dp"),
        "sampled_linearized_dp_1cut": ("sampled_linearized_dp", "cut_linearized_dp"),
        "seed_portfolio": production_fields,
    }
    for label, components in portfolios.items():
        eligible = [component for component in components if component in values]
        if not eligible:
            row[label] = row[components[0]].copy()
            continue
        winner = min(eligible, key=values.__getitem__)
        row[label] = {**row[winner], "winner": winner}
        values[label] = values[winner]
    for better, worse in (
        ("ikkbz", "ikkbz_six"),
        ("linearized_dp", "ikkbz"),
        ("sampled_linearized_dp", "ikkbz_six"),
        ("all_root_interval_dp", "linearized_dp"),
        ("all_root_interval_dp", "sampled_linearized_dp"),
        ("table_interval_dp", "table_left_deep_dp"),
    ):
        if better in values and worse in values and values[better] > values[worse]:
            raise ValueError(f"{row['case']}: {better} exceeds {worse}")
    if row["opt"]["status"] != "optimal":
        return
    opt = parse_number(row["opt"]["value"])
    improving = sorted((value, seed) for seed, value in values.items() if value < opt)
    if improving:
        value, seed = improving[0]
        row["opt"] = {**row["opt"], "status": "reference_contradicted"}
        row["contradiction"] = witness(row, case, seed)
        row["contradiction"]["candidate_over_claim"] = ratio_text(value / opt)
        return
    for seed, value in values.items():
        ratio = value / opt if opt else (math.inf if value else Fraction(1))
        row[seed]["ratio"] = ratio_text(ratio)


def summarize(rows: dict) -> dict:
    result = {}
    for suite in COUNTS:
        group = [row for row in rows.values() if row["suite"] == suite]
        stats = {
            "cases": len(group),
            "opt_statuses": dict(Counter(r["opt"]["status"] for r in group)),
            "unpaired": {
                r["case"]: r["opt"]["status"]
                for r in group
                if r["opt"]["status"] != "optimal"
            },
            "algorithms": {},
        }
        for algorithm in ALGORITHMS:
            seeds = [r[algorithm] for r in group]
            pairs = sorted(
                (ratio_value(r[algorithm]["ratio"]), r["case"])
                for r in group
                if "ratio" in r[algorithm]
            )
            alg = {
                "evaluated": sum(s["status"] == "evaluated" for s in seeds),
                "compared": len(pairs),
                "inapplicable": dict(
                    Counter(s["reason"] for s in seeds if s["status"] == "inapplicable")
                ),
            }
            if pairs:
                ratios = [ratio for ratio, _ in pairs]
                n = len(ratios)
                median = (ratios[(n - 1) // 2] + ratios[n // 2]) / 2
                alg.update(
                    {
                        "exact": ratios.count(1),
                        "median": ratio_text(median),
                        "p95": ratio_text(ratios[(95 * n + 99) // 100 - 1]),
                        "p90": ratio_text(ratios[(90 * n + 99) // 100 - 1]),
                        "geomean": geometric_mean(ratios),
                        "max": ratio_text(ratios[-1]),
                        "max_cases": [
                            name for ratio, name in pairs if ratio == ratios[-1]
                        ],
                        "gt_1_10": sum(r > Fraction(11, 10) for r in ratios),
                        "gt_2": sum(r > 2 for r in ratios),
                        "gt_10": sum(r > 10 for r in ratios),
                    }
                )
            stats["algorithms"][algorithm] = alg
        result[suite] = stats
    return result


def geometric_mean(ratios: list[Fraction | float]) -> str:
    if ratios[-1] == math.inf:
        return "inf"
    with localcontext() as ctx:
        ctx.prec = 40
        logs = ((Decimal(q.numerator) / Decimal(q.denominator)).ln() for q in ratios)
        return str((sum(logs, Decimal(0)) / len(ratios)).exp())


def ratio_text(ratio: Fraction | float) -> str:
    return "inf" if ratio == math.inf else str(ratio)


def ratio_value(text: str) -> Fraction | float:
    return math.inf if text == "inf" else Fraction(text)


def cross_check(rows: dict, baseline: dict, field: str) -> dict:
    paired = Counter()
    mismatches = {}
    opt_mismatches = []
    for case, target in baseline.items():
        if case not in rows:
            continue
        row = rows[case]
        if field == "seed_portfolio" and row["max_degree"] == row["n"] - 1:
            paired["star_excluded"] += 1
            continue
        if target["initial_incumbent"] is None:
            paired["missing_incumbent"] += 1
            continue
        paired["compared"] += 1
        value, production = map(
            parse_number, (row[field]["value"], target["initial_incumbent"])
        )
        if value == production:
            paired["incumbent_equal"] += 1
        else:
            paired["production_cheaper" if production < value else "audit_cheaper"] += 1
            mismatches[case] = production
        if row["opt"]["status"] == target["status"] == "optimal":
            paired["opt_compared"] += 1
            if parse_number(row["opt"]["value"]) != parse_number(target["opt_cost"]):
                opt_mismatches.append(case)
    recovered = []
    if field == "seed_portfolio" and mismatches:
        for _, case in workload_cases():
            name = case["name"]
            if (
                name in mismatches
                and replay_seed_merge(rows[name], case) == mismatches[name]
            ):
                recovered.append(name)
    return {
        **paired,
        "incumbent_mismatches": sorted(mismatches),
        "recovered_by_subtree_reuse": sorted(recovered),
        "opt_mismatches": sorted(opt_mismatches),
    }


def replay_seed_merge(row: dict, case: dict) -> Fraction:
    cost = cardinality_model(case)
    incumbent = {}

    def record(plan: int | list) -> int:
        if isinstance(plan, int):
            support = 1 << plan
            incumbent[support] = Fraction()
            return support
        left, right = map(record, plan)
        support = left | right
        value = cost(support) + incumbent[left] + incumbent[right]
        incumbent[support] = min(value, incumbent.get(support, value))
        return support

    root = record(row["goo"]["plan"])
    if row["max_degree"] > 2 and row["n"] >= 8:
        choices = ["sampled_linearized_dp"]
        if row["n"] >= 16:
            choices.append("cut_linearized_dp")
        plans = [row[label] for label in choices if row[label]["status"] == "evaluated"]
        if plans:
            chosen = min(plans, key=lambda p: parse_number(p["value"]))
            record(chosen["plan"])
    return incumbent[root]


def cardinality_model(case: dict):
    if "cards" in case:
        return lambda mask: parse_number(case["cards"][str(mask)])
    bases = [parse_number(x) for x in case["base_cards"]]
    selectivities = [parse_number(x) for x in case["edge_selectivities"]]
    floor = parse_number(case["card_floor"]) if "card_floor" in case else None

    @cache
    def cost(mask: int) -> Fraction:
        members = [v for v in range(case["n"]) if mask & (1 << v)]
        return subset_cardinality(
            case["n"], case["edges"], bases, selectivities, members, floor
        )

    return cost


def plan_supports(plan: int | list, case: dict) -> set[int]:
    masks = set()
    n = case["n"]
    edges = [(1 << u, 1 << v) for u, v in case["edges"]]

    def visit(node: int | list) -> int:
        if isinstance(node, int):
            if not 0 <= node < n:
                raise ValueError(f"{case['name']}: invalid plan vertex {node}")
            return 1 << node
        left, right = map(visit, node)
        if left & right:
            raise ValueError(f"{case['name']}: plan contains repeated vertices")
        if not any(
            (left & u and right & v) or (left & v and right & u) for u, v in edges
        ):
            raise ValueError(f"{case['name']}: plan contains a Cartesian product")
        union = left | right
        masks.add(union)
        return union

    if visit(plan) != (1 << n) - 1:
        raise ValueError(f"{case['name']}: plan vertex set differs from input")
    return masks


def verify(rows: dict) -> dict:
    checked = Counter()
    for suite, case in workload_cases():
        row = rows[case["name"]]
        if row["suite"] != suite or (row["n"], row["m"]) != (case["n"], case["m"]):
            raise ValueError(
                f"{case['name']}: seed ledger does not match frozen benchmark"
            )
        cost = cardinality_model(case)
        for algorithm in (*ALGORITHMS, "opt"):
            entry = row[algorithm]
            if entry["status"] not in {"evaluated", "optimal"}:
                continue
            masks = plan_supports(entry["plan"], case)
            independent_cost = sum(map(cost, masks), Fraction())
            if independent_cost != parse_number(entry["value"]):
                raise ValueError(
                    f"{case['name']}: independent {algorithm} scoring disagrees"
                )
            checked[algorithm] += 1
    return dict(checked)


def witness(row: dict, case: dict, seed: str) -> dict:
    cost = cardinality_model(case)

    def shape(plan: list, masks: set[int]) -> dict:
        left, right = plan
        return {
            "root_split": sorted([leaf_count(left), leaf_count(right)]),
            "cherries": sum(bin(mask).count("1") == 2 for mask in masks),
        }

    def largest(masks: set[int]) -> list[dict]:
        ranked = sorted(((cost(mask), mask) for mask in masks), reverse=True)[:3]
        return [
            {"mask": hex(mask), "size": bin(mask).count("1"), "card": str(value)}
            for value, mask in ranked
        ]

    seed_plan, opt_plan = (row[algo]["plan"] for algo in (seed, "opt"))
    seed_masks = plan_supports(seed_plan, case)
    opt_masks = plan_supports(opt_plan, case)
    seed_cost = sum(map(cost, seed_masks), Fraction())
    reference_cost = sum(map(cost, opt_masks), Fraction())
    if (seed_cost, reference_cost) != (
        parse_number(row[seed]["value"]),
        parse_number(row["opt"]["value"]),
    ):
        raise ValueError(
            f"{row['case']}: independent plan scoring disagrees with reported costs"
        )
    seed_only, opt_only = seed_masks - opt_masks, opt_masks - seed_masks
    excess = seed_cost - reference_cost
    order = list(plan_order(seed_plan))
    noncontiguous = []
    for mask in opt_only:
        positions = [pos for pos, v in enumerate(order) if mask & (1 << v)]
        if positions[-1] - positions[0] + 1 > len(positions):
            noncontiguous.append((positions, mask))
    broken_interval = min(noncontiguous, key=lambda x: (len(x[0]), x[0]), default=None)
    return {
        "case": row["case"],
        "n": row["n"],
        "m": row["m"],
        "graph_leaves": row["leaves"],
        "max_degree": row["max_degree"],
        "seed": seed,
        "ratio": row[seed].get("ratio"),
        "seed_value": row[seed]["value"],
        "opt_value": row["opt"]["value"],
        "root_cardinality": row["root_cardinality"],
        "excess": str(excess),
        "seed_shape": shape(seed_plan, seed_masks),
        "opt_shape": shape(opt_plan, opt_masks),
        "seed_only_top": largest(seed_only),
        "opt_only_top": largest(opt_only),
        "seed_leaf_order": order,
        "opt_noncontiguous_mask": hex(broken_interval[1]) if broken_interval else None,
        "opt_noncontiguous_positions": broken_interval[0] if broken_interval else None,
    }


def plan_order(plan: int | list):
    if isinstance(plan, int):
        yield plan
    else:
        yield from plan_order(plan[0])
        yield from plan_order(plan[1])


def leaf_count(plan: int | list) -> int:
    return 1 if isinstance(plan, int) else leaf_count(plan[0]) + leaf_count(plan[1])


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    p = commands.add_parser("measure")
    p.add_argument("binary", type=Path)
    p.add_argument("output", type=Path)
    p = commands.add_parser("merge")
    p.add_argument("seeds", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("exact", nargs="+", type=Path)
    p = commands.add_parser("summary")
    p.add_argument("data", type=Path)
    p.add_argument("output", type=Path)
    p = commands.add_parser("witness")
    p.add_argument("data", type=Path)
    p.add_argument("case")
    p.add_argument("seed", choices=ALGORITHMS)
    p = commands.add_parser("cross-check")
    p.add_argument("data", type=Path)
    p.add_argument("grid", type=Path)
    p.add_argument("field", choices=("goo", "seed_portfolio"))
    p = commands.add_parser("verify")
    p.add_argument("data", type=Path)
    args = parser.parse_args()
    if args.command == "measure":
        measure(args.binary, args.output)
    elif args.command == "merge":
        merge(args.seeds, args.exact, args.output)
    elif args.command == "summary":
        with args.output.open("w", encoding="utf-8") as out:
            json.dump(summarize(load_rows(args.data)), out, indent=2)
            out.write("\n")
    elif args.command == "verify":
        print(json.dumps(verify(load_rows(args.data)), indent=2))
    elif args.command == "cross-check":
        check = cross_check(load_rows(args.data), load_rows(args.grid), args.field)
        print(json.dumps(check, indent=2))
    else:
        row = load_rows(args.data)[args.case]
        case = next(c for _, c in workload_cases() if c["name"] == args.case)
        print(json.dumps(witness(row, case, args.seed), indent=2))


if __name__ == "__main__":
    main()
