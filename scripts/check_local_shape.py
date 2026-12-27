"""Validate local-shape ledgers and print matched comparisons without running a solver."""

from __future__ import annotations

import argparse
import gzip
import json
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from pathlib import Path
from statistics import median

from bench_local_shape import LIVE_RSS_LIMIT, PEAK_RSS_LIMIT, TIMEOUT_MS, VARIANTS, workload
from cyclic_audit import score_plan
from strong_tree import HARD, ROOT

ARCHIVE = ROOT / "docs/tracks/ablation-reference.jsonl.gz"
STATUSES = ("optimal", "timeout", "probe-limit")
MS = 1_000_000


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ledgers", type=Path, nargs="+", help="JSONL or JSONL.gz, one per shard or comparison")
    parser.add_argument("--require-complete", action="store_true", help="reject missing pairs in each comparison")
    args = parser.parse_args(argv)
    try:
        comparisons = read_ledgers(args.ledgers)
        if args.require_complete:
            for key, pairs in comparisons.items():
                if len(pairs) != len(cohort(key[0])):
                    raise ValueError(f"{key}: incomplete cohort ({len(pairs)}/{len(cohort(key[0]))})")
    except (OSError, ValueError) as exc:
        parser.exit(1, f"{exc}\n")
    for (suite, baseline, candidate), pairs in sorted(comparisons.items()):
        rows = [pairs[i] for i in sorted(pairs)]
        show_comparison(suite, baseline, candidate, rows)


def read_ledgers(paths):
    archive = {row["case"]: row for _, row in json_lines(ARCHIVE) if row["status"] == "optimal"}
    verified = {}
    optima = {}
    comparisons = defaultdict(dict)
    for path in paths:
        for line, row in json_lines(path):
            try:
                case, runs = validate_pair(row)
                key = (row["suite"], *((r["variant"], r["argv"][0]) for r in runs))
                index = row["pair_index"]
                if index in comparisons[key]:
                    raise ValueError(f"duplicate pair index {index} for {key}; report reruns separately")
                name = case["name"]
                checks = 0
                for run in runs:
                    if run["status"] != "optimal":
                        continue
                    value = Fraction(run["value"])
                    if optima.setdefault(name, value) != value:
                        raise ValueError(f"{name}: contradictory optimal costs")
                    if name in archive:
                        if name not in verified:
                            verified[name] = replay_reference(case, archive[name])
                        if value != verified[name]:
                            raise ValueError(f"{name}: reported optimal cost differs from archived witness")
                        checks += 1
                comparisons[key][index] = (row, runs, checks)
            except (KeyError, TypeError, ValueError, ZeroDivisionError) as exc:
                raise ValueError(f"{path}:{line}: {exc}") from exc
    if not comparisons:
        raise ValueError("no pair rows in input ledgers")
    return comparisons


def json_lines(path):
    opener = gzip.open if path.suffix == ".gz" else open
    with opener(path, "rt", encoding="utf-8") as handle:
        for line, text in enumerate(handle, 1):
            try:
                yield line, json.loads(text)
            except json.JSONDecodeError as exc:
                raise ValueError(f"{path}:{line}: {exc.msg}") from exc


@cache
def cohort(suite):
    return tuple(workload(suite))


def validate_pair(row):
    if "error" in row:
        raise ValueError(f"failed pair: {row['error']}")
    index = row["pair_index"]
    cases = cohort(row["suite"])
    if type(index) is not int or not 0 <= index < len(cases):
        raise ValueError(f"invalid pair index {index!r} in suite {row['suite']!r}")
    group, case, cap = cases[index]
    if (row["group"], row["case"], row["n"]) != (group, case["name"], case["n"]):
        raise ValueError(f"pair {index} does not match frozen workload")
    if (row["timeout_ms"], row["max_probes"]) != (TIMEOUT_MS, cap):
        raise ValueError(f"pair {index} does not match frozen run budgets")
    expected_order = ["candidate", "baseline"] if index % 2 else ["baseline", "candidate"]
    runs = row["runs"]
    if [r["arm"] for r in runs] != expected_order:
        raise ValueError(f"pair {index} has incomplete, duplicate, or misordered arms")
    for run in runs:
        validate_run(run, cap)
    return case, tuple(reversed(runs)) if index % 2 else tuple(runs)


def validate_run(run, cap):
    argv = run["argv"]
    flags = VARIANTS.get(run["variant"])
    if flags is None:
        raise ValueError(f"invalid variant name: {run['variant']!r}")
    expected = ["--input", "-", "--algorithm", "bushy-ikkbz", "--instrument",
                "--timeout-ms", str(TIMEOUT_MS), "--bnb-features", *flags]
    if cap is not None:
        expected.extend(("--max-probes", str(cap)))
    if argv[1:] != expected or not isinstance(argv[0], str) or not argv[0]:
        raise ValueError(f"{run['arm']}: argv disagrees with variant or budgets")
    status, value = run["status"], run["value"]
    if status not in STATUSES or run["returncode"] != 0:
        raise ValueError(f"{run['arm']}: failed observation ({status}, exit {run['returncode']})")
    wall, peak, sampled, probes = (run[k] for k in ("wall_ns", "peak_rss_bytes", "sampled_rss_bytes", "probes"))
    if not all(type(x) is int and x >= 0 for x in (wall, peak, sampled, probes)) or wall == 0:
        raise ValueError("invalid wall time, RSS, or probe count")
    if not 0 < peak < PEAK_RSS_LIMIT or sampled >= LIVE_RSS_LIMIT:
        raise ValueError(f"RSS limit violated (peak={peak}, sampled={sampled})")
    if run["stats"]["probes"] != probes or (cap is not None and probes > cap):
        raise ValueError("probe count disagrees with stats or exceeds cap")
    if status == "probe-limit" and probes != cap:
        raise ValueError("probe-limit without reaching the cap")
    algo = run["algorithm_ns"]
    if status == "optimal":
        if not isinstance(value, str) or Fraction(value) < 0 or type(algo) is not int or not 0 <= algo <= wall:
            raise ValueError("invalid optimal cost or complete algorithm time")
    elif value is not None or algo is not None:
        raise ValueError("interruption has a completed cost or time")


def replay_reference(case, reference):
    value = Fraction(reference["value"])
    if reference["n"] != case["n"] or score_plan(case, reference["plan"]) != value:
        raise ValueError(f"{case['name']}: archived plan fails exact cost replay")
    return value


def show_comparison(suite, baseline, candidate, rows):
    checks = sum(count for _, _, count in rows)
    optimal = sum(r["status"] == "optimal" for _, runs, _ in rows for r in runs)
    print(f"\n## {suite}: {baseline[0]} vs {candidate[0]} ({len(rows)}/{len(cohort(suite))} pairs)\n")
    print(f"Baseline: `{baseline[1]}`; candidate: `{candidate[1]}`. All paired columns: baseline / candidate.")
    print(f"Archived exact witness agrees with {checks}/{optimal} optimal observations "
          f"({optimal - checks} lack an archived optimum).\n")
    groups = defaultdict(list)
    for item in rows:
        groups[item[0]["group"]].append(item[1])
    groups = {"Total": [runs for _, runs, _ in rows], **groups}
    columns = ("Group", "Pairs", "Optimal", "Timeout", "Probe limit", "Only solved", "Matched", "Matched probes", "Peak RSS B")
    table_header(columns)
    for group, pairs in groups.items():
        counts = tuple(Counter(r["status"] for r in arm) for arm in zip(*pairs))
        matched = solved_pairs(pairs)
        table_row(group, len(pairs), *(dual(c[s] for c in counts) for s in STATUSES),
                  dual(c["optimal"] - len(matched) for c in counts), len(matched),
                  dual(sum(r["probes"] for r in arm) for arm in zip(*matched)) if matched else "—",
                  dual(max(r["peak_rss_bytes"] for r in arm) for arm in zip(*pairs)))
    print("\nTimes in ms on jointly optimal pairs only; speed is the median of per-pair B/C ratios.\n")
    table_header(("Group", "Algorithm sum", "Algorithm median", "Algorithm speed", "Wall sum", "Wall median", "Wall speed"))
    for group, pairs in groups.items():
        matched = solved_pairs(pairs)
        table_row(group, *times(matched, "algorithm_ns"), *times(matched, "wall_ns"))

    hard = [(row, runs) for row, runs, _ in rows if row["case"] in HARD]
    if hard:
        print("\nPreselected hard rows (including interrupted work):\n")
        table_header(("Index", "Case", "Status", "Probes", "Algorithm ms", "Wall ms", "Peak RSS B",
                      "Expanded", "H charts", "H build ms", "H prunes", "Triple excluded", "G searches", "G complete"))
        for row, runs in hard:
            scalars = ("status", "probes", "algorithm_ns", "wall_ns", "peak_rss_bytes")
            counters = ("expanded_supports", "local_shape_charts", "local_shape_build_ns",
                        "local_shape_prunes", "triple_shape_exclusions", "h2_searches", "h2_complete")
            table_row(row["pair_index"], row["case"],
                      *(dual(ms(r[k]) if k.endswith("_ns") else r[k] for r in runs) for k in scalars),
                      *(dual(ms(r["stats"].get(k)) if k.endswith("_ns") else r["stats"].get(k) for r in runs)
                        for k in counters))


def solved_pairs(pairs):
    return [pair for pair in pairs if all(r["status"] == "optimal" for r in pair)]


def times(pairs, field):
    if not pairs:
        return "—", "—", "—"
    values = [(a[field], b[field]) for a, b in pairs]
    columns = tuple(zip(*values))
    ratios = [a / b for a, b in values if b > 0]
    speed = "—" if not ratios else f"{median(ratios):.3f}×"
    return dual(ms(sum(col)) for col in columns), dual(ms(median(col)) for col in columns), speed


def ms(ns):
    return None if ns is None else f"{ns / MS:.3f}"


def dual(values):
    return " / ".join("—" if v is None else str(v) for v in values)


def table_header(columns):
    table_row(*columns)
    table_row(*("---" for _ in columns))


def table_row(*values):
    print("| " + " | ".join(map(str, values)) + " |")


if __name__ == "__main__":
    main()
