#!/usr/bin/env python3
"""Run one serial P1 arm on the 1,062 frozen NR/JOB/CEB cases.

Run only in an exclusive benchmark slot on a quiescent host. Minimal and
instrumented runs are separate. The 500 ms gate uses solver algorithm time,
excluding process startup, teardown, and witness checking. The outer wall
watchdog and sampled RSS guard also cover those phases. Use `compare` to
replay the witnesses and check exact equality on jointly solved cases.
"""

import argparse
import ctypes
import ctypes.util
import fcntl
import gzip
import hashlib
import json
import os
import platform
import signal
import sys
import tempfile
import time
from collections import Counter
from fractions import Fraction
from pathlib import Path
from statistics import median

from bench_suite_io import parse_number, read_suite, subset_cardinality, validate_case


ROOT = Path(__file__).resolve().parent.parent
BENCHMARKS = ROOT / "benchmarks"
LOCK_PATH = ROOT / "solver/target/p1-quotient-benchmark.lock"
ALGORITHM = "bushy-ikkbz"
TIMEOUT_MS = 500
WALL_LIMIT_NS = 2_000_000_000
LIVE_RSS_BYTES = 90_000_000
PEAK_RSS_BYTES = 100_000_000
POLL_SECONDS = 0.001
FORMAT_VERSION = 1
# The tracked NR archives differ from the hashes in their upstream manifest.
SOURCES = (
    ("neumann-radke-trees/nr-trees-n20-60.jsonl.gz",
     "60b1b13d232272b0c3b97116dacecaa26804db79b08713670af1fbf1790e39b6", None),
    ("neumann-radke-trees/nr-trees-n70-100.jsonl.gz",
     "934c1909733ef2d1699f2bc02f5cf990e0cae68f4d19aac8603bf93f7bbaca03", None),
    ("job-113/native-inputs.jsonl.gz",
     "8258375bc55fa44364ba7d6233d8096b6876a41b23d238ac48920eb5129cb42f", "JOB"),
    ("ceb-pilot-49/inputs/native-inputs.jsonl.gz",
     "b85a200d43e6074d7a56b9c796bcf5310020c6411f7362b5181ee7cf423159bb", "CEB"),
)
COHORTS = {**{f"NR{n}": 100 for n in range(20, 101, 10)}, "JOB": 113, "CEB": 49}
PROTOCOL = {
    "timeout_ms": TIMEOUT_MS, "wall_watchdog_ns": WALL_LIMIT_NS,
    "sample_rss_trigger_bytes": LIVE_RSS_BYTES, "peak_rss_cap_bytes": PEAK_RSS_BYTES,
    "poll_interval_ns": int(POLL_SECONDS * 1_000_000_000),
}
GUARD_STATUSES = frozenset({"rss-limit", "rss-overshoot", "wall-limit"})


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("preflight", help="verify the frozen inputs without launching a solver")
    run = commands.add_parser("run", help="run one arm and write a fresh gzip JSONL ledger")
    run.add_argument("--arm", choices=("baseline", "candidate"), required=True)
    run.add_argument("--binary", type=Path, required=True)
    run.add_argument("--output", type=Path, required=True)
    run.add_argument("--instrument", action="store_true", help="separate work-counter pass")
    run.add_argument("--reverse", action="store_true", help="traverse the same cases in reverse order")
    report = commands.add_parser("report", help="replay and summarize one complete ledger")
    report.add_argument("--arm", choices=("baseline", "candidate"), required=True)
    report.add_argument("ledger", type=Path)
    compare = commands.add_parser("compare", help="validate complete paired ledgers and summarize")
    compare.add_argument("baseline", type=Path)
    compare.add_argument("candidate", type=Path)
    audit = commands.add_parser("audit", help="compare one ledger to independently replayed reference witnesses")
    audit.add_argument("--arm", choices=("baseline", "candidate"), required=True)
    audit.add_argument("--reference", required=True, type=Path, help="external certificate-ledger.json")
    audit.add_argument("ledger", type=Path)
    args = parser.parse_args()
    workload = frozen_workload()
    if args.command == "run":
        run_arm(args, workload)
    elif args.command == "compare":
        compare_arms(args.baseline, args.candidate, workload)
    elif args.command == "report":
        report_ledger(args.ledger, args.arm, workload)
    elif args.command == "audit":
        audit_reference(args.ledger, args.arm, args.reference, workload)
    else:
        print(json.dumps({"cases": len(workload), "cohorts": COHORTS, "sources": source_hashes()}))


def frozen_workload() -> dict[tuple[str, str], dict]:
    workload = {}
    for relpath, expected, group in SOURCES:
        path = BENCHMARKS / relpath
        if sha256(path) != expected:
            raise ValueError(f"frozen benchmark digest differs: {path}")
        for case in read_suite(path):
            validate_case(case, max_n=128)
            key = (group or f"NR{case['n']}", case["name"])
            if key in workload:
                raise ValueError(f"duplicate frozen case: {key}")
            workload[key] = case
    if Counter(group for group, _ in workload) != COHORTS:
        raise ValueError("frozen cohort populations differ from the 1,062-case protocol")
    return workload


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        while block := handle.read(1 << 20):
            digest.update(block)
    return digest.hexdigest()


def source_hashes() -> dict[str, str]:
    return {path: digest for path, digest, _ in SOURCES}


def run_arm(args: argparse.Namespace, workload: dict[tuple[str, str], dict]) -> None:
    binary = args.binary.resolve(strict=True)
    output = args.output.resolve()
    if not output.name.endswith(".jsonl.gz"):
        raise ValueError("--output must end with .jsonl.gz")
    command = [str(binary), "--input", "-", "--algorithm", ALGORITHM,
               "--bnb-features", "abcdf", "--timeout-ms", str(TIMEOUT_MS)]
    if args.arm == "candidate":
        command.append("--cherry-quotient")
    if args.instrument:
        command.append("--instrument")
    rss = live_rss_reader()
    env = os.environ.copy()
    env.pop("QJ_R169_PERSISTENT_STDIN", None)
    output.parent.mkdir(parents=True, exist_ok=True)
    LOCK_PATH.parent.mkdir(parents=True, exist_ok=True)
    with LOCK_PATH.open("a") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError as exc:
            raise RuntimeError("another P1 arm holds the single-tenant benchmark slot") from exc
        print(f"{args.arm}: {len(workload)} cases; writing {output}", flush=True)
        with gzip.open(output, "xt", encoding="utf-8", compresslevel=3) as out:
            write_row(out, {
                "kind": "meta", "format_version": FORMAT_VERSION, "arm": args.arm,
                "instrumented": args.instrument, "reverse": args.reverse,
                "argv": command, "binary_sha256": sha256(binary), "host": platform.platform(),
                "protocol": PROTOCOL, "sources": source_hashes(), "cohorts": COHORTS,
            })
            groups = Counter()
            keys = reversed(workload) if args.reverse else iter(workload)
            for group, name in keys:
                case = workload[group, name]
                try:
                    measured = measure_case(command, env, case, args.instrument, rss, output.parent)
                except (ValueError, KeyError, TypeError, RuntimeError) as exc:
                    write_row(out, {"kind": "error", "group": group, "case": name, "error": str(exc)})
                    raise RuntimeError(f"{group}/{name}: {exc}") from exc
                write_row(out, {"kind": "case", "group": group, "case": name, "n": case["n"], **measured})
                groups[group] += 1
                if groups[group] == COHORTS[group]:
                    print(f"{args.arm}: finished {group} ({sum(groups.values())}/{len(workload)})", flush=True)
            write_row(out, {"kind": "complete", "cases": len(workload)})


def write_row(handle, row: dict) -> None:
    handle.write(json.dumps(row, separators=(",", ":")) + "\n")


def measure_case(command, env, case, instrument, rss, temp_dir) -> dict:
    with (tempfile.TemporaryFile(dir=temp_dir) as request,
          tempfile.TemporaryFile(dir=temp_dir) as output,
          tempfile.TemporaryFile(dir=temp_dir) as errors):
        request.write(json.dumps({"cases": [case]}, separators=(",", ":")).encode())
        request.seek(0)
        actions = [(os.POSIX_SPAWN_DUP2, h.fileno(), fd)
                   for fd, h in enumerate((request, output, errors))]
        started = time.monotonic_ns()
        pid = os.posix_spawn(command[0], command, env, file_actions=actions)
        status, usage, reason, sampled = wait_guarded(pid, started, rss)
        wall_ns = time.monotonic_ns() - started
        peak = int(usage.ru_maxrss) * (1 if sys.platform == "darwin" else 1024)
        exit_code = os.waitstatus_to_exitcode(status)
        measurement = {
            "wall_ns": wall_ns, "sampled_rss_bytes": sampled, "peak_rss_bytes": peak,
            "user_ns": int(usage.ru_utime * 1e9), "sys_ns": int(usage.ru_stime * 1e9),
            "returncode": exit_code,
        }
        if max(peak, sampled) >= PEAK_RSS_BYTES:
            reason = "rss-overshoot"
        if reason is not None:
            return {**measurement, "outcome": reason, "native": None}
        if exit_code:
            errors.seek(0)
            raise RuntimeError(f"solver exit {exit_code}: {errors.read(1024).decode(errors='replace')}")
        output.seek(0)
        response = json.load(output)
        if response["format_version"] != 1:
            raise ValueError("unsupported native result version")
        (result,) = response["results"]
        outcome = validate_result(result, case, instrument)
        return {**measurement, "outcome": outcome, "native": result}


def wait_guarded(pid, started, rss):
    sampled = 0
    reaped = False
    reason = None
    deadline = started + WALL_LIMIT_NS
    try:
        while True:
            done, status, usage = os.wait4(pid, os.WNOHANG)
            if done:
                reaped = True
                break
            resident = rss(pid)
            if resident is None:
                done, status, usage = os.wait4(pid, os.WNOHANG)
                if not done:
                    raise RuntimeError(f"could not sample RSS of live solver child {pid}")
                reaped = True
                break
            sampled = max(sampled, resident)
            if sampled >= LIVE_RSS_BYTES:
                reason = "rss-limit"
                break
            remaining = deadline - time.monotonic_ns()
            if remaining <= 0:
                reason = "wall-limit"
                break
            time.sleep(min(POLL_SECONDS, remaining / 1e9))
    finally:
        if not reaped:
            try:
                os.kill(pid, signal.SIGKILL)
            except ProcessLookupError:
                pass  # The unreaped PID still belongs to this child.
            _, status, usage = os.wait4(pid, 0)
    return status, usage, reason, sampled


def live_rss_reader():
    if sys.platform == "linux":
        page_size = os.sysconf("SC_PAGE_SIZE")

        def rss(pid):
            try:
                fields = Path(f"/proc/{pid}/statm").read_text().split()
            except (FileNotFoundError, ProcessLookupError):
                return None
            return page_size * int(fields[1])

        return rss
    if sys.platform != "darwin":
        raise RuntimeError("the RSS watchdog requires macOS libproc or Linux procfs")

    class RusageInfoV0(ctypes.Structure):
        _fields_ = [("uuid", ctypes.c_uint8 * 16)] + [
            (name, ctypes.c_uint64) for name in (
                "user_time", "system_time", "pkg_idle_wkups", "interrupt_wkups",
                "pageins", "wired_size", "resident_size", "phys_footprint",
                "proc_start_abstime", "proc_exit_abstime",
            )
        ]

    libproc = ctypes.CDLL(ctypes.util.find_library("proc") or "/usr/lib/libproc.dylib")
    sample = libproc.proc_pid_rusage
    sample.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.POINTER(RusageInfoV0)]
    sample.restype = ctypes.c_int
    info = RusageInfoV0()

    def rss(pid):
        return int(info.resident_size) if sample(pid, 0, ctypes.byref(info)) == 0 else None

    return rss


def validate_result(result: dict, case: dict, instrument: bool) -> str:
    if (result["case"], result["n"], result["m"], result["algorithm"]) != (
        case["name"], case["n"], case["m"], ALGORITHM,
    ):
        raise ValueError("native result identity differs from request")
    stats = result["stats"]
    if result["counters_instrumented"] is not instrument or (
        not isinstance(stats, dict) if instrument else stats is not None
    ):
        raise ValueError("native counter mode differs from request")
    status = result["status"]
    elapsed = result["complete_algorithm_ns"]
    if status == "timeout":
        if result["optimal"] is not False or any(
            result[key] is not None for key in ("value", "plan", "complete_algorithm_ns")
        ):
            raise ValueError("timeout unexpectedly reports a complete optimum")
        return status
    if status != "optimal" or result["optimal"] is not True or result["plan_valid"] is not True:
        raise ValueError(f"invalid native status or plan validity: {status!r}")
    complete = result["complete_algorithm_with_teardown_ns"]
    if type(elapsed) is not int or type(complete) is not int or not 0 <= elapsed <= complete:
        raise ValueError("optimal result lacks consistent algorithm timing")
    if evaluate_plan(case, result["plan"]) != parse_number(result["value"]):
        raise ValueError("solver value disagrees with independent exact plan replay")
    return "optimal" if elapsed <= TIMEOUT_MS * 1_000_000 else "late-optimal"


def evaluate_plan(case: dict, plan) -> Fraction:
    n = case["n"]
    edges = case["edges"]
    if "cards" in case:
        def cardinality(mask):
            return parse_number(case["cards"][str(mask)])
    else:
        bases = [parse_number(b) for b in case["base_cards"]]
        factors = [parse_number(f) for f in case["edge_selectivities"]]
        floor_text = case.get("card_floor")
        floor = parse_number(floor_text) if floor_text is not None else None

        def cardinality(mask):
            members = (v for v in range(n) if mask & (1 << v))
            return subset_cardinality(n, edges, bases, factors, members, floor)

    edge_bits = [(1 << u, 1 << v) for u, v in edges]

    def visit(node):
        if type(node) is int and 0 <= node < n:
            return 1 << node, Fraction(0)
        if not isinstance(node, list) or len(node) != 2:
            raise ValueError(f"malformed plan node: {node!r}")
        left, left_cost = visit(node[0])
        right, right_cost = visit(node[1])
        if left & right:
            raise ValueError("plan uses a relation more than once")
        if not any((left & a and right & b) or (left & b and right & a) for a, b in edge_bits):
            raise ValueError("plan contains a Cartesian product")
        support = left | right
        return support, left_cost + right_cost + cardinality(support)

    support, cost = visit(plan)
    if support != (1 << n) - 1:
        raise ValueError("plan does not cover all relations")
    return cost


def report_ledger(path: Path, arm: str, workload: dict) -> None:
    meta, rows = read_ledger(path, arm, workload)
    summary = {}
    for group in COHORTS:
        observed = [row for (cohort, _), row in rows.items() if cohort == group]
        summary[group] = {
            "outcomes": Counter(row["outcome"] for row in observed),
            "peak_rss_bytes": max(row["peak_rss_bytes"] for row in observed),
            "all_process_wall_median_ns": median(row["wall_ns"] for row in observed),
        }
    print(json.dumps({"meta": meta, "summary": summary}, indent=2))


def compare_arms(baseline: Path, candidate: Path, workload: dict) -> None:
    base_meta, base = read_ledger(baseline, "baseline", workload)
    candidate_meta, cand = read_ledger(candidate, "candidate", workload)
    if base_meta["instrumented"] != candidate_meta["instrumented"]:
        raise ValueError("paired ledgers must use the same instrumentation mode")
    if base_meta["host"] != candidate_meta["host"]:
        raise ValueError("paired ledgers report different host platforms")
    summary = {}
    for group in COHORTS:
        pairs = [(base[key], cand[key]) for key in workload if key[0] == group]
        jointly_optimal = [
            (left, right) for left, right in pairs
            if all(row["native"] is not None and row["native"]["optimal"] for row in (left, right))
        ]
        for left, right in jointly_optimal:
            if parse_number(left["native"]["value"]) != parse_number(right["native"]["value"]):
                raise ValueError(f"paired exact values differ: {group}/{left['case']}")
        common = [(left, right) for left, right in jointly_optimal
                  if left["outcome"] == right["outcome"] == "optimal"]
        summary[group] = {
            "paired_exact": len(jointly_optimal),
            "common_on_time": len(common),
            "arms": {
                arm: {
                    "outcomes": Counter(pair[i]["outcome"] for pair in pairs),
                    "peak_rss_bytes": max(pair[i]["peak_rss_bytes"] for pair in pairs),
                    "all_process_wall_median_ns": median(pair[i]["wall_ns"] for pair in pairs),
                    "common_algorithm_with_teardown_median_ns": (
                        median(pair[i]["native"]["complete_algorithm_with_teardown_ns"] for pair in common)
                        if common else None
                    ),
                }
                for i, arm in enumerate(("baseline", "candidate"))
            },
        }
    print(json.dumps(summary, indent=2))


def audit_reference(path: Path, arm: str, reference: Path, workload: dict) -> None:
    meta, rows = read_ledger(path, arm, workload)
    data = reference.read_bytes()
    expected = json.loads(data)
    if not isinstance(expected, dict) or not expected:
        raise ValueError("reference ledger must be a nonempty object keyed by fixture name")
    completed = {}
    unsolved = {}
    for name, entry in sorted(expected.items()):
        keys = [key for key in workload if key[1] == name]
        if len(keys) != 1:
            raise ValueError(f"reference fixture {name!r} does not identify a unique frozen case")
        (key,) = keys
        value = parse_number(entry["opt"])
        if evaluate_plan(workload[key], entry["witness"]) != value:
            raise ValueError(f"reference witness disagrees with claimed optimum: {name}")
        row = rows[key]
        native = row["native"]
        if native is None or not native["optimal"]:
            unsolved[name] = {"outcome": row["outcome"], "reference_value": str(value)}
            continue
        if parse_number(native["value"]) != value:
            raise ValueError(f"solver optimum disagrees with reference: {name}")
        completed[name] = {"outcome": row["outcome"], "value": str(value)}
    print(json.dumps({
        "arm": arm, "instrumented": meta["instrumented"],
        "reference_sha256": hashlib.sha256(data).hexdigest(),
        "reference_witnesses_validated": len(expected),
        "matching_solver_optima": completed, "unsolved": unsolved,
    }, indent=2))


def read_ledger(path: Path, arm: str, workload: dict) -> tuple[dict, dict]:
    with gzip.open(path, "rt", encoding="utf-8") as handle:
        records = iter(map(json.loads, handle))
        meta = next(records, {})
        if (meta.get("kind"), meta.get("format_version"), meta.get("arm"), meta.get("protocol"),
            meta.get("sources"), meta.get("cohorts")) != (
            "meta", FORMAT_VERSION, arm, PROTOCOL, source_hashes(), COHORTS,
        ):
            raise ValueError(f"wrong arm, protocol or input digests: {path}")
        instrument = meta["instrumented"]
        if type(instrument) is not bool:
            raise ValueError(f"invalid instrumentation mode: {path}")
        results = {}
        for key in reversed(workload) if meta["reverse"] else iter(workload):
            row = next(records, {})
            case = workload[key]
            if (row.get("kind"), row.get("group"), row.get("case"), row.get("n")) != ("case", *key, case["n"]):
                raise ValueError(f"incomplete or misordered ledger {path} at {key}")
            actual = row["outcome"]
            if any(type(row[key]) is not int or row[key] < 0 for key in (
                "wall_ns", "sampled_rss_bytes", "peak_rss_bytes", "user_ns", "sys_ns",
            )):
                raise ValueError(f"invalid process metrics: {path} at {key}")
            peak = max(row["sampled_rss_bytes"], row["peak_rss_bytes"])
            if (peak >= PEAK_RSS_BYTES) != (actual == "rss-overshoot"):
                raise ValueError(f"peak RSS and guard outcome disagree: {path} at {key}")
            if actual in GUARD_STATUSES:
                if row["native"] is not None:
                    raise ValueError(f"guarded row unexpectedly carries a solver verdict: {path} at {key}")
            elif actual != validate_result(row["native"], case, instrument):
                raise ValueError(f"row outcome and solver result disagree: {path} at {key}")
            results[key] = row
        if next(records, None) != {"kind": "complete", "cases": len(workload)} or next(records, None) is not None:
            raise ValueError(f"absent/malformed completion receipt: {path}")
    return meta, results


if __name__ == "__main__":
    main()
