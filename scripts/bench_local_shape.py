"""Compare paired bushy-ikkbz variants in fresh, strictly serial processes."""

from __future__ import annotations

import argparse
import gzip
import json
import os
import signal
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path

from bench_strong_shape import cases as frozen_cases
from strong_tree import HARD, ROOT

try:
    import psutil
except ModuleNotFoundError as exc:
    if exc.name != "psutil":
        raise
    psutil = None

VARIANTS = {
    "ABCDF": ("abcdf",),
    "ABCDFG": ("abcdfg",),
    "ABCDFH": ("abcdf", "--local-shape-bound"),
    "ABCDFH2": ("abcdf", "--local-shape-classes"),
    "ABDFH": ("abdf", "--local-shape-bound"),
    "ABDF": ("abdf",),
    "ABCDFGH": ("abcdfg", "--local-shape-bound"),
    "ABCDF+global": ("abcdf", "--shape-bound"),
}
TIMEOUT_MS = 500
WALL_LIMIT_NS = 2_000_000_000
POLL_SECONDS = 0.001
LIVE_RSS_LIMIT = 90_000_000
PEAK_RSS_LIMIT = 100_000_000
LEGACY_PROBES = 100_000
NR_CORPUS = ROOT / "benchmarks/neumann-radke-trees/nr-trees-n20-60.jsonl.gz"
SMOKE_NR50 = {f"nr-tree-n050-{i:03}" for i in (16, 23, 51)}


def main(argv=None):
    parser = argparse.ArgumentParser(
        description=__doc__,
        epilog="Run only one shard/experiment at a time on the host. For historical "
        "comparisons pass the starting commit binary as --baseline-binary. Shards "
        "are disjoint contiguous slices; stitch using pair_index with the same "
        "suite and arms. Slot budgets are best-effort, reserved at whole pairs. "
        "RSS sampling can miss transient spikes; wait4 detects them after exit.",
    )
    parser.add_argument("output", type=Path, help="new JSONL file (never overwritten)")
    parser.add_argument(
        "--suite",
        choices=("full", "nr", "job", "ceb", "strong-sample", "hard", "hard-control"),
        default="full",
        help="full: NR 20/30 stratified + NR 40/50/60 complete + JOB/CEB; "
        "hard-control: NR50 smoke and NR60 prefixes",
    )
    parser.add_argument("--baseline", choices=VARIANTS, default="ABCDF")
    parser.add_argument("--candidate", choices=VARIANTS, default="ABCDFH")
    parser.add_argument(
        "--candidate-binary", type=Path, default=ROOT / "solver/target/release/exactjoin"
    )
    parser.add_argument("--baseline-binary", type=Path, help="defaults to candidate binary")
    parser.add_argument("--shards", type=int, default=1)
    parser.add_argument("--shard", type=int, default=0, help="zero-based shard index")
    parser.add_argument("--start-pair", type=int, default=0, help="offset within this shard")
    parser.add_argument("--max-pairs", type=int, help="stop after this many complete pairs")
    parser.add_argument("--slot-seconds", type=int, help="wall budget; reserve 4 s per new pair")
    args = parser.parse_args(argv)
    if psutil is None:
        parser.error("psutil is required for the live RSS guard")
    if sys.platform not in {"darwin", "linux"}:
        parser.error("wait4 RSS units are supported on macOS and Linux only")
    if not 0 <= args.shard < args.shards:
        parser.error("require 0 <= --shard < --shards")
    if args.max_pairs is not None and args.max_pairs <= 0:
        parser.error("--max-pairs must be positive")
    if args.slot_seconds is not None and args.slot_seconds <= 2 * WALL_LIMIT_NS / 10**9:
        parser.error("--slot-seconds must exceed the 4-second pair reservation")
    candidate = args.candidate_binary.resolve()
    baseline = (args.baseline_binary or candidate).resolve()
    for binary in (baseline, candidate):
        if not binary.is_file() or not os.access(binary, os.X_OK):
            parser.error(f"not an executable file: {binary}")
    if baseline == candidate and args.baseline == args.candidate:
        parser.error("identical arms: choose different variants or binaries")

    deadline = None if args.slot_seconds is None else time.monotonic_ns() + args.slot_seconds * 10**9
    cohort = list(workload(args.suite))
    first = len(cohort) * args.shard // args.shards
    end = len(cohort) * (args.shard + 1) // args.shards
    if not 0 <= args.start_pair < end - first:
        parser.error("shard is empty or --start-pair is outside this shard")
    start = first + args.start_pair
    stop = end if args.max_pairs is None else min(end, start + args.max_pairs)
    arms = (("baseline", args.baseline, baseline), ("candidate", args.candidate, candidate))

    with args.output.open("x", encoding="utf-8") as handle:
        index = start
        while index < stop:
            if deadline is not None and deadline - time.monotonic_ns() < 2 * WALL_LIMIT_NS:
                break
            group, case, max_probes = cohort[index]
            pair = {
                "suite": args.suite,
                "pair_index": index,
                "group": group,
                "case": case["name"],
                "n": case["n"],
                "timeout_ms": TIMEOUT_MS,
                "max_probes": max_probes,
                "runs": [],
            }
            error = measure_pair(pair, case, arms if index % 2 == 0 else arms[::-1])
            print(json.dumps(pair, separators=(",", ":")), file=handle, flush=True)
            if error:
                raise SystemExit(f"pair {index}, {case['name']}: {error}")
            index += 1
    remaining = f"; next --start-pair {index - first}" if index < end else ""
    reason = " (slot budget reached)" if index < stop else ""
    print(f"wrote {index - start} of {end - start} remaining pairs{reason}{remaining}", file=sys.stderr)


def workload(suite):
    if suite in {"full", "nr"}:
        with gzip.open(NR_CORPUS, "rt") as stream:
            for line in stream:
                (case,) = json.loads(line)["input"]["cases"]
                n = case["n"]
                if n >= 40 or int(case["name"][-3:]) % 10 == 0:
                    yield f"NR{n}", case, None
        if suite == "nr":
            return
        groups = ("job", "ceb")
    elif suite in {"hard", "hard-control"}:
        yield from hard_workload(suite)
        return
    else:
        groups = ("all" if suite == "strong-sample" else suite,)
    for suite_group in groups:
        for group, case in frozen_cases(suite_group):
            yield group, case, LEGACY_PROBES if suite == "strong-sample" else None


def hard_workload(suite):
    for group, case in frozen_cases("nr"):
        name = case["name"]
        if name not in HARD:
            continue
        if suite == "hard":
            yield group, case, None
        elif group == "NR60":
            yield "NR60-prefix", case, 256
        elif name == "nr-tree-n050-023":
            for _ in range(3):
                yield "NR50-repeat", case, None
        elif name in SMOKE_NR50:
            yield "NR50-smoke", case, None


def measure_pair(pair, case, arms):
    payload = json.dumps({"cases": [case]}, separators=(",", ":")).encode()
    for arm, variant, binary in arms:
        cmd = [
            str(binary), "--input", "-", "--algorithm", "bushy-ikkbz", "--instrument",
            "--timeout-ms", str(TIMEOUT_MS), "--bnb-features", *VARIANTS[variant],
        ]
        if pair["max_probes"] is not None:
            cmd.extend(("--max-probes", str(pair["max_probes"])))
        row = {"arm": arm, "variant": variant, "argv": cmd}
        pair["runs"].append(row)
        error = measure_child(cmd, payload, case, pair["max_probes"], row)
        if error:
            pair["error"] = error
            return error
    a, b = pair["runs"]
    if a["status"] == b["status"] == "optimal" and Fraction(a["value"]) != Fraction(b["value"]):
        pair["error"] = "optimal costs disagree"
        return pair["error"]
    return None


def measure_child(cmd, payload, case, max_probes, row):
    with (
        tempfile.TemporaryFile() as inp,
        tempfile.TemporaryFile() as out,
        tempfile.TemporaryFile() as err,
    ):
        inp.write(payload)
        inp.seek(0)
        started = time.monotonic_ns()
        proc = subprocess.Popen(cmd, stdin=inp, stdout=out, stderr=err)
        guard, sampled_rss, peak_rss = wait_guarded(proc, started)
        row.update(
            wall_ns=time.monotonic_ns() - started,
            peak_rss_bytes=peak_rss,
            sampled_rss_bytes=sampled_rss,
            returncode=proc.returncode,
            status=guard or "exit-error",
            value=None,
            algorithm_ns=None,
            probes=None,
        )
        if guard:
            return f"{guard}: peak RSS {peak_rss} bytes, sampled RSS {sampled_rss} bytes"
        if proc.returncode:
            err.seek(0)
            row["stderr"] = err.read(4096).decode(errors="replace")
            return f"{row['arm']} exited {proc.returncode}: {row['stderr'].strip()}"
        out.seek(0)
        try:
            (result,) = json.load(out)["results"]
            row.update(validate_result(result, case, max_probes))
        except (ValueError, KeyError, TypeError, ZeroDivisionError) as exc:
            row["status"] = "invalid-output"
            return f"invalid {row['arm']} result: {exc}"
    return None


def wait_guarded(proc, started):
    guard = None
    rss = 0
    reaped = False
    deadline = started + WALL_LIMIT_NS
    try:
        try:
            live = psutil.Process(proc.pid)
        except psutil.NoSuchProcess:
            live = None
        while True:
            pid, status, usage = os.wait4(proc.pid, os.WNOHANG)
            if pid:
                reaped = True
                break
            if live is not None:
                try:
                    rss = max(rss, live.memory_info().rss)
                except psutil.NoSuchProcess:
                    live = None
            if rss >= LIVE_RSS_LIMIT:
                guard = "rss-limit"
                break
            remaining = deadline - time.monotonic_ns()
            if remaining <= 0:
                guard = "wall-limit"
                break
            time.sleep(min(POLL_SECONDS, remaining / 10**9))
    finally:
        if not reaped:
            # We own the unreaped PID, so it cannot be reassigned before this kill.
            try:
                os.kill(proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            _, status, usage = os.wait4(proc.pid, 0)
        proc.returncode = os.waitstatus_to_exitcode(status)
    peak = usage.ru_maxrss * (1 if sys.platform == "darwin" else 1024)
    return "rss-limit" if peak >= PEAK_RSS_LIMIT else guard, rss, peak


def validate_result(result, case, max_probes):
    status = result["status"]
    if (result["case"], result["n"]) != (case["name"], case["n"]):
        raise ValueError("case identity differs from input")
    if status not in {"optimal", "timeout", "probe-limit"}:
        raise ValueError(f"unexpected status: {status!r}")
    value = result["value"]
    elapsed = result["complete_algorithm_ns"]
    if status == "optimal":
        if not result["plan_valid"] or not isinstance(value, str) or Fraction(value) < 0:
            raise ValueError("optimal result lacks a valid exact witness")
        if type(elapsed) is not int or elapsed < 0:
            raise ValueError("optimal result lacks algorithm time")
    elif value is not None or elapsed is not None:
        raise ValueError("interrupted result unexpectedly reports an optimum or complete time")
    stats = result["stats"]
    probes = stats["probes"]
    if type(probes) is not int or probes < 0:
        raise ValueError(f"invalid probe count: {probes!r}")
    if max_probes is not None and probes > max_probes:
        raise ValueError(f"probe count {probes} exceeded cap {max_probes}")
    if status == "probe-limit" and probes != max_probes:
        raise ValueError(f"unexpected probe limit: {probes} vs cap {max_probes}")
    return {"status": status, "value": value, "algorithm_ns": elapsed, "probes": probes, "stats": stats}


if __name__ == "__main__":
    main()
