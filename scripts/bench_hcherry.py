#!/usr/bin/env python3
"""Reproduce the frozen 662-case ABCDF vs ABCDFG 500 ms serial comparison.

Fixed protocol; pass --instrument for the separate proof-counter measurement:
  * baseline: solver/target/hcherry-baseline, algorithm bushy-ikkbz, A+B+C+D+F
  * candidate: solver/target/hcherry-final, same algorithm plus --bnb-features abcdfg
  * one fresh child per case, 500 ms cooperative cap, 100 MiB RSS guard
  * 500 NR (100 each n=20,30,40,50,60) + 113 JOB + 49 CEB
  * wall/user/sys/maxRSS from wait4; optional --instrument adds probe counters
  * exact objective strings are compared on every case both binaries solve

Reads cases one at a time. Run only while holding the exclusive benchmark slot.
"""

import argparse
from collections import Counter
import ctypes
import ctypes.util
import json
import os
import signal
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
from bench_suite_io import read_suite

BINARIES = {
    "baseline": (ROOT / "solver/target/hcherry-baseline", []),
    "candidate": (ROOT / "solver/target/hcherry-final", ["--bnb-features", "abcdfg"]),
}
SUITES = (
    (ROOT / "benchmarks/neumann-radke-trees/nr-trees-n20-60.jsonl.gz", None),
    (ROOT / "benchmarks/job-113/native-inputs.jsonl.gz", "job"),
    (ROOT / "benchmarks/ceb-pilot-49/inputs/native-inputs.jsonl.gz", "ceb"),
)
HARD = frozenset(
    "nr-tree-n060-004 nr-tree-n060-066 nr-tree-n060-067 nr-tree-n060-068 "
    "nr-tree-n060-073 nr-tree-n060-074 nr-tree-n060-080".split()
)
OUT = ROOT / "solver/target/hcherry-bench/reproduce.jsonl"
TIMEOUT_MS = 500
WATCHDOG_MS = 5000
RSS_LIMIT = 100 * 2**20


class RusageInfoV0(ctypes.Structure):
    _fields_ = [
        ("ri_uuid", ctypes.c_uint8 * 16),
        ("ri_user_time", ctypes.c_uint64),
        ("ri_system_time", ctypes.c_uint64),
        ("ri_pkg_idle_wkups", ctypes.c_uint64),
        ("ri_interrupt_wkups", ctypes.c_uint64),
        ("ri_pageins", ctypes.c_uint64),
        ("ri_wired_size", ctypes.c_uint64),
        ("ri_resident_size", ctypes.c_uint64),
        ("ri_phys_footprint", ctypes.c_uint64),
        ("ri_proc_start_abstime", ctypes.c_uint64),
        ("ri_proc_exit_abstime", ctypes.c_uint64),
    ]


def cases():
    for path, prefix in SUITES:
        for case in read_suite(path):
            yield (prefix or f"nr{case['n']}"), case


def resident_bytes(pid, proc_pid_rusage):
    info = RusageInfoV0()
    if proc_pid_rusage(pid, 0, ctypes.byref(info)) != 0:
        return 0
    return int(info.ri_resident_size)


def run_case(binary, extra, case, usage, instrument):
    argv = [str(binary), "--input", "-", "--algorithm", "bushy-ikkbz",
            "--timeout-ms", str(TIMEOUT_MS), *extra]
    if instrument:
        argv.append("--instrument")
    env = dict(os.environ)
    env.pop("QJ_R169_PERSISTENT_STDIN", None)
    with tempfile.TemporaryFile(dir=OUT.parent) as request, tempfile.TemporaryFile(dir=OUT.parent) as output:
        request.write(json.dumps({"cases": [case]}, separators=(",", ":")).encode())
        request.seek(0)
        actions = [(os.POSIX_SPAWN_DUP2, request.fileno(), 0),
                   (os.POSIX_SPAWN_DUP2, output.fileno(), 1),
                   (os.POSIX_SPAWN_DUP2, output.fileno(), 2)]
        started = time.monotonic_ns()
        pid = os.posix_spawn(str(binary), argv, env, file_actions=actions)
        peak = 0
        try:
            while True:
                waited, status, rusage = os.wait4(pid, os.WNOHANG)
                if waited == pid:
                    break
                peak = max(peak, resident_bytes(pid, usage))
                if peak > RSS_LIMIT:
                    raise RuntimeError(f"RSS exceeded on {case['name']}: {peak}")
                if time.monotonic_ns() - started > (TIMEOUT_MS + WATCHDOG_MS) * 1_000_000:
                    raise TimeoutError(f"watchdog expired on {case['name']}")
                time.sleep(0.005)
        except BaseException:
            try:
                os.kill(pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            os.wait4(pid, 0)
            raise
        wall_ns = time.monotonic_ns() - started
        peak = max(peak, rusage.ru_maxrss)
        if peak > RSS_LIMIT:
            raise RuntimeError(f"RSS exceeded on {case['name']}: {peak}")
        output.seek(0)
        if os.waitstatus_to_exitcode(status) != 0:
            raise RuntimeError(f"{case['name']}: solver failed: {output.read(500)!r}")
        (result,) = json.load(output)["results"]
    state = result["status"]
    if result["case"] != case["name"] or state not in {"optimal", "timeout"}:
        raise ValueError(f"unexpected result for {case['name']}")
    if state == "optimal" and (not result["plan_valid"] or result["value"] is None):
        raise ValueError(f"invalid optimal witness for {case['name']}")
    return {
        "case": case["name"], "hard": case["name"] in HARD, "status": state,
        "value": result["value"], "probes": (result["stats"] or {}).get("probes"),
        "wall_ns": wall_ns, "solver_ns": result["complete_algorithm_with_teardown_ns"],
        "user_ns": int(rusage.ru_utime * 1e9), "sys_ns": int(rusage.ru_stime * 1e9),
        "maxrss_bytes": peak, "load1": os.getloadavg()[0],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--instrument", action="store_true", help="separate proof-counter run")
    args = parser.parse_args()
    if os.uname().sysname != "Darwin":
        raise SystemExit("this reproducer needs macOS wait4/libproc semantics")
    library = ctypes.CDLL(ctypes.util.find_library("proc") or "/usr/lib/libproc.dylib")
    usage = library.proc_pid_rusage
    usage.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.POINTER(RusageInfoV0)]
    usage.restype = ctypes.c_int
    OUT.parent.mkdir(parents=True, exist_ok=True)
    path = OUT.with_name("reproduce-work.jsonl") if args.instrument else OUT
    values = {}
    counts = Counter()
    with path.open("w", encoding="utf-8") as handle:
        for role, (binary, extra) in BINARIES.items():
            for group, case in cases():
                row = run_case(binary, extra, case, usage, args.instrument)
                row.update(role=role, group=group)
                handle.write(json.dumps(row, separators=(",", ":")) + "\n")
                handle.flush()
                counts[role, group, row["status"]] += 1
                if row["status"] == "optimal":
                    key = (group, case["name"])
                    if values.setdefault(key, row["value"]) != row["value"]:
                        raise ValueError(f"unequal exact witnesses for {key}")
    if sum(counts.values()) != 1324:
        raise ValueError("expected 662 cases per binary")
    print(path)
    for cell, count in sorted(counts.items()):
        print(*cell, count)
    return 0


if __name__ == "__main__":
    sys.exit(main())
