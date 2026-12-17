#!/usr/bin/env python3
"""Unified benchmark runner for evaluating `exact-auto` (zero flags) against exact
and heuristic baselines on frozen and fresh-seed OOD join-order suites.

Measures per-case exact algorithm time, teardown time, solve rate, gains/losses,
shifted geometric mean (1 ms shift), p50/p90/p99 latency, dispatch-engine mix,
and verifies 100% exact Fraction agreement across every jointly solved instance.
"""

import argparse
import gzip
import json
import math
import os
import subprocess
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_BINARY = ROOT / "solver" / "target" / "release" / "exactjoin"

FROZEN_SUITES = {
    "job-113": ROOT / "benchmarks/job-113/native-inputs.jsonl.gz",
    "ceb-49": ROOT / "benchmarks/ceb-pilot-49/inputs/native-inputs.jsonl.gz",
    "lfd-388": ROOT / "benchmarks/lfd-conv-388/conv-instances.jsonl.gz",
    "qg-152": ROOT / "benchmarks/qgrael-stress/stress-suite.jsonl.gz",
    "nr20-60": ROOT / "benchmarks/neumann-radke-trees/nr-trees-n20-60.jsonl.gz",
    "nr70-100": ROOT / "benchmarks/neumann-radke-trees/nr-trees-n70-100.jsonl.gz",
    "sqlite-select5": ROOT / "benchmarks/sqlite-select5/select5-trees.jsonl.gz",
    "ood-nr-trees": ROOT / "benchmarks/ood-blind/ood-nr-trees.jsonl.gz",
    "ood-topologies": ROOT / "benchmarks/ood-blind/ood-topologies.jsonl.gz",
    "ood-sweeps": ROOT / "benchmarks/ood-blind/ood-sweeps.jsonl.gz",
}


def load_suite(path: Path):
    """Yield (case_name, raw_payload_bytes, case_dict) from a .jsonl.gz or .jsonl suite."""
    opener = gzip.open if path.suffix == ".gz" else open
    cases = []
    with opener(path, "rt", encoding="utf-8") as fh:
        for line in fh:
            line = line.strip()
            if not line:
                continue
            obj = json.loads(line)
            if "input" in obj and isinstance(obj["input"], dict):
                payload = obj["input"]
            elif "cases" in obj:
                payload = obj
            else:
                payload = {"cases": [obj]}
            for c in payload["cases"]:
                single = json.dumps({"cases": [c]}, separators=(",", ":")).encode("utf-8")
                cases.append((c["name"], single, c))
    return cases


class PersistentWorker:
    def __init__(self, binary: Path, algorithm: str, timeout_ms: int, extra_args=None):
        self.binary = binary
        self.algorithm = algorithm
        self.timeout_ms = timeout_ms
        self.extra_args = list(extra_args or [])
        self.proc = None
        self._start()

    def _start(self):
        env = os.environ.copy()
        env["QJ_R169_PERSISTENT_STDIN"] = "1"
        cmd = [
            str(self.binary),
            "--input",
            "-",
            "--algorithm",
            self.algorithm,
            "--timeout-ms",
            str(self.timeout_ms),
            *self.extra_args,
        ]
        self.proc = subprocess.Popen(
            cmd,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            env=env,
        )
        ready = self.proc.stdout.readline()
        if not ready:
            err = self.proc.stderr.read().decode("utf-8", errors="replace")
            raise RuntimeError(f"worker failed to start ({self.algorithm}): {err}")
        hdr = json.loads(ready)
        if hdr.get("event") != "ready":
            raise RuntimeError(f"unexpected worker handshake: {hdr}")

    def run_case(self, payload_bytes: bytes):
        if self.proc is None or self.proc.poll() is not None:
            self._start()
        try:
            self.proc.stdin.write(payload_bytes + b"\n")
            self.proc.stdin.flush()
            line = self.proc.stdout.readline()
            if not line:
                self.close()
                self._start()
                raise RuntimeError("worker terminated unexpectedly")
            resp = json.loads(line)
            if "error" in resp:
                raise RuntimeError(f"solver error ({self.algorithm}): {resp['error']}")
            return resp["payload"]["results"][0]
        except Exception:
            self.close()
            raise

    def close(self):
        if self.proc is not None:
            try:
                self.proc.stdin.close()
            except Exception:
                pass
            try:
                self.proc.wait(timeout=2)
            except Exception:
                self.proc.kill()
                self.proc.wait()
            self.proc = None


def shifted_geomean_ms(times_ms, shift_ms=1.0):
    if not times_ms:
        return None
    acc = sum(math.log(max(t, 0.0) + shift_ms) for t in times_ms) / len(times_ms)
    return math.exp(acc) - shift_ms


def percentile(sorted_vals, q):
    if not sorted_vals:
        return None
    idx = min(len(sorted_vals) - 1, max(0, int(math.ceil(q * len(sorted_vals))) - 1))
    return sorted_vals[idx]


def run_suite(binary: Path, suite_name: str, suite_path: Path, algorithms, timeout_ms: int, limit=None):
    cases = load_suite(suite_path)
    if limit is not None:
        cases = cases[:limit]
    results_by_alg = {alg: {} for alg in algorithms}
    for alg in algorithms:
        extra = []
        actual_alg = alg
        if alg == "bf-dense":
            actual_alg = "bf-bitmap-desc-size"
            extra = ["--support-state", "dense"]
        worker = PersistentWorker(binary, actual_alg, timeout_ms, extra_args=extra)
        try:
            # One warmup call on first case to avoid cold-start bias
            if cases:
                worker.run_case(cases[0][1])
            for name, payload, meta in cases:
                t0 = time.perf_counter_ns()
                row = worker.run_case(payload)
                wall_ns = time.perf_counter_ns() - t0
                row["_wall_ns"] = wall_ns
                row["_n"] = meta["n"]
                row["_m"] = meta["m"]
                results_by_alg[alg][name] = row
        finally:
            worker.close()

    # Exact rational consistency verification across all algorithms
    mismatches = []
    for name, _, _ in cases:
        seen = {}
        for alg in algorithms:
            row = results_by_alg[alg][name]
            if row.get("optimal"):
                if not row.get("plan_valid"):
                    mismatches.append((name, alg, "plan_valid=False"))
                val = Fraction(row["value"])
                for other_alg, other_val in seen.items():
                    if val != other_val:
                        mismatches.append((name, f"{alg}={val} vs {other_alg}={other_val}"))
                seen[alg] = val
    if mismatches:
        raise AssertionError(f"EXACT VALUE MISMATCHES on {suite_name}: {mismatches[:5]}")

    summary = {"suite": suite_name, "total": len(cases), "timeout_ms": timeout_ms, "algorithms": {}}
    for alg in algorithms:
        rows = [results_by_alg[alg][name] for name, _, _ in cases]
        solved = [r for r in rows if r.get("optimal") and (r.get("complete_algorithm_ns") or 0) <= timeout_ms * 1_000_000]
        all_opt = [r for r in rows if r.get("optimal")]
        alg_ms_solved = sorted((r["complete_algorithm_ns"] / 1e6) for r in solved)
        # Penalized times (timeout_ms for unsolved) for full-suite shifted geomean
        penalized_ms = [
            (r["complete_algorithm_ns"] / 1e6) if (r.get("optimal") and (r.get("complete_algorithm_ns") or 0) <= timeout_ms * 1_000_000)
            else float(timeout_ms)
            for r in rows
        ]
        engines = Counter(r.get("dispatch_engine", alg) for r in rows)
        summary["algorithms"][alg] = {
            "solved_on_time": len(solved),
            "solved_any": len(all_opt),
            "solve_rate": len(solved) / len(cases) if cases else 0.0,
            "sgm_all_ms": shifted_geomean_ms(penalized_ms, 1.0),
            "p50_solved_ms": percentile(alg_ms_solved, 0.50),
            "p90_solved_ms": percentile(alg_ms_solved, 0.90),
            "p99_solved_ms": percentile(alg_ms_solved, 0.99),
            "sum_solved_ms": sum(alg_ms_solved),
            "dispatch_engines": dict(engines),
        }

    # Pairwise gain/loss vs each comparator if exact-auto is present
    if "exact-auto" in algorithms:
        comp = {}
        auto_map = results_by_alg["exact-auto"]
        auto_ok = {
            n for n, r in auto_map.items()
            if r.get("optimal") and (r.get("complete_algorithm_ns") or 0) <= timeout_ms * 1_000_000
        }
        for alg in algorithms:
            if alg == "exact-auto":
                continue
            other_ok = {
                n for n, r in results_by_alg[alg].items()
                if r.get("optimal") and (r.get("complete_algorithm_ns") or 0) <= timeout_ms * 1_000_000
            }
            shared = sorted(auto_ok & other_ok)
            ratios = []
            for n in shared:
                ta = max(1, auto_map[n]["complete_algorithm_ns"])
                tb = max(1, results_by_alg[alg][n]["complete_algorithm_ns"])
                ratios.append(tb / ta)  # > 1 means exact-auto is faster
            gmean_speedup = math.exp(sum(math.log(r) for r in ratios) / len(ratios)) if ratios else None
            comp[alg] = {
                "gained": len(auto_ok - other_ok),
                "lost": len(other_ok - auto_ok),
                "shared": len(shared),
                "gmean_speedup_on_shared": gmean_speedup,
                "lost_cases": sorted(other_ok - auto_ok)[:10],
            }
        summary["vs_exact_auto"] = comp
    return summary, results_by_alg


def print_summary(summary):
    print(f"\n=== {summary['suite']} (N={summary['total']}, timeout={summary['timeout_ms']} ms) ===")
    print(f"{'Algorithm':<18} {'Solved':>9} {'Rate':>7} {'SGM(1ms)':>10} {'p50 ms':>9} {'p90 ms':>9} {'p99 ms':>9}")
    print("-" * 78)
    for alg, st in summary["algorithms"].items():
        p50 = f"{st['p50_solved_ms']:.3f}" if st["p50_solved_ms"] is not None else "-"
        p90 = f"{st['p90_solved_ms']:.3f}" if st["p90_solved_ms"] is not None else "-"
        p99 = f"{st['p99_solved_ms']:.3f}" if st["p99_solved_ms"] is not None else "-"
        sgm = f"{st['sgm_all_ms']:.3f}" if st["sgm_all_ms"] is not None else "-"
        print(
            f"{alg:<18} {st['solved_on_time']:>4}/{summary['total']:<4} "
            f"{100*st['solve_rate']:>6.1f}% {sgm:>10} {p50:>9} {p90:>9} {p99:>9}"
        )
    if "vs_exact_auto" in summary:
        print("  exact-auto comparison:")
        for alg, c in summary["vs_exact_auto"].items():
            spd = f"{c['gmean_speedup_on_shared']:.2f}x" if c["gmean_speedup_on_shared"] else "-"
            lost_str = f" lost={c['lost_cases']}" if c["lost_cases"] else ""
            print(f"    vs {alg:<16}: +{c['gained']} / -{c['lost']} (shared={c['shared']}, gmean_speedup={spd}){lost_str}")
    if "exact-auto" in summary["algorithms"]:
        print(f"  dispatch_engines: {summary['algorithms']['exact-auto']['dispatch_engines']}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--binary", type=Path, default=DEFAULT_BINARY)
    ap.add_argument("--suites", nargs="+", default=["job-113", "ceb-49", "lfd-388", "qg-152", "nr20-60"])
    ap.add_argument("--custom-suite", type=Path, default=None)
    ap.add_argument("--algorithms", nargs="+", default=["exact-auto", "bushy-ikkbz", "dpccp", "partition-tdsum"])
    ap.add_argument("--timeout-ms", type=int, default=500)
    ap.add_argument("--limit", type=int, default=None)
    ap.add_argument("--json-out", type=Path, default=None)
    ap.add_argument("--raw-out", type=Path, default=None)
    args = ap.parse_args()

    all_summaries = []
    all_raw = {}
    targets = []
    if args.custom_suite:
        targets.append((args.custom_suite.stem, args.custom_suite))
    else:
        for s in args.suites:
            if s not in FROZEN_SUITES:
                raise SystemExit(f"unknown suite {s!r}; choose from {list(FROZEN_SUITES)}")
            targets.append((s, FROZEN_SUITES[s]))

    for sname, spath in targets:
        summary, raw = run_suite(args.binary, sname, spath, args.algorithms, args.timeout_ms, limit=args.limit)
        print_summary(summary)
        all_summaries.append(summary)
        if args.raw_out:
            all_raw[sname] = {
                alg: {
                    cname: {
                        "n": r["_n"],
                        "m": r["_m"],
                        "optimal": bool(r.get("optimal")),
                        "status": r.get("status"),
                        "complete_algorithm_ns": r.get("complete_algorithm_ns"),
                        "complete_algorithm_with_teardown_ns": r.get("complete_algorithm_with_teardown_ns"),
                        "dispatch_engine": r.get("dispatch_engine"),
                        "value": r.get("value"),
                    }
                    for cname, r in cmap.items()
                }
                for alg, cmap in raw.items()
            }

    if args.json_out:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(all_summaries, indent=2), encoding="utf-8")
    if args.raw_out:
        args.raw_out.parent.mkdir(parents=True, exist_ok=True)
        with gzip.open(args.raw_out, "wt", encoding="utf-8") as fh:
            json.dump(all_raw, fh)


if __name__ == "__main__":
    main()
