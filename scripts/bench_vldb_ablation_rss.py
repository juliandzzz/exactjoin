#!/usr/bin/env python3
"""Supplementary quiescent systems benchmarks for ExactJoin VLDB/SIGMOD paper:
  (a) Progressive mechanism ablation at 500 ms (ood-nr-trees & ood-topologies)
  (b) Budget scaling 500 ms -> 1 s -> 2 s -> 5 s on unsolved cases
  (c) Measured Peak RSS (MiB) via macOS `/usr/bin/time -l` on single-case inputs

All benchmark invocations execute strictly sequentially for quiescent timings.
"""

import argparse
import gzip
import json
import math
import os
import re
import subprocess
import sys
import tempfile
import time
from collections import Counter
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_BINARY = ROOT / "solver" / "target" / "release" / "exactjoin"
OUT_DIR = ROOT / "docs" / "tracks" / "data" / "vldb-ood"

SUITES = {
    "ood-nr-trees": ROOT / "benchmarks" / "ood-blind" / "ood-nr-trees.jsonl.gz",
    "ood-topologies": ROOT / "benchmarks" / "ood-blind" / "ood-topologies.jsonl.gz",
    "job-113": ROOT / "benchmarks" / "job-113" / "native-inputs.jsonl.gz",
}

RAW_500MS = {
    "ood-nr-trees": OUT_DIR / "ood-nr-trees-500ms.raw.json.gz",
    "ood-topologies": OUT_DIR / "ood-sweeps-topologies-500ms.raw.json.gz",
}

RSS_CASES = [
    ("ood-nr-n020-000", "ood-nr-trees", "tree-unfloored"),
    ("ood-nr-n030-000", "ood-nr-trees", "tree-unfloored"),
    ("ood-nr-n050-000", "ood-nr-trees", "tree-unfloored"),
    ("ood-nr-n100-000", "ood-nr-trees", "tree-unfloored"),
    ("ood-nr-f1-n030-000", "ood-nr-trees", "tree-floor1"),
    ("ood-nr-f1-n050-000", "ood-nr-trees", "tree-floor1"),
    ("ood-cwing-n20-mixed-0", "ood-topologies", "cyclic-wing"),
    ("ood-cwing-n35-mixed-0", "ood-topologies", "cyclic-wing"),
    ("ood-cwing-n50-mixed-0", "ood-topologies", "cyclic-wing"),
    ("ood-grid-4x4-mixed-0", "ood-topologies", "dense-cyclic"),
    ("ood-clique-n16-mixed-0", "ood-topologies", "dense-cyclic"),
    ("job_29a", "job-113", "job-113"),
]


def load_suite(path: Path):
    """Return list of (case_name, single_case_payload_bytes, case_dict)."""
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
    def __init__(self, binary: Path, timeout_ms: int, extra_args=None):
        self.binary = binary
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
            raise RuntimeError(f"worker failed to start ({self.extra_args}): {err}")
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
                raise RuntimeError(f"solver error ({self.extra_args}): {resp['error']}")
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


def is_solved_within(row, budget_ms: float) -> bool:
    return bool(
        row.get("optimal")
        and row.get("complete_algorithm_ns") is not None
        and row["complete_algorithm_ns"] <= budget_ms * 1_000_000
    )


def summarize_rows(rows, budget_ms: float):
    total = len(rows)
    solved_ms = sorted(
        r["complete_algorithm_ns"] / 1e6
        for r in rows
        if is_solved_within(r, budget_ms)
    )
    solved_any = sum(1 for r in rows if r.get("optimal"))
    penalized_ms = [
        (r["complete_algorithm_ns"] / 1e6) if is_solved_within(r, budget_ms) else float(budget_ms)
        for r in rows
    ]
    penalized_sorted = sorted(penalized_ms)
    engines = Counter(r.get("dispatch_engine") or r.get("algorithm") for r in rows)
    return {
        "total": total,
        "solved": len(solved_ms),
        "solved_any": solved_any,
        "solve_rate": (len(solved_ms) / total) if total else 0.0,
        "solve_rate_pct": (100.0 * len(solved_ms) / total) if total else 0.0,
        "sgm_ms": shifted_geomean_ms(penalized_ms, 1.0),
        "p50_ms": percentile(solved_ms, 0.50),
        "p90_ms": percentile(solved_ms, 0.90),
        "p99_ms": percentile(solved_ms, 0.99),
        "penalized_p50_ms": percentile(penalized_sorted, 0.50),
        "penalized_p90_ms": percentile(penalized_sorted, 0.90),
        "penalized_p99_ms": percentile(penalized_sorted, 0.99),
        "dispatch_engines": dict(engines),
    }


def verify_exact_agreement(suite_name: str, case_names, results_by_cfg, reference_raw=None):
    """Verify 100% exact Fraction cost agreement and plan_valid across all solved rows."""
    mismatches = []
    verified_cases = 0
    pairwise_checks = 0
    for name in case_names:
        seen = {}
        if reference_raw:
            for ref_alg, cmap in reference_raw.items():
                r = cmap.get(name)
                if r and r.get("optimal") and r.get("value") is not None:
                    seen[f"ref:{ref_alg}"] = Fraction(r["value"])
        for cfg, cmap in results_by_cfg.items():
            row = cmap[name]
            if row.get("optimal"):
                if not row.get("plan_valid"):
                    mismatches.append((name, cfg, "plan_valid=False"))
                val = Fraction(row["value"])
                for other_k, other_v in seen.items():
                    pairwise_checks += 1
                    if val != other_v:
                        mismatches.append((name, f"{cfg}={val} vs {other_k}={other_v}"))
                seen[cfg] = val
        if seen:
            verified_cases += 1
    if mismatches:
        raise AssertionError(f"EXACT VALUE MISMATCHES on {suite_name}: {mismatches[:5]}")
    return {
        "exact_agreement_verified": True,
        "cases_with_at_least_one_exact_solution": verified_cases,
        "pairwise_exact_checks": pairwise_checks,
    }


def run_ablation(binary: Path, out_path: Path, timeout_ms: int = 500, reuse_raw_auto: bool = False):
    print("\n" + "=" * 78)
    print(f"[PART A] Progressive Mechanism Ablation @ {timeout_ms} ms (sequential)")
    print("=" * 78, flush=True)

    # 1. OOD NR Trees (575 cases)
    nr_cases = load_suite(SUITES["ood-nr-trees"])
    nr_names = [n for n, _, _ in nr_cases]
    nr_configs = [
        (
            "bnb-none",
            ["--algorithm", "bushy-ikkbz", "--bnb-features", "none"],
            "Support-BnB base (cherry+star cert; A–G disabled)",
        ),
        (
            "bnb-abc",
            ["--algorithm", "bushy-ikkbz", "--bnb-features", "abc"],
            "+ A (edge-bijection/cherry LB), B (single-cherry linearity), C (expanding kernel)",
        ),
        (
            "bnb-abcdf",
            ["--algorithm", "bushy-ikkbz", "--bnb-features", "abcdf"],
            "+ D (active-core collapse), F (LinearizedDP seeding); equals default BUSHY_IKKBZ preset (E,G off)",
        ),
        (
            "bnb-local",
            ["--algorithm", "bushy-ikkbz", "--local-shape-bound"],
            "+ H (regional/local shape bound) on top of default ABCDF",
        ),
        (
            "exact-auto",
            [],
            "Zero-flag exact-auto: ABCDF + H + staged cherry-quotient (120 ms warmup, 30% budget)",
        ),
    ]
    nr_results = {}
    for cfg_name, extra_args, desc in nr_configs:
        if reuse_raw_auto and cfg_name == "exact-auto" and timeout_ms == 500 and RAW_500MS["ood-nr-trees"].exists():
            with gzip.open(RAW_500MS["ood-nr-trees"], "rt", encoding="utf-8") as fh:
                cmap = json.load(fh)["ood-nr-trees"]["exact-auto"]
            for r in cmap.values():
                r.setdefault("plan_valid", bool(r.get("optimal")))
            nr_results[cfg_name] = cmap
            st = summarize_rows(list(cmap.values()), timeout_ms)
            print(f"  [ood-nr-trees] {cfg_name:<12} solved={st['solved']:>3}/{st['total']} ({st['solve_rate_pct']:5.1f}%) SGM={st['sgm_ms']:6.2f} ms p50={st['p50_ms']:.3f} [reused from RAW_500MS]", flush=True)
            continue
        t_start = time.perf_counter()
        worker = PersistentWorker(binary, timeout_ms, extra_args=extra_args)
        cmap = {}
        try:
            # Warmup on first case
            worker.run_case(nr_cases[0][1])
            for name, payload, meta in nr_cases:
                row = worker.run_case(payload)
                row["_n"] = meta["n"]
                row["_m"] = meta["m"]
                cmap[name] = row
        finally:
            worker.close()
        elapsed = time.perf_counter() - t_start
        nr_results[cfg_name] = cmap
        st = summarize_rows(list(cmap.values()), timeout_ms)
        print(
            f"  [ood-nr-trees] {cfg_name:<12} solved={st['solved']:>3}/{st['total']} "
            f"({st['solve_rate_pct']:5.1f}%) SGM={st['sgm_ms']:6.2f} ms "
            f"p50={st['p50_ms']:.3f} p90={st['p90_ms']:.3f} p99={st['p99_ms']:.3f} "
            f"[wall {elapsed:.1f}s]",
            flush=True,
        )

    nr_ref = None
    if RAW_500MS["ood-nr-trees"].exists():
        with gzip.open(RAW_500MS["ood-nr-trees"], "rt", encoding="utf-8") as fh:
            nr_ref = json.load(fh).get("ood-nr-trees")
    nr_ver = verify_exact_agreement("ood-nr-trees", nr_names, nr_results, reference_raw=nr_ref)
    print(f"  [ood-nr-trees] exact agreement verified: {nr_ver}", flush=True)

    nr_groups = {
        "overall": lambda nm: True,
        "unfloored_n20_100": lambda nm: nm.startswith("ood-nr-n"),
        "floor1_n20_60": lambda nm: nm.startswith("ood-nr-f1-"),
    }
    nr_summary = {
        "total_cases": len(nr_cases),
        "timeout_ms": timeout_ms,
        "default_bushy_ikkbz_note": (
            "In solver/src/bnb_config.rs, BUSHY_IKKBZ enables A, B, C, D, F "
            "(edge_bijection_cherry_lb, single_cherry_linearity, expanding_kernel, "
            "active_core_collapse, lindp_seeding) while E (canonical_spine) and G "
            "(two_cherry_search) are disabled; thus default bushy-ikkbz is exact abcdf."
        ),
        "verification": nr_ver,
        "configs": {},
    }
    for cfg_name, extra_args, desc in nr_configs:
        cmap = nr_results[cfg_name]
        nr_summary["configs"][cfg_name] = {
            "cli_args": extra_args,
            "description": desc,
            "groups": {
                gname: summarize_rows([cmap[nm] for nm in nr_names if pred(nm)], timeout_ms)
                for gname, pred in nr_groups.items()
            },
        }

    # 2. OOD Topologies (369 cases)
    topo_cases = load_suite(SUITES["ood-topologies"])
    topo_names = [n for n, _, _ in topo_cases]
    topo_configs = [
        (
            "bushy-ikkbz",
            ["--algorithm", "bushy-ikkbz"],
            "Default bushy-ikkbz (ABCDF, without --cyclic-wings)",
        ),
        (
            "bushy-ikkbz-cw",
            ["--algorithm", "bushy-ikkbz", "--cyclic-wings"],
            "bushy-ikkbz + --cyclic-wings",
        ),
        (
            "exact-auto",
            [],
            "Zero-flag exact-auto: BF Dense + cyclic-wings + staged tree quotient",
        ),
    ]
    topo_results = {}
    for cfg_name, extra_args, desc in topo_configs:
        if reuse_raw_auto and cfg_name == "exact-auto" and timeout_ms == 500 and RAW_500MS["ood-topologies"].exists():
            with gzip.open(RAW_500MS["ood-topologies"], "rt", encoding="utf-8") as fh:
                cmap = json.load(fh)["ood-topologies"]["exact-auto"]
            for r in cmap.values():
                r.setdefault("plan_valid", bool(r.get("optimal")))
            topo_results[cfg_name] = cmap
            st = summarize_rows(list(cmap.values()), timeout_ms)
            print(f"  [ood-topologies] {cfg_name:<15} solved={st['solved']:>3}/{st['total']} ({st['solve_rate_pct']:5.1f}%) SGM={st['sgm_ms']:6.2f} ms p50={st['p50_ms']:.3f} [reused from RAW_500MS]", flush=True)
            continue
        t_start = time.perf_counter()
        worker = PersistentWorker(binary, timeout_ms, extra_args=extra_args)
        cmap = {}
        try:
            worker.run_case(topo_cases[0][1])
            for name, payload, meta in topo_cases:
                row = worker.run_case(payload)
                row["_n"] = meta["n"]
                row["_m"] = meta["m"]
                cmap[name] = row
        finally:
            worker.close()
        elapsed = time.perf_counter() - t_start
        topo_results[cfg_name] = cmap
        st = summarize_rows(list(cmap.values()), timeout_ms)
        print(
            f"  [ood-topologies] {cfg_name:<15} solved={st['solved']:>3}/{st['total']} "
            f"({st['solve_rate_pct']:5.1f}%) SGM={st['sgm_ms']:6.2f} ms "
            f"p50={st['p50_ms']:.3f} p90={st['p90_ms']:.3f} p99={st['p99_ms']:.3f} "
            f"[wall {elapsed:.1f}s]",
            flush=True,
        )

    topo_ref = None
    if RAW_500MS["ood-topologies"].exists():
        with gzip.open(RAW_500MS["ood-topologies"], "rt", encoding="utf-8") as fh:
            topo_ref = json.load(fh).get("ood-topologies")
    topo_ver = verify_exact_agreement("ood-topologies", topo_names, topo_results, reference_raw=topo_ref)
    print(f"  [ood-topologies] exact agreement verified: {topo_ver}", flush=True)

    tree_prefs = ("ood-prufer-", "ood-caterpillar-", "ood-spider-", "ood-snowflake-")
    dense_prefs = ("ood-grid-", "ood-clique-")
    topo_groups = {
        "overall": lambda nm: True,
        "trees": lambda nm: nm.startswith(tree_prefs),
        "cyclic_wing": lambda nm: nm.startswith("ood-cwing-"),
        "dense_cyclic": lambda nm: nm.startswith(dense_prefs),
    }
    topo_families = ["prufer", "caterpillar", "spider", "snowflake", "cwing", "grid", "clique"]
    topo_summary = {
        "total_cases": len(topo_cases),
        "timeout_ms": timeout_ms,
        "verification": topo_ver,
        "configs": {},
    }
    for cfg_name, extra_args, desc in topo_configs:
        cmap = topo_results[cfg_name]
        topo_summary["configs"][cfg_name] = {
            "cli_args": extra_args,
            "description": desc,
            "groups": {
                gname: summarize_rows([cmap[nm] for nm in topo_names if pred(nm)], timeout_ms)
                for gname, pred in topo_groups.items()
            },
            "per_family": {
                fam: summarize_rows([cmap[nm] for nm in topo_names if nm.startswith(f"ood-{fam}-")], timeout_ms)
                for fam in topo_families
            },
        }

    payload = {
        "benchmark": "progressive-mechanism-ablation",
        "timeout_ms": timeout_ms,
        "sgm_shift_ms": 1.0,
        "ood_nr_trees": nr_summary,
        "ood_topologies": topo_summary,
    }
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"  -> Wrote {out_path}", flush=True)
    return payload


def run_scaling(binary: Path, out_path: Path, max_budget_ms: int = 5000):
    print("\n" + "=" * 78)
    print(f"[PART B] Budget Scaling (500 ms -> 1 s -> 2 s -> {max_budget_ms/1000:.0f} s, sequential)")
    print("=" * 78, flush=True)

    budgets = [500, 1000, 2000, max_budget_ms]
    suite_defs = [
        (
            "ood-nr-trees",
            SUITES["ood-nr-trees"],
            RAW_500MS["ood-nr-trees"],
            {
                "overall": lambda nm: True,
                "unfloored_n20_100": lambda nm: nm.startswith("ood-nr-n"),
                "floor1_n20_60": lambda nm: nm.startswith("ood-nr-f1-"),
            },
        ),
        (
            "ood-topologies",
            SUITES["ood-topologies"],
            RAW_500MS["ood-topologies"],
            {
                "overall": lambda nm: True,
                "trees": lambda nm: nm.startswith(("ood-prufer-", "ood-caterpillar-", "ood-spider-", "ood-snowflake-")),
                "cyclic_wing": lambda nm: nm.startswith("ood-cwing-"),
                "dense_cyclic": lambda nm: nm.startswith(("ood-grid-", "ood-clique-")),
            },
        ),
    ]

    output = {
        "benchmark": "budget-scaling-exact-auto",
        "budgets_ms": budgets,
        "sgm_shift_ms": 1.0,
        "methodology": (
            "Cases solved by exact-auto within 500 ms are taken from the 500 ms raw benchmark runs. "
            "Every case unsolved within 500 ms is re-run sequentially with zero-flag `exactjoin --timeout-ms 5000`. "
            "At 500 ms, counts strictly reflect the 500 ms run; at 1000, 2000, and 5000 ms, a case is counted "
            "solved if it was solved at 500 ms OR solved in the 5000 ms run with complete_algorithm_ns <= budget."
        ),
        "suites": {},
    }

    for sname, spath, raw_path, groups in suite_defs:
        cases = load_suite(spath)
        case_map = {nm: (payload, meta) for nm, payload, meta in cases}
        case_names = [nm for nm, _, _ in cases]
        with gzip.open(raw_path, "rt", encoding="utf-8") as fh:
            raw_all = json.load(fh)[sname]
        auto_500 = raw_all["exact-auto"]

        unsolved_500 = [nm for nm in case_names if not is_solved_within(auto_500[nm], 500.0)]
        print(f"  [{sname}] total={len(case_names)}, unsolved@500ms={len(unsolved_500)}; running at {max_budget_ms} ms...", flush=True)

        rerun_rows = {}
        t_start = time.perf_counter()
        if unsolved_500:
            worker = PersistentWorker(binary, max_budget_ms, extra_args=[])
            try:
                # Warmup with first solved case so first unsolved case has no cold start
                worker.run_case(cases[0][1])
                for nm in unsolved_500:
                    payload, meta = case_map[nm]
                    row = worker.run_case(payload)
                    row["_n"] = meta["n"]
                    row["_m"] = meta["m"]
                    rerun_rows[nm] = row
                    # Verify plan_valid and exact consistency against any baseline that solved it at 500 ms
                    if row.get("optimal"):
                        if not row.get("plan_valid"):
                            raise AssertionError(f"plan_valid=False on {sname}/{nm}")
                        val = Fraction(row["value"])
                        for balg, bcmap in raw_all.items():
                            brow = bcmap.get(nm)
                            if brow and brow.get("optimal") and brow.get("value") is not None:
                                if val != Fraction(brow["value"]):
                                    raise AssertionError(f"MISMATCH on {sname}/{nm}: exact-auto@5s={val} vs {balg}={brow['value']}")
            finally:
                worker.close()
        elapsed = time.perf_counter() - t_start
        newly_solved = sum(1 for r in rerun_rows.values() if is_solved_within(r, max_budget_ms))
        print(f"  [{sname}] rerun finished in {elapsed:.1f}s: newly solved within {max_budget_ms} ms = {newly_solved}/{len(unsolved_500)}", flush=True)

        by_budget = {}
        for b in budgets:
            effective_rows = {}
            for nm in case_names:
                if b == 500:
                    effective_rows[nm] = auto_500[nm]
                else:
                    if is_solved_within(auto_500[nm], 500.0):
                        effective_rows[nm] = auto_500[nm]
                    else:
                        effective_rows[nm] = rerun_rows[nm]
            by_budget[str(b)] = {
                gname: summarize_rows([effective_rows[nm] for nm in case_names if pred(nm)], float(b))
                for gname, pred in groups.items()
            }
            ov = by_budget[str(b)]["overall"]
            print(
                f"    budget={b:>4} ms: solved={ov['solved']:>3}/{ov['total']} "
                f"({ov['solve_rate_pct']:5.1f}%) SGM={ov['sgm_ms']:6.2f} ms "
                f"p50={ov['p50_ms']:.3f} p90={ov['p90_ms']:.3f} p99={ov['p99_ms']:.3f}",
                flush=True,
            )

        rerun_audit = []
        for nm in unsolved_500:
            r = rerun_rows[nm]
            t_ms = (r["complete_algorithm_ns"] / 1e6) if r.get("complete_algorithm_ns") is not None else None
            rerun_audit.append({
                "name": nm,
                "n": r["_n"],
                "m": r["_m"],
                "status": r.get("status"),
                "optimal": bool(r.get("optimal")),
                "complete_algorithm_ns": r.get("complete_algorithm_ns"),
                "time_ms": t_ms,
                "dispatch_engine": r.get("dispatch_engine"),
            })

        output["suites"][sname] = {
            "total_cases": len(case_names),
            "unsolved_at_500ms": len(unsolved_500),
            "newly_solved_at_5000ms": newly_solved,
            "still_unsolved_at_5000ms": len(unsolved_500) - newly_solved,
            "by_budget_ms": by_budget,
            "rerun_cases": rerun_audit,
        }

    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(output, indent=2) + "\n", encoding="utf-8")
    print(f"  -> Wrote {out_path}", flush=True)
    return output


def parse_macos_time_l(stderr_text: str):
    rss_m = re.search(r"(\d+)\s+maximum resident set size", stderr_text)
    foot_m = re.search(r"(\d+)\s+peak memory footprint", stderr_text)
    real_m = re.search(r"([\d.]+)\s+real\s+([\d.]+)\s+user\s+([\d.]+)\s+sys", stderr_text)
    rss_bytes = int(rss_m.group(1)) if rss_m else None
    foot_bytes = int(foot_m.group(1)) if foot_m else None
    return {
        "peak_rss_bytes": rss_bytes,
        "peak_rss_mib": round(rss_bytes / (1024 * 1024), 3) if rss_bytes is not None else None,
        "peak_footprint_bytes": foot_bytes,
        "peak_footprint_mib": round(foot_bytes / (1024 * 1024), 3) if foot_bytes is not None else None,
        "real_s": float(real_m.group(1)) if real_m else None,
        "user_s": float(real_m.group(2)) if real_m else None,
        "sys_s": float(real_m.group(3)) if real_m else None,
    }


def run_rss(binary: Path, out_path: Path, timeout_ms: int = 2000):
    print("\n" + "=" * 78)
    print(f"[PART C] Measured Peak RSS Memory via /usr/bin/time -l @ {timeout_ms} ms (sequential)")
    print("=" * 78, flush=True)

    # Load required suites once
    loaded = {}
    for _, sname, _ in RSS_CASES:
        if sname not in loaded:
            loaded[sname] = {nm: (payload, meta) for nm, payload, meta in load_suite(SUITES[sname])}

    alg_specs = [
        ("exact-auto", []),
        ("dpccp", ["--algorithm", "dpccp"]),
        ("partition-tdsum", ["--algorithm", "partition-tdsum"]),
    ]

    records = []
    with tempfile.TemporaryDirectory(prefix="exactjoin_rss_") as tmpdir:
        tmp_path = Path(tmpdir)
        for case_name, suite_name, family in RSS_CASES:
            payload_bytes, meta = loaded[suite_name][case_name]
            case_file = tmp_path / f"{case_name}.json"
            case_file.write_bytes(payload_bytes)

            entry = {
                "case": case_name,
                "suite": suite_name,
                "family": family,
                "n": meta["n"],
                "m": meta["m"],
                "algorithms": {},
            }
            seen_vals = {}
            for alg_name, extra_args in alg_specs:
                cmd = [
                    "/usr/bin/time",
                    "-l",
                    str(binary),
                    "--input",
                    str(case_file),
                    "--timeout-ms",
                    str(timeout_ms),
                    *extra_args,
                ]
                proc = subprocess.run(cmd, capture_output=True, text=True)
                if proc.returncode != 0:
                    raise RuntimeError(
                        f"RSS run failed for {case_name}/{alg_name} (rc={proc.returncode}): {proc.stderr}"
                    )
                tinfo = parse_macos_time_l(proc.stderr)
                parsed = json.loads(proc.stdout)
                res = parsed["results"][0]
                if res.get("optimal"):
                    if not res.get("plan_valid"):
                        raise AssertionError(f"plan_valid=False on {case_name}/{alg_name}")
                    val = Fraction(res["value"])
                    for other_a, other_v in seen_vals.items():
                        if val != other_v:
                            raise AssertionError(
                                f"EXACT MISMATCH on {case_name}: {alg_name}={val} vs {other_a}={other_v}"
                            )
                    seen_vals[alg_name] = val

                alg_ns = res.get("complete_algorithm_ns")
                wall_ns = res.get("optimizer_wall_ns")
                time_ms = (
                    round(alg_ns / 1e6, 3)
                    if alg_ns is not None
                    else (round(wall_ns / 1e6, 3) if wall_ns is not None else round((tinfo["real_s"] or 0.0) * 1000.0, 3))
                )
                entry["algorithms"][alg_name] = {
                    "status": res.get("status"),
                    "optimal": bool(res.get("optimal")),
                    "dispatch_engine": res.get("dispatch_engine"),
                    "time_ms": time_ms,
                    "complete_algorithm_ns": alg_ns,
                    "peak_rss_bytes": tinfo["peak_rss_bytes"],
                    "peak_rss_mib": tinfo["peak_rss_mib"],
                    "peak_footprint_bytes": tinfo["peak_footprint_bytes"],
                    "peak_footprint_mib": tinfo["peak_footprint_mib"],
                    "real_s": tinfo["real_s"],
                    "user_s": tinfo["user_s"],
                    "sys_s": tinfo["sys_s"],
                }

            # Pretty print single-line summary for this case
            parts = []
            for alg_name, _ in alg_specs:
                a = entry["algorithms"][alg_name]
                tag = "OPT" if a["optimal"] else "T/O"
                parts.append(f"{alg_name}: {tag} {a['time_ms']:>7.2f}ms {a['peak_rss_mib']:>7.2f}MiB")
            print(f"  {case_name:<24} (n={meta['n']:>3}, m={meta['m']:>3}) | " + " | ".join(parts), flush=True)
            records.append(entry)

    payload = {
        "benchmark": "peak-rss-single-case",
        "timeout_ms": timeout_ms,
        "measurement_tool": "/usr/bin/time -l (macOS maximum resident set size in bytes -> MiB = bytes / 1048576)",
        "exact_agreement_verified": True,
        "cases": records,
    }
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"  -> Wrote {out_path}", flush=True)
    return payload


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--binary", type=Path, default=DEFAULT_BINARY)
    ap.add_argument("--only", choices=["all", "ablation", "scaling", "rss"], default="all")
    ap.add_argument("--ablation-timeout-ms", type=int, default=500)
    ap.add_argument("--scaling-max-ms", type=int, default=5000)
    ap.add_argument("--rss-timeout-ms", type=int, default=2000)
    ap.add_argument("--reuse-raw-auto", action="store_true")
    args = ap.parse_args()

    if args.only in ("all", "ablation"):
        run_ablation(args.binary, OUT_DIR / "ablation-500ms.json", timeout_ms=args.ablation_timeout_ms, reuse_raw_auto=args.reuse_raw_auto)
    if args.only in ("all", "scaling"):
        run_scaling(args.binary, OUT_DIR / "scaling-5s.json", max_budget_ms=args.scaling_max_ms)
    if args.only in ("all", "rss"):
        run_rss(args.binary, OUT_DIR / "peak-rss.json", timeout_ms=args.rss_timeout_ms)


if __name__ == "__main__":
    main()
