#!/usr/bin/env python3
"""Paired algorithm-only comparison on the frozen QJ-R166 49-query workload."""
from __future__ import annotations

import datetime as dt
import hashlib
import importlib.util
import json
import os
import platform
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[2]
TMP_ROOT = Path("/var/tmp")
CONFIGS = ("N-R172", "M-BU0", "M-TDS")
PAIRS = 5
WARMUPS = 5
TIMED_REQUESTS = 5
PROCESS_TIMEOUT_S = 120.0
MUTABLE_COMMIT = "1a4e8bd328d52d7943e70c6c3bfab90125102f49"
MUTABLE_TREE = "87e78f34716c976afe1ae8972e072a64f3aae55b"
NATIVE_OVERLAYS = [
    "analysis/qj-r167/native_diagnostic.patch",
    "analysis/qj-r169/native_persistent.patch",
    "analysis/qj-r170/native_optimized.patch",
    "analysis/qj-r171/backend_policy.patch",
    "analysis/qj-r172/preparation_optimized.patch",
    "analysis/qj-r174/native_algorithm_timing.patch",
]
MUTABLE_PATCHES = (
    "analysis/qj-r139/external/mutable_v0.0.225_local.patch",
    "analysis/qj-r167/mutable_diagnostic.patch",
    "analysis/qj-r168/mutable_diagnostic.patch",
    "analysis/qj-r174/mutable_algorithm_timing.patch",
)


def import_module(path: Path, name: str) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"cannot import helper module {path}")
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


r173 = import_module(ROOT / "analysis/qj-r173/run_experiment.py", "qjr174_r173_helpers")
r170 = r173.r170
r169 = r173.r169
r169.validate_native_payload = r173.validate_native_payload
r169.validate_mutable_select = r173.validate_mutable_select


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as source:
        for chunk in iter(lambda: source.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def write_json(path: Path, value: Any) -> None:
    with path.open("x", encoding="utf-8") as target:
        json.dump(value, target, ensure_ascii=False, sort_keys=True, indent=2, allow_nan=False)
        target.write("\n")


def write_jsonl(stream: Any, value: dict[str, Any]) -> None:
    stream.write(json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":")) + "\n")
    stream.flush()


def validate_mutable_source(source: Path, binary: Path) -> dict[str, Any]:
    if not source.is_dir():
        raise FileNotFoundError(f"Mutable source checkout does not exist: {source}")
    commit = r173.run_checked(["git", "-C", str(source), "rev-parse", "HEAD"])
    tree = r173.run_checked(["git", "-C", str(source), "rev-parse", "HEAD^{tree}"])
    if (commit, tree) != (MUTABLE_COMMIT, MUTABLE_TREE):
        raise ValueError(f"unexpected Mutable source revision: {commit} {tree}")
    if not binary.is_file() or not os.access(binary, os.X_OK):
        raise FileNotFoundError(f"Mutable executable is missing or not executable: {binary}")
    patches = [{"path": rel, "sha256": sha256_file(ROOT / rel)} for rel in MUTABLE_PATCHES]
    status = r173.run_checked(["git", "-C", str(source), "status", "--short"])
    return {
        "source_checkout": str(source),
        "commit": commit,
        "tree": tree,
        "patches": patches,
        "patched_worktree_status": status.splitlines(),
        "binary": str(binary),
        "binary_sha256": sha256_file(binary),
        "version_reference": "Mutable v0.0.225",
        "build_flags_required": ["QJ_R167_DIAGNOSTICS", "COUNTERS", "QJ_R174_ALG_TIMING"],
    }


def rotate_order(query_index: int, round_index: int) -> list[str]:
    offset = (query_index + round_index - 1) % len(CONFIGS)
    return [*CONFIGS[offset:], *CONFIGS[:offset]]


def run_session(configuration: str, record: dict[str, Any], round_index: int,
                native_binary: Path, mutable_binary: Path) -> dict[str, Any]:
    if configuration == "N-R172":
        session = r169.native_session(native_binary, record, {}, round_index)
    else:
        session = r169.mutable_session(mutable_binary, configuration, record, {}, round_index)
    session["configuration"] = configuration
    if session.get("warmup_count") != WARMUPS or session.get("timed_request_count") != TIMED_REQUESTS:
        raise ValueError(f"{record['query_id']}/{configuration}: request counts violate the fixed protocol")
    if configuration == "N-R172":
        requests = [*session["warmups"], *session["timed"]]
        for request in requests:
            phases = request["internal_phase_ns"]["solver_result_phase_ns"]
            if not isinstance(phases.get("complete_algorithm_ns"), int):
                raise ValueError(f"{record['query_id']}: Native complete algorithm timer missing")
            if not isinstance(phases.get("search_core_ns"), int):
                raise ValueError(f"{record['query_id']}: Native search-core timer missing")
    else:
        for request in [*session["warmups"], *session["timed"]]:
            optimizer = next((event for event in request["events"] if event.get("event") == "optimizer"), None)
            astar = next((event for event in request["events"] if event.get("event") == "astar"), None)
            required_optimizer = ("plan_table_init_ns", "source_state_seed_ns",
                                  "join_order_enumeration_ns", "join_plan_build_ns")
            if optimizer is None or any(key not in optimizer for key in required_optimizer):
                raise ValueError(f"{record['query_id']}/{configuration}: Mutable algorithm phase timers missing")
            if astar is None or "search_ns" not in astar:
                raise ValueError(f"{record['query_id']}/{configuration}: Mutable search-core timer missing")
    return session


def build_provenance(native_binary: Path, native_build: list[dict[str, Any]], mutable: dict[str, Any],
                     records: list[dict[str, Any]], manifest: dict[str, Any], protocol: dict[str, Any],
                     selection: dict[str, Any], runner_path: Path) -> dict[str, Any]:
    native_source_hash, native_source_file_count = r173.sha256_tree(ROOT / "analysis/qj-r154/rust")
    return {
        "schema_version": 1,
        "task": "QJ-R174",
        "created_at_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "repository": {
            "root": str(ROOT),
            "branch": r173.run_checked(["git", "-C", str(ROOT), "branch", "--show-current"]),
            "head": r173.run_checked(["git", "-C", str(ROOT), "rev-parse", "HEAD"]),
        },
        "frozen_workload": {
            "pilot_id": manifest["pilot_id"],
            "query_count": len(records),
            "protocol_id": protocol["protocol_id"],
            "protocol_sha256": sha256_file(ROOT / "analysis/qj-r166/protocol.json"),
            "manifest_sha256": sha256_file(ROOT / "analysis/qj-r166/frozen/manifest.json"),
            "selection_sha256": sha256_file(ROOT / "analysis/qj-r166/frozen/selection.json"),
            "validation_sha256": sha256_file(ROOT / "analysis/qj-r166/frozen/validation.jsonl"),
            "native_inputs_sha256": sha256_file(ROOT / "analysis/qj-r166/frozen/inputs/native-inputs.jsonl.gz"),
            "selection_seed": selection["seed"],
        },
        "native_base": {
            "source_tree": "analysis/qj-r154/rust",
            "source_revision": r173.run_checked(["git", "-C", str(ROOT), "rev-parse", "HEAD"]),
            "source_file_count": native_source_file_count,
            "source_files_sha256": native_source_hash,
            "overlays_in_order": [{"path": rel, "sha256": sha256_file(ROOT / rel)}
                                  for rel in NATIVE_OVERLAYS],
            "R172_overlay_sha256_current": sha256_file(ROOT / "analysis/qj-r172/preparation_optimized.patch"),
            "R172_measured_overlay_sha256": "4eb98ddfad17009a9c70827e0ecf87dd654ff09c63cc395cf794cb8841bc45e3",
        },
        "native_builds": {"N-R172": native_build},
        "Native": {
            "binary": str(native_binary),
            "binary_sha256": sha256_file(native_binary),
            "configuration": "N-R172 (bf-bitmap-desc-size, early-stop, Dense support state)",
        },
        "Mutable": mutable,
        "toolchain": {
            "python": sys.version,
            "platform": platform.platform(),
            "rustc": r173.run_checked(["rustc", "--version"]),
            "cargo": r173.run_checked(["cargo", "--version"]),
            "clang": r173.run_checked(["clang", "--version"]).splitlines()[0],
            "clangxx": r173.run_checked(["clang++", "--version"]).splitlines()[0],
            "cmake": r173.run_checked(["cmake", "--version"]).splitlines()[0],
            "ninja": r173.run_checked(["ninja", "--version"]),
        },
        "runner": {"path": str(runner_path.relative_to(ROOT)), "sha256": sha256_file(runner_path)},
        "protocol": {
            "configurations": list(CONFIGS),
            "paired_sessions_per_query_configuration": PAIRS,
            "warmups_per_session": WARMUPS,
            "timed_requests_per_session": TIMED_REQUESTS,
            "expected_sessions": len(records) * len(CONFIGS) * PAIRS,
            "expected_timed_requests": len(records) * len(CONFIGS) * PAIRS * TIMED_REQUESTS,
            "order_rotation": "rotate [N-R172,M-BU0,M-TDS] by (query_index + round_index - 1) mod 3",
            "primary_measure": "per-request internal complete algorithm time; session median of five timed requests; paired by query and session round",
            "search_core_diagnostic": "Native search_core_ns; Mutable QJ_R167_DIAG event=astar search_ns",
            "parent_request_latency": "retained as diagnostic only; not used for solver speed comparisons",
            "process_per_query_configuration_session": True,
            "process_startup_and_shutdown_excluded": True,
            "mutable_schema_setup_excluded": True,
            "native_flags": ["--algorithm bf-bitmap-desc-size", "--early-stop true", "--support-state dense", "--phase-counters"],
            "mutable_configs": {
                "M-BU0": "BottomUpComplete + zero + AStar",
                "M-TDS": "TopDownComplete + sum + AStar",
            },
        },
    }


def run_campaign(args: Any) -> None:
    results_dir = args.results_dir.resolve()
    output_names = ("sessions.jsonl", "provenance.json", "run_metadata.json", "smoke_checks.json",
                    "query_features.json")
    existing = [str(results_dir / name) for name in output_names if (results_dir / name).exists()]
    if existing:
        raise FileExistsError("refusing to overwrite R174 outputs: " + ", ".join(existing))
    protocol, manifest, records, selection = r173.load_frozen_workload()
    if len(records) != 49 or manifest.get("population_count") != 49:
        raise ValueError("R174 requires exactly the frozen 49-query R166 pilot")
    features = [r173.query_features(record) for record in records]
    mutable_source = args.mutable_source.resolve()
    mutable_binary = args.mutable_binary.resolve()
    mutable = validate_mutable_source(mutable_source, mutable_binary)

    build_root = Path(tempfile.mkdtemp(prefix="qj-r174-native-build-", dir=TMP_ROOT))
    native_binary, native_build = r170.build_native(
        build_root, "n-r172-algorithm-timing", NATIVE_OVERLAYS, run_tests=True
    )
    provenance = build_provenance(native_binary, native_build, mutable, records, manifest,
                                  protocol, selection, Path(__file__).resolve())
    results_dir.mkdir(parents=True, exist_ok=True)
    write_json(results_dir / "provenance.json", provenance)
    write_json(results_dir / "query_features.json", {"schema_version": 1, "queries": features})
    write_json(results_dir / "run_metadata.json", {
        "schema_version": 1,
        "task": "QJ-R174",
        "query_ids": [record["query_id"] for record in records],
        "configurations": list(CONFIGS),
        "paired_sessions_per_query": PAIRS,
        "warmups_per_session": WARMUPS,
        "timed_requests_per_session": TIMED_REQUESTS,
        "expected_session_count": len(records) * len(CONFIGS) * PAIRS,
        "expected_timed_request_count": len(records) * len(CONFIGS) * PAIRS * TIMED_REQUESTS,
        "expected_warmup_request_count": len(records) * len(CONFIGS) * PAIRS * WARMUPS,
        "order_rotation": "rotate [N-R172,M-BU0,M-TDS] by (query_index + round_index - 1) mod 3",
        "primary_measure": "internal complete-algorithm ns, summarized as the median of five timed requests per paired session",
        "diagnostics": ["search-core time", "existing per-solver counters", "parent request latency"],
    })

    failures: list[dict[str, Any]] = []
    total = 0
    with (results_dir / "sessions.jsonl").open("x", encoding="utf-8") as output:
        for query_index, record in enumerate(records):
            query_id = record["query_id"]
            for round_index in range(1, PAIRS + 1):
                order = rotate_order(query_index, round_index)
                for configuration in order:
                    started = dt.datetime.now(dt.timezone.utc).isoformat()
                    try:
                        session = run_session(configuration, record, round_index, native_binary, mutable_binary)
                        row = {
                            "query_id": query_id, "configuration": configuration,
                            "paired_round": round_index, "configuration_order": order,
                            "session_started_at_utc": started, "status": "complete", "session": session,
                        }
                    except Exception as exc:
                        failure = {
                            "query_id": query_id, "configuration": configuration,
                            "paired_round": round_index, "error_type": type(exc).__name__,
                            "error": str(exc)[:1500],
                        }
                        failures.append(failure)
                        row = {**failure, "configuration_order": order,
                               "session_started_at_utc": started, "status": "EXECUTION_FAILURE"}
                        write_jsonl(output, row)
                        total += 1
                        raise RuntimeError(f"R174 stopped at the first failed session: {failure}") from exc
                    write_jsonl(output, row)
                    total += 1
            print(f"completed query {query_index + 1}/{len(records)}: {query_id}", flush=True)

    write_json(results_dir / "smoke_checks.json", {
        "schema_version": 1,
        "validation_method": "R165 independently validates every warmup and timed Native/Mutable result against the frozen R166 input; Fraction subset-DP oracle is checked where present",
        "algorithm_timers_required": {
            "N-R172": ["complete_algorithm_ns", "search_core_ns"],
            "M-BU0/M-TDS": ["optimizer.plan_table_init_ns", "optimizer.source_state_seed_ns",
                            "optimizer.join_order_enumeration_ns", "optimizer.join_plan_build_ns",
                            "astar.search_ns"],
        },
        "completed_sessions": total - len(failures),
        "failed_sessions": failures,
    })
    print(json.dumps({"sessions": total, "complete": total - len(failures),
                      "failures": len(failures), "results_dir": str(results_dir)}, sort_keys=True), flush=True)


def main() -> int:
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mutable-binary", type=Path,
                        default=Path("/var/tmp/qj-r174-mutable-build/bin/shell"))
    parser.add_argument("--mutable-source", type=Path,
                        default=Path("/var/tmp/qj-r174-mutable-source"))
    parser.add_argument("--results-dir", type=Path,
                        default=ROOT / "analysis/qj-r174/results")
    run_campaign(parser.parse_args())
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
