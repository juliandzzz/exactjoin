#!/usr/bin/env python3
"""Run paired, uninstrumented timings and a separate native work-counter pass."""
from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import os
import platform
import subprocess
import sys
from collections.abc import Iterator
from contextlib import ExitStack, contextmanager
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
PROTOCOL = "qj-r169"
TIMING_FIELDS = (
    "complete_algorithm_ns",
    "complete_algorithm_with_teardown_ns",
    "state_initialization_ns",
    "search_core_ns",
    "reconstruction_ns",
    "teardown_ns",
)
BF_COUNTERS = {
    "settled_states": "supports_settled",
    "expanded_states": "bitmap_queries",
    "legal_transitions": "legal_pairs_generated",
    "heap_pushes": "heap_pushes",
    "heap_pops": "heap_pops",
    "stale_heap_pops": "stale_heap_pops",
    "cardinality_lookups": "cardinality_evaluations",
    "bitmap_word_operations": "bitmap_word_operations",
}
DP_COUNTERS = {
    "supports_enumerated": "connected_support_count",
    "retained_states": "dp_states_retained",
    "legal_transitions": "legal_pairs_generated",
    "cardinality_lookups": "cardinality_evaluations",
    "pair_generation_calls": "pair_generation_calls",
    "csg_recursive_calls": "csg_recursive_calls",
    "cmp_recursive_calls": "cmp_recursive_calls",
    "dp_updates": "dp_updates",
}
PARTITION_COUNTERS = {
    "settled_states": "partitions_settled",
    "expanded_states": "partitions_expanded",
    "retained_states": "unique_partition_states_reached",
    "legal_transitions": "successors_generated",
    "heap_pushes": "heap_pushes",
    "heap_pops": "heap_pops",
    "stale_heap_pops": "stale_heap_pops",
    "cardinality_lookups": "cardinality_value_queries",
    "duplicate_successors": "duplicate_successors",
}


@dataclass(frozen=True)
class Variant:
    name: str
    algorithm: str
    counters: dict[str, str]
    backend: str | None = None
    nested_counters: bool = True

    def command(self, binary: Path, timeout_ms: int, instrument: bool) -> list[str]:
        argv = [str(binary), "--input", "-", "--algorithm", self.algorithm,
                "--timeout-ms", str(timeout_ms)]
        if self.backend is not None:
            argv.extend(["--support-state", self.backend])
        if instrument:
            argv.append("--instrument")
        return argv


VARIANTS = (
    Variant("bf-dense", "bf-bitmap-desc-size", BF_COUNTERS, "dense"),
    Variant("bf-hashmap", "bf-bitmap-desc-size", BF_COUNTERS, "hashmap"),
    Variant("dpccp", "dpccp", DP_COUNTERS, nested_counters=False),
    Variant("partition-bu0", "partition-bu0", {
        **PARTITION_COUNTERS, "crossing_edge_tests": "crossing_edge_tests",
    }),
    Variant("partition-tdsum", "partition-tdsum", {
        **PARTITION_COUNTERS,
        "connected_subsets_examined": "connected_subsets_examined",
        "heuristic_support_terms": "heuristic_support_terms",
    }),
)


@dataclass(frozen=True)
class Query:
    query_id: str
    case: str
    n: int
    m: int
    request: bytes


class Solver:
    """One fixed configuration, one outstanding request at a time."""

    def __init__(self, process: subprocess.Popen[bytes], variant: Variant):
        self.process = process
        self.variant = variant
        self.request_index = 0

    def receive(self, event: str) -> dict[str, Any]:
        assert self.process.stdout is not None
        line = self.process.stdout.readline()
        if not line:
            raise RuntimeError(f"{self.variant.name}: EOF waiting for {event}")
        message = json.loads(line)
        if message.get("protocol") != PROTOCOL or message.get("event") != event:
            raise RuntimeError(f"{self.variant.name}: invalid {event} message {message!r}")
        return message

    def solve(self, query: Query) -> dict[str, Any]:
        assert self.process.stdin is not None
        self.process.stdin.write(query.request)
        self.process.stdin.flush()
        response = self.receive("response")
        if response.get("request_index") != self.request_index:
            raise RuntimeError(f"{self.variant.name}: out-of-order response")
        self.request_index += 1
        if "error" in response:
            raise RuntimeError(f"{query.query_id}/{self.variant.name}: {response['error']}")
        [result] = response["payload"]["results"]
        if (result["case"], result["n"], result["m"]) != (query.case, query.n, query.m):
            raise RuntimeError(f"{query.query_id}/{self.variant.name}: response case mismatch")
        return result


@contextmanager
def persistent_solver(
    variant: Variant, binary: Path, timeout_ms: int, instrument: bool
) -> Iterator[Solver]:
    argv = variant.command(binary, timeout_ms, instrument)
    env = {**os.environ, "QJ_R169_PERSISTENT_STDIN": "1"}
    with subprocess.Popen(argv, env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        assert proc.stdin is not None
        solver = Solver(proc, variant)
        try:
            ready = solver.receive("ready")
            if ready.get("format_version") != 1:
                raise RuntimeError(f"{variant.name}: unsupported format version")
            yield solver
            proc.stdin.close()
            if proc.wait(timeout=10) != 0:
                raise subprocess.CalledProcessError(proc.returncode, argv)
        finally:
            if proc.poll() is None:
                proc.kill()
                proc.wait()


def read_queries(path: Path) -> list[Query]:
    open_input = gzip.open if path.suffix == ".gz" else open
    queries = []
    seen = set()
    with open_input(path, "rt", encoding="utf-8") as source:
        for line in source:
            item = json.loads(line)
            request = item["input"] if "input" in item else item
            [case] = request["cases"]
            query_id = item.get("query_id", case["name"])
            if query_id in seen:
                raise ValueError(f"{path}: duplicate query {query_id!r}")
            seen.add(query_id)
            wire = json.dumps(request, separators=(",", ":")).encode() + b"\n"
            queries.append(Query(query_id, case["name"], case["n"], case["m"], wire))
    if not queries:
        raise ValueError(f"{path}: no queries")
    return queries


def checked_result(
    query: Query, solver: Solver, instrument: bool, reference: dict[str, tuple[Fraction, str]]
) -> tuple[dict[str, Any], dict[str, Any]]:
    native = solver.solve(query)
    variant = solver.variant
    label = f"{query.query_id}/{variant.name}"
    if native["counters_instrumented"] is not instrument:
        raise RuntimeError(f"{label}: unexpected counters_instrumented flag")
    status = native["status"]
    result = {"status": status, "value": native.get("value")}
    if variant.backend is not None:
        if native["support_state_requested"] != variant.backend:
            raise RuntimeError(f"{label}: requested backend mismatch")
        result["backend"] = native["support_state_backend"]
        result["backend_fallback"] = native["support_state_fallback_reason"]
    if status == "timeout":
        if native["optimal"] is not False or result["value"] is not None:
            raise RuntimeError(f"{label}: invalid timeout result")
    elif status == "optimal" and native["optimal"] is True and native["plan_valid"] is True:
        value = result["value"]
        if not isinstance(value, str):
            raise RuntimeError(f"{label}: missing exact value string")
        exact_value = Fraction(value)
        expected, expected_source = reference.setdefault(query.query_id, (exact_value, label))
        if exact_value != expected:
            raise RuntimeError(f"{label}: exact optimum {exact_value} != {expected} ({expected_source})")
    else:
        raise RuntimeError(f"{label}: unexpected solver status {status!r}")
    return result, native


def timing_fields(native: dict[str, Any]) -> dict[str, int | None]:
    timing = {field: native[field] for field in TIMING_FIELDS}
    for value in timing.values():
        if value is not None and (type(value) is not int or value < 0):
            raise RuntimeError(f"invalid timing scalar: {value!r}")
    if native["status"] == "optimal":
        if any(value is None for value in timing.values()):
            raise RuntimeError("completed algorithm missing a timing field")
        if timing["complete_algorithm_with_teardown_ns"] != (
            timing["complete_algorithm_ns"] + timing["teardown_ns"]
        ):
            raise RuntimeError("inconsistent teardown timing")
    elif any(timing[field] is not None for field in (
        "complete_algorithm_ns", "complete_algorithm_with_teardown_ns", "reconstruction_ns",
    )):
        raise RuntimeError("timeout carries completed algorithm timing")
    return timing


def work_fields(native: dict[str, Any], variant: Variant) -> dict[str, int | None]:
    stats = native["stats"] if variant.nested_counters else native
    counts = {name: stats[source] for name, source in variant.counters.items()}
    for name, value in counts.items():
        if name == "expanded_states" and value is None and native["n"] == 1:
            counts[name] = 0  # Best-First does not create its bitmap index for a singleton.
        elif value is not None and (type(value) is not int or value < 0):
            raise RuntimeError(f"invalid work count {name}: {value!r}")
    return counts


def run_pass(
    queries: list[Query], rows: list[dict[str, Any]], args: argparse.Namespace,
    instrument: bool, reference: dict[str, tuple[Fraction, str]],
) -> None:
    with ExitStack() as stack:
        solvers = [stack.enter_context(persistent_solver(
            variant, args.binary, args.timeout_ms, instrument,
        )) for variant in VARIANTS]
        count = len(solvers)
        for index, (query, row) in enumerate(zip(queries, rows)):
            rounds = 1 if instrument else args.warmups + args.repetitions
            for repetition in range(rounds):
                offset = (index + (0 if instrument else repetition - args.warmups)) % count
                for solver in solvers[offset:] + solvers[:offset]:
                    result, native = checked_result(query, solver, instrument, reference)
                    variant = solver.variant
                    if instrument:
                        result["counts"] = work_fields(native, variant)
                        row["work"][variant.name] = result
                    elif repetition < args.warmups:
                        row["warmup"][variant.name].append(result)
                    else:
                        result["timings_ns"] = timing_fields(native)
                        row["timing"][variant.name].append(result)
            if (index + 1) % 10 == 0 or index + 1 == len(queries):
                stage = "work" if instrument else "timing"
                print(f"{stage}: {index + 1}/{len(queries)} ({query.query_id})",
                      file=sys.stderr, flush=True)


def benchmark(path: Path, args: argparse.Namespace) -> dict[str, Any]:
    queries = read_queries(path)
    print(f"{path}: {len(queries)} queries", file=sys.stderr, flush=True)
    rows = [
        {"query_id": q.query_id, "case": q.case, "n": q.n, "m": q.m,
         "warmup": {v.name: [] for v in VARIANTS},
         "timing": {v.name: [] for v in VARIANTS}, "work": {}}
        for q in queries
    ]
    reference: dict[str, tuple[Fraction, str]] = {}
    run_pass(queries, rows, args, False, reference)
    run_pass(queries, rows, args, True, reference)
    for q, row in zip(queries, rows):
        row["agreed_value"] = str(reference[q.query_id][0]) if q.query_id in reference else None
    return {"input": str(path), "sha256": sha256(path), "queries": rows}


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as source:
        for chunk in iter(lambda: source.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", nargs="+", type=Path, help="frozen native JSONL[.gz] envelope(s)")
    parser.add_argument("--binary", type=Path, default=ROOT / "solver/target/release/exactjoin")
    parser.add_argument("--output", type=Path, required=True, help="write raw timings and work counts")
    parser.add_argument("--warmups", type=int, default=1)
    parser.add_argument("--repetitions", type=int, default=5)
    parser.add_argument("--timeout-ms", type=int, default=5000)
    args = parser.parse_args()
    if args.warmups < 1 or args.repetitions < 2 or args.timeout_ms < 1:
        parser.error("require at least one warm-up, two repetitions, and a positive timeout")
    args.binary = args.binary.resolve(strict=True)
    report = {
        "format_version": 1,
        "platform": platform.platform(),
        "python": platform.python_version(),
        "binary_sha256": sha256(args.binary),
        "warmups": args.warmups,
        "repetitions": args.repetitions,
        "timeout_ms": args.timeout_ms,
        "commands": {
            stage: {v.name: v.command(args.binary, args.timeout_ms, instrument) for v in VARIANTS}
            for stage, instrument in (("timing", False), ("work", True))
        },
        "workloads": [benchmark(path, args) for path in args.inputs],
    }
    with args.output.open("w", encoding="utf-8") as output:
        json.dump(report, output, separators=(",", ":"))
        output.write("\n")


if __name__ == "__main__":
    main()
