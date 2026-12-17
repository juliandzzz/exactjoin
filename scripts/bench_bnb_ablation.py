"""Run fixed probe-budget BushyIKKBZ ablations on the frozen 592-case corpus."""

from __future__ import annotations

import argparse
import gzip
import io
import json
import os
import subprocess
from collections import Counter
from collections.abc import Generator, Iterator
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from fractions import Fraction
from pathlib import Path
from typing import IO

from bench_suite_io import read_suite

ROOT = Path(__file__).resolve().parents[1]
BINARY = ROOT / "solver/target/release/exactjoin"
FEATURES = "abcdef"
FULL = "all"
CORE = (FULL, "legacy", "none", "a", "ab", "abc", "abcd") + tuple(
    FEATURES.replace(letter, "") for letter in FEATURES
)
COUNTERS = (
    "probes",
    "expanded_supports",
    "cardinality_oracle_calls",
    "cut_evaluations",
)
SUITE_FILES = (
    "neumann-radke-trees/nr-trees-n20-60.jsonl.gz",
    "qgrael-stress/stress-suite.jsonl.gz",
    "sqlite-select5/select5-trees.jsonl.gz",
)
WORKLOAD_SIZES = {
    **{f"NR{n}": 100 for n in range(20, 61, 10)},
    "QG-star": 48,
    "QG-snowflake": 32,
    "SQLite64": 12,
}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=BINARY)
    parser.add_argument("--max-probes", type=positive_int, required=True)
    parser.add_argument(
        "--out", type=Path, required=True, help="directory of per-mask gzip files"
    )
    parser.add_argument("--jobs", type=positive_int, default=1)
    parser.add_argument("--sample-per-workload", type=positive_int)
    parser.add_argument(
        "masks",
        nargs="*",
        type=parse_mask,
        help="default: cumulative + leave-one-out + legacy",
    )
    args = parser.parse_args()
    masks = tuple(dict.fromkeys(args.masks or CORE))
    cases = load_corpus(args.sample_per_workload)
    args.out.mkdir(parents=True, exist_ok=True)
    with ThreadPoolExecutor(max_workers=args.jobs) as executor:
        runs = [
            executor.submit(
                run_mask, args.binary.resolve(), mask, args.max_probes, args.out, cases
            )
            for mask in masks
        ]
        for run in runs:
            run.result()


def positive_int(text: str) -> int:
    n = int(text)
    if n < 1:
        raise argparse.ArgumentTypeError("expected a positive integer")
    return n


def parse_mask(text: str) -> str:
    if text in {"none", "all", "legacy"}:
        return text
    selected = set(text)
    if not selected or selected - set(FEATURES) or len(selected) != len(text):
        raise argparse.ArgumentTypeError(
            "expected distinct letters abcdef, none, all, or legacy"
        )
    return FULL if len(selected) == len(FEATURES) else "".join(sorted(selected))


def load_corpus(sample: int | None = None) -> list[tuple[str, dict]]:
    groups = {name: [] for name in WORKLOAD_SIZES}
    for suite in SUITE_FILES:
        for case in read_suite(ROOT / "benchmarks" / suite):
            if suite == SUITE_FILES[0]:
                group = f"NR{case['n']}"
            elif suite == SUITE_FILES[1]:
                group = f"QG-{case['name'].split('-')[1]}"
            else:
                group = f"SQLite{case['n']}"
            if group in groups:
                groups[group].append(case)
    actual_sizes = {name: len(cases) for name, cases in groups.items()}
    if actual_sizes != WORKLOAD_SIZES:
        raise ValueError(f"frozen corpus count changed: {actual_sizes!r}")
    return [
        (group, case)
        for group, cases in groups.items()
        for case in sampled_cases(cases, sample)
    ]


def sampled_cases(cases: list[dict], sample: int | None) -> Iterator[dict]:
    if sample is None or sample >= len(cases):
        yield from cases
    else:
        for i in range(sample):
            yield cases[(2 * i + 1) * len(cases) // (2 * sample)]


def solver_command(binary: Path, mask: str, cap: int) -> list[str]:
    cmd = [
        str(binary),
        "--input",
        "-",
        "--algorithm",
        "bushy-ikkbz",
        "--instrument",
        "--max-probes",
        str(cap),
    ]
    if mask != "legacy":
        # The frozen A–F experiment must not silently enable later mechanisms.
        cmd.extend(["--bnb-features", FEATURES if mask == FULL else mask])
    return cmd


def run_mask(
    binary: Path, mask: str, cap: int, output: Path, cases: list[tuple[str, dict]]
) -> None:
    cmd = solver_command(binary, mask, cap)
    counts: Counter[str] = Counter()
    output_path = output / f"{mask}.jsonl.gz"
    partial = output_path.with_suffix(".partial")
    with encoded_output(partial) as handle, solver_worker(cmd) as (request, response):
        for workload, case in cases:
            request.write(json.dumps({"cases": [case]}, separators=(",", ":")) + "\n")
            request.flush()
            envelope = read_response(response)
            if "error" in envelope:
                raise RuntimeError(f"{mask} {case['name']}: {envelope['error']}")
            (result,) = envelope["payload"]["results"]
            row = measurement(mask, cap, workload, case, result)
            counts[row["status"]] += 1
            handle.write(json.dumps(row, separators=(",", ":")) + "\n")
    partial.replace(output_path)
    print(f"{mask}: {dict(counts)} -> {output_path}", flush=True)


@contextmanager
def encoded_output(path: Path) -> Generator[io.TextIOWrapper]:
    with (
        path.open("xb") as raw,
        gzip.GzipFile(filename="", fileobj=raw, mode="wb", mtime=0) as compressed,
        io.TextIOWrapper(compressed, encoding="utf-8") as handle,
    ):
        yield handle


@contextmanager
def solver_worker(cmd: list[str]) -> Generator[tuple[IO[str], IO[str]]]:
    with subprocess.Popen(
        cmd,
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        encoding="utf-8",
        env={**os.environ, "QJ_R169_PERSISTENT_STDIN": "1"},
    ) as worker:
        request, response = worker.stdin, worker.stdout
        assert request is not None and response is not None
        try:
            ready = read_response(response)
            if ready.get("event") != "ready":
                raise RuntimeError(f"unexpected worker greeting: {ready!r}")
            yield request, response
        except BaseException:
            if worker.poll() is None:
                worker.kill()
            raise
        else:
            request.close()
            if code := worker.wait():
                raise subprocess.CalledProcessError(code, cmd)


def read_response(response: IO[str]) -> dict:
    line = response.readline()
    if not line:
        raise RuntimeError("solver exited without a response")
    return json.loads(line)


def measurement(mask: str, cap: int, workload: str, case: dict, result: dict) -> dict:
    if result["case"] != case["name"] or result["n"] != case["n"]:
        raise RuntimeError(f"worker returned wrong case for {case['name']}")
    status, stats = result["status"], result["stats"]
    probes = stats["probes"]
    cost = None
    if status == "optimal" and result["plan_valid"] and 0 <= probes <= cap:
        cost = str(Fraction(result["value"]))
    elif status != "probe-limit" or probes != cap or result["value"] is not None:
        raise RuntimeError(
            f"{mask} {case['name']}: unexpected status/work: {status}, {probes}"
        )
    return {
        "mask": mask,
        "max_probes": cap,
        "workload": workload,
        "case": case["name"],
        "n": case["n"],
        "status": status,
        "opt_cost": cost,
        "initial_incumbent": stats["initial_incumbent"],
        **{counter: stats[counter] for counter in COUNTERS},
    }


if __name__ == "__main__":
    main()
