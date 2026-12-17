"""Bounded, single-tenant ABCDF vs ABCDF+shape ablation (one process per observation)."""

import argparse
import gzip
import json
import os
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path

from strong_tree import HARD, ROOT


def cases(suite):
    paths = {
        "nr": "neumann-radke-trees/nr-trees-n20-60.jsonl.gz",
        "job": "job-113/native-inputs.jsonl.gz",
        "ceb": "ceb-pilot-49/inputs/native-inputs.jsonl.gz",
    }
    for group, path in paths.items():
        if (
            suite != "all"
            and suite != group
            and not (group == "nr" and suite == "hard-control")
        ):
            continue
        with gzip.open(ROOT / "benchmarks" / path, "rt") as stream:
            for line in stream:
                row = json.loads(line)
                (case,) = row["input"]["cases"]
                if suite == "hard-control":
                    if case["name"] == "nr-tree-n050-023":
                        for _ in range(3):
                            yield "NR50-repeat", case
                    elif case["n"] == 60 and case["name"] in HARD:
                        yield "NR60-prefix", case
                    continue
                if (
                    group == "nr"
                    and case["name"] not in HARD
                    and int(case["name"][-3:]) % 10 != 0
                ):
                    continue
                yield (f"NR{case['n']}" if group == "nr" else group.upper()), case


def run(binary, case, shape, max_probes):
    import psutil

    cmd = [
        str(binary),
        "--input",
        "-",
        "--algorithm",
        "bushy-ikkbz",
        "--bnb-features",
        "abcdf",
        "--instrument",
        "--timeout-ms",
        "500",
        "--max-probes",
        str(max_probes),
    ]
    if shape:
        cmd.append("--shape-bound")
    payload = json.dumps({"cases": [case]}, separators=(",", ":")).encode()
    done = threading.Event()
    rss_tripped = threading.Event()
    with (
        tempfile.TemporaryFile(dir=ROOT / "solver/target") as inp,
        tempfile.TemporaryFile(dir=ROOT / "solver/target") as out,
        tempfile.TemporaryFile(dir=ROOT / "solver/target") as err,
    ):
        inp.write(payload)
        inp.seek(0)
        start = time.perf_counter_ns()
        proc = subprocess.Popen(cmd, stdin=inp, stdout=out, stderr=err)
        live = psutil.Process(proc.pid)

        def guard():
            while not done.is_set():
                try:
                    if live.memory_info().rss >= 90_000_000:
                        rss_tripped.set()
                        live.kill()
                        return
                except psutil.NoSuchProcess:
                    return
                done.wait(0.005)

        observer = threading.Thread(target=guard)
        observer.start()
        try:
            _, status, usage = os.wait4(proc.pid, 0)
        finally:
            done.set()
            observer.join()
        proc.returncode = os.waitstatus_to_exitcode(status)
        elapsed = time.perf_counter_ns() - start
        rss = usage.ru_maxrss * (1 if sys.platform == "darwin" else 1024)
        if rss_tripped.is_set() or rss >= 100_000_000:
            raise MemoryError(f"{case['name']}: RSS guard tripped ({rss} bytes)")
        if proc.returncode:
            err.seek(0)
            raise RuntimeError(f"{cmd}: {proc.returncode}: {err.read()!r}")
        out.seek(0)
        (result,) = json.load(out)["results"]
    if result["case"] != case["name"] or result["status"] not in (
        "optimal",
        "timeout",
        "probe-limit",
    ):
        raise ValueError(f"unexpected result: {result}")
    if result["status"] == "optimal" and (
        not result["plan_valid"] or result["value"] is None
    ):
        raise ValueError("missing optimal witness")
    stats = result["stats"]
    return {
        "case": result["case"],
        "n": result["n"],
        "variant": "shape" if shape else "base",
        "status": result["status"],
        "value": result["value"],
        "wall_ns": elapsed,
        "algorithm_ns": result["complete_algorithm_ns"],
        "peak_rss_bytes": rss,
        **{
            key: stats[key]
            for key in (
                "probes",
                "expanded_supports",
                "cut_evaluations",
                "cardinality_oracle_calls",
                "shape_bound_used",
                "shape_bound_root_proper",
            )
        },
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument(
        "--suite", choices=("all", "nr", "job", "ceb", "hard-control"), default="all"
    )
    parser.add_argument(
        "--binary", type=Path, default=ROOT / "solver/target/release/exactjoin"
    )
    args = parser.parse_args()
    with args.output.open("w") as handle:
        for i, (group, case) in enumerate(cases(args.suite)):
            pair = []
            for shape in (False, True) if i % 2 == 0 else (True, False):
                max_probes = 256 if group == "NR60-prefix" else 100_000
                value = run(args.binary, case, shape, max_probes)
                pair.append(value)
                print(
                    json.dumps({"group": group, **value}, separators=(",", ":")),
                    file=handle,
                    flush=True,
                )
            if (
                pair[0]["value"] is not None
                and pair[1]["value"] is not None
                and pair[0]["value"] != pair[1]["value"]
            ):
                raise ValueError(f"optimum mismatch: {case['name']}")


if __name__ == "__main__":
    main()
