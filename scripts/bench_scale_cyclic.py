"""Run paired, serial, fresh-process exact join-order benchmarks.

Each child receives the same 500 ms solver budget. The external process cap is
500 ms plus --overhead-ms for spawn, input, and output; it is not a second solver
budget. Live RSS polling kills at 90,000,000 bytes, leaving margin below the
100,000,000-byte target. Polling is not a hard memory cap; wait4 records the
kernel high-water mark even after a kill. A run reaching the guard threshold,
including one detected only by wait4, is censored as a resource_limit.

Examples (run from the checkout, with independent release binaries):
  python3 -B scripts/bench_scale_cyclic.py inventory
  python3 -B scripts/bench_scale_cyclic.py run --phase history \
      --baseline /path/to/old --candidate /path/to/new --ledger /path/to/raw.jsonl
  python3 -B scripts/bench_scale_cyclic.py run --phase wide \
      --candidate /path/to/new --ledger /path/to/raw.jsonl
  python3 -B scripts/bench_scale_cyclic.py summarize --ledger /path/to/raw.jsonl

Rerun the same command to resume. Each complete ledger row counts as an attempt,
including censored runs. Use a new ledger to replicate or change the protocol.
Instrumentation is on by default for probe counts; --no-instrument gives an
independent timing run. The report never treats timeouts as completion times.
"""

from __future__ import annotations

import argparse
import ctypes
import errno
import fcntl
import fnmatch
import hashlib
import json
import os
import platform
import select
import signal
import statistics
import sys
import tempfile
import time
from collections import Counter, defaultdict
from collections.abc import Callable, Generator
from contextlib import closing, contextmanager
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any, BinaryIO

from bench_suite_io import (
    SUITE_ROOT,
    number_string,
    parse_number,
    read_suite,
    validate_case,
)
from validate_native import crosses

SOLVER_MS = 500
RSS_GUARD_BYTES = 90_000_000
RSS_TARGET_BYTES = 100_000_000
RSS_POLL_NS = 1_000_000
NS_PER_MS = 1_000_000
NS_PER_SECOND = 1_000_000_000
OUTPUT_LIMIT = 1_000_000
STDERR_LIMIT = 16_384
LEDGER_VERSION = 1
DEFAULT_PHASES = ("history", "wide", "cyclic", "wings")
PHASES = (*DEFAULT_PHASES, "boundary")


@dataclass(frozen=True)
class Variant:
    key: str
    algorithm: str
    flags: tuple[str, ...] = ()
    binary_role: str = "candidate"

    @property
    def result_algorithm(self) -> str:
        return {
            "dpccp": "corrected-csg-cmp-dpccp",
            "bf-bitmap-desc-size": "best-first-support-bitmap-desc-size",
        }.get(self.algorithm, self.algorithm)


BASELINE = Variant("baseline", "bushy-ikkbz", binary_role="baseline")
BUSHY = Variant("default", "bushy-ikkbz")
SHAPE = Variant("shape", "bushy-ikkbz", ("--shape-bound",))
SUPPORT = Variant("support-bnb", "support-bnb")
LOCAL = Variant("cyclic-bnb-local", "cyclic-bnb-local")
DPCCP = Variant("dpccp", "dpccp")
BF = Variant("bf-bitmap-desc-size", "bf-bitmap-desc-size")
CYCLIC = Variant("cyclic-bnb", "cyclic-bnb")
BUSHY_WINGS = Variant("bushy-wings", "bushy-ikkbz", ("--cyclic-wings",))
CYCLIC_WINGS = Variant("cyclic-wings", "cyclic-bnb", ("--cyclic-wings",))
WING_VARIANTS = (BUSHY, BUSHY_WINGS, CYCLIC, CYCLIC_WINGS)
WING_PAIRS = ((BUSHY, BUSHY_WINGS), (CYCLIC, CYCLIC_WINGS))
PHASE_VARIANTS = {
    "history": (BASELINE, BUSHY),
    "wide": (BUSHY, SHAPE),
    "cyclic": (SUPPORT, LOCAL, DPCCP, BF),
    "wings": (*WING_VARIANTS, DPCCP, BF),
    "boundary": (BUSHY,),
}
VARIANT_KEYS = tuple(sorted({variant.key for variants in PHASE_VARIANTS.values() for variant in variants}))
PAIRS = {
    "history": ((BASELINE, BUSHY),),
    "wide": ((BUSHY, SHAPE),),
    "cyclic": ((SUPPORT, LOCAL), (DPCCP, LOCAL), (BF, LOCAL), *WING_PAIRS),
    "wings": (*WING_PAIRS, (DPCCP, BUSHY_WINGS), (BF, BUSHY_WINGS)),
    "boundary": (),
}

# Expected totals are from the frozen files, not from assumptions about their labels.
SOURCES = {
    "NR20-60": ("neumann-radke-trees/nr-trees-n20-60.jsonl.gz", 500, 0),
    "NR70-100": ("neumann-radke-trees/nr-trees-n70-100.jsonl.gz", 400, 0),
    "JOB": ("job-113/native-inputs.jsonl.gz", 113, 111),
    "CEB": ("ceb-pilot-49/inputs/native-inputs.jsonl.gz", 49, 48),
    "LFD": ("lfd-conv-388/conv-instances.jsonl.gz", 388, 144),
    "QG": ("qgrael-stress/stress-suite.jsonl.gz", 152, 72),
}
PHASE_SUITES = {
    "history": ("NR20-60", "JOB", "CEB"),
    "wide": ("NR70-100",),
    "cyclic": ("JOB", "CEB", "LFD", "QG"),
    "wings": ("diamond-wing",),
    "boundary": ("unit-star",),
}


@dataclass(frozen=True)
class Trial:
    phase: str
    suite: str
    case: dict
    variants: tuple[Variant, ...]
    ordinal: int

    @property
    def cyclic(self) -> bool:
        return self.case["m"] >= self.case["n"]

    def key(self, variant: Variant) -> tuple[str, str, str, str]:
        return self.phase, self.suite, self.case["name"], variant.key

    def run_order(self) -> tuple[Variant, ...]:
        return self.variants if self.ordinal % 2 == 0 else self.variants[::-1]


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = parser.add_subparsers(dest="command", required=True)
    inventory = commands.add_parser("inventory", help="validate frozen counts; no solver")
    run = commands.add_parser("run", help="execute or resume a serial benchmark")
    report = commands.add_parser("summarize", help="report exact paired comparisons; no solver")
    for command in (inventory, run, report):
        command.add_argument("--phase", action="append", choices=PHASES,
                             help="repeat to select phases; default: history, wide, cyclic, wings")
        command.add_argument("--suite", action="append", choices=(*SOURCES, "diamond-wing", "unit-star"))
        command.add_argument("--case", action="append", metavar="GLOB",
                             help="filter case names; quote globs")
        command.add_argument("--variant", action="append", metavar="KEY", choices=VARIANT_KEYS,
                             help=f"repeat to select run variants: {', '.join(VARIANT_KEYS)}")
    for command in (run, report):
        command.add_argument("--ledger", type=Path, required=True)
    run.add_argument("--candidate", type=Path, required=True)
    run.add_argument("--baseline", type=Path, help="required when the baseline variant is selected")
    run.add_argument("--max-wall-seconds", type=positive_int, default=7200,
                     help="invocation budget; no launch without a full remaining process cap")
    run.add_argument("--overhead-ms", type=positive_int, default=500,
                     help="extra wall allowance for startup/input/output, not solver time")
    run.add_argument("--no-instrument", action="store_true", help="omit probe instrumentation")
    args = parser.parse_args()
    started = time.monotonic_ns()
    try:
        trials = plan_trials(args.phase or DEFAULT_PHASES, args.suite, args.case, args.variant)
        if not trials:
            raise ValueError("no selected cases")
        if args.command == "inventory":
            data = inventory_report(trials)
        elif args.command == "summarize":
            with args.ledger.open("rb") as handle:
                header, rows, _ = read_ledger(handle)
            if header is None:
                raise ValueError("ledger has no experiment header")
            data = {"experiment": header, **summarize(trials, rows)}
        else:
            data = run_matrix(trials, args, started + args.max_wall_seconds * NS_PER_SECOND)
    except KeyboardInterrupt:
        return 130
    except (OSError, ValueError, RuntimeError) as error:
        print(f"bench_scale_cyclic: {error}", file=sys.stderr)
        return 2
    print(json.dumps(data, indent=2, sort_keys=True))
    if data.get("outcome") == "interrupted":
        return 130
    return 1 if data.get("errors") else 0


def positive_int(text: str) -> int:
    value = int(text)
    if value <= 0:
        raise argparse.ArgumentTypeError("expected a positive integer")
    return value


def plan_trials(phases: tuple[str, ...] | list[str], suites: list[str] | None,
                patterns: list[str] | None, variant_keys: list[str] | None = None) -> list[Trial]:
    requested = set(variant_keys or ())
    corpus = {}
    trials = []
    for phase in PHASES:
        if phase not in phases:
            continue
        for suite in PHASE_SUITES[phase]:
            if suites and suite not in suites:
                continue
            if suite not in corpus:
                corpus[suite] = load_cases(suite)
            for index, case in enumerate(corpus[suite]):
                if patterns and not any(fnmatch.fnmatchcase(case["name"], p) for p in patterns):
                    continue
                cyclic = case["m"] >= case["n"]
                if suite == "QG" and not cyclic:
                    continue
                variants = PHASE_VARIANTS[phase]
                if phase == "cyclic" and (cyclic or suite in ("JOB", "CEB")):
                    variants += WING_VARIANTS
                if requested:
                    variants = tuple(v for v in variants if v.key in requested)
                if variants:
                    trials.append(Trial(phase, suite, case, variants, index))
    return trials


def load_cases(suite: str) -> list[dict]:
    if suite == "diamond-wing":
        cases = [diamond_wing(n)[0] for n in range(20, 101)]
    elif suite == "unit-star":
        cases = [{"name": "unit-star-n128", "n": 128, "m": 127,
                  "edges": [[0, v] for v in range(1, 128)],
                  "base_cards": ["1"] * 128, "edge_selectivities": ["1"] * 127}]
    else:
        relative, total, cyclic = SOURCES[suite]
        cases = list(read_suite(SUITE_ROOT / relative))
        counts = len(cases), sum(case["m"] >= case["n"] for case in cases)
        if counts != (total, cyclic):
            raise ValueError(f"{relative}: expected {(total, cyclic)} total/cyclic, found {counts}")
    names = {case["name"] for case in cases}
    if len(names) != len(cases):
        raise ValueError(f"{suite}: duplicate case names")
    return [validate_case(case, max_n=128) for case in cases]


def inventory_report(trials: list[Trial]) -> dict:
    groups = {}
    for trial in trials:
        group = groups.setdefault((trial.phase, trial.suite), {
            "phase": trial.phase, "suite": trial.suite, "cases": 0, "cyclic": 0,
            "source": SOURCES[trial.suite][0] if trial.suite in SOURCES else "generated",
            "cases_by_n": Counter(), "runs_by_variant": Counter(),
        })
        group["cases"] += 1
        group["cyclic"] += trial.cyclic
        group["cases_by_n"][trial.case["n"]] += 1
        group["runs_by_variant"].update(variant.key for variant in trial.variants)
    return {"groups": list(groups.values()), "planned_runs": sum(len(t.variants) for t in trials)}


class Replay:
    """Independent exact support cards and legal binary plan replay (up to n=128)."""

    def __init__(self, case: dict) -> None:
        self.n = case["n"]
        self.full = (1 << self.n) - 1
        self.adj = [0] * self.n
        for u, v in case["edges"]:
            self.adj[u] |= 1 << v
            self.adj[v] |= 1 << u
        self.table = case.get("cards")
        self.bases = [parse_number(x) for x in case.get("base_cards", [])]
        self.edge_factors = [
            ((1 << u) | (1 << v), parse_number(factor))
            for (u, v), factor in zip(case["edges"], case.get("edge_selectivities", []))
        ]
        self.floor = parse_number(case["card_floor"]) if case.get("card_floor") is not None else None

    def card(self, mask: int) -> Fraction:
        if self.table is not None:
            key = str(mask)
            if key not in self.table:
                raise ValueError(f"no table cardinality for support {key}")
            return parse_number(self.table[key])
        value = Fraction(1)
        pending = mask
        while pending:
            bit = pending & -pending
            value *= self.bases[bit.bit_length() - 1]
            pending ^= bit
        for edge, factor in self.edge_factors:
            if mask & edge == edge:
                value *= factor
        return max(value, self.floor) if self.floor is not None else value

    def plan_cost(self, plan: Any) -> Fraction:
        seen = 0

        def visit(node: Any) -> tuple[int, Fraction]:
            nonlocal seen
            if type(node) is int and 0 <= node < self.n:
                leaf = 1 << node
                if seen & leaf:
                    raise ValueError(f"duplicate plan leaf {node}")
                seen |= leaf
                return leaf, Fraction(0)
            if not isinstance(node, list) or len(node) != 2:
                raise ValueError("plan must contain only in-range integer leaves and binary joins")
            lhs, lhs_cost = visit(node[0])
            rhs, rhs_cost = visit(node[1])
            if not crosses(lhs, rhs, self.adj):
                raise ValueError("plan merge has no crossing query edge")
            parent = lhs | rhs
            return parent, lhs_cost + rhs_cost + self.card(parent)

        root, cost = visit(plan)
        if root != self.full:
            raise ValueError("plan does not cover every relation")
        return cost


def diamond_wing(n: int) -> tuple[dict, list[tuple[int, ...]]]:
    """The dyadic fixture in solver/tests/cyclic_wings.rs, with one active anchor (0)."""
    if not 4 <= n <= 128:
        raise ValueError("diamond fixture needs 4..128 relations")
    edges = [[0, 1], [1, 2], [0, 2], [1, 3], [2, 3]]
    exponents = [-5, -4, -1, -4, -2]
    blocks = []
    for parent in range(4, n, 2):
        q = 1 if parent % 4 == 0 else 2
        edges.append([0, parent])
        exponents.append(q - 16)
        if parent + 1 < n:
            edges.append([parent, parent + 1])
            exponents.append(-q - 16)
            blocks.append((parent, parent + 1))
        else:
            blocks.append((parent,))
    # Each complete twig is an ASI block of multiplier 1 (rank 0); a lone wing
    # has positive rank and is last. Equal-rank complete twigs are interchangeable.
    return {"name": f"diamond-wing-n{n:03}", "n": n, "m": len(edges), "edges": edges,
            "base_cards": ["1", "32", "16", "32"] + ["65536"] * (n - 4),
            "edge_selectivities": [number_string(Fraction(2) ** e) for e in exponents]}, blocks


def certificate(trial: Trial, replay: Replay) -> dict | None:
    if trial.suite == "unit-star":
        return {"method": "unit-cardinality", "opt_cost": str(replay.n - 1)}
    if trial.suite != "diamond-wing":
        return None
    _, blocks = diamond_wing(replay.n)
    masks = [0]
    for block in blocks:
        masks.append(masks[-1] | sum(1 << v for v in block))
    dp: dict[tuple[int, int], Fraction] = {}
    for core in range(1, 16):
        for j in range(len(masks) if core & 1 else 1):
            if j == 0 and (core & (core - 1)) == 0:
                dp[core, j] = Fraction(0)
                continue
            best = []
            full = core | masks[j]
            if j and (core, j - 1) in dp:
                rest, cost = full, dp[core, j - 1]
                for v in reversed(blocks[j - 1]):
                    cost += replay.card(rest)
                    rest ^= 1 << v
                best.append(cost)
            left = (core - 1) & core
            while left:
                right = core ^ left
                lkey = left, j if left & 1 else 0
                rkey = right, j if right & 1 else 0
                if (left < right and lkey in dp and rkey in dp
                        and crosses(left, right, replay.adj)):
                    best.append(dp[lkey] + dp[rkey] + replay.card(full))
                left = (left - 1) & core
            if best:
                dp[core, j] = min(best)
    opt = dp[15, len(blocks)]
    # Above this threshold wing preassembly can win; do not certify a restricted optimum.
    off_core = min((replay.card((1 << b[0]) | (1 << b[1])) for b in blocks if len(b) == 2),
                   default=None)
    threshold = replay.card(replay.full) + off_core if off_core is not None else None
    if threshold is not None and opt > threshold:
        raise ValueError(f"{trial.case['name']}: prefix optimum exceeds the wing threshold")
    return {"method": "diamond-wing-prefix-dp", "opt_cost": number_string(opt),
            "threshold": number_string(threshold) if threshold is not None else None, "states": len(dp)}


def run_matrix(trials: list[Trial], args: argparse.Namespace, deadline_ns: int) -> dict:
    binaries = {"candidate": binary_identity(args.candidate)}
    if any(BASELINE in trial.variants for trial in trials):
        if args.baseline is None:
            raise ValueError("history requires --baseline")
        binaries["baseline"] = binary_identity(args.baseline)
    sample_rss, rss_backend = rss_reader()
    experiment = {
        "kind": "experiment", "schema_version": LEDGER_VERSION,
        "host": {"name": platform.node(), "machine": platform.machine(),
                 "os": platform.system(), "release": platform.release(),
                 "python": platform.python_version()},
        "solver_ms": SOLVER_MS, "overhead_ms": args.overhead_ms,
        "rss_backend": rss_backend, "rss_poll_ns": RSS_POLL_NS,
        "rss_guard_bytes": RSS_GUARD_BYTES, "rss_target_bytes": RSS_TARGET_BYTES,
        "instrumented": not args.no_instrument,
    }
    args.ledger.parent.mkdir(parents=True, exist_ok=True)
    with args.ledger.open("a+b") as handle:
        fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
        header, rows, valid_end = read_ledger(handle)
        if header is not None and header != experiment:
            raise ValueError("ledger protocol or host changed; use a new ledger")
        for row in rows.values():
            role = row["binary_role"]
            if role in binaries and binaries[role] != (row["binary_path"], row["binary_sha256"]):
                raise ValueError(f"{role} binary path or hash changed; use a new ledger")
        if header is None and os.fstat(handle.fileno()).st_size:
            raise ValueError("nonempty file has no complete ledger header; use a new ledger")
        handle.truncate(valid_end)
        if header is None:
            append_ledger(handle, experiment)
        outcome = execute_trials(trials, binaries, args, deadline_ns, sample_rss, handle, rows)
    return {"experiment": experiment, "outcome": outcome, **summarize(trials, rows)}


def execute_trials(trials: list[Trial], binaries: dict[str, tuple[str, str]],
                   args: argparse.Namespace, deadline_ns: int,
                   sample_rss: Callable[[int], int], handle: BinaryIO, rows: dict) -> str:
    cap_ns = (SOLVER_MS + args.overhead_ms) * NS_PER_MS
    for trial in trials:
        payload = json.dumps({"cases": [trial.case]}, separators=(",", ":")).encode()
        payload_sha = hashlib.sha256(payload).hexdigest()
        commands = {v: solver_command(v, binaries[v.binary_role][0], not args.no_instrument)
                    for v in trial.variants}
        cached = [rows[trial.key(v)] for v in trial.variants if trial.key(v) in rows]
        for v, argv in commands.items():
            row = rows.get(trial.key(v))
            if row is not None and (row["payload_sha256"] != payload_sha
                                    or row["command_sha256"] != command_digest(argv)):
                raise ValueError(f"{trial.case['name']}: case bytes or command changed; use a new ledger")
        if any(row["status"] in {"solver_error", "invalid_result"} for row in cached):
            return "measurement_error"
        optima = {row["opt_cost"] for row in cached if row["opt_cost"] is not None}
        if len(optima) > 1:
            return "exact_disagreement"
        if len(cached) == len(trial.variants):
            continue
        replay = Replay(trial.case)
        certified = certificate(trial, replay)
        for variant in trial.run_order():
            key = trial.key(variant)
            if key in rows:
                continue
            _, binary_sha = binaries[variant.binary_role]
            argv = commands[variant]
            child = spawn_guarded(argv, payload, cap_ns, deadline_ns, sample_rss)
            if child is None:
                return "invocation_deadline"
            row = {
                "kind": "run", "phase": trial.phase, "suite": trial.suite,
                "case": trial.case["name"], "n": replay.n, "m": trial.case["m"],
                "cyclic": trial.cyclic, "variant": variant.key,
                "binary_role": variant.binary_role, "binary_sha256": binary_sha,
                "payload_sha256": payload_sha, "argv": argv, "certificate": certified,
                **measurement(trial, variant, child, replay, certified),
            }
            append_ledger(handle, row)
            rows[key] = ledger_index(row)
            if row["rss_target_overrun"]:
                print(f"RSS target exceeded: {key}: {row['max_rss_bytes']} bytes", file=sys.stderr)
            if child.stop_reason == "interrupted":
                return "interrupted"
            if row["status"] in {"solver_error", "invalid_result"}:
                return "measurement_error"
            if row["opt_cost"] is not None:
                optima.add(row["opt_cost"])
                if len(optima) > 1:
                    return "exact_disagreement"
    return "complete"


def binary_identity(path: Path) -> tuple[str, str]:
    path = path.resolve(strict=True)
    if not path.is_file() or not os.access(path, os.X_OK):
        raise ValueError(f"not an executable file: {path}")
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for block in iter(lambda: handle.read(1 << 20), b""):
            digest.update(block)
    return str(path), digest.hexdigest()


def read_ledger(handle: BinaryIO) -> tuple[dict | None, dict, int]:
    handle.seek(0)
    header = None
    rows = {}
    valid_end = 0
    while (line := handle.readline()).endswith(b"\n"):
        row = json.loads(line)
        if header is None:
            if row.get("kind") != "experiment" or row.get("schema_version") != LEDGER_VERSION:
                raise ValueError("unknown ledger header; use a new ledger")
            header = row
        else:
            if row.get("kind") != "run":
                raise ValueError(f"unexpected ledger record at byte {valid_end}")
            key = row["phase"], row["suite"], row["case"], row["variant"]
            if key in rows:
                raise ValueError(f"duplicate ledger run: {key}")
            rows[key] = ledger_index(row)
        valid_end = handle.tell()
    return header, rows, valid_end


def ledger_index(row: dict) -> dict:
    """Keep the resumable index bounded; executable argv and raw results stay on disk."""
    keys = (
        "binary_role", "binary_sha256", "payload_sha256", "status", "opt_cost", "witness_cost",
        "error", "max_rss_bytes", "rss_target_overrun", "wing_dispatch", "wall_ns",
        "complete_algorithm_ns", "complete_algorithm_with_teardown_ns", "optimizer_wall_ns", "probes",
    )
    return {**{key: row[key] for key in keys}, "binary_path": row["argv"][0],
            "command_sha256": command_digest(row["argv"])}


def command_digest(argv: list[str]) -> str:
    return hashlib.sha256(json.dumps(argv, separators=(",", ":")).encode()).hexdigest()


def solver_command(variant: Variant, binary: str, instrumented: bool) -> list[str]:
    argv = [binary, "--input", "-", "--algorithm", variant.algorithm,
            "--timeout-ms", str(SOLVER_MS), *variant.flags]
    return [*argv, "--instrument"] if instrumented else argv


def append_ledger(handle: BinaryIO, row: dict) -> None:
    handle.write(json.dumps(row, separators=(",", ":"), ensure_ascii=True).encode() + b"\n")
    handle.flush()
    os.fsync(handle.fileno())


@dataclass(frozen=True)
class ChildResult:
    exit_code: int
    stop_reason: str | None
    wall_ns: int
    user_ns: int
    system_ns: int
    max_rss_bytes: int
    sampled_rss_bytes: int
    stdout: bytes
    stderr: bytes


def spawn_guarded(argv: list[str], payload: bytes, cap_ns: int, invocation_deadline_ns: int,
                  sample_rss: Callable[[int], int]) -> ChildResult | None:
    env = os.environ.copy()
    env.pop("QJ_R169_PERSISTENT_STDIN", None)
    with tempfile.TemporaryFile() as inp, tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err:
        inp.write(payload)
        inp.seek(0)
        actions = [(os.POSIX_SPAWN_DUP2, f.fileno(), fd) for fd, f in enumerate((inp, out, err))]
        # Defer asynchronous termination until the direct child has been killed and reaped.
        with defer_interrupt() as interrupted:
            started = time.monotonic_ns()
            deadline = started + cap_ns
            if interrupted():
                raise KeyboardInterrupt
            if deadline > invocation_deadline_ns:
                return None
            pid = os.posix_spawn(argv[0], argv, env, file_actions=actions)
            status, usage, reason, sampled_peak = wait_guarded(pid, deadline, sample_rss, interrupted)
            wall_ns = time.monotonic_ns() - started
            if interrupted():
                reason = "interrupted"
            elif wall_ns >= cap_ns:
                reason = reason or "external_deadline"
        out.seek(0)
        err.seek(0)
        return ChildResult(
            os.waitstatus_to_exitcode(status), reason, wall_ns,
            round(usage.ru_utime * NS_PER_SECOND), round(usage.ru_stime * NS_PER_SECOND),
            usage.ru_maxrss * (1 if sys.platform == "darwin" else 1024), sampled_peak,
            out.read(OUTPUT_LIMIT + 1), err.read(STDERR_LIMIT + 1),
        )


@contextmanager
def defer_interrupt() -> Generator[Callable[[], bool], None, None]:
    pending = False

    def defer(_sig: int, _frame: Any) -> None:
        nonlocal pending
        pending = True

    old = {sig: signal.signal(sig, defer) for sig in (signal.SIGINT, signal.SIGTERM)}
    try:
        yield lambda: pending
    finally:
        for sig, previous in old.items():
            signal.signal(sig, previous)


def wait_guarded(pid: int, deadline_ns: int, sample_rss: Callable[[int], int],
                 interrupted: Callable[[], bool]) -> tuple:
    peak = 0
    reason = None
    waited = 0
    try:
        with exit_notifier(pid) as wait_for_exit:
            while True:
                waited, status, usage = os.wait4(pid, os.WNOHANG)
                if waited:
                    return status, usage, reason, peak
                peak = max(peak, sample_rss(pid))
                left_ns = deadline_ns - time.monotonic_ns()
                if interrupted():
                    reason = "interrupted"
                elif peak >= RSS_GUARD_BYTES:
                    reason = "resource_limit"
                elif left_ns <= 0:
                    reason = "external_deadline"
                if reason is not None:
                    kill_child(pid)
                    waited, status, usage = os.wait4(pid, 0)
                    return status, usage, reason, peak
                wait_for_exit(min(RSS_POLL_NS, left_ns) / NS_PER_SECOND)
    finally:
        if not waited:
            kill_child(pid)
            os.wait4(pid, 0)


def kill_child(pid: int) -> None:
    try:
        os.kill(pid, signal.SIGKILL)
    except ProcessLookupError:
        return  # The child exited between observation and kill; wait4 still owns its status.


@contextmanager
def exit_notifier(pid: int) -> Generator[Callable[[float], Any], None, None]:
    # The exit event avoids adding a whole RSS polling interval to short-run wall times.
    if sys.platform == "darwin":
        with closing(select.kqueue()) as queue:
            try:
                queue.control([select.kevent(pid, filter=select.KQ_FILTER_PROC,
                                            flags=select.KQ_EV_ADD,
                                            fflags=select.KQ_NOTE_EXIT)], 0)
            except ProcessLookupError:
                yield lambda _: None  # The initial wait4 will collect the already-exited child.
            else:
                yield lambda seconds: queue.control([], 1, seconds)
    else:
        fd = os.pidfd_open(pid)
        try:
            yield lambda seconds: select.select([fd], [], [], seconds)
        finally:
            os.close(fd)


class DarwinRusageV0(ctypes.Structure):
    _fields_ = [
        ("uuid", ctypes.c_uint8 * 16),
        *[(name, ctypes.c_uint64) for name in (
            "user", "system", "pkg_idle_wakeups", "interrupt_wakeups", "pageins",
            "wired", "resident", "physical_footprint", "start", "exit",
        )],
    ]


def rss_reader() -> tuple[Callable[[int], int], str]:
    if sys.platform == "darwin":
        read_rusage = ctypes.CDLL("/usr/lib/libproc.dylib", use_errno=True).proc_pid_rusage
        read_rusage.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_void_p]
        read_rusage.restype = ctypes.c_int

        def darwin_rss(pid: int) -> int:
            usage = DarwinRusageV0()
            if read_rusage(pid, 0, ctypes.byref(usage)) == 0:
                return int(usage.resident)
            error = ctypes.get_errno()
            if error == errno.ESRCH:
                return 0  # Exited after the nonblocking wait4; the high-water mark is in wait4.
            raise OSError(error, f"proc_pid_rusage({pid}): {os.strerror(error)}")

        return darwin_rss, "proc_pid_rusage+kqueue"
    if sys.platform.startswith("linux") and hasattr(os, "pidfd_open"):
        page_size = os.sysconf("SC_PAGE_SIZE")

        def linux_rss(pid: int) -> int:
            try:
                with open(f"/proc/{pid}/statm", "rb") as handle:
                    return int(handle.read().split()[1]) * page_size
            except FileNotFoundError:
                return 0

        return linux_rss, "proc-statm+pidfd"
    raise RuntimeError("RSS-guarded runs need macOS or Linux with /proc and pidfd_open")


def measurement(trial: Trial, variant: Variant, child: ChildResult, replay: Replay,
                certified: dict | None) -> dict:
    guard = child.stop_reason
    if child.max_rss_bytes >= RSS_GUARD_BYTES:
        guard = "resource_limit"
    record = {
        "status": guard or "solver_error", "guard_reason": child.stop_reason,
        "exit_code": child.exit_code, "wall_ns": child.wall_ns,
        "user_ns": child.user_ns, "system_ns": child.system_ns,
        "max_rss_bytes": child.max_rss_bytes, "sampled_rss_bytes": child.sampled_rss_bytes,
        "rss_target_overrun": child.max_rss_bytes >= RSS_TARGET_BYTES,
        "stderr": child.stderr[:STDERR_LIMIT].decode(errors="replace"),
        "stderr_truncated": len(child.stderr) > STDERR_LIMIT,
        "algorithm": None, "solver_status": None, "probes": None,
        "witness_cost": None, "opt_cost": None, "wing_dispatch": None,
        "optimizer_wall_ns": None, "complete_algorithm_ns": None,
        "complete_algorithm_with_teardown_ns": None, "prepare_and_run_wall_ns": None,
        "replay_ns": None, "raw": None, "error": None,
    }
    if child.exit_code:
        if guard is None:
            record["error"] = f"exit status {child.exit_code}"
        return record
    replay_started = time.monotonic_ns()
    try:
        if len(child.stdout) > OUTPUT_LIMIT:
            raise ValueError(f"solver JSON exceeds {OUTPUT_LIMIT} bytes")
        raw = json.loads(child.stdout)
        record["raw"] = raw
        if not isinstance(raw, dict) or type(raw.get("format_version")) is not int or raw["format_version"] != 1:
            raise ValueError("unsupported native result version")
        if not isinstance(raw.get("results"), list):
            raise TypeError("native result must contain an array of measurements")
        (result,) = raw["results"]
        if not isinstance(result, dict):
            raise TypeError("native measurement must be an object")
        record["prepare_and_run_wall_ns"] = nonnegative_counter(raw["prepare_and_run_wall_ns"],
                                                               "prepare_and_run_wall_ns")
        verify_result(trial, variant, result, replay, certified, record)
        record["status"] = guard or record["solver_status"]
    except (ValueError, KeyError, TypeError, RecursionError) as error:
        record["status"] = "invalid_result"
        record["error"] = str(error)
        if record["raw"] is None:
            record["stdout_prefix"] = child.stdout[:1024].decode(errors="replace")
    record["replay_ns"] = time.monotonic_ns() - replay_started
    return record


def verify_result(trial: Trial, variant: Variant, result: dict, replay: Replay,
                  certified: dict | None, record: dict) -> None:
    expected = variant.result_algorithm, trial.case["name"], replay.n, trial.case["m"]
    actual = result["algorithm"], result["case"], result["n"], result["m"]
    if actual != expected:
        raise ValueError(f"result identity mismatch: expected {expected}, found {actual}")
    status = result["status"]
    solved = status == "optimal"
    is_dpccp = variant.algorithm == "dpccp"
    is_best_first = variant.algorithm == "bf-bitmap-desc-size"
    allowed = {"optimal", "timeout"} if is_dpccp or is_best_first else {"optimal", "timeout", "probe-limit"}
    if status not in allowed or result["optimal"] is not solved:
        raise ValueError(f"invalid native status/optimal: {status}/{result['optimal']}")
    plan = result.get("plan")
    if plan is None:
        if (solved or result.get("value") is not None or result.get("normalized_value") is not None
                or result.get("plan_valid", False) is not False):
            raise ValueError("no plan for claimed value or optimum")
    else:
        cost = replay.plan_cost(plan)
        root_cost = replay.card(replay.full) if replay.n > 1 else Fraction(0)
        # DPccp omits the root field; BF explicitly uses null for a singleton.
        reported_root = result.get("root_cardinality")
        if reported_root is None:
            if not (is_dpccp or (is_best_first and replay.n == 1)):
                raise ValueError("missing reported root cardinality")
        elif parse_number(reported_root) != root_cost:
            raise ValueError("native root cardinality disagrees with exact replay")
        internal_nodes = result.get("plan_internal_nodes")
        if (result["plan_valid"] is not True or parse_number(result["value"]) != cost
                or parse_number(result["normalized_value"]) != cost - root_cost
                or (internal_nodes is not None
                    and nonnegative_counter(internal_nodes, "plan_internal_nodes") != replay.n - 1)):
            raise ValueError("native plan, cardinalities or reported cost disagree with exact replay")
        if certified is not None:
            opt = parse_number(certified["opt_cost"])
            if (solved and cost != opt) or (not solved and cost < opt):
                raise ValueError(f"replayed cost {cost} contradicts certified optimum {opt}")
        record["witness_cost"] = number_string(cost)
        if solved:
            record["opt_cost"] = number_string(cost)
    stats = result.get("stats")
    if stats is not None and not isinstance(stats, dict):
        raise ValueError("native stats are not an object or null")
    stats = stats or {}
    wing_certified = stats.get("cyclic_wings_certified")
    if wing_certified is not None and type(wing_certified) is not bool:
        raise ValueError("cyclic_wings_certified is not a boolean or null")
    if wing_certified is True:
        if "--cyclic-wings" not in variant.flags or replay.table is not None:
            raise ValueError("wing certification was reported for an ineligible dispatch")
        record["wing_dispatch"] = "certified"
    elif wing_certified is False:
        record["wing_dispatch"] = "not_certified"
    record.update(algorithm=result["algorithm"], solver_status=result["status"])
    if stats.get("probes") is not None:
        record["probes"] = nonnegative_counter(stats["probes"], "probes")
    for key in ("optimizer_wall_ns", "complete_algorithm_ns", "complete_algorithm_with_teardown_ns"):
        if result.get(key) is not None:
            record[key] = nonnegative_counter(result[key], key)


def nonnegative_counter(value: Any, label: str) -> int:
    if type(value) is not int or value < 0:
        raise ValueError(f"{label} must be a nonnegative integer")
    return value


def summarize(trials: list[Trial], rows: dict) -> dict:
    groups = defaultdict(list)
    errors = []
    case_runs = defaultdict(list)
    for trial in trials:
        group = trial.phase, trial.suite
        groups[(*group, "all")].append(trial)
        if trial.cyclic and trial.phase == "cyclic":
            groups[(*group, "cyclic")].append(trial)
        if trial.suite in {"NR20-60", "NR70-100"}:
            groups[(*group, f"n={trial.case['n']}")].append(trial)
        for variant in trial.variants:
            key = trial.key(variant)
            row = rows.get(key)
            if row is not None:
                case_runs[(trial.suite, trial.case["name"], row["payload_sha256"])].append(row)
                if row["error"]:
                    errors.append({"run": key, "message": row["error"]})
    for (suite, name, _), observed in case_runs.items():
        optima = {row["opt_cost"] for row in observed if row["opt_cost"] is not None}
        if len(optima) > 1:
            errors.append({"case": (suite, name), "different_optima": sorted(optima)})
        elif optima:
            (opt,) = optima
            witnesses = {row["witness_cost"] for row in observed if row["witness_cost"] is not None}
            below_opt = sorted(w for w in witnesses if Fraction(w) < Fraction(opt))
            if below_opt:
                errors.append({"case": (suite, name), "claimed_optimum": opt, "cheaper_witnesses": below_opt})
    reports = []
    for (phase, suite, cohort), selected in groups.items():
        variants = dict.fromkeys(v for t in selected for v in t.variants)
        reports.append({
            "phase": phase, "suite": suite, "cohort": cohort, "cases": len(selected),
            "variants": {v.key: variant_summary(v, selected, rows) for v in variants},
            "pairs": [paired_summary(a, b, pairs, rows) for a, b in PAIRS[phase]
                      if (pairs := [t for t in selected if a in t.variants and b in t.variants])],
        })
    return {"groups": reports, "errors": errors}


def variant_summary(variant: Variant, trials: list[Trial], rows: dict) -> dict:
    keys = [trial.key(variant) for trial in trials if variant in trial.variants]
    records = [rows[key] for key in keys if key in rows]
    counts = Counter(row["status"] for row in records)
    counts["missing"] = len(keys) - len(records)
    solved = [row for row in records if row["status"] == "optimal"]
    return {
        "status": counts,
        "wall_ns": metric_summary(records, "wall_ns"),
        "solved_wall_ns": metric_summary(solved, "wall_ns"),
        "solved_algorithm_ns": metric_summary(solved, "complete_algorithm_ns"),
        "solved_algorithm_with_teardown_ns": metric_summary(solved, "complete_algorithm_with_teardown_ns"),
        "observed_optimizer_wall_ns": metric_summary(records, "optimizer_wall_ns"),
        "probes": metric_summary(records, "probes"),
        "solved_probes": metric_summary(solved, "probes"),
        "max_rss_bytes": max((row["max_rss_bytes"] for row in records), default=None),
        "rss_target_overruns": sum(row["rss_target_overrun"] for row in records),
        "rss_200mb_overruns": sum(row["max_rss_bytes"] >= 200_000_000 for row in records),
        "wings": Counter(row["wing_dispatch"] or "unobserved" for row in records)
        if "--cyclic-wings" in variant.flags else None,
    }


def metric_summary(records: list[dict], key: str) -> dict:
    samples = [row[key] for row in records if row[key] is not None]
    return {"measured": len(samples), "cohort": len(records), "sum": sum(samples),
            "median": statistics.median(samples) if samples else None}


def paired_summary(left: Variant, right: Variant, trials: list[Trial], rows: dict) -> dict:
    counts = Counter()
    samples = defaultdict(list)
    for trial in trials:
        a, b = rows.get(trial.key(left)), rows.get(trial.key(right))
        if a is None or b is None:
            counts["missing"] += 1
        elif a["status"] == b["status"] == "optimal":
            # Costs are reduced exact Fraction strings. A timeout is never a completed match.
            if a["opt_cost"] != b["opt_cost"]:
                counts["different_optima"] += 1
                continue
            counts["equal_optima"] += 1
            for key in ("wall_ns", "complete_algorithm_ns", "complete_algorithm_with_teardown_ns",
                        "probes", "max_rss_bytes"):
                if a[key] is not None and b[key] is not None:
                    samples[key].append((a[key], b[key]))
        elif a["status"] == "optimal":
            counts["left_only_solved"] += 1
        elif b["status"] == "optimal":
            counts["right_only_solved"] += 1
        else:
            counts["neither_solved"] += 1
    return {"left": left.key, "right": right.key, "cases": len(trials), "matches": counts,
            "equal_optima_metrics": {key: pair_metrics(values) for key, values in samples.items()}}


def pair_metrics(samples: list[tuple[int, int]]) -> dict:
    ratios = [a / b for a, b in samples if b > 0]
    return {
        "pairs": len(samples), "sum_left": sum(a for a, _ in samples),
        "sum_right": sum(b for _, b in samples),
        "right_wins": sum(b < a for a, b in samples),
        "ties": sum(b == a for a, b in samples),
        "right_losses": sum(b > a for a, b in samples),
        "ratio_pairs": len(ratios),
        "median_left_over_right": statistics.median(ratios) if ratios else None,
    }


if __name__ == "__main__":
    raise SystemExit(main())
