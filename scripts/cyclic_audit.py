"""Differential audit of exact cyclic join ordering; stdout is deterministic JSONL.

Build with cargo build --release --manifest-path solver/Cargo.toml, then run e.g.
python3 scripts/cyclic_audit.py --suites job ceb random
python3 scripts/cyclic_audit.py --suites qg-grid qg-clique --max-n 12
python3 scripts/cyclic_audit.py --suites cyclic-snowflake --max-n 20
Large QG and cyclic-snowflake instances can be exponential. Select the comparison explicitly; there
is no time limit, hidden topology filter, or replacement of a failed solve.
"""

import argparse
import itertools
import json
import random
import subprocess
from fractions import Fraction
from pathlib import Path

from bench_suite_io import read_suite, subset_cardinality
from validate_native import adjacency, connected, crosses

ROOT = Path(__file__).resolve().parents[1]
BINARY = ROOT / "solver/target/release/exactjoin"
ALGORITHMS = ("dpccp", "bf-bitmap-desc-size", "support-bnb", "cyclic-bnb")
FROZEN = {
    "job": "job-113/native-inputs.jsonl.gz",
    "ceb": "ceb-pilot-49/inputs/native-inputs.jsonl.gz",
    "qg-grid": "qgrael-stress/stress-suite.jsonl.gz",
    "qg-clique": "qgrael-stress/stress-suite.jsonl.gz",
}
SEED = 238108


def random_case(index):
    # Separate per-instance streams make every case reproducible in isolation.
    rng = random.Random((SEED << 32) + index)
    n = 3 + index % 12
    vertices = rng.sample(range(n), n)
    edges = {
        tuple(sorted((vertices[i], rng.choice(vertices[:i])))) for i in range(1, n)
    }
    missing = sorted(set(itertools.combinations(range(n), 2)) - edges)
    edges.update(rng.sample(missing, rng.randint(1, min(len(missing), n))))
    edges = sorted(edges)
    case = {"name": f"random-{SEED}-{index}", "n": n, "m": len(edges), "edges": edges}
    regime = (index // 12 + index % 12) % 6
    if regime < 3:
        adj = adjacency(n, edges)

        def value():
            if regime == 0:
                return str(rng.randrange(2))
            if regime == 1:
                return str(Fraction(rng.randrange(19), rng.randint(1, 13)))
            return str(Fraction(rng.getrandbits(108), rng.randint(1, 31)))

        case["cards"] = {str(s): value() for s in range(1, 1 << n) if connected(s, adj)}
        case["connected_support_count"] = len(case["cards"])
    else:
        case["base_cards"] = [str(rng.randint(1, 12)) for _ in vertices]
        case["edge_selectivities"] = [
            str(Fraction(rng.randint(0 if regime == 3 else 1, 9), rng.randint(1, 12)))
            for _ in edges
        ]
        if regime == 4:
            case["card_floor"] = "3/2"
        elif regime == 5:
            case["base_cards"] = ["1"] * n
            case["edge_selectivities"] = ["1"] * len(edges)
    return case


def cyclic_snowflake(n):
    """Positive dyadic diamond_with_certified_wings_scales_to_fifty fixture."""
    base = [0, 5, 4, 5] + [16] * (n - 4)
    edges = [(0, 1, -5), (1, 2, -4), (2, 0, -1), (1, 3, -4), (2, 3, -2)]
    for parent in range(4, n, 2):
        q = 1 if parent % 4 == 0 else 2
        edges.append((0, parent, q - 16))
        if parent + 1 < n:
            edges.append((parent, parent + 1, -q - 16))
    return {
        "name": f"cyclic-snowflake-{n}",
        "n": n,
        "m": len(edges),
        "edges": [(u, v) for u, v, _ in edges],
        "base_cards": [str(1 << e) for e in base],
        "edge_selectivities": [str(Fraction(2) ** e) for _, _, e in edges],
    }


def suite_cases(suite, count):
    if suite == "random":
        for i in range(count):
            yield random_case(i)
    elif suite == "cyclic-snowflake":
        for n in range(20, 51):
            yield cyclic_snowflake(n)
    else:
        for case in read_suite(ROOT / "benchmarks" / FROZEN[suite]):
            if not suite.startswith("qg-") or case["name"].startswith(suite + "-"):
                yield case


def score_plan(case, plan):
    n, edges = case["n"], case["edges"]
    adj = adjacency(n, edges)
    if "cards" in case:

        def card(mask):
            return Fraction(case["cards"][str(mask)])
    else:
        bases = list(map(Fraction, case["base_cards"]))
        factors = list(map(Fraction, case["edge_selectivities"]))
        floor = Fraction(case.get("card_floor") or "0")

        def card(mask):
            members = (v for v in range(n) if mask >> v & 1)
            return subset_cardinality(n, edges, bases, factors, members, floor)

    def visit(node):
        if type(node) is int and 0 <= node < n:
            return 1 << node, Fraction(0)
        if not isinstance(node, list) or len(node) != 2:
            raise ValueError(f"bad tree node {node!r}")
        left, lc = visit(node[0])
        right, rc = visit(node[1])
        if left & right or not crosses(left, right, adj):
            raise ValueError(f"overlap or Cartesian join: {left}, {right}")
        return left | right, lc + rc + card(left | right)

    root, cost = visit(plan)
    if root != (1 << n) - 1:
        raise ValueError(f"tree omits relations: root={root}")
    return cost


def solve(binary, algorithm, case, payload):
    command = [str(binary), "--input", "-", "--algorithm", algorithm, "--instrument"]
    if algorithm == "bf-bitmap-desc-size":
        command.extend(("--support-state", "dense"))
    proc = subprocess.run(command, input=payload, stdout=subprocess.PIPE, check=True)
    (result,) = json.loads(proc.stdout)["results"]
    if (
        result["case"] != case["name"]
        or result["status"] != "optimal"
        or not result["plan_valid"]
        or not result["counters_instrumented"]
    ):
        raise ValueError(f"{case['name']}/{algorithm}: invalid solve: {result}")
    value = Fraction(result["value"])
    if score_plan(case, result["plan"]) != value:
        raise ValueError(
            f"{case['name']}/{algorithm}: plan does not attain reported value {value}"
        )
    if algorithm == "dpccp":
        counters = {
            k: result[k]
            for k in (
                "dp_states_retained",
                "candidate_relaxations",
                "cardinality_oracle_calls",
                "numeric_additions",
                "exact_integer_comparisons",
                "csg_recursive_calls",
                "cmp_recursive_calls",
                "legal_pairs_generated",
            )
        }
    else:
        counters = {k: v for k, v in result["stats"].items() if not k.endswith("_ns")}
    return value, counters


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=BINARY)
    parser.add_argument(
        "--suites",
        choices=(*FROZEN, "random", "cyclic-snowflake"),
        nargs="+",
        default=["job", "ceb", "random"],
    )
    parser.add_argument(
        "--algorithms",
        choices=(*ALGORITHMS, "cyclic-bnb-local"),
        nargs="+",
        default=ALGORITHMS,
    )
    parser.add_argument("--random-count", type=int, default=300)
    parser.add_argument("--min-n", type=int, default=1)
    parser.add_argument("--max-n", type=int, default=64)
    parser.add_argument("--case", help="audit one named case")
    args = parser.parse_args()
    if args.random_count <= 0 or not 1 <= args.min_n <= args.max_n <= 64:
        parser.error("invalid random count or size interval")
    if len(args.algorithms) != len(set(args.algorithms)):
        parser.error("duplicate algorithm")
    for suite in args.suites:
        audited = 0
        for case in suite_cases(suite, args.random_count):
            if not args.min_n <= case["n"] <= args.max_n or (
                args.case and case["name"] != args.case
            ):
                continue
            payload = json.dumps({"cases": [case]}, separators=(",", ":")).encode()
            results = {}
            optimum = None
            for alg in args.algorithms:
                value, results[alg] = solve(args.binary, alg, case, payload)
                if optimum is not None and value != optimum:
                    raise ValueError(
                        f"{case['name']}/{alg}: {value} differs from {optimum}"
                    )
                optimum = value
            audited += 1
            print(
                json.dumps(
                    {
                        "suite": suite,
                        "name": case["name"],
                        "n": case["n"],
                        "m": case["m"],
                        "cost": str(optimum),
                        "counters": results,
                    },
                    sort_keys=True,
                ),
                flush=True,
            )
        if not audited:
            parser.error(f"no cases selected in {suite}")


if __name__ == "__main__":
    main()
