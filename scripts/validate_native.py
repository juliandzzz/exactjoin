#!/usr/bin/env python3
"""Dependency-free exact oracle and plan validator for the curated R126 crate."""
from __future__ import annotations

import argparse
import itertools
import json
import subprocess
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any


def adjacency(n: int, edges: list[list[int]]) -> list[int]:
    if not 1 <= n <= 64:
        raise ValueError(f"relation count must be in 1..64, got {n}")
    result = [0] * n
    seen: set[tuple[int, int]] = set()
    for raw_left, raw_right in edges:
        left, right = int(raw_left), int(raw_right)
        if left == right or not (0 <= left < n and 0 <= right < n):
            raise ValueError(f"invalid edge {(left, right)} for n={n}")
        edge = (min(left, right), max(left, right))
        if edge in seen:
            raise ValueError(f"duplicate undirected edge {edge}")
        seen.add(edge)
        result[left] |= 1 << right
        result[right] |= 1 << left
    return result


def connected(mask: int, adj: list[int]) -> bool:
    if not mask:
        return False
    reached = mask & -mask
    frontier = reached
    while frontier:
        bit = frontier & -frontier
        frontier ^= bit
        vertex = bit.bit_length() - 1
        added = adj[vertex] & mask & ~reached
        reached |= added
        frontier |= added
    return reached == mask


def crosses(left: int, right: int, adj: list[int]) -> bool:
    pending = left
    while pending:
        bit = pending & -pending
        pending ^= bit
        if adj[bit.bit_length() - 1] & right:
            return True
    return False


def exact_oracle(case: dict[str, Any]) -> tuple[Fraction, Any, dict[int, Fraction], list[int]]:
    n = int(case["n"])
    adj = adjacency(n, case["edges"])
    full = (1 << n) - 1
    if not connected(full, adj):
        raise ValueError(f"{case['name']}: query graph is disconnected")

    cards = {int(mask): Fraction(value) for mask, value in case["cards"].items()}
    if any(value < 0 for value in cards.values()):
        raise ValueError("cardinalities must be nonnegative")
    supports = [mask for mask in range(1, full + 1) if connected(mask, adj)]
    if set(supports) != set(cards):
        missing = sorted(set(supports) - set(cards))
        extra = sorted(set(cards) - set(supports))
        raise ValueError(f"{case['name']}: incomplete/invalid support table; missing={missing[:5]} extra={extra[:5]}")
    expected = case.get("connected_support_count")
    if expected is not None and int(expected) != len(supports):
        raise ValueError(f"{case['name']}: support-count declaration is wrong")

    dp: dict[int, Fraction] = {}
    splits: dict[int, tuple[int, int]] = {}
    for parent in sorted(supports, key=lambda mask: (mask.bit_count(), mask)):
        if parent & (parent - 1) == 0:
            dp[parent] = Fraction(0)
            continue
        best: Fraction | None = None
        best_pair: tuple[int, int] | None = None
        left = (parent - 1) & parent
        while left:
            right = parent ^ left
            pair = (min(left, right), max(left, right))
            if (
                right
                and left < right
                and left in dp
                and right in dp
                and connected(left, adj)
                and connected(right, adj)
                and crosses(left, right, adj)
            ):
                candidate = dp[left] + dp[right] + cards[parent]
                if best is None or candidate < best or (candidate == best and pair < best_pair):
                    best, best_pair = candidate, pair
            left = (left - 1) & parent
        if best is None or best_pair is None:
            raise ValueError(f"{case['name']}: no legal split for connected support {parent}")
        dp[parent] = best
        splits[parent] = best_pair

    def reconstruct(mask: int) -> Any:
        if mask & (mask - 1) == 0:
            return mask.bit_length() - 1
        left, right = splits[mask]
        return [reconstruct(left), reconstruct(right)]

    return dp[full], reconstruct(full), cards, adj


def validate_native_plan(plan: Any, n: int, cards: dict[int, Fraction], adj: list[int]) -> Fraction:
    leaves: set[int] = set()

    def visit(node: Any) -> tuple[int, Fraction]:
        if type(node) is int:
            if not 0 <= node < n or node in leaves:
                raise ValueError(f"invalid or repeated leaf {node}")
            leaves.add(node)
            return 1 << node, Fraction(0)
        if not isinstance(node, list) or len(node) != 2:
            raise ValueError(f"malformed JoinTree node {node!r}")
        left, left_cost = visit(node[0])
        right, right_cost = visit(node[1])
        if left & right:
            raise ValueError("JoinTree children overlap")
        if not connected(left, adj) or not connected(right, adj):
            raise ValueError("JoinTree child support is disconnected")
        if not crosses(left, right, adj):
            raise ValueError("JoinTree merge has no actual crossing query edge")
        parent = left | right
        if not connected(parent, adj) or parent not in cards:
            raise ValueError("JoinTree parent support is invalid or lacks a cardinality")
        return parent, left_cost + right_cost + cards[parent]

    root, cost = visit(plan)
    if root != (1 << n) - 1 or leaves != set(range(n)):
        raise ValueError("JoinTree does not cover every relation exactly once")
    return cost


def connected_graphs(max_n: int = 5):
    ordinal = 0
    for n in range(1, max_n + 1):
        possible_edges = list(itertools.combinations(range(n), 2))
        for selector in range(1 << len(possible_edges)):
            edges = [list(edge) for index, edge in enumerate(possible_edges) if selector >> index & 1]
            adj = adjacency(n, edges)
            if connected((1 << n) - 1, adj):
                yield ordinal, n, edges, adj
                ordinal += 1


def rational_text(value: Fraction) -> str:
    return str(value.numerator) if value.denominator == 1 else f"{value.numerator}/{value.denominator}"


def arbitrary_case(name: str, n: int, edges: list[list[int]], ordinal: int) -> dict[str, Any]:
    adj = adjacency(n, edges)
    full = (1 << n) - 1
    cards: dict[str, str] = {}
    for mask in range(1, full + 1):
        if connected(mask, adj):
            numerator = (mask * 17 + ordinal * 7 + n * 11) % 13
            denominator = (mask * 3 + ordinal + n) % 7 + 1
            cards[str(mask)] = rational_text(Fraction(numerator, denominator))
    return {
        "name": name,
        "n": n,
        "m": len(edges),
        "edges": edges,
        "cards": cards,
        "connected_support_count": len(cards),
    }


def factorized_case() -> dict[str, Any]:
    n = 5
    edges = [[0, 1], [1, 2], [2, 3], [3, 4]]
    bases = [Fraction(3, 2), Fraction(2, 3), Fraction(5, 4), Fraction(1, 3), Fraction(7, 5)]
    factors = [Fraction(1), Fraction(2, 3), Fraction(1, 4), Fraction(3, 5)]
    adj = adjacency(n, edges)
    cards: dict[str, str] = {}
    for mask in range(1, (1 << n)):
        if connected(mask, adj):
            value = Fraction(1)
            for vertex, base in enumerate(bases):
                if mask >> vertex & 1:
                    value *= base
            for (left, right), factor in zip(edges, factors):
                if mask >> left & 1 and mask >> right & 1:
                    value *= factor
            cards[str(mask)] = rational_text(value)
    return {
        "name": "factorized-positive-path5-factor-one-edge",
        "n": n,
        "m": len(edges),
        "edges": edges,
        "cards": cards,
        "connected_support_count": len(cards),
    }


def self_test_cases() -> tuple[list[dict[str, Any]], list[str]]:
    cases = [
        arbitrary_case(f"arbitrary-n{n}-g{ordinal}", n, edges, ordinal)
        for ordinal, n, edges, _ in connected_graphs()
    ]
    trace_names = [cases[0]["name"]]
    zero_case = arbitrary_case("zero-tie-path3", 3, [[0, 1], [1, 2]], 10_000)
    for mask in zero_case["cards"]:
        zero_case["cards"][mask] = "0"
    cases.append(zero_case)
    factorized = factorized_case()
    cases.append(factorized)
    arbitrary = arbitrary_case("arbitrary-rational-path5", 5, [[0, 1], [1, 2], [2, 3], [3, 4]], 20_001)
    cases.append(arbitrary)
    trace_names.extend([zero_case["name"], factorized["name"], arbitrary["name"]])
    return cases, trace_names


def run_binary(
    binary: Path,
    cases: list[dict[str, Any]],
    trace: bool = False,
    algorithm: str = "all",
    early_stop: bool | None = None,
) -> list[dict[str, Any]]:
    command = [str(binary), "--input", "-", "--algorithm", algorithm]
    if early_stop is not None:
        command.extend(["--early-stop", "true" if early_stop else "false"])
    if trace:
        command.append("--trace")
    payload = json.dumps({"cases": cases}, separators=(",", ":")).encode("utf-8")
    completed = subprocess.run(command, input=payload, stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False, timeout=240)
    if completed.returncode != 0:
        raise RuntimeError(
            f"Native command failed ({completed.returncode}): {completed.stderr.decode('utf-8', errors='replace')}"
        )
    root = json.loads(completed.stdout)
    if root.get("format_version") != 1:
        raise AssertionError("unexpected Native result format")
    return root["results"]


def verify_results(
    cases: list[dict[str, Any]], results: list[dict[str, Any]]
) -> tuple[int, dict[str, dict[str, dict[bool, dict[str, Any]]]], dict[str, Fraction]]:
    groups: dict[str, list[dict[str, Any]]] = {case["name"]: [] for case in cases}
    for result in results:
        name = result.get("case")
        if name not in groups:
            raise AssertionError(f"unexpected Native result case {name!r}")
        groups[name].append(result)
    algorithms = 0
    indexed: dict[str, dict[str, dict[bool, dict[str, Any]]]] = {}
    optima: dict[str, Fraction] = {}
    for case in cases:
        name = case["name"]
        optimum, _, cards, adj = exact_oracle(case)
        optima[name] = optimum
        outputs = groups[name]
        if len(outputs) != 7:
            raise AssertionError(f"{name}: expected 7 algorithm results, received {len(outputs)}")
        modes: dict[str, dict[bool, dict[str, Any]]] = {"scan": {}, "bitmap": {}}
        for output in outputs:
            if output.get("status") != "optimal" or output.get("optimal") is not True:
                raise AssertionError(f"{name}/{output.get('algorithm')}: no optimal result")
            if output.get("value") != rational_text(optimum):
                raise AssertionError(
                    f"{name}/{output.get('algorithm')}: {output.get('value')} != oracle {rational_text(optimum)}"
                )
            if output.get("plan_valid") is not True:
                raise AssertionError(f"{name}/{output.get('algorithm')}: Native rejected its JoinTree")
            plan_cost = validate_native_plan(output.get("plan"), int(case["n"]), cards, adj)
            if plan_cost != optimum:
                raise AssertionError(f"{name}/{output.get('algorithm')}: independent JoinTree cost mismatch")
            mode = output.get("partner_mode")
            stop = output.get("early_stop")
            if mode in modes and output.get("support_schedule") == "cost-heap" and isinstance(stop, bool):
                modes[mode][stop] = output
            algorithms += 1
        indexed[name] = modes
    return algorithms, indexed, optima


def verify_desc_size_results(
    cases: list[dict[str, Any]],
    results: list[dict[str, Any]],
    optima: dict[str, Fraction],
    expected_early_stop: bool,
) -> int:
    groups: dict[str, list[dict[str, Any]]] = {case["name"]: [] for case in cases}
    for result in results:
        name = result.get("case")
        if name not in groups:
            raise AssertionError(f"unexpected descending-size result case {name!r}")
        groups[name].append(result)
    if len(results) != len(cases):
        raise AssertionError(f"expected one descending-size result per case, received {len(results)}")

    for case in cases:
        name = case["name"]
        outputs = groups[name]
        if len(outputs) != 1:
            raise AssertionError(f"{name}: expected one descending-size result, received {len(outputs)}")
        output = outputs[0]
        optimum = optima[name]
        n = int(case["n"])
        cards = {int(mask): Fraction(value) for mask, value in case["cards"].items()}
        adj = adjacency(n, case["edges"])
        full = (1 << n) - 1
        if output.get("algorithm") != "best-first-support-bitmap-desc-size":
            raise AssertionError(f"{name}: wrong descending-size algorithm {output.get('algorithm')!r}")
        if output.get("early_stop") is not expected_early_stop:
            raise AssertionError(f"{name}: descending-size early-stop mode does not match the validation arm")
        if output.get("support_schedule") != "cost-desc-size" or output.get("partner_mode") != "bitmap":
            raise AssertionError(f"{name}: wrong schedule metadata {output.get('support_schedule')!r}")
        if output.get("status") != "optimal" or output.get("optimal") is not True:
            raise AssertionError(f"{name}: descending-size mode did not certify an optimum")
        if output.get("value") != rational_text(optimum):
            raise AssertionError(
                f"{name}: descending-size value {output.get('value')} != oracle {rational_text(optimum)}"
            )
        if output.get("plan_valid") is not True:
            raise AssertionError(f"{name}: Native rejected the descending-size JoinTree")
        plan_cost = validate_native_plan(output.get("plan"), n, cards, adj)
        if plan_cost != optimum:
            raise AssertionError(f"{name}: descending-size JoinTree cost differs from independent DP")
        normalized = Fraction(output.get("normalized_value"))
        if full.bit_count() == 1:
            if output.get("root_cardinality") is not None or normalized != optimum:
                raise AssertionError(f"{name}: singleton cost was incorrectly charged a root cardinality")
        else:
            root_cardinality = Fraction(output.get("root_cardinality"))
            if root_cardinality != cards[full] or normalized + root_cardinality != optimum:
                raise AssertionError(
                    f"{name}: normalized cost/root restoration differs from the exact objective"
                )
        root_order = output.get("root_settlement_order")
        settled_count = output.get("connected_supports_settled")
        if type(root_order) is not int:
            raise AssertionError(f"{name}: missing root settlement order")
        if expected_early_stop and settled_count != root_order + 1:
            raise AssertionError(f"{name}: malformed early-stop root settlement prefix")
        if not expected_early_stop and (
            settled_count != len(cards) or output.get("all_connected_supports_settled") is not True
        ):
            raise AssertionError(f"{name}: exhaustive descending-size run did not settle every support")
    return len(results)


def zero_cost_root_split_count(case: dict[str, Any]) -> int:
    cards = {int(mask): Fraction(value) for mask, value in case["cards"].items()}
    if not cards or any(value != 0 for value in cards.values()):
        return 0
    n = int(case["n"])
    full = (1 << n) - 1
    adj = adjacency(n, case["edges"])
    count = 0
    left = (full - 1) & full
    while left:
        right = full ^ left
        if (
            left < right
            and left in cards
            and right in cards
            and connected(left, adj)
            and connected(right, adj)
            and crosses(left, right, adj)
        ):
            count += 1
        left = (left - 1) & full
    return count


def verify_prefix_identity(indexed: dict[str, dict[str, dict[bool, dict[str, Any]]]], names: list[str]) -> int:
    checks = 0
    for name in names:
        modes = indexed[name]
        for mode in ("scan", "bitmap"):
            on, off = modes[mode].get(True), modes[mode].get(False)
            if on is None or off is None:
                raise AssertionError(f"{name}/{mode}: missing ON/OFF outputs")
            root_order = on.get("root_settlement_order")
            if not isinstance(root_order, int):
                continue  # The one-relation boundary has a dedicated zero-cost return path.
            prefix_length = root_order + 1  # R126 stores a zero-based settlement ordinal.
            if on["settled_history"] != off["settled_history"][:prefix_length]:
                raise AssertionError(f"{name}/{mode}: settled histories differ through root")
            if on["root_prefix_events"] != off["root_prefix_events"]:
                raise AssertionError(f"{name}/{mode}: execution events differ through root")
            if on["root_prefix_candidates"] != off["root_prefix_candidates"]:
                raise AssertionError(f"{name}/{mode}: root candidate prefixes differ")
            if on["value"] != off["value"] or on["plan"] != off["plan"]:
                raise AssertionError(f"{name}/{mode}: early stopping changed result/plan")
            checks += 1
        scan, bitmap = modes["scan"][True], modes["bitmap"][True]
        if scan["root_settlement_order"] != bitmap["root_settlement_order"]:
            raise AssertionError(f"{name}: scan and bitmap root settlement positions differ")
        root_length = scan["root_settlement_order"] + 1
        if scan["settled_history"] != bitmap["settled_history"][:root_length]:
            raise AssertionError(f"{name}: scan and bitmap settled prefixes differ")
        if scan["root_prefix_candidates"] != bitmap["root_prefix_candidates"]:
            raise AssertionError(f"{name}: scan and bitmap candidates differ through root")
        checks += 1
    return checks


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", required=True, type=Path)
    parser.add_argument("--input", type=Path, help="single- or multi-case JSON workload")
    parser.add_argument("--self-test", action="store_true", help="all connected labeled graphs through n=5 plus exact profiles")
    parser.add_argument(
        "--include-desc-size",
        action="store_true",
        help="validate bf-bitmap-desc-size against the same independent exact oracle",
    )
    parser.add_argument(
        "--skip-traces",
        action="store_true",
        help="skip legacy trace-prefix comparisons while retaining exact plan checks",
    )
    args = parser.parse_args()
    if args.self_test == (args.input is not None):
        parser.error("choose exactly one of --self-test or --input")
    if args.self_test:
        cases, trace_names = self_test_cases()
    else:
        raw_input = sys.stdin.read() if str(args.input) == "-" else args.input.read_text(encoding="utf-8")
        root = json.loads(raw_input)
        cases = root.get("cases", [])
        trace_names = [case["name"] for case in cases if int(case["n"]) >= 2][:4]
    if not cases:
        raise SystemExit("no cases to validate")

    regular_results = run_binary(args.binary.resolve(), cases)
    solver_results, indexed, optima = verify_results(cases, regular_results)
    desc_size_results = 0
    desc_size_exhaustive_results = 0
    if args.include_desc_size:
        desc_outputs = run_binary(
            args.binary.resolve(), cases, algorithm="bf-bitmap-desc-size", early_stop=True
        )
        desc_size_results = verify_desc_size_results(cases, desc_outputs, optima, expected_early_stop=True)
        exhaustive_outputs = run_binary(
            args.binary.resolve(), cases, algorithm="bf-bitmap-desc-size", early_stop=False
        )
        desc_size_exhaustive_results = verify_desc_size_results(
            cases, exhaustive_outputs, optima, expected_early_stop=False
        )
    zero_tie_cases = sum(zero_cost_root_split_count(case) >= 2 for case in cases)
    if args.self_test and zero_tie_cases == 0:
        raise AssertionError("self-test suite must contain an all-zero case with tied legal root splits")
    trace_cases = [] if args.skip_traces else [case for case in cases if case["name"] in trace_names]
    trace_checks = 0
    if trace_cases:
        trace_results = run_binary(args.binary.resolve(), trace_cases, trace=True)
        _, trace_indexed, _ = verify_results(trace_cases, trace_results)
        trace_checks = verify_prefix_identity(trace_indexed, trace_names)

    print(json.dumps({
        "cases": len(cases),
        "solver_results": solver_results,
        "descending_size_early_stop_results": desc_size_results,
        "descending_size_exhaustive_results": desc_size_exhaustive_results,
        "all_zero_root_tie_cases": zero_tie_cases,
        "exact_oracle": "independent Python Fraction subset DP over connected supports and actual crossing-edge splits",
        "plan_validation": "independent traversal, connected-child and crossing-edge checks, exact root-inclusive cost",
        "trace_prefix_checks": trace_checks,
        "native_format_version": 1,
    }, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
