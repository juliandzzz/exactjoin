#!/usr/bin/env python3
"""Independently compare one Native JSON case to its raw DPconv source."""
from __future__ import annotations

import argparse
import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any


REPO_ROOT = Path(__file__).resolve().parents[2]
ORACLE_DIR = REPO_ROOT / "analysis" / "qj-r151"


def _unique_object(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result: dict[str, Any] = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate JSON object key {key!r}")
        result[key] = value
    return result


def _sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as source:
        for block in iter(lambda: source.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def _source_case(path: Path) -> dict[str, Any]:
    """Parse the source independently of dpconv_adapter.py."""
    lines = path.read_text(encoding="utf-8").splitlines()
    if len(lines) < 3:
        raise ValueError(f"{path}: truncated DPconv source")
    header = [int(token) for token in lines[0].split()]
    if len(header) != 3:
        raise ValueError(f"{path}: malformed DPconv header")
    n, m, row_count = header
    aliases = lines[1].split()
    edge_tokens = [int(token) for token in lines[2].split()]
    if len(aliases) != n or len(edge_tokens) != 2 * m:
        raise ValueError(f"{path}: header/alias/edge arity mismatch")
    edges = [tuple(sorted(pair)) for pair in zip(edge_tokens[::2], edge_tokens[1::2])]
    if len(set(edges)) != m or any(u == v or v >= n for u, v in edges):
        raise ValueError(f"{path}: source graph is not simple")
    cards: dict[str, str] = {}
    rows = [line.split() for line in lines[3:] if line.strip()]
    if len(rows) != row_count:
        raise ValueError(f"{path}: declared {row_count} rows, found {len(rows)}")
    for fields in rows:
        if len(fields) != 2:
            raise ValueError(f"{path}: malformed source cardinality row {fields!r}")
        mask, value = fields
        if not mask.isdecimal() or not value.isdecimal() or mask in cards:
            raise ValueError(f"{path}: invalid/duplicate support-value row {fields!r}")
        cards[mask] = value
    return {"n": n, "m": m, "aliases": aliases, "edges": edges, "cards": cards}


def _adjacency(n: int, edges: list[tuple[int, int]]) -> list[int]:
    adjacency = [0] * n
    for u, v in edges:
        adjacency[u] |= 1 << v
        adjacency[v] |= 1 << u
    return adjacency


def _connected(adjacency: list[int], mask: int) -> bool:
    if mask == 0:
        return False
    seen = mask & -mask
    pending = seen
    while pending:
        bit = pending & -pending
        pending ^= bit
        vertex = bit.bit_length() - 1
        added = adjacency[vertex] & mask & ~seen
        seen |= added
        pending |= added
    return seen == mask


def _exhaustive_supports(adjacency: list[int]) -> set[int]:
    n = len(adjacency)
    if n > 16:
        raise ValueError("independent exhaustive coverage verification is limited to n<=16")
    return {mask for mask in range(1, 1 << n) if _connected(adjacency, mask)}


def validate(source_path: Path, input_path: Path, *, fraction_oracle: bool) -> dict[str, Any]:
    source = _source_case(source_path)
    native = json.loads(input_path.read_text(encoding="utf-8"), object_pairs_hook=_unique_object)
    if set(native) != {"cases"} or len(native["cases"]) != 1:
        raise ValueError("Native input must contain exactly one case")
    case = native["cases"][0]

    if case["n"] != source["n"] or case["m"] != source["m"]:
        raise ValueError("relation/edge counts differ from the source header")
    source_edges = sorted(source["edges"])
    input_edges = sorted(tuple(sorted(edge)) for edge in case["edges"])
    if input_edges != source_edges:
        raise ValueError("Native edges differ from DPconv; join space changed")
    source_aliases = source["aliases"]
    input_aliases = [row["alias"] for row in case["relation_aliases"]]
    if input_aliases != source_aliases:
        raise ValueError("bit-to-alias mapping differs from the raw DPconv file")
    source_cards = source["cards"]
    native_cards = case["cards"]
    if {str(mask): value for mask, value in native_cards.items()} != source_cards:
        raise ValueError("Native cardinalities differ from the source strings")

    adjacency = _adjacency(source["n"], source_edges)
    full = (1 << source["n"]) - 1
    if not _connected(adjacency, full):
        raise ValueError("source graph is disconnected")
    support_masks = [int(mask) for mask in source_cards]
    if any(mask <= 0 or mask > full or not _connected(adjacency, mask) for mask in support_masks):
        raise ValueError("source contains an invalid or disconnected support")
    expected = _exhaustive_supports(adjacency)
    observed = set(support_masks)
    if expected != observed:
        raise ValueError(
            f"support coverage mismatch: missing={len(expected-observed)}, extra={len(observed-expected)}"
        )
    if str(full) not in source_cards:
        raise ValueError("root-inclusive objective is missing C(V)")
    if any(str(1 << vertex) not in source_cards for vertex in range(source["n"])):
        raise ValueError("one or more singleton supports are missing")

    result: dict[str, Any] = {
        "source_file": str(source_path),
        "input_file": str(input_path),
        "source_sha256": _sha256(source_path),
        "n": source["n"],
        "m": source["m"],
        "graph_edges_identical": True,
        "alias_bit_mapping_identical": True,
        "all_cardinality_strings_identical": True,
        "connected_supports_exhaustively_checked": len(expected),
        "missing_support_count": 0,
        "invalid_join_space_introduced": False,
        "root_mask": full,
        "root_cardinality_exact_string": source_cards[str(full)],
        "root_and_singletons_present": True,
        "structural_validation": "passed",
    }

    if fraction_oracle:
        if source["n"] > 8:
            raise ValueError("Fraction subset-DP oracle smoke is limited to n<=8")
        sys.path.insert(0, str(ORACLE_DIR))
        from generalized import SupportCardinalityQuery, subset_dp

        query = SupportCardinalityQuery(
            source["n"], source_edges, source_cards, name=case["name"]
        )
        optimum = subset_dp(query)
        root_value = Fraction(source_cards[str(full)])
        optimum_value = Fraction(optimum["value"])
        if not optimum["plan_valid"] or optimum_value < root_value:
            raise AssertionError("Fraction oracle did not return a root-inclusive valid plan")
        result["fraction_oracle"] = {
            "algorithm": optimum["algorithm"],
            "status": optimum["status"],
            "plan_valid": optimum["plan_valid"],
            "root_cost_included": True,
            "root_cardinality": str(root_value),
            "optimal_root_inclusive_objective": str(optimum_value),
        }
    return result


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--input", type=Path, required=True)
    parser.add_argument("--fraction-oracle", action="store_true")
    args = parser.parse_args(argv)
    try:
        print(json.dumps(validate(args.source, args.input, fraction_oracle=args.fraction_oracle), sort_keys=True, indent=2))
    except (OSError, ValueError, KeyError, TypeError, AssertionError) as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
