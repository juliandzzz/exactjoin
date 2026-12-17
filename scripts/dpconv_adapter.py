#!/usr/bin/env python3
"""Convert one verified DPconv graph/cardinality file to Native JSON."""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Iterator


DP_CONV_URL = "https://github.com/utndatasystems/DPconv"
DP_CONV_REVISION = "dc56bdc52c452bf86b3ac5c224b0176148c38757"
DEFAULT_DATA_ROOT = Path.home() / "projects" / "join_order_benchmarks"
SOURCES = {
    "job": {
        "directory": "queries/job",
        "prefix": "job_",
        "label": "JOB",
        "official_sql_root": "job/upstream",
        "source_class": "DPconv JOB reference",
    },
    "ceb-imdb-full": {
        "directory": "queries/ceb-imdb-full",
        "prefix": "",
        "label": "DPconv CEB-IMDb-full reference",
        "official_sql_root": None,
        "source_class": "DPconv CEB-IMDb-full reference; not the official CEB archive",
    },
}


class InputFormatError(ValueError):
    """A published graph/cardinality file violates the supported format."""


@dataclass(frozen=True)
class DpconvCase:
    path: Path
    n: int
    m: int
    aliases: tuple[str, ...]
    edges: tuple[tuple[int, int], ...]
    cards: dict[int, str]
    adjacency: tuple[int, ...]
    sha256: str

    @property
    def full_mask(self) -> int:
        return (1 << self.n) - 1

    @property
    def query_id(self) -> str:
        return self.path.stem


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as source:
        for block in iter(lambda: source.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def _ints(text: str, *, line: int, path: Path) -> list[int]:
    tokens = text.split()
    try:
        if any(not re.fullmatch(r"[0-9]+", token) for token in tokens):
            raise ValueError
        return [int(token, 10) for token in tokens]
    except ValueError as exc:
        raise InputFormatError(f"{path}: line {line}: expected unsigned decimal integers") from exc


def parse_dpconv_file(path: Path) -> DpconvCase:
    """Parse the DPconv three-line graph header and exact integer card table."""
    try:
        lines = path.read_text(encoding="utf-8").splitlines()
    except OSError as exc:
        raise InputFormatError(f"cannot read DPconv input {path}: {exc}") from exc
    if len(lines) < 3:
        raise InputFormatError(f"{path}: expected graph header, aliases, and edge list")

    header = _ints(lines[0], line=1, path=path)
    if len(header) != 3:
        raise InputFormatError(f"{path}: line 1: expected n, m, and cardinality record count")
    n, m, declared_records = header
    if n < 1 or n > 64:
        raise InputFormatError(f"{path}: relation count n={n} is outside Native's 1..64 mask limit")

    aliases = tuple(lines[1].split())
    if len(aliases) != n or len(set(aliases)) != n:
        raise InputFormatError(f"{path}: expected {n} unique relation aliases, got {len(aliases)}")

    edge_values = _ints(lines[2], line=3, path=path)
    if len(edge_values) != 2 * m:
        raise InputFormatError(f"{path}: header declares {m} edges but line 3 has {len(edge_values) // 2} pairs")
    edges: list[tuple[int, int]] = []
    seen_edges: set[tuple[int, int]] = set()
    adjacency = [0] * n
    for left, right in zip(edge_values[::2], edge_values[1::2]):
        if left >= n or right >= n or left == right:
            raise InputFormatError(f"{path}: invalid edge ({left}, {right}) for n={n}")
        edge = (min(left, right), max(left, right))
        if edge in seen_edges:
            raise InputFormatError(f"{path}: duplicate undirected edge {edge}")
        seen_edges.add(edge)
        edges.append(edge)
        adjacency[left] |= 1 << right
        adjacency[right] |= 1 << left
    edges.sort()

    records = [line.split() for line in lines[3:] if line.strip()]
    if len(records) != declared_records:
        raise InputFormatError(
            f"{path}: header declares {declared_records} cardinality rows, observed {len(records)}"
        )
    cards: dict[int, str] = {}
    full_mask = (1 << n) - 1
    for row_number, fields in enumerate(records, start=4):
        if len(fields) != 2:
            raise InputFormatError(f"{path}: line {row_number}: expected support mask and cardinality")
        mask_text, value_text = fields
        if not re.fullmatch(r"[0-9]+", mask_text):
            raise InputFormatError(f"{path}: line {row_number}: invalid support mask {mask_text!r}")
        if not re.fullmatch(r"[0-9]+", value_text):
            raise InputFormatError(
                f"{path}: line {row_number}: DPconv row cardinality must be an exact nonnegative integer, got {value_text!r}"
            )
        mask = int(mask_text, 10)
        if mask == 0 or mask & ~full_mask:
            raise InputFormatError(f"{path}: line {row_number}: support mask {mask} outside 1..{full_mask}")
        if mask in cards:
            raise InputFormatError(f"{path}: duplicate support mask {mask}")
        cards[mask] = value_text

    case = DpconvCase(
        path=path,
        n=n,
        m=m,
        aliases=aliases,
        edges=tuple(edges),
        cards=cards,
        adjacency=tuple(adjacency),
        sha256=sha256_file(path),
    )
    if not is_connected(case.adjacency, case.full_mask):
        raise InputFormatError(f"{path}: relation graph is disconnected")
    return case


def is_connected(adjacency: tuple[int, ...] | list[int], mask: int) -> bool:
    if mask == 0:
        return False
    reached = mask & -mask
    frontier = reached
    while frontier:
        bit = frontier & -frontier
        frontier ^= bit
        vertex = bit.bit_length() - 1
        new = adjacency[vertex] & mask & ~reached
        reached |= new
        frontier |= new
    return reached == mask


def connected_support_masks(adjacency: tuple[int, ...] | list[int]) -> Iterator[int]:
    """Enumerate each nonempty connected vertex set once using root-ordered growth."""
    n = len(adjacency)
    full_mask = (1 << n) - 1
    for root in range(n):
        root_mask = 1 << root
        allowed = full_mask ^ ((1 << (root + 1)) - 1)

        def grow(mask: int, extension: int, excluded: int) -> Iterator[int]:
            yield mask
            while extension:
                bit = extension & -extension
                extension ^= bit
                vertex = bit.bit_length() - 1
                child_extension = extension | (
                    adjacency[vertex] & allowed & ~(mask | bit | extension | excluded)
                )
                yield from grow(mask | bit, child_extension, excluded)
                excluded |= bit

        yield from grow(root_mask, adjacency[root] & allowed, 0)


def support_coverage(case: DpconvCase) -> dict[str, int | bool]:
    observed = set(case.cards)
    expected_count = 0
    missing_count = 0
    for mask in connected_support_masks(case.adjacency):
        expected_count += 1
        if mask not in observed:
            missing_count += 1
    disconnected_count = sum(
        1 for mask in observed if not is_connected(case.adjacency, mask)
    )
    extra_count = len(observed) - (expected_count - missing_count)
    return {
        "expected_connected_support_count": expected_count,
        "recorded_support_count": len(observed),
        "missing_support_count": missing_count,
        "disconnected_record_count": disconnected_count,
        "extra_support_count": extra_count,
        "complete": missing_count == 0 and disconnected_count == 0 and extra_count == 0,
    }


def native_input(case: DpconvCase, data_root: Path) -> dict[str, object]:
    coverage = support_coverage(case)
    if not coverage["complete"]:
        raise InputFormatError(
            f"{case.path}: support table incomplete/invalid: "
            f"{coverage['missing_support_count']} missing, "
            f"{coverage['disconnected_record_count']} disconnected records"
        )
    source_relative = case.path.resolve().relative_to(data_root.resolve()).as_posix()
    input_case = {
        "name": case.query_id,
        "n": case.n,
        "m": case.m,
        "edges": [list(edge) for edge in case.edges],
        "cards": {str(mask): case.cards[mask] for mask in sorted(case.cards)},
        "connected_support_count": coverage["expected_connected_support_count"],
        "relation_aliases": [
            {"bit": index, "alias": alias} for index, alias in enumerate(case.aliases)
        ],
        "source": {
            "family": "JOB" if case.path.parent.name == "job" else "DPconv CEB-IMDb-full reference",
            "class": "DPconv published graph and cardinality table",
            "repository": DP_CONV_URL,
            "revision": DP_CONV_REVISION,
            "path": source_relative,
            "sha256": case.sha256,
            "cardinality_label": "DPconv README describes supplied JOB/CEB values as true cardinalities; not independently re-executed against the source database.",
        },
    }
    return {"cases": [input_case]}


def verify_source_revision(data_root: Path) -> None:
    checkout = data_root / "dpconv-reference" / "upstream"
    try:
        result = subprocess.run(
            ["git", "-C", str(checkout), "rev-parse", "HEAD"],
            check=True,
            capture_output=True,
            text=True,
        )
    except (OSError, subprocess.CalledProcessError) as exc:
        raise InputFormatError(f"cannot verify DPconv source checkout at {checkout}: {exc}") from exc
    revision = result.stdout.strip()
    if revision != DP_CONV_REVISION:
        raise InputFormatError(
            f"DPconv checkout revision {revision} differs from pinned {DP_CONV_REVISION}"
        )


def source_file(dataset: str, query: str, data_root: Path) -> Path:
    source = SOURCES[dataset]
    directory = data_root / "dpconv-reference" / "upstream" / source["directory"]
    query_name = query if query.endswith(".csv") else f"{query}.csv"
    candidates = [directory / query_name]
    prefix = str(source["prefix"])
    if prefix and not Path(query_name).name.startswith(prefix):
        candidates.append(directory / f"{prefix}{query_name}")
    found = [path for path in candidates if path.is_file()]
    if len(found) != 1:
        raise InputFormatError(f"{dataset}: query {query!r} resolved to {len(found)} files")
    return found[0]


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dataset", choices=sorted(SOURCES), required=True)
    parser.add_argument("--query", required=True, help="exact source stem or .csv basename")
    parser.add_argument("--data-root", type=Path, default=DEFAULT_DATA_ROOT)
    parser.add_argument("--output", type=Path, help="write one case; default is stdout")
    args = parser.parse_args(argv)

    try:
        verify_source_revision(args.data_root)
        path = source_file(args.dataset, args.query, args.data_root)
        converted = native_input(parse_dpconv_file(path), args.data_root)
        payload = json.dumps(converted, ensure_ascii=False, sort_keys=True, indent=2) + "\n"
        if args.output:
            with args.output.open("x", encoding="utf-8") as target:
                target.write(payload)
        else:
            sys.stdout.write(payload)
    except (InputFormatError, OSError, ValueError) as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
