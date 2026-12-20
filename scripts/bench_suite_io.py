"""Shared I/O and validation for frozen factorized join-order benchmark suites.

A suite is a deterministic gzip of JSONL records.  Each record is either
{"input": {"cases": [...]}} or a bare {"cases": [...]}; both forms wrap one or
more factorized cases:

    {
      "name": "...", "n": 40, "m": 39,
      "edges": [[0, 1], ...],
      "base_cards": ["1000", ...],            # n nonnegative number strings
      "edge_selectivities": ["0.01", ...],    # m nonnegative number strings
      "card_floor": "1"                        # optional
    }

The factorized model is C(S) = prod_{v in S} b_v * prod_{e in E(S)} f_e, optionally
clamped at card_floor.  Consumers recompute C(S); the suites never store cards.
"""

import gzip
import hashlib
import io
import json
import math
import sys
from decimal import Decimal, InvalidOperation
from fractions import Fraction
from pathlib import Path

SUITE_ROOT = Path(__file__).resolve().parent.parent / "benchmarks"


def parse_number(text):
    """Parse a benchmark number string into an exact Fraction."""
    if not isinstance(text, str):
        raise ValueError(f"number must be a string, got {type(text).__name__}")
    try:
        if "/" in text:
            value = Fraction(text)
        else:
            value = Fraction(Decimal(text))
    except (ValueError, InvalidOperation, ZeroDivisionError) as exc:
        raise ValueError(f"unparseable number {text!r}") from exc
    if value < 0:
        raise ValueError(f"negative number {text!r}")
    return value


def log10_positive(value):
    """log10 of a positive Fraction without converting huge integers to float."""

    def log10_int(number):
        bits = number.bit_length()
        if bits <= 53:
            return math.log10(number)
        shift = bits - 53
        return math.log10(number >> shift) + shift * math.log10(2)

    return log10_int(value.numerator) - log10_int(value.denominator)


def root_cardinality(base_cards, edges, coefficients):
    """Exact C(V) for f_e = coefficients[e] / max(b_u, b_v)."""
    value = Fraction(1)
    for base in base_cards:
        value *= base
    for (u, v), coefficient in zip(edges, coefficients):
        value *= coefficient
        value /= max(base_cards[u], base_cards[v])
    return value


def rescale_to_root(base_cards, edges, coefficients, target_log10):
    """Scale every coefficient by one exact rational so C(V) is near 10**target_log10."""
    root = root_cardinality(base_cards, edges, coefficients)
    log_scale = (target_log10 - log10_positive(root)) / len(edges)
    scale = Fraction(round(10 ** log_scale * 10000), 10000)
    if scale <= 0:
        scale = Fraction(1)
    return [coefficient * scale for coefficient in coefficients]


def number_string(value):
    """Render an exact Fraction as an integer or a p/q rational."""
    if value.denominator == 1:
        return str(value.numerator)
    return f"{value.numerator}/{value.denominator}"


def connected(n, edges):
    if n == 0:
        return False
    adjacency = [[] for _ in range(n)]
    for u, v in edges:
        adjacency[u].append(v)
        adjacency[v].append(u)
    seen = [False] * n
    seen[0] = True
    stack = [0]
    count = 1
    while stack:
        u = stack.pop()
        for v in adjacency[u]:
            if not seen[v]:
                seen[v] = True
                count += 1
                stack.append(v)
    return count == n


def normalize_edges(edges):
    out = []
    for edge in edges:
        if len(edge) != 2:
            raise ValueError(f"edge must have two endpoints: {edge!r}")
        u, v = int(edge[0]), int(edge[1])
        if u == v:
            raise ValueError(f"self loop at {u}")
        out.append([min(u, v), max(u, v)])
    return out


def validate_case(case, max_n=64):
    name = case.get("name")
    if not isinstance(name, str) or not name:
        raise ValueError("case needs a non-empty string name")
    n = case.get("n")
    if not isinstance(n, int) or n < 1 or n > max_n:
        raise ValueError(f"{name}: n must be an int in [1, {max_n}], got {n!r}")
    edges = normalize_edges(case.get("edges", []))
    m = case.get("m")
    if m != len(edges):
        raise ValueError(f"{name}: m={m!r} but {len(edges)} edges")
    for u, v in edges:
        if not (0 <= u < n and 0 <= v < n):
            raise ValueError(f"{name}: edge {u},{v} outside 0..{n - 1}")
    if len({(u, v) for u, v in edges}) != len(edges):
        raise ValueError(f"{name}: duplicate edges")
    if not connected(n, edges):
        raise ValueError(f"{name}: graph is not connected")
    has_cards = "cards" in case and case["cards"] is not None
    has_factorized = "base_cards" in case or "edge_selectivities" in case
    if has_cards and has_factorized:
        raise ValueError(f"{name}: cards and base_cards/edge_selectivities are mutually exclusive")
    if has_cards:
        cards = case["cards"]
        if not isinstance(cards, dict):
            raise ValueError(f"{name}: cards must be an object keyed by support bitmask")
        for key, value in cards.items():
            int(key)
            parse_number(value)
    else:
        base_cards = case.get("base_cards")
        selectivities = case.get("edge_selectivities")
        if not isinstance(base_cards, list) or len(base_cards) != n:
            raise ValueError(f"{name}: base_cards must hold n={n} strings")
        if not isinstance(selectivities, list) or len(selectivities) != len(edges):
            raise ValueError(f"{name}: edge_selectivities must hold m={len(edges)} strings")
        for value in base_cards:
            parse_number(value)
        for value in selectivities:
            parse_number(value)
    floor = case.get("card_floor")
    if floor is not None:
        if not isinstance(floor, str):
            raise ValueError(f"{name}: card_floor must be a string or null")
        parse_number(floor)
    return case


def subset_cardinality(n, edges, base_cards, selectivities, members, floor=None):
    """Exact C(S) under the factorized model for a vertex subset."""
    inside = set(members)
    value = Fraction(1)
    for v in inside:
        value *= base_cards[v]
    for (u, v), selectivity in zip(edges, selectivities):
        if u in inside and v in inside:
            value *= selectivity
    if floor is not None and value < floor:
        value = floor
    return value


def case_subset_stats(case, rng, samples=256):
    """Sample connected subsets and summarize exact C(S) in log10."""
    import math

    n = case["n"]
    edges = [tuple(e) for e in case["edges"]]
    if "base_cards" not in case:
        return None
    base = [parse_number(x) for x in case["base_cards"]]
    sel = [parse_number(x) for x in case["edge_selectivities"]]
    floor = parse_number(case["card_floor"]) if case.get("card_floor") else None
    adjacency = [[] for _ in range(n)]
    for u, v in edges:
        adjacency[u].append(v)
        adjacency[v].append(u)
    logs = []
    floored = 0
    for _ in range(samples):
        start = rng.randrange(n)
        members = {start}
        target = rng.randint(2, n)
        frontier = [start]
        while len(members) < target and frontier:
            u = frontier.pop(rng.randrange(len(frontier)))
            for v in adjacency[u]:
                if v not in members:
                    members.add(v)
                    frontier.append(v)
        if len(members) < 2:
            continue
        raw = subset_cardinality(n, edges, base, sel, members)
        if floor is not None and raw < floor:
            floored += 1
        value = max(raw, floor) if floor is not None else raw
        logs.append(math.log10(float(value)))
    if not logs:
        return None
    logs.sort()
    return {
        "samples": len(logs),
        "log10_min": round(logs[0], 3),
        "log10_median": round(logs[len(logs) // 2], 3),
        "log10_max": round(logs[-1], 3),
        "floor_bite_fraction": round(floored / len(logs), 3),
    }


def root_log10_stats(cases):
    """Exact result-cardinality C(V) range across cases, in log10."""
    logs = []
    zero_roots = 0
    for case in cases:
        if "base_cards" not in case:
            continue
        value = Fraction(1)
        bases = [parse_number(x) for x in case["base_cards"]]
        selectivities = [parse_number(x) for x in case["edge_selectivities"]]
        for base in bases:
            value *= base
        for selectivity in selectivities:
            value *= selectivity
        if value == 0:
            zero_roots += 1
            continue
        logs.append(log10_positive(value))
    if not logs:
        return None
    logs.sort()
    return {
        "log10_min": round(logs[0], 2),
        "log10_median": round(logs[len(logs) // 2], 2),
        "log10_max": round(logs[-1], 2),
        "zero_root_cases": zero_roots,
    }


def write_suite(path, cases, provenance, max_n=64):
    """Write cases to a deterministic gzip JSONL file and return its sha256."""
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    digest = hashlib.sha256()
    buffer = io.BytesIO()
    for case in cases:
        line = json.dumps({"input": {"cases": [case]}}, sort_keys=True, separators=(",", ":")) + "\n"
        buffer.write(line.encode("utf-8"))
    payload = buffer.getvalue()
    digest.update(payload)
    with path.open("wb") as raw:
        with gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0) as gz:
            gz.write(payload)
    return {
        "path": str(path.relative_to(SUITE_ROOT.parent)),
        "sha256": digest.hexdigest(),
        "uncompressed_bytes": len(payload),
        "compressed_bytes": path.stat().st_size,
        "max_n": max_n,
        "provenance": provenance,
    }


def write_manifest(path, manifest):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return path


def read_suite(path):
    """Yield cases from a frozen suite (used by the validator)."""
    with gzip.open(path, "rt", encoding="utf-8") as handle:
        for line in handle:
            if not line.strip():
                continue
            record = json.loads(line)
            if "input" in record:
                record = record["input"]
            for case in record["cases"]:
                yield case


def n_histogram(cases):
    histogram = {}
    for case in cases:
        histogram[case["n"]] = histogram.get(case["n"], 0) + 1
    return {str(k): histogram[k] for k in sorted(histogram)}


def declared_max_n(suite):
    """max_n declared by the sibling manifest for this suite file, default 64."""
    manifest_path = suite.parent / "manifest.json"
    if not manifest_path.is_file():
        return 64
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    for record in manifest.get("files", {}).values():
        if record.get("path", "").endswith(suite.name):
            return record.get("max_n", 64)
    return 64


def main(argv):
    """Validate every JSONL suite under benchmarks/."""
    suites = sorted(SUITE_ROOT.glob("*/*.jsonl.gz"))
    if not suites:
        print("no suites found")
        return 1
    failures = 0
    for suite in suites:
        limit = declared_max_n(suite)
        cases = list(read_suite(suite))
        try:
            for case in cases:
                validate_case(case, max_n=limit)
        except ValueError as exc:
            failures += 1
            print(f"FAIL {suite}: {exc}")
            continue
        print(f"ok {suite.relative_to(SUITE_ROOT.parent)} cases={len(cases)} n={n_histogram(cases)}")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

