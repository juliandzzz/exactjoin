"""Import the SQLite select5 topologies as a factorized stress suite.

Source: https://github.com/Reminiscent/join-order-benchmark at commit
af68d6cd6984f95c6ad99e5a2ef4e188cad237d0, directory sqlite/queries/select5/
(732 PostgreSQL conversions of the sqllogictest select5.test queries).

The upstream data is degenerate: 64 tables of 9 rows each, all joins PK/FK, all
intermediate results 1.  That makes it useless as a cost model, so this suite
keeps the exact 732 topologies (trees, n = 4..64) and replaces the
cardinalities with deterministic synthetic (b_v, f_e) in the PK/FK regime,
rescaled so C(V) is about 1e5.  Regenerate with the same seed for identical
bytes.
"""

import argparse
import random
import re
import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from bench_suite_io import (
    SUITE_ROOT,
    n_histogram,
    number_string,
    rescale_to_root,
    root_log10_stats,
    validate_case,
    write_manifest,
    write_suite,
)

SOURCE_COMMIT = "af68d6cd6984f95c6ad99e5a2ef4e188cad237d0"
SOURCE_REPO = "https://github.com/Reminiscent/join-order-benchmark"
SEED = 20261210
TARGET_ROOT_LOG10 = 5.0
TABLE = re.compile(r"\bt(\d+)\b")
PREDICATE = re.compile(r"\b([ab])(\d+)\s*=\s*([ab])(\d+)\b")


def parse_query(text):
    """Return (n, edges) for one select5 SQL statement."""
    lower = text.lower()
    from_start = lower.index("from")
    where_start = lower.index("where", from_start)
    tables = sorted({int(number) for number in TABLE.findall(text[from_start:where_start])})
    if not tables:
        raise ValueError("no tables in FROM clause")
    # select5 keeps the global t1..t64 names; the query graph is the induced subgraph.
    vertex = {table: index for index, table in enumerate(tables)}
    edges = set()
    for left, left_index, right, right_index in PREDICATE.findall(text[where_start:]):
        if left == right:
            continue
        table_u, table_v = int(left_index), int(right_index)
        if table_u not in vertex or table_v not in vertex:
            raise ValueError(f"predicate on tables outside FROM: t{table_u}, t{table_v}")
        u, v = vertex[table_u], vertex[table_v]
        if u == v:
            raise ValueError(f"self predicate on t{table_u}")
        edges.add((min(u, v), max(u, v)))
    return len(tables), sorted(edges)


def make_case(path, index):
    text = path.read_text(encoding="utf-8")
    n, edges = parse_query(text)
    rng = random.Random(f"{SEED}:select5:{index}")
    bases = [int(round(10 ** rng.uniform(3.5, 5.5))) for _ in range(n)]
    coefficients = [Fraction(max(1, round(10 ** rng.uniform(-0.3, 0.3) * 1000)), 1000) for _ in edges]
    coefficients = rescale_to_root(bases, edges, coefficients, TARGET_ROOT_LOG10)
    selectivities = [
        number_string(coefficient / max(bases[u], bases[v]))
        for (u, v), coefficient in zip(edges, coefficients)
    ]
    case = {
        "name": f"select5-{index:04d}-n{n:02d}",
        "n": n,
        "m": len(edges),
        "edges": [[u, v] for u, v in edges],
        "base_cards": [str(value) for value in bases],
        "edge_selectivities": selectivities,
    }
    validate_case(case)
    if len(edges) != n - 1:
        raise ValueError(f"{path}: select5 queries are trees, got m={len(edges)} for n={n}")
    return case


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", default="/tmp/join-order-ext/reminiscent-job/sqlite/queries/select5")
    args = parser.parse_args()
    directory = Path(args.source)
    files = sorted(directory.glob("*.sql"))
    if len(files) != 732:
        raise SystemExit(f"expected 732 select5 conversions, found {len(files)}")
    cases = [make_case(path, index) for index, path in enumerate(files)]
    record = write_suite(
        SUITE_ROOT / "sqlite-select5/select5-trees.jsonl.gz",
        cases,
        {"source": f"{SOURCE_REPO}@{SOURCE_COMMIT}",
         "paths": "sqlite/queries/select5/*.sql",
         "upstream": "SQLite sqllogictest select5.test"},
    )
    manifest = {
        "suite": "sqlite-select5",
        "description": "SQLite select5 tree topologies (n = 4..64) with synthetic PK/FK-regime cardinalities.",
        "source_repository": SOURCE_REPO,
        "source_commit": SOURCE_COMMIT,
        "source_paths": "sqlite/queries/select5/*.sql",
        "upstream_artifact": "sqllogictest select5.test (732 queries, 12 per size, n = 4..64, every graph a tree)",
        "case_count": len(cases),
        "n_distribution": n_histogram(cases),
        "root_cardinality_log10": root_log10_stats(cases),
        "topology": "trees, m = n - 1; edges are the select5 a_i = b_j predicates",
        "cardinality_model": "synthetic: b_v log-uniform in [3e3, 3e5]; f_e = c_e / max(b_u, b_v) with c_e log-uniform in [0.5, 2]; one exact rational rescale so C(V) ~ 1e5.",
        "why_synthetic_cards": "the upstream data has 9 rows per table, so the authentic (b_v, f_e) would make every intermediate result 1 and every plan cost equal.",
        "seed": SEED,
        "generator": "scripts/import_sqlite_select5.py",
        "files": {"instances": record},
    }
    write_manifest(SUITE_ROOT / "sqlite-select5/manifest.json", manifest)
    print({"cases": len(cases), "n": manifest["n_distribution"]})


if __name__ == "__main__":
    main()

