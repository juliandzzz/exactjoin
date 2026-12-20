"""Run against an isolated PG17 database with LOAD permission and psql on PATH."""

import subprocess
import sys
from pathlib import Path

SETUP = """
LOAD :'module';
SET client_min_messages = notice;
SET exactjoin.log_stats = on;
SET exactjoin.ec_topk = 5;
CREATE TEMP TABLE dim (id int PRIMARY KEY, label int);
INSERT INTO dim SELECT i, i%2 FROM generate_series(1,8) i;
CREATE TEMP TABLE fact (a int, b int, c int);
INSERT INTO fact SELECT i,i,i FROM generate_series(1,8) i;
ANALYZE dim; ANALYZE fact;
CREATE TEMP TABLE opt (id int);
INSERT INTO opt VALUES (1),(1),(NULL);
ANALYZE opt;
"""
STAR = (
    "FROM fact f JOIN dim a ON f.a=a.id JOIN dim b ON f.b=b.id JOIN dim c ON f.c=c.id"
)
COUNT = f"SELECT count(*) {STAR}"


def verify(module, query, rows, expected, settings=""):
    result = subprocess.run(
        ["psql", "-XAtqw", "-v", "ON_ERROR_STOP=1", "-v", f"module={module}"],
        check=False,
        input=f"{SETUP}\n{settings}\n{query};\n",
        text=True,
        capture_output=True,
        timeout=30,
    )
    notices = [s for s in result.stderr.splitlines() if "pg_exactjoin:" in s]
    if (
        result.returncode
        or result.stdout.splitlines() != rows
        or any(not any(part in line for line in notices) for part in expected)
        or (not expected and notices)
    ):
        raise AssertionError((settings, query, result.stdout, result.stderr))


def main(module):
    limit = "SET exactjoin.dp_core_limit = 3;"
    verify(module, COUNT, ["8"], ["engine=dp-core n=4 core=4"])
    verify(module, COUNT, ["8"], ["engine=dp-core n=4 core=3 pinned=0"], limit)
    verify(
        module,
        f"SELECT DISTINCT a.label {STAR} ORDER BY a.label",
        ["0", "1"],
        ["engine=dp-core n=4 core=3 pinned=1"],
        limit,
    )
    # Pinning the hub prevents all contractions. Practical must not pool K=5.
    verify(
        module,
        f"SELECT f.a {STAR} ORDER BY f.a",
        list("12345678"),
        ["preprocess n=4 core=4", "plans=1 "],
        limit + " SET exactjoin.practical_timeout_ms = 100;",
    )
    verify(module, COUNT, ["8"], ["plans=5 "], "SET exactjoin.mode = exact;")
    verify(module, COUNT, ["8"], ["plans=5 "], "SET exactjoin.mode = research;")
    verify(
        module,
        COUNT,
        ["8"],
        ["plans=1 "],
        "SET exactjoin.mode = exact; SET exactjoin.ec_mode = clique;",
    )
    verify(module, COUNT, ["8"], [], "SET exactjoin.mode = off;")
    verify(module, COUNT, ["8"], [], "SET exactjoin.enabled = off;")
    verify(
        module,
        "SELECT count(c.id) FROM fact f JOIN dim a ON f.a=a.id "
        "LEFT JOIN dim c ON f.c=c.id AND c.label=1",
        ["4"],
        ["engine=dp-core n=3 core=3 pinned=2 left=1 semi=0"],
    )
    left = f"SELECT count(*), count(o.id) {STAR} LEFT JOIN opt o ON a.label=o.id"
    verify(
        module,
        left,
        ["12|8"],
        ["engine=dp-core n=5 core=3 pinned=2 left=1 semi=0"],
        limit,
    )
    semi = ["engine=dp-core n=5 core=3 pinned=2 left=0 semi=1"]
    verify(module, COUNT + " WHERE a.label IN (SELECT id FROM opt)", ["4"], semi, limit)
    verify(
        module,
        COUNT + " WHERE EXISTS (SELECT FROM opt WHERE id=a.label)",
        ["4"],
        semi,
        limit,
    )
    # A pinned hub leaves only isolates. Never run the whole-query EC solver.
    verify(
        module,
        f"SELECT count(o.id) {STAR} LEFT JOIN opt o ON f.a=o.id",
        ["2"],
        ["fallback n=5"],
        limit,
    )
    verify(module, left, ["12|8"], ["fallback n=5"], "SET exactjoin.mode = exact;")
    verify(
        module,
        COUNT + " WHERE NOT EXISTS (SELECT FROM opt WHERE id=a.label)",
        ["4"],
        ["fallback n=5"],
        limit,
    )
    verify(
        module,
        f"SELECT count(o.id) {STAR} FULL JOIN opt o ON a.label=o.id",
        ["8"],
        ["fallback n=4"],
        limit,
    )
    verify(
        module,
        f"SELECT count(*) {STAR} LEFT JOIN opt o ON o.id=a.label WHERE o.id IS NULL",
        ["4"],
        ["fallback n=5"],
        limit,
    )
    verify(module, COUNT + " WHERE b.label < c.id", ["7"], ["fallback n=4"])
    verify(
        module,
        "SELECT count(*) FROM fact f JOIN dim a ON f.a=a.id "
        "CROSS JOIN LATERAL (SELECT b.id FROM dim b WHERE b.id=f.b LIMIT 1) q",
        ["8"],
        ["fallback n=3"],
    )
    verify(
        module,
        "SELECT count(*) FROM fact f JOIN dim a ON f.a=a.id "
        "JOIN dim c ON c.id=f.c+a.label",
        ["8"],
        ["fallback n=3"],
    )


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve(strict=True))
