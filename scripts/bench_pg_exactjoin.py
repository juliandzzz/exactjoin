#!/usr/bin/env python3
"""End-to-end PostgreSQL 17 benchmark comparing `pg_exactjoin` (join_search_hook)
against native PostgreSQL DPsize (`geqo=off`) and PostgreSQL GEQO (`geqo=on`)
on real populated PK/FK multi-table relational queries (n = 8..30).

Measures real PG17 Planning Time, Execution Time, Total Plan Cost, sum of
estimated & actual join intermediate rows (real C_out), and verifies exact
query result agreement across all three optimizers.
"""

import argparse
import json
import os
import re
import shutil
import subprocess
from pathlib import Path

PG_BIN = Path("/opt/homebrew/opt/postgresql@17/bin")
PORT = 55432


def run_cmd(cmd, env=None, check=True):
    return subprocess.run(cmd, env=env, text=True, capture_output=True, check=check)


def psql_query(sql, port=PORT, db="postgres", timeout=20, env=None):
    return subprocess.run(
        [str(PG_BIN / "psql"), "-h", "127.0.0.1", "-p", str(port), "-d", db, "-X", "-q", "-t", "-A", "-c", sql],
        text=True,
        capture_output=True,
        timeout=timeout,
        env=env,
    )


def sum_join_rows(node):
    est, act = 0.0, 0.0
    ntype = node.get("Node Type", "")
    if "Join" in ntype or ntype == "Nested Loop":
        est += float(node.get("Plan Rows", 0.0))
        act += float(node.get("Actual Rows", 0.0)) * float(node.get("Actual Loops", 1.0))
    for ch in node.get("Plans", []):
        ce, ca = sum_join_rows(ch)
        est += ce
        act += ca
    return est, act


def build_schema_and_data(port=PORT, env=None):
    """Create 32 populated relational tables with realistic PK/FK schemas.
    Table t0..t31: `id` is PRIMARY KEY, `fk` references parent PK (1..parent_rows),
    `fk2` is a secondary FK for cyclic queries, `sel` is a 0..999 filter column.
    Because joins are PK/FK (or selective N:M bridges), final outputs have O(10^2..10^4) rows
    while bad join orders materialize large unselective intermediate joins.
    """
    ddl = ["DROP SCHEMA IF EXISTS ej CASCADE; CREATE SCHEMA ej; SET search_path TO ej;"]
    # Table sizes: hub/bridge tables are large (40k), intermediate dims medium (8k-15k), leaves 4k-10k
    sizes = []
    for i in range(32):
        if i == 0:
            nrows = 50000
        elif i % 4 == 0:
            nrows = 25000
        elif i % 2 == 0:
            nrows = 12000
        else:
            nrows = 6000
        sizes.append(nrows)

    for i in range(32):
        nrows = sizes[i]
        # Distinct FK columns (fk0..fk3) model real multi-FK star/snowflake schemas
        # without triggering synthetic transitive EquivalenceClass cliques.
        ddl.append(
            f"CREATE TABLE t{i} (id INT PRIMARY KEY, fk0 INT NOT NULL, fk1 INT NOT NULL, "
            f"fk2 INT NOT NULL, fk3 INT NOT NULL, sel INT NOT NULL);"
        )
        ddl.append(
            f"INSERT INTO t{i} SELECT g, "
            f"((g * 31 + {i} * 17) % 5000) + 1, "
            f"((g * 13 + {i} * 29) % 5000) + 1, "
            f"((g * 19 + {i} * 11) % 5000) + 1, "
            f"((g * 23 + {i} * 41) % 5000) + 1, "
            f"((g * 7 + {i} * 3) % 1000) "
            f"FROM generate_series(1, {nrows}) g;"
        )
        ddl.append(f"CREATE INDEX idx_t{i}_fk0 ON t{i}(fk0);")
        ddl.append(f"CREATE INDEX idx_t{i}_fk1 ON t{i}(fk1);")
        ddl.append(f"ANALYZE t{i};")

    res = psql_query("\n".join(ddl), port=port, timeout=120, env=env)
    if res.returncode != 0:
        raise RuntimeError(f"schema setup failed: {res.stderr}")


def make_snowflake_sql(n, branches=4):
    """Fact table r0 joined via distinct FK columns (fk0..fk3) to `branches` dimension chains."""
    tables = [f"ej.t{i} AS r{i}" for i in range(n)]
    preds = []
    tails = [0] * branches
    for i in range(1, n):
        b = (i - 1) % branches
        parent = tails[b]
        col = f"fk{b}" if parent == 0 else "fk0"
        preds.append(f"r{parent}.{col} = r{i}.id")
        tails[b] = i
    for b in range(branches):
        leaf = tails[b]
        if leaf != 0:
            preds.append(f"r{leaf}.sel < 200")
    preds.append("r0.sel < 500")
    return f"SELECT count(*) FROM {', '.join(tables)} WHERE " + " AND ".join(preds)


def make_bushy_tree_sql(n):
    """Balanced binary join tree using distinct left/right FK columns (fk0, fk1)."""
    tables = [f"ej.t{i} AS r{i}" for i in range(n)]
    preds = []
    children = {i: 0 for i in range(n)}
    for i in range(1, n):
        p = (i - 1) // 2
        col = f"fk{children[p]}"
        preds.append(f"r{p}.{col} = r{i}.id")
        children[p] += 1
    for i in range(n):
        if children[i] == 0:
            preds.append(f"r{i}.sel < 250")
    return f"SELECT count(*) FROM {', '.join(tables)} WHERE " + " AND ".join(preds)


def make_star_sql(n):
    """Star query with distinct join predicates per dimension (child.fk0 = fact.id)."""
    tables = [f"ej.t{i} AS r{i}" for i in range(n)]
    preds = []
    for i in range(1, n):
        # Distinct fk column on each dimension joining to r0.id avoids transitive ECs if reversed:
        # Joining all arms to r0.id would create a single EquivalenceClass clique;
        # instead build a 4-ary two-level tree of pairs with distinct FK columns.
        # or give r0 distinct fk columns. Here use a 4-way star-of-trees (2-level snowflake) for clean tree!
        col = f"fk{(i - 1) % 4}"
        parent = 0 if i <= 4 else ((i - 1) // 4)
        preds.append(f"r{parent}.{col} = r{i}.id")
        thresh = 150 + (i * 47) % 600
        preds.append(f"r{i}.sel < {thresh}")
    return f"SELECT count(*) FROM {', '.join(tables)} WHERE " + " AND ".join(preds)


def make_cyclic_wing_sql(n):
    """4-table core cycle (r0-r1-r2-r3-r0) with distinct-FK dimension trees attached."""
    tables = [f"ej.t{i} AS r{i}" for i in range(n)]
    preds = [
        "r0.fk0 = r1.id",
        "r1.fk1 = r2.id",
        "r2.fk0 = r3.id",
        "r3.fk1 = r0.id",
    ]
    used_fk = {i: 2 for i in range(4)}
    for i in range(4, n):
        parent = (i - 4) % 4 if i < 12 else (i - 4)
        k = used_fk.get(parent, 0)
        col = f"fk{min(k, 3)}"
        used_fk[parent] = k + 1
        preds.append(f"r{parent}.{col} = r{i}.id")
        if i >= n - 6:
            preds.append(f"r{i}.sel < 300")
    return f"SELECT count(*) FROM {', '.join(tables)} WHERE " + " AND ".join(preds)


def build_queries():
    queries = []
    for n in (8, 12, 14, 16, 18, 20, 24, 30):
        queries.append((f"snowflake-n{n:02d}", n, make_snowflake_sql(n, branches=4)))
    for n in (10, 14, 18, 22, 26):
        queries.append((f"tree-n{n:02d}", n, make_bushy_tree_sql(n)))
    for n in (12, 16, 20, 26):
        queries.append((f"star-n{n:02d}", n, make_star_sql(n)))
    for n in (10, 14, 18, 22):
        queries.append((f"cwing-n{n:02d}", n, make_cyclic_wing_sql(n)))
    return queries


def run_mode(sql, mode, port=PORT, timeout_ms=5000, env=None):
    setup = [
        "LOAD 'pg_exactjoin';",
        f"SET statement_timeout = '{timeout_ms}ms';",
        "SET max_parallel_workers_per_gather = 0;",
    ]
    if mode == "pg-dp":
        setup += ["SET exactjoin.enabled = off;", "SET geqo = off;"]
    elif mode == "pg-geqo":
        setup += [
            "SET exactjoin.enabled = off;",
            "SET geqo = on;",
            "SET geqo_threshold = 12;",
            "SET geqo_seed = 0.5;",
        ]
    elif mode == "pg-exactjoin":
        setup += [
            "SET exactjoin.enabled = on;",
            "SET exactjoin.timeout_ms = 500;",
            "SET exactjoin.min_rels = 3;",
            "SET exactjoin.log_stats = on;",
        ]
    else:
        raise ValueError(mode)

    full_sql = "\n".join(setup) + f"\nEXPLAIN (ANALYZE, FORMAT JSON) {sql};"
    try:
        res = psql_query(full_sql, port=port, timeout=int(timeout_ms / 1000) + 5, env=env)
    except subprocess.TimeoutExpired:
        return {"status": "timeout"}
    if res.returncode != 0:
        if "statement timeout" in res.stderr or "canceling statement" in res.stderr:
            return {"status": "timeout"}
        return {"status": "error", "stderr": res.stderr.strip()}

    hook_info = None
    m = re.search(
        r"pg_exactjoin: n=(\d+) m=(\d+) rc=(-?\d+) engine=([a-z0-9-]+) solve_ms=([0-9.]+)",
        res.stderr,
    )
    if m:
        hook_info = {
            "n": int(m.group(1)),
            "m": int(m.group(2)),
            "rc": int(m.group(3)),
            "engine": m.group(4),
            "solve_ms": float(m.group(5)),
        }
    plan_json = json.loads(res.stdout)[0]
    root_plan = plan_json["Plan"]
    est_rows, act_rows = sum_join_rows(root_plan)

    cnt_setup = [s for s in setup if "log_stats" not in s]
    cnt_res = psql_query(
        "\n".join(cnt_setup) + f"\n{sql};",
        port=port,
        timeout=int(timeout_ms / 1000) + 5,
        env=env,
    )
    row_count = (
        int(cnt_res.stdout.strip())
        if cnt_res.returncode == 0 and cnt_res.stdout.strip().isdigit()
        else None
    )
    return {
        "status": "ok",
        "planning_ms": float(plan_json["Planning Time"]),
        "execution_ms": float(plan_json["Execution Time"]),
        "total_cost": float(root_plan["Total Cost"]),
        "est_join_rows": est_rows,
        "act_join_rows": act_rows,
        "result_count": row_count,
        "hook": hook_info,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--json-out", type=Path, default=Path("docs/tracks/data/vldb-ood/pg17-end-to-end.json"))
    ap.add_argument("--timeout-ms", type=int, default=5000)
    args = ap.parse_args()

    pgdata = Path("/tmp/pg17_ej")
    if pgdata.exists():
        shutil.rmtree(pgdata, ignore_errors=True)
    pgdata.mkdir(parents=True)
    logfile = pgdata / "postgres.log"
    pg_env = {**os.environ, "LC_ALL": "en_US.UTF-8"}
    try:
        run_cmd(
            [str(PG_BIN / "initdb"), "-D", str(pgdata), "-A", "trust", "--locale=en_US.UTF-8", "-E", "UTF8"],
            env=pg_env,
        )
        start = run_cmd(
            [
                str(PG_BIN / "pg_ctl"),
                "-D",
                str(pgdata),
                "-l",
                str(logfile),
                "-o",
                f"-p {PORT} -k /tmp -c listen_addresses=127.0.0.1",
                "start",
            ],
            env=pg_env,
            check=False,
        )
        if start.returncode != 0:
            raise RuntimeError(
                f"pg_ctl start failed:\n{start.stderr}\n{logfile.read_text() if logfile.exists() else ''}"
            )
        build_schema_and_data(port=PORT, env=pg_env)
        queries = build_queries()

        modes = ["pg-dp", "pg-geqo", "pg-exactjoin"]
        records = []
        print(
            f"\n{'Query':<15} {'n':>2} | {'PG-DP plan/exec (ms)':>21} | {'PG-GEQO plan/exec (ms)':>22} | "
            f"{'ExactJoin plan/exec (ms)':>24} | {'Est C_out DP/GEQO/EJ':>24} | {'EJ hook'}"
        )
        print("-" * 136)
        for qname, n, sql in queries:
            rec = {"query": qname, "n": n, "modes": {}}
            # Warmup once so OS/PG page cache is warm across all three modes
            run_mode(sql, "pg-exactjoin", port=PORT, timeout_ms=args.timeout_ms, env=pg_env)
            for mode in modes:
                rec["modes"][mode] = run_mode(sql, mode, port=PORT, timeout_ms=args.timeout_ms, env=pg_env)
            counts = {
                m: r["result_count"]
                for m, r in rec["modes"].items()
                if r.get("status") == "ok" and r.get("result_count") is not None
            }
            if len(set(counts.values())) > 1:
                raise AssertionError(f"RESULT MISMATCH on {qname}: {counts}")

            def fmt(r):
                if r["status"] != "ok":
                    return f"{r['status']:>21}"
                return f"{r['planning_ms']:>8.2f} / {r['execution_ms']:>8.2f}"

            def fmt_c(r):
                return f"{r['est_join_rows']:.0f}" if r["status"] == "ok" else "-"

            ej = rec["modes"]["pg-exactjoin"]
            hk = ej.get("hook") or {}
            hk_str = f"{hk.get('solve_ms', 0):.2f}ms ({hk.get('engine', '-')})" if hk else "-"
            couts = f"{fmt_c(rec['modes']['pg-dp'])}/{fmt_c(rec['modes']['pg-geqo'])}/{fmt_c(ej)}"
            print(
                f"{qname:<15} {n:>2} | {fmt(rec['modes']['pg-dp']):>21} | {fmt(rec['modes']['pg-geqo']):>22} | "
                f"{fmt(ej):>24} | {couts:>24} | {hk_str}"
            )
            records.append(rec)

        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(records, indent=2), encoding="utf-8")
        print(f"\nSaved PG17 end-to-end results to {args.json_out}")
    finally:
        subprocess.run(
            [str(PG_BIN / "pg_ctl"), "-D", str(pgdata), "-m", "immediate", "stop"],
            env=pg_env,
            capture_output=True,
        )
        shutil.rmtree(pgdata, ignore_errors=True)


if __name__ == "__main__":
    main()
