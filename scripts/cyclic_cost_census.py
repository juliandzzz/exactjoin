"""Frozen graph census. Default: TSV group summaries; --cases: one TSV row per query.

Rank = m-n+1. Bridges disconnect on deletion; leaves have original degree one;
peeled vertices are outside the 2-core (entire tree if rank=0). Fractions are
pooled counts, not means of percentages. Each group also gets a cyclic-only row.
JOBLarge is topology only: vertices are FROM aliases, edges are distinct explicit
cross-alias equality pairs, without transitive closure or cardinality inference.
"""

import argparse
import gzip
import json
import re
from collections import defaultdict
from dataclasses import astuple, dataclass, fields
from pathlib import Path

BENCH = Path(__file__).resolve().parents[1] / "benchmarks"
INPUTS = {
    "job-113": "native-inputs.jsonl.gz",
    "ceb-pilot-49": "inputs/native-inputs.jsonl.gz",
    "lfd-conv-388": "conv-instances.jsonl.gz",
    "qgrael-stress": "stress-suite.jsonl.gz",
    "job-large-sql": "queries.sql.gz",
}


@dataclass(frozen=True)
class Case:
    suite: str
    family: str
    model: str
    name: str
    n: int
    m: int
    rank: int
    core: int
    bridges: int
    leaves: int


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--cases",
        action="store_true",
        help="emit per-query records instead of summaries",
    )
    args = parser.parse_args()
    rows = list(census())
    if args.cases:
        emit(*(f.name for f in fields(Case)))
        for row in rows:
            emit(*astuple(row))
        return
    groups = defaultdict(list)
    for row in rows:
        groups[row.suite].append(row)
        if row.family:
            groups[f"{row.suite}/{row.family}"].append(row)
    emit(
        "group",
        "scope",
        "N",
        "tree",
        "rank1",
        "rank2+",
        "n",
        "m",
        "rank",
        "core",
        "bridges",
        "leaves",
        "with_bridge",
        "with_leaf",
        "bridge/edges",
        "leaf/n",
        "peeled/n",
    )
    for group, members in groups.items():
        summary(group, "all", members)
        cyclic = [c for c in members if c.rank]
        if cyclic:
            summary(group, "cyclic", cyclic)


def census():
    for suite, filename in INPUTS.items():
        with gzip.open(BENCH / suite / filename, "rt", encoding="utf-8") as handle:
            if suite == "job-large-sql":
                for name, n, edges in sql_graphs(handle.read()):
                    yield measure(suite, "", "sql-only", name, n, edges)
                continue
            for line in handle:
                (case,) = json.loads(line)["input"]["cases"]
                name, n, edges = case["name"], case["n"], case["edges"]
                if len(edges) != case["m"]:
                    raise ValueError(f"{name}: edge count mismatch")
                if suite in ("lfd-conv-388", "qgrael-stress"):
                    family = name.split("-")[1]
                    if (
                        "cards" in case
                        or "card_floor" in case
                        or len(case["base_cards"]) != n
                        or len(case["edge_selectivities"]) != len(edges)
                    ):
                        raise ValueError(f"{name}: expected raw factorized input")
                    model = "product"
                else:
                    family = ""
                    if (
                        len(case["cards"]) != case["connected_support_count"]
                        or {"base_cards", "edge_selectivities", "card_floor"}
                        & case.keys()
                    ):
                        raise ValueError(f"{name}: expected explicit support table")
                    model = "table"
                yield measure(suite, family, model, name, n, edges)


def sql_graphs(text):
    # The frozen SQL is a flat SELECT with comma FROM and top-level conjuncts.
    prelude, *parts = re.split(r"(?m)^-- query (\d+\.sql)\s*$", text)
    if prelude.strip() or not parts:
        raise ValueError("unexpected SQL record boundary")
    for name, statement in zip(parts[::2], parts[1::2]):
        masked = re.sub(r"'(?:''|[^'])*'", " LITERAL ", statement)
        match = re.fullmatch(
            r"\s*SELECT\s+([^;]+?)\s+FROM\s+([^;]+?)\s+WHERE\s+([^;]+?)"
            r"\s+GROUP\s+BY\s+[^;]+;\s*",
            masked,
            re.DOTALL | re.IGNORECASE,
        )
        if not match or len(re.findall(r"\bSELECT\b", masked, re.IGNORECASE)) != 1:
            raise ValueError(f"{name}: unsupported SELECT")
        aliases = {}
        for item in match[2].split(","):
            relation = re.fullmatch(r"\s*\w+\s+AS\s+(\w+)\s*", item, re.IGNORECASE)
            if not relation or relation[1] in aliases:
                raise ValueError(f"{name}: unexpected or repeated FROM alias: {item}")
            aliases[relation[1]] = len(aliases)
        edges = set()
        for clause in conjuncts(match[3]):
            refs = set(re.findall(r"\b(\w+)\.\w+\b", clause))
            if not refs <= aliases.keys():
                raise ValueError(f"{name}: unknown alias in {clause}")
            if len(refs) > 1:
                if not re.fullmatch(r"\s*\w+\.\w+\s*=\s*\w+\.\w+\s*", clause):
                    raise ValueError(
                        f"{name}: unsupported cross-alias predicate: {clause}"
                    )
                edges.add(tuple(sorted(aliases[a] for a in refs)))
        yield name, len(aliases), edges


def conjuncts(where):
    depth = start = 0
    between = False
    for token in re.finditer(r"[()]|\b(?:AND|OR|BETWEEN)\b", where, re.IGNORECASE):
        word = token[0].upper()
        if word == "(":
            depth += 1
        elif word == ")":
            depth -= 1
            if depth < 0:
                raise ValueError("unmatched closing parenthesis")
        elif depth == 0:
            if word == "OR":
                raise ValueError("top-level disjunction")
            if word == "BETWEEN":
                between = True
            elif between:
                between = False
            else:
                yield where[start : token.start()]
                start = token.end()
    if depth or between:
        raise ValueError("unbalanced WHERE clause")
    yield where[start:]


def measure(suite, family, model, name, n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        if not 0 <= u < n or not 0 <= v < n or u == v or v in adj[u]:
            raise ValueError(f"{name}: malformed edge {(u, v)}")
        adj[u].add(v)
        adj[v].add(u)
    # Low-link DFS counts bridges; peeling independently measures the 2-core.
    seen = {}
    bridges = 0

    def visit(u, parent):
        nonlocal bridges
        low = seen[u] = len(seen)
        for v in adj[u] - {parent}:
            if v in seen:
                low = min(low, seen[v])
            else:
                child = visit(v, u)
                bridges += child > seen[u]
                low = min(low, child)
        return low

    visit(0, -1)
    if len(seen) != n:
        raise ValueError(f"{name}: disconnected graph")
    leaves = sum(len(ns) == 1 for ns in adj)
    peel = [u for u, ns in enumerate(adj) if len(ns) < 2]
    core = n
    while peel:
        u = peel.pop()
        core -= 1
        for v in adj[u]:
            adj[v].remove(u)
            if len(adj[v]) == 1:
                peel.append(v)
        adj[u].clear()
    m = len(edges)
    return Case(suite, family, model, name, n, m, m - n + 1, core, bridges, leaves)


def summary(group, scope, rows):
    def span(values):
        lo, hi = min(values), max(values)
        return str(lo) if lo == hi else f"{lo}..{hi}"

    def fraction(num, den):
        return f"{num}/{den}"

    vertices = sum(c.n for c in rows)
    emit(
        group,
        scope,
        len(rows),
        sum(c.rank == 0 for c in rows),
        sum(c.rank == 1 for c in rows),
        sum(c.rank >= 2 for c in rows),
        *(
            span([getattr(c, k) for c in rows])
            for k in ("n", "m", "rank", "core", "bridges", "leaves")
        ),
        sum(c.bridges > 0 for c in rows),
        sum(c.leaves > 0 for c in rows),
        fraction(sum(c.bridges for c in rows), sum(c.m for c in rows)),
        fraction(sum(c.leaves for c in rows), vertices),
        fraction(sum(c.n - c.core for c in rows), vertices),
    )


def emit(*cells):
    print(*cells, sep="\t")


if __name__ == "__main__":
    main()
