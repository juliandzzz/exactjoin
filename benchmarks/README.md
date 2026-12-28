# Frozen benchmark suites

Factorized join-order instances used to evaluate the exact solver. Every suite is a
gzip of JSONL records; each record is `{"input": {"cases": [<case>]}}` with

```json
{"name": "nr-tree-n040-000", "n": 40, "m": 39,
 "edges": [[0, 1], [1, 2]],
 "base_cards": ["51000", "229000"],
 "edge_selectivities": ["1/118490000"],
 "card_floor": "1"}
```

C(S) = prod_{v in S} b_v * prod_{e in E(S)} f_e, exact rationals, optionally clamped at
`card_floor`. Graphs are connected, simple, undirected and 0-based. The native solver
accepts up to 128 relations, including the 400 wide NR trees. Numbers may be integers,
decimals, scientific notation or `p/q` rationals; consumers parse them exactly.

| Suite | File | Cases | n | Model |
|---|---|---:|---|---|
| `job-113` | `job-113/native-inputs.jsonl.gz` | 113 | 4-17 | per-subproblem `cards` (pre-existing) |
| `neumann-radke-trees` | `nr-trees-n20-60.jsonl.gz` | 500 | 20-60 | factorized, unfloored |
| `neumann-radke-trees` | `nr-trees-n70-100.jsonl.gz` | 400 | 70-100 | factorized, unfloored, wide support masks |
| `lfd-conv-388` | `conv-instances.jsonl.gz` | 388 | 2-18 | factorized, unfloored (TPC-H/TPC-DS/LDBC/JOB) |
| `qgrael-stress` | `stress-suite.jsonl.gz` | 152 | 12-36 | factorized, unfloored |
| `sqlite-select5` | `select5-trees.jsonl.gz` | 732 | 4-64 | factorized, unfloored |
| `job-large-sql` | `queries.sql.gz` | 124 | 8-34 | SQL only, no cardinalities |

Each directory carries a `manifest.json` with the exact source repository, commit,
per-file sha256 and the verified cost-model notes. Do not edit the generated files by
hand: regenerate them from the importers, which are deterministic.

```
python3 scripts/import_lfd_vldb26.py   --source /tmp/join-order-ext/lfd-vldb26
python3 scripts/import_sqlite_select5.py --source /tmp/join-order-ext/reminiscent-job/sqlite/queries/select5
python3 scripts/gen_stress_workloads.py
python3 scripts/bench_suite_io.py      # validates every suite under benchmarks/
```

`scripts/bench_suite_io.py` is also the shared library the producers import: schema
validation, exact `C(S)` evaluation, deterministic gzip writing and manifests.

