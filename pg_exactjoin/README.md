# ExactJoin for PostgreSQL 17

Load the PGXS module into a session to enable the `join_search_hook`. Build the Rust library first, then the module against **the same major version** as the server. No SQL objects or server restart are needed.

```sh
cargo build --release --manifest-path solver/Cargo.toml
make -C pg_exactjoin PG_CONFIG=/path/to/pg_config
# Optional live regression in an isolated database, using PGHOST/PGPORT/PGDATABASE:
python3 -B pg_exactjoin/test_modes.py pg_exactjoin/pg_exactjoin.dylib
```

Use the built module’s absolute path (`.so` instead of `.dylib` on Linux). The server process needs access to both libraries.

```sql
LOAD '/absolute/path/to/pg_exactjoin/pg_exactjoin.dylib';
SET exactjoin.log_stats = on;
SET exactjoin.mode = 'practical';  -- default
-- EXPLAIN (ANALYZE, TIMING OFF) your SELECT here
```

## Search policy

- **`practical`** uses native PostgreSQL dynamic programming up to `exactjoin.dp_core_limit` (11; range 2–16). On larger incidence trees it first contracts certified connected subtrees. Aliases carrying interesting pathkeys stay separate. Each internal join is costed through `make_join_rel`; PostgreSQL then searches the remaining supernodes with `standard_join_search`. The frozen splits constrain the search; this is not full physical optimization over every original tree.
- For **inner-only** searches whose core is still too large, a **single** exact tied-EC plan is attempted on the original input with `exactjoin.practical_timeout_ms` (5 ms by default). This is a cooperative solver deadline, **not** a total planning cap. K>1 pooling is reserved for research: extra logical alternatives can lead PostgreSQL to underestimate an indexed nested loop. On timeout, unsupported input or replay rejection, the hook delegates to the preceding hook or native PG (including GEQO when enabled above its threshold).
- **`exact`** (`research` alias) restores the logical optimizer. `exactjoin.ec_mode=auto` uses tied ECs for incidence trees, otherwise the historical pairwise model; `tied` and `clique` force their respective models. `exactjoin.ec_topk` (1–32) controls pooled tied-EC replay. `exactjoin.timeout_ms` defaults to 500 ms. Certification applies to the logical model only, not PostgreSQL’s rounded estimates, pooled physical choices or elapsed time.
- **`off`** or `exactjoin.enabled=off` delegates without optimization. `exactjoin.min_rels` (3) and `exactjoin.log_stats` (off) apply to both active modes.

The hook needs one ungrouped search containing all base aliases. For long explicit JOIN chains, consider raising `join_collapse_limit` and `from_collapse_limit` in that session. The hook changes no planner GUCs. Inner-only searches require connected simple int4 Var equivalence classes (ECs) and no residual join clauses.

### LEFT JOIN and semijoins in practical mode

When PG17 retains `LEFT` or `SEMI` constraints (for example after flattening `EXISTS` or `IN`), PostgreSQL still decides every special join. Both minimum sides and the entire syntactic right side stay separate, as do nullable aliases, participants in residual or delayed clauses, ECs crossing syntactic boundaries and aliases carrying interesting pathkeys. A left join on a fact key therefore pins the fact table: a plain star may not shrink, but independent dimension–subdimension pairs can.

Above the core limit, the hook runs the reducer separately on eligible inner EC tree components. Only a forest that reaches the limit is replayed. A larger mixed core delegates **without** trying a whole-query logical plan. `FULL`, `ANTI`, lateral dependencies, placeholders, split join groups and other unsupported inputs delegate; `exact` delegates all retained special joins. PostgreSQL may already have converted a null-rejecting left join to an inner join before calling the hook.

With `exactjoin.log_stats=on`, `engine=dp-core n=16 core=11 pinned=2 left=1 semi=0` reports a successful native DP handoff with five inner splits frozen. `delegate=geqo` records an actual call to GEQO, including in `mode=off` when logging is enabled.

## Optional stale-statistics guard (PG17)

```sql
SET exactjoin.mode = practical;
SET exactjoin.probe_guard = 10;   -- integer 1..10; 1 (default) disables the guard
```

After a successful practical search **without special joins**, the guard considers only a sole unordered, unparameterized final inner Nested Loop with a direct parameterized Index Scan. It needs a sequential alternative for that table and a single hashable clause. Fractional plans, partial alternatives, absent change evidence, `track_counts=off` and `enable_hashjoin=off` skip the comparison. It does not enable pooled replay or affect `exact`, `off` or delegated searches.

For each filtered outer base, estimate possible growth from `n_mod_since_analyze` divided by its estimated qualifying rows, capped by the estimated table size and the configured factor. Use the largest growth factor `u`, not a product. PG17 re-costs that loop and a reverse hash build on the same outer input at probe multipliers `max(1 / probe_guard, 2 - u)`, `1`, and `u`. A single-batch hash at all three points replaces the loop only if it has strictly lower worst cost relative to the cheaper path per point and costs at most 10% more at nominal rows. With `log_stats=on`, a comparison reports both cost triples, batch counts and the decision.

This is a heuristic for stale filters, not a row bound or a latency guarantee. Counts may lag or include unrelated updates. A HOT update can change an unindexed filter column just as easily as an unrelated label; PG17 does not report the affected columns in these counters. It cannot detect fresh-statistics correlation errors, fix earlier joins or guarantee against spills. It does not refresh statistics or invalidate cached plans; `ANALYZE` remains the first remedy.

## Structural guarantee

`exactjoin_preprocess_ec` accepts the same tied-EC CSR input as the EC solver, plus one pin byte per alias and a positive target. Its postorder forest is consistent with **some** optimum for root-inclusive logical output cost, using exact binary64 values and any common charge floor. For mixed queries this guarantee concerns each induced inner component in isolation, not the complete query. It does not certify PostgreSQL latency. The reducer uses adjacent exchanges, subtree product bounds, sorted star spines, a neutral-dimension snowflake rule, and single-EC reductions (including expanding identical weighted twins). It returns an oversized core rather than forcing an uncertified contraction. Run `cargo test --manifest-path solver/Cargo.toml --lib preprocess` for the independent before/after subset-DP checks.
