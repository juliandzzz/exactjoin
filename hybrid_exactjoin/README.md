# Hybrid ExactJoin

Find one cheapest connected, materialized join tree with binary operators and optional cyclic multi-input atoms. Costs are exact rationals. This estimates a plan objective; it does not execute joins.

From this directory:

```sh
cargo test --locked
cargo build --release --locked
target/release/hybrid_exactjoin <<'EOF'
{"solve":{"bases":["4","4","4","4"],"attrs":[[3,"1/4"],[6,"1"],[12,"1"],[9,"1"]],"mode":"nested","policy":"project","compare":true}}
{"tariff":{"prices":["9","9","9","9"],"rows":[7,11,13,14]}}
EOF
```

The first optimum is `76` (`80` with `keep`). The second reply is `"19"`, the joint ceiling of `9^(4/3)`. Each input line must contain one request. The program writes one reply per line, or exits nonzero on invalid input.

## Solve contract

- `bases`: 1–18 positive integer strings. Sites are numbered from zero. `attrs`: up to 128 `[site_mask, factor_string]` pairs. Each nonempty mask names one attribute; duplicates represent distinct attributes. A factor lies in `(0,1]`. An exact string is an integer or `numerator/denominator`, never a floating-point number.
- Sites sharing an attribute are adjacent. The query and every subtree must be connected. For support `S`, multiply all its bases and, per attribute, one factor for each occurrence in `S` after the first. Alternatively, supply `prices`, an object from decimal site masks to nonnegative rational strings for **all and only** connected supports, leaves matching their bases.
- Leaves cost zero. Each join pays its support output, including the root. `binary` admits only binary joins. `flat` also admits atoms joining three or more leaves. `nested` admits atoms above arbitrary child plans. An atom on `k` inputs needs positive incidence rank: the sum of `trace_size − 1` over nonempty exposed attribute traces must be at least `k`.
- `policy` is `keep` or `project`. Keep exposes every attribute incident to a child; Project drops attributes closed inside a nonleaf child. Leaves always expose every attribute. Projection does not discount support outputs.
- An atom also pays the ceiling of the minimum product of input prices raised to fractional cover weights. Each price is `max(1, output)`. Nonnegative weights on the children must sum to at least one on each nonempty attribute trace. The `tariff` request evaluates just this ceiling: `rows` are masks on the supplied input columns, and `prices` must already be at least one.
- `cap` is an optional strict upper bound. An infeasible request returns null `cost` and `tree`. Otherwise the tree contains integer leaf indices and nested arrays of children. `stats` counts search events. `ns` is elapsed solve time including witness replay but not input parsing, support construction or output.
- `compare: true` also reports **uncapped** binary, flat and full all-leaf atom values (null if the latter is illegal). `budget_cap` separately computes necessary, not sufficient, triples of binary cherries, leaf-only atoms and all atoms under that strict bound. Both options can be expensive.

## Library

Build a `Query` once with `Query::new` and pass it to `solve(&query, policy, mode, cap)`. It returns `(Option<Answer>, Stats)`. `Query::replay` checks a full tree independently of the optimizer backpointers. `Query::full_atom`, `Query::budgets` and `tariff` are available separately.

Search uses dense support masks, exact integer ticks, a binary incumbent, memoization, and rank, pin and disjoint-row bounds. Neither the support limit nor pruning guarantees a feasible runtime: the remaining partitions, tight cover systems and powered integers can be large.
