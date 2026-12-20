# ExactJoin: Exact Bushy Join Ordering Without Cross Products

Complexity theory, machine-checked Lean 4 formalizations (**344 modules, 3,172 public theorems, zero `sorry`**), exact Rust solver, PostgreSQL 17 extension, local cost-model classification, tree-tensor-network contraction dichotomy, fixed-scale smoothed analysis, multi-query/distributed/adaptive optimization, and post-reduction/SQL-operator/inequality/sampling join ordering.


## Papers (`papers/`)

LaTeX sources live under `papers/`; compiled PDFs are published as [GitHub Release assets](https://github.com/juliandzzz/exactjoin/releases/latest):

- **[`exactjoin-theory.pdf`](https://github.com/juliandzzz/exactjoin/releases/latest/download/exactjoin-theory.pdf)** ([source](papers/theory/main.tex), 101 pp.) — *Bushy Join Ordering Without Cross Products: Complexity and Structure*. Complete single-query complexity and structural landscape: $\mathrm{NP}$/$\mathrm{W}[1]$-hardness, diameter-$4$ and subcubic strong $\mathrm{NP}$-hardness, $F = 1$ floor phase transition, cherry-uniqueness dichotomy, fixed-$h$ $h \le 2$ in $\mathrm{P}$ vs.\ $h = h_D = 3$ $\mathrm{NP}$-complete with deterministic FPTAS and uniform quasipolynomial $2^{O(\log^4 n)}$ unary reduction, directional approximability trichotomy, distribution-free tight $<4$-approximation on reduced acyclic databases, cross-anchor $\mathrm{FPT}$ rewiring, symmetry quotients, minor-closed tree-class dichotomy, bottleneck-tree hardness, fixed-scale ($\sigma = 1$) smoothed hardness, $n^{-1/2}$ budget phase transitions, and single-query optimality certificates, formalized in `lean/JoinOrder/` and `lean/JoinOrderNext/`.
- **[`exactjoin-systems.pdf`](https://github.com/juliandzzz/exactjoin/releases/latest/download/exactjoin-systems.pdf)** ([source](papers/exactjoin/main.tex), 47 pp.) — *ExactJoin: Certifying Optimal Bushy Join Orders with Structural Reductions*. Four-layer Rust solver architecture (`solver/`, including exact terminal-tail/subtree certificates closing 334/400 `nr70-100` hard trees), Maximum-Touch contracting-comb exact/FPTAS engine (`mt-exact`, `mt-fptas`), PostgreSQL 17 `join_search_hook` integration (`pg_exactjoin/`, including `practical` conflict-aware `LEFT`/`SEMI-JOIN` partial preprocessing, opt-in `probe_guard`, and interior nested-loop guard), standalone Rust `hybrid_exactjoin/` cyclic Nested Binary+WCOJ solver, and structured four-pillar evaluation across `JOB-113`, `CEB-49`, `OOD-NR`, `OOD-Topologies`, and bounded-core-leaf comb suites.
- **[`beyond-classical-join-ordering.pdf`](https://github.com/juliandzzz/exactjoin/releases/latest/download/beyond-classical-join-ordering.pdf)** ([source](papers/beyond-classical/main.tex), 116 pp.) — *Beyond Classical Join Ordering: Cost Models, Real Operators, and Dynamic Execution*. Unified companion monograph asking what physical or semantic state an optimizer must track beyond joined subsets: star-level local-exchange ($D^2 F_a$ dichotomy) and finite-row denominator-budget meta-theory; Part~I local cost-model gauge equivalence ($\Sigma\mathrm{IR}$ refutation of sort–merge on 4 relations, ASI rigidity, $h=1$ cliffs), fractional `LIMIT`, parallel/memory scheduling, and spill-aware ordering; Part~II post-reduction acyclic joins and SIP, eager `GROUP BY` pushdown, static/weighted IVM and semi-naive recursive plan portfolios, non-equi band joins, and sampling mixtures; Part~III shared-subplan multi-query DAGs, distributed shuffle/broadcast-hybrid execution, and online adaptive ordering with revealed cardinalities and cache restarts (`CostEquivalence`, `Wave11`–`Wave16` Lean certificates + exact Python/PG17/Rust audits).
- **[`ttn-contraction.pdf`](https://github.com/juliandzzz/exactjoin/releases/latest/download/ttn-contraction.pdf)** ([source](papers/ttn-contraction/main.tex), 26 pp.) — *Exact Contraction of Tree Tensor Networks: A Complexity Dichotomy and Structural Reductions*. Resolves unrestricted bushy OMS contraction without outer products: $O(n \log n)$ on closed integer TTNs, unconditional Steiner trimming, polynomial time for uniform-$d$, every fixed finite non-unit bond alphabet $D \subset [2, K]$, and all heterogeneous open integer caterpillars, sharp $\mathrm{NP}$-completeness at diameter $4$ / $\Delta = 3$ for unbounded $d_e \ge 2$, and uniform-$d$ cyclic $K_{2, 2m}$ at $h_D = 2$, with core structural theorems formalized in `TensorContraction` (22 modules / 270 theorems).

## Lean 4 Formalization (`lean/`)

Verified on `leanprover/lean4:v4.35.0` (pinned `mathlib4` commit `56a00585`) with **zero `sorry`** and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`) across **344 modules and 3,172 public theorem endpoints**:

- **`lean/JoinOrder/`** (30 modules, 915 public theorems; default target) — Formalizes all 29 core numbered results of `papers/theory/main.pdf` (receipts in [`lean/lean_verification.log`](lean/lean_verification.log)).
- **`lean/JoinOrderNext/`** (314 modules, 2,257 public theorems; sibling library) — Self-contained developments spanning `CostEquivalence`, `CrossAnchorPrefix`, `CherryUniqueness`, `TensorContraction`, `BottleneckSmoothed`, `TreeClsGraph`, `TreeClsMT`, `TreeClsHard`, `StartupDual`, `TreeApprox`, `LiveMemory`, `SubcubicTTN`, `H3Hardness`, `H2Exact`, `Wave11Foundations`, `Wave12`, `Wave13`, `Wave14`, and `Wave16`.

See [`docs/LEAN_THEOREM_MAP.md`](docs/LEAN_THEOREM_MAP.md) for the complete paper-to-Lean declaration map.

## Repository Layout

| Path | Role |
| :--- | :--- |
| `papers/` | Four flagship monographs (`theory/`, `exactjoin/`, `beyond-classical/`, `ttn-contraction/`), LaTeX sources; compiled PDFs in Releases |
| `lean/` | Lean 4 formalizations (`JoinOrder/` and `JoinOrderNext/`), `lakefile.toml`, and `lean_verification.log` |
| `solver/` | ExactJoin Rust solver (`exact-auto`, exact symmetry quotients, floor-excess & cyclic-wing certificates, `BF Dense`, `DPccp` oracle) |
| `pg_exactjoin/` | Non-invasive PostgreSQL 17 `join_search_hook` C extension linked against `libexactjoin` |
| `hybrid_exactjoin/` | Standalone exact-rational Rust Nested Binary + WCOJ/Free Join cyclic subgraph solver (`Keep` & `Project` policies) |
| `tensor_exactjoin/` | Tree Tensor Network (TTN) exact bushy contraction prototype, tests, and summary ([`tensor_exactjoin/README.md`](tensor_exactjoin/README.md)) |
| `benchmarks/` | Frozen exact-cardinality suites (`job-113`, `ceb-pilot-49`, `neumann-radke-trees`, `ood-blind`, `qgrael-stress`, `lfd-conv-388`, `sqlite-select5`, `job-large-sql`) |
| `scripts/` | Python exact oracles, unit tests, benchmark runners, and paper table/figure renderers |
| `docs/` | Lean theorem map ([`LEAN_THEOREM_MAP.md`](docs/LEAN_THEOREM_MAP.md)), workload catalog ([`WORKLOAD_BENCHMARK_CATALOG.md`](docs/WORKLOAD_BENCHMARK_CATALOG.md)), and frozen paper figure/table data (`tracks/data/vldb-ood/`) |

## Quick Verification

With [`just`](https://github.com/casey/just) installed:

```bash
just test        # Rust solver tests + Python oracle/reduction tests + TensorExactJoin tests
just lean-all    # Build both Lean 4 libraries (JoinOrder + JoinOrderNext)
just tables      # Regenerate papers/exactjoin/generated/*.tex from frozen JSON
just papers      # Recompile all four PDFs with pdflatex + bibtex
just verify      # Full verification gate (tests + both Lean libraries + tables)
```

Or run commands directly:

```bash
cargo test --manifest-path solver/Cargo.toml
cargo build --release --manifest-path solver/Cargo.toml
python3 -B -m unittest discover -s scripts -p 'test_*.py'
python3 -B -m unittest discover -s tensor_exactjoin -p 'test_*.py'
(cd lean && lake build && lake build JoinOrderNext)
python3 -B scripts/render_vldb_paper_artifacts.py --tables-only
```
