# ExactJoin: Exact Bushy Join Ordering Without Cross Products

Complexity theory, machine-checked Lean 4 formalizations (**178 modules, 2,073 public theorems, zero `sorry`**), exact Rust solver, PostgreSQL 17 extension, local cost-model classification, tree-tensor-network contraction dichotomy, and fixed-scale smoothed analysis.


## Papers (`papers/`)

LaTeX sources live under `papers/`; compiled PDFs are published as [GitHub Release assets](https://github.com/juliandzzz/exactjoin/releases/latest):

- **[`exactjoin-theory.pdf`](https://github.com/juliandzzz/exactjoin/releases/latest/download/exactjoin-theory.pdf)** ([source](papers/theory/main.tex), 72 pp.) — *Exact Join Ordering Without Cross Products: Complexity and Structure*. Complete parameterized and classical complexity landscape ($\mathrm{NP}$/$\mathrm{W}[1]$-hardness, diameter-4 strong $\mathrm{NP}$-hardness, $F = 1$ floor phase transition, cherry-uniqueness dichotomy, cross-anchor $\mathrm{FPT}$ rewiring, exact symmetry quotients, tree-class Maximum-Touch/FPTAS classification, and beyond-worst-case certificates), formalized in `lean/JoinOrder/` and `lean/JoinOrderNext/`.
- **[`exactjoin-systems.pdf`](https://github.com/juliandzzz/exactjoin/releases/latest/download/exactjoin-systems.pdf)** ([source](papers/exactjoin/main.tex), 38 pp.) — *ExactJoin: Certifying Optimal Bushy Join Orders with Structural Reductions*. Four-layer Rust solver architecture (`solver/`), Maximum-Touch contracting-comb exact/FPTAS engine (`mt-exact`, `mt-fptas`), PostgreSQL 17 `join_search_hook` integration (`pg_exactjoin/`), and paired evaluation across `JOB-113`, `CEB-49`, `OOD-NR`, `OOD-Topologies`, and bounded-core-leaf comb suites (1,392/1,406 = 99.0% certified at 500 ms; 575/575 on `OOD-NR` up to $n = 100$).
- **[`local-cost-models.pdf`](https://github.com/juliandzzz/exactjoin/releases/latest/download/local-cost-models.pdf)** ([source](papers/cost-models/main.tex), 16 pp.) — *Gauge Equivalence and Complexity Cliffs of Local Join Cost Models*. Refutes Cluet–Moerkotte's $\Sigma\mathrm{IR}$ classification of local sort–merge cost $C_{\mathrm{sm}}$ (4-relation integer counterexample + strong $\mathrm{NP}$-hardness on diameter-4 left-deep trees), proves an exact Lean-verified gauge classification of $\Sigma\mathrm{IR}$ (`CostEquivalence`, 13 modules / 78 theorems), and establishes $h = 1$ complexity cliffs under dynamic orientation kinks and smooth curvature.
- **[`ttn-contraction.pdf`](https://github.com/juliandzzz/exactjoin/releases/latest/download/ttn-contraction.pdf)** ([source](papers/ttn-contraction/main.tex), 15 pp.) — *Exact Contraction of Tree Tensor Networks: A Complexity Dichotomy and Structural Reductions*. Resolves unrestricted bushy OMS contraction without outer products: $O(n \log n)$ on closed integer TTNs, unconditional Steiner trimming, polynomial time for uniform-$d$ and binary-alphabet $\{2, 3\}$ open TTNs, sharp $\mathrm{NP}$-completeness at diameter $4$ / $\Delta = 3$ for arbitrary $d_e \ge 2$, and uniform-$d$ cyclic $K_{2, 2m}$ at $h_D = 2$, formalized in `TensorContraction` (22 modules / 270 theorems).
- **[`smoothed-bottleneck.pdf`](https://github.com/juliandzzz/exactjoin/releases/latest/download/smoothed-bottleneck.pdf)** ([source](papers/smoothed-bottleneck/main.tex), 12 pp.) — *Bottleneck Join Ordering, Fixed-Scale Smoothed Hardness, and Budget Phase Transitions*. Proves a sharp radius-$2$ vs.\ radius-$3$ dichotomy for tree bottleneck join ordering (plus $|\alpha|, |\beta| \le 3$ bounded-weight hardness), lifts unit gaps to fixed-scale ($\sigma = 1$ and $\Theta(\sqrt{\log n})$) smoothed hardness on cliques, radius-$3$ trees, and polynomial-range centers $[N^{-c}, N^c]$, and characterizes the sharp $n^{-1/2}$ Gaussian critical window of $h_D$, formalized in `BottleneckSmoothed` (30 modules / 280 theorems).

## Lean 4 Formalization (`lean/`)

Verified on `leanprover/lean4:v4.35.0` (pinned `mathlib4` commit `56a00585`) with **zero `sorry`** and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`) across **178 modules and 2,073 public theorem endpoints**:

- **`lean/JoinOrder/`** (30 modules, 915 public theorems; default target) — Formalizes all 29 core numbered results of `papers/theory/main.pdf` (receipts in [`lean/lean_verification.log`](lean/lean_verification.log)).
- **`lean/JoinOrderNext/`** (148 modules, 1,158 public theorems; sibling library) — Eight self-contained developments: `CostEquivalence` (13 modules / 78 theorems), `CrossAnchorPrefix` (6 / 50), `CherryUniqueness` (12 / 56), `TensorContraction` (22 / 270), `BottleneckSmoothed` (30 / 280), `TreeClsGraph` (8 modules), `TreeClsMT` (41 modules), and `TreeClsHard` (16 modules).

See [`docs/LEAN_THEOREM_MAP.md`](docs/LEAN_THEOREM_MAP.md) for the complete paper-to-Lean declaration map.

## Repository Layout

| Path | Role |
| :--- | :--- |
| `papers/` | Five manuscripts (`theory/`, `exactjoin/`, `cost-models/`, `ttn-contraction/`, `smoothed-bottleneck/`), LaTeX sources; compiled PDFs in Releases |
| `lean/` | Lean 4 formalizations (`JoinOrder/` and `JoinOrderNext/`), `lakefile.toml`, and `lean_verification.log` |
| `solver/` | ExactJoin Rust solver (`exact-auto`, exact symmetry quotients, floor-excess & cyclic-wing certificates, `BF Dense`, `DPccp` oracle) |
| `pg_exactjoin/` | Non-invasive PostgreSQL 17 `join_search_hook` C extension linked against `libexactjoin` |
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
just papers      # Recompile all five PDFs with pdflatex + bibtex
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
