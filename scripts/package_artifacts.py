#!/usr/bin/env python3
"""Build clean, portable, double-blind reproducibility artifacts in dist/.

Requires both manuscripts with compiled bibliographies and the ExactJoin figures.
Produces five tarballs + SHA256SUMS.txt:
  1. dist/pods-theory-artifact.tar.gz     — Standalone Lean 4 + exact rational witness artifact
  2. dist/exactjoin-artifact.tar.gz       — Standalone ExactJoin Rust + PG17 + benchmarks artifact
  3. dist/join-order-full-artifact.tar.gz — Unified full reproducibility archive
  4. dist/arxiv-theory-v1.tar.gz         — Theory submission sources
  5. dist/arxiv-exactjoin-v1.tar.gz      — ExactJoin submission sources and figures
"""

from __future__ import annotations

import hashlib
import json

import re
import shutil
import stat
import tarfile
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DIST_DIR = ROOT / "dist"

MATHLIB_GIT_URL = "https://github.com/leanprover-community/mathlib4.git"
MATHLIB_REV = "56a005855ea17e0b0958f73ec801ae140b0a1679"

THEORY_SCRIPTS = [
    "test_theory_hardness.py",
    "test_theory_tree.py",
    "test_theory_gaps.py",
    "test_cherry_selector_hardness.py",
    "test_strong_hardness.py",
    "test_paper_theorems.py",
    "test_struct_twin_lb.py",
    "proto_struct_twin_lb.py",
    "test_cherry_cutoff.py",
]

PORTABLE_LAKEFILE_TOML = f"""name = "JoinOrder"
version = "0.1.0"
defaultTargets = ["JoinOrder"]

[[require]]
name = "mathlib"
git = "{MATHLIB_GIT_URL}"
rev = "{MATHLIB_REV}"

[[lean_lib]]
name = "JoinOrder"
"""

PORTABLE_PG_MAKEFILE = """MODULE_big = pg_exactjoin
OBJS = pg_exactjoin.o

SOLVER_LIB_DIR = $(abspath ../solver/target/release)
SHLIB_LINK = -L$(SOLVER_LIB_DIR) -lexactjoin -Wl,-rpath,$(SOLVER_LIB_DIR)

PG_CONFIG ?= pg_config
PGXS := $(shell $(PG_CONFIG) --pgxs)
include $(PGXS)
"""

THEORY_OVERVIEW = """# Bushy Join Ordering Without Cross Products: Complexity and Structure

All 30 Lean 4 modules (`leanprover/lean4:v4.35.0`, pinned `mathlib4` commit `56a00585`) formalize the paper’s 29 numbered results with **zero `sorry`** and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Complexity claims are reductions relative to standard complexity-theoretic results.

See the [paper-to-Lean theorem map](docs/LEAN_THEOREM_MAP.md) for precise statements and scope, and the [verification log](lean/lean_verification.log) for the build, proof hygiene and axiom checks.
"""

PODS_README = THEORY_OVERVIEW + """
## Exact rational witnesses

The standard-library Python tests in `scripts/` independently check reduction gadgets, structural bounds, counterexamples and small-tree exact oracles.

## Quick Verification

```bash
./verify.sh
```

Or run each verification step manually:

```bash
# 1. Exact rational Python witness & hardness-gadget tests (no external deps)
python3 -m unittest discover -s scripts -p 'test_*.py' -v

# 2. Lean 4 formal proof build (requires elan / Lean v4.35.0)
cd lean
lake exe cache get || true   # optional: fetch prebuilt mathlib4 oleans
lake build
```

## Zero-`sorry` & Axiom Audit

`verify.sh` checks that no non-comment code in `lean/JoinOrder/` or `lean/JoinOrder.lean` contains `sorry`, `admit`, `native_decide`, `axiom`, or `#exit`, runs all exact-rational Python witness tests, builds the Lean 4 project with `lake build`, and prints `#print axioms` for every headline theorem. Pass `--skip-lean` if `lake` is not installed.
"""

LEAN_AUDIT = """import JoinOrder
#print axioms JoinOrder.scaledIsOptimalPlan
#print axioms JoinOrder.Hardness.theorem_3_1_reduction
#print axioms JoinOrder.QueryGraph.cherries_eq_junctions
#print axioms JoinOrder.QueryGraph.cherryLower
#print axioms JoinOrder.Spine.asiSwap
#print axioms JoinOrder.Spine.exists_rankCutPrefix_model
#print axioms JoinOrder.Contraction.optimal_iff_expanded_min
#print axioms JoinOrder.Contraction.expandingKernelLower
#print axioms JoinOrder.PureWingSteiner.pureWing_minimum_iff
#print axioms JoinOrder.PotentialChart.reweightedCost_eq
#print axioms JoinOrder.PotentialChart.ChartLower.sound
#print axioms JoinOrder.ColoredChart.tree_repriced_full_lower_bound
#print axioms JoinOrder.ColoredChart.tree_repriced_strict_class_exclusion
#print axioms JoinOrder.LeafQuotient.homogeneous_optimum_iff
#print axioms JoinOrder.StrongHardness.portCost_lower
#print axioms JoinOrder.StrongHardness.nearOne_scaled
#print axioms JoinOrder.HypergraphPotential.priced_COut
#print axioms JoinOrder.BranchOrder.cost_floor_sorted_le
#print axioms JoinOrder.UniformClique.exists_optimal_uniform
#print axioms JoinOrder.WidthOne.PathFour.unbounded_gap
#print axioms JoinOrder.prod_fiber_powers
#print axioms JoinOrder.WeightedTwin.exists_optimal_weighted
#print axioms JoinOrder.SymmetricSpider.exists_optimal_symmetric_spider
#print axioms JoinOrder.SymmetricSpider.card_total_states
#print axioms JoinOrder.FloorPhase.Instance.yes_cost
#print axioms JoinOrder.XPBounds.K2m.reduction_iff
#print axioms JoinOrder.TwinIFF.twin_iff
#print axioms JoinOrder.HardnessComplete.theorem_3_1_complete
#print axioms JoinOrder.HardnessComplete.corollary_3_1_complete
#print axioms JoinOrder.StrongHardnessComplete.theorem_3_2
#print axioms JoinOrder.StrongHardnessComplete.diameter_three_optimal
#print axioms JoinOrder.FloorPhaseComplete.theorem_3_3_complete
#print axioms JoinOrder.XPComplete.theorem_3_4_part1
#print axioms JoinOrder.XPComplete.theorem_3_4_part2
#print axioms JoinOrder.AlgebraComplete.per_anchor_rank_prefix
#print axioms JoinOrder.AlgebraComplete.expanding_kernel_factorized
#print axioms JoinOrder.QuotientsAndCounterexamples.MultiTypeSpider.exists_optimal_multi_type_spider
#print axioms JoinOrder.QuotientsAndCounterexamples.Certificates.release_obstruction
#print axioms JoinOrder.QuotientsAndCounterexamples.Certificates.branch_non_nesting
#print axioms JoinOrder.QuotientsAndCounterexamples.count_optimum_unchanged
#print axioms JoinOrder.ExcessPrefix.excess_prefix_certificate_optimal
#print axioms JoinOrder.PartitionedWings.cap_pruned_optimal
#print axioms JoinOrder.PartitionedWings.prefix_dag_optimal
#print axioms JoinOrder.SmoothedBounds.smoothed_decision
#print axioms JoinOrder.SmoothedBounds.noise_robust_single_cherry
#print axioms JoinOrder.SmoothedBounds.induced_floor_free_of_global
"""

LEAN_HYGIENE = r"""python3 - <<'PY'
import re
from pathlib import Path

forbidden = re.compile(r"\b(?:sorry|admit|native_decide|axiom)\b|#exit")
tokens = re.compile(r'--|/-|"(?:\\.|[^"\\])*"|.')
modules = sorted(Path("lean/JoinOrder").glob("*.lean"))
if len(modules) != 30:
    raise SystemExit(f"Expected 30 Lean modules, found {len(modules)}")
for path in [Path("lean/JoinOrder.lean"), *modules]:
    depth = 0
    for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        code = []
        pos = 0
        while pos < len(line):
            if depth:
                pair = line[pos:pos + 2]
                depth += (pair == "/-") - (pair == "-/")
                pos += 2 if pair in ("/-", "-/") else 1
                continue
            token = tokens.match(line, pos)[0]
            if token == "--":
                break
            if token == "/-":
                depth = 1
                code.append(" ")
            else:
                code.append(" " if token.startswith('"') else token)
            pos += len(token)
        match = forbidden.search("".join(code))
        if match:
            raise SystemExit(f"{path}:{number}: forbidden Lean token: {match[0]}")
    if depth:
        raise SystemExit(f"{path}: unfinished block comment")
PY
"""


PODS_VERIFY_SH = """#!/usr/bin/env bash
set -euo pipefail

SKIP_LEAN=0
if [[ "${1:-}" == "--skip-lean" ]]; then
  SKIP_LEAN=1
fi

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$ROOT_DIR"

echo "[1/3] Checking Lean sources for sorry / admit / native_decide / axiom / #exit..."
""" + LEAN_HYGIENE + """\
echo "OK: 0 sorry, 0 admit, 0 native_decide, 0 custom axioms, 0 #exit."

echo "[2/3] Running exact-rational Python witness tests..."
python3 -m unittest discover -s scripts -p 'test_*.py' -v

echo "[3/3] Building Lean 4 formalization & auditing axioms..."
if [[ "$SKIP_LEAN" -eq 1 ]]; then
  echo "PARTIAL VERIFICATION: Lean 4 build skipped (--skip-lean); see lean/lean_verification.log."
  exit 0
fi
if ! command -v lake >/dev/null 2>&1; then
  echo "ERROR: 'lake' not found in PATH. Install elan (https://github.com/leanprover/elan) for full verification, or re-run with --skip-lean." >&2
  exit 2
fi
(
  cd lean
  lake exe cache get || true
  lake build
  lake env lean --stdin <<'EOF'
""" + LEAN_AUDIT + """
EOF
)
echo "ALL CHECKS PASSED."
"""

EXACTJOIN_README = """# ExactJoin — Reproducibility Artifact

This artifact provides the complete source code, frozen benchmarks, precomputed experimental logs, PostgreSQL 17 extension, and reproduction scripts for **ExactJoin**.

## Directory Layout

- `solver/` — Rust exact join-ordering solver (`exactjoin` CLI binary + `libexactjoin` C-ABI shared library, pinned `Cargo.lock`).
- `pg_exactjoin/` — Non-invasive PostgreSQL 17 `join_search_hook` extension (`pg_exactjoin.c`, `exactjoin.h`, PGXS `Makefile`).
- `benchmarks/` — Frozen, deterministic benchmark suites (`job-113`, `ceb-pilot-49`, `neumann-radke-trees`, `ood-blind`, `qgrael-stress`, `lfd-conv-388`, `sqlite-select5`, `job-large-sql`).
- `scripts/` — Independent Python exact oracle (`validate_native.py`), benchmark harnesses, heuristic evaluator, PostgreSQL 17 runner, Matplotlib figure generators, and unit tests.
- `docs/tracks/jiang2026-solver-benchmark.md` — Comparison with the Jiang et al. solver benchmark.
- `docs/tracks/data/vldb-ood/` — Frozen JSON summaries and compressed raw traces from the evaluation runs (enables instant verification and figure regeneration).
- `reproduce.sh` — Unified build, verification, and reproduction entry point.

## Requirements

- **Core (Rust + Python):** Rust toolchain (`cargo` / `rustc`, 2021 edition) and Python 3.9+ (`matplotlib` required only for regenerating PDF figures).
- **Optional (PostgreSQL 17 integration):** PostgreSQL 17 server + development headers (`pg_config` in `PATH`, or pass `PG_CONFIG=/path/to/pg_config`).

## Quick Verification (~1–2 minutes)

Builds the Rust release binary, runs all Rust unit/integration tests, runs all Python unit tests, validates every frozen benchmark manifest, and regenerates all paper figures from the frozen JSON data:

```bash
./reproduce.sh --quick
```

## Full Benchmark Reproduction

Re-runs the Rust solver across the blind OOD suites, controlled ablations, peak RSS measurements, and heuristic suboptimality evaluation (requires ~15–30 minutes depending on CPU):

```bash
./reproduce.sh --full
```

## Building the PostgreSQL 17 Extension

```bash
./reproduce.sh --pg
# On macOS with Homebrew PostgreSQL 17:
# PG_CONFIG=/opt/homebrew/opt/postgresql@17/bin/pg_config ./reproduce.sh --pg
```

## Paper Results-to-Artifact Map

| Paper Element | Reproduction Script | Frozen Data / Output |
|---|---|---|
| Main benchmark suites (Table 3), survival curves (Fig. 3), OOD-NR scaling (Fig. 4) | `scripts/bench_exact_auto.py` + `scripts/plot_vldb_ood.py` | `docs/tracks/data/vldb-ood/{frozen-core-500ms,frozen-nr-500ms,ood-nr-trees-500ms,ood-sweeps-topologies-500ms}.json` |
| Strictly bushy-optimal OOD trees (Table 4) | `scripts/bench_exact_auto.py` + `scripts/render_vldb_paper_artifacts.py` | `docs/tracks/data/vldb-ood/ood-sweeps-topologies-500ms.raw.json.gz` |
| Heuristic suboptimality incl. width-1 JOB oracle (Table 5, Fig. 5) | `scripts/eval_heuristics.py`, `scripts/eval_width1_job.py` | `docs/tracks/data/vldb-ood/{heuristic-suboptimality,width1-job113}.json` |
| Mechanism ablation (`M1`–`M6`), 5 s scaling, peak RSS, sweeps (Tables 6–7, Figs. 6–7) | `scripts/bench_vldb_ablation_rss.py` + `scripts/plot_vldb_ablation_rss.py` | `docs/tracks/data/vldb-ood/{ablation-500ms,scaling-5s,peak-rss}.json` |
| PostgreSQL 17 end-to-end evaluation (Table 8, Fig. 8) | `scripts/bench_pg_exactjoin.py` | `docs/tracks/data/vldb-ood/pg17-end-to-end.json` |
| Exact oracle cross-validation (`DPccp` vs. `ExactJoin`) | `scripts/validate_native.py` | 0 exact-cost mismatches across all certified queries |
| Tables, prose metric macros, and figure PDFs | `scripts/render_vldb_paper_artifacts.py` | `papers/exactjoin/generated/*.tex`, `docs/tracks/data/vldb-ood/figures/*.pdf` |
"""

EXACTJOIN_REPRODUCE_SH = """#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$ROOT_DIR"

MODE="${1:---quick}"

case "$MODE" in
  --quick)
    echo "[1/5] Building Rust solver (release)..."
    cargo build --release --manifest-path solver/Cargo.toml

    echo "[2/5] Running Rust test suite..."
    cargo test --manifest-path solver/Cargo.toml

    echo "[3/5] Running Python unit test suite..."
    python3 -B -m unittest discover -s scripts -p 'test_*.py'

    echo "[4/5] Validating frozen benchmark suites..."
    python3 -B scripts/bench_suite_io.py

    echo "[5/5] Regenerating paper figures from frozen data..."
    if python3 -c "import matplotlib" >/dev/null 2>&1; then
      python3 -B scripts/plot_vldb_ood.py
      python3 -B scripts/plot_vldb_ablation_rss.py
      python3 -B scripts/eval_heuristics.py --self-test-only
      echo "Figures written to docs/tracks/data/vldb-ood/figures/"
    else
      echo "SKIP: matplotlib not installed; install matplotlib to regenerate PDF figures."
    fi
    echo "QUICK VERIFICATION PASSED."
    ;;

  --full)
    echo "[1/4] Building Rust solver (release)..."
    cargo build --release --manifest-path solver/Cargo.toml

    echo "[2/4] Re-running controlled ablations, 5s scaling, and peak RSS..."
    python3 -B scripts/bench_vldb_ablation_rss.py --only all

    echo "[3/4] Re-running exact heuristic suboptimality audit..."
    python3 -B scripts/eval_heuristics.py

    echo "[4/4] Regenerating figures..."
    if python3 -c "import matplotlib" >/dev/null 2>&1; then
      python3 -B scripts/plot_vldb_ood.py
      python3 -B scripts/plot_vldb_ablation_rss.py
    fi
    echo "FULL REPRODUCTION COMPLETE."
    ;;

  --pg)
    echo "[1/2] Building Rust C-ABI shared library (release)..."
    cargo build --release --manifest-path solver/Cargo.toml

    echo "[2/2] Building pg_exactjoin PostgreSQL extension..."
    make -C pg_exactjoin clean
    make -C pg_exactjoin PG_CONFIG="${PG_CONFIG:-pg_config}"
    echo "Built pg_exactjoin successfully. Install with: make -C pg_exactjoin install"
    ;;

  *)
    echo "Usage: $0 [--quick | --full | --pg]" >&2
    exit 1
    ;;
esac
"""

FULL_README = (ROOT / "README.md").read_text(encoding="utf-8")

FULL_VERIFY_SH = """#!/usr/bin/env bash
set -euo pipefail

SKIP_LEAN=0
if [[ "${1:-}" == "--skip-lean" ]]; then
  SKIP_LEAN=1
fi

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$ROOT_DIR"

echo "[1/5] Checking Lean 4 sources for sorry / admit / native_decide / axiom / #exit..."
""" + LEAN_HYGIENE + """\
echo "OK: 0 sorry, 0 admit, 0 native_decide, 0 custom axioms, 0 #exit."

echo "[2/5] Building & testing Rust solver..."
cargo test --manifest-path solver/Cargo.toml
cargo build --release --manifest-path solver/Cargo.toml

echo "[3/5] Running Python unit tests & benchmark manifest validation..."
python3 -B -m unittest discover -s scripts -p 'test_*.py'
python3 -B scripts/bench_suite_io.py

echo "[4/5] Building Lean 4 formalization & auditing axioms..."
LEAN_VERIFIED=0
if [[ "$SKIP_LEAN" -eq 1 ]]; then
  echo "SKIP: Lean 4 build skipped (--skip-lean); see lean/lean_verification.log."
elif command -v lake >/dev/null 2>&1; then
  (
    cd lean
    lake exe cache get || true
    lake build
    lake env lean --stdin <<'EOF'
""" + LEAN_AUDIT + """
EOF
  )
  LEAN_VERIFIED=1
else
  echo "ERROR: 'lake' not found in PATH. Install elan for full verification, or pass --skip-lean." >&2
  exit 2
fi

echo "[5/5] Regenerating figures from frozen data (if matplotlib is installed)..."
FIG_VERIFIED=0
if python3 -c "import matplotlib" >/dev/null 2>&1; then
  python3 -B scripts/plot_vldb_ood.py
  python3 -B scripts/plot_vldb_ablation_rss.py
  python3 -B scripts/eval_heuristics.py --self-test-only
  FIG_VERIFIED=1
else
  echo "SKIP: matplotlib not installed."
fi

if [[ "$LEAN_VERIFIED" -eq 1 && "$FIG_VERIFIED" -eq 1 ]]; then
  echo "ALL VERIFICATION GATES PASSED."
else
  echo "PARTIAL VERIFICATION PASSED (lean_verified=${LEAN_VERIFIED}, figures_verified=${FIG_VERIFIED})."
fi
"""


def make_portable_lake_manifest(src_manifest: Path) -> str:
    data = json.loads(src_manifest.read_text(encoding="utf-8"))
    for pkg in data.get("packages", []):
        if pkg.get("name") == "mathlib":
            pkg.clear()
            pkg.update(
                {
                    "url": MATHLIB_GIT_URL,
                    "type": "git",
                    "subDir": None,
                    "scope": "leanprover-community",
                    "rev": MATHLIB_REV,
                    "name": "mathlib",
                    "manifestFile": "lake-manifest.json",
                    "inputRev": MATHLIB_REV,
                    "inherited": False,
                    "configFile": "lakefile.lean",
                }
            )
    return json.dumps(data, indent=1) + "\n"


def copy_lean(dst_root: Path) -> None:
    dst_lean = dst_root / "lean"
    dst_lean.mkdir(parents=True, exist_ok=True)
    shutil.copy2(ROOT / "lean" / "JoinOrder.lean", dst_lean / "JoinOrder.lean")
    shutil.copy2(ROOT / "lean" / "lean-toolchain", dst_lean / "lean-toolchain")
    shutil.copytree(
        ROOT / "lean" / "JoinOrder",
        dst_lean / "JoinOrder",
        ignore=shutil.ignore_patterns(".DS_Store"),
    )
    (dst_lean / "lakefile.toml").write_text(PORTABLE_LAKEFILE_TOML, encoding="utf-8")
    (dst_lean / "lake-manifest.json").write_text(
        make_portable_lake_manifest(ROOT / "lean" / "lake-manifest.json"),
        encoding="utf-8",
    )
    shutil.copy2(ROOT / "lean" / "lean_verification.log", dst_lean)
    docs = dst_root / "docs"
    docs.mkdir(exist_ok=True)
    shutil.copy2(ROOT / "docs" / "LEAN_THEOREM_MAP.md", docs)


def copy_solver(dst_root: Path) -> None:
    dst_solver = dst_root / "solver"
    dst_solver.mkdir(parents=True, exist_ok=True)
    for fn in ["Cargo.toml", "Cargo.lock", "example_path3.json"]:
        shutil.copy2(ROOT / "solver" / fn, dst_solver / fn)
    for sub in ["src", "tests", "examples"]:
        shutil.copytree(
            ROOT / "solver" / sub,
            dst_solver / sub,
            ignore=shutil.ignore_patterns(".DS_Store", "__pycache__", "*.pyc"),
        )


def copy_pg(dst_root: Path) -> None:
    dst_pg = dst_root / "pg_exactjoin"
    dst_pg.mkdir(parents=True, exist_ok=True)
    shutil.copy2(ROOT / "pg_exactjoin" / "pg_exactjoin.c", dst_pg / "pg_exactjoin.c")
    shutil.copy2(ROOT / "pg_exactjoin" / "exactjoin.h", dst_pg / "exactjoin.h")
    (dst_pg / "Makefile").write_text(PORTABLE_PG_MAKEFILE, encoding="utf-8")


def copy_benchmarks(dst_root: Path) -> None:
    dst_bench = dst_root / "benchmarks"
    shutil.copytree(
        ROOT / "benchmarks",
        dst_bench,
        ignore=shutil.ignore_patterns(".DS_Store", "__pycache__", "*.pyc"),
    )
    # Sanitize local source_data_root paths in manifests
    for manifest in dst_bench.rglob("manifest.json"):
        txt = manifest.read_text(encoding="utf-8")
        cleaned = re.sub(
            r'"source_data_root"\s*:\s*"[^"]*"',
            '"source_data_root": "<external-benchmark-root>"',
            txt,
        )
        if cleaned != txt:
            manifest.write_text(cleaned, encoding="utf-8")


def copy_scripts(dst_root: Path, only_files: list[str] | None = None) -> None:
    dst_scripts = dst_root / "scripts"
    dst_scripts.mkdir(parents=True, exist_ok=True)
    if only_files is not None:
        for fn in only_files:
            shutil.copy2(ROOT / "scripts" / fn, dst_scripts / fn)
        return
    shutil.copytree(
        ROOT / "scripts",
        dst_scripts,
        dirs_exist_ok=True,
        ignore=shutil.ignore_patterns(
            ".DS_Store",
            "__pycache__",
            "*.pyc",
            "package_artifacts.py",
        ),
    )


def copy_vldb_data(dst_root: Path, *, include_figures: bool = False) -> None:
    src_tracks = ROOT / "docs" / "tracks"
    dst_tracks = dst_root / "docs" / "tracks"
    dst_tracks.mkdir(parents=True, exist_ok=True)
    shutil.copy2(src_tracks / "jiang2026-solver-benchmark.md", dst_tracks)
    for ref_gz in ["ablation-reference.jsonl.gz", "gaps-cases.jsonl.gz"]:
        src_ref = src_tracks / ref_gz
        if src_ref.exists():
            shutil.copy2(src_ref, dst_tracks / ref_gz)
    src_data = src_tracks / "data" / "vldb-ood"
    dst_data = dst_tracks / "data" / "vldb-ood"
    dst_data.mkdir(parents=True, exist_ok=True)
    for item in src_data.iterdir():
        if item.name in {".DS_Store"} or (item.name == "figures" and not include_figures):
            continue
        if item.is_dir():
            shutil.copytree(
                item,
                dst_data / item.name,
                dirs_exist_ok=True,
                ignore=shutil.ignore_patterns(".DS_Store"),
            )
        elif item.is_file():
            shutil.copy2(item, dst_data / item.name)
    # Sanitize local hostname in platform-specs.json
    ps = dst_data / "platform-specs.json"
    if ps.exists():
        txt = ps.read_text(encoding="utf-8")
        txt = txt.replace("MacBookPro.fritz.box", "<anonymized-host>")
        ps.write_text(txt, encoding="utf-8")


def copy_papers(dst_root: Path) -> None:
    for src_rel, dst_name in [("papers/theory", "paper"), ("papers/exactjoin", "paper_vldb")]:
        src = ROOT / src_rel
        dst = dst_root / dst_name
        dst.mkdir(parents=True, exist_ok=True)
        for fn in ["main.tex", "main.pdf", "main.bbl", "references.bib"]:
            if (src / fn).exists():
                shutil.copy2(src / fn, dst / fn)
        for sub in ["sections", "generated"]:
            if (src / sub).is_dir():
                shutil.copytree(
                    src / sub,
                    dst / sub,
                    dirs_exist_ok=True,
                    ignore=shutil.ignore_patterns(".DS_Store", "*.aux", "*.log", "*.out", "*.blg"),
                )


def write_executable(path: Path, content: str) -> None:
    path.write_text(content, encoding="utf-8")
    path.chmod(path.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)


def build_tarball(staging_dir: Path, top_name: str, out_path: Path) -> None:
    def _filter(tarinfo: tarfile.TarInfo) -> tarfile.TarInfo:
        tarinfo.uid = 0
        tarinfo.gid = 0
        tarinfo.uname = "root"
        tarinfo.gname = "root"
        return tarinfo

    with tarfile.open(out_path, "w:gz", format=tarfile.PAX_FORMAT) as tf:
        tf.add(staging_dir, arcname=top_name, filter=_filter)


def build_arxiv(staging: Path, paper: Path, name: str, *, figures: bool = False) -> Path:
    dst = staging / name
    (dst / "sections").mkdir(parents=True)
    main = (paper / "main.tex").read_text(encoding="utf-8")
    if figures:
        source = ROOT / "docs/tracks/data/vldb-ood/figures"
        original = r"\graphicspath{{../docs/tracks/data/vldb-ood/figures/}}"
        if main.count(original) != 1:
            raise ValueError(f"Unexpected graphics path in {paper}/main.tex")
        main = main.replace(original, r"\graphicspath{{figures/}}")
        (dst / "figures").mkdir()
        pdfs = sorted(source.glob("*.pdf"))
        if not pdfs:
            raise FileNotFoundError(f"No PDF figures in {source}")
        for pdf in pdfs:
            shutil.copy2(pdf, dst / "figures")
    (dst / "main.tex").write_text(main, encoding="utf-8")
    shutil.copy2(paper / "main.bbl", dst)
    for section in (paper / "sections").glob("*.tex"):
        shutil.copy2(section, dst / "sections")
    generated = paper / "generated"
    if generated.is_dir():
        (dst / "generated").mkdir()
        for gen_tex in sorted(generated.glob("*.tex")):
            shutil.copy2(gen_tex, dst / "generated")
    archive = DIST_DIR / f"{name}.tar.gz"
    build_tarball(dst, ".", archive)
    return archive


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def main() -> None:
    DIST_DIR.mkdir(parents=True, exist_ok=True)

    outputs: list[Path] = []
    with tempfile.TemporaryDirectory(prefix="join_order_pkg_") as tmp:
        tmp_path = Path(tmp)

        # 1. PODS Theory Artifact (Lean 4 + pure Python exact witnesses)
        pods_dir = tmp_path / "pods-theory-artifact"
        pods_dir.mkdir()
        copy_lean(pods_dir)
        copy_scripts(pods_dir, only_files=THEORY_SCRIPTS)
        (pods_dir / "README.md").write_text(PODS_README, encoding="utf-8")
        write_executable(pods_dir / "verify.sh", PODS_VERIFY_SH)
        pods_tar = DIST_DIR / "pods-theory-artifact.tar.gz"
        build_tarball(pods_dir, "pods-theory-artifact", pods_tar)
        outputs.append(pods_tar)

        # 2. ExactJoin VLDB/SIGMOD Artifact (Rust + PG17 + benchmarks + scripts + frozen data)
        ej_dir = tmp_path / "exactjoin-artifact"
        ej_dir.mkdir()
        copy_solver(ej_dir)
        copy_pg(ej_dir)
        copy_benchmarks(ej_dir)
        copy_scripts(ej_dir)
        copy_vldb_data(ej_dir)
        (ej_dir / "README.md").write_text(EXACTJOIN_README, encoding="utf-8")
        write_executable(ej_dir / "reproduce.sh", EXACTJOIN_REPRODUCE_SH)
        ej_tar = DIST_DIR / "exactjoin-artifact.tar.gz"
        build_tarball(ej_dir, "exactjoin-artifact", ej_tar)
        outputs.append(ej_tar)

        # 3. Unified Full Artifact (Lean 4 + Rust + PG17 + benchmarks + scripts + frozen data)
        full_dir = tmp_path / "join-order-full-artifact"
        full_dir.mkdir()
        copy_lean(full_dir)
        copy_solver(full_dir)
        copy_pg(full_dir)
        copy_benchmarks(full_dir)
        copy_scripts(full_dir)
        copy_vldb_data(full_dir, include_figures=True)
        copy_papers(full_dir)
        (full_dir / "README.md").write_text(FULL_README, encoding="utf-8")
        write_executable(full_dir / "verify_all.sh", FULL_VERIFY_SH)
        write_executable(full_dir / "reproduce.sh", EXACTJOIN_REPRODUCE_SH)
        full_tar = DIST_DIR / "join-order-full-artifact.tar.gz"
        build_tarball(full_dir, "join-order-full-artifact", full_tar)
        outputs.append(full_tar)

        outputs.append(build_arxiv(tmp_path, ROOT / "papers" / "theory", "arxiv-theory-v1"))
        outputs.append(build_arxiv(tmp_path, ROOT / "papers" / "exactjoin", "arxiv-exactjoin-v1", figures=True))

    sums_lines = []
    for p in outputs:
        digest = sha256_file(p)
        sums_lines.append(f"{digest}  {p.name}\n")
        size_mb = p.stat().st_size / (1024 * 1024)
        print(f"Built {p.relative_to(ROOT)} ({size_mb:.2f} MiB)  sha256={digest[:16]}...")

    (DIST_DIR / "SHA256SUMS.txt").write_text("".join(sums_lines), encoding="utf-8")


if __name__ == "__main__":
    main()
