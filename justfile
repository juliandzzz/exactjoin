# ExactJoin — Verification & Build Entrypoints

default:
    @just --list

# Run all Rust, Python, and TensorExactJoin unit tests
test: test-rust test-py test-tensor

# Run Rust solver unit and integration tests
test-rust:
    cargo test --manifest-path solver/Cargo.toml

# Run Python oracle, reduction, and benchmark-helper tests
# Build release exactjoin binary (used by Python oracle tests and benchmarks)
build-release:
    cargo build --release --manifest-path solver/Cargo.toml

# Run Python oracle, reduction, and benchmark-helper tests
test-py: build-release
    python3 -B -m unittest discover -s scripts -p 'test_*.py'

# Run TensorExactJoin prototype tests
test-tensor:
    python3 -B -m unittest discover -s tensor_exactjoin -p 'test_*.py'

# Build the core Lean 4 library (JoinOrder: 30 modules, 915 theorems)
lean:
    cd lean && lake build

# Build the extended Lean 4 library (JoinOrderNext: 148 modules, 1,158 public theorems)
lean-next:
    cd lean && lake build JoinOrderNext

# Build both Lean 4 libraries
lean-all: lean lean-next

# Regenerate ExactJoin LaTeX tables and metric macros from frozen JSON
tables:
    python3 -B scripts/render_vldb_paper_artifacts.py --tables-only

# Compile all five manuscripts from LaTeX sources
papers:
    cd papers/theory && pdflatex -interaction=nonstopmode main.tex && bibtex main && pdflatex -interaction=nonstopmode main.tex && pdflatex -interaction=nonstopmode main.tex
    cd papers/exactjoin && pdflatex -interaction=nonstopmode main.tex && bibtex main && pdflatex -interaction=nonstopmode main.tex && pdflatex -interaction=nonstopmode main.tex
    cd papers/cost-models && pdflatex -interaction=nonstopmode main.tex && bibtex main && pdflatex -interaction=nonstopmode main.tex && pdflatex -interaction=nonstopmode main.tex
    cd papers/ttn-contraction && pdflatex -interaction=nonstopmode main.tex && bibtex main && pdflatex -interaction=nonstopmode main.tex && pdflatex -interaction=nonstopmode main.tex
    cd papers/smoothed-bottleneck && pdflatex -interaction=nonstopmode main.tex && bibtex main && pdflatex -interaction=nonstopmode main.tex && pdflatex -interaction=nonstopmode main.tex

# Full verification gate (tests + both Lean libraries + table regeneration)
verify: test lean-all tables
