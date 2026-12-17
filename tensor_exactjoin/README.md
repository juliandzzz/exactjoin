# TensorExactJoin: Exact Bushy Contraction on Tree Tensor Networks

Companion theoretical and prototype track extending the cherry-count and exchange framework of ExactJoin to **exact operation-number-minimum (OMS) binary contraction** of dense tree tensor networks (TTNs) without outer products.

> **Full Manuscript & Lean 4 Proofs:** See [`ttn-contraction.pdf`](https://github.com/juliandzzz/exactjoin/releases/latest/download/ttn-contraction.pdf) (15 pp.) and [`lean/JoinOrderNext/TensorContraction.lean`](../lean/JoinOrderNext/TensorContraction.lean) (22 modules, 270 public theorems, zero `sorry`, standard axioms only).

## Headline Results

For a dense TTN $G = (V, E)$ with integer open-leg products $o_v \ge 1$ and bond dimensions $d_e \ge 1$, merging adjacent supports $L, R$ across bond $e$ charges $W(L, R) = S(L)S(R)/d_e = d_e S(L \cup R)$ (summed over all $n-1$ merges, zero leaf cost, no outer products).

| Network / Regime | Unrestricted Bushy Complexity | Key Mechanism & Evidence |
| :--- | :--- | :--- |
| **Closed integer TTNs** ($o_v = 1$, arbitrary $d_e \ge 1$) | **$O(n \log n)$ (P)** | Split $d_e = 1$ edges; remaining $d_e \ge 2$ merges are forced current-leaf eliminations via a $-1/2$ rank gap ([`next-tensor-exactjoin.md`](../docs/tracks/next-tensor-exactjoin.md)) |
| **Open TTNs, uniform bond** ($d_e \equiv d \ge 2$, even input $d$) | **P** | Global normalization + closed-limb Steiner trimming to $\{v : o_v > 1\}$ ([`explore-open-ttn-complexity.md`](../docs/tracks/explore-open-ttn-complexity.md)) |
| **Open TTNs, binary alphabet** ($d_e \in \{2, 3\}$, arbitrary $o_v \ge 1$) | **P** | Two-round centroid peeling (2-bonds then 3-bonds) reducing to a star of bounded-size limbs ([`explore-bounded-bond-ttn.md`](../docs/tracks/explore-bounded-bond-ttn.md)) |
| **Open TTNs, heterogeneous bonds** (arbitrary $d_e \ge 2$, $o_v \ge 1$) | **NP-complete** | Sharp thresholds: diameter $\le 3$ in **P** vs. diameter $4$ spiders **NP-complete**; $\Delta \le 2$ in **P** vs. subcubic $\Delta = 3$ **NP-complete** ([`explore-open-ttn-complexity.md`](../docs/tracks/explore-open-ttn-complexity.md)) |
| **Cyclic networks ($K_{2,2m}$, uniform $d \ge 2$)** | **NP-complete at $h_D = 2$** | Two-hub cyclic barrier even with one common input-dependent bond dimension ([`next-tensor-exactjoin.md`](../docs/tracks/next-tensor-exactjoin.md)) |
| **Cherry-cap explicit parameterization** (subcubic TTNs) | **W[1]-hard** | Explicit output-cherry cap reduction + ordinal no-go against any additive support-only objective on 5 tensors ([`THEORY.md`](THEORY.md)) |
| **Cherry-driven BnB solver** (38 benchmarks, $n = 8..32$) | **NO-GO for cherry pruning** | Across 38 real/synthetic TTN slices (incl. Zenodo Einsum Benchmark), 32/38 saturate $h_D = \nu$ and cherry exclusion saves **0** extra pairs beyond cap-only DP ([`next-tensor-exactjoin.md`](../docs/tracks/next-tensor-exactjoin.md)) |

## Files

- `solver.py` — Exact Python bushy TTN contraction solver (`TensorExactJoin`, exhaustive DP oracle, `TensorIKKBZ`, and `LinDP` baselines).
- `test_solver.py` — Unit tests verifying exactness against brute-force enumeration, rank exchange, pure-wing contraction, and 5-tensor / 7-tensor obstructions.
- `bench.py` — Small exact comparison benchmark across spiders, binary trees, and random Prüfer trees.
- `THEORY.md` — Model dictionary, ordinal obstruction, pure-wing contraction, and explicit-cherry-cap W[1]-hardness notes.
- `BENCHMARK.md` — Recorded exact comparisons (`28.69×` faster than exhaustive DP on a 27-tensor binary tree; `0.11×` on a 16-tensor spider where seeding dominates).

## Run Tests & Benchmark

```bash
python3 -B -m unittest discover -s tensor_exactjoin -p 'test_*.py'
python3 tensor_exactjoin/bench.py
```
