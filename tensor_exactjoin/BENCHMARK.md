# TensorExactJoin: small exact comparisons

Both exact methods agreed on all 12 trees. TensorIKKBZ missed the bushy minimum on all 12; allowing interval parenthesizations removed the gap on seven. On the 20-tensor spider the remaining LinDP gap was 417,118 multiplications on an optimum of 1,455,235.

TensorExactJoin expanded fewer supports on every tree but ran faster on only six. It took **51.11 ms vs 1,466.11 ms** on the 27-tensor binary tree (28.69×), yet **43.80 ms vs 5.01 ms** on the 16-tensor spider (0.11×). Seeding alone can exceed the oracle time: on the 27-tensor spider the separate LinDP call took 54.67 ms while exhaustive DP took 46.58 ms. These timings describe the Python implementations and the listed instances, not an asymptotic or population estimate.

## Reproduce

From the repository root, with Python 3.9+ and no dependencies:

```sh
python3 -m unittest discover -s tensor_exactjoin -p 'test_*.py'
python3 tensor_exactjoin/bench.py
```

- The script constructs four-arm spiders (arm lengths differ by at most one), breadth-first binary trees and uniform labelled trees decoded from independent uniform Prüfer digits. Each row has its own `random.Random(seed)`. It generates the topology first, then open products (all 1 for closed, uniform 1–4 for open), then uniform bond dimensions 1–16. Each size uses one leg regime, so size and openness are confounded.
- Each method starts without a solution cache. The single process runs the methods forward, backward, then forward, collecting garbage before each call. The timer (`perf_counter_ns`) includes plan construction, all internal seeding, search and the method’s final verification. It excludes instance construction, the extra independent recheck and reporting. The machine was an Apple M1 Pro; there was no CPU isolation. Three-run medians are descriptive, not confidence intervals.
- **OPT** is the exact sum of scalar multiplications. **IK Δ** and **LinDP Δ** are integer costs minus OPT, not percentages. IK is the best linear order across all roots; LinDP runs a cubic interval DP on **each** root order. **DP** is the unpruned connected-support oracle; **EJ** is TensorExactJoin. All four disallow outer products. The script checks every returned plan, deterministic costs and counts, and `IK ≥ LinDP ≥ DP = EJ` on every row.
- **Nodes** count expanded nonsingleton support subproblems, not split attempts. DP counts each such support once. EJ counts each expansion after memo and bound checks, including repeated expansions at a looser cap and small-core closures. Bound-only probes, seeding, interval cells and inner wing candidates are not counted as expansions; their time is included. Each **×** column is DP divided by EJ (times use unrounded medians); a zero EJ count would give a dash.

## Captured output

CPython 3.9.6, macOS-27.2.1-arm64-arm-64bit; median of 3 runs, milliseconds

| Family | n | Legs | Seed | OPT | IK Δ | LinDP Δ | IK ms | LinDP ms | DP ms | EJ ms | DP nodes | EJ nodes | Nodes × | Time × |
|:---|---:|:---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| spider | 16 | closed | 12416 | 647 | 84 | 0 | 1.09 | 9.68 | 5.01 | 43.80 | 520 | 116 | 4.48 | 0.11 |
| spider | 20 | open | 12420 | 1455235 | 31532666 | 417118 | 1.63 | 20.25 | 11.86 | 23.73 | 1115 | 13 | 85.77 | 0.50 |
| spider | 24 | closed | 12424 | 4424 | 445 | 72 | 1.97 | 36.53 | 31.55 | 108.47 | 2112 | 720 | 2.93 | 0.29 |
| spider | 27 | open | 12427 | 671373548 | 46634858664 | 0 | 2.42 | 54.67 | 46.58 | 58.92 | 3207 | 5 | 641.40 | 0.79 |
| binary | 16 | closed | 12516 | 4137 | 1896 | 20 | 1.00 | 8.92 | 9.41 | 26.99 | 1008 | 155 | 6.50 | 0.35 |
| binary | 20 | open | 12520 | 1062284 | 36247916 | 0 | 1.62 | 18.33 | 72.74 | 22.27 | 5004 | 20 | 250.20 | 3.27 |
| binary | 24 | closed | 12524 | 5541 | 6335 | 7 | 2.03 | 32.71 | 422.16 | 138.74 | 25149 | 1461 | 17.21 | 3.04 |
| binary | 27 | open | 12527 | 2867527062 | 123874335842 | 0 | 2.84 | 48.07 | 1466.11 | 51.11 | 89583 | 5 | 17916.60 | 28.69 |
| pruefer | 16 | closed | 12616 | 1342 | 93 | 0 | 1.11 | 9.42 | 6.36 | 18.61 | 517 | 73 | 7.08 | 0.34 |
| pruefer | 20 | open | 12620 | 1071514 | 21252374 | 0 | 1.62 | 17.94 | 70.42 | 20.41 | 5096 | 3 | 1698.67 | 3.45 |
| pruefer | 24 | closed | 12624 | 3866 | 2843 | 0 | 2.06 | 33.40 | 181.94 | 99.29 | 11518 | 504 | 22.85 | 1.83 |
| pruefer | 27 | open | 12627 | 24888176946 | 738632967638 | 30720 | 2.79 | 52.28 | 885.91 | 56.71 | 46434 | 10 | 4643.40 | 15.62 |
