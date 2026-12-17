#!/usr/bin/env python3
"""Benchmark Maximum-Touch DP (mt-exact, mt-fptas, exact-auto) on contracting regular combs B_m."""

from __future__ import annotations

import argparse
import json
import math
import random
import subprocess
import tempfile
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_BIN = ROOT / 'solver' / 'target' / 'release' / 'exactjoin'
DEFAULT_OUT = ROOT / 'docs' / 'tracks' / 'data' / 'vldb-ood' / 'comb-mt-500ms.json'

PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]


def make_pendants_first_comb(m: int, rng: random.Random, name: str) -> dict:
    """Floor-free regular comb B_m with contracting rank-1 teeth (q in {1/4, 1/8}) and noncontracting reduced spine."""
    n = 2 * m
    edges = [[i, i + 1] for i in range(m - 1)] + [[i, m + i] for i in range(m)]
    bases = [str(rng.choice([32, 48, 64])) for _ in range(m)] + ['1'] * m
    sels = [rng.choice(['1', '1/2', '1/4']) for _ in range(m - 1)] + [
        rng.choice(['1/4', '1/8']) for _ in range(m)
    ]
    return {'name': name, 'n': n, 'm': len(edges), 'edges': edges, 'base_cards': bases, 'edge_selectivities': sels}


def make_balanced_spine_comb(m: int, rng: random.Random, name: str) -> dict:
    """Hard balanced-spine two-class rank-1 contracting comb B_m (defeating active-core collapse)."""
    n = 2 * m
    edges = [[i, i + 1] for i in range(m - 1)] + [[i, m + i] for i in range(m)]
    bases = [str(rng.choice([8, 16])) for _ in range(m)] + ['1'] * m
    sels = [rng.choice(['1/4', '1/8']) for _ in range(m - 1)] + [
        rng.choice(['1/2', '1/4']) for _ in range(m)
    ]
    return {'name': name, 'n': n, 'm': len(edges), 'edges': edges, 'base_cards': bases, 'edge_selectivities': sels}


def make_unrestricted_rank_comb(m: int, rng: random.Random, name: str) -> dict:
    """Unrestricted-rank (distinct prime-indexed) contracting regular comb B_m for FPTAS primal-dual audit."""
    n = 2 * m
    edges = [[i, i + 1] for i in range(m - 1)] + [[i, m + i] for i in range(m)]
    bases = [str(rng.choice([10, 15, 24, 36, 48, 64])) for _ in range(m)] + [
        str(rng.choice([1, 2, 3, 4])) for _ in range(m)
    ]
    sels = [rng.choice(['1/3', '1/5', '1/7', '1/8', '1/12']) for _ in range(m - 1)]
    for i in range(m):
        b_leaf = int(bases[m + i])
        p = PRIMES[i % len(PRIMES)]
        q = Fraction(1, p) if (i % 3 != 0) else Fraction(2, p + 1)
        f_leaf = min(Fraction(1, 1), q / b_leaf)
        sels.append(f'{f_leaf.numerator}/{f_leaf.denominator}' if f_leaf.denominator != 1 else str(f_leaf.numerator))
    return {'name': name, 'n': n, 'm': len(edges), 'edges': edges, 'base_cards': bases, 'edge_selectivities': sels}


def run_engine(binary: Path, workload_path: Path, algorithm: str, timeout_ms: int, extra_args: list[str] | None = None) -> list[dict]:
    cmd = [
        str(binary),
        '--input', str(workload_path),
        '--algorithm', algorithm,
        '--timeout-ms', str(timeout_ms),
    ]
    if extra_args:
        cmd.extend(extra_args)
    proc = subprocess.run(cmd, capture_output=True, text=True, check=True)
    obj = json.loads(proc.stdout)
    if isinstance(obj, dict) and 'results' in obj:
        return obj['results']
    raise ValueError(f'Unexpected exactjoin JSON output shape for {algorithm}')


def sgm_ms(vals_ms: list[float], shift: float = 1.0) -> float:
    if not vals_ms:
        return 0.0
    return math.exp(sum(math.log(v + shift) for v in vals_ms) / len(vals_ms)) - shift


def parse_rat(val: str) -> Fraction:
    return Fraction(val)


def is_solved(row: dict, *, allow_approx: bool = False) -> bool:
    st = row.get('status')
    return st in ('optimal', 'approximate') if allow_approx else st == 'optimal'


def row_cost(row: dict) -> Fraction:
    return parse_rat(row['value'] if 'value' in row else row['cost'])


def row_ms(row: dict) -> float:
    if 'complete_algorithm_with_teardown_ns' in row and row['complete_algorithm_with_teardown_ns'] is not None:
        return float(row['complete_algorithm_with_teardown_ns']) / 1e6
    if 'optimizer_wall_ns' in row and row['optimizer_wall_ns'] is not None:
        return float(row['optimizer_wall_ns']) / 1e6
    return float(row['elapsed_ms'])


def verify_exact_parity(cases: list[dict], results_by_engine: dict[str, list[dict]]) -> None:
    for i, c in enumerate(cases):
        costs = {
            eng: row_cost(rows[i])
            for eng, rows in results_by_engine.items()
            if is_solved(rows[i])
        }
        if len(set(costs.values())) > 1:
            raise AssertionError(f'Parity mismatch on {c["name"]}: {costs}')


def summarize_exact(cases: list[dict], sizes: list[int], results_by_engine: dict[str, list[dict]]) -> list[dict]:
    out = []
    for m in sizes:
        idxs = [i for i, c in enumerate(cases) if c['n'] == 2 * m]
        entry: dict = {'m': m, 'n': 2 * m, 'count': len(idxs), 'engines': {}}
        for eng, rows in results_by_engine.items():
            solved = [rows[i] for i in idxs if is_solved(rows[i])]
            times = [row_ms(r) for r in solved]
            entry['engines'][eng] = {
                'solved': len(solved),
                'sgm_ms': round(sgm_ms(times), 2) if solved else None,
                'mean_states': round(sum(r.get('mt_states', 0) for r in solved) / len(solved), 1) if solved and eng == 'mt-exact' else None,
            }
        out.append(entry)
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description='Benchmark MT-DP on contracting regular combs B_m')
    parser.add_argument('--binary', type=Path, default=DEFAULT_BIN)
    parser.add_argument('--out', type=Path, default=DEFAULT_OUT)
    parser.add_argument('--timeout-ms', type=int, default=500)
    parser.add_argument('--seed', type=int, default=20261216)
    parser.add_argument('--per-size', type=int, default=5)
    args = parser.parse_args()

    rng = random.Random(args.seed)
    pf_sizes = [10, 14, 18, 22, 26]
    bal_sizes = [10, 12, 14, 16, 20, 24]
    unr_sizes = [8, 10]

    pf_cases = [make_pendants_first_comb(m, rng, f'comb-pf-B{m:02d}-{k:02d}') for m in pf_sizes for k in range(args.per_size)]
    bal_cases = [make_balanced_spine_comb(m, rng, f'comb-bal-B{m:02d}-{k:02d}') for m in bal_sizes for k in range(args.per_size)]
    unr_cases = [make_unrestricted_rank_comb(m, rng, f'comb-unr-B{m:02d}-{k:02d}') for m in unr_sizes for k in range(args.per_size)]

    with tempfile.TemporaryDirectory() as tmpdir:
        tmp = Path(tmpdir)
        pf_path = tmp / 'pf.json'
        bal_path = tmp / 'bal.json'
        unr_path = tmp / 'unr.json'
        pf_path.write_text(json.dumps({'cases': pf_cases}))
        bal_path.write_text(json.dumps({'cases': bal_cases}))
        unr_path.write_text(json.dumps({'cases': unr_cases}))

        pf_res = {
            eng: run_engine(args.binary, pf_path, eng, args.timeout_ms)
            for eng in ('mt-exact', 'exact-auto', 'bushy-ikkbz', 'dpccp', 'partition-tdsum')
        }
        verify_exact_parity(pf_cases, pf_res)

        bal_res = {
            eng: run_engine(args.binary, bal_path, eng, args.timeout_ms)
            for eng in ('mt-exact', 'exact-auto', 'bushy-ikkbz', 'dpccp', 'partition-tdsum')
        }
        verify_exact_parity(bal_cases, bal_res)

        unr_res = {
            'mt-fptas-0.5': run_engine(args.binary, unr_path, 'mt-fptas', args.timeout_ms, ['--mt-eps', '1/2']),
            'mt-fptas-0.2': run_engine(args.binary, unr_path, 'mt-fptas', args.timeout_ms, ['--mt-eps', '1/5']),
            'mt-exact': run_engine(args.binary, unr_path, 'mt-exact', args.timeout_ms),
            'dpccp': run_engine(args.binary, unr_path, 'dpccp', args.timeout_ms),
        }
        for eps_key, eps_val in [('mt-fptas-0.5', Fraction(1, 2)), ('mt-fptas-0.2', Fraction(1, 5))]:
            for i, row in enumerate(unr_res[eps_key]):
                if not is_solved(row, allow_approx=True):
                    continue
                lb = parse_rat(row['lower_bound'])
                ub = row_cost(row)
                assert lb <= ub <= (1 + eps_val) * lb, (eps_key, row.get('case'), lb, ub)
                for exact_eng in ('dpccp', 'mt-exact'):
                    erow = unr_res[exact_eng][i]
                    if is_solved(erow):
                        opt = row_cost(erow)
                        assert lb <= opt <= ub, (eps_key, exact_eng, row.get('case'), lb, opt, ub)

    unr_summary = []
    for m in unr_sizes:
        idxs = [i for i, c in enumerate(unr_cases) if c['n'] == 2 * m]
        entry: dict = {'m': m, 'n': 2 * m, 'count': len(idxs), 'engines': {}}
        for eng, rows in unr_res.items():
            is_fptas = eng.startswith('mt-fptas')
            solved = [rows[i] for i in idxs if is_solved(rows[i], allow_approx=is_fptas)]
            times = [row_ms(r) for r in solved]
            info: dict = {'solved': len(solved), 'sgm_ms': round(sgm_ms(times), 2) if solved else None}
            if is_fptas and solved:
                ratios = [float(row_cost(r) / parse_rat(r['lower_bound'])) for r in solved]
                info['max_ratio'] = round(max(ratios), 6)
                info['mean_ratio'] = round(sum(ratios) / len(ratios), 6)
                info['exact_certified'] = sum(1 for r in solved if r.get('exact_certified'))
            entry['engines'][eng] = info
        unr_summary.append(entry)

    payload = {
        'seed': args.seed,
        'timeout_ms': args.timeout_ms,
        'per_size': args.per_size,
        'pendants_first_d1': summarize_exact(pf_cases, pf_sizes, pf_res),
        'balanced_spine_d1': summarize_exact(bal_cases, bal_sizes, bal_res),
        'unrestricted_rank_fptas': unr_summary,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(payload, indent=2) + '\n')
    print(json.dumps(payload, indent=2))


if __name__ == '__main__':
    main()
