#!/usr/bin/env python3
"""Zero-pollution single-tenant benchmark for SupportBnB + TreeProduct vs exact baselines."""

import argparse
import json
import os
import statistics
import subprocess
import sys
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / 'scripts'))
from bench_suite_io import read_suite  # noqa: E402

BINARY = ROOT / 'solver' / 'target' / 'release' / 'exactjoin'

ALGORITHMS = [
    ('BF', 'bf-bitmap-desc-size', ['--support-state', 'dense']),
    ('DPccp', 'dpccp', []),
    ('BU0', 'partition-bu0', []),
    ('TDsum', 'partition-tdsum', []),
    ('SupportBnB-plain', 'support-bnb-plain', []),
    ('SupportBnB', 'support-bnb', []),
    ('BushyIKKBZ', 'bushy-ikkbz', []),
]


class PersistentWorker:
    def __init__(self, algorithm: str, extra_args: list[str], timeout_ms: int, instrument: bool):
        cmd = [str(BINARY), '--input', '-', '--algorithm', algorithm, '--timeout-ms', str(timeout_ms)]
        cmd.extend(extra_args)
        if instrument:
            cmd.append('--instrument')
        env = os.environ.copy()
        env['QJ_R169_PERSISTENT_STDIN'] = '1'
        self.proc = subprocess.Popen(
            cmd,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            bufsize=1,
            env=env,
        )
        ready = json.loads(self.proc.stdout.readline())
        if ready.get('event') != 'ready':
            raise RuntimeError(f'worker failed to start: {ready}')

    def run_case(self, case: dict) -> dict:
        line = json.dumps({'cases': [case]}, separators=(',', ':')) + '\n'
        self.proc.stdin.write(line)
        self.proc.stdin.flush()
        resp = json.loads(self.proc.stdout.readline())
        if 'error' in resp:
            raise RuntimeError(f"worker error on {case['name']}: {resp['error']}")
        return resp['payload']['results'][0]

    def close(self):
        if self.proc.stdin:
            self.proc.stdin.close()
        self.proc.wait()


def load_workloads(profile: str) -> list[tuple[str, list[dict]]]:
    job = list(read_suite(ROOT / 'benchmarks/job-113/native-inputs.jsonl.gz'))
    ceb = list(read_suite(ROOT / 'benchmarks/ceb-pilot-49/inputs/native-inputs.jsonl.gz'))
    lfd = list(read_suite(ROOT / 'benchmarks/lfd-conv-388/conv-instances.jsonl.gz'))
    nr = list(read_suite(ROOT / 'benchmarks/neumann-radke-trees/nr-trees-n20-60.jsonl.gz'))
    qg = list(read_suite(ROOT / 'benchmarks/qgrael-stress/stress-suite.jsonl.gz'))
    sq = list(read_suite(ROOT / 'benchmarks/sqlite-select5/select5-trees.jsonl.gz'))

    by_nr = defaultdict(list)
    for c in nr:
        by_nr[c['n']].append(c)
    by_qg = defaultdict(list)
    for c in qg:
        fam = c['name'].split('-')[1]
        by_qg[fam].append(c)
    sq64 = [c for c in sq if c['n'] == 64]

    if profile == 'probe':
        return [
            ('JOB-113', job),
            ('CEB-49', ceb),
            ('LFD-388', lfd),
            ('NR20', by_nr[20][:10]),
            ('NR30', by_nr[30][:10]),
            ('NR40', by_nr[40][:10]),
            ('QG-star-12', by_qg['star'][:12]),
            ('QG-snowflake-12', by_qg['snowflake'][:12]),
            ('QG-clique-12', by_qg['clique'][:12]),
            ('QG-grid-12', by_qg['grid'][:12]),
            ('SQLite64-12', sq64),
        ]
    elif profile == 'frontier':
        return [
            ('NR30-25', by_nr[30][:25]),
            ('NR40-25', by_nr[40][:25]),
            ('NR50-10', by_nr[50][:10]),
            ('QG-star-48', by_qg['star']),
            ('QG-snowflake-32', by_qg['snowflake']),
            ('QG-clique-40', by_qg['clique']),
            ('QG-grid-32', by_qg['grid']),
        ]
    raise ValueError(profile)


def extract_oracle_calls(res: dict, algo: str):
    if res.get('status') != 'optimal':
        return None
    if algo == 'dpccp':
        return res.get('cardinality_oracle_calls')
    stats = res.get('stats') or {}
    return stats.get('cardinality_oracle_calls')


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--profile', choices=['probe', 'frontier'], default='probe')
    ap.add_argument('--timeout-ms', type=int, default=500)
    ap.add_argument('--reps', type=int, default=3)
    ap.add_argument('--algos', nargs='*', default=None)
    ap.add_argument('--out', required=True)
    args = ap.parse_args()

    algos = [a for a in ALGORITHMS if args.algos is None or a[0] in args.algos]
    workloads = load_workloads(args.profile)
    workers = {label: PersistentWorker(alg, extra, args.timeout_ms, False) for label, alg, extra in algos}
    work_workers = {label: PersistentWorker(alg, extra, args.timeout_ms, True) for label, alg, extra in algos}

    rows = []
    exact_values: dict[str, Fraction] = {}
    mismatches = 0

    try:
        for group, cases in workloads:
            sys.stderr.write(f'[{args.profile}] Running {group} ({len(cases)} cases)...\n')
            sys.stderr.flush()
            for q_idx, case in enumerate(cases):
                # 1 warmup per algorithm
                for label, alg, _ in algos:
                    res = workers[label].run_case(case)
                    if res['status'] == 'optimal':
                        assert res['plan_valid'], f"invalid plan {label} {case['name']}"
                        val = Fraction(res['value'])
                        if case['name'] in exact_values:
                            if exact_values[case['name']] != val:
                                mismatches += 1
                                raise RuntimeError(f"VALUE MISMATCH {case['name']} {label}: {val} vs {exact_values[case['name']]}")
                        else:
                            exact_values[case['name']] = val
                # Timed uninstrumented reps with rotating order
                for rep in range(args.reps):
                    shift = (q_idx + rep) % len(algos)
                    order = algos[shift:] + algos[:shift]
                    for label, alg, _ in order:
                        res = workers[label].run_case(case)
                        if res['status'] == 'optimal':
                            assert res['plan_valid']
                            val = Fraction(res['value'])
                            if case['name'] in exact_values and exact_values[case['name']] != val:
                                mismatches += 1
                                raise RuntimeError(f"VALUE MISMATCH {case['name']} {label}")
                            exact_values[case['name']] = val
                        rows.append({
                            'phase': 'time',
                            'group': group,
                            'case': case['name'],
                            'n': case['n'],
                            'm': case['m'],
                            'rep': rep,
                            'label': label,
                            'algorithm': alg,
                            'status': res['status'],
                            'ns': res.get('complete_algorithm_with_teardown_ns'),
                            'core_ns': res.get('complete_algorithm_ns'),
                            'value': res.get('value'),
                        })
                # Separate instrumented work pass
                for label, alg, _ in algos:
                    res = work_workers[label].run_case(case)
                    rows.append({
                        'phase': 'work',
                        'group': group,
                        'case': case['name'],
                        'n': case['n'],
                        'm': case['m'],
                        'label': label,
                        'algorithm': alg,
                        'status': res['status'],
                        'oracle_calls': extract_oracle_calls(res, alg),
                        'stats': res.get('stats'),
                    })
    finally:
        for w in list(workers.values()) + list(work_workers.values()):
            w.close()

    out_path = Path(args.out)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    with out_path.open('w', encoding='utf-8') as f:
        for r in rows:
            f.write(json.dumps(r) + '\n')

    # Print clean summary table
    labels = [a[0] for a in algos]
    print(f'Exact value mismatches: {mismatches}')
    print()
    print('| Workload | ' + ' | '.join(labels) + ' | Paired BF/SupportBnB |')
    print('|---|' + '---:|' * (len(labels) + 1))
    for group, cases in workloads:
        by_lbl_case = defaultdict(lambda: defaultdict(list))
        for r in rows:
            if r['phase'] == 'time' and r['group'] == group and r['status'] == 'optimal' and r['ns'] is not None:
                by_lbl_case[r['label']][r['case']].append(r['ns'])
        cells = []
        per_case_med = {}
        for lbl in labels:
            meds = {c: statistics.median(v) for c, v in by_lbl_case[lbl].items() if len(v) == args.reps}
            any_meds = {c: statistics.median(v) for c, v in by_lbl_case[lbl].items()}
            per_case_med[lbl] = any_meds
            if any_meds:
                m_ms = statistics.median(any_meds.values()) / 1e6
                if len(meds) == len(any_meds):
                    cells.append(f'{len(any_meds)}/{len(cases)}; {m_ms:.4f}')
                else:
                    cells.append(f'{len(meds)}({len(any_meds)})/{len(cases)}; {m_ms:.4f}')
            else:
                cells.append(f'0/{len(cases)}; —')
        # Paired BF / SupportBnB on common solved
        paired_cell = '—'
        if 'BF' in per_case_med and 'SupportBnB' in per_case_med:
            common = sorted(set(per_case_med['BF']) & set(per_case_med['SupportBnB']))
            if common:
                ratios = [per_case_med['BF'][c] / per_case_med['SupportBnB'][c] for c in common]
                paired_cell = f'{statistics.median(ratios):.2f}x ({len(common)})'
        print(f'| {group} | ' + ' | '.join(cells) + f' | {paired_cell} |')

    print()
    print('### Median Oracle Calls (Instrumented Pass, Completed Queries)')
    print('| Workload | ' + ' | '.join(labels) + ' |')
    print('|---|' + '---:|' * len(labels))
    for group, cases in workloads:
        cells = []
        for lbl in labels:
            vals = [r['oracle_calls'] for r in rows if r['phase'] == 'work' and r['group'] == group and r['label'] == lbl and r['oracle_calls'] is not None]
            cells.append(f'{statistics.median(vals):.1f}' if vals else '—')
        print(f'| {group} | ' + ' | '.join(cells) + ' |')


if __name__ == '__main__':
    main()
