"""Exercise the local shape harness with frozen inputs and fake executables only."""

import contextlib
import io
import json
import os
import signal
import subprocess
import sys
import tempfile
import time
import unittest
from collections import Counter
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

import bench_local_shape as bench


class FrozenWorkloadTest(unittest.TestCase):
    def test_full_cohort(self):
        rows = list(bench.workload("full"))
        self.assertEqual(
            Counter(group for group, _, _ in rows),
            {"NR20": 10, "NR30": 10, "NR40": 100, "NR50": 100, "NR60": 100,
             "JOB": 113, "CEB": 49},
        )
        for n in (20, 30, 40, 50, 60):
            names = {case["name"] for group, case, _ in rows if group == f"NR{n}"}
            self.assertEqual(
                names,
                {f"nr-tree-n{n:03}-{i:03}" for i in range(0, 100, 10 if n < 40 else 1)},
            )
        self.assertTrue(all(limit is None for _, _, limit in rows))

    def test_hard_control_preserves_repeat_and_prefix_budgets(self):
        cases = list(bench.workload("hard-control"))
        self.assertEqual(
            Counter(case["name"] for _, case, _ in cases if case["n"] == 50),
            {"nr-tree-n050-016": 1, "nr-tree-n050-023": 3, "nr-tree-n050-051": 1},
        )
        self.assertEqual(
            {case["name"] for _, case, cap in cases if cap == 256},
            {name for name in bench.HARD if "-n060-" in name},
        )
        self.assertEqual({case["name"] for _, case, _ in bench.workload("hard")}, bench.HARD)


@unittest.skipUnless(bench.psutil and sys.platform in {"darwin", "linux"}, "requires psutil and wait4")
class PairedRunnerTest(unittest.TestCase):
    def test_distinct_arms_and_order_across_shard_start(self):
        fake = [
            f"#!{sys.executable}",
            "import json, os, sys",
            "case, = json.load(sys.stdin)['cases']",
            "assert sys.argv[sys.argv.index('--timeout-ms') + 1] == '500'",
            "value = '7/2' if '--local-shape-bound' in sys.argv else '3.5'",
            "result = dict(case=case['name'], n=case['n'], status='optimal', value=value,",
            "              plan_valid=True, complete_algorithm_ns=23,",
            "              stats=dict(probes=7, pid=os.getpid()))",
            "print(json.dumps(dict(results=[result])))",
        ]
        with tempfile.TemporaryDirectory(dir=bench.ROOT / "scripts") as path:
            tmp = Path(path)
            baseline, candidate = tmp / "fake-before", tmp / "fake-after"
            for binary in (baseline, candidate):
                binary.write_text("\n".join(fake) + "\n")
                binary.chmod(0o700)
            output = tmp / "results.jsonl"
            with patch.object(tempfile, "tempdir", path), contextlib.redirect_stderr(io.StringIO()):
                bench.main([
                    str(output), "--suite", "hard-control", "--candidate", "ABCDFGH",
                    "--baseline-binary", str(baseline), "--candidate-binary", str(candidate),
                    "--shards", "3", "--shard", "1", "--start-pair", "1", "--max-pairs", "2",
                ])
            a, b = [json.loads(line) for line in output.read_text().splitlines()]

        self.assertEqual((a["pair_index"], b["pair_index"]), (5, 6))
        self.assertEqual([run["arm"] for run in a["runs"]], ["candidate", "baseline"])
        self.assertEqual([run["arm"] for run in b["runs"]], ["baseline", "candidate"])
        candidate_run, baseline_run = a["runs"]
        self.assertEqual(candidate_run["argv"][-4:], ["abcdfg", "--local-shape-bound", "--max-probes", "256"])
        self.assertEqual(baseline_run["argv"][-3:], ["abcdf", "--max-probes", "256"])
        runs = a["runs"] + b["runs"]
        self.assertEqual(len({run["stats"]["pid"] for run in runs}), 4)
        for run in runs:
            self.assertEqual(run["probes"], 7)
            self.assertEqual(run["algorithm_ns"], 23)
            self.assertGreater(run["wall_ns"], 0)
            self.assertGreater(run["peak_rss_bytes"], 0)

    def test_rss_watchdog_kills_and_reaps(self):
        with patch.object(bench.psutil.Process, "memory_info", return_value=SimpleNamespace(
            rss=bench.LIVE_RSS_LIMIT,
        )):
            self.check_watchdog("rss-limit")

    def test_wall_watchdog_kills_and_reaps(self):
        with patch.object(bench, "WALL_LIMIT_NS", 20_000_000):
            self.check_watchdog("wall-limit")

    def check_watchdog(self, reason):
        cmd = [sys.executable, "-B", "-c", "import time; time.sleep(20)"]
        started = time.monotonic_ns()
        with subprocess.Popen(cmd) as proc:
            guard, _, peak = bench.wait_guarded(proc, started)
            self.assertEqual(guard, reason)
            self.assertEqual(proc.returncode, -signal.SIGKILL)
            self.assertGreater(peak, 0)
            with self.assertRaises(ChildProcessError):
                os.waitpid(proc.pid, os.WNOHANG)


if __name__ == "__main__":
    unittest.main()
