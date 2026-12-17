"""Unit tests for scripts/eval_heuristics.py."""

from __future__ import annotations

import json
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import eval_heuristics as eh


class EvalHeuristicsTests(unittest.TestCase):
    def test_ikkbz_and_cout_match_exact_oracles(self) -> None:
        report = eh.run_self_tests()
        self.assertEqual(report["random_trees_tested"], 40)
        self.assertEqual(report["ikkbz_vs_ld_dp_exact_matches"], 40)
        self.assertEqual(report["cout_vs_exactjoin_exact_matches"], 40)
        self.assertEqual(report["violations"], 0)

    def test_saved_summary_invariants(self) -> None:
        out_path = eh.DATA_DIR / "heuristic-suboptimality.json"
        if not out_path.exists():
            self.skipTest("heuristic-suboptimality.json not generated yet")
        data = json.loads(out_path.read_text(encoding="utf-8"))
        meta = data["metadata"]
        self.assertEqual(meta["ratio_lt_1_violations"], 0)
        job_n = data["suites"]["job-113"]["goo"]["count"]
        ceb_n = data["suites"]["ceb-49"]["goo"]["count"]
        nr_n = data["suites"]["ood-nr-trees"]["all"]["goo"]["count"]
        topo_n = data["suites"]["ood-topologies"]["all"]["goo"]["count"]
        sweep_n = data["suites"]["ood-sweeps"]["all"]["goo"]["count"]
        self.assertEqual(meta["total_certified_cases"], job_n + ceb_n + nr_n + topo_n + sweep_n)
        self.assertEqual(job_n, 113)
        self.assertEqual(ceb_n, 49)
        self.assertEqual(nr_n, 575)
        self.assertGreaterEqual(topo_n, 350)
        self.assertEqual(sweep_n, 300)


if __name__ == "__main__":
    unittest.main()
