"""Exercise offline ledger validation; no solver subprocesses."""

import json
import tempfile
import unittest
from pathlib import Path

import check_local_shape as check


class LedgerValidationTest(unittest.TestCase):
    def test_merge_and_replay_exact_costs(self):
        with tempfile.TemporaryDirectory(dir=check.ROOT / "scripts") as directory:
            first = write_pair(Path(directory) / "first.jsonl", make_pair(0))
            second = write_pair(Path(directory) / "second.jsonl", make_pair(1))
            (pairs,) = check.read_ledgers([second, first]).values()
            self.assertEqual(set(pairs), {0, 1})
            for _, runs, witness_checks in pairs.values():
                self.assertEqual(tuple(r["arm"] for r in runs), ("baseline", "candidate"))
                self.assertEqual(witness_checks, 2)
            with self.assertRaisesRegex(ValueError, "duplicate pair index"):
                check.read_ledgers([first, first])

    def test_reject_identical_but_wrong_costs(self):
        row = make_pair(0)
        for run in row["runs"]:
            run["value"] = "0"
        with tempfile.TemporaryDirectory(dir=check.ROOT / "scripts") as directory:
            path = write_pair(Path(directory) / "bad.jsonl", row)
            with self.assertRaisesRegex(ValueError, "differs from archived witness"):
                check.read_ledgers([path])

    def test_reject_failed_rss_and_wrong_arm_order(self):
        row = make_pair(1)
        row["runs"].reverse()
        with self.assertRaisesRegex(ValueError, "misordered arms"):
            check.validate_pair(row)
        row["runs"].reverse()
        row["runs"][0]["peak_rss_bytes"] = check.PEAK_RSS_LIMIT
        with self.assertRaisesRegex(ValueError, "RSS limit violated"):
            check.validate_pair(row)

    def test_speed_is_median_of_paired_ratios(self):
        durations = [(10, 9), (100, 1), (101, 1000)]
        pairs = [({"algorithm_ns": a * check.MS}, {"algorithm_ns": b * check.MS}) for a, b in durations]
        self.assertEqual(check.times(pairs, "algorithm_ns"), ("211.000 / 1010.000", "100.000 / 9.000", "1.111×"))
        self.assertEqual(check.times([], "algorithm_ns"), ("—", "—", "—"))


def make_pair(index):
    group, case, cap = check.cohort("hard")[index]
    value = next(row["value"] for _, row in check.json_lines(check.ARCHIVE) if row["case"] == case["name"])
    runs = []
    for arm, variant, flags in (("baseline", "ABCDF", ()), ("candidate", "ABCDFH", ("--local-shape-bound",))):
        argv = [f"/{arm}", "--input", "-", "--algorithm", "bushy-ikkbz", "--instrument",
                "--timeout-ms", "500", "--bnb-features", "abcdf", *flags]
        runs.append({
            "arm": arm, "variant": variant, "argv": argv, "wall_ns": 12, "algorithm_ns": 10,
            "peak_rss_bytes": 10, "sampled_rss_bytes": 9, "returncode": 0,
            "probes": 2, "stats": {"probes": 2}, "status": "optimal", "value": value,
        })
    return {
        "suite": "hard", "group": group, "case": case["name"], "n": case["n"], "pair_index": index,
        "timeout_ms": 500, "max_probes": cap, "runs": runs[::-1] if index % 2 else runs,
    }


def write_pair(path, row):
    path.write_text(json.dumps(row) + "\n", encoding="utf-8")
    return path


if __name__ == "__main__":
    unittest.main()
