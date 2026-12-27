"""Check deterministic ablation measurement and censoring contracts."""

from pathlib import Path
import unittest

from bench_bnb_ablation import COUNTERS, load_corpus, measurement, parse_mask, solver_command


class AblationTests(unittest.TestCase):
    def test_frozen_corpus_and_repeatable_sample(self):
        corpus = load_corpus()
        self.assertEqual(len(corpus), 592)
        self.assertEqual(len({case["name"] for _, case in corpus}), len(corpus))
        samples = load_corpus(5)
        self.assertEqual(len(samples), 40)
        self.assertEqual(samples, load_corpus(5))

    def test_mask_is_canonicalized(self):
        self.assertEqual(parse_mask("fdc"), "cdf")
        self.assertEqual(parse_mask("fedcba"), "all")

    def test_full_replay_pins_the_six_original_mechanisms(self):
        self.assertEqual(solver_command(Path("solver"), "all", 1)[-2:],
                         ["--bnb-features", "abcdef"])
        self.assertNotIn("--bnb-features", solver_command(Path("solver"), "legacy", 1))

    def test_censoring_is_not_a_completed_cost(self):
        case = {"name": "fixture", "n": 2}
        result = {
            "case": "fixture",
            "n": 2,
            "status": "probe-limit",
            "plan_valid": False,
            "value": None,
            "stats": {**dict.fromkeys(COUNTERS, 7), "initial_incumbent": "11/3"},
        }
        row = measurement("all", 7, "example", case, result)
        self.assertIsNone(row["opt_cost"])
        self.assertEqual(row["initial_incumbent"], "11/3")
        self.assertEqual(row["probes"], 7)
        with self.assertRaises(RuntimeError):
            measurement("all", 8, "example", case, result)
        result.update(status="optimal", plan_valid=True, value="10/4")
        self.assertEqual(
            measurement("all", 7, "example", case, result)["opt_cost"], "5/2"
        )
        result["status"] = "timeout"
        with self.assertRaises(RuntimeError):
            measurement("all", 7, "example", case, result)
