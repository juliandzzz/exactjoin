"""Tests for the frozen benchmark suites and their shared I/O."""

import gzip
import hashlib
import json
import unittest
from fractions import Fraction
from pathlib import Path

import bench_suite_io as suites


class NumberParsingTest(unittest.TestCase):
    def test_integer_decimal_scientific_and_rational(self):
        self.assertEqual(suites.parse_number("42"), Fraction(42))
        self.assertEqual(suites.parse_number("1.5"), Fraction(3, 2))
        self.assertEqual(suites.parse_number("2.5e-3"), Fraction(1, 400))
        self.assertEqual(suites.parse_number("3/8"), Fraction(3, 8))

    def test_negative_and_garbage_rejected(self):
        for text in ("-1", "abc", "1/0"):
            with self.assertRaises(ValueError):
                suites.parse_number(text)


class CaseValidationTest(unittest.TestCase):
    def base_case(self):
        return {
            "name": "t",
            "n": 3,
            "m": 2,
            "edges": [[0, 1], [1, 2]],
            "base_cards": ["100", "200", "300"],
            "edge_selectivities": ["1/20000", "1/60000"],
        }

    def test_accepts_valid_factorized_case(self):
        suites.validate_case(self.base_case())

    def test_rejects_disconnected_graph(self):
        case = self.base_case()
        case["edges"] = [[0, 1]]
        case["m"] = 1
        case["edge_selectivities"] = ["1/20000"]
        with self.assertRaises(ValueError):
            suites.validate_case(case)

    def test_rejects_duplicate_edge(self):
        case = self.base_case()
        case["edges"] = [[0, 1], [1, 0]]
        with self.assertRaises(ValueError):
            suites.validate_case(case)

    def test_rejects_card_and_factorized_mix(self):
        case = self.base_case()
        case["cards"] = {"1": "5"}
        with self.assertRaises(ValueError):
            suites.validate_case(case)

    def test_rejects_wrong_length_arrays(self):
        case = self.base_case()
        case["base_cards"] = ["100", "200"]
        with self.assertRaises(ValueError):
            suites.validate_case(case)


class ExactCardinalityTest(unittest.TestCase):
    def test_chain_product(self):
        edges = [(0, 1), (1, 2)]
        bases = [Fraction(100), Fraction(200), Fraction(300)]
        selectivities = [Fraction(1, 20000), Fraction(1, 60000)]
        self.assertEqual(
            suites.subset_cardinality(3, edges, bases, selectivities, {0, 1, 2}),
            Fraction(100 * 200 * 300, 20000 * 60000),
        )

    def test_floor_applied(self):
        edges = [(0, 1)]
        bases = [Fraction(1), Fraction(1)]
        selectivities = [Fraction(1, 100)]
        self.assertEqual(suites.subset_cardinality(2, edges, bases, selectivities, {0, 1}), Fraction(1, 100))
        self.assertEqual(suites.subset_cardinality(2, edges, bases, selectivities, {0, 1}, Fraction(1)), Fraction(1))


class FrozenSuiteTest(unittest.TestCase):
    def test_every_suite_validates_and_matches_manifest(self):
        paths = sorted(suites.SUITE_ROOT.glob("*/*.jsonl.gz"))
        self.assertGreaterEqual(len(paths), 5)
        for path in paths:
            max_n = suites.declared_max_n(path)
            cases = list(suites.read_suite(path))
            self.assertTrue(cases, path)
            for case in cases:
                suites.validate_case(case, max_n=max_n)
            manifest = json.loads((path.parent / "manifest.json").read_text(encoding="utf-8"))
            if "files" not in manifest:
                continue  # pre-existing suites predate the shared manifest format
            record = next(r for r in manifest["files"].values()
                          if r["path"].endswith(path.name))
            with gzip.open(path, "rb") as handle:
                payload = handle.read()
            self.assertEqual(hashlib.sha256(payload).hexdigest(), record["sha256"], path)


if __name__ == "__main__":
    unittest.main()

