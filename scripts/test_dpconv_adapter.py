from __future__ import annotations

import tempfile
import unittest
from pathlib import Path

from dpconv_adapter import (
    InputFormatError,
    connected_support_masks,
    is_connected,
    native_input,
    parse_dpconv_file,
    support_coverage,
)


def brute_connected(adjacency: list[int]) -> set[int]:
    expected: set[int] = set()
    for mask in range(1, 1 << len(adjacency)):
        if is_connected(adjacency, mask):
            expected.add(mask)
    return expected


class DpconvAdapterTests(unittest.TestCase):
    def make_file(self, body: str, directory: Path) -> Path:
        path = directory / "query.csv"
        path.write_text(body, encoding="utf-8")
        return path

    def test_connected_support_enumerator_matches_exhaustive_graphs(self) -> None:
        graphs = [
            [0],
            [0b10, 0b01],
            [0b110, 0b101, 0b011],
            [0b0010, 0b0001, 0b1000, 0b0100],
        ]
        for adjacency in graphs:
            self.assertEqual(set(connected_support_masks(adjacency)), brute_connected(adjacency))

    def test_complete_graph_table_preserves_aliases_and_exact_cards(self) -> None:
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            path = self.make_file(
                "3 3 7\na b c\n0 1 1 2 0 2\n"
                "1 2\n2 3\n3 5\n4 7\n5 11\n6 13\n7 17\n",
                root,
            )
            case = parse_dpconv_file(path)
            self.assertEqual(case.aliases, ("a", "b", "c"))
            self.assertEqual(case.cards[7], "17")
            self.assertTrue(support_coverage(case)["complete"])
            native = native_input(case, root)["cases"][0]
            self.assertEqual(native["m"], 3)
            self.assertEqual(native["relation_aliases"][1], {"bit": 1, "alias": "b"})
            self.assertEqual(native["cards"]["1"], "2")

    def test_missing_connected_support_is_rejected_for_conversion(self) -> None:
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            path = self.make_file("3 2 5\na b c\n0 1 1 2\n1 2\n2 3\n4 5\n6 7\n7 11\n", root)
            case = parse_dpconv_file(path)
            coverage = support_coverage(case)
            self.assertFalse(coverage["complete"])
            self.assertEqual(coverage["missing_support_count"], 1)
            with self.assertRaisesRegex(InputFormatError, "support table incomplete"):
                native_input(case, root)

    def test_disconnected_graph_is_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            path = self.make_file("2 0 2\na b\n\n1 2\n2 3\n", root)
            with self.assertRaisesRegex(InputFormatError, "relation graph is disconnected"):
                parse_dpconv_file(path)

    def test_duplicate_support_is_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            path = self.make_file("2 1 3\na b\n0 1\n1 2\n2 3\n2 4\n", root)
            with self.assertRaisesRegex(InputFormatError, "duplicate support mask"):
                parse_dpconv_file(path)

    def test_noninteger_cardinality_is_rejected_without_rounding(self) -> None:
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            path = self.make_file("2 1 2\na b\n0 1\n1 2.5\n3 4\n", root)
            with self.assertRaisesRegex(InputFormatError, "exact nonnegative integer"):
                parse_dpconv_file(path)


if __name__ == "__main__":
    unittest.main()
