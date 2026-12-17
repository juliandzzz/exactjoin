import unittest
from fractions import Fraction
from itertools import combinations, permutations
from pathlib import Path
from unittest.mock import patch

from analyze_ablation_hard import joined_rows, rank_summary, root_features
from bench_suite_io import connected, subset_cardinality


class RootFeatureTests(unittest.TestCase):
    def test_exact_features_against_connected_subset_enumeration(self):
        # The cheap end edges are linked by a non-cheap edge in the active core.
        edges = [(0, 1), (1, 2), (2, 3), (2, 4)]
        bases = [Fraction(x) for x in (2, 2, 16, 2, 16)]
        factors = [Fraction(x) for x in ("1/2", "1/2", "1/16", "1/4")]
        n = len(bases)
        case = {
            "name": "mixed-directions",
            "n": n,
            "m": len(edges),
            "edges": edges,
            "base_cards": list(map(str, bases)),
            "edge_selectivities": list(map(str, factors)),
        }
        costs = {}
        for k in range(1, n + 1):
            for selected in combinations(range(n), k):
                remap = {u: i for i, u in enumerate(selected)}
                induced = [
                    (remap[u], remap[v]) for u, v in edges if u in remap and v in remap
                ]
                if connected(k, induced):
                    costs[frozenset(selected)] = subset_cardinality(
                        n, edges, bases, factors, selected
                    )
        root = costs[frozenset(range(n))]
        lambdas = [
            min(cost for s, cost in costs.items() if set(edge) <= s) for edge in edges
        ]
        cherries = [costs[frozenset(e)] for e in edges]
        edge_bound = min(
            sum(lambdas) - lambdas[i] - lambdas[j] + cherries[i]
            for i, j in permutations(range(len(edges)), 2)
        )
        # Here root + 16 ties the middle edge, which must not count as cheap.
        row = root_features(case, root + 16, None)
        self.assertEqual(row["root_cardinality"], root)
        self.assertEqual(row["root_lb"], root + max(min(cherries), edge_bound))
        self.assertEqual(row["connected_supports"], len(costs))
        self.assertEqual(row["diameter"], 3)
        self.assertEqual(row["cheap_edges_at_seed"], 2)
        self.assertEqual(row["active_core_at_seed"], 4)
        self.assertEqual(row["kernel_size"], 2)
        self.assertEqual(row["d2"], 4)
        self.assertIsNone(row["active_core_at_terminal"])

    def test_average_ranks_preserve_exact_fraction_ties(self):
        try:
            import polars  # noqa: F401
        except ImportError:
            self.skipTest("optional Polars analysis dependency is not installed")
        from analyze_ablation_hard import FEATURES

        rows = [
            {
                "n": 50,
                "status": status,
                "probes": probes,
                "grid_status": grid_status,
                "grid_probes": grid_probes,
                "probe_lower_bound": lower_bound,
                **dict.fromkeys(FEATURES, feature),
            }
            for status, probes, grid_status, grid_probes, lower_bound, feature in [
                ("optimal", 1, "optimal", 1, 1, Fraction(1)),
                ("optimal", 5, "probe-limit", 3, 5, Fraction(1)),
                (
                    "probe-limit",
                    None,
                    "probe-limit",
                    3,
                    6,
                    Fraction(10**30 + 1, 10**30),
                ),
            ]
        ]
        summary = {
            r["cohort"]: r
            for r in rank_summary(rows)
            if (r["n"], r["feature"]) == (50, "root_cardinality")
        }
        self.assertEqual(summary["clipped"]["pairs"], 3)
        self.assertEqual(summary["clipped"]["distinct_feature"], 2)
        self.assertAlmostEqual(summary["clipped"]["rho"], 0.5)
        self.assertEqual(summary["completed"]["pairs"], 2)
        self.assertIsNone(summary["completed"]["rho"])
        self.assertEqual(summary["identified"]["pairs"], 3)
        self.assertAlmostEqual(summary["identified"]["rho"], 3**0.5 / 2)


class SolveJoinTests(unittest.TestCase):
    def test_cross_mask_contributes_cost_but_not_probe_count(self):
        names = ["cross", "same", "unresolved"]
        cases = [{"name": name, "n": 50} for name in names]
        grid_row = {
            "mask": "all",
            "status": "probe-limit",
            "probes": 256,
            "opt_cost": None,
            "initial_incumbent": "10",
        }
        grid = dict.fromkeys(names, grid_row)
        reference = {
            "cross": {
                "mask": "abcdf",
                "status": "optimal",
                "opt_cost": "9",
                "probes": 3,
            },
            "same": {
                "mask": "all",
                "status": "optimal",
                "opt_cost": "9",
                "probes": 300,
            },
            "unresolved": {
                "mask": "abcdf",
                "status": "probe-limit",
                "opt_cost": None,
                "probes": 900,
            },
        }
        with (
            patch("analyze_ablation_hard.read_suite", return_value=cases),
            patch(
                "analyze_ablation_hard.read_solve_rows", side_effect=[grid, reference]
            ),
            patch("analyze_ablation_hard.root_features", return_value={}),
        ):
            cross, same, unresolved = joined_rows(
                Path("grid"), Path("reference"), set()
            )
        self.assertEqual(cross["terminal_value"], Fraction(9))
        self.assertIsNone(cross["probes"])
        self.assertIsNone(cross["reference_probes"])
        self.assertEqual(same["reference_probes"], 300)
        self.assertEqual(same["probes"], 300)
        self.assertEqual(unresolved["probe_lower_bound"], 256)


if __name__ == "__main__":
    unittest.main()
