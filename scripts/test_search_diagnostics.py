import itertools
import unittest
from fractions import Fraction
from random import Random

from plot_search_diagnostics import reuse_threshold, root_metrics


class RootMetricsTests(unittest.TestCase):
    def test_equal_totals_do_not_count_as_a_win(self):
        modes = {
            "pg-exactjoin": {"planning_ms": 4.2, "execution_ms": 0.4},
            "pg-geqo": {"planning_ms": 1.2, "execution_ms": 0.7},
        }
        self.assertEqual(reuse_threshold(modes), (10.0, 11))

    def test_six_relation_probe(self):
        case = {
            "base_cards": [8, 1, 6, 1, 4, 6],
            "edges": [(i, i + 1) for i in range(5)],
            "edge_selectivities": [Fraction(1, x) for x in (8, 3, 1, 2, 6)],
        }
        self.assertEqual(root_metrics(case), (13, 9, 6, 2))

    def test_matching_and_span_against_exhaustive_subsets(self):
        rng = Random(107)
        for n in range(3, 10):
            for _ in range(30):
                b = [rng.randint(1, 6) for _ in range(n)]
                edges = [(rng.randrange(j), j) for j in range(1, n)]
                factors = [Fraction(1, rng.randint(1, 8)) for _ in edges]
                case = {"base_cards": b, "edges": edges, "edge_selectivities": factors}
                _, slack, span, budget = root_metrics(case)
                costs = {(i, j): b[i] * b[j] * f for (i, j), f in zip(edges, factors)}
                active = {v for e in edges if costs[e] < slack for v in e}
                k, h = n if active else 0, 0
                for size in range(1, n):
                    for subset in itertools.combinations(edges, size):
                        vertices = set(itertools.chain.from_iterable(subset))
                        if (
                            len(vertices) == 2 * size
                            and sum(costs[e] for e in subset) < slack
                        ):
                            h = size
                        if active and active <= vertices and len(vertices) == size + 1:
                            k = min(k, len(vertices))
                self.assertEqual((span, budget), (k, h))
