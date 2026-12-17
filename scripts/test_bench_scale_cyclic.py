"""Deterministic harness checks; no native solver is invoked."""

from __future__ import annotations

import argparse
import json
import os
import signal
import tempfile
import time
import unittest
from contextlib import nullcontext
from fractions import Fraction
from functools import cache
from pathlib import Path
from unittest.mock import Mock, call, patch

import bench_scale_cyclic as bench
from validate_native import connected


def triangle() -> dict:
    return {
        "name": "triangle", "n": 3, "m": 3, "edges": [[0, 1], [1, 2], [0, 2]],
        "base_cards": ["1", "1", "1"], "edge_selectivities": ["1/10", "20", "1/2"],
        "card_floor": "3/2",
    }


def fake_result(trial: bench.Trial, variant: bench.Variant, solved: bool = True) -> dict:
    return {
        "format_version": 1, "prepare_and_run_wall_ns": 200, "results": [{
            "status": "optimal" if solved else "timeout", "optimal": solved,
            "algorithm": variant.result_algorithm, "case": trial.case["name"],
            "n": trial.case["n"], "m": trial.case["m"],
            "plan": [[0, 1], 2], "plan_valid": True, "plan_internal_nodes": 2,
            "value": "6/2", "root_cardinality": "3/2", "normalized_value": "3/2",
            "complete_algorithm_ns": 82 if solved else None,
            "complete_algorithm_with_teardown_ns": 123 if solved else None,
            "optimizer_wall_ns": 123, "stats": {"probes": 13},
        }],
    }


def child(output: dict | None = None, *, rss: int = 5000, code: int = 0,
          stop: str | None = None) -> bench.ChildResult:
    data = b"" if output is None else json.dumps(output).encode()
    return bench.ChildResult(code, stop, 1_000, 30, 20, rss, 2000, data, b"")


def unrestricted_fixture_opt(replay: bench.Replay) -> Fraction:
    @cache
    def unrestricted(mask: int) -> Fraction:
        if mask & (mask - 1) == 0:
            return Fraction(0)
        costs = []
        left = (mask - 1) & mask
        while left:
            right = mask ^ left
            if left < right and connected(left, replay.adj) and connected(right, replay.adj):
                costs.append(unrestricted(left) + unrestricted(right))
            left = (left - 1) & mask
        return min(costs) + replay.card(mask)

    return unrestricted(replay.full)


class WorkloadTests(unittest.TestCase):
    def test_inventory_contains_all_requested_frozen_and_synthetic_cases(self) -> None:
        trials = bench.plan_trials(bench.DEFAULT_PHASES, None, None)
        inv = bench.inventory_report(trials)
        counts = {(g["phase"], g["suite"]): (g["cases"], g["cyclic"]) for g in inv["groups"]}
        self.assertEqual(counts, {
            ("history", "NR20-60"): (500, 0), ("wide", "NR70-100"): (400, 0),
            ("history", "JOB"): (113, 111), ("history", "CEB"): (49, 48),
            ("cyclic", "JOB"): (113, 111), ("cyclic", "CEB"): (49, 48),
            ("cyclic", "LFD"): (388, 144), ("cyclic", "QG"): (72, 72),
            ("wings", "diamond-wing"): (81, 81),
        })
        self.assertEqual(inv["planned_runs"], 6610)

    def test_selecting_cases_does_not_change_pair_direction(self) -> None:
        trials = bench.plan_trials(["wings"], None, ["diamond-wing-n021"])
        (trial,) = trials
        self.assertEqual(trial.ordinal, 1)
        self.assertEqual(trial.run_order(), trial.variants[::-1])

    def test_variant_filter_keeps_all_622_local_support_pairs(self) -> None:
        keys = [bench.SUPPORT.key, bench.LOCAL.key]
        trials = bench.plan_trials(["cyclic"], None, None, keys)
        planned = bench.inventory_report(trials)
        self.assertEqual(len(trials), 622)
        self.assertEqual(planned["planned_runs"], 1244)
        self.assertEqual({g["suite"]: g["cases"] for g in planned["groups"]},
                         {"JOB": 113, "CEB": 49, "LFD": 388, "QG": 72})
        self.assertTrue(all(t.variants == (bench.SUPPORT, bench.LOCAL) for t in trials))
        summaries = bench.summarize(trials, {})["groups"]
        for group in summaries:
            (pair,) = group["pairs"]
            self.assertEqual((pair["left"], pair["right"], pair["cases"]), (*keys, group["cases"]))

    def test_variants_do_not_create_trials_for_ineligible_cases(self) -> None:
        trials = bench.plan_trials(["history", "boundary"], ["unit-star"], None, [bench.BASELINE.key])
        self.assertEqual(trials, [])


class ExactReplayTests(unittest.TestCase):
    def test_factorized_parent_uses_raw_factors_then_applies_floor(self) -> None:
        replay = bench.Replay(triangle())
        self.assertEqual(replay.plan_cost([[0, 1], 2]), Fraction(3))

    def test_cartesian_duplicate_and_missing_leaves_are_invalid(self) -> None:
        case = {**triangle(), "edges": [[0, 1], [1, 2]], "m": 2, "edge_selectivities": ["1", "1"]}
        replay = bench.Replay(case)
        for plan, message in (([[0, 2], 1], "crossing"), ([[0, 1], 1], "duplicate"),
                              ([0, 1], "every relation")):
            with self.subTest(plan=plan), self.assertRaisesRegex(ValueError, message):
                replay.plan_cost(plan)

    def test_exact_table_replay_uses_decimal_bitmask_keys(self) -> None:
        case = {"n": 3, "edges": [[0, 1], [0, 2]], "cards": {"5": "1/12", "7": "9e-1"}}
        self.assertEqual(bench.Replay(case).plan_cost([[0, 2], 1]), Fraction(59, 60))

    def test_bit_127_and_deeply_nested_json_plan(self) -> None:
        (trial,) = bench.plan_trials(["boundary"], None, None)
        plan = 0
        for v in range(1, 128):
            plan = [plan, v]
        replay = bench.Replay(trial.case)
        self.assertEqual(replay.full, (1 << 128) - 1)
        self.assertEqual(replay.plan_cost(json.loads(json.dumps(plan))), Fraction(127))
        cert = bench.certificate(trial, replay)
        assert cert is not None
        self.assertEqual(cert["opt_cost"], "127")

    def test_small_wing_certificate_matches_unrestricted_subset_dp(self) -> None:
        for n in range(6, 11):
            with self.subTest(n=n):
                case, _ = bench.diamond_wing(n)
                trial = bench.Trial("wings", "diamond-wing", case, (), 0)
                replay = bench.Replay(case)
                cert = bench.certificate(trial, replay)
                assert cert is not None
                self.assertEqual(Fraction(cert["opt_cost"]), unrestricted_fixture_opt(replay))

    def test_wide_wing_certificate_matches_fixture_formula(self) -> None:
        for n in (20, 30, 40, 50, 100):
            with self.subTest(n=n):
                case, blocks = bench.diamond_wing(n)
                trial = bench.Trial("wings", "diamond-wing", case, (), 0)
                cert = bench.certificate(trial, bench.Replay(case))
                assert cert is not None
                b = len(blocks)
                expected = Fraction(7 + 3 * ((b + 1) // 2) + 5 * (b // 2), 4)
                self.assertEqual(Fraction(cert["opt_cost"]), expected)
                self.assertEqual(cert["states"], 14 + 7 * b)
                self.assertLess(expected, Fraction(cert["threshold"]))


class MeasurementTests(unittest.TestCase):
    def setUp(self) -> None:
        self.trial = bench.Trial("wide", "fixture", triangle(), (bench.BUSHY, bench.SHAPE), 0)
        self.replay = bench.Replay(self.trial.case)

    def measure(self, proc: bench.ChildResult) -> dict:
        return bench.measurement(self.trial, bench.BUSHY, proc, self.replay, None)

    def test_interrupted_incumbent_is_not_an_optimum(self) -> None:
        row = self.measure(child(fake_result(self.trial, bench.BUSHY, solved=False)))
        self.assertEqual((row["status"], row["witness_cost"], row["opt_cost"]), ("timeout", "3", None))
        self.assertIsNone(row["complete_algorithm_ns"])
        self.assertEqual(row["optimizer_wall_ns"], 123)

    def test_a_completed_overshoot_is_censored_but_still_replayed(self) -> None:
        row = self.measure(child(fake_result(self.trial, bench.BUSHY), rss=101_000_000))
        self.assertEqual((row["status"], row["solver_status"]), ("resource_limit", "optimal"))
        self.assertEqual(row["opt_cost"], "3")
        self.assertEqual(row["max_rss_bytes"], 101_000_000)
        self.assertTrue(row["rss_target_overrun"])

    def test_invalid_cost_is_persistable_error(self) -> None:
        payload = fake_result(self.trial, bench.BUSHY)
        payload["results"][0]["value"] = "4"
        row = self.measure(child(payload))
        self.assertEqual(row["status"], "invalid_result")
        self.assertIsNone(row["opt_cost"])
        self.assertIn("exact replay", row["error"])

    def test_dpccp_uses_required_value_and_normalization_without_root_field(self) -> None:
        output = fake_result(self.trial, bench.DPCCP)
        result = output["results"][0]
        del result["root_cardinality"], result["stats"]
        result.update(connected_support_count=7, dp_states_retained=7, legal_pairs_generated=6)
        row = bench.measurement(self.trial, bench.DPCCP, child(output), self.replay, None)
        self.assertEqual((row["status"], row["opt_cost"], row["probes"]), ("optimal", "3", None))
        for field in ("value", "plan_valid", "normalized_value"):
            with self.subTest(field=field):
                removed = result.pop(field)
                try:
                    invalid = bench.measurement(self.trial, bench.DPCCP, child(output), self.replay, None)
                    self.assertEqual(invalid["status"], "invalid_result")
                finally:
                    result[field] = removed

    def test_dpccp_early_csg_timeout_has_partial_support_count_and_no_witness(self) -> None:
        output = fake_result(self.trial, bench.DPCCP, solved=False)
        result = output["results"][0]
        del result["root_cardinality"], result["stats"]
        result.update(plan=None, value=None, normalized_value=None, plan_valid=False,
                      plan_internal_nodes=None, connected_support_count=2, dp_states_retained=3,
                      legal_pairs_generated=0, csg_recursive_calls=1, cmp_recursive_calls=0)
        row = bench.measurement(self.trial, bench.DPCCP, child(output), self.replay, None)
        self.assertEqual((row["status"], row["opt_cost"], row["witness_cost"]), ("timeout", None, None))
        self.assertEqual(row["optimizer_wall_ns"], 123)
        self.assertIsNone(row["complete_algorithm_ns"])

    def test_bf_success_checks_root_and_timeout_does_not_invent_probes(self) -> None:
        for solved in (True, False):
            with self.subTest(solved=solved):
                output = fake_result(self.trial, bench.BF, solved)
                result = output["results"][0]
                result.update(support_schedule="cost-desc-size", connected_supports_settled=4,
                              stats={"supports_settled": 4})
                if not solved:
                    result.update(plan=None, value=None, normalized_value=None, root_cardinality=None,
                                  plan_valid=False, plan_internal_nodes=None)
                row = bench.measurement(self.trial, bench.BF, child(output), self.replay, None)
                self.assertEqual((row["status"], row["opt_cost"], row["probes"]),
                                 ("optimal", "3", None) if solved else ("timeout", None, None))
                if solved:
                    result["root_cardinality"] = "1"
                    invalid = bench.measurement(self.trial, bench.BF, child(output), self.replay, None)
                    self.assertEqual(invalid["status"], "invalid_result")

    def test_bf_singleton_root_toll_is_zero_despite_null_root_field(self) -> None:
        case = {"name": "single", "n": 1, "m": 0, "edges": [], "cards": {"1": "17/4"}}
        trial = bench.Trial("cyclic", "fixture", case, (bench.BF,), 0)
        output = fake_result(trial, bench.BF)
        output["results"][0].update(plan=0, value="0", normalized_value="0", root_cardinality=None,
                                    plan_internal_nodes=0, stats={"supports_settled": 1})
        row = bench.measurement(trial, bench.BF, child(output), bench.Replay(case), None)
        self.assertEqual((row["status"], row["opt_cost"]), ("optimal", "0"))

    def test_pair_metrics_include_zero_probe_ties_without_ratios(self) -> None:
        metrics = bench.pair_metrics([(10, 4), (0, 0), (7, 8)])
        self.assertEqual((metrics["right_wins"], metrics["ties"], metrics["right_losses"]), (1, 1, 1))
        self.assertEqual((metrics["sum_left"], metrics["sum_right"], metrics["ratio_pairs"]), (17, 12, 2))


class LedgerTests(unittest.TestCase):
    def test_resume_after_limit_and_torn_tail_skips_the_recorded_attempt(self) -> None:
        trial = bench.Trial("wide", "fixture", triangle(), (bench.BUSHY, bench.SHAPE), 0)
        args = argparse.Namespace(overhead_ms=500, no_instrument=False)
        identities = {"candidate": ("/unused/fake-solver", "abc")}
        header = {"kind": "experiment", "schema_version": bench.LEDGER_VERSION}
        guarded = child(rss=bench.RSS_GUARD_BYTES, code=-signal.SIGKILL, stop="resource_limit")
        with tempfile.TemporaryFile() as ledger:
            bench.append_ledger(ledger, header)
            with patch.object(bench, "spawn_guarded", side_effect=[guarded, None]) as spawn:
                outcome = bench.execute_trials([trial], identities, args, 0, lambda _: 0, ledger, {})
                self.assertEqual(outcome, "invocation_deadline")
                self.assertEqual(spawn.call_count, 2)
            ledger.write(b'{"kind":"partial')
            recovered, index, valid_end = bench.read_ledger(ledger)
            self.assertEqual(recovered, header)
            self.assertEqual(index[trial.key(bench.BUSHY)]["status"], "resource_limit")
            self.assertNotIn("raw", index[trial.key(bench.BUSHY)])
            self.assertNotIn("argv", index[trial.key(bench.BUSHY)])
            ledger.truncate(valid_end)
            ledger.seek(0, os.SEEK_END)
            with patch.object(bench, "spawn_guarded", return_value=child(fake_result(trial, bench.SHAPE))) as spawn:
                outcome = bench.execute_trials([trial], identities, args, 0, lambda _: 0, ledger, index)
                self.assertEqual(outcome, "complete")
                spawn.assert_called_once()
                self.assertIn("--shape-bound", spawn.call_args.args[0])
                self.assertEqual(spawn.call_args.args[0][5:7], ["--timeout-ms", "500"])
            _, rows, _ = bench.read_ledger(ledger)
            self.assertEqual(set(rows), {trial.key(bench.BUSHY), trial.key(bench.SHAPE)})
            report = bench.summarize([trial], rows)["groups"][0]
            self.assertEqual(report["pairs"][0]["matches"], {"right_only_solved": 1})
            self.assertEqual(report["variants"]["shape"]["solved_algorithm_ns"]["sum"], 82)


class ProcessGuardTests(unittest.TestCase):
    def test_harmless_process_roundtrip_and_per_pid_wait4(self) -> None:
        if not Path("/bin/cat").is_file():
            self.skipTest("host has no /bin/cat")
        rss, _ = bench.rss_reader()
        canary = b"harmless subprocess input"
        cap_ns = 2 * bench.NS_PER_SECOND
        result = bench.spawn_guarded(["/bin/cat"], canary, cap_ns, time.monotonic_ns() + 2 * cap_ns, rss)
        assert result is not None
        self.assertEqual((result.exit_code, result.stop_reason, result.stdout), (0, None, canary))
        self.assertGreater(result.max_rss_bytes, 0)

    def test_deadline_prevents_spawn_with_less_than_full_cap(self) -> None:
        with patch.object(bench.os, "posix_spawn") as spawn:
            self.assertIsNone(bench.spawn_guarded(["/bin/cat"], b"", 1, 0, lambda _: 0))
            spawn.assert_not_called()

    def test_live_rss_at_guard_kills_and_reaps(self) -> None:
        pid = 1234
        with (
            patch.object(bench, "exit_notifier", return_value=nullcontext(lambda _: None)),
            patch.object(bench, "kill_child") as kill,
            patch.object(bench.os, "wait4", side_effect=[(0, 0, None), (pid, 9, None)]) as wait,
        ):
            outcome = bench.wait_guarded(pid, 10**30, lambda _: bench.RSS_GUARD_BYTES, lambda: False)
            kill.assert_called_once_with(pid)
            self.assertEqual(wait.call_args_list, [call(pid, os.WNOHANG), call(pid, 0)])
            self.assertEqual(outcome[2:], ("resource_limit", bench.RSS_GUARD_BYTES))

    def test_expired_child_is_killed_and_reaped_as_external_deadline(self) -> None:
        pid = 1234
        with (
            patch.object(bench, "exit_notifier", return_value=nullcontext(lambda _: None)),
            patch.object(bench, "kill_child") as kill,
            patch.object(bench.os, "wait4", side_effect=[(0, 0, None), (pid, 9, None)]) as wait,
        ):
            outcome = bench.wait_guarded(pid, 0, lambda _: 0, lambda: False)
            kill.assert_called_once_with(pid)
            self.assertEqual(wait.call_args_list, [call(pid, os.WNOHANG), call(pid, 0)])
            self.assertEqual(outcome[2:], ("external_deadline", 0))

    def test_deferred_interrupt_is_observed_before_restoring_handler(self) -> None:
        previous = signal.getsignal(signal.SIGINT)
        with bench.defer_interrupt() as interrupted:
            signal.raise_signal(signal.SIGINT)
            self.assertTrue(interrupted())
        self.assertEqual(signal.getsignal(signal.SIGINT), previous)

    def test_keyboard_interrupt_reaps_even_if_sampler_raises(self) -> None:
        pid = 1234
        with (
            patch.object(bench, "exit_notifier", return_value=nullcontext(lambda _: None)),
            patch.object(bench, "kill_child") as kill,
            patch.object(bench.os, "wait4", side_effect=[(0, 0, None), (pid, 9, None)]) as wait,
        ):
            with self.assertRaises(KeyboardInterrupt):
                bench.wait_guarded(pid, 10**30, Mock(side_effect=KeyboardInterrupt), lambda: False)
            kill.assert_called_once_with(pid)
            self.assertEqual(wait.call_args_list, [call(pid, os.WNOHANG), call(pid, 0)])


if __name__ == "__main__":
    unittest.main()
