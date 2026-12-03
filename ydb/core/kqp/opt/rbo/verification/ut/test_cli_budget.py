import io
import json
import signal
import tempfile
import time
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import cli


@unittest.skipUnless(hasattr(signal, "setitimer"), "requires POSIX timers")
class ConstructionDeadlineTest(unittest.TestCase):
    def test_sparse_scalar_probe_only_transfers_a_decoded_counterexample(self):
        from .test_subplans import _scan_scalar_snapshot

        raw = _scan_scalar_snapshot()
        raw["schema"]["tables"] += [
            {**raw["schema"]["tables"][0], "name": name} for name in ("B", "C")
        ]
        snapshot = cli.parse_snapshot(raw)
        digest = {"before": "left", "after": "right", "observation": "anchor"}
        common = {"native_structure_sha256": digest, "task_bound": 2}
        requested = ["before", "after", "--observation", "anchor", "--diagnostic-transformation-pair",
                     "--table-rows", "B=0", "--solver", "z3", "--search-scalar-witness"]

        def loaded(path):
            return snapshot, str(path)

        for outcome in ("COUNTEREXAMPLE", "VERIFIED_BOUNDED", "UNKNOWN"):
            calls = []

            def check(settings, *args):
                calls.append((settings.rows, settings.table_rows))
                if len(settings.table_rows) == 1:
                    return 2, {**common, "row_bound": settings.rows, "status": "UNSUPPORTED", "table_row_bounds": {"B": 0}}
                result = {**common, "row_bound": 2, "status": outcome, "table_row_bounds": {"A": 2, "B": 0, "C": 1}}
                if outcome == "COUNTEREXAMPLE":
                    result["witness"] = {"A": [{"x": 1}, {"x": 2}], "B": [], "C": [{}]}
                return 0, result

            with self.subTest(outcome=outcome), mock.patch.object(cli, "_check", side_effect=check), redirect_stdout(io.StringIO()) as out:
                code = cli.main([*requested, "--row-bounds", "0", "2", "1000"], native_loader=loaded)
                zero, two, large = json.loads(out.getvalue())["results"]
                self.assertEqual(calls[-1], (2, ["A=2", "B=0", "C=1"]))
                self.assertEqual(len(calls), 4)
                self.assertEqual((code, zero["status"]), (2, "UNSUPPORTED"))
                for row in (two, large):
                    self.assertEqual(row["table_row_bounds"], {"B": 0})
                    if outcome == "COUNTEREXAMPLE":
                        self.assertEqual((row["status"], row["witness_row_bound"]), (outcome, 2))
                        self.assertEqual(row["witness_table_row_bounds"], {"A": 2, "B": 0, "C": 1})
                    else:
                        self.assertEqual(row["status"], "UNSUPPORTED")
                        self.assertNotIn("witness_table_row_bounds", row)

    def test_timeout_during_loading_building_or_rendering_is_unknown(self):
        def slow(*args, **kwargs):
            time.sleep(0.25)
            return mock.sentinel.unfinished

        for phase in ("load", "build", "render"):
            with self.subTest(phase=phase), tempfile.TemporaryDirectory() as directory:
                artifact = Path(directory) / "formula.smt2"
                artifact.write_text("previous artifact")
                problem = SimpleNamespace(observation_kind=None, formula=mock.Mock(return_value="formula"))
                if phase == "render":
                    problem.formula.side_effect = slow
                output = io.StringIO()
                previous = signal.getsignal(signal.SIGALRM)
                with (
                    mock.patch.object(cli, "load_snapshot", side_effect=slow if phase == "load" else None),
                    mock.patch.object(cli, "build_problem", return_value=problem,
                                      side_effect=slow if phase == "build" else None),
                    mock.patch.object(cli, "solve") as solve,
                    redirect_stdout(output),
                ):
                    code = cli.main(["before", "after", "--solver", "solver", "--emit-smt", str(artifact),
                                     "--construction-timeout-ms", "20"])
                self.assertEqual(code, 2)
                verdict = json.loads(output.getvalue())
                self.assertEqual(verdict["status"], "UNKNOWN")
                self.assertEqual(verdict["phase"], "construction")
                self.assertEqual((verdict["row_bound"], verdict["task_bound"]), (2, 2))
                self.assertEqual(verdict["construction_timeout_ms"], 20)
                solve.assert_not_called()
                self.assertEqual(artifact.read_text(), "previous artifact")
                self.assertEqual(signal.getsignal(signal.SIGALRM), previous)
                self.assertEqual(signal.getitimer(signal.ITIMER_REAL), (0, 0))

    def test_construction_timer_is_removed_before_solving(self):
        previous = signal.getsignal(signal.SIGALRM)

        def solve(*args):
            self.assertEqual(signal.getitimer(signal.ITIMER_REAL), (0, 0))
            self.assertEqual(signal.getsignal(signal.SIGALRM), previous)
            return SimpleNamespace(status="VERIFIED_BOUNDED", to_json=lambda: {"status": "VERIFIED_BOUNDED"})

        with (
            mock.patch.object(cli, "load_snapshot"),
            mock.patch.object(cli, "build_problem", return_value=SimpleNamespace(observation_kind=None, proof_method=None)),
            mock.patch.object(cli, "solve", side_effect=solve),
            redirect_stdout(io.StringIO()) as output,
        ):
            self.assertEqual(cli.main(["before", "after", "--solver", "solver",
                                       "--construction-timeout-ms", "500"]), 0)
        self.assertEqual(json.loads(output.getvalue())["status"], "VERIFIED_BOUNDED")

    def test_existing_timer_is_not_replaced(self):
        with (
            mock.patch.object(signal, "getitimer", return_value=(1, 0)),
            mock.patch.object(signal, "setitimer") as timer,
            mock.patch.object(signal, "signal") as handler,
            redirect_stderr(io.StringIO()) as output,
        ):
            self.assertEqual(cli.main(["before", "after", "--solver", "solver",
                                       "--construction-timeout-ms", "20"]), 2)
        self.assertEqual(json.loads(output.getvalue())["status"], "INVALID_ARGUMENT")
        timer.assert_not_called()
        handler.assert_not_called()

    def test_exception_restores_the_original_signal_handler(self):
        previous = signal.getsignal(signal.SIGALRM)
        with self.assertRaisesRegex(RuntimeError, "construction failed"):
            with cli._construction_deadline(500):
                raise RuntimeError("construction failed")
        self.assertEqual(signal.getsignal(signal.SIGALRM), previous)
        self.assertEqual(signal.getitimer(signal.ITIMER_REAL), (0, 0))

    def test_bundle_timeout_preserves_comparison_scope(self):
        with (
            mock.patch.object(cli, "load_bundle"),
            mock.patch.object(cli, "build_bundle_problem", side_effect=cli._ConstructionTimeout("expired")),
            mock.patch.object(cli, "solve") as solve,
            redirect_stdout(io.StringIO()) as output,
        ):
            self.assertEqual(cli.main(["--bundle", "bundle", "--solver", "solver",
                                       "--construction-timeout-ms", "20"]), 2)
        verdict = json.loads(output.getvalue())
        self.assertEqual(verdict["status"], "UNKNOWN")
        self.assertEqual(verdict["comparison_scope"], "BUFFERED_RESULT_BUNDLE")
        solve.assert_not_called()

    def test_invalid_budget_is_rejected(self):
        for value in ("0", "-1"):
            with redirect_stderr(io.StringIO()) as output:
                self.assertEqual(cli.main(["before", "after", "--solver", "solver",
                                           "--construction-timeout-ms", value]), 2)
            self.assertEqual(json.loads(output.getvalue())["status"], "INVALID_ARGUMENT")


if __name__ == "__main__":
    unittest.main()
