"""Exercise the standalone entry point with source or a built executable."""

import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from native_adapter.lower import lower
from .test_adapter import Fixture, SOLVER


class StandaloneTest(unittest.TestCase):
    def run_verifier(self, work, *args):
        env = os.environ.copy()
        binary = env.get("RBO_VERIFY_BINARY")
        if binary:
            command = [Path(binary).resolve()]
            env.pop("PYTHONPATH", None)
        else:
            source = Path(__file__).resolve().parents[2]
            command = [sys.executable, source / "bin"]
            env["PYTHONPATH"] = str(source)
        return subprocess.run([*command, *args], env=env, cwd=work, text=True, capture_output=True, timeout=30)

    def test_method_reference_needs_no_solver_or_capture(self):
        with tempfile.TemporaryDirectory() as work:
            result = self.run_verifier(work, "--explain", "logical_keyed_scalar_congruence")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("rbo_verifier/keyed_scalar.py", result.stdout)
            self.assertIn("multiple matches", result.stdout)

    def test_native_options_are_explicit(self):
        with tempfile.TemporaryDirectory() as work:
            for args, option in (([], "--bundle"), (["--native"], "--row-bounds"),
                                 (["--native-endpoint"], "--capture"),
                                 (["--native-condition"], "verify-moment-inputs"),
                                 (["--native-condition", "verify-avg-inputs"], "--source-utf8-csv")):
                with self.subTest(args=args):
                    result = self.run_verifier(work, *args, "--help")
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertIn(option, result.stdout)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_removed_filter_has_a_witness_in_both_input_formats(self):
        fixture = Fixture()
        with tempfile.TemporaryDirectory() as work:
            a, b = (Path(work) / name for name in ("before.json", "after.json"))
            for native in (False, True):
                with self.subTest(native=native):
                    for path, plan in ((a, fixture.raw), (b, fixture.drop_filter())):
                        path.write_text(json.dumps(plan if native else lower(plan)))
                    args = (["--native", a, b, "--observation", a] if native else
                            [a, b, "--diagnostic-transformation-pair", "--diagnostic-observation-snapshot", a])
                    result = self.run_verifier(work, *args, "--rows", "2", "--solver", Path(SOLVER).resolve())
                    self.assertEqual(result.returncode, 1, result.stderr)
                    verdict = json.loads(result.stdout)
                    self.assertEqual(verdict["status"], "COUNTEREXAMPLE")
                    self.assertIn("witness", verdict)
                    if native:
                        self.assertEqual(verdict["native_structure_sha256"]["before"],
                                         hashlib.sha256(a.read_bytes()).hexdigest())
