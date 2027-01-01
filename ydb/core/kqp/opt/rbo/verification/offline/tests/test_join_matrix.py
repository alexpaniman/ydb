"""The typed join campaign counts only independently replayed differences."""

from dataclasses import replace
import os
from pathlib import Path
import tempfile
import unittest

from offline.corpus import OfflineError, atomic_json
from rbo_verifier.ir import Column, Expr, Join, JoinKey, Plan, Scan, ScanColumn, Snapshot, Table
from tools import capture_stage, join_matrix


SOLVER = os.environ.get("RBO_Z3")


def simple(safe):
    tables = tuple(Table(t, (Column("x", "Int64", True),), ()) for t in ("a", "b"))
    scans = tuple(Scan(t.name, t.name, (ScanColumn("x", t.name),), None, None) for t in tables)
    match = Join("j", "a", "b", "left", (JoinKey("a", "b", safe),), replace(join_matrix.FALSE, value=True))
    return Snapshot(tables, Plan((*scans, match), match.id, ("a", "b"), ()), unordered_result=True)


class JoinMatrixTest(unittest.TestCase):
    def test_companions_change_exactly_the_comparison(self):
        queries = {n: (peer, sql) for n, peer, sql in join_matrix.queries()}
        self.assertEqual(len(queries), 420)
        self.assertEqual(len(set(sql for peer, sql in queries.values())), len(queries))
        for name, (peer, sql) in queries.items():
            reverse, opposite = queries[peer]
            self.assertEqual(reverse, name)
            if "-safe-" in name:
                self.assertEqual(opposite, sql.replace(" IS NOT DISTINCT FROM ", " = "))
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work) / "inputs"
            join_matrix.generate(folder)
            self.assertEqual(capture_stage.identities(folder), join_matrix.expected_inputs())

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_changed_campaign_is_rejected_before_solving(self):
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)
            expected = join_matrix.expected_inputs()
            expected["query_sha256"].popitem()
            atomic_json(folder / "campaign.json", expected)
            with self.assertRaisesRegex(OfflineError, "schema or SQL"):
                join_matrix.run(folder, folder / "result.json", Path(SOLVER), 1, 2000)
            self.assertFalse((folder / "result.json").exists())

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_changed_nulls_and_missing_matches_use_fresh_explicit_replays(self):
        a, b = simple(False), simple(True)
        with self.assertRaisesRegex(OfflineError, "no mutable"):
            join_matrix.reject_matches(join_matrix.reject_matches(a))
        for left, other in ((a, b), (b, a)):
            for right in (other, join_matrix.reject_matches(left)):
                result = join_matrix.compare(left, right, a, SOLVER, 5000)
                self.assertTrue(join_matrix.confirmed(result))
                self.assertEqual(result["solver_row_bound"], 2)
                if right is other:
                    self.assertTrue(all(any(r["x"] is None for r in rows) for rows in result["witness"].values()))

    def test_an_existing_difference_cannot_hide_a_missed_mutation(self):
        changed = dict(status="COUNTEREXAMPLE", explicit="COUNTEREXAMPLE", replay="COUNTEREXAMPLE")
        for bad in (dict(changed, status="VERIFIED_BOUNDED"), dict(changed, explicit="UNKNOWN"),
                    dict(changed, replay="WITNESS_NOT_REPRODUCED")):
            case = dict(query="join", original=changed, changed_nulls=bad, rejected_matches=changed)
            result = join_matrix.summarize([case])
            self.assertEqual(result["counts"], {"rejected_matches": 1})
            self.assertEqual(result["original_counterexamples"], ["join"])
            self.assertEqual(result["incomplete_or_missed"], ["join"])
