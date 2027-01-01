"""An equality of abstract languages is a diagnostic only."""

from collections import Counter
import os
from pathlib import Path
import unittest

from offline.mutation_checks import Trial
from offline.mutation_inputs import Mutation
from offline.mutations import _Audit
from offline.outcome_checks import abstract_outcome_check
from rbo_verifier.ir import (
    Aggregate, AggregateTrait, AverageStateType, BINARY64_SEMANTIC_MODE,
    Column, Plan, Scan, ScanColumn, Snapshot, Sort, SortOrder, Table,
)
from rbo_verifier.verify import build_transformation_pair_problem

SOLVER = os.environ.get("RBO_Z3")


def _sorted(ascending):
    table = Table("data", (Column("k", "Int32", False), Column("v", "Double", False)), ())
    scan = Scan("s", table.name, (ScanColumn("k", "k"), ScanColumn("v", "v")), None, None)
    order = Sort("o", scan.id, (SortOrder("k", ascending, False),), None, "undefined")
    return Snapshot((table,), Plan((scan, order), order.id, ("k", "v"), ()), semantic_mode=BINARY64_SEMANTIC_MODE)


def _trial(before, after):
    return Trial(before, Mutation("control", before.plan.root, "test", after), before, Path(SOLVER), 5000)


@unittest.skipUnless(SOLVER, "requires Z3")
class OutcomeCheckTest(unittest.TestCase):
    def test_tied_payloads_can_match_without_agreeing_for_every_pair(self):
        seed = _sorted(True)
        case = {"id": "sort", "sha256": "test", "inputs": {
            name: {"sha256": "test"} for name in ("after", "observation")
        }}
        row = _Audit(10**18, None).check(case, _trial(seed, seed), 2, Counter())
        self.assertEqual(row["outcome"], "INCONCLUSIVE")
        self.assertEqual(row["verdict"]["proof_obligation"], "outcome_language_equality")
        self.assertEqual(row["explicit"]["status"], "UNKNOWN")
        self.assertEqual(row["abstract_outcome_check"]["status"], "ABSTRACT_OUTCOMES_EQUAL")

    def test_match_compares_payload_order_and_checks_nonemptiness(self):
        seed = _sorted(True)
        for size in (2, 5, 12):
            with self.subTest(rows=size):
                same = abstract_outcome_check(_trial(seed, seed), size)
                self.assertEqual(same["status"], "ABSTRACT_OUTCOMES_EQUAL")
                if size > 2:
                    self.assertIn("candidate_schedule_disabled", same["checks"])
                # A failed matching is never a counterexample.
                changed = abstract_outcome_check(_trial(seed, _sorted(False)), size)
                self.assertEqual(changed["status"], "INCONCLUSIVE")
                self.assertEqual(changed["reason"], "sat")

    def test_integral_rounding_guard_blocks_even_identical_outcomes(self):
        table = Table("T", (Column("v", "Int64", False),), ())
        scan = Scan("s", "T", (ScanColumn("v", "v"),), None, None)
        state = AverageStateType("Double", "Uint64", False, "integral_double_v1", "Int64", 2)
        trait = AggregateTrait("v", "avg", "avg", "Double", True, False, False, state)
        group = Aggregate("mean", scan.id, (), (trait,), "undefined", False)
        seed = Snapshot((table,), Plan((scan, group), group.id, ("avg",), ()), semantic_mode=BINARY64_SEMANTIC_MODE)
        trial = _trial(seed, seed)
        self.assertEqual(abstract_outcome_check(trial, 2)["status"], "ABSTRACT_OUTCOMES_EQUAL")
        self.assertEqual(abstract_outcome_check(trial, 3)["status"], "EXCLUSION_REACHABLE")

    def test_cannot_observe_a_reduced_transformation(self):
        seed = _sorted(True)
        with self.assertRaisesRegex(ValueError, "requires explicit rows"):
            build_transformation_pair_problem(seed, seed, 2, observation_snapshot=seed, comparison_observer=self.fail)
