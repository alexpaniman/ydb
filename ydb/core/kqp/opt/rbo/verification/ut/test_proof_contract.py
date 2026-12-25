"""The evidence in a verdict belongs to one comparison and input domain."""

import unittest
from dataclasses import replace
from unittest.mock import patch

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import bundle, verify
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import (
    FunctionalDependency, KeyRowBound, TableRowBounds, at_most_rows,
)
from ydb.core.kqp.opt.rbo.verification.ut.test_analysis import _snapshot
from .test_join import SOLVER


class ProofDomainTest(unittest.TestCase):
    def test_a_proof_for_an_empty_table_cannot_be_reported_for_two_rows(self):
        before, after = _snapshot(), _snapshot(staged=True)
        scan, keep = after.plan.nodes
        discard = replace(keep, predicate=replace(keep.predicate, value=False))
        after = replace(after, plan=replace(after.plan, nodes=(scan, discard)))
        # These plans agree only when A is empty. The two forms of the
        # restriction exercise both the uniform bound and the table cap.
        for bound in (0, TableRowBounds(2, {"A": 0})):
            for problem in (verify.build_problem(before, after, bound),
                            bundle.build_bundle_problem(((before, after),), bound)):
                with patch.object(verify, "query_solver", side_effect=AssertionError("solver reached")):
                    with self.assertRaisesRegex(verify.VerificationError, "differ from the constructed problem"):
                        verify.solve(problem, "unused", 2)
        if SOLVER:
            for bound, status in ((0, "VERIFIED_BOUNDED"), (TableRowBounds(2, {"A": 0}), "VERIFIED_BOUNDED"),
                                  (2, "COUNTEREXAMPLE")):
                result = verify.solve(verify.build_problem(before, after, bound), SOLVER, timeout_ms=5000)
                self.assertEqual((result.row_bound, result.status), (bound, status))

    def test_a_structural_proof_keeps_the_full_input_contract(self):
        initial = _snapshot()
        bound = TableRowBounds(10**18, {}, integer_ranges={("A", "k"): (0, 7)})
        problem = verify.build_transformation_pair_problem(initial, initial, bound, observation_snapshot=initial)
        self.assertIsNotNone(problem.proof_method)
        self.assertEqual(verify.solve(problem, "unused").row_bound, bound)
        for other in (10**18, replace(bound, integer_ranges={}), replace(bound, default=2)):
            with self.assertRaises(verify.VerificationError):
                verify.solve(problem, "unused", other)

    def test_reducing_a_witness_search_preserves_all_other_restrictions(self):
        names = ["k"]
        keys = [KeyRowBound("A", names, 2)]
        deps = [FunctionalDependency("A", names, "x")]
        bound = TableRowBounds(12, {"A": 1, "B": 6}, {("A", "k"): (0, 7)}, deps,
                               {("B", "text"): 42}, keys, {("B", "money"): 100})
        names.clear()
        deps.clear()
        keys.clear()
        reduced = at_most_rows(bound, 3)
        self.assertEqual(reduced, replace(bound, default=3))
        self.assertEqual(reduced.caps, {"A": 1, "B": 3})
        self.assertEqual(reduced.key_row_bounds, (KeyRowBound("A", ("k",), 2),))
        self.assertEqual(reduced.dependencies, (FunctionalDependency("A", ("k",), "x"),))
        self.assertEqual(at_most_rows(reduced, 6), reduced)
        self.assertEqual(at_most_rows(1, 2), 1)

    def test_invalid_bounds_fail_even_for_identical_plans(self):
        plan = _snapshot()
        for bound in (True, False, -1, 1.0, None):
            with self.subTest(bound=bound), self.assertRaisesRegex(verify.VerificationError, "nonnegative integer"):
                verify.build_transformation_pair_problem(plan, plan, bound, observation_snapshot=plan)
