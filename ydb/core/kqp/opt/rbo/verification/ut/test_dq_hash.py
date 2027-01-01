"""What a task-dependent SAT assignment says about the two-output DQ shuffle."""

import unittest
from dataclasses import replace
from unittest.mock import patch

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import dq_hash, floating, ir, smt, verify
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.errors import SolverError

from .test_join import SOLVER
from .test_physical_congruence import decimal_join


SHUFFLES = ("hash_shuffle", "hash_shuffle")
LOW, HIGH = "Decimal(10,0)", "Decimal(12,1)"


def _problem(types=(LOW, HIGH), kind="left_semi"):
    pair = decimal_join(kind, types, SHUFFLES, nullable=False)
    return verify.build_problem(*pair, 1, 4000, use_physical_congruence=False)


def _floating_pair():
    def predicate_join(snapshot):
        # The adapter compares the promoted values as a scalar ON condition.
        # Neither the projections nor the exchange has converted the payloads.
        left, right, join = snapshot.plan.nodes
        columns = tuple(ir.Expr("column", column=c) for c in ("L.k", "R.k"))
        predicate = ir.Expr("eq", columns, null_safe=True)
        join = replace(join, keys=(), predicate=predicate)
        return replace(snapshot, plan=replace(snapshot.plan, nodes=(left, right, join)),
                       semantic_mode=ir.BINARY64_SEMANTIC_MODE)

    pair = decimal_join("inner", ("Float", "Double"), SHUFFLES, nullable=False)
    return verify.build_problem(*map(predicate_join, pair), 1, 4000, use_physical_congruence=False)


class HashV2Test(unittest.TestCase):
    def test_native_decimal_routing_vectors(self):
        # Recorded through the actual two-channel output consumer in
        # routing_ut/decimal_shuffle_ut.cpp, including a deliberate collision.
        for code, task in ((1, 0), (10, 1), (3, 0), (30, 0), (-1, 0), (-10, 1),
                           (9999999999, 1), (99999999990, 0)):
            self.assertEqual(dq_hash.task(("Decimal",), (code,)), bool(task))

    def test_stored_numeric_encodings_and_vector_order(self):
        self.assertTrue(dq_hash.task(("integer", "integer"), (1, 2)))
        self.assertFalse(dq_hash.task(("integer", "integer"), (2, 1)))
        for slot in ("Bool", "Date", "Datetime64", "Timestamp", "Interval64", "integer"):
            self.assertEqual(dq_hash.task((slot,), (None,)), dq_hash.task((slot,), (0,)))
            self.assertTrue(dq_hash.task((slot,), (1,)))
        self.assertEqual(dq_hash.task(("integer",), (-1,)), dq_hash.task(("integer",), (2**64 - 1,)))
        for slot, width in (("Float", 32), ("Double", 64)):
            self.assertEqual(dq_hash.task((slot,), (0,)), dq_hash.task((slot,), (1 << (width - 1),)))
            for nan in (2**width - 1, 2**(width - 1) - 2):
                self.assertEqual(dq_hash.task((slot,), (nan,)), dq_hash.task(("integer",), (-1,)))
        with self.assertRaises(ValueError):
            dq_hash.task(("String/Utf8",), (1,))

    def test_no_equations_for_unreviewed_slots_or_incomplete_tuples(self):
        script = smt.Script()
        function = script.fresh_function("task", (smt.BOOL, smt.INT) * 2, smt.BOOL)
        for slots in (("integer", "String/Utf8"), ("integer", "Decimal")):
            facts = dq_hash.replay_facts(((slots, function),), (("Int64", 1), ("String", 0)))
            self.assertEqual(facts, smt.TRUE)


@unittest.skipUnless(SOLVER, "requires Z3")
class RoutingReplayTest(unittest.TestCase):
    def test_distinguish_split_collision_and_identical_code(self):
        for number, routing in ((1, "dq_hash_v2_two_tasks"), (-1, "dq_hash_v2_two_tasks"),
                                (9999999999, "dq_hash_v2_two_tasks"), (3, "symbolic_tasks"), (0, None)):
            tables = {"L": [{"k": number}], "R": [{"k": number * 10}]}
            result = verify.replay_input(_problem(), SOLVER, tables)
            with self.subTest(number=number):
                self.assertEqual(result.status, "COUNTEREXAMPLE" if routing else "WITNESS_NOT_REPRODUCED")
                self.assertEqual(result.to_json().get("witness_routing"), routing)
                if routing:
                    self.assertEqual(result.witness, tables)

    def test_search_replaces_artificial_split_with_true_hash_witness(self):
        result = verify.solve(_problem(), SOLVER)
        self.assertEqual(result.witness_routing, "dq_hash_v2_two_tasks")
        left, right = (result.witness[t][0]["k"] for t in ("L", "R"))
        self.assertEqual(left * 10, right)
        self.assertNotEqual(dq_hash.task(("Decimal",), (left,)), dq_hash.task(("Decimal",), (right,)))

    def test_same_scale_nan_difference_survives_all_task_assignments(self):
        result = verify.solve(_problem((LOW, "Decimal(12,0)"), "full"), SOLVER)
        self.assertEqual(result.witness_routing, "routing_independent")

    def test_equivalence_checked_without_concrete_hash_assumptions(self):
        with patch.object(dq_hash, "replay_facts", side_effect=AssertionError):
            result = verify.solve(_problem((LOW, "Decimal(12,0)")), SOLVER)
        self.assertEqual(result.status, "VERIFIED_BOUNDED")
        self.assertNotIn("witness_routing", result.to_json())

    def test_failed_or_inconsistent_grounding_cannot_improve_symbolic_evidence(self):
        for options in ({"return_value": smt.FALSE}, {"side_effect": SolverError("optional replay failed")}):
            with patch.object(dq_hash, "replay_facts", **options):
                result = verify.solve(_problem(), SOLVER)
                self.assertEqual(result.witness_routing, "symbolic_tasks")

    def test_mixed_float_shuffle_still_requires_disjoint_outcomes(self):
        for n in (1, 2, -0.0):
            left, right = (floating.exact_bits(n, t).atom for t in ("Float", "Double"))
            tables = {"L": [{"k": {"bits": f"{left:08x}"}}], "R": [{"k": {"bits": f"{right:016x}"}}]}
            result = verify.replay_input(_floating_pair(), SOLVER, tables)
            with self.subTest(n=n):
                if n == 1:
                    self.assertEqual(result.status, "COUNTEREXAMPLE")
                    self.assertEqual(result.witness_method, "disjoint_outcomes")
                    self.assertEqual(result.witness_routing, "dq_hash_v2_two_tasks")
                    self.assertEqual(result.witness, tables)
                else:
                    self.assertEqual(result.status, "UNKNOWN")
                    self.assertIn("symbolic task routing", result.reason)
                    self.assertIsNone(result.witness)
