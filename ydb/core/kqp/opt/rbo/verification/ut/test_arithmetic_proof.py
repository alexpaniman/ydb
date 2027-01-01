"""A larger model may discharge a comparison. Only the exact model can refute it."""

from types import SimpleNamespace
import unittest

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import relation, smt, verify
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.arithmetic_proof import Abstraction, ArithmeticProof
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.database import Database
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.evaluation import Evaluation
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import Column, Table
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.scalar import Encoder, Value
from .test_integral_average import SOLVER


@unittest.skipUnless(SOLVER, "requires Z3")
class ArithmeticProofTest(unittest.TestCase):
    @staticmethod
    def _problem(change):
        script = smt.Script()
        scalar = Encoder(script)
        col = Column("x", "Int64", False)
        catalog = SimpleNamespace(tables=tuple(Table(name, (col,), ()) for name in ("a", "b")))
        db = Database(catalog, 1, script)
        a, b = (db.relations[name].rows[0] for name in ("a", "b"))
        x, y = (row.values["x"].value for row in (a, b))
        present = smt.and_(a.present, b.present, smt.eq(x, y))

        def side(value):
            row = relation.Row(present, {"x": Value("Int64", smt.FALSE, value)})
            result = relation.Relation((col,), (row,))
            return relation.RelationFamily((relation.Outcome(smt.TRUE, result, smt.FALSE),))

        before = side(smt.div(smt.mul(x, smt.int_value(3)), 5))
        product = smt.mul(y, smt.int_value(3))
        if change == "different_operator":
            after = side(smt.mod(product, 5))
        elif change == "different_divisor":
            after = side(smt.div(product, 7))
        elif change == "commuted":
            after = side(smt.div(smt.mul(smt.int_value(3), y), 5))
        else:
            after = side(smt.div(product, 5))
        return Evaluation(db, scalar).finish(relation.family_mismatch(before, after, scalar), 1)

    def test_operator_and_operand_identity_and_exact_fallback(self):
        for change in ("congruent", "commuted", "different_operator", "different_divisor"):
            with self.subTest(change=change):
                problem = self._problem(change)
                proof, = problem.sufficient_proofs
                branch, = proof.checks
                self.assertEqual(branch.name, "shared_arithmetic_calls")
                response, = verify.query_diagnostic_obligations(problem, [branch], SOLVER, 5000)
                self.assertEqual(response.status, "unsat" if change == "congruent" else "sat")
                # Commutation can fail with arbitrary functions but always
                # holds for multiplication. Changing div to mod really can
                # disagree on the same pair of arguments.
                result = verify.solve(problem, SOLVER, 1, 5000)
                if change in ("commuted", "congruent"):
                    self.assertEqual(result.status, "VERIFIED_BOUNDED")
                else:
                    self.assertEqual(result.status, "COUNTEREXAMPLE")
                    x, y = (result.witness[name][0]["x"] for name in ("a", "b"))
                    self.assertEqual(x, y)
                    rhs = y * 3 % 5 if change == "different_operator" else y * 3 // 7
                    self.assertNotEqual(x * 3 // 5, rhs)

    def test_declines_binders_and_leaves_linear_terms_alone(self):
        script = smt.Script()
        x = script.fresh_constant("x", smt.INT)
        linear = smt.eq(smt.add(x, smt.ONE), smt.ZERO)
        quantified = smt.exists((x,), smt.eq(smt.div(x, 2), smt.ONE))
        proof = ArithmeticProof()
        for term in (linear, quantified):
            self.assertIsNone(proof.abstract_mismatch(script, term, Abstraction.NONLINEAR))
