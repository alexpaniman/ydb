"""Cross-check sufficient schedule proofs against the exact outcome languages."""

import os
import unittest
from dataclasses import replace
from itertools import permutations, product

try:
    import yatest.common as yatest_common
except ImportError:
    yatest_common = None

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import floating, ordinal_proof, relation, smt, verify
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import Column, Expr, SortOrder
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.scalar import Encoder, Value


SOLVER = (
    yatest_common.binary_path("contrib/tools/z3/z3")
    if yatest_common is not None
    else os.environ.get("RBO_Z3")
)


def _family(value, *, enabled=smt.TRUE, error=smt.FALSE, choices=()):
    row = relation.Row(smt.TRUE, {"x": Value("Int64", smt.FALSE, value)})
    result = relation.Relation((Column("x", "Int64", False),), (row,))
    return relation.RelationFamily((relation.Outcome(enabled, result, error, choices=choices),))


def _choices(script, allowed, *, candidate=smt.ZERO, flip=False, error_on_one=False, bound=2):
    key = script.fresh_constant("choice", smt.INT)
    enabled = smt.or_(*(smt.eq(key, smt.int_value(i)) for i in allowed))
    error = smt.eq(key, smt.ONE) if error_on_one else smt.FALSE
    value = smt.ite(smt.eq(key, smt.ZERO), smt.ONE, smt.ZERO) if flip else key
    choice = relation.BoundedChoice(key, bound, candidate)
    return _family(value, enabled=enabled, error=error, choices=(choice,))


def _problem(script, left, right, *, mode=None, excluded=False):
    mismatch = relation.family_mismatch(left, right, Encoder(script, semantic_mode=mode))
    guards = (relation.MismatchBranch("excluded", smt.TRUE),) if excluded else ()
    return verify._finish_problem(script, {}, mismatch, guards)


@unittest.skipUnless(SOLVER, "requires the pinned solver")
class ScheduleProofTest(unittest.TestCase):
    def compare_exact(self, problem, expected, *, proved):
        canonical = replace(problem, sufficient_proofs=(), preferred_branches=None)
        self.assertEqual(problem.formula(), canonical.formula())
        self.assertEqual(verify.query_solver(canonical, SOLVER, timeout_ms=5000).status, expected)
        result = verify.query_solver(problem, SOLVER, timeout_ms=5000)
        self.assertEqual(result.status, expected)
        self.assertEqual(result.phase == "all_schedules", proved)

    def test_all_binary_languages_including_empty_and_tied_results(self):
        for left, right in product(((), (0,), (1,), (0, 1)), repeat=2):
            with self.subTest(left=left, right=right):
                script = smt.Script()
                item = _problem(script, _choices(script, left), _choices(script, right))
                self.assertEqual([b.name for b in item.sufficient_proofs[0].checks],
                                 ["matched_schedules_differ", "candidate_schedule_disabled"])
                equal = left == right and bool(left)
                self.compare_exact(item, "unsat" if equal else "sat", proved=equal and 0 in left)

    def test_bad_pairing_or_out_of_range_candidate_cannot_disprove_equivalence(self):
        for flip, candidate in ((True, smt.ZERO), (False, smt.int_value(2))):
            script = smt.Script()
            left = _choices(script, (0, 1), candidate=candidate)
            right = _choices(script, (0, 1), flip=flip)
            self.compare_exact(_problem(script, left, right), "unsat", proved=False)

    def test_a_passing_candidate_does_not_hide_an_error_on_another_choice(self):
        script = smt.Script()
        item = _problem(script, _choices(script, (0, 1)), _choices(script, (0, 1), error_on_one=True))
        self.compare_exact(item, "sat", proved=False)

    def test_a_self_referencing_candidate_cannot_assume_away_an_empty_language(self):
        script = smt.Script()
        key = script.fresh_constant("choice", smt.INT)
        # Assuming key = key + 1 would prove feasibility vacuously.
        choice = relation.BoundedChoice(key, 2, smt.add(key, smt.ONE))
        empty = _family(key, enabled=smt.FALSE, choices=(choice,))
        self.compare_exact(_problem(script, empty, _choices(script, ())), "sat", proved=False)

    def test_deterministic_side_still_needs_an_execution_and_agreement_on_every_choice(self):
        for reverse, fixed_enabled, allowed in product((True, False), (True, False), ((0,), (0, 1), ())):
            script = smt.Script()
            pair = [_family(smt.ZERO, enabled=smt.bool_value(fixed_enabled)), _choices(script, allowed)]
            if reverse:
                pair.reverse()
            equal = fixed_enabled and allowed == (0,)
            self.compare_exact(_problem(script, *pair), "unsat" if equal else "sat", proved=equal)

    def test_range_mismatch_binary64_and_model_exclusions(self):
        script = smt.Script()
        different = _problem(script, _choices(script, (0, 1)), _choices(script, (0, 1, 2), bound=3))
        self.assertNotIn("matched_schedules_differ", [b.name for p in different.sufficient_proofs for b in p.checks])
        self.compare_exact(different, "sat", proved=False)
        script = smt.Script()
        binary = _problem(script, _choices(script, (0, 1)), _choices(script, (0, 1)),
                          mode=floating.SEMANTIC_MODE)
        self.assertFalse(binary.sufficient_proofs)
        self.assertIn("schedule_pair_0_0_differs", [b.name for b in binary.mismatch_branches])
        script = smt.Script()
        excluded = _problem(script, _choices(script, (0, 1)), _choices(script, (0, 1)), excluded=True)
        result = verify.query_solver(excluded, SOLVER, timeout_ms=5000)
        self.assertEqual((result.status, result.phase), ("unknown", "soundness"))

    def test_alignment_implies_sequence_equality_for_arbitrary_ordinals(self):
        script = smt.Script()
        scalar = Encoder(script)

        def sequence(name):
            def fresh(sort):
                return script.fresh_constant(name, sort)

            rows = tuple(relation.Row(
                fresh(smt.BOOL), {name: Value("Int64", fresh(smt.BOOL), fresh(smt.INT))},
            ) for _ in range(3))
            return relation.Relation((Column(name, "Int64", True),), rows, sequence=True,
                                     ordinals=tuple(fresh(smt.INT) for _ in rows))

        left, right = sequence("a"), sequence("b")
        aligned = ordinal_proof.aligned_sequences(left, right, scalar)
        exact = relation.sequence_equal(left, right, scalar)
        # No input assumptions, including no ordinal range or uniqueness.
        script.assert_obligation(smt.and_(aligned, smt.not_(exact)))
        result = verify.query_solver(verify.Problem(script, {}), SOLVER, timeout_ms=5000)
        self.assertEqual(result.status, "unsat")
        self.assertIsNone(ordinal_proof.aligned_sequences(left, replace(right, ordinals=None), scalar))

    def test_different_slot_layouts_can_still_prove_agreement_of_every_pair(self):
        script = smt.Script()
        rows = tuple(relation.Row(smt.TRUE, {"x": Value("Int64", smt.FALSE, smt.int_value(i))})
                     for i in range(3))
        pair = []
        for slots in (rows, tuple(reversed(rows))):
            source = relation.Relation((Column("x", "Int64", False),), slots)
            family = relation.RelationFamily((relation.Outcome(smt.TRUE, source, smt.FALSE),))
            pair.append(relation.sort_family(family, (SortOrder("x", True, False),), script,
                                             "by x", encoding="ordinals"))
        item = _problem(script, *pair)
        self.assertEqual([p.checks[0].name for p in item.sufficient_proofs],
                         ["matched_schedules_differ", "some_schedule_pair_differs"])
        self.compare_exact(replace(item, sufficient_proofs=item.sufficient_proofs[:1]), "unsat", proved=False)
        self.compare_exact(item, "unsat", proved=True)

    def test_sort_candidate_handles_ties_nulls_and_absent_slots(self):
        script = smt.Script()
        rows = tuple(relation.Row(
            smt.FALSE if i == 1 else script.fresh_constant("present", smt.BOOL),
            {"key": Value("Int64", script.fresh_constant("null", smt.BOOL), smt.int_value(i % 2)),
             "x": Value("Int64", smt.FALSE, smt.int_value(i))},
        ) for i in range(4))
        source = relation.Relation((Column("key", "Int64", True), Column("x", "Int64", False)), rows)
        family = relation.RelationFamily((relation.Outcome(smt.TRUE, source, smt.FALSE),))
        pair = [relation.sort_family(family, (SortOrder("key", False, True),), script, name,
                                     encoding="ordinals") for name in ("left", "right")]
        item = _problem(script, *pair)
        self.assertEqual(item.sufficient_proofs[0].checks[0].name, "matched_schedules_differ")
        result = verify.query_solver(item, SOLVER, timeout_ms=5000)
        self.assertEqual((result.status, result.phase), ("unsat", "all_schedules"))

    def test_limit_with_ties_against_independent_permutation_enumeration(self):
        def language(data, offset):
            # ORDER BY k ASC NULLS FIRST, with either order inside a tie.
            def key(row):
                return row[0] is not None, row[0]

            keys = sorted(map(key, data))
            return {order[offset:offset + 2] for order in permutations(data) if list(map(key, order)) == keys}

        def literal(n):
            return Expr("literal", result_type="Uint64", value=n, nullable=False)

        def plan(script, name, data, offset):
            rows = tuple(relation.Row(smt.TRUE, {
                "k": Value("Int64", smt.bool_value(k is None), smt.int_value(k or 0)),
                "v": Value("Int64", smt.FALSE, smt.int_value(v)),
            }) for k, v in data)
            source = relation.Relation((Column("k", "Int64", True), Column("v", "Int64", False)), rows)
            family = relation.RelationFamily((relation.Outcome(smt.TRUE, source, smt.FALSE),))
            ordered = relation.sort_family(family, (SortOrder("k", True, True),), script, name,
                                           encoding="ordinals")
            return relation.limit_family(ordered, literal(2), literal(offset), script, name)

        left = ((None, 1), (0, 2), (0, 3))
        for right, offset in product((
            left,
            tuple(reversed(left)),
            ((None, 1), (0, 2), (0, 2)),  # Remove one possible tied result.
            ((None, 9), (0, 2), (0, 3)),  # Visible only before skipping the first row.
        ), (0, 1, 2)):
            with self.subTest(right=right, offset=offset):
                script = smt.Script()
                item = _problem(script, plan(script, "left", left, offset), plan(script, "right", right, offset))
                equal = language(left, offset) == language(right, offset)
                result = verify.query_solver(item, SOLVER, timeout_ms=5000)
                self.assertEqual(result.status, "unsat" if equal else "sat")
