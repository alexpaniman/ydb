"""Cross-check sufficient schedule proofs against the exact outcome languages."""

import math
import os
import struct
import unittest
from dataclasses import replace
from itertools import permutations, product
from unittest.mock import patch

try:
    import yatest.common as yatest_common
except ImportError:
    yatest_common = None

from ydb.core.kqp.opt.rbo.verification.rbo_verifier.problem import assemble_problem
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.outcomes import GuardKind, ScalarGuard
from ydb.core.kqp.opt.rbo.verification.rbo_verifier import (
    moment_inputs, replay as replay_checks, smt_process, solver as verdicts, witness_search,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier import (
    family_comparison, floating, floating_replay, ordinal_proof, relation, small_result, smt, verify,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import Column, Expr, SortOrder
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.scalar import Encoder, Value
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.witness_policy import ModelSemantics, scalar_separation
from .test_proof_contract import fewer_strategies, one_query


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
    return assemble_problem(script, {}, mismatch, guards, row_bound=2)


@unittest.skipUnless(SOLVER, "requires the pinned solver")
class ScheduleProofTest(unittest.TestCase):
    @staticmethod
    def _opaque_choices(mode):
        script = smt.Script()
        flag = script.fresh_function("opaque", (smt.INT,), smt.BOOL)(smt.ZERO)

        def side(name):
            choices = tuple(relation.BoundedChoice(script.fresh_constant(name, smt.INT), 3) for _ in range(3))

            def at(value):
                return smt.and_(*(smt.eq(c.term, value) for c in choices))

            # Zero is always possible on either side. An additional one
            # may occur at different positions for different functions.
            if name == "right":
                extra = smt.and_(smt.not_(flag), at(smt.ONE)) if mode == "respond" else smt.FALSE
            elif mode == "change":
                extra = smt.ite(flag, at(smt.ZERO), at(smt.ONE))
            else:
                extra = at(smt.ZERO)
            return _family(smt.ite(extra, smt.ONE, smt.ZERO), choices=choices)

        left, right = side("left"), side("right")
        mismatch = relation.family_mismatch(left, right, Encoder(script))
        exclusions = [relation.MismatchBranch("excluded", smt.not_(flag))] if mode == "guard" else []
        problem = assemble_problem(script, {}, mismatch, exclusions, row_bound=2,
                                   model=ModelSemantics(abstract_udf=True))
        return problem, left.outcomes[0].choices[0].term

    def test_schedule_guess_never_pins_the_response_or_a_function(self):
        # A fixed source visit always works in the first case. In the
        # second only the unrestricted proof can choose a visit per graph.
        # In the third a different visit on the right can match. The
        # last case admits an interpretation outside the model domain.
        for mode, expected in (("fixed", True), ("change", True), ("respond", False), ("guard", False)):
            problem, observed = self._opaque_choices(mode)
            with self.subTest(mode=mode), patch.object(
                    smt_process, "query_obligation", wraps=smt_process.query_obligation) as calls:
                answer = replay_checks.confirm_witness(
                    problem, SOLVER, (observed,), smt_process.SolverBudget.start(5000))
                branches = [c.args[4].name for c in calls.call_args_list]
                self.assertIn("agreement_on_schedule", branches)
                self.assertEqual("agreement_on_candidate" in branches, mode != "fixed")
                self.assertEqual(answer is not None, expected)
                if expected:
                    self.assertEqual(set(answer.values), {observed.atom})
                    self.assertEqual(answer.evidence.code, "function_independent")

    def test_bad_schedule_guess_cannot_create_a_difference(self):
        problem, _ = self._opaque_choices("fixed")
        mismatch = problem.semantic_mismatch.predicate
        symbols = problem.script.quantified_choice_dependencies((mismatch,))
        self.assertGreaterEqual(len(symbols), 4)
        for value in (1, -1, 3):
            guess = {c.atom: value for c in symbols}
            test = replay_checks._language_agreement(problem.script, mismatch, guess=guess)
            branch = relation.MismatchBranch("bad_schedule", test)
            query, = verify.query_diagnostic_obligations(problem, (branch,), SOLVER, 5000)
            self.assertEqual(query.status, "sat")

    def test_optional_count_failure_requires_unique_total_results_and_only_producer_checks(self):
        left, right = _family(smt.ZERO), _family(smt.ONE)
        pair = left, right
        guard = relation.MismatchBranch("count", smt.TRUE, scalar_guard=ScalarGuard("after", "project"))
        self.assertEqual(scalar_separation(pair, (guard,), smt.TRUE), smt.TRUE)
        self.assertIsNone(scalar_separation(pair, (guard,), smt.FALSE))
        for other in (relation.MismatchBranch("another", smt.FALSE),
                      replace(guard, scalar_guard=ScalarGuard("before", None)),
                      replace(guard, scalar_guard=ScalarGuard("before", "map")),
                      replace(guard, scalar_guard=ScalarGuard("before", "map", GuardKind.UNPROBED))):
            self.assertIsNone(scalar_separation(pair, (guard, other), smt.TRUE))

        mixed = relation.RelationFamily(left.outcomes + right.outcomes)
        for unsafe in (mixed, _family(smt.ZERO, enabled=smt.FALSE), _family(smt.ZERO, error=smt.TRUE),
                       _choices(smt.Script(), (0, 1))):
            self.assertIsNone(scalar_separation((unsafe, right), (guard,), smt.TRUE))
            self.assertIsNone(scalar_separation((left, unsafe), (guard,), smt.TRUE))

    @staticmethod
    def _variable_sizes(*, mode=None, overlap=False):
        script = smt.Script()
        present = script.fresh_constant("present", smt.BOOL)

        def side(variable):
            choices = tuple(relation.BoundedChoice(script.fresh_constant("p", smt.INT), 2, smt.ZERO)
                            for _ in range(3))
            keep = smt.and_(present, smt.eq(choices[0].term, smt.ONE)) if variable else smt.FALSE
            row = relation.Row(keep, {"x": Value("Int64", smt.FALSE, smt.ZERO)})
            result = relation.Relation((Column("x", "Int64", False),), (row,), sequence=True)
            return relation.RelationFamily((relation.Outcome(smt.TRUE, result, smt.FALSE, choices=choices),))

        comparison = relation.family_mismatch(side(True), side(overlap), Encoder(script, semantic_mode=mode))
        return assemble_problem(script, {"t": (relation.WitnessRow(present, {}),)}, comparison, [], row_bound=1,
                                model=ModelSemantics(semantic_mode=mode))

    def test_count_hint_respects_window_choices_even_for_an_unordered_bag(self):
        script = smt.Script()
        present = script.fresh_constant("present", smt.BOOL)
        choices = tuple(relation.BoundedChoice(script.fresh_constant("window", smt.INT), 2)
                        for _ in range(3))
        keep = smt.eq(choices[0].term, smt.ONE)
        enabled = smt.or_(present, smt.not_(keep))
        row = relation.Row(keep, {"x": Value("Int64", smt.FALSE, smt.ZERO)})
        rel = relation.Relation((Column("x", "Int64", False),), (row,))
        left = relation.RelationFamily((relation.Outcome(enabled, rel, smt.FALSE, choices=choices),))
        right = relation.RelationFamily((relation.Outcome(smt.TRUE, replace(rel, rows=()), smt.FALSE),))
        comparison = relation.family_mismatch(left, right, Encoder(script))
        problem = assemble_problem(script, {"t": (relation.WitnessRow(present, {}),)}, comparison, [], row_bound=1)
        self.assertIsNotNone(comparison.input_hint)
        branch = relation.MismatchBranch("sample", comparison.input_hint)
        answer, = verify.query_diagnostic_obligations(problem, (branch,), SOLVER, 5000, include_inputs=True)
        self.assertEqual(answer.status, "sat")
        self.assertIs(answer.values[present.atom], True)

    def test_count_search_pins_only_the_input_and_checks_the_actual_languages(self):
        for overlap in (True, False):
            problem = self._variable_sizes(overlap=overlap)
            self.assertIsNotNone(problem.comparison.input_hint)
            with patch.object(smt_process, "query_obligation", wraps=smt_process.query_obligation) as checks:
                verdict = verify.solve(problem, SOLVER, 1, 5000)
            names = [c.args[4].name for c in checks.call_args_list if c.args[4] is not None]
            self.assertEqual(names[:2], ["sample_input", "sampled_input"])
            if overlap:
                self.assertEqual(verdict.status, "VERIFIED_BOUNDED")
            else:
                self.assertEqual(verdict.status, "COUNTEREXAMPLE")
                self.assertEqual(verdict.witness, {"t": [{}]})
                self.assertEqual(verify.replay_input(self._variable_sizes(), SOLVER, verdict.witness).status,
                                 "COUNTEREXAMPLE")

    def test_count_search_rechecks_overlap_under_binary64(self):
        # A one-row observation is possible on only one side, but both
        # sides can always choose an empty result. Disjointness must fail.
        problem = self._variable_sizes(mode=floating.SEMANTIC_MODE)
        with patch.object(smt_process, "query_obligation", wraps=smt_process.query_obligation) as checks:
            verdict = verify.solve(problem, SOLVER, 1, 5000)
        self.assertEqual(verdict.status, "UNKNOWN")
        names = [c.args[4].name for c in checks.call_args_list if c.args[4] is not None]
        self.assertEqual(names[:3], ["sample_input", "sampled_input", "agreement_on_candidate"])

    def test_count_search_timeout_cannot_lose_a_counterexample(self):
        with patch.object(replay_checks, "sample_input", return_value=None):
            result = verify.solve(self._variable_sizes(), SOLVER, 1, 5000)
        self.assertEqual(result.status, "COUNTEREXAMPLE")

    def test_binary64_count_hint_requires_a_feasible_input_and_disjoint_results(self):
        mode = floating.SEMANTIC_MODE
        script = smt.Script()
        present = script.fresh_constant("present", smt.BOOL)
        rows = (relation.WitnessRow(present, {}),)
        source = _family(smt.ite(present, smt.ONE, smt.ZERO))
        target = _family(smt.ZERO)
        comparison = relation.family_mismatch(source, target, Encoder(script, semantic_mode=mode))
        problem = assemble_problem(script, {"t": rows}, replace(comparison, input_hint=present), [],
                                   row_bound=1, model=ModelSemantics(semantic_mode=mode))
        for pins in (smt.FALSE, smt.not_(present)):
            with self.subTest(pins=pins):
                hint = replay_checks.Suggestion(replay_checks.SearchKind.SAMPLED_INPUT, pins)
                result = replay_checks.confirm_witness(problem, SOLVER, problem.witness_values(),
                                                      smt_process.SolverBudget.start(5000), suggestion=hint)
                self.assertIsNone(result)
        result = verify.solve(problem, SOLVER, 1, 5000)
        self.assertEqual(result.status, "COUNTEREXAMPLE")
        self.assertEqual(result.witness, {"t": [{}]})
        self.assertEqual(result.witness_method, "disjoint_outcomes")

    def test_early_mean_candidate_cannot_hide_overlap_or_a_domain_exclusion(self):
        for overlap in (False, True):
            script = smt.Script()
            present = script.fresh_constant("present", smt.BOOL)
            mode = floating.SEMANTIC_MODE
            encoder = Encoder(script, semantic_mode=mode)
            if overlap:
                # The initial visit differs, but choice 1 can match.
                left = _choices(script, (0, 1))
                outside = smt.FALSE
            else:
                left = _family(smt.ZERO)
                # A solver can avoid this exclusion in discovery.
                # The fresh replay cannot rule it out for every call.
                bits = encoder.binary64.from_integer(smt.int_value(7), "Int64").bits
                outside = smt.eq(bits, smt.ZERO)
            mismatch = relation.family_mismatch(left, _family(smt.ONE), encoder)
            model = ModelSemantics(semantic_mode=mode, binary64_primitives=encoder.binary64.primitives)
            data = {"T": (relation.WitnessRow(present, {}),)}
            problem = assemble_problem(script, data, mismatch, [relation.MismatchBranch("guard", outside)],
                                       row_bound=1, model=model)
            with (self.subTest(overlap=overlap), patch.object(moment_inputs, "integer_mean_triple", return_value=present),
                  patch.object(smt_process, "query_obligation", wraps=smt_process.query_obligation) as calls):
                result = verify.solve(problem, SOLVER, 1, 5000)
                names = [call.args[4].name for call in calls.call_args_list]
                self.assertEqual(names[:2], ["integer_mean_input", "agreement_on_candidate"])
                self.assertEqual(result.status, "UNKNOWN")
                self.assertIsNone(result.witness)

    def test_replay_drops_a_hint_that_assigns_a_function_result(self):
        # Replay has independent facts for 2, but no facts for 3. In
        # both cases the hint selects a difference. Keeping the hint
        # would wrongly certify the second trial too.
        for value in (2, 3):
            with self.subTest(value=value):
                script = smt.Script()
                mode = floating.SEMANTIC_MODE
                encoder = Encoder(script, semantic_mode=mode)
                kernel = encoder.binary64
                bits = kernel.from_integer(smt.int_value(value), "Int64").bits
                mismatch = relation.family_mismatch(_family(bits), _family(smt.ZERO), encoder)
                model = ModelSemantics(semantic_mode=mode, binary64_primitives=kernel.primitives)
                problem = assemble_problem(script, {}, mismatch, [], row_bound=1, model=model)
                hint = smt.eq(bits, floating.exact_bits(value))
                budget = smt_process.SolverBudget.start(5000)
                with (patch.object(smt_process, "query_obligation", wraps=smt_process.query_obligation) as checks,
                      patch.object(floating_replay, "replay_facts", wraps=floating_replay.replay_facts) as facts):
                    suggestion = replay_checks.Suggestion(replay_checks.SearchKind.FLOATING, hint)
                    result = replay_checks.confirm_witness(problem, SOLVER, (), budget, suggestion=suggestion)
                names = [call.args[4].name for call in checks.call_args_list]
                self.assertEqual(names, ["single_double_input", "agreement_on_candidate"])
                facts.assert_called_once_with(kernel.primitives)
                if value == 2:
                    self.assertEqual(result.phase, "binary64_ground_replay")
                else:
                    self.assertIsNone(result)

    def test_overlap_only_stops_witness_search_and_never_proves_equality(self):
        # Both plans can return zero. Only the left can also return one.
        script = smt.Script()
        mode = floating.SEMANTIC_MODE
        left, right = _choices(script, (0, 1)), _choices(script, (0,))
        mismatch = relation.family_mismatch(left, right, Encoder(script, semantic_mode=mode))
        problem = assemble_problem(script, {}, mismatch, [], row_bound=2, model=ModelSemantics(semantic_mode=mode))
        with patch.object(smt_process, "query_obligation", wraps=smt_process.query_obligation) as checks:
            result = verify.solve(problem, SOLVER, 2, 5000)
        self.assertEqual(result.status, "UNKNOWN")
        self.assertIsNone(result.witness)
        names = [call.args[4].name for call in checks.call_args_list if call.args[4]]
        self.assertIn("possible_disjoint_input", names)
        self.assertNotIn("candidate_input", names)

    def test_disabled_zero_schedule_cannot_hide_a_disjoint_witness(self):
        # The result expressions agree at choice zero but that choice is
        # disabled on the right. Every legal pair disagrees.
        script = smt.Script()
        mode = floating.SEMANTIC_MODE
        left, right = _choices(script, (0,)), _choices(script, (1,))
        mismatch = relation.family_mismatch(left, right, Encoder(script, semantic_mode=mode))
        problem = assemble_problem(script, {}, mismatch, [], row_bound=2, model=ModelSemantics(semantic_mode=mode))
        self.assertFalse(replay_checks._disjoint_replay_impossible(problem, SOLVER, smt_process.SolverBudget.start(5000)))
        self.assertEqual(verify.solve(problem, SOLVER, 2, 5000).status, "COUNTEREXAMPLE")

    def test_replay_precheck_leaves_the_database_free_and_falls_back_on_timeout(self):
        script = smt.Script()
        mode = floating.SEMANTIC_MODE
        present = script.fresh_constant("present", smt.BOOL)
        rows = (relation.WitnessRow(present, {}),)
        left = _family(smt.ite(present, smt.ONE, smt.ZERO))
        right = _choices(script, (0,))
        mismatch = relation.family_mismatch(left, right, Encoder(script, semantic_mode=mode))
        problem = assemble_problem(script, {"t": rows}, mismatch, [], row_bound=1,
                                   model=ModelSemantics(semantic_mode=mode))
        check = smt_process.query_obligation

        def timeout(*args, **kwargs):
            if args[4] and args[4].name == "possible_disjoint_input":
                return verify.SolverQuery("unknown", {})
            return check(*args, **kwargs)

        for implementation in (check, timeout):
            with patch.object(smt_process, "query_obligation", side_effect=implementation) as checks:
                verdict = verify.solve(problem, SOLVER, 1, 5000)
            self.assertTrue(any(c.args[4] and c.args[4].name == "possible_disjoint_input" for c in checks.call_args_list))
            self.assertEqual(verdict.status, "COUNTEREXAMPLE")
            self.assertEqual(verdict.witness, {"t": [{}]})

    def test_hash_key_matches_aggregate_equality_for_every_pair_of_binary64_payloads(self):
        script = smt.Script()
        a, b = [floating.Binary64(script.fresh_constant(label, smt.INT)) for label in ("a", "b")]
        script.assert_term(floating.domain(a))
        script.assert_term(floating.domain(b))
        same_class = smt.eq(floating.hash_key(a), floating.hash_key(b))
        script.assert_obligation(smt.not_(smt.eq(same_class, floating.aggregate_equal(a, b))))
        result = smt_process.run_solver(SOLVER, script.render(timeout_ms=5000), 10)
        self.assertEqual(result.stdout.strip(), "unsat", result.stderr)

    def test_sign_split_matches_magnitude_for_every_binary64_payload(self):
        script = smt.Script()
        bits = script.fresh_constant("bits", smt.INT)
        value = floating.Binary64(bits)
        magnitude = smt.mod(bits, 1 << 63)
        signed = smt.ite(smt.lt(bits, smt.int_value(1 << 63)), magnitude, smt.sub(smt.ZERO, magnitude))
        nan = smt.lt(smt.int_value(0x7FF0000000000000), magnitude)
        infinity = smt.eq(magnitude, smt.int_value(0x7FF0000000000000))
        negated = smt.mod(smt.add(bits, smt.int_value(1 << 63)), 1 << 64)
        script.assert_term(floating.domain(value))
        script.assert_obligation(smt.or_(
            smt.not_(smt.eq(nan, floating.is_nan(value))),
            smt.not_(smt.eq(infinity, floating.is_infinite(value))),
            smt.eq(smt.or_(nan, infinity), floating.is_finite(value)),
            smt.not_(smt.eq(magnitude, floating.absolute(value).bits)),
            smt.not_(smt.eq(negated, floating.negate(value).bits)),
            smt.not_(smt.eq(signed, floating._order_key(value))),
        ))
        result = smt_process.run_solver(SOLVER, script.render(timeout_ms=5000), 10)
        self.assertEqual(result.stdout.strip(), "unsat", result.stderr)

    def test_pair_search_cannot_pin_the_schedule_during_replay(self):
        # With both choices zero, the plans disagree on two non-NULL
        # samples. The other schedule always admits a common outcome.
        script = smt.Script()
        rows = []
        for i in range(2):
            bits = script.fresh_constant(f"value{i}", smt.INT)
            script.assert_global(floating.domain(floating.Binary64(bits)))
            cell = relation.WitnessCell("Double", smt.FALSE, bits)
            rows.append(relation.WitnessRow(script.fresh_constant(f"row{i}", smt.BOOL), {"v": cell}))
        left = _choices(script, (0, 1))
        right = _choices(script, (0, 1), flip=True)
        mode = floating.SEMANTIC_MODE
        mismatch = relation.family_mismatch(left, right, Encoder(script, semantic_mode=mode))
        problem = assemble_problem(script, {"t": tuple(rows)}, mismatch, [], row_bound=2,
                                   model=ModelSemantics(semantic_mode=mode))
        self.assertIsNotNone(witness_search.double_pair(problem))
        result = verify.solve(problem, SOLVER, 2, 5000)
        self.assertEqual(result.status, "UNKNOWN")
        self.assertIsNone(result.witness)

    def compare_exact(self, problem, expected, *, proved):
        canonical = fewer_strategies(problem, canonical=True, proofs=0)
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

    def test_dependent_schedule_proves_existence_but_cannot_fix_the_output(self):
        def language(script, broken=False):
            early, late = (script.fresh_constant(name, smt.INT) for name in ("early", "late"))
            choices = (relation.BoundedChoice(early, 2, smt.ZERO), relation.BoundedChoice(late, 2, early))
            return _family(smt.ZERO if broken else late, enabled=smt.eq(early, late), choices=choices)

        for broken in (False, True):
            script = smt.Script()
            item = _problem(script, language(script), language(script, broken))
            self.compare_exact(item, "sat" if broken else "unsat", proved=not broken)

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

    def test_binary64_first_probe_keeps_every_pair_and_both_nonempty_checks(self):
        for lhs, rhs, expected in (
            ((0,), (0,), "unsat"),
            ((0,), (0, 2), "unknown"),
            ((0,), (), "unknown"),
            ((), (0,), "unknown"),
            ((), (), "unknown"),
        ):
            with self.subTest(lhs=lhs, rhs=rhs):
                script = smt.Script()
                left, right = (_choices(script, allowed, bound=3) for allowed in (lhs, rhs))
                # The second execution alone can disagree with the first.
                a, = left.outcomes
                left = replace(left, outcomes=(replace(a, enabled=smt.FALSE), a))
                mode = floating.SEMANTIC_MODE
                mismatch = relation.family_mismatch(left, right, Encoder(script, semantic_mode=mode))
                item = assemble_problem(script, {}, mismatch, [], row_bound=2,
                                        model=ModelSemantics(semantic_mode=mode))
                pairs, *empty = item.preferred_branches
                self.assertEqual(tuple(empty), item.mismatch_branches[:2])
                self.assertEqual(pairs.predicate, smt.or_(*(b.predicate for b in item.mismatch_branches[2:])))
                for problem in (item, fewer_strategies(item, canonical=True)):
                    result = verify.query_solver(problem, SOLVER, timeout_ms=5000)
                    self.assertEqual(result.status, expected)

    def test_binary64_witness_needs_disjoint_nonempty_languages(self):
        for lhs, rhs in product(((), (0,), (1,), (0, 1)), repeat=2):
            with self.subTest(left=lhs, right=rhs):
                script = smt.Script()
                left, right = (_choices(script, allowed) for allowed in (lhs, rhs))
                mode = floating.SEMANTIC_MODE
                mismatch = relation.family_mismatch(left, right, Encoder(script, semantic_mode=mode))
                item = assemble_problem(script, {}, mismatch, [], row_bound=2,
                                        model=ModelSemantics(semantic_mode=mode))
                result = verify.solve(item, SOLVER, 2, 5000)
                if lhs and rhs and set(lhs).isdisjoint(rhs):
                    self.assertEqual(result.status, "COUNTEREXAMPLE")
                    self.assertEqual(result.witness_method, "disjoint_outcomes")
                    self.assertEqual(result.input_semantic_mode, mode)
                elif len(lhs) == 1 and lhs == rhs:
                    self.assertEqual(result.status, "VERIFIED_BOUNDED")
                else:
                    self.assertEqual(result.status, "UNKNOWN")
                    self.assertIsNone(result.witness)

    def test_binary64_replay_leaves_function_values_free_even_in_guards(self):
        for use in ("payload", "enabled", "guard", "irrelevant"):
            with self.subTest(use=use):
                script = smt.Script()
                mode = floating.SEMANTIC_MODE
                encoder = Encoder(script, semantic_mode=mode)
                bits = encoder.binary64.from_integer(smt.ONE, "Int64").bits
                flag = smt.eq(bits, smt.ZERO)
                left = _family(smt.ite(flag, smt.ONE, smt.ZERO) if use == "payload" else smt.ZERO,
                               enabled=flag if use == "enabled" else smt.TRUE)
                right = _family(smt.ONE)
                guards = [relation.MismatchBranch("excluded", flag)] if use == "guard" else []
                mismatch = relation.family_mismatch(left, right, encoder)
                item = assemble_problem(script, {}, mismatch, guards, row_bound=2,
                                        model=ModelSemantics(semantic_mode=mode))
                result = verify.solve(item, SOLVER, 2, 5000)
                self.assertEqual(result.status, "COUNTEREXAMPLE" if use == "irrelevant" else "UNKNOWN")

    def test_ground_replay_facts_are_consistent_and_match_binary64(self):
        script = smt.Script()
        kernel = floating.Kernel(script)
        expected = []

        def bits(value):
            return int.from_bytes(struct.pack("<d", value), "little")

        def check(actual, value):
            if math.isnan(value):
                expected.append(floating.is_nan(actual))
            else:
                expected.append(smt.eq(actual.bits, smt.int_value(bits(value))))

        for dtype in ("Int64", "Uint64"):
            for x in range(2**53, 2**53 + 5):
                check(kernel.from_integer(smt.int_value(x), dtype), float(x))
                if dtype == "Int64":
                    check(kernel.from_integer(smt.int_value(-x), dtype), float(-x))
        check(kernel.from_integer(smt.int_value(3), "Uint64"), 3.)
        for x, y in ((1., 5.), (5., 1.)):
            check(kernel.add(floating.literal_bits(bits(x)), floating.literal_bits(bits(y))), x + y)
        for x, y in ((5., 2.), (6., 3.)):
            check(kernel.div(floating.literal_bits(bits(x)), floating.literal_bits(bits(y))), x / y)
        for x in (0., 0.5, 1., 2., 4.):
            a = floating.literal_bits(bits(x))
            if x.is_integer():
                for kind in ("Int", "Uint"):
                    for width in (8, 16, 32, 64):
                        check(kernel.from_integer(smt.int_value(int(x)), f"{kind}{width}"), x)
            if x in (0., 1., 4.):
                check(kernel.sqrt(a), math.sqrt(x))
            for y in (0., 0.5, 1., 2., 4.):
                b = floating.literal_bits(bits(y))
                check(kernel.add(a, b), x + y)
                check(kernel.sub(a, b), x - y)
                check(kernel.mul(a, b), x * y)
                check(kernel.div(a, b), x / y if y else (math.inf if x else math.nan))
                check(kernel.rem(a, b), math.fmod(x, y) if y else math.nan)

        for x in (-1.5, -0.5, -0.0, 0.0, 0.5, 1.0, 1.5, 2.0, 4.0):
            for name in ("floor", "ceil", "trunc"):
                rounded = getattr(math, name)(x)
                expected_value = rounded or math.copysign(0.0, x)
                check(kernel.round_to_integer(name, floating.literal_bits(bits(x))), expected_value)
            for precision in (-2, 0, 1, 2, 4):
                factor = 10.0 ** precision
                expected_value = math.floor(x / factor + 0.5) * factor
                check(kernel.round_decimal(floating.literal_bits(bits(x)), smt.int_value(precision)), expected_value)
        check(kernel.sqrt(kernel.div(floating.ZERO, floating.ZERO)), math.nan)
        for width in (8, 16, 32, 64):
            for x, y in ((-1, 3), (3, -1)):
                a, b = (kernel.from_integer(smt.int_value(v), f"Int{width}") for v in (x, y))
                check(a, float(x))
                first = kernel.variance_init(a)
                for state in (kernel.variance_update(first, b), kernel.variance_merge(first, kernel.variance_init(b))):
                    check(state.mean, 1.)
                    check(state.count, 2.)
                    check(state.m2, 8.)
                    deviation = kernel.stddev_sample_finish(state)
                    check(deviation, math.sqrt(8.))
                    check(kernel.div(deviation, state.mean), math.sqrt(8.))
        facts = floating_replay.replay_facts(kernel.primitives)
        script.assert_obligation(smt.TRUE)
        for query, answer in ((facts, "sat"), (smt.and_(facts, smt.not_(smt.and_(*expected))), "unsat")):
            result = smt_process.run_solver(SOLVER, script.render_branch(query, timeout_ms=5000), 10)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(result.stdout.strip(), answer)

    def test_fractional_replay_exposes_a_rounding_change(self):
        for operation in ("ceil", "trunc"):
            script = smt.Script()
            encoder = Encoder(script, semantic_mode=floating.SEMANTIC_MODE)
            kernel = encoder.binary64
            bits = script.fresh_constant("bits", smt.INT)
            number = kernel.from_bits(bits)
            present = script.fresh_constant("present", smt.BOOL)
            script.assert_global(present)
            row = relation.WitnessRow(present, {"v": relation.WitnessCell("Double", smt.FALSE, bits)})
            left = _family(kernel.round_to_integer("floor", number).bits)
            right = _family(kernel.round_to_integer(operation, number).bits)
            mismatch = relation.family_mismatch(left, right, encoder)
            model = ModelSemantics(semantic_mode=floating.SEMANTIC_MODE, binary64_primitives=kernel.primitives)
            problem = assemble_problem(script, {"t": (row,)}, mismatch, [], row_bound=1, model=model)
            result = verify.solve(problem, SOLVER, 1, 5000)
            self.assertEqual((result.status, result.witness_method), ("COUNTEREXAMPLE", "binary64_ground_replay"))
            x, = struct.unpack(">d", bytes.fromhex(result.witness["t"][0]["v"]["bits"]))
            self.assertNotEqual(math.floor(x), getattr(math, operation)(x))

    def test_ground_replay_checks_every_execution_and_guard(self):
        mode = floating.SEMANTIC_MODE
        for case in ("different", "same", "unsampled", "guard", "empty", "overlap", "nan"):
            with self.subTest(case=case):
                def build(ground):
                    script = smt.Script()
                    encoder = Encoder(script, semantic_mode=mode)
                    kernel = encoder.binary64
                    x = kernel.from_integer(smt.int_value(3 if case == "unsampled" else 2), "Int64")
                    y = floating.ZERO if case == "nan" else x
                    remainder = kernel.rem(x, y)
                    quotient = kernel.div(floating.ZERO if case == "nan" else x, y)
                    # The abstract model can choose to make these operations
                    # different. The small exact table must independently force it.
                    zero = smt.eq(remainder.bits, smt.ZERO)
                    left = _family(remainder.bits, enabled=smt.not_(zero) if case == "empty" else smt.TRUE)
                    right = _family(smt.ZERO if case == "same" else quotient.bits)
                    if case == "overlap":
                        right = relation.RelationFamily(right.outcomes + _family(smt.ZERO).outcomes)
                    guards = [relation.MismatchBranch("excluded", zero)] if case == "guard" else []
                    mismatch = relation.family_mismatch(left, right, encoder)
                    model = ModelSemantics(semantic_mode=mode, binary64_primitives=kernel.primitives if ground else ())
                    return assemble_problem(script, {}, mismatch, guards, row_bound=1, model=model)

                item, old = build(True), build(False)
                self.assertEqual(item.formula(), old.formula())
                self.assertEqual(verify.solve(old, SOLVER, 1, 5000).status, "UNKNOWN")
                result = verify.solve(item, SOLVER, 1, 5000)
                if case == "different":
                    self.assertEqual(result.status, "COUNTEREXAMPLE")
                    self.assertEqual(result.witness_method, "binary64_ground_replay")
                    self.assertEqual(result.input_semantic_mode, mode)
                else:
                    self.assertEqual(result.status, "UNKNOWN")
                    self.assertIsNone(result.witness)

    def test_disjoint_replay_requires_both_obligation_and_mode(self):
        mode = floating.SEMANTIC_MODE
        for use_mode in (True, False):
            script = smt.Script()
            mismatch = relation.family_mismatch(_family(smt.ZERO), _family(smt.ONE), Encoder(script, semantic_mode=mode))
            if use_mode:
                mismatch = replace(mismatch, disjointness_blocker=None)
            partial = assemble_problem(script, {}, mismatch, [], row_bound=1,
                                       model=ModelSemantics(semantic_mode=mode if use_mode else None))
            self.assertEqual(verify.solve(partial, SOLVER, 1, 5000).status, "UNKNOWN")

    def test_binary64_bundle_replay_matches_explicit_product(self):
        # Twelve independent flags cover all 4096 choices of slot languages.
        # Enumerate whole observations here, independently of slot factorization.
        script = smt.Script()
        mode = floating.SEMANTIC_MODE

        def slot():
            return relation.RelationFamily(tuple(
                _family(value, error=error, enabled=script.fresh_constant("enabled", smt.BOOL)).outcomes[0]
                for value, error in ((smt.ZERO, smt.FALSE), (smt.ONE, smt.FALSE), (smt.ZERO, smt.TRUE))))

        def observations(a, b):
            for i, j in product(range(3), repeat=2):
                key = None if 2 in (i, j) else (i, j)
                yield key, smt.and_(a.outcomes[i].enabled, b.outcomes[j].enabled)

        a, b, c, d = (slot() for _ in range(4))
        left, right = tuple(observations(a, b)), tuple(observations(c, d))
        overlap = smt.or_(*(smt.and_(x, y) for i, x in left for j, y in right if i == j))
        empty = [smt.not_(smt.or_(*(flag for _, flag in side))) for side in (left, right)]
        expected = smt.or_(*empty, overlap)
        mismatch = relation.bundle_mismatch(((a, c), (b, d)), Encoder(script, semantic_mode=mode))
        problem = assemble_problem(script, {}, mismatch, [], row_bound=2, model=ModelSemantics(semantic_mode=mode))
        differs = relation.MismatchBranch("differs", smt.not_(smt.eq(expected, problem.disjointness_blocker)))
        answer, = verify.query_diagnostic_obligations(problem, [differs], SOLVER, 5000)
        self.assertEqual(answer.status, "unsat")

    def test_binary64_bundle_must_account_for_shared_errors_and_all_slots(self):
        for change, expected in (("shared_error", "UNKNOWN"), ("error_vs_success", "COUNTEREXAMPLE"),
                                 ("disjoint_tuple", "COUNTEREXAMPLE"), ("overlap", "UNKNOWN"),
                                 ("disabled", "UNKNOWN")):
            with self.subTest(change=change):
                script = smt.Script()
                mode = floating.SEMANTIC_MODE
                encoder = Encoder(script, semantic_mode=mode)
                left = _choices(script, (0, 1), error_on_one=change == "shared_error")
                right = _choices(script, (0, 1), error_on_one=change == "shared_error")
                a = _family(smt.ZERO, error=smt.bool_value(change == "error_vs_success"))
                b = _family(smt.ZERO if change in ("overlap", "error_vs_success") else smt.ONE,
                            enabled=smt.bool_value(change != "disabled"))
                mismatch = relation.bundle_mismatch(((a, b), (left, right)), encoder)
                item = assemble_problem(script, {}, mismatch, [], row_bound=2,
                                        model=ModelSemantics(semantic_mode=mode))
                self.assertEqual(verify.solve(item, SOLVER, 2, 5000).status, expected)

    def test_free_permutation_proves_only_existence_and_keeps_all_visits(self):
        script = smt.Script()
        ranks = tuple(script.fresh_constant("visit", smt.INT) for _ in range(4))
        choices = tuple(relation.BoundedChoice(r, 4) for r in ranks)
        family = _family(ranks[0], enabled=smt.distinct(*ranks), choices=choices)
        item = _problem(script, family, _family(smt.ZERO), mode=floating.SEMANTIC_MODE)
        empty, _, differs = item.mismatch_branches
        self.assertEqual(empty.predicate, smt.FALSE)
        self.assertNotIn("(exists ", item.formula())
        # Rank 0 for the first row agrees. Other assignments disagree.
        # Both possibilities must remain after proving nonemptiness.
        overlap = relation.MismatchBranch("overlap", item.disjointness_blocker)
        answers = verify.query_diagnostic_obligations(item, [differs, overlap], SOLVER, 5000)
        self.assertEqual([x.status for x in answers], ["sat", "sat"])

    def test_permutation_with_additional_merge_positions(self):
        for guarded in (False, True):
            script = smt.Script()
            ranks = tuple(script.fresh_constant("visit", smt.INT) for _ in range(4))
            choices = tuple(relation.BoundedChoice(r, 4) for r in ranks)
            merges = tuple(relation.BoundedChoice(script.fresh_constant("merge", smt.INT), n) for n in (3, 2))
            enabled = smt.distinct(*ranks)
            if guarded:
                enabled = smt.and_(enabled, smt.eq(merges[-1].term, smt.int_value(2)))
            family = _family(merges[-1].term, enabled=enabled, choices=choices + merges)
            item = _problem(script, family, _family(smt.ZERO), mode=floating.SEMANTIC_MODE)
            empty, _, differs = item.mismatch_branches
            self.assertEqual(empty.predicate == smt.FALSE, not guarded)
            checks = verify.query_diagnostic_obligations(item, [empty, differs], SOLVER, 5000)
            self.assertEqual([x.status for x in checks], ["sat", "unsat"] if guarded else ["unsat", "sat"])

    def test_nested_permutations_and_flush_epochs_require_a_joint_solution(self):
        for case in ("legal", "cycle", "input", "overlap"):
            with self.subTest(case=case):
                script = smt.Script()
                left, right, epoch = (tuple(script.fresh_constant("choice", smt.INT) for _ in range(n))
                                      for n in (3, 5, 3))
                choices = tuple(relation.BoundedChoice(c, len(xs)) for xs in (left, right, epoch) for c in xs)
                guard = smt.and_(smt.distinct(*left), smt.distinct(*right),
                                 *(smt.not_(smt.lt(b, a)) for a, b in zip(epoch, epoch[1:])))
                if case == "cycle":
                    guard = smt.and_(guard, smt.lt(epoch[-1], epoch[0]))
                elif case == "input":
                    guard = smt.and_(guard, smt.lt(script.fresh_constant("input", smt.INT), epoch[0]))
                elif case == "overlap":
                    # The epochs must be distinct too. A single flush
                    # fails but 0,1,2 remains legal.
                    guard = smt.and_(guard, smt.distinct(*epoch))
                family = _family(left[0], enabled=guard, choices=choices)
                item = _problem(script, family, _family(smt.ZERO), mode=floating.SEMANTIC_MODE)
                empty, _, differs = item.mismatch_branches
                if case in {"legal", "overlap"}:
                    self.assertEqual(empty.predicate, smt.FALSE)
                    self.assertNotIn("(exists ", item.formula())
                answers = verify.query_diagnostic_obligations(item, [empty, differs], SOLVER, 5000)
                expected = ("sat" if case in {"cycle", "input"} else "unsat",
                            "unsat" if case == "cycle" else "sat")
                self.assertEqual(tuple(a.status for a in answers), expected)

    def test_permutation_with_a_guard_or_small_domain_can_have_no_visits(self):
        for kind in ("guard", "range", "response"):
            with self.subTest(kind=kind):
                script = smt.Script()
                ranks = tuple(script.fresh_constant("visit", smt.INT) for _ in range(4))
                choices = tuple(relation.BoundedChoice(r, 3 if kind == "range" else 4) for r in ranks)
                guard = smt.distinct(*ranks)
                if kind == "guard":
                    guard = smt.and_(guard, smt.eq(ranks[0], ranks[1]))
                family = _family(ranks[0], enabled=guard, choices=choices)
                if kind == "response":
                    # The target can visit four slots, but no matching
                    # execution can assign the first one rank four.
                    item = _problem(script, _family(smt.int_value(4)), family)
                    self.assertIn("(exists ", item.formula())
                    self.assertEqual(verify.query_solver(item, SOLVER, timeout_ms=5000).status, "sat")
                else:
                    item = _problem(script, family, _family(smt.ZERO), mode=floating.SEMANTIC_MODE)
                    empty, _, differs = item.mismatch_branches
                    answers = verify.query_diagnostic_obligations(item, [empty, differs], SOLVER, 5000)
                    self.assertEqual([x.status for x in answers], ["sat", "unsat"])

    def test_binary64_candidates_only_prove_both_languages_nonempty(self):
        for change in ("same", "tied", "disabled", "bad_guess"):
            with self.subTest(change=change):
                script = smt.Script()
                rows = tuple(relation.Row(smt.TRUE, {
                    "k": Value("Int64", smt.FALSE, smt.ZERO if change == "tied" else smt.int_value(i)),
                    "x": Value("Int64", smt.FALSE, smt.int_value(i)),
                }) for i in range(3))
                source = relation.Relation((Column("k", "Int64", False), Column("x", "Int64", False)), rows)
                family = relation.RelationFamily((relation.Outcome(smt.TRUE, source, smt.FALSE),))
                left, right = (relation.sort_family(
                    family, (SortOrder("k", True, True),), script, name, encoding="ordinals",
                ) for name in ("left", "right"))
                outcome, = right.outcomes
                if change == "disabled":
                    outcome = replace(outcome, enabled=smt.FALSE)
                if change == "bad_guess":
                    outcome = replace(outcome, choices=tuple(replace(c, candidate=smt.ZERO) for c in outcome.choices))
                mode = floating.SEMANTIC_MODE
                mismatch = relation.family_mismatch(left, replace(right, outcomes=(outcome,)),
                                                    Encoder(script, semantic_mode=mode))
                item = assemble_problem(script, {}, mismatch, [], row_bound=2,
                                        model=ModelSemantics(semantic_mode=mode))
                proof, = item.sufficient_proofs
                self.assertEqual(len(proof.checks), 2)
                self.assertIs(proof.residual[0], item.mismatch_branches[2])
                selected = verdicts._schedule_residual(item, SOLVER, smt_process.SolverBudget.start(5000))
                self.assertEqual(selected, None if change in {"disabled", "bad_guess"} else proof.residual)
                for problem in (item, fewer_strategies(item, proofs=0)):
                    result = verify.query_solver(problem, SOLVER, timeout_ms=5000)
                    if change in {"tied", "disabled"}:
                        self.assertEqual((result.status, result.phase, result.values), ("unknown", "abstract", {}))
                    else:
                        self.assertEqual(result.status, "unsat")

    def test_nonempty_family_can_choose_a_different_alternative_per_input(self):
        for change in ("same", "other_choice", "missing", "no_guess"):
            with self.subTest(change=change):
                script = smt.Script()
                flag = script.fresh_constant("input", smt.BOOL)
                choices = tuple(relation.BoundedChoice(
                    script.fresh_constant("rank", smt.INT), 3,
                    None if change == "no_guess" else smt.int_value(i),
                ) for i in range(3))
                ranks = tuple(c.term for c in choices)
                guard = smt.and_(flag, smt.distinct(*ranks))
                value = ranks[0] if change == "other_choice" else smt.ZERO
                first, = _family(value, enabled=guard, choices=choices).outcomes
                second, = _family(smt.ZERO, enabled=flag if change == "missing" else smt.not_(flag)).outcomes
                mode = floating.SEMANTIC_MODE
                mismatch = relation.family_mismatch(
                    relation.RelationFamily((first, second)), _family(smt.ZERO), Encoder(script, semantic_mode=mode),
                )
                item = assemble_problem(script, {}, mismatch, [], row_bound=2,
                                        model=ModelSemantics(semantic_mode=mode))
                proof, = item.sufficient_proofs
                self.assertEqual(len(item.mismatch_branches), 4)
                selected = verdicts._schedule_residual(item, SOLVER, smt_process.SolverBudget.start(5000))
                self.assertEqual(selected, None if change in {"missing", "no_guess"} else proof.residual)
                for problem in (item, fewer_strategies(item, proofs=0)):
                    result = verify.query_solver(problem, SOLVER, timeout_ms=5000)
                    self.assertEqual(result.status, "unknown" if change in {"missing", "other_choice"} else "unsat")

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
        aligned = ordinal_proof.aligned_sequences(left, right)
        exact = relation.sequence_equal(left, right, scalar)
        slots = ordinal_proof.aligned_bag(left, right)
        same_bag = relation.bag_equal(left, right, scalar)
        # No input assumptions, including no ordinal range or uniqueness.
        query = one_query(script, smt.or_(smt.and_(aligned, smt.not_(exact)), smt.and_(slots, smt.not_(same_bag))))
        result = verify.query_solver(query, SOLVER, timeout_ms=5000)
        self.assertEqual(result.status, "unsat")
        self.assertIsNone(ordinal_proof.aligned_sequences(left, replace(right, ordinals=None)))
        self.assertIsNone(ordinal_proof.aligned_bag(left, replace(right, rows=(), ordinals=None)))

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
        self.compare_exact(fewer_strategies(item, proofs=1), "unsat", proved=False)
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

    def test_medium_sort_with_free_priorities_keeps_direction_observable(self):
        rows = tuple(relation.Row(smt.TRUE, {
            "k": Value("Int64", smt.FALSE, smt.int_value(i % 3)),
            "v": Value("Int64", smt.FALSE, smt.int_value(i)),
        }) for i in range(12))
        source = relation.Relation((Column("k", "Int64", False), Column("v", "Int64", False)), rows)
        family = relation.RelationFamily((relation.Outcome(smt.TRUE, source, smt.FALSE),))
        for ascending in (True, False):
            script = smt.Script()
            pair = [relation.sort_family(family, (SortOrder("k", asc, False),), script, name)
                    for asc, name in ((True, "left"), (ascending, "right"))]
            for side in pair:
                outcome, = side.outcomes
                self.assertEqual(len(outcome.choices), len(rows))
                self.assertTrue(all(choice.candidate == smt.ZERO for choice in outcome.choices))
            problem = _problem(script, *pair)
            if not ascending:
                self.assertIsNotNone(problem.comparison.input_hint)
            result = verify.query_solver(problem, SOLVER, timeout_ms=5000)
            self.assertEqual(result.status, "unsat" if ascending else "sat")

    def test_bad_pairing_of_tied_rows_cannot_supply_a_witness(self):
        # Even opposite sort directions permit the same result when
        # all keys are equal. Swapping the slots breaks the natural
        # matching of the ranks, which must only suggest input values.
        script = smt.Script()
        present = script.fresh_constant("present", smt.BOOL)
        rows = tuple(relation.Row(present, {
            "k": Value("Int64", smt.FALSE, smt.ZERO),
            "v": Value("Int64", smt.FALSE, smt.int_value(i)),
        }) for i in range(4))

        def sorted_rows(slots, asc):
            columns = (Column("k", "Int64", False), Column("v", "Int64", False))
            source = relation.Relation(columns, slots)
            family = relation.RelationFamily((relation.Outcome(smt.TRUE, source, smt.FALSE),))
            return relation.sort_family(family, (SortOrder("k", asc, False),), script, "a" if asc else "b")

        left, right = sorted_rows(rows, True), sorted_rows(tuple(reversed(rows)), False)
        mismatch = relation.family_mismatch(left, right, Encoder(script))
        problem = assemble_problem(script, {"t": (relation.WitnessRow(present, {}),)}, mismatch, [], row_bound=1)
        self.assertIsNotNone(mismatch.input_hint)
        probe = relation.MismatchBranch("bad_pairing", mismatch.input_hint)
        query, = verify.query_diagnostic_obligations(problem, (probe,), SOLVER, 5000)
        self.assertEqual(query.status, "sat")
        # The candidate is accepted only if an actual observation has
        # no response on the other side.
        session = verdicts._ComparisonSolver(problem, SOLVER, problem.witness_values(), 5000)
        self.assertIsNone(session.try_sampled_input())

    def test_limit_with_ties_against_independent_permutation_enumeration(self):
        def language(data, offset):
            # ORDER BY k ASC NULLS FIRST, with either order inside a tie.
            def key(row):
                return row[0] is not None, row[0]

            keys = sorted(map(key, data))
            return {order[offset:offset + 2] for order in permutations(data) if list(map(key, order)) == keys}

        def literal(n):
            return Expr("literal", result_type="Uint64", value=n, nullable=False)

        def plan(script, name, data, offset, encoding):
            rows = tuple(relation.Row(smt.TRUE, {
                "k": Value("Int64", smt.bool_value(k is None), smt.int_value(k or 0)),
                "v": Value("Int64", smt.FALSE, smt.int_value(v)),
            }) for k, v in data)
            source = relation.Relation((Column("k", "Int64", True), Column("v", "Int64", False)), rows)
            family = relation.RelationFamily((relation.Outcome(smt.TRUE, source, smt.FALSE),))
            ordered = relation.sort_family(family, (SortOrder("k", True, True),), script, name,
                                           encoding=encoding)
            return relation.limit_family(ordered, literal(2), literal(offset), script, name)

        left = ((None, 1), (0, 2), (0, 3))
        for right, offset, encoding in product((
            left,
            tuple(reversed(left)),
            ((None, 1), (0, 2), (0, 2)),  # Remove one possible tied result.
            ((None, 9), (0, 2), (0, 3)),  # Visible only before skipping the first row.
        ), (0, 1, 2), ("ordinals", "priorities")):
            with self.subTest(right=right, offset=offset, encoding=encoding):
                script = smt.Script()
                item = _problem(script, plan(script, "left", left, offset, encoding),
                                plan(script, "right", right, offset, encoding))
                equal = language(left, offset) == language(right, offset)
                result = verify.query_solver(item, SOLVER, timeout_ms=5000)
                self.assertEqual(result.status, "unsat" if equal else "sat")


@unittest.skipUnless(SOLVER, "requires the pinned solver")
class SingleRowScheduleProofTest(unittest.TestCase):
    @patch.object(family_comparison, "_MIN_ENDPOINT_BAG_COMPARISON_PAIRS", 0)
    def test_sparse_bag_arithmetic_can_only_prove_and_reuses_the_row_bound(self):
        for expected in (2, 3):
            with self.subTest(expected=expected):
                script = smt.Script()
                x = script.fresh_constant("x", smt.INT)
                script.assert_global(smt.eq(x, smt.ONE))
                left, right = _family(smt.add(x, smt.ONE)), _family(smt.int_value(expected))
                rel = left.outcomes[0].relation
                dead = replace(rel.rows[0], present=smt.eq(x, smt.ZERO))
                left = relation.single(replace(rel, rows=(*rel.rows, dead)))
                mismatch = family_comparison.endpoint_bag_mismatch(left, right, Encoder(script))
                item = assemble_problem(script, {}, mismatch, [], row_bound=1)
                abstract, exact = item.sufficient_proofs
                self.assertIs(abstract.checks[0], exact.checks[0])
                with patch.object(smt_process, "query_obligation", wraps=smt_process.query_obligation) as calls:
                    result = verdicts.query_solver(item, SOLVER, timeout_ms=5000)
                names = [c.args[4].name for c in calls.call_args_list]
                self.assertEqual(names.count("multiple_rows"), 1)
                self.assertIn("single_row_abstract_arithmetic", names)
                self.assertIn("single_row_payload", names)
                self.assertEqual(result.status, "unsat" if expected == 2 else "sat")
                self.assertEqual("endpoint_bag_multiplicity" in names, expected != 2)

    @patch.object(family_comparison, "_MIN_ENDPOINT_BAG_COMPARISON_PAIRS", 0)
    def test_sparse_bag_proof_preserves_multiplicity_and_nulls(self):
        for change in ("same", "duplicate", "missing", "null", "value"):
            with self.subTest(change=change):
                script = smt.Script()
                flag = script.fresh_constant("live", smt.BOOL)
                one = Value("Int64", smt.FALSE, smt.ONE)
                primary = relation.Row(flag, {"x": one})
                other = relation.Row(smt.not_(flag), {"x": replace(one, is_null=smt.TRUE)})
                first = primary
                if change == "missing":
                    first = replace(primary, present=smt.FALSE)
                elif change in ("null", "value"):
                    different = replace(one, value=smt.ZERO, is_null=smt.bool_value(change == "null"))
                    first = replace(primary, values={"x": different})

                def bag(*rows):
                    return relation.single(relation.Relation((Column("x", "Int64", True),), rows))

                right = bag(other, first, first) if change == "duplicate" else bag(other, first)
                mismatch = family_comparison.endpoint_bag_mismatch(bag(primary, other), right, Encoder(script))
                item = assemble_problem(script, {}, mismatch, [], row_bound=2)
                proof, = item.sufficient_proofs
                self.assertEqual(proof.checks[0].name, "multiple_rows")
                self.assertFalse(proof.residual)
                result = self._compare(item, "unsat" if change == "same" else "sat")
                if change == "same":
                    self.assertEqual(result.phase, "all_schedules")

    def test_empty_result_requires_success_and_enabledness_and_keeps_real_division(self):
        for change in ("empty", "error", "disabled", "visible", "opaque_only"):
            with self.subTest(change=change):
                script = smt.Script()
                scalar = Encoder(script)
                x = script.fresh_constant("x", smt.INT)
                script.assert_global(smt.eq(x, smt.ZERO))
                quotient = scalar.arithmetic_proof.divide(x, smt.int_value(3), "Decimal(7,2)", "Int32")
                gate = smt.eq(quotient, smt.ZERO)
                if change == "opaque_only":
                    # The relaxed division may choose a nonzero result.
                    gate = smt.not_(gate)
                elif change != "visible":
                    gate = smt.and_(gate, smt.lt(x, smt.ZERO))
                one = Value("Int64", smt.FALSE, smt.ONE)
                left = self._sorted(script, (gate,) * 4, (one,) * 4,
                                    error=smt.bool_value(change == "error"))
                if change == "disabled":
                    left = relation.RelationFamily((replace(left.outcomes[0], enabled=smt.FALSE),))
                right = self._sorted(script, (smt.FALSE,) * 4, (one,) * 4)
                comparison = relation.family_mismatch(left, right, scalar)
                item = assemble_problem(script, {}, comparison, [], row_bound=2)
                if change != "error":
                    self.assertEqual(item.sufficient_proofs[0].checks[0].name, "nonempty_abstract_result")
                result = self._compare(item, "unsat" if change in ("empty", "opaque_only") else "sat")
                if change == "empty":
                    self.assertEqual(result.phase, "all_schedules")

    @staticmethod
    def _sorted(script, guards, payloads, *, error=smt.FALSE, reverse=False):
        rows = tuple(relation.Row(g, {"x": v}) for g, v in zip(guards, payloads, strict=True))
        result = relation.Relation((Column("x", payloads[0].type, True),), rows[::-1] if reverse else rows)
        family = relation.RelationFamily((relation.Outcome(smt.TRUE, result, error),))
        return relation.sort_family(family, (SortOrder("x", True, True),), script, "sort", encoding="ordinals")

    def _compare(self, item, expected, requested=()):
        canonical = fewer_strategies(item, canonical=True, proofs=0)
        self.assertEqual(verify.query_solver(canonical, SOLVER, timeout_ms=5000).status, expected)
        result = verify.query_solver(item, SOLVER, requested, timeout_ms=5000)
        self.assertEqual(result.status, expected)
        return result

    @patch.object(small_result, "_SMALL_SORT_LIMIT", 2)
    def test_exact_residual_for_sparse_reordered_nullable_rows_and_errors(self):
        for change in ("same", "absence", "value", "null", "error", "both_error", "empty"):
            with self.subTest(change=change):
                script = smt.Script()
                flag = script.fresh_constant("which", smt.BOOL)
                present = (flag, smt.not_(flag), smt.FALSE)
                if change == "empty":
                    script.assert_global(smt.not_(flag))
                    present = (flag, flag, smt.FALSE)
                one = Value("Int64", smt.FALSE, smt.ONE)
                zero = Value("Int64", smt.FALSE, smt.ZERO)
                missing = replace(zero, is_null=smt.TRUE)
                left = self._sorted(script, present, (one, missing, zero), error=smt.bool_value(change == "both_error"))
                right = self._sorted(
                    script, (smt.FALSE, *present[1:]) if change == "absence" else present,
                    ({"value": zero, "null": missing, "both_error": zero}.get(change, one),
                     replace(missing, value=smt.ONE), one),
                    error=smt.bool_value(change in {"error", "both_error"}), reverse=True,
                )
                item = _problem(script, left, right)
                self.assertTrue(item.sufficient_proofs[0].residual)
                equal = change in {"same", "empty", "both_error"}
                result = self._compare(item, "unsat" if equal else "sat", (flag,))
                if change in {"absence", "null", "value"}:
                    self.assertEqual(result.values, {flag.atom: True})

    @patch.object(small_result, "_SMALL_SORT_LIMIT", 2)
    def test_two_live_rows_or_missing_zero_execution_rejects_reduction(self):
        for change in ("multiple", "other_execution", "no_execution"):
            with self.subTest(change=change):
                script = smt.Script()
                guard = script.fresh_constant("which", smt.BOOL)
                present = (guard, smt.TRUE if change == "multiple" else smt.not_(guard), smt.FALSE)
                values = (Value("Int64", smt.FALSE, smt.ZERO),) * 3
                left, right = (self._sorted(script, present, values) for _ in range(2))
                outcome, = right.outcomes
                if change != "multiple":
                    extra = smt.FALSE if change == "no_execution" else smt.or_(
                        *(smt.eq(c.term, smt.ONE) for c in outcome.choices)
                    )
                    right = replace(right, outcomes=(replace(outcome, enabled=smt.and_(outcome.enabled, extra)),))
                item = _problem(script, left, right)
                self.assertTrue(item.sufficient_proofs[0].residual)
                # Isolate this proof so that fallback is observable.
                item = fewer_strategies(item, proofs=1)
                self.assertIsNone(verdicts._schedule_residual(item, SOLVER, smt_process.SolverBudget.start(5000)))
                self._compare(item, "sat" if change == "no_execution" else "unsat")

    def test_medium_sort_tries_the_single_row_proof_for_decimal_division(self):
        for divide in (False, True):
            script = smt.Script()
            scalar = Encoder(script)
            flag = script.fresh_constant("which", smt.BOOL)
            x = script.fresh_constant("x", smt.INT)
            dtype = "Decimal(7,2)"
            value = scalar.arithmetic_proof.divide(x, smt.int_value(3), dtype, "Int32") if divide else x
            payloads = (Value(dtype, smt.FALSE, value),) * 16
            present = (flag, smt.not_(flag), *(smt.FALSE for _ in range(14)))
            left, right = (self._sorted(script, present, payloads, reverse=flip) for flip in (False, True))
            item = assemble_problem(script, {}, relation.family_mismatch(left, right, scalar), [], row_bound=2)
            self.assertEqual(any(p.residual for p in item.sufficient_proofs), divide)
            self._compare(item, "unsat")

    def test_production_threshold_choice_dependencies_and_domain_gates(self):
        for change in ("none", "present", "error", "value", "null", "float", "excluded"):
            with self.subTest(change=change):
                script = smt.Script()
                value = Value("Int64", smt.FALSE, smt.ONE)
                choice = script.fresh_constant("rank", smt.INT)
                enabled = smt.eq(choice, smt.ONE)
                row = relation.Row(smt.TRUE, {"x": value})
                first = relation.Row(
                    enabled if change == "present" else smt.TRUE,
                    {"x": Value("Int64", enabled if change == "null" else smt.FALSE,
                                choice if change == "value" else smt.ONE)},
                )
                rows = (first,) + (replace(row, present=smt.FALSE),) * 36
                seq = relation.Relation((Column("x", "Int64", True),), rows, sequence=True)
                left = relation.RelationFamily((relation.Outcome(
                    smt.TRUE, seq, enabled if change == "error" else smt.FALSE,
                    choices=(relation.BoundedChoice(choice, 2),),
                ),))
                right = relation.RelationFamily((relation.Outcome(smt.TRUE, replace(seq, rows=(row,)), smt.FALSE),))
                item = _problem(script, left, right, mode=floating.SEMANTIC_MODE if change == "float" else None,
                                excluded=change == "excluded")
                self.assertEqual(any(p.residual for p in item.sufficient_proofs), change in {"none", "excluded"})
                if change == "excluded":
                    result = verify.query_solver(item, SOLVER, timeout_ms=5000)
                    self.assertEqual((result.status, result.phase), ("unknown", "soundness"))
                elif change != "float":
                    self._compare(item, "unsat" if change == "none" else "sat")

    def test_zero_schedule_pruning_is_equivalent_under_the_cardinality_premise(self):
        script = smt.Script()
        flags = tuple(script.fresh_constant("live", smt.BOOL) for _ in range(5))
        present = (smt.and_(flags[0], flags[1]), smt.and_(flags[0], flags[2]), *flags[3:])
        payloads = tuple(Value("Int64", smt.FALSE, script.fresh_constant("x", smt.INT)) for _ in present)
        outcome, = self._sorted(script, present, payloads).outcomes
        # The extra guard is unrelated to pairwise order and must survive.
        # A partial match of two flattened presence guards is insufficient.
        partial = smt.not_(smt.and_(flags[0], flags[1], smt.not_(flags[2])))
        guard = smt.or_(partial, smt.eq(outcome.choices[0].term, smt.ONE))
        outcome = replace(outcome, enabled=smt.and_(outcome.enabled, guard))
        exact = smt.instantiate_choices(outcome.enabled, {c.term: smt.ZERO for c in outcome.choices})
        reduced = small_result._zero_schedule(outcome)
        count = smt.add(*(smt.ite(p, smt.ONE, smt.ZERO) for p in present))
        different = smt.and_(smt.lt(count, smt.int_value(2)), smt.not_(smt.eq(exact, reduced)))
        self.assertEqual(verify.query_solver(one_query(script, different), SOLVER, timeout_ms=5000).status, "unsat")

    @patch.object(small_result, "_SMALL_SORT_LIMIT", 2)
    def test_stronger_arithmetic_can_only_prove_and_never_report_a_witness(self):
        for change in ("congruent", "commute", "different", "scale", "divisor_type"):
            with self.subTest(change=change):
                script = smt.Script()
                scalar = Encoder(script)
                flag = script.fresh_constant("which", smt.BOOL)
                x, y = (script.fresh_constant(name, smt.INT) for name in ("x", "y"))
                script.assert_global(smt.eq(x, smt.int_value(2)))
                script.assert_global(smt.eq(y, smt.int_value(2)))
                dtype = "Decimal(7,2)"
                divide = scalar.arithmetic_proof.divide
                lhs = divide(smt.add(x, smt.ONE), x, dtype, dtype)
                if change == "scale":
                    rhs = divide(smt.add(x, smt.ONE), x, "Decimal(7,1)", "Decimal(7,1)")
                elif change == "divisor_type":
                    rhs = divide(smt.add(x, smt.ONE), x, dtype, "Int32")
                elif change == "different":
                    rhs = divide(smt.sub(x, smt.ONE), x, dtype, dtype)
                else:
                    numerator = smt.add(smt.ONE, x) if change == "commute" else smt.add(y, smt.ONE)
                    rhs = divide(numerator, x, dtype, dtype)
                # Compare the resulting integer coefficients.
                left, right = (self._sorted(
                    script, (flag, smt.not_(flag), smt.FALSE), (Value("Int64", smt.FALSE, n),) * 3,
                ) for n in (lhs, rhs))
                item = assemble_problem(script, {}, relation.family_mismatch(left, right, scalar), [], row_bound=2)
                proof = item.sufficient_proofs[0]
                self.assertIsNotNone(proof.abstract_residual)
                probe = next(verify.query_diagnostic_obligations(item, [proof.abstract_residual], SOLVER, 5000))
                self.assertEqual(probe.status, "unsat" if change == "congruent" else "sat")
                equal = change in {"congruent", "commute"}
                result = self._compare(item, "unsat" if equal else "sat", (x,))
                self.assertEqual(result.phase == "all_schedules", change == "congruent")
                if not equal:
                    self.assertEqual(result.values, {x.atom: 2})
