"""SMT solver protocol, exact portfolios, deadlines and replay policy."""

import os
import subprocess
import unittest
from dataclasses import replace
from itertools import product
from unittest import mock

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import (
    comparison_proofs, floating, relation as relation_model, replay, smt, smt_process, smt_render, solver, witness_search,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.errors import SolverError, VerificationError
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import Column
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.methods import Method, ReportMethod, WitnessMethod
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.problem import assemble_problem
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.scalar import Encoder as ScalarEncoder, Value
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.solver import solve
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.witness import decode_string_atom
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.witness_policy import ModelSemantics, WitnessCheck
from .test_join import SOLVER
from .test_proof_contract import fewer_strategies, one_query


class ModelProtocolTest(unittest.TestCase):
    @staticmethod
    def _wide_check(solver_path, *, possible=True):
        script = smt.Script()
        flags = tuple(script.fresh_constant("input", smt.BOOL) for _ in range(160))
        problem = one_query(script, smt.and_(*flags) if possible else smt.FALSE)
        branch, = problem.preferred_branches
        return smt_process.query_obligation(
            problem, solver_path, flags, smt_process.SolverBudget.start(5000), branch,
            witness_errors=(flags[0], smt.FALSE))

    @unittest.skipUnless(SOLVER and os.name == "posix", "requires Z3 with pipe support")
    def test_wide_check_reads_values_and_flags_without_restarting_the_solver(self):
        transport = smt_process.smt_dialog
        with mock.patch.object(transport, "run", wraps=transport.run) as runs:
            answer = self._wide_check(SOLVER)
            self.assertEqual((answer.status, answer.witness_error_side), ("sat", "before"))
            self.assertEqual(len(answer.values), 160)
            self.assertTrue(all(answer.values.values()))
            runs.assert_called_once()
            self.assertEqual(self._wide_check(SOLVER, possible=False).status, "unsat")
            self.assertEqual(runs.call_count, 2)

        # A solver error here would reveal an unexpected second command.
        commands = "(assert false)\n(check-sat)\n(this-is-not-an-smt-command)\n"
        result = transport.run([str(SOLVER), "-in", "-smt2"], commands, 5)
        self.assertEqual((result.returncode, result.stdout.strip(), result.stderr), (0, "unsat", ""))

    @unittest.skipUnless(os.name == "posix", "requires pipe support")
    def test_wide_checks_require_a_clean_reply_before_the_deadline(self):
        def check(out, *, code=0, stderr="", late=False):
            now = [0.0]

            def reply(*args):
                if late:
                    now[0] += 6.0
                return subprocess.CompletedProcess(args, code, out, stderr)

            with mock.patch.object(smt_process.time, "monotonic", side_effect=lambda: now[0]), \
                    mock.patch.object(smt_process.smt_dialog, "run", side_effect=reply):
                return self._wide_check("solver")

        self.assertEqual(check("unsat").status, "unsat")
        self.assertEqual(check("unknown").status, "unknown")
        self.assertEqual(check("unsat", late=True).status, "unknown")
        for reply in ("unsat\n(error \"model unavailable\")", "sat", "unsat\nsat", "unsat\n()", ""):
            with self.subTest(reply=reply), self.assertRaises(SolverError):
                check(reply)
        with self.assertRaises(SolverError):
            check("unsat", code=1)
        with self.assertRaises(SolverError):
            check("unsat", stderr="unexpected warning")
        with mock.patch.object(smt_process.smt_dialog, "run", side_effect=subprocess.TimeoutExpired("solver", 5)):
            late = self._wide_check("solver")
        self.assertEqual(late.status, "unknown")
        self.assertIs(late.evidence, smt_process.QueryPhase.CHECK)

    def test_replay_trial_cannot_supply_a_new_proof_assumption_or_certify_itself(self):
        answer = smt_process.SolverQuery("sat", {})
        for term in (smt.FALSE, smt.TRUE, 1):
            with self.subTest(term=term), self.assertRaisesRegex(VerificationError, "assumptions"):
                replay._Trial(answer, term)
        with self.assertRaisesRegex(VerificationError, "raw model"):
            replay._Trial(replace(answer, evidence=WitnessMethod.BINARY64_GROUND), True)
        problem = one_query(smt.Script(), model=ModelSemantics(abstract_udf=True))
        with self.assertRaisesRegex(VerificationError, "require binary64"):
            hint = replay.Suggestion(replay.SearchKind.FLOATING, smt.TRUE)
            replay.confirm_witness(problem, "unused", (), smt_process.SolverBudget.start(5000), suggestion=hint)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_bad_search_hints_cannot_manufacture_or_hide_a_witness(self):
        for mismatch, status in ((False, "VERIFIED_BOUNDED"), (True, "COUNTEREXAMPLE")):
            script = smt.Script()
            present = script.fresh_constant("present", smt.BOOL)
            row = relation_model.WitnessRow(present, {})
            problem = one_query(script, present if mismatch else smt.FALSE, witness={"T": (row,)})
            # A hint with no predicate of its own must still establish a mismatch.
            # A hint which misses the only counterexample cannot prove equality.
            hint = smt.not_(present) if mismatch else smt.TRUE
            with (self.subTest(mismatch=mismatch),
                  mock.patch.object(witness_search, "exact_hints", return_value=(("bad_hint", hint),)),
                  mock.patch.object(smt_process, "query_obligation", wraps=smt_process.query_obligation) as ask):
                result = solve(problem, SOLVER, timeout_ms=5000)
                self.assertEqual(result.status, status)
                self.assertEqual(result.witness, {"T": [{}]} if mismatch else None)
                # The hint is syntactically impossible, so skip the solver
                # process for it and check the full predicate exactly once.
                ask.assert_called_once()
                self.assertIs(ask.call_args.args[4], problem.preferred_branches[0])

    def test_candidate_predicate_always_excludes_unsupported_executions(self):
        script = smt.Script()
        excluded = script.fresh_constant("excluded", smt.BOOL)
        mismatch = script.fresh_constant("mismatch", smt.BOOL)
        problem = one_query(script, mismatch, exclusions=(relation_model.MismatchBranch("guard", excluded),))
        self.assertEqual(problem.candidate_predicate(smt.TRUE), smt.and_(mismatch, smt.not_(excluded)))
        self.assertEqual(problem.candidate_predicate(smt.FALSE), smt.FALSE)
        with self.assertRaisesRegex(VerificationError, "diagnostic"):
            problem.probe(problem.semantic_mismatch).candidate_predicate()

    def test_only_the_problems_own_obligations_reach_the_solver(self):
        problem = one_query(smt.Script())
        other = one_query(smt.Script())
        self.assertEqual(other.semantic_mismatch, problem.semantic_mismatch)
        with mock.patch.object(smt_process, "run_solver") as run:
            for branch in (None, other.semantic_mismatch):
                with self.subTest(branch=branch), self.assertRaisesRegex(VerificationError, "does not belong"):
                    smt_process.query_obligation(problem, "unused", (), smt_process.SolverBudget.start(1000), branch)
            run.assert_not_called()

    def test_direct_smt_preserves_check_and_model_assertions(self):
        script = smt.Script()
        flag = script.fresh_constant("live", smt.BOOL)
        problem = one_query(script, flag)
        def commands(direct):
            responses = [subprocess.CompletedProcess([], 0, text, "") for text in
                         ("sat\n", f"sat\n(({flag.atom} true))\n")]
            with mock.patch.object(smt_process, "run_solver", side_effect=responses) as run:
                answer = smt_process.query_obligation(
                    problem, "unused", (flag,), smt_process.SolverBudget.start(None),
                    problem.semantic_mismatch, direct_smt=direct)
            self.assertEqual(answer.values, {flag.atom: True})
            return [call.args[1] for call in run.call_args_list]

        prefix = "(set-option :tactic.default_tactic smt)\n"
        self.assertEqual(commands(True), [prefix + formula for formula in commands(False)])

    def test_diagnostic_model_search_can_only_supply_a_timely_complete_candidate(self):
        script = smt.Script()
        flag = script.fresh_constant("live", smt.BOOL)
        problem = one_query(script, flag)
        branch = problem.semantic_mismatch
        probe = problem.probe(branch)

        def find(response, exit_code=0, *, target=probe, late=False):
            with mock.patch.object(smt_process.time, "monotonic", return_value=0) as clock:
                def respond(*args):
                    if late:
                        clock.return_value = 10
                    return subprocess.CompletedProcess([], exit_code, response, "")

                with mock.patch.object(smt_process, "run_solver", side_effect=respond) as run:
                    answer = smt_process.query_obligation(
                        target, "unused", (flag,), smt_process.SolverBudget.start(1000), branch, search_model=True)
                    run.assert_called_once()
                    self.assertIn("(get-value", run.call_args.args[1])
                    return answer

        sat = f"sat\n(({flag.atom} true))"
        self.assertEqual(find(sat).values, {flag.atom: True})
        with self.assertRaisesRegex(SolverError, "diagnostic probe"):
            find(sat, target=problem)
        unavailable = '\n(error "line 13 column 2: model is not available")'
        for answer in (find(sat, late=True), find("unsat"), find("unknown"),
                       find("unsat" + unavailable, 1), find("unknown" + unavailable, 1)):
            self.assertEqual(answer.status, "unknown")
            self.assertEqual(answer.values, {})
            self.assertIs(answer.evidence, smt_process.QueryPhase.CHECK)
        for output in ('unsat\n(error "invalid expression")', 'sat', 'sat\n((unexpected true))',
                       'unsat\n((x true))', 'unknown\nunsat'):
            with self.subTest(output=output), self.assertRaises(SolverError):
                find(output)

    def test_only_the_requested_symbols_at_their_declared_sorts_are_accepted(self):
        script = smt.Script()
        present = script.fresh_constant("present", smt.BOOL)
        amount = script.fresh_constant("amount", smt.INT)
        problem = one_query(script)

        def check(bindings):
            responses = [subprocess.CompletedProcess([], 0, text, "") for text in
                         ("sat", f"sat\n({bindings})")]
            with mock.patch.object(smt_process, "run_solver", side_effect=responses):
                return solver.query_solver(problem, "unused", (present, amount, present))

        # A caller may need a symbol twice. Ask once and allow any response order.
        self.assertEqual(check("(v_1 (- 2)) (v_0 true)").values, {"v_0": True, "v_1": -2})
        for result, reason in (
            ("(v_0 1) (v_1 2)", "expected Bool"),
            ("(v_0 false) (v_1 true)", "expected Int"),
            ('(v_0 true) (v_1 "2")', "expected Int"),
            ("(v_0 true) (v_1 1_000)", "invalid model value"),
            ("(v_0 true) (v_1 other)", "invalid model value"),
            ("(v_0 true) (v_1 2) (v_1 3)", "duplicate"),
            ("(v_1 2)", "omitted"),
            ("(v_0 true) (v_1 2) (extra 3)", "unexpected"),
        ):
            with self.subTest(bindings=result), self.assertRaisesRegex(SolverError, reason):
                check(result)

    def test_nested_status_is_a_protocol_error(self):
        response = subprocess.CompletedProcess([], 0, "(unsat)", "")
        with mock.patch.object(smt_process, "run_solver", return_value=response):
            with self.assertRaisesRegex(SolverError, "exactly one solver status"):
                solve(one_query(smt.Script()), "unused", 2)

    def test_late_sat_cannot_confirm_a_counterexample(self):
        with mock.patch.object(smt_process.time, "monotonic", return_value=0) as clock:
            def late(*args):
                clock.return_value = 10
                return subprocess.CompletedProcess([], 0, "sat", "")

            with mock.patch.object(smt_process, "run_solver", side_effect=late):
                result = solve(one_query(smt.Script()), "unused", 2, timeout_ms=1000)
        self.assertEqual(result.status, "UNKNOWN")
        self.assertIn("deadline", result.reason)

    def test_raw_answer_rejects_unexpected_status_and_values(self):
        for status in ("misspelled", "unknown", "unsat"):
            with self.assertRaises(SolverError):
                smt_process.SolverQuery(status, {"v_0": True})

    def test_only_confirmed_solver_evidence_can_change_a_verdict(self):
        answer = smt_process.SolverQuery
        phase = smt_process.QueryPhase
        for status, evidence in (
            ("unknown", "model"), ("sat", "function_independent"),
            ("sat", phase.DOMAIN), ("unknown", phase.ALL_SCHEDULES),
            ("unsat", WitnessMethod.DISJOINT_OUTCOMES), ("unknown", WitnessMethod.FUNCTION_INDEPENDENT),
        ):
            with self.subTest(status=status, evidence=evidence), self.assertRaises(SolverError):
                answer(status, {}, evidence=evidence)
        with self.assertRaises(SolverError):
            answer("unsat", {}, witness_error_side="before")
        for evidence, method in ((phase.CHECK, ReportMethod.SMT), (phase.DOMAIN, Method.BAG)):
            with self.subTest(method=method), self.assertRaises(SolverError):
                answer("unknown", {}, evidence=evidence, in_domain=method)

    def test_verdict_boundary_rejects_unreplayed_or_misclassified_abstract_models(self):
        exact = one_query(smt.Script())
        abstract = one_query(smt.Script(), model=ModelSemantics(abstract_udf=True))
        raw = smt_process.SolverQuery("sat", {})
        replayed = replace(raw, evidence=WitnessMethod.FUNCTION_INDEPENDENT)
        disjoint = replace(raw, evidence=WitnessMethod.DISJOINT_OUTCOMES)
        for problem, answer in ((abstract, raw), (exact, replayed), (abstract, disjoint)):
            with self.subTest(answer=answer), self.assertRaisesRegex(SolverError, "does not establish"):
                solver._verdict(problem, answer, fixed_input=False)

    def test_only_the_required_witness_method_can_certify_a_candidate(self):
        # Independently enumerate which checks can complete a SAT result.
        # In particular a missing binary64 mode or overlap test must not
        # fall back to a check for ordinary uninterpreted functions.
        for udf, text, avg, omitted, binary, overlap, lists in product((False, True), repeat=7):
            model = ModelSemantics(
                semantic_mode=floating.SEMANTIC_MODE if binary else None,
                abstract_udf=udf, abstract_text=text, abstract_integral_average=avg, omitted_text_error=omitted,
            )
            direct = not any((udf, text, avg, omitted, binary, overlap))
            functions = (udf or text) and not any((avg, omitted, binary, overlap, lists))
            disjoint = binary and overlap and not any((avg, omitted, lists))
            check = model.witness_check(overlap_test=overlap, lists=lists)
            with self.subTest(model=model, overlap=overlap, lists=lists):
                self.assertEqual(check.accepts(None), direct)
                self.assertEqual(check.accepts(WitnessMethod.FUNCTION_INDEPENDENT), functions)
                self.assertEqual(check.accepts(WitnessMethod.DISJOINT_OUTCOMES), disjoint)
                self.assertEqual(check.accepts(WitnessMethod.BINARY64_GROUND), disjoint)
                self.assertEqual(check is WitnessCheck.UNAVAILABLE, not (direct or functions or disjoint))

    def test_a_replay_label_cannot_discharge_an_unsupported_obligation(self):
        for model in (ModelSemantics(abstract_integral_average=True), ModelSemantics(omitted_text_error=True),
                      ModelSemantics(semantic_mode=floating.SEMANTIC_MODE)):
            problem = one_query(smt.Script(), model=model)
            self.assertIs(problem.witness_check, WitnessCheck.UNAVAILABLE)
            problem.formula()
            for evidence in (smt_process.QueryPhase.CHECK, *WitnessMethod):
                query = smt_process.SolverQuery("sat", {}, evidence=evidence)
                with self.subTest(model=model, evidence=evidence), self.assertRaisesRegex(SolverError, "does not establish"):
                    solver._verdict(problem, query, fixed_input=False)
            diagnostic = problem.probe(problem.semantic_mismatch)
            self.assertIs(diagnostic.model, model)
            with self.assertRaisesRegex(VerificationError, "diagnostic"):
                solver._verdict(diagnostic, query, fixed_input=True)

    def test_scalar_separation_requires_the_original_two_logical_results(self):
        ordinary = one_query(smt.Script())
        self.assertIsNone(ordinary.scalar_separation)
        query = smt_process.SolverQuery("sat", {}, evidence=WitnessMethod.SCALAR_SEPARATION)
        with self.assertRaisesRegex(SolverError, "does not establish"):
            solver._verdict(ordinary, query, fixed_input=False)

    def test_model_choices_require_exact_flags_and_known_semantics(self):
        for options in (dict(abstract_text=1), dict(semantic_mode="missing"), dict(binary64_primitives=(("f", None),))):
            with self.subTest(options=options), self.assertRaises(VerificationError):
                ModelSemantics(**options)

    def test_child_budget_never_extends_a_deadline(self):
        with mock.patch.object(smt_process.time, "monotonic", return_value=0) as clock:
            budget = smt_process.SolverBudget.start(1000)
            self.assertEqual(budget.share(5, 800).remaining_ms(), 200)
            self.assertEqual(budget.share(2, 100).remaining_ms(), 100)
            clock.return_value = .9995
            self.assertIsNone(budget.share(2, 500))
            self.assertEqual(budget.share(1, 500).deadline, budget.deadline)
            clock.return_value = 1
            self.assertIsNone(budget.share(1, 500))


class SolverProtocolTest(unittest.TestCase):
    @unittest.skipUnless(SOLVER, "requires the pinned solver")
    def test_matching_a_deterministic_plan_is_exact_in_either_direction(self):
        for reverse, enabled, expected in product((False, True), (False, True), (0, 1, None)):
            script = smt.Script()
            choice = script.fresh_constant("choice", smt.INT)
            active = smt.bool_value(enabled)
            if expected is not None:
                active = smt.and_(active, smt.eq(choice, smt.int_value(expected)))

            def family(value, guard=smt.TRUE, choices=()):
                row = relation_model.Row(smt.TRUE, {"x": Value("Int64", smt.FALSE, value)})
                relation = relation_model.Relation((Column("x", "Int64", False),), (row,))
                return relation_model.RelationFamily((relation_model.Outcome(
                    guard, relation, smt.FALSE, choices=choices,
                ),))

            pair = [family(smt.ZERO), family(choice, active, (relation_model.BoundedChoice(choice, 2),))]
            if reverse:
                pair.reverse()
            mismatch = relation_model.family_mismatch(*pair, ScalarEncoder(script))
            self.assertTrue(mismatch.preferred_branches)
            self.assertFalse(mismatch.sufficient_proofs)
            item = assemble_problem(script, {}, mismatch, [], row_bound=2)
            for candidate in (item, fewer_strategies(item, canonical=True)):
                verdict = solver.query_solver(candidate, SOLVER, timeout_ms=5000)
                self.assertEqual(verdict.status, "unsat" if enabled and expected == 0 else "sat")

    @unittest.skipUnless(SOLVER, "requires the pinned solver")
    def test_schedule_agreement_is_sufficient_and_needs_two_nonempty_languages(self):
        def problem(left, right, *, excluded=False):
            script = smt.Script()

            def family(name, allowed):
                choice = script.fresh_constant(name, smt.INT)
                enabled = smt.or_(*(smt.eq(choice, smt.int_value(i)) for i in allowed))
                row = relation_model.Row(smt.TRUE, {"x": Value("Int64", smt.FALSE, choice)})
                relation = relation_model.Relation((Column("x", "Int64", False),), (row,))
                return relation_model.RelationFamily((relation_model.Outcome(
                    enabled, relation, smt.FALSE, choices=(relation_model.BoundedChoice(choice, 2),),
                ),))

            mismatch = relation_model.family_mismatch(
                family("left", left), family("right", right), ScalarEncoder(script))
            self.assertTrue(mismatch.sufficient_proofs)
            guards = [relation_model.MismatchBranch("excluded", smt.TRUE)] if excluded else []
            return assemble_problem(script, {}, mismatch, guards, row_bound=2)

        for left, right, expected in (
            ((1,), (1,), "unsat"),
            ((0, 1), (0, 1), "unsat"),  # The pair (0, 1) differs, but the languages agree.
            ((1,), (0, 1), "sat"),
            ((0, 1), (1,), "sat"),
            ((), (1,), "sat"),
            ((1,), (), "sat"),
        ):
            with self.subTest(left=left, right=right):
                item = problem(left, right)
                exact = fewer_strategies(item, proofs=0)
                self.assertEqual(item.formula(), exact.formula())
                self.assertEqual(solver.query_solver(exact, SOLVER, timeout_ms=5000).status, expected)
                result = solver.query_solver(item, SOLVER, timeout_ms=5000)
                self.assertEqual(result.status, expected)
                self.assertEqual(result.phase == "all_schedules", left == right == (1,))
                # The last exact disjunct can be false when only the
                # other direction witnesses a discrepancy. On a
                # restricted input the hint must leave that fallback.
                replayed = problem(left, right)
                pin = replayed.script.fresh_constant("pin", smt.BOOL)
                replayed.script.assert_global(pin)
                last = replayed.mismatch_branches[-1].predicate
                self.assertEqual(witness_search.restricted_schedule(replayed), smt.TRUE if last == smt.FALSE else last)
                result = solver.query_solver(replayed, SOLVER, (pin,), timeout_ms=5000)
                self.assertEqual(result.status, expected)
                if expected == "sat":
                    self.assertTrue(result.values[pin.atom])
        excluded = solver.query_solver(problem((1,), (1,), excluded=True), SOLVER, timeout_ms=5000)
        self.assertEqual((excluded.status, excluded.phase), ("unknown", "soundness"))

    def test_binary64_requires_all_pairs_not_equal_enlarged_languages(self):
        columns = (Column("x", "Int64", False),)
        family = relation_model.RelationFamily(tuple(relation_model.Outcome(
            smt.TRUE,
            relation_model.Relation(columns, (relation_model.Row(
                smt.TRUE, {"x": Value("Int64", smt.FALSE, smt.int_value(value))},
            ),)),
            smt.FALSE,
        ) for value in (0, 1)))
        exact = relation_model.family_mismatch(family, family, ScalarEncoder(smt.Script()))
        sufficient = relation_model.family_mismatch(
            family, family, ScalarEncoder(smt.Script(), semantic_mode=floating.SEMANTIC_MODE),
        )
        self.assertEqual(exact.counterexample, smt.FALSE)
        self.assertEqual(sufficient.counterexample, smt.TRUE)

    def test_binary64_candidate_is_unknown_without_requesting_a_model(self):
        script = smt.Script()
        problem = one_query(script, model=ModelSemantics(semantic_mode=floating.SEMANTIC_MODE))
        for status, expected in (("sat", "UNKNOWN"), ("unsat", "VERIFIED_BOUNDED")):
            with mock.patch.object(smt_process, "run_solver", return_value=subprocess.CompletedProcess(
                ["solver"], 0, status + "\n", "",
            )) as run:
                result = solve(problem, "solver", 2)
            self.assertEqual(result.status, expected)
            self.assertEqual(result.to_json()["semantic_mode"], floating.SEMANTIC_MODE)
            self.assertEqual(run.call_count, 1)
            self.assertNotIn("get-value", run.call_args.args[1])

    @staticmethod
    def _branch_problem(count=2, *, reverse=False):
        script = smt.Script()
        requested = script.fresh_constant("requested", smt.BOOL)
        predicates = tuple(script.fresh_constant(f"branch_{i}", smt.BOOL) for i in range(count))
        branches = tuple(relation_model.MismatchBranch(f"branch_{i}", p) for i, p in enumerate(predicates))
        preferred = None
        if reverse:
            predicates = tuple(reversed(predicates))
            preferred = tuple(relation_model.MismatchBranch(f"preferred_{i}", p) for i, p in enumerate(predicates))
        mismatch = relation_model.FamilyMismatch(branches, preferred_branches=preferred)
        return assemble_problem(script, {}, mismatch, [], row_bound=2), requested, predicates

    @staticmethod
    def _preferred_branch_problem(count=2):
        return SolverProtocolTest._branch_problem(count, reverse=True)

    @staticmethod
    def _integral_average_problem(*, excluded=True, preferred=False):
        script = smt.Script()
        exact = script.fresh_constant("semantic_mismatch", smt.BOOL)
        inexact = script.fresh_constant("integral_average_count_gt_2", smt.BOOL) if excluded else smt.FALSE
        branches = (relation_model.MismatchBranch("exact_component", exact),)
        mismatch = relation_model.FamilyMismatch(branches, preferred_branches=branches if preferred else None)
        guard = relation_model.MismatchBranch("integral_avg_count_gt_2", inexact)
        problem = assemble_problem(script, {}, mismatch, [guard], row_bound=2,
                                   model=ModelSemantics(abstract_integral_average=True))
        return problem, exact, inexact

    def test_reachable_integral_average_inexact_region_is_inconclusive(self):
        problem, _, _ = self._integral_average_problem()
        sat = subprocess.CompletedProcess(["z3"], 0, "sat\n", "")

        with mock.patch.object(smt_process, "run_solver", return_value=sat) as run:
            query = solver.query_solver(problem, "z3")

        self.assertEqual(query.status, "unknown")
        self.assertEqual(query.phase, "soundness")
        self.assertIn("model-domain exclusion is reachable", query.reason)
        run.assert_called_once()

    def test_constant_false_domain_check_skips_only_its_solver_call(self):
        problem, _, _ = self._integral_average_problem(excluded=False)
        unsat = subprocess.CompletedProcess(["z3"], 0, "unsat\n", "")
        with mock.patch.object(smt_process, "run_solver", return_value=unsat) as run:
            result = solver.query_solver(problem, "z3")
        self.assertEqual(result.status, "unsat")
        run.assert_called_once()
        self.assertEqual(run.call_args.args[1], problem.branch_formula(problem.semantic_mismatch))

    def test_unresolved_integral_average_inexact_region_is_inconclusive(self):
        problem, _, _ = self._integral_average_problem()
        unknown = subprocess.CompletedProcess(["z3"], 0, "unknown\n", "")

        with mock.patch.object(
            smt_process,
            "run_solver",
            return_value=unknown,
        ) as run:
            query = solver.query_solver(problem, "z3")

        self.assertEqual(query.status, "unknown")
        self.assertEqual(query.phase, "soundness")
        self.assertIn("could not rule out", query.reason)
        run.assert_called_once()

    def test_semantic_mismatch_is_solved_only_after_inexact_region_is_unsat(self):
        problem, exact, inexact = self._integral_average_problem()
        unsat = subprocess.CompletedProcess(["z3"], 0, "unsat\n", "")

        with mock.patch.object(
            smt_process,
            "run_solver",
            side_effect=(unsat, unsat),
        ) as run:
            query = solver.query_solver(problem, "z3")

        self.assertEqual(query.status, "unsat")
        self.assertEqual(run.call_count, 2)
        safety_formula, exact_formula = (
            call.args[1] for call in run.call_args_list
        )
        self.assertIn(f"(assert {inexact.render()})", safety_formula)
        self.assertNotIn(f"(assert {exact.render()})", safety_formula)
        self.assertIn(f"(assert {exact.render()})", exact_formula)
        self.assertNotIn(f"(assert {inexact.render()})", exact_formula)

    def test_abstract_integral_average_mismatch_requires_binary64_replay(self):
        problem, exact, _ = self._integral_average_problem()
        responses = (
            subprocess.CompletedProcess(["z3"], 0, "unsat\n", ""),
            subprocess.CompletedProcess(["z3"], 0, "sat\n", ""),
        )

        with mock.patch.object(
            smt_process,
            "run_solver",
            side_effect=responses,
        ) as run:
            query = solver.query_solver(problem, "z3", (exact,))

        self.assertEqual(query.status, "unknown")
        self.assertEqual(query.phase, "abstract")
        self.assertIn("exact binary64 replay is required", query.reason)
        self.assertEqual(run.call_count, 2)
        self.assertTrue(
            all("(get-value" not in call.args[1] for call in run.call_args_list)
        )

    def test_abstract_integral_average_branch_candidate_requires_replay(self):
        problem, _, _ = self._integral_average_problem()
        responses = (
            subprocess.CompletedProcess(["z3"], 0, "unsat\n", ""),
            subprocess.CompletedProcess(["z3"], 0, "unknown\n", ""),
            subprocess.CompletedProcess(["z3"], 0, "sat\n", ""),
        )

        with mock.patch.object(
            smt_process,
            "run_solver",
            side_effect=responses,
        ) as run:
            query = solver.query_solver(problem, "z3")

        self.assertEqual(query.status, "unknown")
        self.assertEqual(query.phase, "abstract")
        self.assertIn("exact binary64 replay is required", query.reason)
        self.assertEqual(run.call_count, 3)

    def test_preferred_portfolio_keeps_integral_average_soundness_first(self):
        problem, exact, inexact = self._integral_average_problem(preferred=True)
        responses = (
            subprocess.CompletedProcess(["z3"], 0, "unsat\n", ""),
            subprocess.CompletedProcess(["z3"], 0, "sat\n", ""),
        )

        with mock.patch.object(
            smt_process,
            "run_solver",
            side_effect=responses,
        ) as run:
            query = solver.query_solver(problem, "z3", (exact,))

        self.assertEqual(query.status, "unknown")
        self.assertEqual(query.phase, "abstract")
        formulas = [call.args[1] for call in run.call_args_list]
        self.assertIn(f"(assert {inexact.render()})", formulas[0])
        self.assertIn(f"(assert {exact.render()})", formulas[1])
        self.assertTrue(all("(get-value" not in formula for formula in formulas))

    def test_string_rank_decoder_is_exact_and_rejects_out_of_universe_values(self):
        representatives = {0: "", 1: "a", 2: "é"}
        self.assertEqual(decode_string_atom(2, representatives), "é")
        for value in (-1, 3, True, "1"):
            with self.subTest(value=value):
                with self.assertRaises(SolverError):
                    decode_string_atom(value, representatives)

    def test_emitted_complete_obligation_is_reused_by_canonical_probe(self):
        script = smt.Script()
        left = script.fresh_constant("left_mismatch", smt.BOOL)
        right = script.fresh_constant("right_mismatch", smt.BOOL)
        mismatch = relation_model.FamilyMismatch((
            relation_model.MismatchBranch("left", left),
            relation_model.MismatchBranch("right", right),
        ))
        problem = assemble_problem(script, {}, mismatch, [], row_bound=2)
        emitted = problem.formula()
        # A syntactically redundant OR must not lose the canonical identity.
        self.assertIs(script.assertions[-1], mismatch.counterexample)
        unsat = subprocess.CompletedProcess(["z3"], 0, "unsat\n", "")
        with (
            mock.patch.object(smt_render, "render_scope", side_effect=AssertionError("canonical body rebuilt")),
            mock.patch.object(smt_process, "run_solver", return_value=unsat) as run,
        ):
            query = solver.query_solver(problem, "z3")
        self.assertEqual(query.status, "unsat")
        run.assert_called_once()
        self.assertEqual(run.call_args.args[1], emitted)

    def test_finished_obligation_preserves_legacy_formula_bytes(self):
        for shape in ("false", "true", "symbol", "or", "wide_or", "and", "quantified"):
            for excluded in (False, True):
                with self.subTest(shape=shape, excluded=excluded):
                    def render(legacy):
                        script = smt.Script(timeout_ms=100)
                        values = tuple(script.fresh_constant(f"value_{i}", smt.BOOL) for i in range(40))
                        bound = smt.symbol("bound", smt.INT)
                        predicates = {
                            "false": smt.FALSE,
                            "true": smt.TRUE,
                            "symbol": values[0],
                            "or": smt.or_(values[0], values[1]),
                            "wide_or": smt.or_(*values),
                            "and": smt.and_(values[0], values[1]),
                            "quantified": smt.or_(values[0], smt.exists((bound,), smt.lt(bound, smt.ZERO))),
                        }
                        predicate = predicates[shape]
                        script.assert_global(values[2])
                        script.assert_term(smt.not_(values[3]))
                        exclusions = [relation_model.MismatchBranch("excluded", values[4])] if excluded else []
                        if legacy:
                            script.assert_obligation(smt.or_(
                                predicate,
                                smt.or_(*(branch.predicate for branch in exclusions)) if exclusions else smt.FALSE,
                            ))
                        else:
                            assemble_problem(
                                script, {},
                                relation_model.FamilyMismatch((relation_model.MismatchBranch("test", predicate),)),
                                exclusions, row_bound=2,
                            )
                        return (script.render(), script.render_branch(predicate, values[:2], timeout_ms=7))
                    self.assertEqual(render(False), render(True))

    def test_finished_obligation_keeps_exclusions_and_semantics_separate(self):
        script = smt.Script()
        left = script.fresh_constant("left_mismatch", smt.BOOL)
        right = script.fresh_constant("right_mismatch", smt.BOOL)
        excluded = script.fresh_constant("excluded", smt.BOOL)
        mismatch = relation_model.FamilyMismatch((
            relation_model.MismatchBranch("left", left),
            relation_model.MismatchBranch("right", right),
        ))
        exclusion = relation_model.MismatchBranch("excluded", excluded)
        problem = assemble_problem(script, {}, mismatch, [exclusion], row_bound=2)
        emitted = problem.formula()
        self.assertIn("(assert (or v_0 v_1 v_2))", emitted)
        unsat = subprocess.CompletedProcess(["z3"], 0, "unsat\n", "")
        with mock.patch.object(smt_process, "run_solver", return_value=unsat) as run:
            query = solver.query_solver(problem, "z3")
        self.assertEqual(query.status, "unsat")
        self.assertEqual(run.call_count, 2)
        safety_formula, semantic_formula = (call.args[1] for call in run.call_args_list)
        self.assertIn("(assert v_2)", safety_formula)
        self.assertIn("(assert (or v_0 v_1))", semantic_formula)
        self.assertNotIn("(assert (or v_0 v_1 v_2))", semantic_formula)
        self.assertEqual(problem.formula(), emitted)

    def test_canonical_unsat_can_verify_without_branch_checks(self):
        problem, _, _ = self._branch_problem(3)
        unsat = subprocess.CompletedProcess(["z3"], 0, "unsat\n", "")

        with mock.patch.object(smt_process, "run_solver", return_value=unsat) as run:
            query = solver.query_solver(problem, "z3")

        self.assertEqual(query.status, "unsat")
        run.assert_called_once()

    def test_preferred_portfolio_skips_canonical_probe(self):
        problem, _, predicates = self._preferred_branch_problem()
        sat = subprocess.CompletedProcess(["z3"], 0, "sat\n", "")

        with mock.patch.object(smt_process, "run_solver", return_value=sat) as run:
            query = solver.query_solver(problem, "z3")

        self.assertEqual(query.status, "sat")
        run.assert_called_once()
        formula = run.call_args.args[1]
        self.assertIn(f"(assert {predicates[0].render()})", formula)
        self.assertNotIn(f"(assert {predicates[1].render()})", formula)

    def test_preferred_metadata_does_not_change_canonical_formula(self):
        problem, _, _ = self._preferred_branch_problem()
        without_preferred = fewer_strategies(problem, canonical=True)

        self.assertEqual(problem.formula(), without_preferred.formula())

    def test_all_preferred_branches_must_be_unsat_to_verify(self):
        problem, _, predicates = self._preferred_branch_problem(3)
        unsat = subprocess.CompletedProcess(["z3"], 0, "unsat\n", "")

        with mock.patch.object(smt_process, "run_solver", return_value=unsat) as run:
            query = solver.query_solver(problem, "z3")

        self.assertEqual(query.status, "unsat")
        self.assertEqual(run.call_count, 3)
        for formula, predicate in zip(
            (call.args[1] for call in run.call_args_list),
            predicates,
        ):
            self.assertIn(f"(assert {predicate.render()})", formula)

    def test_preferred_sat_reuses_the_winning_branch_for_its_model(self):
        problem, requested, predicates = self._preferred_branch_problem()
        responses = (
            subprocess.CompletedProcess(["z3"], 0, "unsat\n", ""),
            subprocess.CompletedProcess(["z3"], 0, "sat\n", ""),
            subprocess.CompletedProcess(["z3"], 0, "sat\n((v_0 true))\n", ""),
        )

        with mock.patch.object(
            smt_process,
            "run_solver",
            side_effect=responses,
        ) as run:
            query = solver.query_solver(problem, "z3", (requested,))

        self.assertEqual(query.status, "sat")
        self.assertEqual(query.values, {"v_0": True})
        formulas = [call.args[1] for call in run.call_args_list]
        self.assertIn(f"(assert {predicates[0].render()})", formulas[0])
        self.assertIn(f"(assert {predicates[1].render()})", formulas[1])
        self.assertIn(f"(assert {predicates[1].render()})", formulas[2])
        self.assertNotIn("(get-value", formulas[1])
        self.assertIn("(get-value (v_0))", formulas[2])

    @staticmethod
    def _singleton_problem(*, changed=False, enabled=smt.TRUE, errors=(smt.FALSE, smt.FALSE), guard=None):
        script = smt.Script()
        value = script.fresh_constant("singleton_value", smt.INT)
        columns = (Column("x", "Int64", False),)

        def family(payload, error):
            return relation_model.RelationFamily((relation_model.Outcome(
                enabled,
                relation_model.Relation(columns, (relation_model.Row(
                    smt.TRUE, {"x": Value("Int64", smt.FALSE, payload)},
                ),)),
                error,
            ),))

        mismatch = relation_model.family_mismatch(
            family(value, errors[0]), family(smt.add(value, smt.ONE) if changed else value, errors[1]),
            ScalarEncoder(script),
        )
        guards = [] if guard is None else [relation_model.MismatchBranch("model_domain", guard(script))]
        return assemble_problem(script, {}, mismatch, guards, row_bound=2), value

    @unittest.skipUnless(SOLVER, "requires the pinned solver")
    def test_singleton_errors_are_directional_and_payloads_remain_observable(self):
        for errors, side in (((smt.TRUE, smt.FALSE), "before"), ((smt.FALSE, smt.TRUE), "after")):
            problem, _ = self._singleton_problem(errors=errors)
            self.assertEqual(problem.preferred_branches[0].witness_error_side, side)
            result = solve(problem, SOLVER, 2, 5000)
            self.assertEqual(result.status, "COUNTEREXAMPLE")
            self.assertEqual(result.to_json()["witness_error_side"], side)
            disabled, _ = self._singleton_problem(errors=errors, enabled=smt.FALSE)
            self.assertIsNone(disabled.preferred_branches)
        both, _ = self._singleton_problem(changed=True, errors=(smt.TRUE, smt.TRUE))
        self.assertEqual(solve(both, SOLVER, 2, 5000).status, "VERIFIED_BOUNDED")

    @unittest.skipUnless(SOLVER, "requires the pinned solver")
    def test_quantified_status_requires_failure_on_every_enabled_schedule(self):
        def problem(reverse=False, mixed=False):
            script = smt.Script()
            choice = script.fresh_constant("choice", smt.INT)
            status = smt.eq(choice, smt.ZERO)
            schedule = relation_model.BoundedChoice(choice, 3)
            enabled = smt.and_(*schedule.range_constraints(), smt.TRUE if mixed else status)
            row = relation_model.Row(smt.TRUE, {"x": Value("Int64", smt.FALSE, smt.ONE)})
            result = relation_model.Relation((Column("x", "Int64", False),), (row,))
            success = relation_model.Outcome(smt.TRUE, result, smt.FALSE)
            checked = relation_model.Outcome(enabled, result, status, choices=(schedule,))
            pair = (success, checked) if reverse else (checked, success)
            sides = (relation_model.RelationFamily((o,)) for o in pair)
            mismatch = relation_model.family_mismatch(*sides, ScalarEncoder(script))
            self.assertEqual(smt.status_observation(mismatch.witness_errors), "replay")
            self.assertFalse(smt.model_flags(mismatch.witness_errors))
            return assemble_problem(script, {}, mismatch, [], row_bound=2)

        for reverse, mixed in product((False, True), repeat=2):
            verdict = solve(problem(reverse, mixed), SOLVER, 2, 5000)
            self.assertEqual(verdict.status, "COUNTEREXAMPLE")
            self.assertEqual(verdict.witness_error_side, None if mixed else ("after" if reverse else "before"))
        with mock.patch.object(replay, "forced_on_input", side_effect=SolverError("diagnostic failed")):
            verdict = solve(problem(), SOLVER, 2, 5000)
            self.assertEqual(verdict.status, "COUNTEREXAMPLE")
            self.assertIsNone(verdict.witness_error_side)

    @unittest.skipUnless(SOLVER, "requires the pinned solver")
    def test_symbolic_error_split_matches_the_original_obligation(self):
        for changed in (False, True):
            script = smt.Script()
            x = script.fresh_constant("x", smt.INT)
            left_error, right_error = smt.eq(x, smt.ZERO), smt.eq(x, smt.ONE)

            def endpoint(error, value):
                row = relation_model.Row(smt.TRUE, {"x": Value("Int64", smt.FALSE, value)})
                relation = relation_model.Relation((Column("x", "Int64", False),), (row,))
                return relation_model.RelationFamily((relation_model.Outcome(smt.TRUE, relation, error),))

            m = relation_model.family_mismatch(endpoint(left_error, smt.ZERO),
                                               endpoint(right_error, smt.ONE if changed else smt.ZERO),
                                               ScalarEncoder(script))
            self.assertEqual([b.witness_error_side for b in m.preferred_branches], ["before", "after", None])
            parts = smt.or_(*(b.predicate for b in m.preferred_branches))
            check = one_query(script, smt.not_(smt.eq(m.counterexample, parts)))
            self.assertEqual(solver.query_solver(check, SOLVER, timeout_ms=5000).status, "unsat")
            # With neither error possible the third branch alone decides.
            script = smt.Script()
            self.assertEqual(script.fresh_constant("x", smt.INT), x)
            script.assert_term(smt.eq(x, smt.int_value(2)))
            problem = assemble_problem(script, {}, m, [], row_bound=2)
            result = solve(problem, SOLVER, 2, 5000)
            self.assertEqual(result.status, "COUNTEREXAMPLE" if changed else "VERIFIED_BOUNDED")
            self.assertNotIn("witness_error_side", result.to_json())

    def test_singleton_duplicate_comparison_keeps_complete_predicates(self):
        a, b = smt.symbol("selector_a", smt.BOOL), smt.symbol("selector_b", smt.BOOL)
        x, y = smt.symbol("choice_x", smt.INT), smt.symbol("choice_y", smt.INT)

        def mismatch(left, right, empty=smt.FALSE):
            predicates = (empty, smt.FALSE, left, right)
            branches = tuple(relation_model.MismatchBranch(str(i), p) for i, p in enumerate(predicates))
            return relation_model.FamilyMismatch(branches)

        # Exact structural equality accepts separate nodes, not just identity.
        original = smt.not_(a)
        duplicate = smt.not_(smt.symbol("selector_a", smt.BOOL))
        self.assertIsNot(original, duplicate)
        exact = mismatch(original, duplicate)
        self.assertEqual(comparison_proofs._preferred_singleton_mismatch_branches(exact), (exact.branches[2],))
        for left, right, empty in (
            (a, b, smt.FALSE),
            (a, a, b),
            (a, a, smt.TRUE),
            (smt.exists((x,), smt.eq(x, y)), smt.exists((y,), smt.eq(x, y)), smt.FALSE),
            (smt.exists((x,), smt.eq(x, y)), smt.forall((x,), smt.eq(x, y)), smt.FALSE),
        ):
            with self.subTest(left=left, right=right, empty=empty):
                self.assertIsNone(comparison_proofs._preferred_singleton_mismatch_branches(mismatch(left, right, empty)))
        exact = mismatch(a, a)
        self.assertIsNone(comparison_proofs._preferred_singleton_mismatch_branches(
            replace(exact, alternatives=exact.alternatives + (relation_model.MismatchBranch("extra", b),)),
        ))

    @unittest.skipUnless(SOLVER, "requires Z3 for bitwise witness search")
    def test_bit_samples_only_establish_witnesses_and_leave_other_fields_free(self):
        for required in (1, 3):
            def build(*, abstract=False):
                script = smt.Script()
                x = script.fresh_constant("x", smt.INT)
                key = script.fresh_constant("key", smt.INT)
                present = script.fresh_constant("present", smt.BOOL)
                row = relation_model.WitnessRow(present, {
                    "x": Value("Uint8", smt.FALSE, x), "key": Value("Uint8", smt.FALSE, key),
                })
                script.bit_operands.add(x)
                mask = smt.unsigned_bits("bit_and", 8, x, smt.ONE)
                predicate = smt.and_(present, smt.eq(mask, smt.ONE), smt.eq(key, smt.int_value(42)),
                                     smt.eq(x, smt.int_value(required)))
                return one_query(script, predicate, name="original", rows=1, witness={"T": (row,)},
                                 model=ModelSemantics(abstract_udf=abstract))

            problem = build()
            original = problem.formula()
            self.assertFalse(list(witness_search.exact_hints(build(abstract=True))))
            with mock.patch.object(smt_process, "query_obligation", wraps=smt_process.query_obligation) as ask:
                result = solve(problem, SOLVER, 1, 5000)
            self.assertEqual(problem.formula(), original)
            self.assertEqual(result.status, "COUNTEREXAMPLE")
            self.assertEqual(result.witness, {"T": [{"x": required, "key": 42}]})
            probes = [call.args[4].name for call in ask.call_args_list]
            self.assertEqual(probes, ["bit_input"] if required == 1 else ["bit_input"] * 3 + ["original"])

    @staticmethod
    def _division_problem(needs_two, *, count=4, abstract=False, exclusions=()):
        script = smt.Script()
        slots = tuple(relation_model.WitnessRow(
            script.fresh_constant("present", smt.BOOL),
            {"x": Value("Int64", smt.FALSE, script.fresh_constant("x", smt.INT))},
        ) for _ in range(count))
        x = slots[0].cells["x"].value
        # With one row, compare x to itself. This needs the solver to
        # rule out the sample, unlike a syntactic clash of presence flags.
        y = (smt.ite(slots[1].present, slots[1].cells["x"].value, x)
             if needs_two else smt.add(x, smt.int_value(2)))
        predicate = smt.and_(
            slots[0].present,
            smt.not_(smt.eq(smt.div(x, 2), smt.div(y, 2))),
        )
        return one_query(script, predicate, rows=count, witness={"T": slots}, name="quotients",
                         model=ModelSemantics(abstract_udf=abstract), exclusions=exclusions)

    @unittest.skipUnless(SOLVER, "requires Z3 for one-row search and full fallback")
    def test_single_row_search_cannot_prove_the_larger_bound(self):
        for needs_two in (False, True):
            problem = self._division_problem(needs_two)
            original = problem.formula()
            with mock.patch.object(smt_process, "query_obligation", wraps=smt_process.query_obligation) as ask:
                verdict = solve(problem, SOLVER, 4, 5000)
            self.assertEqual(verdict.status, "COUNTEREXAMPLE")
            self.assertEqual(ask.call_args_list[0].args[4].name, "single_row_candidate")
            self.assertEqual(problem.formula(), original)
            rows = verdict.witness["T"]
            if needs_two:
                self.assertEqual(ask.call_count, 2)
                self.assertIs(ask.call_args.args[4], problem.preferred_branches[0])
                self.assertNotEqual(rows[0]["x"] // 2, rows[1]["x"] // 2)
            else:
                self.assertEqual(len(rows), 1)
                self.assertEqual(ask.call_count, 1)

    def test_single_row_search_shares_deadline_and_respects_exclusions(self):
        problem = self._division_problem(True)
        self.assertIsNone(witness_search.single_row(self._division_problem(True, abstract=True)))
        self.assertIsNone(witness_search.single_row(self._division_problem(True, count=260)))
        unknown = subprocess.CompletedProcess(["solver"], 0, "unknown\n", "")
        unsat = subprocess.CompletedProcess(["solver"], 0, "unsat\n", "")
        # A status-only call should not materialize inputs or change the
        # scheduling of the canonical check.
        with mock.patch.object(smt_process, "run_solver", return_value=unknown) as run:
            result = solver.query_solver(problem, "solver", timeout_ms=1600)
        run.assert_called_once()
        self.assertEqual(result.status, "unknown")
        with (mock.patch.object(smt_process.time, "monotonic", return_value=100.0),
              mock.patch.object(smt_process, "run_solver", side_effect=[unknown, unsat]) as run):
            result = solver.query_solver(problem, "solver", problem.witness_values(), timeout_ms=1600)
        self.assertEqual(result.status, "unsat")
        self.assertAlmostEqual(run.call_args_list[0].args[2], 0.32)
        self.assertAlmostEqual(run.call_args_list[1].args[2], 1.6)
        exclusion = relation_model.MismatchBranch("model_domain", smt.TRUE)
        guarded = self._division_problem(True, exclusions=(exclusion,))
        with mock.patch.object(smt_process, "run_solver", return_value=unknown) as run:
            result = solver.query_solver(guarded, "solver", guarded.witness_values(), timeout_ms=1600)
        self.assertEqual(result.phase, "soundness")
        run.assert_called_once()

    def test_singleton_portfolio_uses_whole_budget_without_canonical_restart(self):
        problem, _ = self._singleton_problem(changed=True)
        self.assertEqual(len(problem.preferred_branches), 1)
        self.assertEqual(problem.mismatch_branches[2].predicate, problem.mismatch_branches[3].predicate)
        self.assertEqual(problem.formula(), fewer_strategies(problem, canonical=True).formula())
        with (mock.patch.object(smt_process.time, "monotonic", return_value=100.0),
              mock.patch.object(smt_process, "run_solver", return_value=subprocess.CompletedProcess(
                  ["solver"], 0, "unsat\n", "",
              )) as run):
            result = solver.query_solver(problem, "solver", timeout_ms=10_000)
        self.assertEqual(result.status, "unsat")
        run.assert_called_once()
        self.assertIn("(set-option :timeout 10000)", run.call_args.args[1])
        self.assertEqual(run.call_args.args[2], 10.0)

    def test_singleton_portfolio_preserves_model_domain_and_unknown(self):
        problem, _ = self._singleton_problem(changed=True)
        guarded, _ = self._singleton_problem(changed=True, guard=lambda script: smt.TRUE)
        for status in ("sat", "unknown"):
            with self.subTest(status=status):
                with mock.patch.object(smt_process, "run_solver", return_value=subprocess.CompletedProcess(
                    ["solver"], 0, status + "\n", "",
                )) as run:
                    result = solver.query_solver(guarded, "solver")
                self.assertEqual(result.status, "unknown")
                self.assertEqual(result.phase, "soundness")
                run.assert_called_once()
                self.assertIn("(assert true)", run.call_args.args[1])
        with mock.patch.object(smt_process, "run_solver", return_value=subprocess.CompletedProcess(
            ["solver"], 0, "unknown\n", "",
        )) as run:
            result = solver.query_solver(problem, "solver")
        self.assertEqual(result.status, "unknown")
        run.assert_called_once()

    def test_partial_proof_requires_an_unsat_in_domain_query(self):
        problem, _ = self._singleton_problem(changed=True, guard=lambda s: s.fresh_constant("guard_fails", smt.BOOL))
        for status in ("unknown", "unsat"):
            responses = [subprocess.CompletedProcess(["solver"], 0, v + "\n", "") for v in ("sat", status)]
            with mock.patch.object(smt_process, "run_solver", side_effect=responses) as run:
                result = solve(problem, "solver", 2)
            self.assertEqual(run.call_count, 2)
            self.assertEqual(result.status, "UNKNOWN")
            self.assertEqual(result.to_json().get("in_domain_proof_method"), "smt" if status == "unsat" else None)

    def test_singleton_portfolio_reuses_branch_for_counterexample_model(self):
        problem, value = self._singleton_problem(changed=True)
        responses = (
            subprocess.CompletedProcess(["solver"], 0, "sat\n", ""),
            subprocess.CompletedProcess(["solver"], 0, f"sat\n(({value.atom} 7))\n", ""),
        )
        with mock.patch.object(smt_process, "run_solver", side_effect=responses) as run:
            result = solver.query_solver(problem, "solver", (value,))
        self.assertEqual(result.status, "sat")
        self.assertEqual(result.values, {value.atom: 7})
        self.assertEqual(run.call_count, 2)
        formulas = [call.args[1] for call in run.call_args_list]
        self.assertNotIn("(get-value", formulas[0])
        self.assertIn(f"(get-value ({value.atom}))", formulas[1])
        self.assertEqual(formulas[0].split("(check-sat)")[0], formulas[1].split("(check-sat)")[0])

    @unittest.skipUnless(SOLVER, "requires the pinned solver")
    def test_singleton_portfolio_equivalence_mutation_and_language_totality(self):
        for changed in (False, True):
            with self.subTest(changed=changed):
                problem, value = self._singleton_problem(changed=changed)
                result = solver.query_solver(problem, SOLVER, (value,), timeout_ms=10_000)
                self.assertEqual(result.status, "sat" if changed else "unsat")
                if changed:
                    self.assertIn(value.atom, result.values)
        empty, _ = self._singleton_problem(enabled=smt.FALSE)
        self.assertIsNone(empty.preferred_branches)
        self.assertEqual(solver.query_solver(empty, SOLVER, timeout_ms=10_000).status, "sat")

    @staticmethod
    def _many_outcome_problem(count=17, *, left_count=1, changed_last=False,
                              last_enabled=True, left_enabled=True, exclusions=()):
        script = smt.Script()
        requested = script.fresh_constant('requested', smt.BOOL)
        script.assert_term(requested)
        columns = (Column('x', 'Int64', False),)

        def outcome(value, enabled):
            return relation_model.Outcome(
                smt.TRUE if enabled else smt.FALSE,
                relation_model.Relation(columns, (relation_model.Row(
                    smt.TRUE, {'x': Value('Int64', smt.FALSE, smt.int_value(value))},
                ),)),
                smt.FALSE,
            )

        left = relation_model.RelationFamily(tuple(outcome(0, left_enabled) for _ in range(left_count)))
        right = relation_model.RelationFamily(tuple(
            outcome(int(changed_last and index == count - 1), last_enabled if index == count - 1 else True)
            for index in range(count)
        ))
        mismatch = relation_model.family_mismatch(left, right, ScalarEncoder(script))
        return assemble_problem(script, {}, mismatch, exclusions, row_bound=2), requested

    @unittest.skipUnless(SOLVER, 'requires the pinned solver')
    def test_grouped_outcomes_preserve_equivalence_and_the_last_counterexample(self):
        for count in (16, 17, 24):
            for changed in (False, True):
                problem, requested = self._many_outcome_problem(count, changed_last=changed)
                with self.subTest(count=count, changed=changed):
                    self.assertIsNotNone(problem.preferred_branches)
                    result = solver.query_solver(problem, SOLVER, (requested,), timeout_ms=10_000)
                    self.assertEqual(result.status, 'sat' if changed else 'unsat')
                    if changed:
                        self.assertEqual(result.values, {requested.atom: True})

    @unittest.skipUnless(SOLVER, 'requires the pinned solver')
    def test_grouped_outcomes_ignore_only_disabled_alternatives(self):
        problem, _ = self._many_outcome_problem(changed_last=True, last_enabled=False)
        self.assertEqual(solver.query_solver(problem, SOLVER, timeout_ms=10_000).status, 'unsat')
        problem, _ = self._many_outcome_problem(left_enabled=False)
        self.assertEqual(solver.query_solver(problem, SOLVER, timeout_ms=10_000).status, 'sat')

    def test_multiple_logical_outcomes_keep_the_canonical_probe(self):
        problem, _ = self._many_outcome_problem(left_count=2)
        self.assertIsNone(problem.preferred_branches)
        with mock.patch.object(smt_process, 'run_solver', return_value=subprocess.CompletedProcess(
            ['solver'], 0, 'unsat\n', '',
        )) as run:
            self.assertEqual(solver.query_solver(problem, 'solver').status, 'unsat')
        run.assert_called_once()

    def test_grouped_outcomes_cannot_skip_the_model_domain(self):
        exclusion = relation_model.MismatchBranch('out_of_model', smt.TRUE)
        problem, _ = self._many_outcome_problem(exclusions=(exclusion,))
        with mock.patch.object(smt_process, 'run_solver', return_value=subprocess.CompletedProcess(
            ['solver'], 0, 'sat\n', '',
        )) as run:
            result = solver.query_solver(problem, 'solver')
        self.assertEqual(result.status, 'unknown')
        self.assertEqual(result.phase, 'soundness')
        run.assert_called_once()

    def test_large_obligation_stops_before_emitting_the_formula_or_starting_z3(self):
        script = smt.Script()
        predicate = smt.and_(*(script.fresh_constant("p", smt.BOOL) for _ in range(32)))
        problem = one_query(script, predicate)
        budget = smt_process.SolverBudget(1.0)
        with (mock.patch.object(smt_render, "_CHECK_INTERVAL", 8),
              mock.patch.object(smt_process.time, "monotonic", side_effect=[0, 2]),
              mock.patch.object(smt_render, "render_scope", side_effect=AssertionError("finished graph walk")),
              mock.patch.object(smt_process, "run_solver", side_effect=AssertionError("solver started"))):
            answer = smt_process.query_obligation(problem, "z3", (), budget, problem.semantic_mismatch)
        self.assertEqual(answer.status, "unknown")
        self.assertIn("deadline expired while rendering", answer.reason)
        self.assertIsNone(script._rendered_body)
        # A later export has no solver deadline. The script remains usable.
        self.assertIn(predicate.render(), problem.formula())

    def test_timing_out_while_rendering_model_flags_retains_only_the_exact_sat_answer(self):
        script = smt.Script()
        terms = tuple(script.fresh_constant("p", smt.BOOL) for _ in range(32))
        problem = one_query(script)
        now = [0]
        original = smt.Term.render_shared

        def late(flag, progress):
            now[0] = 2
            return original(flag, progress)

        sat = subprocess.CompletedProcess(["z3"], 0, "sat\n", "")
        with (mock.patch.object(smt_render, "_CHECK_INTERVAL", 8),
              mock.patch.object(smt_process.time, "monotonic", side_effect=lambda: now[0]),
              mock.patch.object(smt.Term, "render_shared", new=late),
              mock.patch.object(smt_process, "run_solver", return_value=sat) as run):
            answer = smt_process.query_obligation(
                problem, "z3", terms, smt_process.SolverBudget(1), problem.semantic_mismatch,
                witness_errors=(smt.and_(*terms), smt.FALSE),
            )
        run.assert_called_once()
        self.assertEqual(answer.status, "unknown")
        self.assertIs(answer.evidence, smt_process.QueryPhase.SAT_WITHOUT_MODEL)
        self.assertFalse(answer.values)
        self.assertIn("deadline expired while rendering its model query", answer.reason)
        verdict = solver._verdict(problem, answer, fixed_input=False)
        self.assertEqual(verdict.status, "COUNTEREXAMPLE")
        self.assertIsNone(verdict.witness)

    def test_render_time_reduces_the_solver_process_deadline(self):
        now = [100.0]
        problem = one_query(smt.Script())

        def render(branch, projection, timeout_ms, *, progress):
            self.assertIs(branch, problem.semantic_mismatch)
            self.assertFalse(projection)
            now[0] = 100.75
            return '(check-sat)'

        def run(solver, formula, timeout):
            self.assertGreater(timeout, 0)
            self.assertLessEqual(timeout, 0.25)
            return subprocess.CompletedProcess([solver], 0, 'unsat\n', '')

        with (mock.patch.object(smt_process.time, 'monotonic', side_effect=lambda: now[0]),
              mock.patch.object(type(problem), 'branch_formula', side_effect=render),
              mock.patch.object(smt_process, 'run_solver', side_effect=run)):
            budget = smt_process.SolverBudget.start(1000)
            result = smt_process.query_obligation(problem, 'z3', (), budget, problem.semantic_mismatch)
        self.assertEqual(result.status, 'unsat')

    def test_model_render_time_reduces_the_solver_process_deadline(self):
        now = [100.0]
        script = smt.Script()
        requested = (script.fresh_constant("present", smt.BOOL),)
        problem = one_query(script)

        def render(branch, projection, timeout_ms, *, progress):
            self.assertIs(branch, problem.semantic_mismatch)
            now[0] = 100.8 if projection else 100.1
            return '(check-sat)'

        calls = []

        def run(solver, formula, timeout):
            calls.append(timeout)
            if len(calls) == 1:
                now[0] = 100.2
                return subprocess.CompletedProcess([solver], 0, 'sat\n', '')
            self.assertGreater(timeout, 0)
            self.assertLessEqual(timeout, 0.200001)
            return subprocess.CompletedProcess([solver], 0, 'sat\n((v_0 true))\n', '')

        with (mock.patch.object(smt_process.time, 'monotonic', side_effect=lambda: now[0]),
              mock.patch.object(type(problem), 'branch_formula', side_effect=render),
              mock.patch.object(smt_process, 'run_solver', side_effect=run)):
            budget = smt_process.SolverBudget.start(1000)
            result = smt_process.query_obligation(problem, 'z3', requested, budget, problem.semantic_mismatch)
        self.assertEqual(result.status, 'sat')
        self.assertEqual(result.values, {'v_0': True})
        self.assertEqual(len(calls), 2)

    def test_late_unsat_cannot_escape_the_solver_deadline(self):
        now = [100.0]
        problem = one_query(smt.Script())

        def run(solver, formula, timeout):
            now[0] = 101.01
            return subprocess.CompletedProcess([solver], 0, 'unsat\n', '')

        with (mock.patch.object(smt_process.time, 'monotonic', side_effect=lambda: now[0]),
              mock.patch.object(smt_process, 'run_solver', side_effect=run)):
            budget = smt_process.SolverBudget.start(1000)
            result = smt_process.query_obligation(problem, 'z3', (), budget, problem.semantic_mismatch)
        self.assertEqual(result.status, 'unknown')
        self.assertIn('after the global solver deadline', result.reason)

    def test_preferred_portfolio_shares_one_decreasing_solver_deadline(self):
        problem, _, _ = self._preferred_branch_problem()
        unsat = subprocess.CompletedProcess(["z3"], 0, "unsat\n", "")
        tick = iter(index / 40 for index in range(40))

        with (
            mock.patch.object(smt_process.time, "monotonic", side_effect=tick),
            mock.patch.object(smt_process, "run_solver", return_value=unsat) as run,
        ):
            query = solver.query_solver(problem, "z3", timeout_ms=1000)

        self.assertEqual(query.status, "unsat")
        formulas = [call.args[1] for call in run.call_args_list]
        solver_timeouts = [
            int(
                next(
                    line
                    for line in formula.splitlines()
                    if line.startswith("(set-option :timeout ")
                ).removeprefix("(set-option :timeout ").removesuffix(")")
            )
            for formula in formulas
        ]
        process_timeouts = [call.args[2] for call in run.call_args_list]
        self.assertGreater(solver_timeouts[0], 750)
        self.assertGreater(solver_timeouts[0], solver_timeouts[1])
        self.assertGreater(process_timeouts[0], process_timeouts[1])

    def test_preferred_deadline_cannot_prove_with_an_untried_branch(self):
        problem, _, _ = self._preferred_branch_problem()
        unsat = subprocess.CompletedProcess(["z3"], 0, "unsat\n", "")
        budget = mock.Mock()
        budget.remaining_ms.side_effect = (1000, 1000, 1000, 1000, 0)
        budget.process_timeout_seconds.return_value = 6.0

        with (
            mock.patch.object(smt_process.SolverBudget, "start", return_value=budget),
            mock.patch.object(smt_process, "run_solver", return_value=unsat) as run,
        ):
            query = solver.query_solver(problem, "z3", timeout_ms=1000)

        self.assertEqual(query.status, "unknown")
        self.assertIn("deadline expired before branch 2/2", query.reason)
        run.assert_called_once()

    def test_preferred_deadline_does_not_overwrite_the_first_unknown(self):
        problem, _, _ = self._preferred_branch_problem()
        unknown = subprocess.CompletedProcess(["z3"], 0, "unknown\n", "")
        budget = mock.Mock()
        budget.remaining_ms.side_effect = (1000, 1000, 1000, 0)
        budget.process_timeout_seconds.return_value = 6.0

        with (
            mock.patch.object(smt_process.SolverBudget, "start", return_value=budget),
            mock.patch.object(smt_process, "run_solver", return_value=unknown) as run,
        ):
            query = solver.query_solver(problem, "z3", timeout_ms=1000)

        self.assertEqual(query.status, "unknown")
        self.assertIn("branch 1/2 (preferred_0): solver returned unknown", query.reason)
        self.assertNotIn("deadline expired before branch 2/2", query.reason)
        run.assert_called_once()

    def test_ordinary_portfolio_retains_canonical_first_scheduling(self):
        problem, _, predicates = self._branch_problem()
        responses = (
            subprocess.CompletedProcess(["z3"], 0, "unknown\n", ""),
            subprocess.CompletedProcess(["z3"], 0, "sat\n", ""),
        )

        with mock.patch.object(
            smt_process,
            "run_solver",
            side_effect=responses,
        ) as run:
            query = solver.query_solver(problem, "z3")

        self.assertEqual(query.status, "sat")
        formulas = [call.args[1] for call in run.call_args_list]
        self.assertNotIn(f"(assert {predicates[0].render()})", formulas[0])
        self.assertNotIn(f"(assert {predicates[1].render()})", formulas[0])
        self.assertIn(f"(assert {predicates[0].render()})", formulas[1])

    def test_all_exact_branches_must_be_unsat_after_canonical_unknown(self):
        problem, _, _ = self._branch_problem(3)
        responses = [
            subprocess.CompletedProcess(["z3"], 0, "unknown\n", ""),
            *(
                subprocess.CompletedProcess(["z3"], 0, "unsat\n", "")
                for _ in range(3)
            ),
        ]

        with mock.patch.object(smt_process, "run_solver", side_effect=responses) as run:
            query = solver.query_solver(problem, "z3")

        self.assertEqual(query.status, "unsat")
        self.assertEqual(run.call_count, 4)

    def test_later_sat_wins_after_unknown_and_reuses_its_branch_for_model(self):
        problem, requested, predicates = self._branch_problem()
        responses = [
            subprocess.CompletedProcess(["z3"], 0, "unknown\n", ""),
            subprocess.CompletedProcess(["z3"], 0, "unknown\n", ""),
            subprocess.CompletedProcess(["z3"], 0, "sat\n", ""),
            subprocess.CompletedProcess(["z3"], 0, "sat\n((v_0 true))\n", ""),
        ]

        with mock.patch.object(smt_process, "run_solver", side_effect=responses) as run:
            query = solver.query_solver(problem, "z3", (requested,))

        self.assertEqual(query.status, "sat")
        self.assertEqual(query.values, {"v_0": True})
        formulas = [call.args[1] for call in run.call_args_list]
        first_assertion = f"(assert {predicates[0].render()})"
        winning_assertion = f"(assert {predicates[1].render()})"
        self.assertNotIn(first_assertion, formulas[0])
        self.assertIn(first_assertion, formulas[1])
        self.assertNotIn(winning_assertion, formulas[1])
        self.assertIn(winning_assertion, formulas[2])
        self.assertIn(winning_assertion, formulas[3])
        self.assertNotIn(first_assertion, formulas[2])
        self.assertNotIn(first_assertion, formulas[3])
        self.assertNotIn("(get-value", formulas[2])
        self.assertIn("(get-value (v_0))", formulas[3])

    def test_unknown_branch_is_retained_after_all_other_branches_are_unsat(self):
        problem, _, _ = self._branch_problem(3)
        responses = [
            subprocess.CompletedProcess(["z3"], 0, "unknown\n", ""),
            subprocess.CompletedProcess(["z3"], 0, "unsat\n", ""),
            subprocess.CompletedProcess(["z3"], 0, "unknown\n", ""),
            subprocess.CompletedProcess(["z3"], 0, "unsat\n", ""),
        ]

        with mock.patch.object(smt_process, "run_solver", side_effect=responses) as run:
            query = solver.query_solver(problem, "z3")

        self.assertEqual(query.status, "unknown")
        self.assertIn("branch 2/3 (branch_1)", query.reason)
        self.assertEqual(run.call_count, 4)

    def test_one_predicate_needs_a_single_query(self):
        script = smt.Script()
        obligation = script.fresh_constant("obligation", smt.BOOL)
        problem = one_query(script, obligation)
        unsat = subprocess.CompletedProcess(["z3"], 0, "unsat\n", "")

        with mock.patch.object(smt_process, "run_solver", return_value=unsat) as run:
            query = solver.query_solver(problem, "z3")

        self.assertEqual(query.status, "unsat")
        run.assert_called_once()
        self.assertEqual(run.call_args.args[1], script.render())

    def test_empty_exact_branch_set_cannot_verify(self):
        with self.assertRaisesRegex(ValueError, "at least one alternative"):
            self._branch_problem(0)

    def test_empty_preferred_portfolio_cannot_verify(self):
        problem, _, _ = self._branch_problem()
        with self.assertRaisesRegex(ValueError, "preferred.*at least one branch"):
            replace(problem.comparison, preferred_branches=())

    def test_portfolio_shares_one_decreasing_solver_deadline(self):
        problem, _, _ = self._branch_problem()
        responses = [
            subprocess.CompletedProcess(["z3"], 0, "unknown\n", ""),
            subprocess.CompletedProcess(["z3"], 0, "unsat\n", ""),
            subprocess.CompletedProcess(["z3"], 0, "unsat\n", ""),
        ]
        tick = iter(index / 40 for index in range(40))

        with (
            mock.patch.object(smt_process.time, "monotonic", side_effect=tick),
            mock.patch.object(smt_process, "run_solver", side_effect=responses) as run,
        ):
            query = solver.query_solver(problem, "z3", timeout_ms=1000)

        self.assertEqual(query.status, "unsat")
        formulas = [call.args[1] for call in run.call_args_list]
        solver_timeouts = [
            int(
                next(
                    line
                    for line in formula.splitlines()
                    if line.startswith("(set-option :timeout ")
                ).removeprefix("(set-option :timeout ").removesuffix(")")
            )
            for formula in formulas
        ]
        process_timeouts = [call.args[2] for call in run.call_args_list]
        self.assertEqual(solver_timeouts[0], 750)
        self.assertGreater(solver_timeouts[1], solver_timeouts[2])
        self.assertGreater(process_timeouts[1], process_timeouts[2])

    def test_expired_global_deadline_stops_before_the_next_branch(self):
        problem, _, _ = self._branch_problem()
        responses = [
            subprocess.CompletedProcess(["z3"], 0, "unknown\n", ""),
            subprocess.CompletedProcess(["z3"], 0, "unsat\n", ""),
        ]
        clock = iter((0.0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 1.1))

        with (
            mock.patch.object(smt_process.time, "monotonic", side_effect=clock),
            mock.patch.object(smt_process, "run_solver", side_effect=responses) as run,
        ):
            query = solver.query_solver(problem, "z3", timeout_ms=1000)

        self.assertEqual(query.status, "unknown")
        self.assertIn("deadline expired before branch 2/2", query.reason)
        self.assertEqual(run.call_count, 2)

    def test_unsat_arriving_during_process_grace_cannot_verify(self):
        problem, _, _ = self._branch_problem(1)
        unsat = subprocess.CompletedProcess(["z3"], 0, "unsat\n", "")
        clock = iter((0.0, 0.1, 0.2, 0.3, 1.1, 1.2))

        with (
            mock.patch.object(smt_process.time, "monotonic", side_effect=clock),
            mock.patch.object(smt_process, "run_solver", return_value=unsat),
        ):
            query = solver.query_solver(problem, "z3", timeout_ms=1000)

        self.assertEqual(query.status, "unknown")
        self.assertIn("deadline expired before branch 1/1", query.reason)

    def test_solver_process_timeout_is_unknown(self):
        with mock.patch.object(
            smt_process,
            "run_solver",
            side_effect=smt_process.ProcessDeadlineExceeded,
        ):
            result = solve(one_query(smt.Script(), rows=0), "z3", 0)

        self.assertEqual(result.status, "UNKNOWN")
        self.assertIn("process exceeded", result.reason)

    def test_model_process_timeout_preserves_the_confirmed_counterexample(self):
        script = smt.Script()
        present = script.fresh_constant("present", smt.BOOL)
        problem = one_query(script, rows=1, witness={"A": (relation_model.WitnessRow(present, {}),)})
        sat = subprocess.CompletedProcess(["z3"], 0, "sat\n", "")

        with mock.patch.object(
            smt_process,
            "run_solver",
            side_effect=[sat, smt_process.ProcessDeadlineExceeded],
        ):
            result = solve(problem, "z3", 1)

        self.assertEqual(result.status, "COUNTEREXAMPLE")
        self.assertIsNone(result.witness)
        self.assertIn("extracting its model", result.reason)

    def test_solver_error_cannot_be_reported_as_verified(self):
        process = subprocess.CompletedProcess(
            args=["z3"],
            returncode=1,
            stdout="unsat\n",
            stderr="parser error\n",
        )
        with mock.patch.object(smt_process, "run_solver", return_value=process):
            with self.assertRaisesRegex(SolverError, "parser error"):
                solve(one_query(smt.Script(), rows=0), "z3", 0)

    def test_extra_solver_responses_cannot_be_reported_as_verified(self):
        for output in (
            "unsat\nsat\n",
            "unsat\nsuccess\n",
            'unsat\n(error\n"late")\n',
        ):
            process = subprocess.CompletedProcess(
                args=["z3"],
                returncode=0,
                stdout=output,
                stderr="",
            )
            with self.subTest(output=output):
                with mock.patch.object(smt_process, "run_solver", return_value=process):
                    with self.assertRaisesRegex(SolverError, "exactly one solver status"):
                        solve(one_query(smt.Script(), rows=0), "z3", 0)

    def test_extra_witness_response_is_rejected(self):
        with self.assertRaisesRegex(SolverError, "SAT and one get-value response"):
            smt_process._model_values(smt_process._responses("sat\n((v_0 true))\nsat\n"), ())

    def test_model_unknown_does_not_hide_solver_protocol_errors(self):
        script = smt.Script()
        requested = script.fresh_constant("requested", smt.BOOL)
        first = subprocess.CompletedProcess(["z3"], 0, "sat\n", "")
        malformed = (
            subprocess.CompletedProcess(["z3"], 1, "unknown\n", "fatal\n"),
            subprocess.CompletedProcess(["z3"], 0, "unknown\nsat\n", ""),
        )
        problem = one_query(script)
        for second in malformed:
            with self.subTest(second=second):
                with mock.patch.object(smt_process, "run_solver", side_effect=[first, second]):
                    with self.assertRaises(SolverError):
                        solver.query_solver(problem, "z3", (requested,))

    def test_model_unknown_preserves_the_confirmed_counterexample(self):
        script = smt.Script()
        present = script.fresh_constant("present", smt.BOOL)
        problem = one_query(script, rows=1, witness={"A": (relation_model.WitnessRow(present, {}),)})
        responses = [
            subprocess.CompletedProcess(["z3"], 0, "sat\n", ""),
            subprocess.CompletedProcess(
                ["z3"],
                1,
                'unknown\n(error "model is not available")\n',
                "",
            ),
        ]
        with mock.patch.object(smt_process, "run_solver", side_effect=responses):
            result = solve(problem, "z3", 1)
        self.assertEqual(result.status, "COUNTEREXAMPLE")
        self.assertIsNone(result.witness)
        self.assertIn("model", result.reason)
