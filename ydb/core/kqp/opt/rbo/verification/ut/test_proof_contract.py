"""The evidence in a verdict belongs to one comparison and input domain."""

import unittest
from dataclasses import replace
from unittest.mock import patch

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import bundle, smt, solver, verify
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bound_reports import implied_proof, sampled_witness, sweep_witness
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import (
    FunctionalDependency, KeyRowBound, TableRowBounds, at_most_rows, cap_tables_at_one, resolve_table_bounds,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.evaluation import Evaluation
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    BINARY64_SEMANTIC_MODE, Expr, Limit, Project, Projection, ResultObservation, SnapshotError, UniqueKey, ValueType,
    parse_snapshot,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.logical_algebra import input_cardinality_bound, moment_summary
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.logical_premises import GroupPremises, InitialInputs, RecordedInputs
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.logical_scalar import GuardReduction
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.logical_terms import (
    LogicalRows, LogicalTerms, OutsideAlgebra, ResultSignature,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.methods import Method, ReportMethod, WitnessMethod
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.outcomes import (
    FamilyMismatch, GuardedBranches, GuardKind, MismatchBranch, ScalarGuard, ScheduleProof,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.problem import (
    assemble_problem, diagnostic_problem, discharged_mismatch, discharged_problem,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.relation import Database, WitnessRow
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.scalar import Encoder, Value
from .test_analysis import _snapshot
from .test_join import SOLVER


def one_query(script, predicate=smt.TRUE, *, rows=2, witness=None, name="predicate", exclusions=(), **options):
    """Model a single SMT check in protocol tests through the regular comparison builder."""
    branch = MismatchBranch(name, predicate)
    mismatch = FamilyMismatch((branch,), preferred_branches=(branch,))
    return assemble_problem(script, witness or {}, mismatch, exclusions, row_bound=rows, **options)


def fewer_strategies(problem, *, canonical=False, proofs=None):
    """Test the exact fallback by omitting optional proof attempts on a fixed formula."""
    family = problem.comparison
    reduced = replace(family,
                      preferred_branches=None if canonical else family.preferred_branches,
                      sufficient_proofs=family.sufficient_proofs[:proofs])
    # A test-only alternate portfolio cannot inherit the original derivation.
    return replace(problem, _scope=replace(problem._scope, target=reduced), evidence=None)


def assert_abstract_candidate(test, problem):
    """Keep the encoding sensitive to the mutation, even when replay rejects it."""
    raw, = verify.query_diagnostic_obligations(problem, (problem.semantic_mismatch,), SOLVER, 4000)
    test.assertEqual(raw.status, "sat")
    result = verify.solve(problem, SOLVER)
    test.assertEqual(result.status, "UNKNOWN")
    test.assertIn("uninterpreted function", result.reason)
    test.assertIsNone(result.witness)
    test.assertIsNone(result.witness_error_side)


class ProofDomainTest(unittest.TestCase):
    def test_integer_range_cannot_shrink_a_unique_text_key(self):
        source = _snapshot()
        table, = source.tables
        key, = table.columns
        table = replace(table, columns=(replace(key, type="String"),), unique_keys=(UniqueKey(("k",), False),))
        source = replace(source, tables=(table,))
        one = Expr("literal", value=1, result_type="Uint64", nullable=False)
        limit = Limit("take", source.plan.root, one, None, "undefined")
        limited = replace(source, plan=replace(source.plan, nodes=(*source.plan.nodes, limit), root=limit.id))

        # A domain of size one for the key used to reduce even the explicit
        # database to one slot, hiding the second row discarded by LIMIT.
        bad = TableRowBounds(2, {}, integer_ranges={("A", "k"): (0, 0)})
        for check in (
            lambda: resolve_table_bounds(2, [], source.tables, integer_ranges=["A.k=0..0"]),
            lambda: Database(source, bad, smt.Script()),
            lambda: verify.build_transformation_pair_problem(
                source, limited, bad, observation_snapshot=source, explicit_rows=True),
            lambda: verify.build_transformation_pair_problem(
                source, source, bad, observation_snapshot=source, structural_only=True),
        ):
            with self.assertRaisesRegex(verify.VerificationError, "declared integer column"):
                check()
        good = TableRowBounds(2, {}, text_byte_limits={("A", "k"): 6})
        problem = verify.build_transformation_pair_problem(
            source, limited, good, observation_snapshot=source, explicit_rows=True)
        self.assertEqual(len(problem.witness["A"]), 2)
        if SOLVER:
            result = verify.solve(problem, SOLVER, timeout_ms=5000)
            self.assertEqual(result.status, "COUNTEREXAMPLE")
            self.assertEqual(len({row["k"] for row in result.witness["A"]}), 2)

    def test_domain_restrictions_need_the_right_columns_before_any_proof(self):
        before, after = _snapshot(), _snapshot(staged=True)
        invalid = (
            TableRowBounds(2, {"typo": 0}),
            TableRowBounds(2, {}, integer_ranges={("A", "k"): (0, 1 << 63)}),
            TableRowBounds(2, {}, integer_ranges={("A", "typo"): (0, 0)}),
            TableRowBounds(2, {}, text_byte_limits={("A", "k"): 0}),
            TableRowBounds(2, {}, decimal_abs_sums={("A", "k"): 1}),
            TableRowBounds(2, {}, dependencies=(FunctionalDependency("A", ("k",), "typo"),)),
            TableRowBounds(2, {}, key_row_bounds=(KeyRowBound("A", ("typo",), 0),)),
        )
        for bad in invalid:
            with self.subTest(bound=bad):
                with self.assertRaises(verify.VerificationError):
                    verify.build_problem(before, after, bad)
                with self.assertRaises(verify.VerificationError):
                    bundle.build_bundle_problem(((before, after),), bad, use_physical_congruence=True)
        for names in ((), ("k", "k"), "ab"):
            with self.assertRaises(ValueError):
                KeyRowBound("A", names, 2)
            with self.assertRaises(ValueError):
                FunctionalDependency("A", names, "x")

    def test_bundle_restrictions_use_the_union_of_the_input_columns(self):
        def read_column(name, staged):
            source = _snapshot(staged=staged)
            table, = source.tables
            column, = table.columns
            scan, keep = source.plan.nodes
            read, = scan.columns
            return replace(
                source,
                tables=(replace(table, columns=(replace(column, name=name),)),),
                plan=replace(source.plan, nodes=(replace(scan, columns=(replace(read, source=name),)), keep)),
            )

        pairs = tuple((read_column(name, False), read_column(name, True)) for name in ("k", "v"))
        bound = TableRowBounds(2, {}, dependencies=(FunctionalDependency("A", ("k",), "v"),),
                               key_row_bounds=(KeyRowBound("A", ("v",), 1),))
        for certified in (False, True):
            problem = bundle.build_bundle_problem(pairs, bound, use_physical_congruence=certified)
            self.assertEqual(set(problem.witness["A"][0].cells), {"k", "v"})
            if SOLVER:
                self.assertEqual(verify.solve(problem, SOLVER, timeout_ms=5000).status, "VERIFIED_BOUNDED")

    def test_identity_does_not_bypass_the_input_type_check(self):
        source = _snapshot()
        table, = source.tables
        column, = table.columns
        bad = replace(source, tables=(replace(table, columns=(replace(column, type="Uint7"),)),))
        with self.assertRaisesRegex(SnapshotError, "Uint7"):
            verify.build_transformation_pair_problem(bad, bad, 2, observation_snapshot=bad, structural_only=True)

    def test_annotations_cannot_contradict_inferred_columns_or_predicates(self):
        source = _snapshot()
        key = Expr("column", column="a.k")
        predicate = Expr("exists", (key,))

        def compare(value):
            project = Project("p", "scan", (Projection("x", value),), False)
            plan = replace(source.plan, nodes=(source.plan.nodes[0], project), root="p", output=("x",))
            item = replace(source, plan=plan)
            return verify.build_transformation_pair_problem(item, item, 2, observation_snapshot=item)

        for expr, dtype in ((key, "Int64"), (predicate, "Bool")):
            annotated = replace(expr, result_type=dtype, nullable=False)
            self.assertTrue(compare(annotated).semantic_proof)
            for metadata in (dict(result_type="String"), dict(nullable=True), dict(nullable=0)):
                with self.subTest(expr=expr.kind, metadata=metadata), self.assertRaisesRegex(SnapshotError, "inferred"):
                    compare(replace(annotated, **metadata))

    def test_equal_but_invalid_anchor_does_not_inherit_admission(self):
        source = _snapshot()
        invalid = replace(source, unordered_result=0)
        self.assertEqual(source, invalid)
        with self.assertRaisesRegex(SnapshotError, "unordered_result"):
            verify.build_transformation_pair_problem(source, source, 2, observation_snapshot=invalid)

    def test_common_mode_cannot_overwrite_an_unknown_mode(self):
        source = _snapshot()
        binary = replace(source, semantic_mode=BINARY64_SEMANTIC_MODE)
        unknown = replace(source, semantic_mode="unknown")
        for before, after, anchor in ((unknown, binary, binary), (binary, unknown, binary), (binary, source, unknown)):
            with self.subTest(before=before.semantic_mode, after=after.semantic_mode):
                with self.assertRaisesRegex(SnapshotError, "semantic_mode"):
                    verify.build_transformation_pair_problem(before, after, 2, observation_snapshot=anchor)
        with self.assertRaisesRegex(SnapshotError, "semantic_mode"):
            bundle.build_bundle_problem(((binary, _snapshot(staged=True)), (unknown, _snapshot(staged=True))), 2)

    def test_thin_observation_has_a_checked_immutable_interface(self):
        source = _snapshot()
        arguments = {"$s": ValueType("List<Optional<String>>", False)}
        anchor = ResultObservation(source.tables, source.output_schema(), False, arguments, None)
        arguments.clear()
        self.assertIn("$s", anchor.parameters)
        with self.assertRaises(TypeError):
            anchor.parameters["$s"] = ValueType("String", True)
        column, = anchor.output
        bad = (
            dict(ordered=0), dict(semantic_mode="unknown"),
            dict(output=(replace(column, nullable=int(column.nullable)),)),
            dict(output=(replace(column, type="Uint7"),)), dict(output=(column, column)),
            dict(parameters={"$s": ValueType("List<String>", True)}),
            dict(parameters={"$s": ValueType("Uint7", False)}),
            dict(parameters={"s": ValueType("String", False)}),
        )
        for changes in bad:
            with self.subTest(changes=changes), self.assertRaises(SnapshotError):
                replace(anchor, **changes)
        problem = verify.build_transformation_pair_problem(source, source, 2, observation_snapshot=anchor)
        self.assertTrue(problem.unconditional_certificate)

    def test_bundle_does_not_drop_or_join_malformed_pairs(self):
        before, after = _snapshot(), _snapshot(staged=True)
        for pairs in (((before, after, before),), ((before,), (after,)), ((before, after), ())):
            with self.subTest(sizes=tuple(map(len, pairs))):
                with self.assertRaisesRegex(verify.VerificationError, "each result requires"):
                    bundle.build_bundle_problem(pairs, 2, use_physical_congruence=True)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_early_replay_cannot_weaken_the_input_domain_or_prove_equality(self):
        source = _snapshot()
        table, = source.tables
        key, = table.columns
        # A nullable key can have at most one missing occurrence.
        unique = replace(table, columns=(replace(key, nullable=True),),
                         unique_keys=(UniqueKey(("k",), False),))
        source = replace(source, tables=(unique,))
        scan, keep = source.plan.nodes
        discard = replace(keep, predicate=replace(keep.predicate, value=False))
        changed = replace(source, plan=replace(source.plan, nodes=(scan, discard)))
        bound = TableRowBounds(2, {}, {("A", "k"): (1, 2)})
        for keys, detected in (([], False), ([None], True), ([2, None], True), ([1, 2], True),
                               ([1, 1], False), ([None, None], False), ([0], False)):
            tables = {"A": [{"k": k} for k in keys]}
            with self.subTest(keys=keys):
                original = verify.build_transformation_pair_problem(
                    source, changed, bound, 5000, observation_snapshot=source, explicit_rows=True)
                late = verify.replay_input(original, SOLVER, tables)
                with patch.object(verify, "solve_observed", wraps=solver.solve_observed) as check:
                    early = verify.replay_transformation_input(
                        source, changed, bound, SOLVER, tables, observation_snapshot=source, timeout_ms=5000)
                self.assertEqual(early.status, "COUNTEREXAMPLE" if detected else "WITNESS_NOT_REPRODUCED")
                self.assertEqual(early.status, late.status)
                if detected:
                    self.assertEqual(early.witness, tables)
                restricted = check.call_args.args[0]
                self.assertTrue(restricted.script.restricted)
                with self.assertRaisesRegex(verify.VerificationError, "extra assumptions"):
                    verify.solve(restricted, SOLVER)

    def test_early_replay_keeps_full_input_and_plan_validation(self):
        source = _snapshot()

        def replay(tables, after=source, params=None):
            return verify.replay_transformation_input(
                source, after, 1, "unused", tables, params, observation_snapshot=source)

        for invalid in ({}, {"A": [{}]}, {"A": [{"k": None}]}, {"A": [{"k": False}]},
                        {"A": [{"k": 1 << 64}]}, {"A": [{"k": 1}, {"k": 2}]}):
            with self.subTest(invalid=invalid), self.assertRaises(verify.VerificationError):
                replay(invalid)
        with self.assertRaisesRegex(verify.VerificationError, "scalar parameters"):
            replay({"A": []}, params={"unexpected": 0})
        with self.assertRaisesRegex(verify.VerificationError, "logical plans"):
            replay({"A": []}, after=_snapshot(staged=True))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_fixed_input_agreement_cannot_be_presented_as_a_general_proof(self):
        before, after = _snapshot(), _snapshot(staged=True)
        scan, keep = after.plan.nodes
        discard = replace(keep, predicate=replace(keep.predicate, value=False))
        after = replace(after, plan=replace(after.plan, nodes=(scan, discard)))

        def fresh():
            return verify.build_problem(before, after, 2, 5000)

        difference = verify.solve(fresh(), SOLVER)
        self.assertEqual(difference.status, "COUNTEREXAMPLE")
        self.assertEqual(verify.replay_input(fresh(), SOLVER, difference.witness).status, "COUNTEREXAMPLE")
        restricted = fresh()
        answer = verify.replay_input(restricted, SOLVER, {"A": []})
        self.assertEqual(answer.to_json()["status"], "WITNESS_NOT_REPRODUCED")
        self.assertEqual(verify.query_solver(restricted, SOLVER).status, "unsat")
        with self.assertRaisesRegex(verify.VerificationError, "extra assumptions"):
            verify.solve(restricted, SOLVER)
        with self.assertRaisesRegex(verify.VerificationError, "extra assumptions"):
            solver.solve_observed(restricted, SOLVER, (), 5000, fixed_input=False)
        with self.assertRaisesRegex(verify.VerificationError, "extra assumptions"):
            verify.replay_input(restricted, SOLVER, difference.witness)

    def test_arbitrary_post_construction_assumptions_only_allow_diagnostics(self):
        for operation in ("assert_global", "assert_term", "assert_choice_invariant", "register_string_term"):
            problem = verify.build_problem(_snapshot(), _snapshot(staged=True), 2)
            argument = smt.ONE if operation == "register_string_term" else smt.FALSE
            getattr(problem.script, operation)(argument)
            with self.subTest(op=operation), self.assertRaisesRegex(verify.VerificationError, "extra assumptions"):
                verify.solve(problem, "unused")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_deferred_text_caps_cannot_silently_hide_the_only_difference(self):
        source, staged = _snapshot(), _snapshot(staged=True)
        table, = source.tables
        key, = table.columns
        tables = (replace(table, columns=(replace(key, type="String"),)),)
        scan, keep = staged.plan.nodes
        literal = Expr("literal", value="abc", result_type="String", nullable=False)
        test = Expr("eq", (Expr("column", column="a.k"), literal))
        after = replace(staged.plan, nodes=(scan, replace(keep, predicate=Expr("not", (test,)))))

        def build():
            return verify.build_problem(replace(source, tables=tables), replace(staged, tables=tables, plan=after), 1)

        problem = build()
        row, = problem.witness["A"]
        cell = row.cells["k"]
        with self.assertRaises(AttributeError):
            problem.script.bounded_text_inputs.append((row.present, cell.is_null, cell.value, 1))
        result = verify.solve(problem, SOLVER, timeout_ms=5000)
        self.assertEqual(result.status, "COUNTEREXAMPLE")
        self.assertEqual(result.witness, {"A": [{"k": "abc"}]})

        restricted = build()
        row, = restricted.witness["A"]
        cell = row.cells["k"]
        restricted.script.restrict_input_text(row.present, cell.is_null, cell.value, 1)
        self.assertEqual(verify.query_solver(restricted, SOLVER, timeout_ms=5000).status, "unsat")
        with self.assertRaisesRegex(verify.VerificationError, "extra assumptions"):
            verify.solve(restricted, SOLVER)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_observing_the_same_script_twice_keeps_the_original_domain(self):
        problem = verify.build_problem(_snapshot(), _snapshot(staged=True), 2)
        assertions = problem.script.assertions
        present = problem.script.model_alias("present", problem.witness["A"][0].present)
        absent = problem.script.model_alias("absent", smt.not_(present))
        self.assertEqual(problem.script.assertions, assertions)
        for _ in range(2):
            self.assertIn(f"(define-fun {absent.atom} () Bool (not {present.atom}))", problem.formula())
            self.assertFalse(problem.script.restricted)
            self.assertEqual(verify.solve(problem, SOLVER, timeout_ms=5000).status, "VERIFIED_BOUNDED")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_trace_definition_reads_the_same_sat_model(self):
        script = smt.Script()
        source = script.fresh_constant("source", smt.INT)
        problem = one_query(script, smt.eq(source, smt.ONE))
        value = script.model_alias("increment", smt.add(source, smt.ONE))
        flag = script.model_alias("greater", smt.lt(source, value))
        query = verify.query_solver(problem, SOLVER, (source, value, flag), 5000)
        self.assertEqual(query.status, "sat")
        self.assertEqual(query.values, {source.atom: 1, value.atom: 2, flag.atom: True})
        self.assertEqual(len(script.assertions), 1)
        self.assertEqual(verify.solve(problem, SOLVER, timeout_ms=5000).status, "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_trace_definition_can_never_constrain_a_future_symbol(self):
        # A name copied from another script used to be able to create
        # x = y, y = NOT x. That could turn SAT into a proof.
        problem = one_query(smt.Script(), smt.TRUE)
        other = smt.Script()
        other.fresh_constant("unused", smt.BOOL)
        future = other.fresh_constant("future", smt.BOOL)
        before = problem.script.assertions
        left = problem.script.model_alias("first", future)
        right = problem.script.model_alias("second", smt.not_(left))
        self.assertEqual(future, right)
        self.assertEqual(problem.script.assertions, before)
        with self.assertRaises(verify.SolverError):
            verify.solve(problem, SOLVER, timeout_ms=5000)

    def test_materializing_a_certified_catalog_keeps_prior_restrictions(self):
        source = _snapshot()
        for restricted in (False, True):
            problem = verify.build_transformation_pair_problem(source, source, 2, observation_snapshot=source)
            self.assertTrue(problem.unconditional_certificate)
            if restricted:
                problem.script.assert_global(smt.FALSE)
            self.assertEqual(len(problem.witness["A"]), 2)
            self.assertEqual(problem.script.restricted, restricted)
            if restricted:
                with self.assertRaisesRegex(verify.VerificationError, "extra assumptions"):
                    verify.solve(problem, "unused")
            else:
                self.assertEqual(verify.solve(problem, "unused").status, "VERIFIED_BOUNDED")

    def test_invalid_last_row_does_not_constrain_a_reusable_comparison(self):
        problem = verify.build_problem(_snapshot(), _snapshot(staged=True), 2)
        before = problem.script.assertions
        for invalid in (False, 1 << 64, None, "1"):
            with self.subTest(value=invalid), self.assertRaises(verify.VerificationError):
                verify.replay_input(problem, "unused", {"A": [{"k": 0}, {"k": invalid}]})
            self.assertEqual(problem.script.assertions, before)
            self.assertFalse(problem.script.restricted)

    def test_only_a_database_in_the_claimed_domain_can_supply_the_residual(self):
        bound = TableRowBounds(5, {"A": 0}, {("A", "k"): (1, 7)})
        self.assertEqual(cap_tables_at_one(bound, frozenset({"A"})), bound)
        script = smt.Script()
        db = Database(_snapshot(), bound, script)
        state = Evaluation(db, Encoder(script))
        for broader in (5, replace(bound, caps={}), replace(bound, integer_ranges={})):
            with self.subTest(bound=broader), self.assertRaisesRegex(verify.VerificationError, "encoded database"):
                state.finish(discharged_mismatch(Method.BAG), broader)
        with self.assertRaisesRegex(verify.VerificationError, "encoded database"):
            state.finish(discharged_mismatch(Method.GUARDED), bound, method=Method.GUARDED, solver_row_bound=2)

    def test_no_diagnostic_or_comparison_can_mix_scripts(self):
        db = Database(_snapshot(), 2, smt.Script())
        encoder = Encoder(smt.Script())
        with self.assertRaisesRegex(verify.VerificationError, "share one script"):
            Evaluation(db, encoder)
        with self.assertRaisesRegex(verify.VerificationError, "share one script"):
            diagnostic_problem(db, encoder, MismatchBranch("diagnostic", smt.FALSE))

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
                with self.assertRaisesRegex(verify.VerificationError, "observation"):
                    replace(problem, observation_kind="bag")
                annotated = replace(problem)
                self.assertEqual(annotated.row_bound, bound)
                with self.assertRaisesRegex(TypeError, "row_bound"):
                    replace(problem, row_bound=2)
                with self.assertRaisesRegex(TypeError, "script"):
                    replace(problem, script=smt.Script())
                with patch.object(solver, "query_solver", side_effect=AssertionError("solver reached")):
                    with self.assertRaisesRegex(verify.VerificationError, "differ from the constructed problem"):
                        verify.solve(problem, "unused", 2)
        if SOLVER:
            for bound, status in ((0, "VERIFIED_BOUNDED"), (TableRowBounds(2, {"A": 0}), "VERIFIED_BOUNDED"),
                                  (2, "COUNTEREXAMPLE")):
                result = verify.solve(verify.build_problem(before, after, bound), SOLVER, timeout_ms=5000)
                self.assertEqual((result.row_bound, result.status), (bound, status))

    def test_no_copy_can_substitute_an_easier_solver_query_or_drop_witness_inputs(self):
        before, after = _snapshot(), _snapshot(staged=True)
        scan, keep = after.plan.nodes
        discard = replace(keep, predicate=replace(keep.predicate, value=False))
        after = replace(after, plan=replace(after.plan, nodes=(scan, discard)))
        never = MismatchBranch("false", smt.FALSE)
        for problem in (verify.build_problem(before, after, 2),
                        bundle.build_bundle_problem(((before, after),), 2)):
            if SOLVER:
                result = verify.solve(problem, SOLVER, timeout_ms=5000)
                self.assertEqual(result.status, "COUNTEREXAMPLE")
                self.assertTrue(result.witness["A"])
            for name, value in (
                ("preferred_branches", (never,)),
                ("semantic_mismatch", never),
                ("mismatch_branches", (never,)),
                ("sufficient_proofs", (ScheduleProof((never,)),)),
                ("witness", {}),
                ("parameters", {}),
                ("abstract_udf", False),
                ("semantic_mode", None),
                ("compared_terminal_inputs", True),
            ):
                with self.subTest(field=name), self.assertRaisesRegex(TypeError, name):
                    replace(problem, **{name: value})
            # Observation is part of the proof. Other report fields cannot
            # change any of the solver's obligations.
            with self.assertRaisesRegex(verify.VerificationError, "observation"):
                replace(problem, observation_kind="bag")
            copy = replace(problem, equivalence_condition={"test": True})
            self.assertIs(copy.comparison, problem.comparison)
            self.assertEqual(list(copy.obligations()), list(problem.obligations()))

    def test_a_structural_proof_keeps_the_full_input_contract(self):
        initial = _snapshot()
        bound = TableRowBounds(10**18, {}, integer_ranges={("A", "k"): (0, 7)})
        problem = verify.build_transformation_pair_problem(initial, initial, bound, observation_snapshot=initial)
        self.assertIsNotNone(problem.proof_method)
        self.assertEqual(verify.solve(problem, "unused").row_bound, bound)
        for other in (10**18, replace(bound, integer_ranges={}), replace(bound, default=2)):
            with self.assertRaises(verify.VerificationError):
                verify.solve(problem, "unused", other)

    def test_registered_parameters_survive_caller_mutation(self):
        script = smt.Script()
        flag = Value("Bool", smt.FALSE, script.fresh_constant("flag", smt.BOOL))
        arguments = {"$flag": flag}
        problem = discharged_problem(script, {}, Method.BAG, None, 2, parameters=arguments)
        arguments.clear()
        self.assertEqual(problem.parameters, {"$flag": flag})
        for mapping in (problem.parameters, problem.list_parameters):
            with self.assertRaises(TypeError):
                mapping["$extra"] = flag

    def test_decoded_row_projection_survives_caller_mutation(self):
        script = smt.Script()
        flag = Value("Bool", smt.FALSE, script.fresh_constant("flag", smt.BOOL))
        cells = {"flag": flag}
        row = WitnessRow(script.fresh_constant("live", smt.BOOL), cells)
        rows = [row]
        witness = {"T": rows}
        problem = one_query(script, witness=witness)
        cells.clear()
        rows.clear()
        witness.clear()
        self.assertEqual(problem.witness["T"][0].cells, {"flag": flag})
        self.assertEqual(problem.witness_values(), (row.present, flag.value))
        with self.assertRaisesRegex(ValueError, "Boolean"):
            WitnessRow(smt.ZERO, {})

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


class BoundReportTest(unittest.TestCase):
    def test_only_a_proof_can_move_down_and_its_premises_travel_with_it(self):
        proof = {"row_bound": 10, "status": "VERIFIED_BOUNDED_CONDITIONAL", "assumption": "consumer",
                 "table_row_bounds": {"A": 1, "B": 6}, "key_row_bounds": [{"table": "B", "columns": ["k"], "max": 2}]}
        smaller = implied_proof(proof, 3)
        self.assertEqual(smaller, {**proof, "row_bound": 3, "implied_by_row_bound": 10,
                                   "table_row_bounds": {"A": 1, "B": 3}})
        self.assertEqual(implied_proof(smaller, 0), implied_proof(proof, 0))
        for status in ("UNKNOWN", "UNSUPPORTED", "COUNTEREXAMPLE"):
            with self.assertRaises(verify.VerificationError):
                implied_proof({**proof, "status": status}, 2)
        for size in (True, -1, 11):
            with self.assertRaises(verify.VerificationError):
                implied_proof(proof, size)

    def test_a_sample_must_supply_a_decoded_difference_inside_the_target_domain(self):
        bound = TableRowBounds(2, {"T": 2, "P": 0}, {("T", "k"): (1, 9)})
        target = replace(bound, default=10**18, caps={"T": 3})
        for status in ("UNKNOWN", "VERIFIED_BOUNDED", "COUNTEREXAMPLE"):
            result = verify.Result(status, bound, reason="no decoded witness")
            self.assertIsNone(sampled_witness(result, target))
        mismatch = verify.Result("COUNTEREXAMPLE", bound, witness={"T": [{"k": 3}, {"k": 3}], "P": []})
        self.assertIsNone(sampled_witness(mismatch, replace(target, caps={"T": 1})))
        self.assertIsNone(sampled_witness(mismatch, replace(target, integer_ranges={})))
        report = sampled_witness(mismatch, target, sparse=True)
        self.assertEqual(report["table_row_bounds"], {"T": 3})
        self.assertEqual(report["row_bound"], 10**18)
        self.assertEqual(report["witness_table_row_bounds"], {"T": 2, "P": 0})
        self.assertEqual(report["witness_row_bound"], 2)

    def test_reuse_needs_the_same_archive_and_column_restrictions(self):
        identity = {"native_structure_sha256": [{"before": "a", "after": "b"}], "native_capture_sha256": "c",
                    "task_bound": 2, "observation_kind": "bag", "max_text_bytes": [{"table": "T", "column": "k", "max": 1}]}
        candidate = {**identity, "status": "COUNTEREXAMPLE", "row_bound": 2, "witness": {"T": [{"k": "a"}]}}
        target = {**identity, "status": "UNKNOWN", "row_bound": 5}
        required = frozenset({"max_text_bytes"})
        self.assertEqual(sweep_witness(candidate, target, required), {**candidate, "row_bound": 5, "witness_row_bound": 2})
        self.assertIsNone(sweep_witness(candidate | {"witness": None}, target, required))
        for field in ("native_capture_sha256", "native_structure_sha256", "max_text_bytes"):
            other = {k: v for k, v in target.items() if k != field}
            self.assertIsNone(sweep_witness(candidate, other, required))
        for change in ({"row_bound": 1}, {"status": "VERIFIED_BOUNDED"}, {"task_bound": 1},
                       {"observation_kind": "sequence"}, {"table_row_bounds": {"T": 0}},
                       {"native_structure_sha256": [{"before": "a", "after": "d"}]},
                       {"native_capture_sha256": "d"}, {"max_text_bytes": []}):
            with self.subTest(change=change):
                self.assertIsNone(sweep_witness(candidate, target | change, required))
        self.assertIsNone(sweep_witness(candidate, target, required | {"integer_ranges"}))


class LogicalSignatureTest(unittest.TestCase):
    def test_only_term_identity_crosses_plan_boundaries(self):
        names = {}

        def intern(key):
            return names.setdefault(key, len(names))

        first, second = (LogicalTerms(intern, True, None) for _ in range(2))
        value = Expr("literal", result_type="Int64", nullable=False, value=9)
        identifier = first.scalar(value, {})
        self.assertNotIn(identifier, second.conditions.literals)
        self.assertEqual(second.scalar(value, {}), identifier)
        first.counts.field_domain_sizes[identifier] = 1
        first.text.stored[identifier] = 3
        self.assertNotIn(identifier, second.counts.field_domain_sizes)
        self.assertNotIn(identifier, second.text.stored)

    def test_candidate_cannot_create_or_extend_input_premises(self):
        from .test_integral_average import snapshot

        plan = parse_snapshot(snapshot("Int64", True, grouped=True, binary64=True))
        nodes = plan.plan.node_map()
        group = nodes[plan.plan.root]
        source = LogicalRows(frozenset({1}), frozenset({2}), {"k": 3, "v": 4}, 100)
        keys = frozenset({3})

        initial = InitialInputs(group_limit=2, exact_averages=True, bounded_concats=True)
        empty = initial.freeze()
        args = plan, nodes, group, source, keys
        expected = GroupPremises(2, frozenset({"avg"}))
        self.assertEqual(initial.group(*args), expected)
        self.assertTrue(initial.bounded_concat(17))
        recorded = initial.freeze()
        self.assertEqual(recorded.group(*args), expected)
        self.assertTrue(recorded.bounded_concat(17))
        self.assertEqual(empty.group(*args), GroupPremises())
        with self.assertRaises(OutsideAlgebra):
            empty.bounded_concat(17)
        self.assertFalse(RecordedInputs().bounded_concat(17))

        # A different argument can inherit the cardinality bound alone.
        changed = replace(source, columns={"k": 3, "v": 5})
        self.assertEqual(recorded.group(plan, nodes, group, changed, keys), GroupPremises(2))
        trait, = group.aggregates
        distinct = replace(group, aggregates=(replace(trait, distinct=True),))
        self.assertEqual(recorded.group(plan, nodes, distinct, source, keys), GroupPremises(2))
        for rows, by in ((replace(source, predicates=frozenset()), keys), (source, frozenset())):
            self.assertEqual(recorded.group(plan, nodes, group, rows, by), GroupPremises())
        for invalid in (-1, True, 0.5):
            with self.assertRaisesRegex(verify.VerificationError, "nonnegative integer"):
                InitialInputs(group_limit=invalid)

    def test_producer_facts_belong_to_one_node_and_one_question(self):
        from .test_integral_average import snapshot

        plan = parse_snapshot(snapshot("Int64", True, grouped=True, binary64=True))
        side = ValidatedPlan(plan)
        scan, group = plan.plan.nodes
        self.assertEqual(moment_summary(side, group, 2).unstable, frozenset())
        self.assertIsNone(moment_summary(side, replace(group, keys=()), 2))
        with self.assertRaisesRegex(ValueError, "checked prefix or a grouping tuple"):
            input_cardinality_bound(plan, scan.id, 2, side.schemas, checked_columns=("v",), group_columns=("k",))

    def test_signature_includes_multiplicity_predicates_errors_order_and_slice(self):
        signature = ResultSignature(frozenset({1}), frozenset({2}), (3, 4), frozenset({5}), None, None)
        self.assertEqual(signature.observation, "bag")
        for field, change in (
            ("factors", frozenset({1, 6})), ("predicates", frozenset()),
            ("output", (4, 3)), ("scalar_errors", frozenset()),
            ("order", ((3, True, True, None),)), ("limit", (6, None)),
        ):
            other = signature._replace(**{field: change})
            with self.subTest(field=field):
                self.assertNotEqual(signature, other)
                self.assertEqual(other.observation, "sequence" if field == "order" else "bag")


class ScalarGuardTest(unittest.TestCase):
    def test_only_a_logical_count_can_turn_into_one_residual(self):
        guard = ScalarGuard("before", "lookup")
        failure = MismatchBranch("count", smt.TRUE, scalar_guard=guard)
        nested = replace(failure, scalar_guard=ScalarGuard("before", None))
        for invalid in (nested, replace(failure, scalar_guard=None)):
            with self.assertRaisesRegex(ValueError, "logical producer"):
                invalid.unread_failure(smt.FALSE)
        for paged, kind in ((False, GuardKind.UNPROBED), (True, GuardKind.UNREAD_PAGE)):
            unused = failure.unread_failure(smt.FALSE, paged=paged)
            self.assertEqual(unused.scalar_guard, replace(guard, kind=kind))
            self.assertEqual(unused.predicate, smt.TRUE)
            self.assertEqual(failure.unread_failure(smt.TRUE, paged=paged).predicate, smt.FALSE)
            with self.assertRaisesRegex(ValueError, "logical producer"):
                unused.unread_failure(smt.TRUE)
            with self.assertRaisesRegex(ValueError, "logical producer"):
                ScalarGuard("before", None, kind)

    def test_small_support_must_cover_the_exact_side_node_and_condition(self):
        for kind in GuardKind:
            site = ScalarGuard("after", "lookup", kind)
            reduction = GuardReduction(2, frozenset({site}))
            branch = MismatchBranch("count", smt.TRUE, scalar_guard=site)
            self.assertTrue(reduction.covers([branch]))
            for other in (None, replace(site, side="before"), replace(site, node="other"),
                          *(replace(site, kind=k) for k in GuardKind if k != kind)):
                self.assertFalse(reduction.covers([replace(branch, scalar_guard=other)]))
            self.assertFalse(reduction.covers([branch, branch]))
            self.assertFalse(reduction.covers([]))
        raw = ScalarGuard("after", "lookup")
        for invalid in (set(), {ScalarGuard("after", None)}, {raw, replace(raw, kind=GuardKind.UNPROBED)}):
            with self.assertRaisesRegex(ValueError, "exactly one"):
                GuardReduction(2, frozenset(invalid))

    def test_a_domain_exclusion_is_never_an_error_witness(self):
        with self.assertRaisesRegex(ValueError, "Boolean"):
            MismatchBranch("bad predicate", smt.ONE)
        with self.assertRaisesRegex(ValueError, "cannot certify"):
            MismatchBranch("bad data", smt.TRUE, "outside domain", witness_error_side="after")
        with self.assertRaisesRegex(ValueError, "cannot certify"):
            MismatchBranch("count", smt.TRUE, scalar_guard=ScalarGuard("before", None), witness_error_side="before")
        with self.assertRaisesRegex(ValueError, "invalid scalar guard"):
            ScalarGuard("other", "lookup")
        with self.assertRaisesRegex(ValueError, "invalid scalar guard"):
            ScalarGuard("after", "lookup", "producer_count")


class ProofEvidenceTest(unittest.TestCase):
    def test_derivation_rejects_malformed_and_mutable_facts(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.evidence import Step

        for facts in ([("k", 1)], ((),), (("k",),), (([], True),), (("", 1),),
                      (("k", 1), ("k", 2)), (("k", ["x"]),), (("k", ("x", 1)),)):
            with self.subTest(facts=facts), self.assertRaises(verify.VerificationError):
                Step("keys", facts=facts)
        node = Step("keys", facts=(("columns", ("x", "y")),))
        record = node.to_json()
        record["facts"]["columns"].clear()
        self.assertEqual(node.to_json()["facts"]["columns"], ["x", "y"])

    def test_derivation_is_bound_to_the_actual_pair_anchor_and_domain(self):
        before, after, anchor = _snapshot(), _snapshot(), _snapshot()
        limit = TableRowBounds(8, {"A": 3}, {("A", "k"): (1, 4)})
        problem = verify.build_transformation_pair_problem(before, after, limit, observation_snapshot=anchor)
        evidence = problem.evidence
        self.assertEqual(evidence.origin, "structural")
        pair = ((before, after),)
        evidence.require(pair, limit, anchor)
        for peers in ((), pair * 2, ((after, before),), ((replace(before), after),),
                      ((before, replace(after)),), ((before, replace(after, unordered_result=True)),)):
            with self.assertRaisesRegex(verify.VerificationError, "ordered inputs"):
                evidence.require(peers, limit, anchor)
        for other in (None, before, replace(anchor), replace(anchor, unordered_result=True)):
            with self.assertRaisesRegex(verify.VerificationError, "observation"):
                evidence.require(pair, limit, other)
        for bound in (8, 2, True, replace(limit, caps={}), replace(limit, integer_ranges={})):
            with self.assertRaises(verify.VerificationError):
                evidence.require(pair, bound, anchor)
        with self.assertRaisesRegex(verify.VerificationError, "observation"):
            replace(problem, observation_kind="sequence")
        other = verify.build_transformation_pair_problem(before, after, limit, observation_snapshot=anchor)
        with self.assertRaisesRegex(verify.VerificationError, "different obligation"):
            replace(other, evidence=evidence)
        with self.assertRaisesRegex(verify.VerificationError, "different obligation"):
            replace(problem, _scope=replace(problem._scope, row_bound=8))
        with self.assertRaises(verify.VerificationError):
            problem.record(pair, evidence.conclusion)
        self.assertIsNone(problem.probe(problem.semantic_mismatch).evidence)
        report = evidence.to_json()
        self.assertEqual(report["bounds"]["table_row_bounds"], {"A": 3})
        self.assertEqual(report["residual_obligations"], [])
        self.assertEqual(report["observation_ir_sha256"], report["inputs"][0]["before_ir_sha256"])
        report["bounds"].clear()
        self.assertEqual(evidence.to_json(), other.evidence.to_json())

    def test_inheritance_does_not_change_the_evidence_or_report_a_second_check(self):
        before, after = _snapshot(), _snapshot()
        problem = verify.build_transformation_pair_problem(before, after, 20, observation_snapshot=before)
        proof = dict(row_bound=20, status="VERIFIED_BOUNDED", proof_origin=problem.evidence.origin,
                     proof_evidence=problem.evidence.to_json())
        smaller = implied_proof(implied_proof(proof, 10), 2)
        self.assertEqual(smaller["proof_origin"], "inherited")
        self.assertEqual(smaller["inherited_origin"], "structural")
        self.assertEqual(smaller["implied_by_row_bound"], 20)
        self.assertEqual(smaller["proof_evidence"]["bounds"]["row_bound"], 20)
        self.assertEqual(smaller, implied_proof(proof, 2))
        self.assertEqual(proof["proof_origin"], "structural")

    def test_derived_proof_keeps_exclusions_and_names_the_remaining_solver_goal(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.evidence import step
        exclusion = MismatchBranch("guard", smt.TRUE, "unproved cardinality")
        mismatch = discharged_mismatch(Method.GUARDED)
        problem = assemble_problem(smt.Script(), {}, mismatch, [exclusion], row_bound=2, method=Method.GUARDED)
        proof = problem.record(((_snapshot(), _snapshot()),), step(Method.GUARDED.code))
        self.assertEqual(proof.evidence.origin, "reduction_and_smt")
        self.assertEqual(proof.evidence.to_json()["residual_obligations"],
                         [{"name": "guard", "reason": "unproved cardinality"}])

    def test_exact_mismatch_has_one_immutable_source(self):
        gate = smt.symbol("gate", smt.BOOL)
        first = MismatchBranch("one", smt.symbol("a", smt.BOOL))
        second = MismatchBranch("two", smt.symbol("b", smt.BOOL), witness_error_side="before")
        terms = [second]
        cases = [first, GuardedBranches(gate, terms)]
        mismatch = FamilyMismatch(cases)
        self.assertEqual(mismatch.counterexample, smt.or_(first.predicate, smt.and_(gate, second.predicate)))
        terms.clear()
        cases.clear()
        self.assertEqual(mismatch.branches, (first, replace(second, predicate=smt.and_(gate, second.predicate))))
        with self.assertRaisesRegex(TypeError, "counterexample"):
            replace(mismatch, counterexample=smt.FALSE)
        with self.assertRaisesRegex(TypeError, "branches"):
            replace(mismatch, branches=(first,))

        domain = MismatchBranch("outside", smt.TRUE, "assumption violation")
        for constructor in (
            lambda: FamilyMismatch(()),
            lambda: FamilyMismatch((domain,)),
            lambda: FamilyMismatch((first,), preferred_branches=()),
            lambda: FamilyMismatch((first,), preferred_branches=(domain,)),
            lambda: FamilyMismatch((first,), sufficient_proofs=(first,)),
            lambda: FamilyMismatch((first,), witness_errors=(smt.FALSE,)),
            lambda: FamilyMismatch((first,), witness_errors=(smt.FALSE, smt.ONE)),
            lambda: FamilyMismatch((first,), disjointness_blocker=smt.ONE),
            lambda: ScheduleProof((first,), (domain,)),
            lambda: ScheduleProof((first,), abstract_residual=second),
            lambda: GuardedBranches(smt.ONE, (first,)),
            lambda: GuardedBranches(gate, ()),
            lambda: GuardedBranches(gate, (domain,)),
        ):
            with self.assertRaises(ValueError):
                constructor()

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_expanded_mismatch_agrees_with_the_factored_boolean_formula(self):
        script = smt.Script()
        missing, enabled, left, right = (script.fresh_constant(k, smt.BOOL)
                                         for k in ("empty", "enabled", "left", "right"))
        match = FamilyMismatch((
            MismatchBranch("empty", missing),
            GuardedBranches(enabled, (MismatchBranch("left", left), MismatchBranch("right", right))),
        ))
        expected = smt.or_(missing, smt.and_(enabled, smt.or_(left, right)))
        expanded = smt.or_(*(b.predicate for b in match.branches))
        changed = smt.or_(
            smt.not_(smt.eq(expected, match.counterexample)),
            smt.not_(smt.eq(expected, expanded)),
        )
        self.assertEqual(verify.query_solver(one_query(script, changed), SOLVER, timeout_ms=3000).status, "unsat")

    def test_verdict_cannot_hide_or_mislabel_evidence(self):
        for status, fields in (
            ("VERIFIED", {}),
            ("COUNTEREXAMPLE", {}),
            ("COUNTEREXAMPLE", {"witness": {"T": [{}, {}, {}]}}),
            ("COUNTEREXAMPLE", {"witness": {}, "witness_method": WitnessMethod.DISJOINT_OUTCOMES.code}),
            ("COUNTEREXAMPLE", {"witness": {}, "input_semantic_mode": BINARY64_SEMANTIC_MODE}),
            ("VERIFIED_BOUNDED", {"task_bound": 3}),
            ("VERIFIED_BOUNDED", {"semantic_mode": "unknown"}),
            ("VERIFIED_BOUNDED", {"witness": {}}),
            ("VERIFIED_BOUNDED", {"in_domain_proof_method": Method.GUARDED.code}),
            ("UNKNOWN", {"witness_error_side": "before"}),
            ("UNKNOWN", {"witness_routing": "symbolic_tasks"}),
            ("COUNTEREXAMPLE", {"witness": {}, "witness_routing": "guessed"}),
            ("COUNTEREXAMPLE", {"witness": {}, "witness_routing": "symbolic_tasks",
                                "witness_method": "function_independent"}),
            ("COUNTEREXAMPLE", {"witness": {}, "witness_method": Method.BAG.code}),
            ("COUNTEREXAMPLE", {"witness": {}, "parameters": {"$x": 1}, "parameter_types": {}}),
        ):
            with self.subTest(status=status, fields=fields), self.assertRaises(verify.VerificationError):
                verify.Result(status, 2, **fields)
        with self.assertRaisesRegex(verify.VerificationError, "declared table bounds"):
            verify.Result("COUNTEREXAMPLE", TableRowBounds(2, {"T": 0}), witness={"T": [{}]})

    def test_no_diagnostic_or_replay_label_can_complete_a_certificate(self):
        for label in (*ReportMethod, *WitnessMethod):
            with self.subTest(label=label), self.assertRaises(verify.VerificationError):
                assemble_problem(smt.Script(), {}, discharged_mismatch(Method.BAG), [], row_bound=2, method=label)

    def test_only_a_checked_method_can_discharge_the_result(self):
        codes = [method.code for method in (*Method, *ReportMethod, *WitnessMethod)]
        self.assertEqual(len(codes), len(set(codes)))
        for method in Method:
            if method.support_rows is not None:
                continue
            with self.subTest(method=method):
                problem = discharged_problem(smt.Script(), {}, method, None, 2)
                self.assertEqual(problem.proof_method, method.code)
                self.assertTrue(problem.unconditional_certificate)
                self.assertEqual(verify.solve(problem, "unused").status, "VERIFIED_BOUNDED")
                with self.assertRaises(verify.VerificationError):
                    assemble_problem(smt.Script(), {}, discharged_mismatch(method), [], row_bound=2, method=method.code)
                with self.assertRaisesRegex(TypeError, "method"):
                    replace(problem, method=Method.BAG)
                with self.assertRaisesRegex(TypeError, "semantic_mismatch"):
                    replace(problem, semantic_mismatch=MismatchBranch("reachable", smt.TRUE))
                with self.assertRaisesRegex(verify.VerificationError, "semantic mismatch"):
                    one_query(smt.Script(), smt.TRUE, method=method)

    def test_smaller_check_needs_a_lifting_argument_and_an_smt_result(self):
        branch = MismatchBranch("different", smt.TRUE)
        mismatch = FamilyMismatch((branch,))

        def build(method, slots):
            return assemble_problem(smt.Script(), {}, mismatch, [], row_bound=10, method=method, solver_row_bound=slots)

        with self.assertRaisesRegex(verify.VerificationError, "lifting argument"):
            build(None, 1)
        with self.assertRaisesRegex(verify.VerificationError, "total row expressions"):
            guard = MismatchBranch("guard", smt.TRUE, "scalar cardinality")
            assemble_problem(smt.Script(), {}, mismatch, [guard], row_bound=10,
                             method=Method.JOIN_SUPPORT, solver_row_bound=2)
        for method, size in ((Method.SINGLE_ROW_ORDERED, 1), (Method.SINGLE_ROW_BAG, 1), (Method.JOIN_SUPPORT, 2)):
            for wrong in (None, 0, 3 - size, 3, 10, True):
                with self.subTest(bound=wrong), self.assertRaises(verify.VerificationError):
                    build(method, wrong)
            lifted = build(method, size)
            with self.assertRaisesRegex(TypeError, "solver_row_bound"):
                replace(lifted, solver_row_bound=None)
            self.assertFalse(lifted.semantic_proof)
            if SOLVER:
                self.assertEqual(verify.solve(lifted, SOLVER, timeout_ms=5000).status, "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_a_result_proof_cannot_discharge_a_domain_exclusion(self):
        for reachable, expected in ((smt.TRUE, "UNKNOWN"), (smt.FALSE, "VERIFIED_BOUNDED")):
            guard = MismatchBranch("guard", reachable, "scalar cardinality")
            problem = assemble_problem(smt.Script(), {}, discharged_mismatch(Method.GUARDED), [guard],
                                       row_bound=10, method=Method.GUARDED, solver_row_bound=2)
            self.assertTrue(problem.semantic_proof)
            self.assertFalse(problem.unconditional_certificate)
            with self.assertRaisesRegex(TypeError, "soundness_exclusions"):
                replace(problem, soundness_exclusions=())
            self.assertEqual(verify.solve(problem, SOLVER, timeout_ms=5000).status, expected)

    def test_diagnostic_exports_only_its_own_predicate(self):
        exclusion = MismatchBranch("guard", smt.FALSE, "may be unreachable")
        full = assemble_problem(smt.Script(), {}, discharged_mismatch(Method.GUARDED), [exclusion],
                                row_bound=10, method=Method.GUARDED, solver_row_bound=2)
        check = MismatchBranch("reachable", smt.TRUE)
        probe = full.probe(check)
        self.assertEqual(list(probe.obligations()), [check])
        self.assertIsNone(probe.solver_row_bound)
        self.assertIn("(assert false)", full.formula())
        self.assertIn("(assert true)", probe.formula())
        self.assertEqual(probe.formula(), probe.branch_formula(check))
        with self.assertRaisesRegex(verify.VerificationError, "does not belong"):
            probe.branch_formula(exclusion)
        with self.assertRaisesRegex(TypeError, "mismatch_branches"):
            replace(probe, mismatch_branches=full.mismatch_branches)
        with self.assertRaisesRegex(verify.VerificationError, "one predicate"):
            full.probe(full.comparison)
        with self.assertRaisesRegex(verify.VerificationError, "complete mismatch"):
            assemble_problem(smt.Script(), {}, check, [], row_bound=2)
        with self.assertRaisesRegex(verify.VerificationError, "exclusion"):
            invalid = MismatchBranch("before_failed", smt.TRUE, witness_error_side="before")
            one_query(smt.Script(), exclusions=[invalid])

    def test_diagnostics_cannot_issue_verdicts_even_when_their_formula_is_false(self):
        check = MismatchBranch("impossible_example", smt.FALSE)
        script = smt.Script()
        diagnostic = diagnostic_problem(Database(_snapshot(), 2, script), Encoder(script), check)
        full = discharged_problem(smt.Script(), {}, Method.BAG, None, 2)
        for probe in (diagnostic, full.probe(check)):
            self.assertIsNone(probe.method)
            with self.assertRaisesRegex(TypeError, "diagnostic_only"):
                replace(probe, diagnostic_only=False)
            for solve in (verify.solve, verify.query_solver):
                with self.assertRaisesRegex(verify.VerificationError, "no equivalence verdict"):
                    solve(replace(probe, observation_kind="bag"), "unused")
            if SOLVER:
                answer, = verify.query_diagnostic_obligations(probe, [check], SOLVER, 5000)
                self.assertEqual(answer.status, "unsat")
