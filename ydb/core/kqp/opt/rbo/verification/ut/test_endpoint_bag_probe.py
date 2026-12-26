"""Tiny independent bag oracle and checks of the public verification paths."""

from collections import Counter
from dataclasses import replace
from itertools import product
from types import SimpleNamespace
import unittest
from unittest.mock import Mock, patch

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import family_comparison, relation as rel, smt, verify
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import Column
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.scalar import Encoder, Value


def constant(value):
    return smt.bool_value(value) if type(value) is bool else smt.int_value(value)


def evaluate(term, assignment):
    """Interpret the emitted terms without Z3 or the verifier's equality helpers."""
    if term.operation in {"int", "bool"}:
        return term.atom
    if term.operation == "symbol":
        return assignment[term.atom]
    args = [evaluate(arg, assignment) for arg in term.arguments]
    if term.operation == "and":
        return all(args)
    if term.operation == "or":
        return any(args)
    if term.operation == "not":
        return not args[0]
    if term.operation == "=":
        return args[0] == args[1]
    if term.operation == "ite":
        return args[1] if args[0] else args[2]
    if term.operation == "+":
        return sum(args)
    raise AssertionError(term.operation)


def scalar():
    return Encoder(smt.Script())


def family(rows, types=("Int32",), present=None, names=None):
    names = names or tuple(f"c{i}" for i in range(len(types)))
    columns = tuple(Column(name, typ, True) for name, typ in zip(names, types))
    modeled = tuple(rel.Row(
        constant(True if present is None else present[index]),
        {name: Value(typ, constant(value is None), constant(False if typ == "Bool" else 999)
                     if value is None else constant(value))
         for name, typ, value in zip(names, types, row)},
    ) for index, row in enumerate(rows))
    return rel.RelationFamily((rel.Outcome(smt.TRUE, rel.Relation(columns, modeled), smt.FALSE),))


def assign_probe(encoder, values, types=None):
    by_hint = {
        f"endpoint_bag_probe:{i}:{part}": value
        for i, item in enumerate(values)
        for part, value in (
            ("null", item is None),
            ("value", (False if types and types[i] == "Bool" else 999) if item is None else item),
        )
    }
    return {d.name: by_hint[d.hint] for d in encoder.script.declarations}


class EndpointBagProbeTests(unittest.TestCase):
    def setUp(self):
        threshold = patch.object(family_comparison, "_MIN_ENDPOINT_BAG_COMPARISON_PAIRS", 0)
        threshold.start()
        self.addCleanup(threshold.stop)

    def assert_projection(self, left, right, types, probes, left_present=None, right_present=None):
        enc = scalar()
        result = family_comparison.endpoint_bag_mismatch(
            family(left, types, left_present), family(right, types, right_present), enc)
        self.assertIsNotNone(result)
        observed = []
        for probe in product(probes, repeat=len(types)):
            observed.append(evaluate(result.counterexample, assign_probe(enc, probe, types)))
        lbag = Counter(row for i, row in enumerate(left) if left_present is None or left_present[i])
        rbag = Counter(row for i, row in enumerate(right) if right_present is None or right_present[i])
        self.assertEqual(any(observed), lbag != rbag, (left, right))
        if any(observed):
            # Projecting any satisfying probe drops only the private tuple;
            # the original source rows still form an actual unequal bag pair.
            self.assertNotEqual(lbag, rbag)

    def test_exhaustive_nullable_bags_with_duplicates(self):
        bags = [tuple((v,) for v in values)
                for n in range(4) for values in product((None, 0, 1), repeat=n)]
        for left, right in product(bags, repeat=2):
            self.assert_projection(left, right, ("Int32",), (None, 0, 1, 98765))

    def test_presence_masks_do_not_leak_absent_payloads(self):
        rows = [((a,), (b,)) for a, b in product((None, 0, 1), repeat=2)]
        masks = tuple(product((False, True), repeat=2))
        for left, right in product(rows, repeat=2):
            for lm, rm in product(masks, repeat=2):
                self.assert_projection(left, right, ("Int32",), (None, 0, 1, -77), lm, rm)

    def test_correlated_multicolumn_tuples(self):
        domain = ((None, 0), (0, None), (0, 0), (1, 1))
        bags = [tuple(values) for n in range(3) for values in product(domain, repeat=n)]
        for left, right in product(bags, repeat=2):
            self.assert_projection(left, right, ("Int32", "Int32"), (None, 0, 1, 9999))
        self.assert_projection(((0, 0), (1, 1)), ((0, 1), (1, 0)),
                               ("Int32", "Int32"), (None, 0, 1, 9999))

    def test_decimal_raw_nan_infinities_and_null(self):
        infinity = 10 ** 35
        domain = (None, -infinity, -1, 0, infinity, infinity + 1)
        bags = [tuple((v,) for v in values)
                for n in range(3) for values in product(domain, repeat=n)]
        for left, right in product(bags, repeat=2):
            self.assert_projection(left, right, ("Decimal(10,0)",), domain + (infinity + 100,))

    def test_bool_and_string_probes_add_no_new_domain(self):
        for typ, domain in (("Bool", (None, False, True)), ("String", (None, 0, 1)),
                            ("Utf8", (None, 0, 1))):
            bags = [tuple((v,) for v in values)
                    for n in range(3) for values in product(domain, repeat=n)]
            for left, right in product(bags, repeat=2):
                self.assert_projection(left, right, (typ,), domain)
        enc = scalar()
        enc.script.seal_string_order()
        old_universe = enc.script.string_literals
        family_comparison.endpoint_bag_mismatch(family(((0,),), ("String",)), family(((1,),), ("String",)), enc)
        self.assertEqual(enc.script.string_literals, old_universe)
        self.assertEqual([d.result for d in enc.script.declarations], ["Bool", "Int"])

    def test_zero_column_bags_and_empty_results(self):
        for a, b in product(range(4), repeat=2):
            self.assert_projection(((),) * a, ((),) * b, (), (None,))

    def test_rejects_nontrivial_outcome_languages_without_allocating(self):
        base = family(((0,),))
        outcome = base.outcomes[0]
        mutations = (
            replace(outcome, enabled=smt.FALSE),
            replace(outcome, enabled=smt.symbol("enabled", smt.BOOL)),
            replace(outcome, error=smt.TRUE),
            replace(outcome, error=smt.symbol("error", smt.BOOL)),
            replace(outcome, choices=(rel.BoundedChoice(smt.symbol("choice", smt.INT), 2),)),
            replace(outcome, decisions=(("shared", 1),)),
            replace(outcome, relation=replace(outcome.relation, sequence=True)),
            replace(outcome, relation=replace(outcome.relation, order=())),
            replace(outcome, relation=replace(outcome.relation, ordinals=(constant(0),))),
        )
        for changed in mutations:
            for left, right in ((rel.RelationFamily((changed,)), base),
                                (base, rel.RelationFamily((changed,)))):
                enc = scalar()
                self.assertIsNone(family_comparison.endpoint_bag_mismatch(left, right, enc))
                self.assertFalse(enc.script.declarations)
        self.assertIsNone(family_comparison.endpoint_bag_mismatch(rel.RelationFamily((outcome, outcome)), base, scalar()))

    def test_rejects_types_hidden_state_and_abstract_modes(self):
        base = family(((0,),))
        for typ, value in (("Double", 0), ("Void", False)):
            side = family(((value,),), (typ,))
            self.assertIsNone(family_comparison.endpoint_bag_mismatch(side, side, scalar()))
        self.assertIsNone(family_comparison.endpoint_bag_mismatch(base, family(((0,),), ("Int64",)), scalar()))
        for field in ("average_metadata", "decimal_sum_state", "binary64_state"):
            row = base.outcomes[0].relation.rows[0]
            # Exercise the defensive check on a malformed hand-built relation.
            value = SimpleNamespace(type="Int32", average_metadata=None, decimal_sum_state=None, binary64_state=None)
            setattr(value, field, object())
            relation = replace(base.outcomes[0].relation, rows=(replace(row, values={"c0": value}),))
            changed = rel.RelationFamily((replace(base.outcomes[0], relation=relation),))
            self.assertIsNone(family_comparison.endpoint_bag_mismatch(changed, base, scalar()))
        for field in ("binary64", "uses_abstract_integral_average"):
            enc = SimpleNamespace(binary64=None, uses_abstract_integral_average=False)
            setattr(enc, field, True)
            self.assertIsNone(family_comparison.endpoint_bag_mismatch(base, base, enc))

    def test_schema_tags_nullability_and_value_types_are_checked(self):
        base = family(((0,),))
        outcome = base.outcomes[0]
        column = outcome.relation.columns[0]
        for changed in (replace(column, nullable=False), replace(column, integral_avg_rank=True)):
            relation = replace(outcome.relation, columns=(changed,))
            mutated = rel.RelationFamily((replace(outcome, relation=relation),))
            self.assertIsNone(family_comparison.endpoint_bag_mismatch(mutated, base, scalar()))
        row = outcome.relation.rows[0]
        wrong_value = replace(row.values["c0"], type="Int64")
        relation = replace(outcome.relation, rows=(replace(row, values={"c0": wrong_value}),))
        mutated = rel.RelationFamily((replace(outcome, relation=relation),))
        self.assertIsNone(family_comparison.endpoint_bag_mismatch(mutated, base, scalar()))

    def test_probe_predicate_is_not_a_pointwise_equality_replacement(self):
        enc = scalar()
        result = family_comparison.endpoint_bag_mismatch(family(((0,),)), family(((1,),)), enc)
        self.assertTrue(evaluate(result.counterexample, assign_probe(enc, (0,))))
        self.assertFalse(evaluate(result.counterexample, assign_probe(enc, (12345,))))
        # The existential closure, not each arbitrary probe valuation, is the
        # mismatch. This distinction requires the standalone-endpoint gate.

    def test_one_global_probe_cannot_cross_opponent_choices(self):
        empty = family(())
        variants = (family(((0,),)), family(((1,),)))
        answers = []
        for variant in variants:
            enc = scalar()
            predicate = family_comparison.endpoint_bag_mismatch(empty, variant, enc).counterexample
            answers.append([evaluate(predicate, assign_probe(enc, (v,))) for v in (None, 0, 1, 9999)])
        self.assertTrue(all(map(any, answers)))
        self.assertFalse(any(map(all, zip(*answers))))
        # For every opponent choice there is a distinguishing tuple; there is
        # no one tuple distinguishing all choices. Admission must reject both
        # choice-bearing outcomes and enumerated multiple-outcome families.

    def test_threshold_ignores_statically_absent_rows(self):
        with patch.object(family_comparison, "_MIN_ENDPOINT_BAG_COMPARISON_PAIRS", 4096):
            small = family(((0,),) * 32)
            self.assertIsNone(family_comparison.endpoint_bag_mismatch(small, small, scalar()))
            large = family(((0,),) * 46)
            self.assertIsNotNone(family_comparison.endpoint_bag_mismatch(large, large, scalar()))
            absent = family(((0,),) * 46, present=(False,) * 46)
            self.assertIsNone(family_comparison.endpoint_bag_mismatch(absent, large, scalar()))

    def test_dependency_audit_precedes_probe_declarations(self):
        enc = scalar()
        term = enc.script.fresh_constant("hidden", smt.INT)
        enc.script.register_quantified_choice(term, 2)
        base = family(((0,),))
        bad_row = rel.Row(smt.TRUE, {"c0": Value("Int32", smt.FALSE, term)})
        relation = replace(base.outcomes[0].relation, rows=(bad_row,))
        bad = rel.RelationFamily((replace(base.outcomes[0], relation=relation),))
        declarations = enc.script.declarations
        with self.assertRaisesRegex(rel.RelationError, "without carrying"):
            family_comparison.endpoint_bag_mismatch(base, bad, enc)
        self.assertEqual(enc.script.declarations, declarations)

    def test_renamed_output_positions_and_single_complete_branch(self):
        enc = scalar()
        result = family_comparison.endpoint_bag_mismatch(
            family(((0,),), names=("left",)), family(((1,),), names=("right",)), enc)
        self.assertEqual(result.branches, result.preferred_branches)
        self.assertEqual(len(result.branches), 1)
        self.assertIs(result.branches[0].predicate, result.counterexample)
        self.assertTrue(evaluate(result.counterexample, assign_probe(enc, (0,))))


class EndpointProbeHookTests(unittest.TestCase):
    def test_endpoint_and_logical_observation_allow_standalone_probe(self):
        from .test_analysis import _snapshot
        before, after = _snapshot(), _snapshot(staged=True)
        for build in (
            lambda: verify.build_problem(before, after, 1),
            lambda: verify.build_transformation_pair_problem(before, before, 1, observation_snapshot=before),
        ):
            with (patch.object(verify.LogicalComparison, "prove_algebra", return_value=None),
                  patch.object(verify.LogicalComparison, "prove_layout", return_value=None),
                  patch.object(verify.LogicalComparison, "in_domain_method", return_value=None),
                  patch.object(verify, "endpoint_bag_mismatch", return_value=None) as probe,
                  patch.object(verify, "family_mismatch", wraps=rel.family_mismatch) as generic):
                problem = build()
                probe.assert_called_once()
                generic.assert_called_once()
                self.assertIsNotNone(problem.semantic_mismatch)

    def test_observers_explicit_rows_and_terminal_certificates_keep_generic_path(self):
        from .test_analysis import _snapshot
        from .test_terminal_order import _plans
        before, after = _snapshot(), _snapshot(staged=True)
        names = ("before_node_observer", "after_node_observer", "after_edge_observer",
                 "boundary_observer", "comparison_observer")
        with patch.object(verify, "endpoint_bag_mismatch", side_effect=AssertionError("unexpected bag probe")):
            for name in names:
                observer = Mock()
                verify.build_problem(before, after, 1, **{name: observer})
                self.assertTrue(observer.called, name)
            verify.build_problem(before, after, 1, explicit_rows=True)
            verify.build_problem(replace(before, unordered_result=True), after, 1)
            verify.build_transformation_prefix_problem(before, after, 1)
            verify.build_problem(*(p.snapshot for p in _plans()), 1)

    def test_probe_keeps_guards_and_parameters_for_both_sides(self):
        from .test_analysis import _snapshot
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier import evaluation, smt
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.problem import assemble_problem
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.outcomes import FamilyMismatch, MismatchBranch

        original = evaluation.Evaluation.boundary

        def observe(state, *args, **kwargs):
            state.exclusions.append(MismatchBranch("guard", smt.TRUE))
            return original(state, *args, **kwargs)

        branch = MismatchBranch("probe", smt.FALSE)
        mismatch = FamilyMismatch(smt.FALSE, (branch,))
        with (patch.object(evaluation.Evaluation, "boundary", observe),
              patch.object(verify, "endpoint_bag_mismatch", return_value=mismatch),
              patch.object(evaluation, "assemble_problem", wraps=assemble_problem) as finish):
            built = verify.build_problem(_snapshot(), _snapshot(staged=True), 1)
        self.assertIs(finish.call_args.args[2], mismatch)
        self.assertEqual(len(built.soundness_exclusions), 2)
        self.assertEqual(built.soundness_exclusion.predicate, smt.TRUE)
        self.assertEqual(finish.call_args.kwargs["parameters"], built.parameters)
        self.assertEqual(finish.call_args.kwargs["list_parameters"], built.list_parameters)


if __name__ == "__main__":
    unittest.main()
