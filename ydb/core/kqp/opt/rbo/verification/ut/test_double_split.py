"""Unstaged split Double reductions retain distinct sets and partial AVG counts."""

from dataclasses import replace
from itertools import product
import subprocess
import unittest

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import aggregate, floating, smt
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.errors import RelationError
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import Expr, Filter, SnapshotError, parse_snapshot
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.relation import Outcome, Relation, RelationFamily, Row
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.scalar import Value
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.split_aggregate import split_aggregate_observation
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import (
    build_logical_kernel_problem_for_tests, build_transformation_pair_problem, solve,
)
from .test_double_average import double_average
from .test_double_distinct import NEG_ZERO, _direct, _evaluator, _value
from .test_integral_average import SOLVER
from .test_logical_congruence import split_distinct_pair


def _restrict(plan, value=2.):
    scan, *tail = plan.plan.nodes
    literal = Expr("literal", result_type="Double", value=floating.exact_bits(value).atom, nullable=False)
    test = Expr("and", tuple(Expr("eq", (Expr("column", column=c), literal)) for c in ("x", "v")))
    keep = Filter("keep", scan.id, test)
    nodes = tuple(replace(n, input=keep.id) if getattr(n, "input", None) == scan.id else n for n in tail)
    return replace(plan, plan=replace(plan.plan, nodes=(scan, keep, *nodes)))


def _change(plan, name, **changes):
    nodes = tuple(replace(n, **changes) if n.id == name else n for n in plan.plan.nodes)
    return replace(plan, plan=replace(plan.plan, nodes=nodes))


class DoubleSplitTest(unittest.TestCase):
    def test_partial_averages_add_sums_and_counts_before_division(self):
        mean, = parse_snapshot(double_average()).plan.nodes[-1].aggregates
        kernel = floating.Kernel(smt.Script())

        def partial(*numbers):
            values = tuple(Value("Double", smt.bool_value(x is None), floating.exact_bits(x or 0)) for x in numbers)
            guards = tuple(smt.not_(v.is_null) for v in values)
            return aggregate.binary64_total(mean, values, guards, kernel, (smt.ZERO,) * max(len(values)-2, 0),
                                            phase="intermediate")

        left, right, absent = partial(1, None, 2), partial(4), partial(None)
        self.assertEqual(left.binary64_state.count, smt.int_value(2))
        self.assertEqual(right.binary64_state.count, smt.ONE)
        self.assertEqual(absent.binary64_state.count, smt.ZERO)
        self.assertEqual(absent.is_null, smt.TRUE)
        total = kernel.add(kernel.add(floating.ONE, floating.Binary64(floating.exact_bits(2))),
                           floating.Binary64(floating.exact_bits(4)))
        expected = kernel.div(total, kernel.from_integer(smt.int_value(3), "Uint64"))
        for merge in (smt.ZERO, smt.ONE):
            result = aggregate.binary64_total(mean, (left, absent, right), (smt.TRUE, smt.FALSE, smt.TRUE),
                                               kernel, (merge,), phase="final")
            self.assertEqual((result.is_null, result.value, result.binary64_state), (smt.FALSE, expected.bits, None))
        with self.assertRaises(RelationError):
            aggregate.binary64_total(mean, (_value(0),), (smt.TRUE,), kernel, (), phase="final")

    def test_final_state_must_come_from_one_matching_average(self):
        _, plan = split_distinct_pair(True, average=True, source_type="Double", argument_type="Double", distinct="avg")
        ValidatedPlan(plan)
        nodes = plan.plan.node_map()
        a, b = nodes["merged"].aggregates
        for final in ((a, replace(b, input=a.input)), (a, replace(b, state=replace(b.state, nullable=True)))):
            with self.assertRaises(SnapshotError):
                ValidatedPlan(_change(plan, "merged", aggregates=final))
        # A scalar in a padding column would be consumed as a state.
        *columns, pad = nodes["x"].columns
        altered = replace(pad, expression=Expr("column", column="n"))
        with self.assertRaises(SnapshotError):
            ValidatedPlan(_change(plan, "x", columns=(*columns, altered)))

    def test_split_proof_checks_bounds_filters_and_deduplication_keys(self):
        for grouped, op in product((False, True), ("avg", "sum", "min", "max", "count")):
            pair = split_distinct_pair(grouped, average=True, source_type="Double", argument_type="Double", distinct=op)
            a, b = map(ValidatedPlan, pair)
            self.assertEqual(split_aggregate_observation(a, b, 1), "bag")
            self.assertIsNone(split_aggregate_observation(a, b, 2))
            left, right = map(ValidatedPlan, map(_restrict, pair))
            for before, after in ((left, right), (right, left)):
                self.assertEqual(split_aggregate_observation(before, after, 2), "bag")
                # The ordinary AVG still sees the full bag of repeated values.
                self.assertIsNone(split_aggregate_observation(before, after, 10**18))
            self.assertIsNone(split_aggregate_observation(left, ValidatedPlan(_restrict(pair[1], 4.)), 2))
            both_zeros = [ValidatedPlan(_restrict(plan, -0.)) for plan in pair]
            self.assertIsNone(split_aggregate_observation(*both_zeros, 2))
            inner = right.snapshot.plan.node_map()["pairs"]
            wrong = _change(right.snapshot, inner.id, keys=(*inner.keys, "v"))
            self.assertIsNone(split_aggregate_observation(left, ValidatedPlan(wrong), 2))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_two_distinct_sums_can_choose_opposite_zero_payloads(self):
        plan = _direct("sum")
        scan, group = plan.plan.nodes
        first, = group.aggregates
        group = replace(group, aggregates=(first, replace(first, output="other")))
        plan = replace(plan, plan=replace(plan.plan, nodes=(scan, group), output=("avg", "other")))
        evaluator = _evaluator(plan)
        rows = tuple(Row(smt.TRUE, {"k": Value("Int32", smt.FALSE, smt.ZERO), "v": _value(bits)})
                     for bits in (0, NEG_ZERO))
        source = RelationFamily((Outcome(smt.TRUE, Relation(plan.tables[0].columns, rows), smt.FALSE),))
        outcome, = evaluator._floating_aggregate_family(group, source).outcomes
        result, = outcome.relation.rows
        script = evaluator.scalar.script
        script.assert_term(outcome.enabled)
        for choice in outcome.choices:
            script.assert_term(smt.and_(*choice.range_constraints()))
        script.assert_obligation(smt.and_(smt.eq(result.values["avg"].value, smt.ZERO),
                                          smt.eq(result.values["other"].value, smt.int_value(NEG_ZERO))))
        answer = subprocess.run([SOLVER, "-in"], input=script.render(), text=True,
                                capture_output=True, check=True, timeout=10)
        self.assertEqual(answer.stdout.strip(), "sat")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_distinct_sum_and_average_replay_different_results(self):
        direct, split = split_distinct_pair(True, source_type="Double", argument_type="Double", distinct="avg")
        first, other = direct.plan.node_map()["group"].aggregates
        wrong = _change(direct, "group", aggregates=(replace(first, function="sum", state=None), other))
        problem = build_transformation_pair_problem(wrong, split, 2, observation_snapshot=direct, explicit_rows=True)
        result = solve(problem, SOLVER, 2, 10000)
        self.assertEqual(result.status, "COUNTEREXAMPLE", result.reason)
        self.assertEqual(result.witness_method, "binary64_ground_replay")
        a, b = result.witness["t"]
        self.assertEqual(a["k"], b["k"])
        self.assertEqual({a["x"]["bits"], b["x"]["bits"]}, {"0000000000000000", "3ff0000000000000"})

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_padded_average_and_sum_match_empty_and_singleton_groups(self):
        for grouped, average in product((False, True), repeat=2):
            a, b = split_distinct_pair(grouped, average=average, source_type="Double",
                                       argument_type="Double", distinct="avg")
            for bound in (0, 1):
                problem = build_logical_kernel_problem_for_tests(a, b, bound, 5000)
                result = solve(problem, SOLVER, bound, 5000)
                self.assertEqual(result.status, "VERIFIED_BOUNDED", result.reason)
            # Distinct and ordinary multiplicities remain separate. Change
            # the input field of the real partial without disturbing its type.
            if not grouped:
                right = b.plan.node_map()["b"]
                key, value = right.columns
                wrong = _change(b, "b", columns=(key, replace(value, expression=Expr("column", column="x"))))
                problem = build_transformation_pair_problem(a, wrong, 1, observation_snapshot=a)
                result = solve(problem, SOLVER, 1, 10000)
                self.assertEqual(result.status, "COUNTEREXAMPLE", result.reason)
