"""Ordinary logical Double reductions, including observable bit patterns."""

from dataclasses import replace
from itertools import product
import math
import struct
import unittest

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import smt_process
from ydb.core.kqp.opt.rbo.verification.rbo_verifier import (
    aggregate, analysis, floating, relation, shared_subtrees, smt,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Expr, Limit, Plan, Project, Projection, SnapshotError, UnionAll, UnionInput, parse_snapshot,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.logical_scalar import _bag_input
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.scalar import Encoder, Value
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.subquery_rules import bag_consumer, repeatable_lookup_group
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import (
    build_logical_kernel_problem_for_tests, build_transformation_pair_problem, solve,
)
from .test_double_average import double_average
from .test_integral_average import SOLVER, snapshot


def _raw(op, *, grouped=False, nullable=True):
    raw = double_average(nullable, grouped)
    trait, = raw["plan"]["nodes"][-1]["aggregates"]
    trait.pop("state")
    trait["function"] = op
    return raw


def _payload(value):
    return Value("Double", smt.bool_value(value is None), floating.exact_bits(0. if value is None else value))


def _partial(op):
    raw = _raw(op)
    raw["plan"]["nodes"][-1]["phase"] = "intermediate"
    return parse_snapshot(raw)


class DoubleReductionTest(unittest.TestCase):
    def test_limit_fanout_distinguishes_partials_from_completed_global_results(self):
        take = Expr("literal", result_type="Uint64", nullable=False, value=1)
        for op in ("sum", "min", "max"):
            for base in (_partial(op), parse_snapshot(_raw(op))):
                group = base.plan.nodes[-1]
                output = base.plan.output
                plan = Plan((*base.plan.nodes,
                             Limit("a", group.id, take, None, "undefined"),
                             Limit("b", group.id, take, None, "undefined"),
                             UnionAll("both", (UnionInput("a", output), UnionInput("b", output)), output, False)),
                            "both", output, ())
                branches = replace(base, plan=plan)
                with self.subTest(op=op, phase=group.phase):
                    if group.phase == "intermediate":
                        with self.assertRaisesRegex(analysis.AnalysisError, "correlated fan-out"):
                            analysis.analyze_snapshot(branches)
                        # One possible input occurrence permits at most one flush.
                        first = Limit("first", group.input, take, None, "undefined")
                        bounded = replace(plan, nodes=(plan.nodes[0], first, replace(group, input=first.id),
                                                       *plan.nodes[2:]))
                        analysis.analyze_snapshot(replace(branches, plan=bounded))
                    else:
                        analysis.analyze_snapshot(branches)

    def test_integral_average_must_count_all_partial_rows(self):
        base = _partial("min")
        value = Expr("column", column=base.plan.output[0])
        cast = Expr("double_to_int", (value,), result_type="Int64", nullable=True)
        project = Project("cast", base.plan.root, (Projection("v", cast),), False)
        avg = parse_snapshot(snapshot("Int64", True, binary64=True)).plan.nodes[-1]
        avg = replace(avg, id="end", input=project.id)
        plan = replace(base.plan, nodes=(*base.plan.nodes, project, avg), root=avg.id)
        facts = analysis.analyze_snapshot(replace(base, plan=plan))
        self.assertTrue(shared_subtrees.order_independent_groups(facts, 2, 100)(avg.id))
        self.assertFalse(shared_subtrees.order_independent_groups(facts, 3, 100)(avg.id))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_global_partial_can_emit_three_values_with_order_sensitive_average(self):
        # With one epoch per input, a cast to Int64 can see all three
        # integers. Adding 1 first to 2**53 loses the unit.
        base = _partial("min")
        script = smt.Script()
        db = relation.Database(base, 3, script)
        scalar = Encoder(script, semantic_mode=base.semantic_mode)
        family = relation.Evaluator(base, db, scalar).root()
        possible = []
        for outcome in family.outcomes:
            values = [r.values[base.plan.output[0]] for r in outcome.relation.rows]
            targets = (float(2**53), 1., -float(2**53))
            possible.append(smt.and_(
                outcome.enabled, smt.not_(outcome.error),
                *(term for c in outcome.choices for term in c.range_constraints()),
                *(r.present for r in outcome.relation.rows),
                *(smt.not_(v.is_null) for v in values),
                *(smt.eq(v.value, floating.exact_bits(x)) for v, x in zip(values, targets, strict=True)),
            ))
        script.assert_term(smt.or_(*possible))
        result = smt_process.run_solver(SOLVER, script.render(timeout_ms=5000), 10)
        self.assertEqual((result.returncode, result.stdout.strip(), result.stderr), (0, "sat", ""))

    def test_logical_double_reductions_reject_incompatible_metadata(self):
        for op in ("sum", "min", "max"):
            for change in ("mode", "phase", "unwrap", "nullable", "input", "output", "state"):
                raw = _raw(op)
                group = raw["plan"]["nodes"][-1]
                trait, = group["aggregates"]
                if change == "mode":
                    del raw["semantic_mode"]
                elif change == "phase":
                    group["phase"] = "intermediate"
                    # A required input makes every nonempty partial required.
                    raw["schema"]["tables"][0]["columns"][1]["nullable"] = False
                elif change in ("unwrap", "nullable"):
                    trait[change] = not trait[change]
                elif change == "input":
                    trait["input"] = "k"
                elif change == "output":
                    trait["type"] = "Int32"
                else:
                    trait["state"] = {}
                with self.subTest(op=op, change=change), self.assertRaises(SnapshotError):
                    parse_snapshot(raw)
            group = parse_snapshot(_raw(op)).plan.nodes[-1]
            self.assertFalse(bag_consumer(group))
            self.assertFalse(repeatable_lookup_group(group))
            self.assertIsNone(_bag_input(group))

    def test_extrema_return_exactly_the_extreme_peer_payloads(self):
        # Compare with an independent ordering of Python floats. Keep two
        # different NaN payloads, and keep both zeros despite numeric equality.
        nan2 = struct.unpack(">d", bytes.fromhex("fff800000000003a"))[0]
        domain = (None, -math.inf, -1., -0., 0., 2., math.inf, math.nan, nan2)

        def rank(x):
            return (1, 0.) if math.isnan(x) else (0, x)

        for op, choose in (("min", min), ("max", max)):
            trait, = parse_snapshot(_raw(op)).plan.nodes[-1].aggregates
            for numbers in product(domain, repeat=3):
                values = tuple(map(_payload, numbers))
                guards = tuple(smt.not_(v.is_null) for v in values)
                present = [v for v in numbers if v is not None]
                best = choose(map(rank, present), default=None)
                expected = {struct.pack(">d", x).hex() for x in present if rank(x) == best}
                actual = set()
                for i in range(len(values)):
                    result = aggregate.floating_extremum(trait, values, guards, smt.int_value(i))
                    self.assertEqual(result.is_null, smt.bool_value(not present))
                    if present:
                        actual.add(f"{result.value.atom:016x}")
                self.assertEqual(actual, expected, (op, numbers))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_terminal_extrema_preserve_independent_payload_choices_without_visit_ranks(self):
        nan2 = struct.unpack(">d", bytes.fromhex("fff800000000003a"))[0]
        base = parse_snapshot(_raw("min"))
        scan, group = base.plan.nodes
        low, = group.aggregates
        high = replace(low, output="other", function="max")
        group = replace(group, aggregates=(low, high))
        outputs = (low.output, high.output)
        plan = replace(base, plan=replace(base.plan, nodes=(scan, group), output=outputs))
        script = smt.Script()
        db = relation.Database(plan, 4, script)
        evaluator = relation.Evaluator(plan, db, Encoder(script, semantic_mode=base.semantic_mode))
        rows = tuple(relation.Row(smt.TRUE, {"v": _payload(x)}) for x in (-0., 0., math.nan, nan2))
        source = relation.Relation((plan.tables[0].column_map()["v"],), rows)
        outcome, = evaluator.aggregates.floating_family(group, relation.single(source)).outcomes
        self.assertEqual([c.bound for c in outcome.choices], [4, 4])
        row, = outcome.relation.rows
        # Select every combination of signed zeros and NaN payloads.
        # Instantiate the two actual selector variables with the target
        # positions. Verify all four free choices in one solver query.
        matches = []
        for pair in product((0, 1), (2, 3)):
            pins = {c.term: smt.int_value(i) for c, i in zip(outcome.choices, pair, strict=True)}
            selected = smt.and_(outcome.enabled, *(smt.eq(row.values[name].value, rows[i].values["v"].value)
                                                   for name, i in zip(outputs, pair, strict=True)))
            matches.append(smt.instantiate_choices(selected, pins))
        script.assert_obligation(smt.not_(smt.and_(*matches)))
        answer = smt_process.run_solver(SOLVER, script.render(timeout_ms=5000), 10)
        self.assertEqual((answer.returncode, answer.stdout.strip(), answer.stderr), (0, "unsat", ""))

    def test_visits_remain_for_distinct_flushes_sums_and_later_consumers(self):
        plan = parse_snapshot(_raw("min"))
        scan, group = plan.plan.nodes
        minimum, = group.aggregates
        distinct = replace(group, aggregates=(replace(minimum, distinct=True),))
        first = Limit("first", group.id, Expr("literal", result_type="Uint64", nullable=False, value=1),
                      None, "undefined")
        cases = (_partial("min"), parse_snapshot(_raw("sum")),
                 replace(plan, plan=replace(plan.plan, nodes=(scan, distinct))),
                 replace(plan, plan=replace(plan.plan, nodes=(scan, group, first), root=first.id)))
        for case in cases:
            script = smt.Script()
            evaluator = relation.Evaluator(case, relation.Database(case, 3, script),
                                           Encoder(script, semantic_mode=case.semantic_mode))
            self.assertFalse(evaluator.aggregates._only_extremum_choices(case.plan.nodes[1]))

    def test_sum_preserves_first_bits_and_admits_both_operand_orders(self):
        trait, = parse_snapshot(_raw("sum")).plan.nodes[-1].aggregates
        kernel = floating.Kernel(smt.Script())
        values = tuple(map(_payload, (1., -0., 4.)))
        first, second, third = (floating.Binary64(v.value) for v in values)
        for split, reverse1, reverse2 in product((False, True), repeat=3):
            def result(*guards):
                return aggregate.binary64_total(
                    trait, values, tuple(map(smt.bool_value, guards)), kernel,
                    (smt.int_value(int(split)),), (smt.bool_value(reverse1), smt.bool_value(reverse2)))

            self.assertEqual(result(False, False, False).is_null, smt.TRUE)
            self.assertEqual(result(False, True, False).value, second.bits)
            a, b = (second, third) if split else (first, second)
            subtotal = kernel.add(b, a) if reverse1 else kernel.add(a, b)
            a, b = (first, subtotal) if split else (subtotal, third)
            expected = kernel.add(b, a) if reverse2 else kernel.add(a, b)
            self.assertEqual(result(True, True, True).value, expected.bits)
            pair = kernel.add(third, first) if reverse2 else kernel.add(first, third)
            self.assertEqual(result(True, False, True).value, pair.bits)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_distinguishes_aggregates_only_with_two_present_rows(self):
        for grouped in (False, True):
            for function in ("min", "sum"):
                left = parse_snapshot(_raw(function, grouped=grouped))
                right = parse_snapshot(_raw("max", grouped=grouped))
                singleton = build_logical_kernel_problem_for_tests(left, right, 1, 5000)
                self.assertEqual(solve(singleton, SOLVER, 1, 5000).status, "VERIFIED_BOUNDED")
                problem = build_transformation_pair_problem(left, right, 2, 10000, observation_snapshot=left)
                result = solve(problem, SOLVER, 2, 10000)
                self.assertEqual(result.status, "COUNTEREXAMPLE", result.reason)
                a, b = result.witness["T"]
                if grouped:
                    self.assertEqual(a["k"], b["k"])
                x, y = (struct.unpack(">d", bytes.fromhex(row["v"]["bits"]))[0] for row in (a, b))
                if function == "min":
                    self.assertFalse(math.isnan(x) and math.isnan(y))
                    self.assertNotEqual(x, y)
                else:
                    self.assertEqual(result.witness_method, "binary64_ground_replay")
                    self.assertNotEqual(x + y, max(x, y))
