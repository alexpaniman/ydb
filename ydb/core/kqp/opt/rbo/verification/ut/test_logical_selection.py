"""Cross-check logical filter reductions against complete row evaluation."""

import unittest
from dataclasses import replace

from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Aggregate, AggregateTrait, Column, Expr, Filter, Join, JoinKey, Plan, Project, Projection, Scan,
    ScanColumn, Snapshot, UnionAll, UnionInput, Table,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.logical_congruence import signature_match
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.logical_empty import total_empty_results
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import (
    build_logical_kernel_problem_for_tests, solve,
)
from .test_join import SOLVER


_TRUE = Expr("literal", result_type="Bool", nullable=False, value=True)


def _col(name):
    return Expr("column", column=name)


def _literal(value):
    kind = "String" if isinstance(value, str) else "Int32"
    return Expr("literal", result_type=kind, nullable=False, value=value)


def _tagged(tags, *, join=None, count=False, empty=False, fail=False, disjunction=False, swap=False):
    table = Table("facts", (Column("x", "Int32", True),), ())
    scan = Scan("read", table.name, (ScanColumn("x", "x"),), None, None)
    nodes = [scan]
    arms = []
    for i, tag in enumerate(tags):
        label = f"tag{i}"
        # The input port selects a name, independent of physical projection order.
        columns = (Projection("other", _literal("w")), Projection(label, _literal(tag)),
                   Projection("x", _col("x")), Projection("checked", _col("x"), error_on_null=fail, require_total=fail))
        arm = Project(f"arm{i}", "read", columns, False)
        nodes.append(arm)
        names = ("x", "other", label) if swap and i == 0 else ("x", label, "other")
        arms.append(UnionInput(arm.id, names))
    nodes.append(UnionAll("all", tuple(arms), ("value", "tag", "unused"), False))
    test = Expr("eq", (_literal("w"), _col("tag")))
    if disjunction:
        test = Expr("or", (test, _TRUE))
    nodes.append(Filter("keep", "all", test))
    if join is not None:
        nodes.append(Scan("other", table.name, (ScanColumn("x", "y"),), None, None))
        nodes.append(Join("pairs", "keep", "other", join, (JoinKey("value", "y"),), _TRUE))
    if count:
        trait = AggregateTrait("value", "count", "value", "Uint64", False, False, False)
        nodes.append(Aggregate("count", nodes[-1].id, (), (trait,), "undefined", False))
    if empty:
        nodes.append(Filter("empty", nodes[-1].id, replace(_TRUE, value=False)))
    return Snapshot((table,), Plan(tuple(nodes), nodes[-1].id, ("value",), ()))


class EmptySelectionTest(unittest.TestCase):
    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_absent_union_tag_uses_actual_ports_and_required_join_inputs(self):
        for tags, empty, options in (
            ("scs", True, {}),
            ("scw", False, {}),
            ("scs", False, {"swap": True}),
            ("scs", False, {"disjunction": True}),
            ("scs", False, {"count": True}),
            ("scs", True, {"join": "inner"}),
            ("scs", True, {"join": "left"}),
            ("scs", False, {"join": "right"}),
            ("scs", False, {"join": "full"}),
        ):
            with self.subTest(tags=tags, **options):
                plan = _tagged(tags, **options)
                control = _tagged(tags, empty=True, **options)
                roots = ValidatedPlan(plan), ValidatedPlan(control)
                self.assertEqual(total_empty_results(roots, 10**18), empty)
                problem = build_logical_kernel_problem_for_tests(plan, control, 2, 5000)
                self.assertIsNone(problem.proof_method)
                self.assertEqual(solve(problem, SOLVER, 2, 5000).status,
                                 "VERIFIED_BOUNDED" if empty else "COUNTEREXAMPLE")

    def test_excluded_tags_do_not_suppress_input_failures(self):
        roots = ValidatedPlan(_tagged("scs")), ValidatedPlan(_tagged("scs", fail=True))
        self.assertFalse(total_empty_results(roots, 10**18))


def _grouped_union(*, restrict, key=1, mixed=False, swap=False, shared=False, allow_null=False):
    table = Table("events", (Column("day", "Int32", True), Column("v", "Int32", True)), ())
    scan = Scan("read", table.name, (ScanColumn("day", "day"), ScanColumn("v", "v")), None, None)
    tests = tuple(Expr("eq", (_col(c), _literal(i))) for c, i in (("day", 1), ("v" if mixed else "day", 2)))
    where = Filter("selected", scan.id, Expr("or", tests) if restrict else _TRUE)
    maximum = AggregateTrait("v", "max", "m", "Int32", True, False, False)
    group = Aggregate("grouped", where.id, ("day",), (maximum,), "undefined", False)
    # The second port can use the same producer twice. Filtering one
    # consumer must preserve its multiplicity and all other consumers.
    ports = (UnionInput(group.id, ("day", "m")), UnionInput(group.id, ("m", "day") if swap else ("day", "m")))
    union = UnionAll("both", ports, ("d", "amount"), False)
    test = Expr("eq", (_col("d"), _literal(key)))
    if allow_null:
        missing = Expr("not", (Expr("exists", (_col("d"),)),))
        test = Expr("or", (test, missing))
    final = Filter("out", union.id, test)
    nodes = [scan, where, group, union, final]
    if shared:
        arms = tuple(UnionInput(n.id, union.output) for n in (final, union))
        nodes.append(UnionAll("also_unfiltered", arms, union.output, False))
    return Snapshot((table,), Plan(tuple(nodes), nodes[-1].id, union.output, ()))


class GroupSelectionTest(unittest.TestCase):
    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_move_only_whole_clauses_defined_on_the_group_keys(self):
        for equivalent, options in (
            (True, {}),
            (True, {"key": 2}),
            (False, {"key": 3}),
            (False, {"key": 2, "mixed": True}),
            (False, {"allow_null": True}),
            (False, {"swap": True}),
            (False, {"shared": True}),
        ):
            with self.subTest(**options):
                left, right = (_grouped_union(restrict=value, **options) for value in (True, False))
                match = signature_match(left, right, before_evaluation=True, row_bound=10**18,
                                        schemas=(ValidatedPlan(left).schemas, ValidatedPlan(right).schemas))
                if equivalent:
                    self.assertIsNotNone(match)
                    self.assertEqual(dict(match.check.facts)["strategy"], "filter_union_inputs")
                else:
                    self.assertIsNone(match)
                problem = build_logical_kernel_problem_for_tests(left, right, 2, 5000)
                self.assertIsNone(problem.proof_method)
                self.assertEqual(solve(problem, SOLVER, 2, 5000).status,
                                 "VERIFIED_BOUNDED" if equivalent else "COUNTEREXAMPLE")
