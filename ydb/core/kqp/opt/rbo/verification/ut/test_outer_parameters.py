"""An unmatched outer row still invokes a scalar with a real NULL parameter."""

from dataclasses import replace
import unittest

from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Aggregate, AggregateTrait, Column, Expr, Filter, Join, JoinKey, Limit, OuterBind, Plan,
    Project, Projection, ScalarSubplan, Scan, ScanColumn, Snapshot, SubplanOutput, Table,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.subquery_congruence import grouped_scalar_lookups
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import (
    build_logical_kernel_problem_for_tests, build_transformation_pair_problem, replay_input, solve,
)
from .test_join import SOLVER


TRUE = Expr("literal", result_type="Bool", nullable=False, value=True)
ONE = Expr("literal", result_type="Uint64", nullable=False, value=1)


def field(name):
    return Expr("column", column=name)


def edit(snapshot, target, **changes):
    updated = tuple(replace(n, **changes) if n.id == target else n for n in snapshot.plan.nodes)
    return replace(snapshot, plan=replace(snapshot.plan, nodes=updated))


def lookup(*, safe=True, key_type="Int32", default=False, count=False, copy_argument=False):
    key = Column("k", "Int32", False)
    inner_key = Column("k", key_type, True)
    tables = (Table("A", (key,), ()), Table("B", (key,), ()),
              Table("C", (inner_key, Column("v", "Int32", True)), ()))
    a = Scan("a", "A", (ScanColumn("k", "x"),), None, None)
    b = Scan("b", "B", (ScanColumn("k", "y"),), None, None)
    padded = Join("padded", a.id, b.id, "left", (JoinKey("x", "y"),), TRUE)
    c = Scan("c", "C", (ScanColumn("k", "k"), ScanColumn("v", "v")), None, None)
    bind = OuterBind("bind", c.id, "y", "Int32", True, "arg")
    where = Filter("where", bind.id, Expr("eq", (field("arg"), field("k")), null_safe=safe))
    value = Project("value", where.id, (Projection("v", field("arg" if copy_argument else "v")),), False)
    trait = AggregateTrait("v", "max", "out", "Int32", True, False, False)
    if count:
        trait = AggregateTrait("v", "count", "out", "Uint64", False, False, False)
    group = Aggregate("group", value.id, (), (trait,), "undefined", False)
    result = field("out")
    if default:
        literal = Expr("literal", result_type="Int32", nullable=False, value=10)
        result = Expr("if_present", (result, Expr("bound", depth=0), literal), result_type="Int32", nullable=False)
    finish = Project("finish", group.id, (Projection("answer", result),), False)
    column = SubplanOutput("answer", trait.output_type, not count and not default)
    call = ScalarSubplan("s", finish.id, column, ("use",), ("y",))
    use = Project("use", padded.id, (Projection("x", field("x")), Projection("z", field("s"))), False)
    nodes = (a, b, padded, c, bind, where, value, group, finish, use)
    return Snapshot(tables, Plan(nodes, use.id, ("x", "z"), (call,)), unordered_result=True)


def forms(snapshot):
    return list(grouped_scalar_lookups(ValidatedPlan(snapshot), 10**18))


def prove(left, right):
    return build_transformation_pair_problem(left, right, 10**18, observation_snapshot=left, structural_only=True)


@unittest.skipUnless(SOLVER, "requires Z3")
class OuterParameterTest(unittest.TestCase):
    def explicit(self, a, b, rows=None):
        p = build_logical_kernel_problem_for_tests(a, b, 2, 10000)
        if rows is not None:
            return replay_input(p, SOLVER, rows, timeout_ms=10000).status
        return solve(p, SOLVER, 2, 10000).status

    def test_padded_probe_reattaches_on_null_and_retains_multiplicity(self):
        before = lookup()
        direct, restored = forms(before)
        for after in (direct, restored):
            self.assertIsNotNone(prove(before, after))
            self.assertEqual(self.explicit(before, after), "VERIFIED_BOUNDED")
            attach = after.plan.node_map()[after.plan.node_map()["use"].input]
            key, = attach.keys
            self.assertTrue(key.equal_nulls)
            # Both copies parameterize C with a padded NULL and receive 9.
            rows = {"A": [{"k": 3}] * 2, "B": [], "C": [{"k": None, "v": 9}]}
            for wrong in (edit(after, attach.id, keys=(replace(key, equal_nulls=False),)),
                          edit(after, "padded", kind="inner")):
                self.assertIsNone(prove(before, wrong))
                self.assertEqual(self.explicit(before, wrong, rows), "COUNTEREXAMPLE")

    def test_domain_filter_must_test_the_actual_parameter(self):
        before = lookup()
        body = before.plan.node_map()["where"]
        local = Expr("not", (Expr("exists", (field("arg"),)),))
        before = edit(before, "where", predicate=Expr("or", (body.predicate, local)))
        after, _ = forms(before)
        self.assertIsNotNone(prove(before, after))
        self.assertEqual(self.explicit(before, after), "VERIFIED_BOUNDED")
        previous = after.plan.node_map()["where"].predicate
        wrong = edit(after, "where", predicate=previous.args[0])
        self.assertIsNone(prove(before, wrong))
        self.assertEqual(self.explicit(before, wrong), "COUNTEREXAMPLE")

    def test_missing_group_uses_the_scalar_default(self):
        for before in (lookup(default=True), lookup(count=True)):
            after, = forms(before)
            self.assertIsNotNone(prove(before, after))
            self.assertEqual(self.explicit(before, after), "VERIFIED_BOUNDED")
            reset = next(n for n in after.plan.nodes if isinstance(n, Project)
                         and any(c.expression.kind == "if_present" for c in n.columns))

            def alter(c):
                e = c.expression
                if e.kind != "if_present":
                    return c
                return replace(c, expression=replace(e, args=(*e.args[:-1], replace(e.args[-1], value=7))))

            wrong = edit(after, reset.id, columns=tuple(map(alter, reset.columns)))
            self.assertIsNone(prove(before, wrong))
            rows = {"A": [{"k": 1}], "B": [], "C": []}
            self.assertEqual(self.explicit(before, wrong, rows), "COUNTEREXAMPLE")

    def test_a_picked_or_fallible_probe_cannot_be_duplicated(self):
        before = lookup()
        picked = Limit("picked", "a", ONE, None, "undefined")
        restricted = edit(before, "padded", left=picked.id)
        limited = replace(restricted, plan=replace(restricted.plan, nodes=(*restricted.plan.nodes, picked)))
        self.assertEqual(forms(limited), [])
        checked = Project("checked", "padded", (
            Projection("x", field("x")), Projection("y", field("y")),
            Projection("guard", field("y"), error_on_null=True, require_total=True),
        ), False)
        fallible = edit(before, "use", input=checked.id)
        fallible = replace(fallible, plan=replace(fallible.plan, nodes=(*fallible.plan.nodes, checked)))
        self.assertEqual(forms(fallible), [])
