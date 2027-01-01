"""Cross-check nested aggregate decorrelation on nullable mixed-width keys."""

from dataclasses import replace
import unittest

from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Aggregate, AggregateTrait, Column, Expr, Filter, Join, Limit, OuterBind, Plan, Project, Projection,
    ScalarSubplan, Scan, ScanColumn, Snapshot, SubplanOutput, Table,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.nested_lookup import nested_lookups
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import (
    build_logical_kernel_problem_for_tests, build_transformation_pair_problem, replay_input, solve,
)
from .test_join import SOLVER


def col(name):
    return Expr("column", column=name)


def nested(*, safe=False, count=False, read_capture=False):
    key, payload = Column("k", "Uint32", True), Column("v", "Int32", True)
    tables = (Table("A", (key, replace(key, name="other")), ()),
              Table("B", (replace(key, type="Int64"),), ()),
              Table("C", (replace(key, type="Uint64"), payload), ()))
    a = Scan("a", "A", (ScanColumn("k", "x"), ScanColumn("other", "other")), None, None)
    b = Scan("b", "B", (ScanColumn("k", "y"),), None, None)
    c = Scan("c", "C", (ScanColumn("k", "z"), ScanColumn("v", "v")), None, None)
    bind_x = OuterBind("outer", b.id, "x", "Uint32", True, "u")
    bind_u = OuterBind("inner", c.id, "u", "Uint32", True, "p")
    match_y = Filter("by_y", bind_x.id, Expr("eq", (col("y"), col("u")), null_safe=safe))
    match_z = Filter("by_z", bind_u.id, Expr("eq", (col("z"), col("p")), null_safe=safe))
    kind, field = ("Uint32", "p") if read_capture else ("Int32", "v")
    value = AggregateTrait(field, "max", "m", kind, True, False, False)
    inner = Aggregate("inside", match_z.id, (), (value,), "undefined", False)
    leaf = ScalarSubplan("leaf", inner.id, SubplanOutput("m", kind, True), ("args",), ("u",))
    args = Project("args", match_y.id, (Projection("arg", col("leaf")),), False)
    aggregate = replace(value, input="arg", output="result")
    if count:
        aggregate = AggregateTrait("arg", "count", "result", "Uint64", False, False, False)
    outer = Aggregate("outside", args.id, (), (aggregate,), "undefined", False)
    output = SubplanOutput("result", aggregate.output_type, aggregate.output_nullable)
    call = ScalarSubplan("s", outer.id, output, ("use",), ("x",))
    use = Project("use", a.id, (Projection("x", col("x")), Projection("out", col("s"))), False)
    nodes = (a, b, c, bind_x, bind_u, match_y, match_z, inner, args, outer, use)
    return Snapshot(tables, Plan(nodes, use.id, ("x", "out"), (call, leaf)), unordered_result=True)


def edit(snapshot, target, **changes):
    updated = tuple(replace(n, **changes) if n.id == target else n for n in snapshot.plan.nodes)
    return replace(snapshot, plan=replace(snapshot.plan, nodes=updated))


def forms(before):
    return list(nested_lookups(ValidatedPlan(before)))


def proof(left, right):
    return build_transformation_pair_problem(left, right, 10**18, observation_snapshot=left, structural_only=True)


def check(left, right, data=None):
    raw = build_logical_kernel_problem_for_tests(left, right, 2, 10000)
    if data is not None:
        return replay_input(raw, SOLVER, data, timeout_ms=10000).status
    return solve(raw, SOLVER, 2, 10000).status


@unittest.skipUnless(SOLVER, "requires Z3")
class NestedLookupTest(unittest.TestCase):
    def validate(self, before, after):
        self.assertIsNotNone(proof(before, after))
        self.assertEqual(check(before, after), "VERIFIED_BOUNDED")

    def reject(self, before, wrong, data):
        self.assertIsNone(proof(before, wrong))
        self.assertEqual(check(before, wrong, data), "COUNTEREXAMPLE")

    def test_strict_keys_support_direct_and_explicit_parameter_domains(self):
        before = nested()
        direct, restored = forms(before)
        for after in (direct, restored):
            self.validate(before, after)
            attach = next(n for n in after.plan.nodes if isinstance(n, Join) and n.left == "a")
            wrong = edit(after, attach.id, keys=(replace(attach.keys[0], left="other"),))
            self.reject(before, wrong, {"A": [{"k": 3, "other": 1}], "B": [{"k": 3}], "C": [{"k": 3, "v": 9}]})

        # Dropping both presence tests lets a NULL outer key reach the leaf.
        true = Expr("literal", result_type="Bool", nullable=False, value=True)
        wrong = edit(edit(direct, "by_y", predicate=true), "by_z", predicate=true)
        self.reject(before, wrong, {"A": [{"k": None, "other": 0}], "B": [{"k": None}], "C": [{"k": None, "v": 7}]})

    def test_explicit_domain_preserves_nullable_keys_and_value_uses(self):
        for options in (dict(safe=True), dict(count=True), dict(read_capture=True)):
            before = nested(**options)
            after, = forms(before)
            self.validate(before, after)
            if options.get("safe"):
                attach = next(n for n in after.plan.nodes if isinstance(n, Join) and n.keys and n.keys[0].left == "u")
                wrong = edit(after, attach.id, keys=(replace(attach.keys[0], equal_nulls=False),))
                self.reject(before, wrong, {"A": [{"k": None, "other": 0}] * 2, "B": [{"k": None}],
                                            "C": [{"k": None, "v": 8}]})
            if options.get("count"):
                # Replacing COUNT(value) by COUNT(key) counts both copies of
                # a missing match. An empty invocation must still yield zero.
                group = after.plan.node_map()["outside"]
                trait, = group.aggregates
                wrong = edit(after, group.id, aggregates=(replace(trait, input=group.keys[0]),))
                self.reject(before, wrong, {"A": [{"k": 7, "other": 0}, {"k": 2, "other": 1}],
                                             "B": [{"k": 7}] * 2, "C": []})

    def test_arbitrary_choice_in_the_child_is_not_a_repeatable_group(self):
        before = nested()
        cap = Expr("literal", result_type="Uint64", nullable=False, value=1)
        pick = Limit("one", "c", cap, None, "undefined")
        changed = edit(before, "inner", input=pick.id)
        plan = replace(changed.plan, nodes=(*changed.plan.nodes, pick))
        self.assertFalse(forms(replace(changed, plan=plan)))
