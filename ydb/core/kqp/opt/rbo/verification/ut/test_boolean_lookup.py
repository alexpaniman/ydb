"""Cross-check IN domain construction against independent invocations."""

import unittest
from dataclasses import replace

from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.boolean_lookup import (
    bound_boolean_filters, membership_values, sibling_probes,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Column, Expr, Filter, InSubplan, Join, JoinKey, OuterBind, Plan, Project, Projection, Scan, ScanColumn,
    Snapshot, SubplanOutput, Table, UnionAll, UnionInput,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import (
    build_logical_kernel_problem_for_tests, build_transformation_pair_problem, replay_input, solve,
)
from .test_join import SOLVER


LARGE = 10**18


def field(name):
    return Expr("column", column=name)


def table(name, dtype="Int32"):
    return Table(name, (Column("k", "Int32", True), Column("v", dtype, True)), ())


def read(name, key, value):
    return Scan(name.lower(), name, (ScanColumn("k", key), ScanColumn("v", value)), None, None)


def source(*, bound=False, read_needle=False, lookup="Int32", member="Int32", projected=False):
    a, b = read("A", "k", "x"), read("B", "p", "v")
    body = [a, b]
    predicate = Expr("eq", (field("p"), field("k")), null_safe=True)
    label = SubplanOutput("v", member, True)
    if bound:
        # A captured value can be carried through every projection even
        # when neither union arm reads it to produce its member.
        key = OuterBind("key", b.id, "k", "Int32", True, "key_arg")
        needle = OuterBind("needle", key.id, "x", lookup, True, "needle_arg")
        test = Expr("eq", (field("p"), field("key_arg")), null_safe=True)
        passed = Filter("yes", needle.id, test)
        failed = Filter("no", needle.id, Expr("not", (test,)))
        keep = Projection("needle_arg", field("needle_arg"))
        first = Project("first", passed.id, (keep, Projection("v", field("v"))), False)
        second = Project("second", failed.id, (keep, Projection("v", field("p"))), False)
        right = "needle_arg" if read_needle else "v"
        root = UnionAll("both", (UnionInput(first.id, ("v",)), UnionInput(second.id, (right,))), ("out",), False)
        body += [key, needle, passed, failed, first, second, root]
        label = replace(label, column="out")
        predicate = None
    else:
        root = b
    call = InSubplan("hit", root.id, SubplanOutput("x", lookup, True), label, ("use",), True,
                     ("k", "x"), predicate, field("x") if read_needle and not bound else None, bound)
    if projected:
        use = Project("use", a.id, (Projection("result", field("hit")),), False)
        output = ("result",)
    else:
        use = Filter("use", a.id, field("hit"))
        output = ("k", "x")
    tables = table("A", lookup), table("B", member)
    return Snapshot(tables, Plan((*body, use), use.id, output, (call,)), unordered_result=True)


def change(snapshot, node, **updates):
    nodes = tuple(replace(n, **updates) if n.id == node.id else n for n in snapshot.plan.nodes)
    return replace(snapshot, plan=replace(snapshot.plan, nodes=nodes))


@unittest.skipUnless(SOLVER, "requires Z3")
class BooleanLookupTest(unittest.TestCase):
    def check(self, before, after, *, witness=None, bound=2):
        for a, b in ((before, after), (after, before)):
            proof = build_transformation_pair_problem(a, b, LARGE, observation_snapshot=a, structural_only=True)
            self.assertEqual(proof is not None, witness is None)
        problem = build_logical_kernel_problem_for_tests(before, after, bound, 10000)
        if witness is None:
            self.assertEqual(solve(problem, SOLVER, bound, 10000).status, "VERIFIED_BOUNDED")
        else:
            self.assertEqual(replay_input(problem, SOLVER, witness, timeout_ms=10000).status, "COUNTEREXAMPLE")

    def test_domain_omits_only_an_unused_needle(self):
        for bound in (False, True):
            with self.subTest(bound=bound):
                initial = source(bound=bound)
                validated = ValidatedPlan(initial)
                if bound:
                    _, compact = bound_boolean_filters(validated)
                    target = compact.snapshot
                else:
                    target = next(membership_values(validated, LARGE, compact=True))
                attach, = (n for n in target.plan.nodes if isinstance(n, Join) and n.kind == "left_semi")
                parameter, member = attach.keys
                self.assertEqual((parameter.left, member.left), ("k", "x"))
                self.assertTrue(parameter.equal_nulls)
                self.assertFalse(member.equal_nulls)
                self.check(initial, target)
                # Same domain and two different needles. Only one should match.
                rows = {"A": [{"k": None, "v": v} for v in (1, 2)], "B": [{"k": None, "v": 1}]}
                for keys in ((parameter,), (replace(parameter, equal_nulls=False), member)):
                    self.check(initial, change(target, attach, keys=keys), witness=rows)

    def test_element_and_second_union_port_keep_the_needle_live(self):
        active = ValidatedPlan(source(read_needle=True))
        self.assertFalse(list(membership_values(active, LARGE, compact=True)))
        needed = source(bound=True, read_needle=True)
        full, = bound_boolean_filters(ValidatedPlan(needed))
        _, compact = bound_boolean_filters(ValidatedPlan(source(bound=True)))
        self.check(needed, full.snapshot)
        self.check(needed, compact.snapshot, witness={"A": [{"k": 1, "v": 5}], "B": [{"k": 2, "v": 0}]})

    def test_lookup_inside_the_body_can_read_the_needle(self):
        initial = source(bound=True)
        nodes = initial.plan.node_map()
        read_c = read("C", "ck", "cv")
        joined = Join("nested", "needle", read_c.id, "inner", (JoinKey("p", "ck"),),
                      Expr("literal", result_type="Bool", nullable=False, value=True))
        where = replace(nodes["yes"], input=joined.id)
        call, = initial.plan.subplans
        call = replace(call, root=where.id, output=replace(call.output, column="v"))
        body = tuple(nodes[k] for k in ("a", "b", "key", "needle", "use"))
        plan = replace(initial.plan, nodes=(*body, read_c, joined, where), subplans=(call,))
        initial = replace(initial, tables=(*initial.tables, table("C")), plan=plan)
        _, compact = bound_boolean_filters(ValidatedPlan(initial), row_bound=LARGE)
        self.check(initial, compact.snapshot)
        active = change(initial, joined, keys=(JoinKey("needle_arg", "ck"),))
        self.assertEqual(len(list(bound_boolean_filters(ValidatedPlan(active), row_bound=LARGE))), 1)
        witness = {"A": [{"k": 1, "v": 2}], "B": [{"k": 1, "v": 2}], "C": [{"k": 1, "v": 0}]}
        self.check(active, compact.snapshot, witness=witness)

    def test_prior_membership_can_stay_direct(self):
        initial = source(projected=True)
        first, = initial.plan.subplans
        read_c = read("C", "ck", "cv")
        second = InSubplan("other", read_c.id, first.lookup, replace(first.output, column="cv"), ("use",), True)
        use = initial.plan.node_map()["use"]
        both = replace(use, columns=(*use.columns, Projection("extra", field(second.binding))))
        plan = replace(initial.plan, nodes=(*initial.plan.nodes[:-1], read_c, both),
                       subplans=(first, second), output=("result", "extra"))
        initial = replace(initial, tables=(*initial.tables, table("C")), plan=plan)
        target = replace(initial, plan=replace(plan, subplans=()))
        direct, = (v.snapshot for v in sibling_probes(ValidatedPlan(initial), target, LARGE)
                   if v.snapshot.plan.subplans == (first,))
        self.check(initial, direct, bound=1)
        wrong = change(direct, both, columns=(both.columns[0], Projection("extra", field(first.binding))))
        self.check(initial, wrong, witness={"A": [{"k": 1, "v": 2}], "B": [], "C": [{"k": 1, "v": 2}]})
