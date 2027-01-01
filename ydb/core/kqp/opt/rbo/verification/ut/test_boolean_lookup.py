"""Cross-check IN domain construction against independent invocations."""

import unittest
from dataclasses import replace

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import decimal
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.boolean_lookup import (
    bound_boolean_filters, membership_values, sibling_probes,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Aggregate, Column, ExistsSubplan, Expr, Filter, InSubplan, Join, JoinKey, OuterBind, Plan, Project, Projection,
    Scan, ScanColumn, Snapshot, SubplanOutput, Table, UnionAll, UnionInput,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.lateral_expansion import (
    expand_lateral_joins, parameter_invocations,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.subquery_rules import fresh_names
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


def grouped_members(*, constant=False, projected=False):
    """Two grouping sets returning NULL and the actual member through different ports."""
    initial = source(bound=True, projected=projected)
    nodes = initial.plan.node_map()
    body = tuple(nodes[k] for k in ("a", "b", "key", "needle", "yes", "use"))
    empty = Aggregate("global", "yes", (), (), "undefined", False)
    value = Expr("null", result_type="Int32", nullable=True)
    if constant:
        yes = Expr("literal", result_type="Bool", nullable=False, value=True)
        five = Expr("literal", result_type="Int32", nullable=False, value=5)
        value = Expr("if", (yes, five, value), result_type="Int32", nullable=True)
    pad = Project("pad", empty.id, (Projection("missing", value),), False)
    keyed = replace(empty, id="keys", keys=("v", "p"))
    union = UnionAll("both", (UnionInput(pad.id, ("missing", "missing")),
                              UnionInput(keyed.id, ("p", "v"))), ("extra", "name"), False)
    alias = Project("member", union.id, (Projection("out", field("name")),), False)
    call = replace(initial.plan.subplans[0], root=alias.id)
    plan = replace(initial.plan, nodes=(*body, empty, pad, keyed, union, alias), subplans=(call,))
    return replace(initial, plan=plan)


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

    def test_grouping_set_can_omit_an_unmatchable_null_only(self):
        initial = grouped_members()
        _, compact = bound_boolean_filters(ValidatedPlan(initial), row_bound=LARGE)
        self.check(initial, compact.snapshot)
        non_null = grouped_members(constant=True)
        self.assertFalse(list(bound_boolean_filters(ValidatedPlan(non_null), row_bound=LARGE)))
        self.check(non_null, compact.snapshot, witness={"A": [{"k": 1, "v": 5}], "B": []})
        # A returned IN distinguishes an empty RHS from one NULL.
        self.assertFalse(list(bound_boolean_filters(ValidatedPlan(grouped_members(projected=True)))))
        # EXISTS also sees the row from the empty grouping set.
        call, = initial.plan.subplans
        exists = ExistsSubplan(call.binding, call.root, None, call.dependencies, call.consumers, bound_body=True)
        present = replace(initial, plan=replace(initial.plan, subplans=(exists,)))
        attach, = (n for n in compact.snapshot.plan.nodes if isinstance(n, Join) and n.kind == "left_semi")
        wrong = change(compact.snapshot, attach, keys=attach.keys[:-1])
        self.check(present, wrong, witness={"A": [{"k": 1, "v": 5}], "B": []})

    def test_null_safe_probe_can_match_the_empty_grouping_set(self):
        initial = grouped_members()
        context = ValidatedPlan(initial)
        call, = initial.plan.subplans
        nodes = initial.plan.node_map()
        use = nodes.pop("use")
        params, domain, apply, keys = parameter_invocations(context, call, use, nodes, fresh_names(context))
        match = (*keys, JoinKey("x", "out"))
        predicate = Expr("literal", result_type="Bool", nullable=False, value=True)
        join = Join("probe", use.input, apply.id, "left_semi", match, predicate)
        plan = Plan((*nodes.values(), params, domain, apply, join), join.id, initial.plan.output, ())
        literal = replace(initial, plan=plan)
        expanded = expand_lateral_joins(ValidatedPlan(literal)).snapshot
        self.assertIsInstance(expanded.plan.node_map()[apply.id], UnionAll)
        self.check(literal, expanded)
        safe = (*keys, replace(match[-1], equal_nulls=True))
        changed = change(literal, join, keys=safe)
        target = ValidatedPlan(changed)
        self.assertIs(expand_lateral_joins(target), target)
        wrong = change(expanded, join, keys=safe)
        self.check(changed, wrong, witness={"A": [{"k": 1, "v": None}], "B": []})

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

    def test_present_decimal_nan_is_a_miss_even_against_a_nonempty_set(self):
        initial = source(lookup="Decimal(5,2)", member="Decimal(8,3)", projected=True)
        after, = membership_values(ValidatedPlan(initial), LARGE, compact=True)
        self.check(initial, after)
        hit = next(n for n in after.plan.nodes if isinstance(n, Join) and len(n.keys) == 2)
        link, member = hit.keys
        peers = change(after, hit, keys=(link, replace(member, equal_nan=True)))
        self.check(initial, peers, witness={t: [{"k": 1, "v": decimal.NAN}] for t in ("A", "B")})
        computed = next(n for n in after.plan.nodes if isinstance(n, Project)
                        and any(c.output == "hit" for c in n.columns))

        def incorrect(term):
            if term == Expr("exists", (field("x"),)):
                equality = Expr("eq", (field("x"), field("x")))
                fallback = Expr("literal", result_type="Bool", nullable=False, value=False)
                return Expr("if_present", (equality, Expr("bound", depth=0), fallback),
                            result_type="Bool", nullable=False)
            return replace(term, args=tuple(incorrect(a) for a in term.args))

        fields = tuple(replace(c, expression=incorrect(c.expression)) for c in computed.columns)
        wrong = change(after, computed, columns=fields)
        self.check(initial, wrong, witness={"A": [{"k": 1, "v": decimal.NAN}], "B": [{"k": 1, "v": 0}]})

    def test_required_decimal_parameter_can_still_be_nan(self):
        initial = source(projected=True)
        key = Column("k", "Decimal(7,1)", False)
        tables = tuple(replace(t, columns=(key, t.columns[1])) for t in initial.tables)
        initial = replace(initial, tables=tables)
        after, = membership_values(ValidatedPlan(initial), LARGE, compact=True)
        self.check(initial, after)
        hit, = (n for n in after.plan.nodes if isinstance(n, Join) and n.kind == "left" and len(n.keys) == 2)
        link, member = hit.keys
        self.assertTrue(link.equal_nulls)
        self.assertFalse(member.equal_nulls)
        wrong = change(after, hit, keys=(replace(link, equal_nulls=False), member))
        rows = {name: [{"k": decimal.NAN, "v": 7}] for name in ("A", "B")}
        self.check(initial, wrong, witness=rows)

    def test_integer_cast_to_decimal_is_reflexive_even_on_overflow(self):
        initial = source(lookup="Decimal(5,2)", member="Decimal(8,2)", projected=True)
        a = read("A", "k", "input")
        value = Expr("cast_decimal", (field("input"),), source_type="Int64", result_type="Decimal(5,2)", nullable=True)
        cast = Project("cast", a.id, (Projection("k", field("k")), Projection("x", value)), False)
        _, b, use = initial.plan.nodes
        initial = replace(initial, tables=(table("A", "Int64"), initial.tables[1]),
                          plan=replace(initial.plan, nodes=(a, cast, b, replace(use, input=cast.id))))
        after, = membership_values(ValidatedPlan(initial), LARGE, compact=True)
        self.check(initial, after)
        hit = next(n for n in after.plan.nodes if isinstance(n, Join) and len(n.keys) == 2)
        link, member = hit.keys
        self.check(initial, change(after, hit, keys=(link, replace(member, equal_nan=True))))

    def test_saturated_members_are_not_unique_matches(self):
        # With one integral digit after alignment, 10 and 11 both
        # compare equal to positive infinity. DISTINCT keeps both.
        lookup, narrow, wide = "Decimal(35,34)", "Decimal(1,0)", "Decimal(34,0)"
        self.assertTrue(decimal.exact_alignment(lookup, narrow))
        self.assertFalse(decimal.exact_alignment(lookup, wide))
        small = source(lookup=lookup, member=narrow, projected=True)
        initial = source(lookup=lookup, member=wide, projected=True)
        self.assertFalse(list(membership_values(ValidatedPlan(initial), LARGE, compact=True)))
        left, = membership_values(ValidatedPlan(small), LARGE, compact=True)
        wrong = replace(left, tables=initial.tables)
        rows = {"A": [{"k": 1, "v": decimal.INF}], "B": [{"k": 1, "v": n} for n in (10, 11)]}
        self.check(initial, wrong, witness=rows)
        # A semijoin emits the probe only once, even on multiple hits.
        positive = source(lookup=lookup, member=wide)
        semi, = membership_values(ValidatedPlan(positive), LARGE, compact=True)
        self.check(positive, semi)
