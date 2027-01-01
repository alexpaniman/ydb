"""An unmatched outer row still invokes a scalar with a real NULL parameter."""

from dataclasses import replace
import unittest

from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Aggregate, AggregateTrait, Column, Expr, Filter, Join, JoinKey, Limit, OuterBind, Plan,
    Project, Projection, ScalarSubplan, Scan, ScanColumn, Snapshot, SubplanOutput, Table, UniqueKey,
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


def filtered_lookup(*, missing=False, count=False):
    source = lookup(count=count)
    _, outer, inner = source.tables
    outer = replace(outer, columns=(replace(outer.columns[0], nullable=True),))
    absent = Expr("not", (Expr("exists", (field("arg"),)),))
    body = Expr("or", (absent, Expr("lte", (field("k"), field("arg")))))
    source = edit(source, "where", predicate=body)
    if missing:
        predicate = Expr("not", (Expr("exists", (field("s"),)),))
    elif count:
        predicate = Expr("eq", (field("s"), replace(ONE, value=0)))
    else:
        predicate = Expr("gt", (field("s"), replace(ONE, result_type="Int32", value=0)))
    selected = Filter("use", "b", predicate)
    nodes = tuple(selected if n.id == "use" else n for n in source.plan.nodes if n.id not in {"a", "padded"})
    return replace(source, tables=(outer, inner), plan=replace(source.plan, nodes=nodes, output=("y",)))


def packed(name, key):
    value = Expr("stable_pickle", (field(name),), result_type="String", nullable=False, source_type="Int32")
    return Projection(key, value)


def pack_attach(after, *, wrong):
    context = ValidatedPlan(after)
    join = after.plan.node_map()[after.plan.node_map()["use"].input]
    key, = join.keys

    def add(source, name, arg):
        fields = tuple(Projection(n, field(n)) for n in context.schemas[source])
        return Project(name, source, (*fields, packed(arg, name)), False)

    x = add(join.left, "px", "x" if wrong else key.left)
    y = add(join.right, "py", key.right)
    attached = edit(after, join.id, left=x.id, right=y.id, keys=(JoinKey("px", "py"),))
    return replace(attached, plan=replace(attached.plan, nodes=(*attached.plan.nodes, x, y)))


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

    def test_packed_lookup_recovers_the_actual_nullable_key(self):
        before = lookup()
        direct, _ = forms(before)
        for wrong in (False, True):
            after = pack_attach(direct, wrong=wrong)
            self.assertEqual(prove(before, after) is None, wrong)
            self.assertEqual(self.explicit(before, after), "COUNTEREXAMPLE" if wrong else "VERIFIED_BOUNDED")

    def test_required_bytes_do_not_make_the_source_non_null(self):
        key = Column("k", "Int32", True)
        a = Scan("a", "A", (ScanColumn("k", "x"),), None, None)
        b = Scan("b", "B", (ScanColumn("k", "y"),), None, None)
        x = Project("left", a.id, (Projection("x", field("x")), packed("x", "px")), False)
        y = Project("right", b.id, (packed("y", "py"),), False)
        join = Join("join", x.id, y.id, "left", (JoinKey("px", "py"),), TRUE)
        p = Plan((a, b, x, y, join), join.id, ("x",), ())
        for distinct in (False, True):
            tables = Table("A", (key,), ()), Table("B", (key,), (UniqueKey(("k",), distinct),))
            before = Snapshot(tables, p, unordered_result=True)
            after = replace(before, plan=replace(p, nodes=(a,), root=a.id))
            self.assertEqual(prove(before, after) is None, distinct)
            self.assertEqual(self.explicit(before, after), "COUNTEREXAMPLE" if distinct else "VERIFIED_BOUNDED")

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

    def test_filtered_non_equality_uses_the_entire_nullable_parameter(self):
        before = filtered_lookup()
        left, inner, *_ = forms(before)
        for expected, after in (("left", left), ("inner", inner)):
            nodes = after.plan.node_map()
            attach = nodes[nodes["use"].input]
            self.assertEqual(attach.kind, expected)
            self.assertIsNotNone(prove(before, after))
            self.assertEqual(self.explicit(before, after), "VERIFIED_BOUNDED")
            key, = attach.keys
            wrong = edit(after, attach.id, keys=(replace(key, equal_nulls=False),))
            self.assertIsNone(prove(before, wrong))
            rows = {"B": [{"k": None}], "C": [{"k": 3, "v": 1}]}
            self.assertEqual(self.explicit(before, wrong, rows), "COUNTEREXAMPLE")

    def test_filter_can_observe_a_missing_group(self):
        before = filtered_lookup(missing=True)
        left = forms(before)[0]
        nodes = left.plan.node_map()
        attach = nodes[nodes["use"].input]
        self.assertEqual(attach.kind, "left")
        self.assertEqual(self.explicit(before, left), "VERIFIED_BOUNDED")
        wrong = edit(left, attach.id, kind="inner")
        self.assertIsNone(prove(before, wrong))
        self.assertEqual(self.explicit(before, wrong, {"B": [{"k": 1}], "C": []}), "COUNTEREXAMPLE")

    def test_count_filter_needs_the_empty_default(self):
        before = filtered_lookup(count=True)
        candidates = forms(before)
        self.assertTrue(candidates)
        for after in candidates:
            defaults, = (n for n in after.plan.nodes if n.id.startswith("$subquery.defaults."))
            key, value = defaults.columns
            coalesce = value.expression
            self.assertEqual(coalesce.args[-1].value, 0)
            self.assertEqual(self.explicit(before, after), "VERIFIED_BOUNDED")
            incorrect = replace(coalesce, args=(*coalesce.args[:-1], ONE))
            wrong = edit(after, defaults.id, columns=(key, replace(value, expression=incorrect)))
            self.assertIsNone(prove(before, wrong))
            self.assertEqual(self.explicit(before, wrong, {"B": [{"k": 1}], "C": []}), "COUNTEREXAMPLE")

    def test_domain_can_include_unrequested_keys_but_the_consumer_must_still_filter(self):
        source = lookup(safe=False)
        one = replace(ONE, result_type="Int32")
        wanted = Expr("eq", (field("x"), one))
        value = Expr("eq", (field("s"), one))
        selected = Filter("use", "padded", Expr("and", (wanted, value)))
        nodes = tuple(selected if n.id == "use" else n for n in source.plan.nodes)
        before = replace(source, plan=replace(source.plan, nodes=nodes, output=("x",)))
        expanded = [f for f in forms(before) if any(isinstance(n, Filter) and n.predicate == TRUE for n in f.plan.nodes)]
        self.assertTrue(expanded)
        for after in expanded:
            self.assertIsNotNone(prove(before, after))
            self.assertEqual(self.explicit(before, after), "VERIFIED_BOUNDED")
            scope, = (n for n in after.plan.nodes if isinstance(n, Filter) and n.predicate == wanted)
            wrong = edit(after, scope.id, predicate=TRUE)
            self.assertIsNone(prove(before, wrong))
            rows = {"A": [{"k": 3}], "B": [{"k": 3}], "C": [{"k": 3, "v": 1}]}
            self.assertEqual(self.explicit(before, wrong, rows), "COUNTEREXAMPLE")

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

    def test_exact_integer_correlation_is_grouped_before_reattachment(self):
        for key_type in ("Int64", "Uint32", "Uint64"):
            before = lookup(safe=False, key_type=key_type)
            direct, _ = forms(before)
            self.assertEqual(sum(isinstance(n, Aggregate) for n in direct.plan.nodes), 1)
            self.assertIsNotNone(prove(before, direct))
            self.assertEqual(self.explicit(before, direct), "VERIFIED_BOUNDED")
            # A NULL C.k cannot pass ordinary equality. Without this test,
            # the NULL-safe reattachment invents a match for the padded row.
            wrong = edit(direct, "where", predicate=TRUE)
            self.assertIsNone(prove(before, wrong))
            rows = {"A": [{"k": 3}], "B": [], "C": [{"k": None, "v": 9}]}
            self.assertEqual(self.explicit(before, wrong, rows), "COUNTEREXAMPLE")

    def test_mixed_width_parameter_cannot_change_type_as_a_value(self):
        before = lookup(safe=False, key_type="Uint64", copy_argument=True)
        candidates = forms(before)
        self.assertTrue(candidates)
        for after in candidates:
            # The input domain still supplies the original Int32 argument.
            self.assertGreater(sum(isinstance(n, Aggregate) for n in after.plan.nodes), 1)
            self.assertEqual(self.explicit(before, after), "VERIFIED_BOUNDED")

    def test_dead_copy_is_harmless_but_computation_still_counts_as_a_use(self):
        before = lookup(safe=False, key_type="Uint64")
        for kind in ("forward", "compare"):
            expr = field("arg")
            if kind == "compare":
                expr = Expr("eq", (field("arg"), field("arg")))
            copied = edit(before, "value", columns=(Projection("alias", expr), Projection("v", field("v"))))
            direct, _ = forms(copied)
            self.assertEqual(sum(isinstance(n, Aggregate) for n in direct.plan.nodes), 1 if kind == "forward" else 2)
            self.assertEqual(self.explicit(copied, direct), "VERIFIED_BOUNDED")
