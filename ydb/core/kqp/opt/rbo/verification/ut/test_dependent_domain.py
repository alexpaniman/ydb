"""Cross-check domain elimination against explicit bags, errors and key multiplicities."""

import unittest
from dataclasses import replace

from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import KeyRowBound, TableRowBounds
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.dependent_domain import proves_domain_elimination
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Aggregate, AggregateTrait, Column, Expr, Filter, Join, JoinKey, LateralApply, Limit, OuterBind, Plan, Project, Projection,
    Scan, ScanColumn, Snapshot, SortOrder, Table, UnionAll, UnionInput,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import (
    build_logical_kernel_problem_for_tests, build_transformation_pair_problem, solve,
)
from .test_join import SOLVER


TRUE = Expr("literal", result_type="Bool", value=True, nullable=False)
LARGE = 10**18


def col(name):
    return Expr("column", column=name)


def number(n):
    return Expr("literal", result_type="Uint64", value=n, nullable=False)


def aliases(name, source, *columns):
    return Project(name, source, tuple(Projection(dst, col(src)) for dst, src in columns), False)


def lookup(*, expanded=False, distinct=True, null_safe=False, scalar=False, deduplicate=False, composite=False,
           kind="left", domain_key="a", probe_key="a", residual="and", separate_groups=True):
    """Match L.a to S.x, optionally matching L.b to S.y as well."""
    tables = (
        Table("L", (Column("a", "Int64", True), Column("b", "Int64", True)), ()),
        Table("S", (Column("x", "Int64", True), Column("y", "Int64", True)), ()),
    )
    nodes = [Scan(t.name, t.name, tuple(ScanColumn(c.name, c.name) for c in t.columns), None, None)
             for t in tables]
    fields = [("d", domain_key, "x")]
    if composite:
        fields.append(("e", "b", "y"))
    keys = tuple(k for k, _, _ in fields)
    if expanded:
        copies = [(k, src) for k, _, src in fields]
        nodes.append(aliases("pairs", "S", *copies, ("x", "x"), ("y", "y")))
    else:
        nodes.append(aliases("keys", "L", *((k, f) for k, f, _ in fields)))
        if distinct:
            nodes.append(Aggregate("domain", "keys", keys, (), "undefined", False))
        nodes.append(Join("pairs", nodes[-1].id, "S", "cross", (), TRUE))
    matches = tuple(Expr("eq", (col(src), col(k)), null_safe=null_safe) for k, _, src in fields)
    predicate = Expr(residual, (*matches, Expr("exists", (col("y"),))))
    nodes.append(Filter("match", "pairs", predicate))

    if scalar:
        if deduplicate:
            nodes.append(Aggregate("unique", nodes[-1].id, (*keys, "y"), (), "undefined", False))
        keep = tuple(Projection(k, col(k)) for k in (*keys, "y"))
        nodes.append(Project("counted", nodes[-1].id, (*keep, Projection("one", number(1))), False))
        traits = (AggregateTrait("one", "count", "n", "Uint64", False, False, False),
                  AggregateTrait("y", "min", "minimum", "Int64", True, False, False))
        nodes.append(Aggregate("by_key", "counted", keys, traits, "undefined", False))
        value = Projection("y", col("minimum"), require_at_most_one="n")
        nodes.append(Project("check", "by_key", (*keep[:-1], value), False))
    elif not separate_groups:
        # This mixes rows across keys. MIN(d) cannot replace a grouping key.
        trait = AggregateTrait("d", "min", "d", "Int64", True, False, False)
        nodes.append(Aggregate("mixed", "match", ("y",), (trait,), "undefined", False))
    join_keys = [JoinKey(probe_key, "d", null_safe)]
    if composite:
        join_keys.append(JoinKey("b", "e", null_safe))
    nodes.append(Join("probe", "L", nodes[-1].id, kind, tuple(join_keys), TRUE))
    output = ("a", "b") if kind in {"left_semi", "left_anti"} else ("a", "b", "d", "y")
    return Snapshot(tables, Plan(tuple(nodes), "probe", output, ()))


def pair(**kwargs):
    return lookup(**kwargs), lookup(expanded=True, **kwargs)


def typed_domain(dtype, *, expanded=False, composite=False, present=False, residual=False,
                 null_safe=False, safe_attachment=False):
    source = lookup(expanded=expanded, composite=composite)
    tables = tuple(replace(t, columns=(replace(t.columns[0], type=dtype, nullable=dtype == "Bool"), t.columns[1]))
                   for t in source.tables)
    *body, selected, probe = source.plan.nodes
    tests = tuple(replace(e, null_safe=null_safe) for e in selected.predicate.args[:-1])
    if expanded:
        predicate = Expr("exists", (col("x"),)) if present else TRUE
    elif residual:
        predicate = selected.predicate
    else:
        predicate = tests[0] if len(tests) == 1 else Expr("and", tests)
    selected = replace(selected, predicate=predicate)
    keys = tuple(replace(k, equal_nulls=not expanded or safe_attachment) for k in probe.keys)
    nodes = (*body, selected, replace(probe, keys=keys))
    return replace(source, tables=tables, plan=replace(source.plan, nodes=nodes))


def numbered(snap, predicate, *, partition=("d",), function="window_row_number"):
    position = Expr(function, result_type="Uint64", nullable=False, partition_by=partition,
                    order_by=(SortOrder("y", True, True),), window_name="order", execution_order=0,
                    window_frame="rows_unbounded_preceding_current_row")
    columns = tuple(Projection(k, col(k)) for k in ("d", "x", "y"))
    window = Project("numbered", "match", (*columns, Projection("rn", position)), False, logical_window=True)
    selected = Filter("selected", window.id, predicate)
    nodes = []
    for node in snap.plan.nodes:
        if node.id == "counted":
            nodes.extend((window, selected))
            node = replace(node, input=selected.id)
        nodes.append(node)
    return replace(snap, plan=replace(snap.plan, nodes=tuple(nodes)))


def page(offset, take):
    remaining = Expr("sub", (col("rn"), number(offset)), result_type="Uint64", nullable=False)
    return Expr("and", (Expr("gt", (col("rn"), number(offset))), Expr("lte", (remaining, number(take)))))


def nested(source):
    """Both the probe and its key domain see the current parameter."""
    outer = Table("O", (Column("p", "Int64", True),), ())
    invocation = Scan("outer", "O", (ScanColumn("p", "p"),), None, None)
    nodes = [invocation]
    for node in source.plan.nodes:
        if node.id == "L":
            nodes.append(replace(node, id="input"))
            node = OuterBind("L", "input", "p", "Int64", True, "param")
        nodes.append(node)
    nodes.append(Filter("eligible", source.plan.root, Expr("lt", (col("b"), col("param")))))
    nodes.append(LateralApply("lookup", invocation.id, "eligible", (("L", "p"),)))
    plan = Plan(tuple(nodes), "lookup", ("p", *source.plan.output), ())
    return Snapshot((*source.tables, outer), plan, unordered_result=True)


def certificate(before, after, bound=LARGE):
    return proves_domain_elimination(ValidatedPlan(before), ValidatedPlan(after), bound)


def explicit(before, after, bound=2):
    problem = build_logical_kernel_problem_for_tests(before, after, bound, 10000)
    assert problem.proof_method is None
    result = solve(problem, SOLVER, bound, 10000)
    if result.status == "UNKNOWN" and "scalar subquery cardinality guard may fail" not in (result.reason or ""):
        raise AssertionError(result.reason)
    return result.status


class DependentDomainTest(unittest.TestCase):
    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_only_a_reflexive_key_can_use_a_presence_filter(self):
        for dtype in ("Bool", "Decimal(8,2)"):
            before = typed_domain(dtype)
            present = typed_domain(dtype, expanded=True, present=True, safe_attachment=True)
            self.assertEqual(certificate(before, present), dtype == "Bool")
            self.assertEqual(explicit(before, present), "VERIFIED_BOUNDED" if dtype == "Bool" else "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_strict_filter_can_move_only_to_the_actual_probe_keys(self):
        for dtype in ("Bool", "Decimal(8,2)"):
            for composite in (False, True):
                with self.subTest(dtype=dtype, composite=composite):
                    before = typed_domain(dtype, composite=composite)
                    after = typed_domain(dtype, composite=composite, expanded=True)
                    self.assertTrue(certificate(before, after))
                    self.assertEqual(explicit(before, after), "VERIFIED_BOUNDED")
                    # The Decimal key is required. Only a NaN can explain
                    # the difference in the one-column Decimal case.
                    wrong = typed_domain(dtype, composite=composite, expanded=True, safe_attachment=True)
                    self.assertFalse(certificate(before, wrong))
                    self.assertEqual(explicit(before, wrong), "COUNTEREXAMPLE")
                    safe = typed_domain(dtype, composite=composite, null_safe=True)
                    self.assertFalse(certificate(safe, after))
                    self.assertEqual(explicit(safe, after), "COUNTEREXAMPLE")
            residual = typed_domain(dtype, residual=True)
            lost = typed_domain(dtype, expanded=True)
            self.assertFalse(certificate(residual, lost))
            self.assertEqual(explicit(residual, lost), "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_domain_elimination_preserves_integer_sum_per_key(self):
        def reduced(snapshot, function="sum"):
            *prefix, probe = snapshot.plan.nodes
            trait = AggregateTrait("y", function, "total", "Int64", True, False, False)
            grouped = Aggregate("totals", probe.right, ("d",), (trait,), "undefined", False)
            result = aliases("values", grouped.id, ("d", "d"), ("y", "total"))
            nodes = (*prefix, grouped, result, replace(probe, right=result.id))
            return replace(snapshot, plan=replace(snapshot.plan, nodes=nodes))

        before, after = pair()
        left, right = reduced(before), reduced(after)
        self.assertTrue(certificate(left, right))
        self.assertEqual(explicit(left, right), "VERIFIED_BOUNDED")
        # A repeated value contributes twice to SUM but only once to MIN.
        changed = reduced(after, "min")
        self.assertFalse(certificate(left, changed))
        self.assertEqual(explicit(left, changed), "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_nested_domain_can_only_expose_total_groups(self):
        left, right = (nested(s) for s in pair(scalar=True))
        self.assertFalse(certificate(left, right))
        self.assertEqual(explicit(left, right), "UNKNOWN")
        for column, maximum, expected in (("x", 1, True), ("y", 1, False), ("x", 2, False)):
            cap = TableRowBounds(LARGE, {}, key_row_bounds=(KeyRowBound("S", (column,), maximum),))
            self.assertEqual(certificate(left, right, cap), expected)
            if expected:
                self.assertEqual(explicit(left, right, replace(cap, default=2)), "VERIFIED_BOUNDED")

    def test_domain_proof_without_an_explicit_order(self):
        before, after = pair()
        for left, right in ((before, after), (after, before)):
            problem = build_transformation_pair_problem(
                left, right, LARGE, observation_snapshot=before, structural_only=True,
            )
            self.assertEqual((problem.proof_method, problem.observation_kind), ("logical_domain_congruence", "bag"))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_duplicates_nulls_and_composite_keys(self):
        for kind in ("inner", "left", "left_semi", "left_anti"):
            for null_safe, composite in ((False, False), (True, True)):
                with self.subTest(kind=kind, null_safe=null_safe, composite=composite):
                    before, after = pair(kind=kind, null_safe=null_safe, composite=composite)
                    self.assertTrue(certificate(before, after))
                    self.assertEqual(explicit(before, after), "VERIFIED_BOUNDED")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_multiplication_missing_keys_and_mixed_groups_change_results(self):
        for change in (dict(distinct=False), dict(domain_key="b"), dict(probe_key="b"),
                       dict(residual="or"), dict(separate_groups=False)):
            with self.subTest(change=change):
                before, after = pair(**change)
                self.assertFalse(certificate(before, after))
                self.assertIsNone(build_transformation_pair_problem(
                    after, before, LARGE, observation_snapshot=before, structural_only=True,
                ))
                self.assertEqual(explicit(before, after), "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_filter_still_rejects_null_on_ordinary_equality(self):
        before, after = pair(null_safe=True)
        changed = lookup(expanded=True, null_safe=False)
        # Keep the null-safe probe. Only the local filter changed.
        nodes = (*changed.plan.nodes[:-1], after.plan.nodes[-1])
        changed = replace(after, plan=replace(after.plan, nodes=nodes))
        self.assertFalse(certificate(before, changed))
        self.assertEqual(explicit(before, changed), "COUNTEREXAMPLE")

    def test_unprobed_count_must_also_be_total(self):
        before, after = pair(scalar=True)
        self.assertFalse(certificate(before, after))
        for column, maximum, expected in (("x", 1, True), ("x", 2, False), ("y", 1, False)):
            cap = TableRowBounds(LARGE, {}, key_row_bounds=(KeyRowBound("S", (column,), maximum),))
            self.assertEqual(certificate(before, after, cap), expected)
        proof = build_transformation_pair_problem(before, after, LARGE, observation_snapshot=before,
                                                  structural_only=True)
        self.assertIsNone(proof)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_grouping_preserves_the_single_row_cap_on_its_own_input_key(self):
        before, after = pair(scalar=True, deduplicate=True, null_safe=True)
        for keys, maximum, expected in ((("x",), 1, True), (("x", "y"), 1, False), (("x",), 2, False)):
            with self.subTest(keys=keys, maximum=maximum):
                limits = (KeyRowBound("S", keys, maximum),)
                cap = TableRowBounds(LARGE, {}, key_row_bounds=limits)
                self.assertEqual(certificate(before, after, cap), expected)
                small = replace(cap, default=2)
                self.assertEqual(explicit(before, after, small), "VERIFIED_BOUNDED" if expected else "UNKNOWN")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_exactly_one_numbered_position_per_group(self):
        for predicate in (Expr("lte", (col("rn"), number(1))), Expr("eq", (col("rn"), number(2))), page(1, 1)):
            before, after = (numbered(snap, predicate) for snap in pair(scalar=True))
            self.assertTrue(certificate(before, after))
            self.assertEqual(explicit(before, after, TableRowBounds(2, {"L": 1})), "VERIFIED_BOUNDED")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_numbered_probe_cannot_drop_partition_keys_or_count_peers_as_one(self):
        first = Expr("lte", (col("rn"), number(1)))
        for predicate, change in ((page(0, 2), {}), (first, dict(partition=("d", "y"))),
                                  (first, dict(function="window_rank"))):
            with self.subTest(change=change):
                before, after = (numbered(snap, predicate, **change) for snap in pair(scalar=True))
                self.assertFalse(certificate(before, after))
                self.assertEqual(explicit(before, after, TableRowBounds(2, {"L": 1})), "UNKNOWN")

    def test_guard_does_not_establish_partition_isolation(self):
        first = Expr("lte", (col("rn"), number(1)))
        before, after = (numbered(snap, first, partition=()) for snap in pair(scalar=True))
        # An extra key can take the one position in the global order.
        self.assertFalse(certificate(before, after))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_second_consumer_can_see_the_extra_keys(self):
        def expose(snap):
            arms = (UnionInput("probe", ("a", "b")), UnionInput("match", ("d", "y")))
            union = UnionAll("both", arms, ("a", "b"), False)
            return replace(snap, plan=Plan((*snap.plan.nodes, union), union.id, union.output, ()))

        before, after = map(expose, pair())
        self.assertFalse(certificate(before, after))
        self.assertEqual(explicit(before, after), "COUNTEREXAMPLE")

    def test_limit_may_observe_a_change_in_visitation(self):
        def prefix(snap):
            limit = Limit("first", "probe", number(1), None, "undefined")
            return replace(snap, plan=replace(snap.plan, nodes=(*snap.plan.nodes, limit), root=limit.id))

        self.assertFalse(certificate(*map(prefix, pair())))
