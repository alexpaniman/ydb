"""Check per-invocation aggregation, ordering and row selection."""

import unittest
from dataclasses import replace

from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import TableRowBounds
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Aggregate, AggregateTrait, Column, ExistsSubplan, Expr, Filter, InSubplan, Join, JoinKey, LateralApply, Limit, OuterBind, Plan,
    Project, Projection, ScalarSubplan, Scan, ScanColumn, Snapshot, Sort, SortOrder, SubplanOutput,
    Table, UnionAll, UnionInput, UniqueKey, WINDOW_RANK_FRAME,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.lateral_expansion import expand_lateral_joins
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.subquery_congruence import (
    _inline_lateral_test, singleton_scalar_lookups,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import (
    build_logical_kernel_problem_for_tests, build_transformation_pair_problem, solve,
)
from .test_join import SOLVER


def col(name):
    return Expr("column", column=name)


def number(n):
    return Expr("literal", result_type="Uint64", value=n, nullable=False)


def lookup_inputs(distinct, drop_key):
    """Two left rows can bind the same value of a but still differ on b."""
    tables = tuple(Table(name, tuple(Column(k, "Int64", True) for k in fields), ())
                   for name, fields in (("L", ("a", "b")), ("S", ("x", "y"))))
    nodes = [Scan(t.name, t.name, tuple(ScanColumn(c.name, c.name) for c in t.columns), None, None)
             for t in tables]
    outer = "L"
    if distinct:
        nodes.append(Aggregate("domain", outer, ("a", "b"), (), "undefined", False))
        outer = "domain"
    names = ("a",) if drop_key else ("a", "b")
    nodes.append(Project("params", outer, tuple(Projection(k, col(k)) for k in names), False))
    binding = OuterBind("bound", "S", "a", "Int64", True, "local")
    nodes.append(binding)
    return tables, nodes, names


def nested_lookup(*, kind="left_semi", nullable=True, limited=False):
    """Compare each invocation's rows with a third table, preserving duplicates."""
    tables, nodes, names = lookup_inputs(False, False)
    third = Table("T", (Column("k", "Int64", nullable), Column("v", "Int64", nullable)), ())
    scan = Scan("T", "T", (ScanColumn("k", "k"), ScanColumn("v", "v")), None, None)
    nodes.append(scan)
    if limited:
        nodes.append(Limit("limit", "T", number(1), None, "undefined"))
    on = Expr("lte", (col("v"), col("x")))
    join = Join("test", "bound", nodes[-1].id, kind, (JoinKey("y", "k"),), on)
    gate = Filter("selected", "test", Expr("lt", (col("x"), col("local"))))
    apply = LateralApply("lookup", "params", gate.id, (("bound", "a"),))
    output = (*names, "x", "y")
    if kind in {"left", "inner"}:
        output += ("k", "v")
    plan = Plan((*nodes, join, gate, apply), apply.id, output, ())
    return Snapshot((*tables, third), plan, unordered_result=True)


def nested_test(source, operation, *, expression="and"):
    *prefix, join, gate, apply = source.plan.nodes
    member = col("member")
    if operation == "in":
        call = InSubplan("member", "T", SubplanOutput("y", "Int64", True), SubplanOutput("k", "Int64", True),
                         (gate.id,), nullable=True, dependencies=("x", "y"), predicate=join.predicate)
    else:
        missing = Expr("eq", (col("y"), col("k")))
        predicate = Expr("and", (missing, join.predicate))
        call = ExistsSubplan("member", "T", predicate, ("x", "y"), (gate.id,))
    if expression == "not":
        member = Expr("not", (member,))
    condition = Expr("or" if expression == "or" else "and", (gate.predicate, member))
    selected = replace(gate, input=join.left, predicate=condition)
    plan = replace(source.plan, nodes=(*prefix, selected, apply), subplans=(call,))
    return replace(source, plan=plan)


def correlated_count(*, grouped=True, distinct=True, drop_key=False, limit=False):
    tables, nodes, names = lookup_inputs(distinct, drop_key)
    match = Expr("eq", (col("x"), col("local")), null_safe=True)
    nodes.append(Filter("match", "bound", match))
    if limit:
        nodes.append(Limit("first", "match", number(1), None, "undefined"))
    row = Projection("row", Expr("void", result_type="Void", nullable=False))
    nodes.append(Project("input", nodes[-1].id, (Projection("y", col("y")), row), False))
    count = AggregateTrait("row", "count", "n", "Uint64", False, False, False)
    nodes.append(Aggregate("group", "input", ("y",) if grouped else (), (count,), "undefined", False))
    output = (*names, "n")
    if grouped:
        nodes.append(Filter("having", "group", Expr("gt", (col("n"), number(0)))))
        # Shadow an outer field. The final row must still expose L.a.
        nodes.append(Project("mapped", "having", (
            Projection("a", col("y")), Projection("v", col("y")), Projection("n", col("n")),
        ), False))
        output = (*output, "v")
    nodes.append(LateralApply("lookup", "params", nodes[-1].id, (("bound", "a"),)))
    return Snapshot(tables, Plan(tuple(nodes), "lookup", output, ()), unordered_result=True)


def sliced_lookup(*, window=False, partition=("a", "b"), ordered=True, ascending=True, offset=None,
                  distinct=True, drop_key=False, checked=False, count=1):
    """Two rows can have equal y but different visible x. Every tie matters."""
    tables, nodes, names = lookup_inputs(distinct, drop_key)
    nodes.append(Filter("match", "bound", Expr("gte", (col("x"), col("local")))))
    order = (SortOrder("y", ascending, ascending),) if ordered else ()
    if order and not window:
        nodes.append(Sort("sort", "match", order, None, "undefined"))
    nodes.append(Project("copy", nodes[-1].id, (Projection("v", col("x")), Projection("y", col("y"))), False))
    if not window:
        skip = number(offset) if offset is not None else None
        nodes.append(Limit("take", "copy", number(count), skip, "undefined", ensure_at_most_one=checked))
    nodes.append(LateralApply("lookup", "params", nodes[-1].id, (("bound", "a"),)))
    output = (*names, "v", "y")
    if window:
        rank = Expr("window_row_number", result_type="Uint64", nullable=False, partition_by=partition,
                    order_by=order, window_name="w", execution_order=0, window_frame=WINDOW_RANK_FRAME)
        copies = tuple(Projection(k, col(k)) for k in output)
        nodes.append(Project("window", "lookup", (*copies, Projection("n", rank)), False, logical_window=True))
        where = Expr("lte", (col("n"), number(count)))
        if offset is not None:
            relative = Expr("sub", (col("n"), number(offset)), result_type="Uint64", nullable=False)
            where = Expr("and", (Expr("gt", (col("n"), number(offset))), Expr("lte", (relative, number(count)))))
        nodes.append(Filter("selected", "window", where))
    return Snapshot(tables, Plan(tuple(nodes), nodes[-1].id, output, ()), unordered_result=True)


def union_lookup():
    tables, nodes, _ = lookup_inputs(False, False)
    total = Expr("add", (col("local"), col("x")), result_type="Int64", nullable=True)
    first = Project("first", "bound", (Projection("sum", total),), False)
    bind = OuterBind("other", "S", "b", "Int64", True, "other_b")
    second = Project("second", bind.id, (Projection("y", col("y")), Projection("parameter", col("other_b"))), False)
    arms = (UnionInput(first.id, ("sum",)), UnionInput(second.id, ("parameter",)))
    union = UnionAll("branches", arms, ("v",), False)
    apply = LateralApply("lookup", "params", union.id, (("bound", "a"), (bind.id, "b")))
    nodes.extend((first, bind, second, union, apply))
    return Snapshot(tables, Plan(tuple(nodes), apply.id, ("a", "b", "v"), ()), unordered_result=True)


def scalar_slice(*, payload=False, **options):
    source = sliced_lookup(distinct=False, **options)
    body = []
    for node in source.plan.nodes:
        if isinstance(node, LateralApply) or node.id == "params":
            continue
        if node.id == "copy":
            node = replace(node, columns=(Projection("result", col("x" if payload else "y")),))
        body.append(node)
    site = Project("site", "L", (Projection("b", col("b")), Projection("value", col("sub"))), False)
    sub = ScalarSubplan("sub", "take", SubplanOutput("result", "Int64", True), ("site",), ("a",))
    return replace(source, plan=Plan((*body, site), site.id, ("b", "value"), (sub,)))


def scalar_payload(*, offset=None, ascending=True, key=("y",), nulls_distinct=False):
    """WHERE x = a ORDER BY y LIMIT 1 returning a separate payload z."""
    snapshot = scalar_slice(payload=True, offset=offset, ascending=ascending)
    outer, inner = snapshot.tables
    columns = (Column("x", "Int64", False), Column("y", "Int64", True), Column("z", "Int64", False))
    table = replace(inner, columns=columns, unique_keys=(UniqueKey(key, nulls_distinct),))
    nodes = []
    for node in snapshot.plan.nodes:
        if node.id == "S":
            node = replace(node, columns=(*node.columns, ScanColumn("z", "z")))
        elif node.id == "match":
            node = replace(node, predicate=Expr("eq", (col("x"), col("local"))))
        elif node.id == "sort":
            columns = (Projection("alias", col("y")), Projection("payload", col("z")))
            nodes.append(Project("rename", node.input, columns, False))
            node = replace(node, input="rename", order=(replace(node.order[0], column="alias"),))
        elif node.id == "copy":
            node = replace(node, columns=(Projection("result", col("payload")),))
        nodes.append(node)
    sub, = snapshot.plan.subplans
    sub = replace(sub, output=replace(sub.output, nullable=False))
    plan = replace(snapshot.plan, nodes=tuple(nodes), subplans=(sub,))
    return replace(snapshot, tables=(outer, table), plan=plan)


def explicit(before, after, bound=2):
    problem = build_logical_kernel_problem_for_tests(before, after, bound, 10000)
    assert problem.proof_method is None
    return solve(problem, SOLVER, bound, 10000).status


class LateralExpansionTest(unittest.TestCase):
    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_only_left_driven_joins_can_carry_each_invocation(self):
        for kind in ("left", "inner", "left_semi", "left_anti"):
            with self.subTest(kind=kind):
                source = nested_lookup(kind=kind)
                target = expand_lateral_joins(ValidatedPlan(source), row_bound=10**18).snapshot
                self.assertIsNot(source, target)
                self.assertEqual(explicit(source, target), "VERIFIED_BOUNDED")
        for source in (nested_lookup(kind="right"), nested_lookup(kind="full"), nested_lookup(limited=True)):
            self.assertIs(expand_lateral_joins(ValidatedPlan(source), row_bound=10**18).snapshot, source)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_nested_positive_membership_matches_true_rows_only(self):
        target = nested_lookup()
        for operation in ("in", "exists"):
            original = nested_test(target, operation)
            proof = build_transformation_pair_problem(original, target, 10**18, observation_snapshot=original,
                                                      structural_only=True)
            self.assertEqual(proof.proof_method, "logical_bag_congruence")
            self.assertEqual(explicit(original, target), "VERIFIED_BOUNDED")
            for expression in ("not", "or"):
                changed = nested_test(target, operation, expression=expression)
                self.assertIs(_inline_lateral_test(ValidatedPlan(changed)).snapshot, changed)
                self.assertEqual(explicit(changed, target), "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_union_keeps_each_arms_columns_and_parameter_bindings(self):
        source = union_lookup()
        target = expand_lateral_joins(ValidatedPlan(source)).snapshot
        union = target.plan.node_map()[target.plan.root]
        self.assertIsInstance(union, UnionAll)
        proof = build_transformation_pair_problem(source, target, 10**18, observation_snapshot=source, structural_only=True)
        self.assertEqual(proof.proof_method, "logical_bag_congruence")
        self.assertEqual(explicit(source, target), "VERIFIED_BOUNDED")

        # Return the inner value from the second branch in place of its
        # bound parameter. All types and output names still agree.
        def wrong_field(node):
            if node.id != union.inputs[1].node:
                return node
            return replace(node, columns=tuple(Projection(c.output, col("y")) if c.output == "parameter" else c
                                               for c in node.columns))

        wrong = replace(target, plan=replace(target.plan, nodes=tuple(map(wrong_field, target.plan.nodes))))
        self.assertIsNone(build_transformation_pair_problem(source, wrong, 10**18, observation_snapshot=source,
                                                            structural_only=True))
        self.assertEqual(explicit(source, wrong), "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_share_only_an_ordered_singleton_with_a_repeatable_result(self):
        bound = TableRowBounds(2, {"L": 1})
        for offset in (None, 1):
            with self.subTest(offset=offset):
                before = scalar_slice(offset=offset)
                form, = singleton_scalar_lookups(ValidatedPlan(before), 10**18)
                proof = build_transformation_pair_problem(before, form.snapshot, 10**18, observation_snapshot=before,
                                                          structural_only=True)
                self.assertEqual(proof.proof_method, "logical_bag_congruence")
                self.assertEqual(explicit(before, form.snapshot, bound), "VERIFIED_BOUNDED")
                wrong = scalar_slice(offset=offset, ascending=False)
                self.assertIsNone(build_transformation_pair_problem(wrong, form.snapshot, 10**18,
                                                                    observation_snapshot=wrong, structural_only=True))
                self.assertEqual(explicit(wrong, form.snapshot, bound), "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_terminal_limit_preserves_only_a_repeatable_scalar_slice(self):
        def page(snapshot):
            take = Limit("page", snapshot.plan.root, number(1), None, "undefined")
            return replace(snapshot, plan=replace(snapshot.plan, nodes=(*snapshot.plan.nodes, take), root=take.id))

        source = page(scalar_payload(offset=1))
        forms = list(singleton_scalar_lookups(ValidatedPlan(source), 10**18))
        self.assertTrue(forms)
        bound = TableRowBounds(2, {"L": 1})
        direct = forms[-1].snapshot
        self.assertEqual(explicit(source, direct, bound), "VERIFIED_BOUNDED")
        wrong = page(scalar_payload(offset=1, ascending=False))
        self.assertEqual(explicit(wrong, direct, bound), "COUNTEREXAMPLE")
        self.assertFalse(list(singleton_scalar_lookups(ValidatedPlan(page(scalar_slice(payload=True))), 10**18)))

    def test_never_share_arbitrary_peer_payloads_or_cardinality_errors(self):
        # Two invocations with the same a can choose different x among
        # peers of y. A shared lookup would couple those two choices.
        for options in (dict(payload=True), dict(ordered=False), dict(count=2), dict(checked=True)):
            with self.subTest(**options):
                before = ValidatedPlan(scalar_slice(**options))
                self.assertEqual(list(singleton_scalar_lookups(before, 10**18)), [])

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_share_a_payload_only_under_a_complete_null_safe_sort_key(self):
        bound = TableRowBounds(2, {"L": 1})
        for offset in (None, 1):
            with self.subTest(offset=offset):
                source = scalar_payload(offset=offset)
                forms = list(singleton_scalar_lookups(ValidatedPlan(source), 10**18))
                self.assertEqual(len(forms), 2)
                for form in forms:
                    self.assertEqual(explicit(source, form.snapshot, bound), "VERIFIED_BOUNDED")
                direct = forms[-1].snapshot
                proof = build_transformation_pair_problem(source, direct, 10**18, observation_snapshot=source,
                                                          structural_only=True)
                self.assertEqual(proof.proof_method, "logical_bag_congruence")
                wrong = scalar_payload(offset=offset, ascending=False)
                self.assertIsNone(build_transformation_pair_problem(wrong, direct, 10**18,
                                                                    observation_snapshot=wrong, structural_only=True))
                self.assertEqual(explicit(wrong, direct, bound), "COUNTEREXAMPLE")

        for ambiguous in (scalar_payload(key=("y", "z")), scalar_payload(nulls_distinct=True)):
            self.assertEqual(list(singleton_scalar_lookups(ValidatedPlan(ambiguous), 10**18)), [])

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_repeated_null_sort_keys_can_choose_different_payloads(self):
        source = scalar_payload(nulls_distinct=True)
        direct = list(singleton_scalar_lookups(ValidatedPlan(scalar_payload()), 10**18))[-1].snapshot
        wrong = replace(direct, tables=source.tables)
        self.assertIsNone(build_transformation_pair_problem(source, wrong, 10**18,
                                                            observation_snapshot=source, structural_only=True))
        bound = TableRowBounds(2, {}, {
            ("L", "a"): (0, 0), ("L", "b"): (0, 0),
            ("S", "x"): (0, 0), ("S", "y"): (0, 0), ("S", "z"): (0, 1),
        })
        self.assertEqual(explicit(source, wrong, bound), "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_equal_keys_can_choose_different_tied_payloads(self):
        source = scalar_slice(payload=True)
        form, = singleton_scalar_lookups(ValidatedPlan(scalar_slice()), 10**18)
        shared = form.snapshot

        def choose_payload(node):
            if not isinstance(node, Project):
                return node
            # Keep ORDER BY y but return x from the selected peer, once
            # for the entire group of outer occurrences with equal a.
            columns = tuple(Projection("result", col("x")) if c == Projection("result", col("y")) else c
                            for c in node.columns)
            return replace(node, columns=columns)

        nodes = tuple(map(choose_payload, shared.plan.nodes))
        wrong = replace(shared, plan=replace(shared.plan, nodes=nodes))
        self.assertNotEqual(wrong, shared)
        self.assertIsNone(build_transformation_pair_problem(source, wrong, 10**18, observation_snapshot=source,
                                                            structural_only=True))
        bound = TableRowBounds(2, {}, {("L", "a"): (0, 0), ("S", "y"): (1, 1), ("S", "x"): (0, 1)})
        self.assertEqual(explicit(source, wrong, bound), "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_preserve_existence_only_on_the_outer_key_and_check_empty_groups(self):
        source = sliced_lookup(ordered=False, drop_key=True)
        left, right, domain, *body = source.plan.nodes
        probe = Project("probe", left.id, (Projection("p", col("a")),), False)
        where = Filter("selected", probe.id, col("found"))
        exists = ExistsSubplan("found", right.id, Expr("gte", (col("x"), col("p"))), ("p",), (where.id,))
        before = replace(source, plan=Plan((left, right, probe, where), where.id, ("p",), (exists,)))
        domain = replace(domain, keys=("a",))
        true = Expr("literal", result_type="Bool", nullable=False, value=True)
        limit = source.plan.node_map()["take"]
        grouped = Aggregate(limit.id, limit.input, ("v",), (), "undefined", False)
        count = AggregateTrait("v", "count", "n", "Uint64", False, False, False)
        global_count = replace(grouped, keys=(), aggregates=(count,))
        for key, selector, valid in (("a", limit, True), ("a", replace(limit, count=number(0)), False),
                                     ("a", replace(limit, offset=number(1)), False), ("v", limit, False),
                                     ("a", grouped, True), ("a", global_count, False)):
            with self.subTest(key=key, selector=selector):
                join = Join("exists", probe.id, "lookup", "left_semi", (JoinKey("p", key, True),), true)
                lookup = tuple(selector if isinstance(n, Limit) else n for n in body)
                nodes = (left, right, probe, domain, *lookup, join)
                after = replace(source, plan=Plan(nodes, join.id, ("p",), ()))
                for lhs, rhs in ((before, after), (after, before)):
                    proof = build_transformation_pair_problem(
                        lhs, rhs, 10**18, observation_snapshot=before, structural_only=True,
                    )
                    self.assertEqual(proof is not None, valid)
                reference = explicit(before, after, TableRowBounds(2, {"L": 1}))
                self.assertEqual(reference, "VERIFIED_BOUNDED" if valid else "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_limit_with_ties_keeps_one_choice_per_invocation(self):
        for options in ({}, dict(ordered=False), dict(offset=1), dict(count=(1 << 64) - 1, offset=1)):
            with self.subTest(**options):
                before, after = sliced_lookup(**options), sliced_lookup(window=True, **options)
                problem = build_transformation_pair_problem(before, after, 10**18, observation_snapshot=before,
                                                            structural_only=True)
                self.assertEqual(problem.proof_method, "logical_bag_congruence")
                # One invocation and two right rows expose all peer orders.
                self.assertEqual(explicit(before, after, TableRowBounds(2, {"L": 1})), "VERIFIED_BOUNDED")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_changed_selection_exposes_a_difference(self):
        before = sliced_lookup()
        for options in (dict(partition=("a",)), dict(offset=1), dict(ascending=False), dict(ordered=False)):
            with self.subTest(**options):
                wrong = sliced_lookup(window=True, **options)
                self.assertIsNone(build_transformation_pair_problem(before, wrong, 10**18, observation_snapshot=before,
                                                                    structural_only=True))
                # A missing partition key needs two left rows. A different
                # order or slice needs two candidates in one invocation.
                cap = {"S": 1} if "partition" in options else {"L": 1}
                self.assertEqual(explicit(before, wrong, TableRowBounds(2, cap)), "COUNTEREXAMPLE")

    def test_decline_incomplete_keys_checked_limits_and_sequence_numbers(self):
        for options in (dict(drop_key=True), dict(distinct=False), dict(checked=True, count=2),
                        dict(window=True, partition=(), ordered=False)):
            with self.subTest(**options):
                validated = ValidatedPlan(sliced_lookup(**options))
                self.assertIs(expand_lateral_joins(validated), validated)

    def test_second_consumer_must_also_permit_bag_expansion(self):
        source = sliced_lookup(window=True)
        first = Limit("first", "lookup", number(1), None, "undefined")
        arms = tuple(UnionInput(root, source.plan.output) for root in ("selected", "first"))
        union = UnionAll("both", arms, source.plan.output, False)
        plan = Plan((*source.plan.nodes, first, union), union.id, union.output, ())
        original = ValidatedPlan(replace(source, plan=plan))
        self.assertIs(expand_lateral_joins(original), original)

    def test_numbering_must_fit_the_partition(self):
        before, after = sliced_lookup(), sliced_lookup(window=True)
        self.assertIsNone(build_transformation_pair_problem(before, after, 1 << 64, observation_snapshot=before,
                                                            structural_only=True))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_grouped_count_and_having_keep_invocations_separate(self):
        before = correlated_count()
        after = expand_lateral_joins(ValidatedPlan(before)).snapshot
        self.assertIsNot(before, after)
        problem = build_transformation_pair_problem(before, after, 10**18, observation_snapshot=before,
                                                    structural_only=True)
        self.assertEqual(problem.proof_method, "logical_bag_congruence")
        self.assertEqual(explicit(before, after), "VERIFIED_BOUNDED")

        # Change HAVING from COUNT(*) > 0 to COUNT(*) > 1.
        nodes = tuple(replace(n, predicate=Expr("gt", (col("n"), number(1))))
                      if isinstance(n, Filter) and n.predicate.kind == "gt" else n for n in after.plan.nodes)
        wrong = replace(after, plan=replace(after.plan, nodes=nodes))
        self.assertIsNone(build_transformation_pair_problem(before, wrong, 10**18, observation_snapshot=before,
                                                            structural_only=True))
        self.assertEqual(explicit(before, wrong), "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_nonunique_invocations_cannot_be_merged(self):
        original = correlated_count()
        expanded = expand_lateral_joins(ValidatedPlan(original)).snapshot
        duplicate = correlated_count(distinct=False)
        # Replacing the DISTINCT domain with an unrestricted read counts
        # input rows from duplicate invocations in the same group.
        nodes = tuple(replace(n, input="L") if n.id == "params" else n
                      for n in expanded.plan.nodes if n.id != "domain")
        wrong = replace(expanded, plan=replace(expanded.plan, nodes=nodes))
        self.assertEqual(explicit(duplicate, wrong), "COUNTEREXAMPLE")
        for before in (duplicate, correlated_count(drop_key=True), correlated_count(limit=True)):
            validated = ValidatedPlan(before)
            self.assertIs(expand_lateral_joins(validated), validated)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_global_void_count_restores_zero_for_empty_invocations(self):
        before = correlated_count(grouped=False, distinct=False)
        after = expand_lateral_joins(ValidatedPlan(before)).snapshot
        self.assertIsNot(before, after)
        self.assertEqual(explicit(before, after), "VERIFIED_BOUNDED")
