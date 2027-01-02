"""Cross-check logical filter reductions against complete row evaluation."""

import unittest
from dataclasses import replace

from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import TableRowBounds
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Aggregate, AggregateTrait, Column, Expr, Filter, Join, JoinKey, Limit, Plan, Project, Projection, Scan,
    ScanColumn, Snapshot, Sort, SortOrder, Table, UnionAll, UnionInput,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.logical_congruence import signature_match
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.logical_empty import total_empty_results
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.logical_union import filtered_union_match
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import (
    build_logical_kernel_problem_for_tests, replay_transformation_input, solve,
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


def _branches(*, last=3, field="x", optional=False, computed=False, disjunction=False, empty=False):
    """Three grouped uses of a table, each requesting one key value."""
    table = Table("facts", (Column("x", "Int64", True), Column("y", "Int64", True)), ())
    nodes = []
    for side, value in zip("abc", (1, 2, last)):
        name, key = side + "input", side + "key"
        source = field if side == "c" else "x"
        scan = Scan(side, table.name, (ScanColumn(source, name),), None, None)
        expression = _literal(3) if side == "c" and computed else _col(name)
        alias = Project(side + "p", scan.id, (Projection(key, expression),), False)
        group = Aggregate(side + "g", alias.id, (key,), (), "undefined", False)
        test = Expr("eq", (_literal(value), _col(key)))
        if side == "c" and disjunction:
            test = Expr("or", (test, _TRUE))
        nodes.extend((scan, alias, group, Filter(side + "f", group.id, test)))
    nodes.append(Join("ab", "af", "bf", "cross", (), _TRUE))
    nodes.append(Join("all", "ab", "cf", "left" if optional else "cross", (), _TRUE))
    if empty:
        nodes.append(Filter("empty", "all", replace(_TRUE, value=False)))
    return Snapshot((table,), Plan(tuple(nodes), nodes[-1].id, ("akey",), ()))


class RetainedUnionTest(unittest.TestCase):
    @staticmethod
    def changed(source, port):
        def edit(node):
            if node.id == f"arm{port}":
                return replace(node, columns=tuple(
                    replace(c, expression=_literal(17)) if c.output == "x" else c for c in node.columns))
            return node

        return replace(source, plan=replace(source.plan, nodes=tuple(map(edit, source.plan.nodes))))

    def compare(self, a, b, same):
        for pair in ((a, b), (b, a)):
            match = filtered_union_match(*map(ValidatedPlan, pair))
            self.assertEqual(match is not None, same)
            if same:
                self.assertEqual(match.check.rule, "same_retained_arms")
        if SOLVER:
            raw = build_logical_kernel_problem_for_tests(a, b, 1, 5000)
            self.assertIsNone(raw.proof_method)
            self.assertEqual(solve(raw, SOLVER, 1, 5000).status, "VERIFIED_BOUNDED" if same else "COUNTEREXAMPLE")

    def test_change_only_a_rejected_port(self):
        for tags, port, same, options in (
            ("ws", 1, True, {}), ("wss", 2, True, {}), ("wws", 2, True, {}),
            ("wws", 0, False, {}), ("sw", 0, False, {"swap": True}), ("ws", 1, False, {"disjunction": True}),
        ):
            with self.subTest(tags=tags, port=port, **options):
                plan = _tagged(tags, **options)
                self.compare(plan, self.changed(plan, port), same)

    def test_top_sort_accepts_the_same_surviving_bag(self):
        source = _tagged("ws")
        limit = Expr("literal", result_type="Uint64", nullable=False, value=1)
        top = Sort("top", source.plan.root, (SortOrder("value", True, True),), limit, "undefined")
        plan = replace(source, plan=replace(source.plan, nodes=(*source.plan.nodes, top), root=top.id))
        self.compare(plan, self.changed(plan, 1), True)

    def test_second_reader_can_see_the_changed_rows(self):
        source = _tagged("ws")
        all_values = Project("raw", "all", (Projection("raw", _col("value")),), False)
        combined = Join("pairs", "keep", "raw", "cross", (), _TRUE)
        nodes = (*source.plan.nodes, all_values, combined)
        plan = replace(source, plan=Plan(nodes, combined.id, ("raw",), ()))
        self.compare(plan, self.changed(plan, 1), False)

    def test_retain_guards_and_stop_at_other_consumers(self):
        for options in (dict(fail=True), dict(count=True)):
            plan = _tagged("ws", **options)
            self.assertIsNone(filtered_union_match(ValidatedPlan(plan), ValidatedPlan(self.changed(plan, 1))))


class EmptySelectionTest(unittest.TestCase):
    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_distinct_output_names_can_exchange_group_keys(self):
        plan = _branches()
        # The third filter still requests ckey=3. This output is a
        # copy of y, so a table with just x=1 and x=2 can supply it.
        nodes = plan.plan.node_map()
        nodes["c"] = replace(nodes["c"], columns=(ScanColumn("x", "cinput"), ScanColumn("y", "y")))
        nodes["cp"] = replace(nodes["cp"], columns=(*nodes["cp"].columns, Projection("y", _col("y"))))
        traits = tuple(AggregateTrait(a, "distinct", b, "Int64", True, False, False)
                       for a, b in (("y", "ckey"), ("ckey", "y")))
        nodes["cg"] = replace(nodes["cg"], keys=("ckey", "y"), aggregates=traits, distinct_all=True)
        changed = replace(plan, plan=replace(plan.plan, nodes=tuple(nodes.values())))
        control = _branches(empty=True)
        problem = build_logical_kernel_problem_for_tests(changed, control, 2, 5000)
        self.assertEqual(solve(problem, SOLVER, 2, 5000).status, "COUNTEREXAMPLE")
        self.assertFalse(total_empty_results((ValidatedPlan(changed), ValidatedPlan(control)), 2))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_one_sided_join_only_copies_the_visible_port(self):
        plan = _branches()
        for kind, empty in (("left_semi", True), ("right_semi", False)):
            # Both inputs call their column cinput. Only the left port
            # reads x. The right port reads the independent value y.
            branch = []
            for node in plan.plan.nodes:
                if node.id == "cp":
                    other = Scan("other", "facts", (ScanColumn("y", "cinput"),), None, None)
                    branch.extend((other, Join("one", "c", other.id, kind, (), _TRUE)))
                    node = replace(node, input="one")
                branch.append(node)
            changed = replace(plan, plan=replace(plan.plan, nodes=tuple(branch)))
            control = _branches(empty=True)
            problem = build_logical_kernel_problem_for_tests(changed, control, 2, 5000)
            self.assertEqual(solve(problem, SOLVER, 2, 5000).status,
                             "VERIFIED_BOUNDED" if empty else "COUNTEREXAMPLE")
            self.assertEqual(total_empty_results((ValidatedPlan(changed), ValidatedPlan(control)), 2) is not None, empty)

    def test_compare_required_stored_values_with_the_specific_table_cap(self):
        roots = ValidatedPlan(_branches()), ValidatedPlan(_branches(empty=True))
        check = total_empty_results(roots, TableRowBounds(10**18, {"facts": 2}))
        before, after = check.children
        self.assertEqual(before.children[0].rule, "insufficient_distinct_values")
        self.assertEqual(dict(before.children[0].facts),
                         {"table": "facts", "column": "x", "required_values": 3, "maximum_rows": 2})
        self.assertEqual(after.children[0].rule, "always_false_filter")
        self.assertFalse(total_empty_results(roots, 3))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_distinct_values_need_distinct_rows_only_on_mandatory_ports(self):
        control = _branches(empty=True)
        for rows, empty, options in (
            (2, True, {}), (3, False, {}), (2, False, {"last": 2}),
            (2, False, {"field": "y"}), (2, False, {"optional": True}),
            (2, False, {"computed": True}), (2, False, {"disjunction": True}),
        ):
            with self.subTest(rows=rows, **options):
                plan = _branches(**options)
                proof = total_empty_results((ValidatedPlan(plan), ValidatedPlan(control)), rows)
                self.assertEqual(proof is not None, empty)
                problem = build_logical_kernel_problem_for_tests(plan, control, rows, 5000)
                self.assertIsNone(problem.proof_method)
                self.assertEqual(solve(problem, SOLVER, rows, 5000).status,
                                 "VERIFIED_BOUNDED" if empty else "COUNTEREXAMPLE")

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
                self.assertEqual(total_empty_results(roots, 10**18) is not None, empty)
                problem = build_logical_kernel_problem_for_tests(plan, control, 2, 5000)
                self.assertIsNone(problem.proof_method)
                self.assertEqual(solve(problem, SOLVER, 2, 5000).status,
                                 "VERIFIED_BOUNDED" if empty else "COUNTEREXAMPLE")

    def test_unobserved_decimal_sum_needs_no_order_assumption(self):
        # Even two finite inputs can overflow. Changing SUM to MAX is
        # observable unless the final filter always discards the result.
        dtype = "Decimal(35,0)"
        table = Table("facts", (Column("x", dtype, True),), ())
        scan = Scan("read", table.name, (ScanColumn("x", "x"),), None, None)

        def example(op, *, visible=False, guard=False):
            nodes = [scan]
            if guard:
                two = Expr("literal", result_type="Uint64", nullable=False, value=2)
                nodes.append(Limit("check", scan.id, two, None, "undefined", ensure_at_most_one=True))
            trait = AggregateTrait("x", op, "v", dtype, True, False, False)
            nodes.append(Aggregate("g", nodes[-1].id, (), (trait,), "undefined", False))
            where = Filter("keep", nodes[-1].id, replace(_TRUE, value=visible))
            return Snapshot((table,), Plan((*nodes, where), where.id, ("v",), ()))

        roots = tuple(ValidatedPlan(example(op)) for op in ("sum", "max"))
        check = total_empty_results(roots, 10**18)
        self.assertIsNotNone(check)
        self.assertEqual(dict(check.children[0].facts)["totality"], "total_operators")
        for options in (dict(visible=True), dict(guard=True)):
            with self.subTest(**options):
                changed = ValidatedPlan(example("sum", **options))
                self.assertIsNone(total_empty_results((changed, roots[1]), 10**18))
                if SOLVER:
                    problem = build_logical_kernel_problem_for_tests(changed.snapshot, roots[1].snapshot, 2, 5000)
                    self.assertEqual(solve(problem, SOLVER, 2, 5000).status, "COUNTEREXAMPLE")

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


def _repeated_having(*, remove, weak=False, other_input=False, other_field=False,
                     partial=False, collapse=False, outer=False, swap=False, reverse=False, numbered=False):
    """Two independent uses of a summary, each joined to a second bag."""
    fields = tuple(Column(c, "Int32", True) for c in ("id", "part", "v", "alt"))
    tables = tuple(Table(t, fields, ()) for t in ("measures", "other", "facts"))
    nodes = []
    for side in "ab":
        source = "other" if other_input and side == "b" else "measures"
        read = Scan(side, source, tuple(ScanColumn(c.name, side + c.name) for c in fields), None, None)
        measure = "alt" if other_field and side == "b" else "v"
        nodes.append(read)
        keys = (side + "id", side + "part")
        if numbered:
            rank = Expr("window_row_number", result_type="Uint64", nullable=False,
                        order_by=(SortOrder(side + "v", True, True),), partition_by=(),
                        window_frame="rows_unbounded_preceding_current_row", window_name="ordinal",
                        execution_order=0)
            measure = "rn"
            original = tuple(Projection(c.output, _col(c.output)) for c in read.columns)
            outputs = original + (Projection(side + measure, rank),)
            nodes.append(Project(side + "rank", read.id, outputs, False, logical_window=True))
        dtype = "Uint64" if numbered else "Int32"
        max_value = AggregateTrait(side + measure, "max", side + "mx", dtype, not numbered, False, False)
        summary = Aggregate(side + "summary", nodes[-1].id, keys, (max_value,), "undefined", False)
        threshold = replace(_literal(0 if weak and side == "b" else 1), result_type=dtype)
        test = Expr("gt", (_col(side + "mx"), threshold))
        keep = Filter(side + "keep", summary.id, _TRUE if remove and side == "a" else test)
        columns = (ScanColumn("id", side + "x"), ScanColumn("part", side + "y"))
        facts = Scan(side + "facts", "facts", columns, None, None)
        links = tuple(JoinKey(c.output, k) for c, k in zip(columns, keys))
        linked = Join(side + "matched", facts.id, keep.id, "inner", links, _TRUE)
        # Match the group through aliases equated to its complete key.
        retained = (side + "x",) if collapse else (side + "x", side + "y")
        count = AggregateTrait(side + "x", "count", side + "n", "Uint64", False, False, False)
        totals = Aggregate(side + "totals", linked.id, retained, (count,), "undefined", False)
        nodes.extend((summary, keep, facts, linked, totals))
    left, right = ("a", "b") if not reverse else ("b", "a")
    fields = "x" if partial or collapse else "xy"
    keys = tuple(JoinKey(left + l, right + r) for l, r in zip(fields, fields[::-1] if swap else fields))
    nodes.append(Join("pairs", left + "totals", right + "totals", "left" if outer else "inner", keys, _TRUE))
    return Snapshot(tables, Plan(tuple(nodes), "pairs", ("ax", "an", "bn"), ()))


class SelectedGroupKeyTest(unittest.TestCase):
    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_equal_keys_must_identify_the_same_independent_filtered_producer(self):
        for expected, options in (
            (True, {}),
            (True, {"reverse": True}),
            (False, {"weak": True}),
            (False, {"other_input": True}),
            (False, {"other_field": True}),
            (False, {"partial": True}),
            (False, {"swap": True}),
            (False, {"collapse": True}),
            (False, {"outer": True}),
        ):
            with self.subTest(**options):
                left, right = (_repeated_having(remove=value, **options) for value in (False, True))
                match = signature_match(left, right, before_evaluation=True, row_bound=10**18,
                                        schemas=(ValidatedPlan(left).schemas, ValidatedPlan(right).schemas))
                if expected:
                    self.assertIsNotNone(match)
                    self.assertEqual(dict(match.check.facts)["strategy"], "selected_group_keys")
                else:
                    self.assertIsNone(match)
                problem = build_logical_kernel_problem_for_tests(left, right, 2, 10000)
                self.assertIsNone(problem.proof_method)
                self.assertEqual(solve(problem, SOLVER, 2, 10000).status,
                                 "VERIFIED_BOUNDED" if expected else "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_two_row_numbers_can_choose_different_keys(self):
        # Tied peers can receive ordinal two in opposite orders. With
        # both filters the join may be empty. With one it always has a row.
        pair = tuple(_repeated_having(remove=value, numbered=True) for value in (False, True))
        schemas = tuple(ValidatedPlan(s).schemas for s in pair)
        self.assertIsNone(signature_match(*pair, before_evaluation=True, row_bound=10**18, schemas=schemas))
        rows = [dict(id=i, part=1, v=0, alt=0) for i in (1, 2)]
        inputs = {"facts": rows, "measures": rows, "other": []}
        result = replay_transformation_input(*pair, 2, SOLVER, inputs, observation_snapshot=pair[0], timeout_ms=5000)
        self.assertEqual(result.status, "COUNTEREXAMPLE")
