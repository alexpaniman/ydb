"""Cross-check projection forwarding and exercise its order and demand boundaries."""

import subprocess
import unittest
from dataclasses import replace

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import relation, smt
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import TableRowBounds, resolve_table_bounds
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.conditional_proofs import verify_logical_inputs
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.conditions import Condition
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Aggregate, AggregateTrait, AverageStateType, BINARY64_ORDER_COMPARISON, BINARY64_SEMANTIC_MODE, Column, Expr, Filter, Join, JoinKey, LateralApply, Limit,
    EmptySource, MarkJoin, OuterBind, Plan, Project, Projection, ScalarSubplan, Scan, ScanColumn, Snapshot, Sort, SortOrder, SubplanOutput, Table,
    UnionAll, UnionInput, VarianceStateType, parse_snapshot,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.projection_congruence import (
    common_result_maps, projected_observation, projection_match, reassociated_union_observation,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.scalar import Encoder
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.terminal_order import logical_terminal
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import (
    build_logical_kernel_problem_for_tests, build_transformation_pair_problem, replay_transformation_input, solve,
)
from .test_join import SOLVER
from .test_subplans import (
    _correlated_scalar_snapshot, _exists_snapshot, _in_snapshot, _nested_scalar_in_snapshot, _scan_scalar_snapshot,
)
from .test_window_rank import _snapshot as rank_spec


def col(name):
    return Expr("column", column=name)


def literal(kind, value):
    return Expr("literal", result_type=kind, nullable=False, value=value)


def project(key, source, *mapping):
    return Project(key, source, tuple(Projection(dest, col(src)) for dest, src in mapping), False)


def proof(left, right):
    return projected_observation(ValidatedPlan(left), ValidatedPlan(right))


class ProjectionCongruenceTest(unittest.TestCase):
    def setUp(self):
        self.table = Table("t", tuple(Column(k, "Uint64", False) for k in ("v", "n", "m")), ())
        self.scan = Scan("read", "t", tuple(ScanColumn(k, k) for k in ("v", "n", "m")), None, None)

    def plan(self, nodes, output):
        return Snapshot((self.table,), Plan(tuple(nodes), nodes[-1].id, tuple(output), ()))

    def test_sort_reversal_requires_a_fixed_value_on_the_actual_input(self):
        lookup = replace(self.table, name="lookup")
        read = Scan("other", lookup.name, (ScanColumn("n", "fk"), ScanColumn("v", "value")), None, None)
        fixed = Expr("eq", (literal("Uint32", 1), col("value")))

        def example(kind, *, reverse=False, wide=False, swap=False):
            test = Expr("or", (fixed, Expr("eq", (col("value"), literal("Uint64", 2))))) if wide else fixed
            keep = Filter("selected", read.id, test)
            join = Join("pairs", self.scan.id, keep.id, kind, (JoinKey("n", "fk"),), literal("Bool", True))
            aliases = project("map", join.id, ("k", "fk" if swap else "value"), ("out", "v"))
            keys = (SortOrder("k", not reverse, not reverse), SortOrder("out", True, True))
            order = Sort("sorted", aliases.id, keys, literal("Uint64", 1), "undefined")
            plan = self.plan((self.scan, read, keep, join, aliases, order), ("out",))
            return replace(plan, tables=(self.table, lookup))

        for kind, change, same in (("inner", {}, True), ("left", {}, False),
                                   ("inner", dict(wide=True), False), ("inner", dict(swap=True), False)):
            with self.subTest(kind=kind, **change):
                a, b = (example(kind, reverse=r, **change) for r in (False, True))
                match = projection_match(ValidatedPlan(a), ValidatedPlan(b))
                self.assertEqual(match is not None, same)
                if SOLVER:
                    data = {"t": [dict(v=i, n=i, m=1) for i in (1, 2)],
                            "lookup": [dict(n=1, v=1, m=1), dict(n=2, v=1 if change.get("swap") else 2, m=1)]}
                    result = replay_transformation_input(a, b, 2, SOLVER, data, observation_snapshot=a, timeout_ms=5000)
                    self.assertEqual(result.status, "WITNESS_NOT_REPRODUCED" if same else "COUNTEREXAMPLE")

    def test_only_a_single_global_result_ties_without_a_filter(self):
        def candidate(keys, reverse):
            total = AggregateTrait("v", "sum", "s", "Uint64", not keys, False, False)
            group = Aggregate("counts", self.scan.id, keys, (total,), "undefined", False)
            sort = Sort("sorted", group.id, (SortOrder("s", not reverse, True),), literal("Uint64", 1), "undefined")
            return self.plan((self.scan, group, sort), ("s",))

        for keys in ((), ("n",)):
            with self.subTest(keys=keys):
                a, b = (candidate(keys, reverse) for reverse in (False, True))
                self.assertEqual(projection_match(ValidatedPlan(a), ValidatedPlan(b)) is not None, not keys)
                if SOLVER:
                    problem = build_logical_kernel_problem_for_tests(a, b, 2, 5000)
                    self.assertEqual(solve(problem, SOLVER, 2, 5000).status,
                                     "COUNTEREXAMPLE" if keys else "VERIFIED_BOUNDED")

    def test_constant_sort_keys_keep_ties_and_reject_padding(self):
        lookup = replace(self.table, name="lookup")
        bound = TableRowBounds(2, {"lookup": 1})

        def example(kind, *, reverse=False, reverse_visible=False):
            scan = Scan("other", lookup.name, (ScanColumn("n", "fk"),), None, None)
            item = Project("map", scan.id, (Projection("fk", col("fk")),
                                           Projection("fixed", literal("Uint64", 7))), False)
            join = Join("pairs", self.scan.id, item.id, kind, (JoinKey("n", "fk"),), literal("Bool", True))
            keys = (SortOrder("fixed", not reverse, not reverse), SortOrder("v", not reverse_visible, True))
            sort = Sort("sorted", join.id, keys, literal("Uint64", 1), "undefined")
            plan = self.plan((self.scan, scan, item, join, sort), ("v",))
            return replace(plan, tables=(self.table, lookup))

        for kind, change, same in (("inner", {"reverse": True}, True), ("left", {"reverse": True}, False),
                                   ("inner", {"reverse_visible": True}, False)):
            with self.subTest(kind=kind, **change):
                a, b = example(kind), example(kind, **change)
                match = projection_match(ValidatedPlan(a), ValidatedPlan(b))
                self.assertEqual(match is not None, same)
                if same:
                    self.assertIn("constant_sort_keys", {child.rule for child in match.check.children})
                if SOLVER and kind == "left":
                    data = {"t": [dict(v=i, n=i, m=1) for i in (1, 2)], "lookup": [dict(n=1, v=1, m=1)]}
                    answer = replay_transformation_input(a, b, bound, SOLVER, data, observation_snapshot=a, timeout_ms=5000)
                    self.assertEqual(answer.status, "COUNTEREXAMPLE", answer.reason)
                elif SOLVER:
                    problem = build_logical_kernel_problem_for_tests(a, b, bound, 5000)
                    self.assertEqual(solve(problem, SOLVER, bound, 5000).status,
                                     "VERIFIED_BOUNDED" if same else "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_only_a_total_unobserved_global_count_can_become_a_single_empty_row(self):
        source = Scan("source", "t", (ScanColumn("n", "k"),), None, None)
        total = AggregateTrait("k", "count", "c", "Uint64", False, False, False)
        group = Aggregate("counts", source.id, (), (total, replace(total, output="other")), "undefined", False)
        true = literal("Bool", True)
        join = Join("join", group.id, self.scan.id, "cross", (), true)
        unit = EmptySource(group.id)
        after = self.plan((unit, self.scan, join), ("v",))

        def check(nodes, equivalent):
            before = self.plan(nodes, ("v",))
            self.assertEqual(proof(before, after), "bag" if equivalent else None)
            raw = build_logical_kernel_problem_for_tests(before, after, 2, 5000)
            self.assertEqual(solve(raw, SOLVER, 2, 5000).status,
                             "VERIFIED_BOUNDED" if equivalent else "COUNTEREXAMPLE")

        check((source, group, self.scan, join), True)
        # A filtered-out count input still gives one occurrence for every right row.
        check((replace(source, predicate=literal("Bool", False)), group, self.scan, join), True)
        # Grouping can duplicate the right side. A predicate can read a count
        # even though the count does not appear in the final schema.
        check((source, replace(group, keys=("k",)), self.scan, join), False)
        read_count = Filter("selected", join.id, Expr("gt", (col("other"), literal("Uint64", 1))))
        check((source, group, self.scan, join, read_count), False)

    def test_unused_global_count_keeps_an_input_guard_and_shared_consumers(self):
        guard = Project("g", self.scan.id, (Projection("k", col("v"), require_at_most_one="n"),), False)
        count = AggregateTrait("k", "count", "c", "Uint64", False, False, False)
        group = Aggregate("counts", guard.id, (), (count,), "undefined", False)
        join = Join("join", group.id, self.scan.id, "cross", (), literal("Bool", True))
        before = self.plan((self.scan, guard, group, join), ("v",))
        after = self.plan((self.scan, EmptySource(group.id), join), ("v",))
        self.assertIsNone(proof(before, after))

        # One use observes only multiplicity, another reads the value.
        alias = project("alias", group.id, ("second", "c"))
        both = Join("both", join.id, alias.id, "cross", (), literal("Bool", True))
        group = replace(group, input=self.scan.id, aggregates=(replace(count, input="n"),))
        changed = replace(group, input="filtered")
        drop = Filter("filtered", self.scan.id, literal("Bool", False))
        first = self.plan((self.scan, group, join, alias, both), ("v", "second"))
        second = self.plan((self.scan, drop, changed, join, alias, both), ("v", "second"))
        self.assertIsNone(proof(first, second))

    def test_unused_reductions_can_disappear_only_after_checking_every_use(self):
        mean = AggregateTrait("v", "avg", "a", "Double", False, False, False,
                              AverageStateType("Double", "Uint64", False, "integral_double_v1", "Uint64", 2))
        total = AggregateTrait("n", "count", "c", "Uint64", False, False, False)
        high = AggregateTrait("n", "max", "hi", "Uint64", False, False, False)
        full = Aggregate("g", self.scan.id, ("m",), (total, high, mean), "undefined", False)
        reduced = replace(full, aggregates=(high,))
        aliases = project("p", "g", ("key", "m"), ("value", "hi"), ("unused", "a"), ("copies", "c"))
        pruned = replace(aliases, columns=aliases.columns[:2])

        def result(group, forwarding, *suffix):
            return replace(self.plan((self.scan, group, forwarding, *suffix), ("key", "value")),
                           semantic_mode=BINARY64_SEMANTIC_MODE)

        a, b = result(full, aliases), result(reduced, pruned)
        for x, y in ((a, b), (b, a)):
            self.assertEqual(proof(x, y), "bag")
            self.assertIsNone(projected_observation(ValidatedPlan(x), ValidatedPlan(y), preserve_traits=True))
        # Two uses of the same stream. The count is observable through
        # one filter, even though neither union arm returns the count.
        keep = Filter("selected", "p", Expr("gt", (col("copies"), literal("Uint64", 1))))
        arms = tuple(UnionInput(source, ("key", "value")) for source in ("p", keep.id))
        union = UnionAll("both", arms, ("key", "value"), False)
        left = result(full, aliases, keep, union)
        right = result(reduced, pruned, replace(keep, predicate=literal("Bool", True)), union)
        self.assertIsNone(proof(left, right))
        if SOLVER:
            for x, y, expected in ((a, b, "VERIFIED_BOUNDED"), (left, right, "COUNTEREXAMPLE")):
                problem = build_logical_kernel_problem_for_tests(x, y, 2, 5000)
                self.assertEqual(solve(problem, SOLVER, 2, 5000).status, expected)

    def test_duplicate_reductions_share_one_group_visitation(self):
        table = Table("t", tuple(Column(k, "Int64", True) for k in ("v", "m")), ())
        read = Scan("s", table.name, tuple(ScanColumn(k, k) for k in ("v", "m")), None, None)
        mean = AggregateTrait("v", "avg", "a", "Double", True, False, False,
                              AverageStateType("Double", "Uint64", True, "integral_double_v1", "Int64", 2))
        variance = AggregateTrait("v", "stddev_samp", "s", "Double", True, False, False, VarianceStateType("Int64", True))
        traits = (mean, variance, replace(variance, output="copy_s"), replace(mean, output="copy_a"))
        group = Aggregate("group", read.id, (), traits, "undefined", False)
        outputs = tuple(t.output for t in traits)
        before = Snapshot((table,), Plan((read, group), group.id, outputs, ()), semantic_mode=BINARY64_SEMANTIC_MODE)
        reduced = replace(group, aggregates=traits[:2])
        copied = project("copied", reduced.id, ("a", "a"), ("s", "s"), ("copy_s", "s"), ("copy_a", "a"))
        after = replace(before, plan=Plan((read, reduced, copied), copied.id, outputs, ()))
        self.assertEqual(proof(before, after), "bag")
        for changed in (replace(group, aggregates=(*traits[:3], replace(traits[3], input="m"))),
                        replace(group, aggregates=(*traits[:3], replace(variance, output="copy_a")))):
            self.assertIsNone(proof(replace(before, plan=replace(before.plan, nodes=(read, changed))), after))
        if SOLVER:
            # The raw binary64 check compares all pairs of visitation orders.
            # Hold the non-NULL input constant in the two-row cross-check.
            for bound in (1, resolve_table_bounds(2, [], before.tables, ["t.v=1..1"])):
                raw = build_logical_kernel_problem_for_tests(before, after, bound, 5000)
                self.assertIsNone(raw.proof_method)
                result = solve(raw, SOLVER, timeout_ms=5000)
                self.assertEqual(result.status, "VERIFIED_BOUNDED")
                self.assertEqual(result.row_bound, bound)

    def test_common_partial_result_expression_needs_the_entire_eligible_bag(self):
        table = Table("t", (Column("k", "Uint64", False), Column("v", "String", True)), ())
        read = Scan("s", table.name, (ScanColumn("k", "k"), ScanColumn("v", "v")), None, None)
        low = Expr("gt", (col("k"), literal("Uint64", 1)))
        high = Expr("lt", (col("k"), literal("Uint64", 9)))
        where = Filter("selected", read.id, Expr("and", (low, high)))
        concat = Expr("text_call", (col("v"), col("v")), result_type="String", nullable=True, fingerprint="Concat")
        name = Project("p", where.id, (Projection("name", concat),), False)
        first = Filter("first", read.id, low)
        last = replace(where, input=first.id, predicate=high)

        def form(*nodes):
            return ValidatedPlan(Snapshot((table,), Plan((read, *nodes), nodes[-1].id, ("name",), ())))

        left, right = form(where, name), form(first, last, name)
        self.assertTrue(common_result_maps(left, right, 2, 2))
        self.assertTrue(common_result_maps(left, right, 10**18, None))
        self.assertFalse(common_result_maps(left, right, 2, 1))
        self.assertFalse(common_result_maps(left, form(first, replace(last, predicate=low), name), 2, 2))
        other = replace(name, columns=(Projection("name", replace(concat, args=(col("v"), literal("String", "")))),))
        self.assertFalse(common_result_maps(left, form(first, last, other), 2, 2))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_logical_top_sort_is_one_private_sort_and_one_ordered_limit(self):
        def check(left, right, matches):
            observed = projected_observation(ValidatedPlan(left), ValidatedPlan(right), require_layout_change=False, expand_top_sort=True)
            self.assertEqual(observed is not None, matches)
            match = projection_match(ValidatedPlan(left), ValidatedPlan(right),
                                     require_layout_change=False, expand_top_sort=True)
            if matches:
                self.assertEqual(match.observation, observed)
                self.assertEqual(match.check.rule, "equal_consumer_signatures")
                self.assertTrue(dict(match.check.facts)["expanded_top_sort"])
                self.assertEqual(dict(match.check.facts)["output_terms"], len(left.plan.output))
            else:
                self.assertIsNone(match)
            raw = build_logical_kernel_problem_for_tests(left, right, 2, 10000)
            self.assertIsNone(raw.proof_method)
            self.assertEqual(solve(raw, SOLVER, 2, 10000).status, "VERIFIED_BOUNDED" if matches else "COUNTEREXAMPLE")

        s = self.scan
        one = literal("Uint64", 1)
        full = Sort("sorted", s.id, (SortOrder("m", True, False),), None, "undefined")
        take = Limit("take", full.id, one, None, "undefined")
        top = replace(full, id="top", limit=one)
        before = self.plan((s, full, take), ("v",))
        after = self.plan((s, top), ("v",))
        check(before, after, True)
        check(self.plan((s, full, replace(take, offset=one)), ("v",)), after, False)
        check(before, self.plan((s, replace(top, limit=literal("Uint64", 0))), ("v",)), False)
        check(before, self.plan((s, replace(top, order=(SortOrder("m", False, False),))), ("v",)), False)

        # Both consumers of one prefix see the same tied row. Separate
        # logical TopSort occurrences can pick two different rows.
        both = UnionAll("both", (UnionInput(take.id, ("v",)), UnionInput(take.id, ("v",))), ("v",), False)
        reused = self.plan((s, full, take, both), ("v",))
        same = replace(both, inputs=(UnionInput(top.id, ("v",)), UnionInput(top.id, ("v",))))
        check(reused, self.plan((s, top, same), ("v",)), True)
        other = replace(top, id="other")
        independent = replace(same, inputs=(same.inputs[0], UnionInput(other.id, ("v",))))
        check(reused, self.plan((s, top, other, independent), ("v",)), False)

        # Moving a scalar lookup across the cutoff can raise a cardinality
        # error for an outer row which the original LIMIT discards.
        lookup = replace(s, id="lookup", columns=(ScanColumn("n", "x"),))
        bind = OuterBind("bind", lookup.id, "v", "Uint64", False, output="outer")
        matches = Filter("matches", bind.id, Expr("lte", (col("x"), col("outer"))))
        checked = Project("checked", take.id, (Projection("value", col("$lookup")), Projection("m", col("m"))), False)
        sub = ScalarSubplan("$lookup", matches.id, SubplanOutput("x", "Uint64", False), (checked.id,), ("v",))
        late = self.plan((s, lookup, bind, matches, full, take, checked), ("value",))
        early = self.plan((s, lookup, bind, matches, replace(checked, input=s.id), replace(top, input=checked.id)), ("value",))
        check(replace(late, plan=replace(late.plan, subplans=(sub,))),
              replace(early, plan=replace(early.plan, subplans=(sub,))), False)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_top_sort_requires_total_nested_calls_and_the_same_payload(self):
        table = Table("t", (Column("k", "Uint64", False), Column("url", "String", True)), ())
        scan = Scan("read", "t", (ScanColumn("k", "k"), ScanColumn("url", "url")), None, None)
        host = Expr("opaque", (col("url"),), result_type="String", nullable=True, fingerprint="native-pure-udf-v1:Url.GetHost")
        key = replace(host, args=(host,), fingerprint="native-pure-udf-v1:Url.CutWWW")

        def plan(expr, fused):
            project = Project("p", scan.id, (Projection("k", col("k")), Projection("result", expr)), True)
            one = literal("Uint64", 1)
            sort = Sort("sorted", project.id, (SortOrder("k", True, False),), one if fused else None, "undefined")
            nodes = (scan, project, sort) if fused else (scan, project, sort, Limit("take", sort.id, one, None, "undefined"))
            return Snapshot((table,), Plan(nodes, nodes[-1].id, ("result",), ()))

        def proof(a, b):
            return projected_observation(ValidatedPlan(plan(a, False)), ValidatedPlan(plan(b, True)),
                                         require_layout_change=False, expand_top_sort=True)

        self.assertEqual(proof(key, key), "sequence")
        self.assertIsNone(proof(key, replace(key, fingerprint=host.fingerprint)))
        partial = replace(key, args=(replace(host, fingerprint="unreviewed"),))
        self.assertIsNone(proof(partial, partial))
        raw = build_logical_kernel_problem_for_tests(plan(key, False), plan(key, True), 2, 10000)
        self.assertIsNone(raw.proof_method)
        self.assertEqual(solve(raw, SOLVER, 2, 10000).status, "VERIFIED_BOUNDED")

    def _union_prefix_plans(self, output):
        key, value = Column("key", "Uint64", True), Column("value", "Uint64", False)
        tables = tuple(Table(name, (key, value), ()) for name in ("left", "right"))
        left, right = tuple(Scan(name, name, (ScanColumn("value", name + ".v"), ScanColumn("key", name + ".k")), None, None)
                            for name in ("left", "right"))
        union = UnionAll("u", (UnionInput(left.id, ("left.v", "left.k")), UnionInput(right.id, ("right.v", "right.k"))),
                         ("v", "k"), False)
        one = literal("Uint64", 1)
        top = Sort("top", union.id, (SortOrder("k", True, True),), one, "undefined")
        local = Sort("local", right.id, (SortOrder("right.k", True, True),), one, "undefined")
        limited = replace(union, inputs=(union.inputs[0], replace(union.inputs[1], node=local.id)))

        def snapshot(*tail):
            return Snapshot(tables, Plan((left, right, *tail), tail[-1].id, output, ()))

        return snapshot, union, top, local, limited

    def test_top_sort_cannot_skip_a_nullable_payload_check_in_a_private_arm(self):
        snapshot, union, top, local, limited = self._union_prefix_plans(("v", "k"))
        # A present key can occupy the only slot ahead of a failing NULL.
        top = replace(top, order=(SortOrder("k", True, False),))
        local = replace(local, order=(SortOrder("right.k", True, False),))
        mapped = Project("payload", "right", (
            Projection("right.k", col("right.k")),
            Projection("right.v", col("right.k"), error_on_null=True, require_total=True),
        ), False)
        arm = replace(union.inputs[1], node=mapped.id)
        full = replace(union, inputs=(union.inputs[0], arm))
        before = snapshot(mapped, full, top)
        after = snapshot(mapped, replace(local, input=mapped.id), limited, top)
        for a, b in ((before, after), (after, before)):
            self.assertIsNone(projected_observation(ValidatedPlan(a), ValidatedPlan(b),
                                                    require_layout_change=False, expand_top_sort=True))
            self.assertIsNone(build_transformation_pair_problem(
                a, b, 2, observation_snapshot=before, structural_only=True))

    def test_completed_average_union_prefix_requires_stable_means_and_visible_ties(self):
        table = Table("sales", (Column("k", "Int64", True), Column("v", "Int64", True)), ())
        read = Scan("read", table.name, (ScanColumn("k", "k"), ScanColumn("v", "v")), None, None)
        avg = AggregateTrait("v", "avg", "m", "Double", True, False, False,
                             AverageStateType("Double", "Uint64", True, "integral_double_v1", "Int64", 2))
        group = Aggregate("g", read.id, ("k",), (avg,), "undefined", False)
        other = replace(group, id="other")
        union = UnionAll("both", (UnionInput(group.id, ("k", "m")), UnionInput(other.id, ("k", "m"))),
                         ("key", "mean"), False)
        one = literal("Uint64", 1)
        order = (SortOrder("mean", True, True, BINARY64_ORDER_COMPARISON), SortOrder("key", True, True))
        top = Sort("sorted", union.id, order, one, "undefined")
        local = Sort("local", other.id, (replace(order[0], column="m"), replace(order[1], column="k")),
                     one, "undefined")
        limited = replace(union, inputs=(union.inputs[0], replace(union.inputs[1], node=local.id)))

        def plan(*tail):
            # The rewrite also reads the second group's input independently.
            second = (replace(read, id="copy"), replace(other, input="copy")) if limited in tail else (other,)
            return Snapshot((table,), Plan((read, group, *second, *tail), top.id, union.output, ()),
                            semantic_mode=BINARY64_SEMANTIC_MODE)

        full = plan(union, top)
        candidate = plan(local, limited, top)
        self.assertIsNone(logical_terminal(ValidatedPlan(candidate)))
        self.assertIsNotNone(logical_terminal(ValidatedPlan(candidate), stable_avg_union=True))
        # A local prefix alone provides no arithmetic certificate.
        self.assertIsNone(build_transformation_pair_problem(
            full, candidate, 10, observation_snapshot=full, structural_only=True))
        bound = resolve_table_bounds(10**12, [], full.tables, ["sales.v=0..1000"])
        for size in (2, bound):
            problem = build_transformation_pair_problem(full, candidate, size, observation_snapshot=full, structural_only=True)
            self.assertEqual((problem.proof_method, problem.observation_kind), ("logical_bag_congruence", "sequence"))
        check = verify_logical_inputs(full, candidate, full, 10, Condition.AVERAGE)
        self.assertTrue(check.proved)
        self.assertEqual((len(check.inputs), check.observation), (2, "sequence"))
        for change in (replace(local, limit=literal("Uint64", 0)),
                       replace(local, order=(replace(local.order[0], ascending=False), local.order[1])),
                       replace(local, order=(local.order[0], replace(local.order[1], nulls_first=False)))):
            changed = plan(change, limited, top)
            self.assertFalse(verify_logical_inputs(full, changed, full, 10, Condition.AVERAGE).proved)
            self.assertIsNone(build_transformation_pair_problem(full, changed, bound, observation_snapshot=full, structural_only=True))
        for change in (replace(top, limit=literal("Uint64", 0)),
                       replace(top, order=(replace(order[0], ascending=False), order[1]))):
            self.assertIsNone(build_transformation_pair_problem(
                full, plan(local, limited, change), bound, observation_snapshot=full, structural_only=True))
        hidden = plan(union, replace(top, order=order[:1]))
        self.assertIsNone(logical_terminal(ValidatedPlan(hidden), stable_avg_union=True))

    def test_global_prefix_covers_private_union_arm_prefixes(self):
        snapshot, union, top, local, limited = self._union_prefix_plans(("v",))
        full = replace(top, id="sorted", limit=None)
        take = Limit("take", full.id, top.limit, None, "undefined")

        def check(before, after, matches, *, raw=True):
            observation = projected_observation(ValidatedPlan(before), ValidatedPlan(after),
                                                require_layout_change=False, expand_top_sort=True)
            self.assertEqual(observation is not None, matches)
            if SOLVER and raw:
                # The right arm can have two tied or duplicate rows with nullable
                # keys. Either can win the single slot, alongside an independent left row.
                bound = TableRowBounds(2, {"left": 1})
                p = build_logical_kernel_problem_for_tests(before, after, bound, 20000)
                self.assertIsNone(p.proof_method)
                self.assertEqual(solve(p, SOLVER, bound, 20000).status, "VERIFIED_BOUNDED" if matches else "COUNTEREXAMPLE")

        before = snapshot(union, full, take)
        check(before, snapshot(local, limited, top), True)
        check(before, snapshot(replace(local, limit=literal("Uint64", 3)), limited, top), True)
        wrong_orders = (SortOrder("right.v", True, True), SortOrder("right.k", False, True), SortOrder("right.k", True, False))
        for change in (replace(local, limit=literal("Uint64", 0)), *(replace(local, order=(key,)) for key in wrong_orders)):
            with self.subTest(local=change):
                check(before, snapshot(change, limited, top), False)

        def extra(root, source, field):
            return UnionAll("both", (UnionInput(root, ("v",)), UnionInput(source, (field,))), ("v",), False)

        # A second consumer can observe the discarded rows of the local top or union.
        check(snapshot(union, full, take, extra(take.id, local.input, "right.v")),
              snapshot(local, limited, top, extra(top.id, local.id, "right.v")), False)
        check(snapshot(union, full, take, extra(take.id, union.id, "v")),
              snapshot(local, limited, top, extra(top.id, union.id, "v")), False)

        # Two ports of the same union also reuse the same local choice.
        both_right = replace(union, inputs=(*union.inputs, union.inputs[1]))
        reused = replace(limited, inputs=(*limited.inputs, limited.inputs[1]))
        check(snapshot(both_right, full, take), snapshot(local, reused, top), False, raw=False)

    def test_global_sort_hides_a_private_comparator_only_while_the_whole_arm_fits(self):
        snapshot, _, top, local, limited = self._union_prefix_plans(("v", "k"))
        local = replace(local, limit=literal("Uint64", 2))
        reverse = replace(local, order=(SortOrder("right.k", False, False),))
        a = snapshot(local, limited, top)
        b = snapshot(reverse, limited, top)
        bound = TableRowBounds(10**12, {"right": 2})

        def proof(left, right, cap):
            return projection_match(ValidatedPlan(left), ValidatedPlan(right), require_layout_change=False,
                                    expand_top_sort=True, row_bound=cap)

        for left, right in ((a, b), (b, a)):
            result = proof(left, right, bound)
            self.assertEqual(result.observation, "sequence")
            checks = {step.rule: dict(step.facts) for arm in result.check.children for step in arm.children}
            self.assertEqual(checks["complete_union_arm"], {"sort": "local", "parent": "top",
                                                          "local_limit": 2, "maximum_rows": 2})
            self.assertIsNone(proof(left, right, 3))

        # A shared prefix is still visible to its second consumer.
        reused = replace(limited, inputs=(*limited.inputs, limited.inputs[1]))
        self.assertIsNone(proof(snapshot(local, reused, top), snapshot(reverse, reused, top), bound))
        if SOLVER:
            cap = TableRowBounds(2, {"left": 1})
            raw = build_logical_kernel_problem_for_tests(a, b, cap, 20000)
            self.assertIsNone(raw.proof_method)
            self.assertEqual(solve(raw, SOLVER, cap, 20000).status, "VERIFIED_BOUNDED")
            data = {"left": [], "right": [{"key": k, "value": k} for k in (1, 2, 3)]}
            result = replay_transformation_input(a, b, 3, SOLVER, data, observation_snapshot=a, timeout_ms=10000)
            self.assertEqual(result.status, "COUNTEREXAMPLE", result.reason)

    def test_terminal_bag_proof_removes_only_matching_private_arm_prefixes(self):
        snapshot, union, top, local, limited = self._union_prefix_plans(("v", "k"))
        original = snapshot(union, top)
        bound = TableRowBounds(2, {"left": 0})
        for arm in (local, replace(local, limit=literal("Uint64", 3))):
            candidate = snapshot(arm, limited, top)
            problem = build_transformation_pair_problem(original, candidate, 10**18, observation_snapshot=original)
            self.assertEqual((problem.proof_method, problem.observation_kind), ("logical_bag_congruence", "sequence"))
            if SOLVER:
                raw = build_logical_kernel_problem_for_tests(original, candidate, bound, 20000)
                self.assertEqual(solve(raw, SOLVER, bound, 20000).status, "VERIFIED_BOUNDED")

        for arm in (replace(local, limit=literal("Uint64", 0)),
                    replace(local, order=(SortOrder("right.k", False, True),)),
                    replace(local, order=(SortOrder("right.k", True, False),))):
            with self.subTest(arm=arm):
                candidate = snapshot(arm, limited, top)
                problem = build_transformation_pair_problem(original, candidate, bound, 20000, observation_snapshot=original)
                self.assertIsNone(problem.proof_method)
                if SOLVER:
                    self.assertEqual(solve(problem, SOLVER, bound, 20000).status, "COUNTEREXAMPLE")

        # A second port reads the same choice. A nested top has its own cutoff.
        reused = replace(limited, inputs=(*limited.inputs, limited.inputs[1]))
        for plan in (snapshot(local, reused, top),
                     snapshot(local, limited, top, replace(top, id="outer", input=top.id))):
            bag = logical_terminal(ValidatedPlan(plan)).bag
            self.assertIsInstance(bag.snapshot.plan.node_map()[local.id], Sort)

    def test_checked_field_demand_is_paired_at_the_original_site(self):
        s = self.scan
        guard = Project("g", s.id, (Projection("g", col("v"), require_at_most_one="n"),), False)
        left = self.plan((s, guard), ("g",))
        renamed = project("alias", s.id, ("x", "v"), ("n", "n"), ("m", "m"))
        guarded = replace(guard, input=renamed.id, columns=(replace(guard.columns[0], expression=col("x")),))
        # Only one of the two names for the same checked value is live.
        copied = project("copies", "g", ("g", "g"), ("unused", "g"))
        right = self.plan((s, renamed, guarded, copied), ("g",))
        self.assertEqual(proof(left, right), "bag")
        problem = build_transformation_pair_problem(left, right, 10**18, observation_snapshot=left)
        self.assertEqual(problem.proof_method, "logical_projection_congruence")
        self.assertEqual(problem.observation_kind, "bag")
        if SOLVER:
            self.assertEqual(solve(problem, SOLVER, 10**18, 2000).status, "VERIFIED_BOUNDED")
        for changed in (replace(guarded.columns[0], require_at_most_one="m"),
                        replace(guarded.columns[0], require_at_most_one=None),
                        replace(guarded.columns[0], expression=col("m"))):
            mutant = self.plan((s, renamed, replace(guarded, columns=(changed,)), copied), ("g",))
            self.assertIsNone(proof(left, mutant))
        discard = Filter("f", "g", literal("Bool", False))
        early = self.plan((s, guard, discard), ("g",))
        late = self.plan((s, renamed, replace(discard, input="alias"), replace(guarded, input="f")), ("g",))
        self.assertIsNone(proof(early, late))

        # One shared parent now needs both aliases. A transfer of a partial
        # input to two live lanes is outside the one-to-one forwarding rule.
        consumer = Project("use", "copies", (Projection("v", Expr("eq", (col("g"), col("unused")))),), False)
        two = self.plan((s, renamed, guarded, copied, consumer), ("v",))
        direct = replace(consumer, input="g", columns=(Projection("v", Expr("eq", (col("g"), col("g")))),))
        self.assertIsNone(proof(self.plan((s, guard, direct), ("v",)), two))

    def test_one_sided_join_preserves_its_own_overlapping_field(self):
        s = self.scan
        for kind in ("left_anti", "left_semi", "right_anti", "right_semi"):
            side = "left" if kind.startswith("left") else "right"
            left = project("left", s.id, ("key", "n"), ("v", "v"))
            right = project("right", s.id, ("key", "n"), ("v", "m"))
            join = Join("j", left.id, right.id, kind, (JoinKey("key", "key"),), literal("Bool", True))
            before = self.plan((s, left, right, join), ("v",))
            lhs = replace(left, columns=(*left.columns, Projection("dead", col("m"))))
            rhs = replace(right, columns=(*right.columns, Projection("dead", col("n"))))
            after = self.plan((s, lhs, rhs, join), ("v",))
            with self.subTest(kind=kind):
                self.assertEqual(proof(before, after), "bag")
                changed = project(side, s.id, ("key", "n"), ("v", "n"))
                mutant = self.plan((s, changed if side == "left" else lhs,
                                    changed if side == "right" else rhs, join), ("v",))
                self.assertIsNone(proof(before, mutant))

    def test_total_expression_follows_its_join_input(self):
        table = replace(self.table, columns=(Column("v", "Uint64", True), *self.table.columns[1:]))
        s = self.scan
        left = project("left", s.id, ("lk", "n"), ("lv", "v"))
        right = project("right", s.id, ("rk", "n"), ("rv", "v"))
        join = Join("pairs", left.id, right.id, "inner", (JoinKey("lk", "rk"),), literal("Bool", True))

        def form(*tail):
            return Snapshot((table,), Plan((s, left, right, *tail), tail[-1].id, ("lv", "rv", "z"), ()))

        def arithmetic(name):
            plus = Expr("add", (col(name), literal("Uint64", 1)), result_type="Uint64", nullable=True)
            return Projection("z", Expr("mul", (plus, literal("Uint64", 2)), result_type="Uint64", nullable=True))

        def compute(source, fields, value):
            return Project("compute", source.id, (*[Projection(f, col(f)) for f in fields], value), False)

        def check(before, after, equal):
            self.assertEqual(proof(before, after) is not None, equal)
            if SOLVER:
                raw = build_logical_kernel_problem_for_tests(before, after, 2, 10000)
                self.assertIsNone(raw.proof_method)
                self.assertEqual(solve(raw, SOLVER, 2, 10000).status, "VERIFIED_BOUNDED" if equal else "COUNTEREXAMPLE")

        for kind in ("inner", "right"):
            pairs = replace(join, kind=kind)
            late = compute(pairs, ("lv", "rv"), arithmetic("rv"))
            early = compute(right, ("rk", "rv"), arithmetic("rv"))
            check(form(pairs, late), form(early, replace(pairs, right=early.id)), True)
            wrong = compute(pairs, ("lv", "rv"), arithmetic("lv"))
            check(form(pairs, wrong), form(early, replace(pairs, right=early.id)), False)

        # A nonmatching left row sees NULL for every field computed on the
        # right before the join, even a constant or a present default.
        empty = Filter("empty", right.id, literal("Bool", False))
        pairs = replace(join, kind="left", right=empty.id)
        default = Expr("if_present", (col("rv"), Expr("bound", depth=0), literal("Uint64", 7)),
                       result_type="Uint64", nullable=False)
        for expr in (literal("Uint64", 7), default):
            optional = Expr("if", (literal("Bool", True), expr, Expr("null", result_type="Uint64", nullable=True)),
                            result_type="Uint64", nullable=True)
            value = Projection("z", optional)
            late = compute(pairs, ("lv", "rv"), value)
            early = compute(empty, ("rk", "rv"), value)
            check(form(empty, pairs, late), form(empty, early, replace(pairs, right=early.id)), False)

    def test_required_join_key_matches_the_reference_pair_condition(self):
        def plans(kind, a, b):
            table = Table("r", (a, b), ())
            left = Scan("l", "r", (ScanColumn("a", "a"),), None, None)
            right = Scan("r", "r", (ScanColumn("b", "b"),), None, None)
            output = ("b",) if kind in {"right_semi", "right_anti"} else ("a",)
            for mode in (False, True):
                join = Join("pairs", "l", "r", kind, (JoinKey("a", "b", mode),), literal("Bool", True))
                yield Snapshot((table,), Plan((left, right, join), join.id, output, ()))

        def check(kind, a, b, *, eligible, status="VERIFIED_BOUNDED"):
            before, after = plans(kind, a, b)
            for left, right in ((before, after), (after, before)):
                match = projection_match(ValidatedPlan(left), ValidatedPlan(right), require_layout_change=False)
                self.assertEqual(match is not None, eligible)
                if eligible:
                    self.assertEqual(proof(left, right), "bag")
                    fact, = match.check.children
                    self.assertEqual(fact.rule, "required_join_keys")
                    required = "right.b" if a.nullable else "left.a"
                    changed = "after" if left is before else "before"
                    self.assertEqual(dict(fact.facts)[changed], (f"pairs[0] {required} ({a.type})",))
            if SOLVER:
                problem = build_logical_kernel_problem_for_tests(before, after, 2, 10000)
                self.assertIsNone(problem.proof_method)
                result = solve(problem, SOLVER, 2, 10000)
                self.assertEqual(result.status, status, result.reason)

        for kind in ("inner", "left", "right", "full", "exclusion", "left_semi", "left_anti", "right_semi", "right_anti"):
            with self.subTest(kind=kind):
                check(kind, Column("a", "Int64", False), Column("b", "Int64", True), eligible=True)
        for slot in ("Bool", "Date", "Utf8", "String", "Uint64"):
            with self.subTest(slot=slot):
                check("inner", Column("a", slot, True), Column("b", slot, False), eligible=True)
        check("inner", Column("a", "Int32", True), Column("b", "Int32", True),
              eligible=False, status="COUNTEREXAMPLE")
        check("inner", Column("a", "Int32", False), Column("b", "Int64", True), eligible=False)
        check("inner", Column("a", "Decimal(12,2)", False), Column("b", "Decimal(12,2)", False),
              eligible=False, status="COUNTEREXAMPLE")

    def test_key_check_respects_padding_marks_and_partial_fields(self):
        s = self.scan
        left = project("left", s.id, ("a", "v"))
        right = project("right", s.id, ("b", "v"))
        true = literal("Bool", True)
        full = Join("padded", left.id, right.id, "full", (JoinKey("a", "b"),), literal("Bool", False))
        joins = []
        marks = []
        checked = []
        guard = Project("g", s.id, (Projection("a", col("v"), require_at_most_one="n"),), False)
        for mode in (False, True):
            key = JoinKey("a", "b", mode)
            pair = Join("pairs", left.id, right.id, "inner", (key,), true)
            # Both inputs come from required base columns. Either key
            # can now be NULL on a live, unmatched row.
            a, b = project("l", full.id, ("a", "a")), project("r", full.id, ("b", "b"))
            joins.append(self.plan((s, left, right, full, a, b, replace(pair, left="l", right="r")), ("a",)))
            mark = MarkJoin("mark", left.id, right.id, (key,), (), "seen")
            marks.append(self.plan((s, left, right, mark), ("seen",)))
            checked.append(self.plan((s, guard, right, replace(pair, left="g")), ("a",)))
        for before, after in (joins, marks, checked):
            self.assertIsNone(projection_match(ValidatedPlan(before), ValidatedPlan(after), require_layout_change=False))
        if SOLVER:
            problem = build_logical_kernel_problem_for_tests(*joins, 1, 10000)
            self.assertEqual(solve(problem, SOLVER, 1, 10000).status, "COUNTEREXAMPLE")

    def test_repeated_key_modes_under_a_full_sort_form_a_multiset(self):
        table = replace(self.table, columns=tuple(replace(c, nullable=True) for c in self.table.columns))
        left = project("left", self.scan.id, ("a", "n"))
        right = project("right", self.scan.id, ("b", "m"))
        ordered = Sort("sorted", "j", (SortOrder("a", True, True),), None, "undefined")

        def comparison(*modes):
            keys = tuple(JoinKey("a", "b", mode) for mode in modes)
            join = Join("j", left.id, right.id, "inner", keys, literal("Bool", True))
            return replace(self.plan((self.scan, left, right, join, ordered), ("a",)), tables=(table,))

        before = ValidatedPlan(comparison(True, False, False))
        for modes, equal in (((False, True, False), True), ((True, True, False), False), ((True, True, True), False)):
            after = ValidatedPlan(comparison(*modes))
            result = projection_match(before, after, require_layout_change=False)
            self.assertEqual(result is not None, equal)

    def test_composite_join_key_permutation_must_reach_a_full_sort_on_every_path(self):
        s = self.scan
        left = project("left", s.id, ("a", "n"), ("b", "m"), ("x", "v"))
        right = project("right", s.id, ("c", "m"), ("d", "n"), ("y", "v"))
        join = Join("j", left.id, right.id, "inner", (JoinKey("a", "c"), JoinKey("b", "d")), literal("Bool", True))
        extra = replace(left, columns=(*left.columns, Projection("extra", col("m"))))
        permuted = replace(join, keys=join.keys[::-1])
        ordered = Sort("sorted", "j", (SortOrder("x", True, True),), None, "undefined")
        take = Limit("take", "j", literal("Uint64", 1), None, "undefined")
        count = Aggregate("counts", "j", ("x",), (AggregateTrait("y", "count", "n", "Uint64", False, False, False),),
                          "undefined", False)

        def pair(tail, after_join=permuted):
            return (self.plan((s, left, right, join, *tail), ("x",)),
                    self.plan((s, extra, right, after_join, *tail), ("x",)))

        before, after = pair((ordered,))
        self.assertEqual(proof(before, after), "sequence")
        if SOLVER:
            # Check the full SMT comparison of both outcome families.
            timeout_ms = 10_000
            explicit = build_transformation_pair_problem(before, after, 2, timeout_ms, observation_snapshot=before,
                                                         explicit_rows=True)
            result = solve(explicit, SOLVER, 2, timeout_ms)
            self.assertEqual(result.status, "VERIFIED_BOUNDED", result.reason)
        required = (JoinKey("a", "c", True), JoinKey("b", "d"))
        self.assertEqual(proof(*pair((ordered,), replace(join, keys=required))), "sequence")
        for wrong in ((JoinKey("a", "d"), JoinKey("b", "c")), (JoinKey("b", "d"), JoinKey("b", "d"))):
            self.assertIsNone(proof(*pair((ordered,), replace(join, keys=wrong))))
        fork = UnionAll("both", (UnionInput("sorted", ("x",)), UnionInput("take", ("x",))), ("x",), False)
        for tail in ((), (take,), (count, replace(ordered, input="counts")), (ordered, take, fork)):
            self.assertIsNone(proof(*pair(tail)))

    def test_rank_partition_order_and_window_name_aliases(self):
        raw = rank_spec(2)
        operation = raw["plan"]["nodes"][1]
        operation["op"] = "logical_window"
        first = operation["columns"][-2]["expression"]
        operation["columns"][-1]["expression"] = dict(first, execution_order=1)
        left = parse_snapshot(raw)
        s, rank = left.plan.nodes
        renamed = project("names", s.id, ("id", "id"), ("key_a", "key_a"), ("key_b", "key_b"), ("alias", "key_a"))

        def modified(key="alias", ascending=True, partition=(), split=False):
            columns = [*rank.columns[:-2], Projection("alias", col("alias"))]
            for i, p in enumerate(rank.columns[-2:]):
                expr = p.expression
                order = (replace(expr.order_by[0], column=key, ascending=ascending),)
                columns.append(replace(p, expression=replace(expr, partition_by=partition, order_by=order,
                                                             window_name="second" if split and i else "renamed")))
            window = replace(rank, input=renamed.id, columns=tuple(columns))
            return replace(left, plan=replace(left.plan, nodes=(s, renamed, window)))
        self.assertEqual(proof(left, modified()), "bag")
        for mutant in (modified(partition=("id",)), modified(ascending=False), modified(key="key_b"), modified(split=True)):
            self.assertIsNone(proof(left, mutant))

    def _union_sum(self, *, nested=False, ordered=False, swapped=False, wrong=False, repeat=False):
        kind = "Decimal(35,2)"
        t = Table("amounts", tuple(Column(k, kind, True) for k in ("a", "b", "c")), ())
        nodes = [Scan(k, t.name, tuple(ScanColumn(v, v) for v in ("a", "b", "c")), None, None)
                 for k in ("a", "b", "c")]
        if nested:
            inputs = (UnionInput("a", ("c", "a")), UnionInput("b", ("a", "b")))
            nodes.append(UnionAll("inner", inputs, ("x", "y"), ordered))
            arms = (UnionInput("inner", ("y", "x")),)
        else:
            arms = (UnionInput("a", ("a", "c")), UnionInput("b", ("a", "b") if wrong else ("b", "a")))
        if repeat:
            arms = arms + arms
        arms += (UnionInput("c", ("c", "b")),)
        if swapped:
            arms = (*arms[:-2], arms[-1], arms[-2])
        outer = UnionAll("outer", arms, ("amount", "other"), False)
        total = AggregateTrait("amount", "sum", "s", kind, True, False, False)
        group = Aggregate("total", outer.id, (), (total,), "undefined", False)
        return Snapshot((t,), Plan((*nodes, outer, group), group.id, ("s",), ()))

    def test_private_union_preserves_input_order_and_composes_field_maps(self):
        left, right = self._union_sum(nested=True), self._union_sum()
        for a, b in ((left, right), (right, left)):
            proof = build_transformation_pair_problem(a, b, 10**18, observation_snapshot=a, structural_only=True)
            self.assertEqual(proof.proof_method, "logical_union_reassociation")
        for a, b in ((left, self._union_sum(swapped=True)), (left, self._union_sum(wrong=True)),
                     (self._union_sum(nested=True, ordered=True), right),
                     (self._union_sum(nested=True, repeat=True), self._union_sum(repeat=True))):
            self.assertIsNone(reassociated_union_observation(ValidatedPlan(a), ValidatedPlan(b)))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_union_sum_visits_against_explicit_rows(self):
        # Compare visits directly. The row kernel declines arithmetic
        # when even one stored row can saturate the three-arm SUM.
        left = self._union_sum(nested=True)
        for options in ({}, {"swapped": True}, {"wrong": True}):
            script = smt.Script()
            db = relation.Database(left, 1, script)
            scalar = Encoder(script)

            def visits(snapshot):
                rows = relation.Evaluator(snapshot, db, scalar).node("outer").certain()
                return replace(rows, sequence=True)

            same = relation.sequence_equal(visits(left), visits(self._union_sum(**options)), scalar)
            script.assert_term(smt.not_(same))
            result = subprocess.run([SOLVER, "-in"], input=script.render(), text=True, capture_output=True,
                                    timeout=30, check=True)
            self.assertEqual(result.stdout.strip(), "sat" if options else "unsat")

    def test_choice_sites_and_union_field_ports(self):
        s = self.scan
        t = Limit("take", s.id, literal("Uint64", 1), None, "undefined")
        union = UnionAll("u", (UnionInput(t.id, ("v",)), UnionInput(t.id, ("v",))), ("out",), False)
        before = self.plan((s, t, union), ("out",))
        alias = project("alias", t.id, ("renamed", "v"), ("n", "n"))
        u = replace(union, inputs=(UnionInput("alias", ("renamed",)), union.inputs[1]))
        self.assertEqual(proof(before, self.plan((s, t, alias, u), ("out",))), "bag")
        wrong = replace(u, inputs=(UnionInput("alias", ("n",)), u.inputs[1]))
        self.assertIsNone(proof(before, self.plan((s, t, alias, wrong), ("out",))))
        # Separate scans avoid the unsupported unordered fan-out. The two
        # independent LIMIT choices still differ from two uses of one result.
        s2 = replace(s, id="s2")
        t2 = replace(t, id="t2", input=s2.id)
        wrong = replace(u, inputs=(u.inputs[0], UnionInput(t2.id, ("v",))))
        after = self.plan((s, t, alias, s2, t2, wrong), ("out",))
        self.assertIsNone(proof(before, after))
        if SOLVER:
            p = build_transformation_pair_problem(before, after, 2, 3000, observation_snapshot=before)
            result = solve(p, SOLVER, 2, 3000)
            self.assertEqual(result.status, "COUNTEREXAMPLE")
            self.assertEqual(len(result.witness["t"]), 2)

    def test_partial_text_and_opaque_calls_keep_their_arguments_and_activation(self):
        table = Table("strings", tuple(Column(n, "String", False) for n in ("a", "b")), ())
        s = Scan("s", table.name, tuple(ScanColumn(n, n) for n in ("a", "b")), None, None)
        p = project("rename", s.id, ("x", "a"), ("b", "b"))
        empty = literal("Bool", False)

        def result(nodes, expr, discard_first=False):
            source = nodes[-1].id
            keep = Filter("keep", source if discard_first else "value", empty)
            value = Project("value", keep.id if discard_first else source, (Projection("out", expr),), False)
            tail = (keep, value) if discard_first else (value, keep)
            return Snapshot((table,), Plan((*nodes, *tail), tail[-1].id, ("out",), ()))
        for kind, name in (("text_call", "Concat"), ("opaque", "same typed function")):
            expr = Expr(kind, (col("a"), col("b")), result_type="String", nullable=False, fingerprint=name)
            renamed = replace(expr, args=(col("x"), col("b")))
            original = result((s,), expr)
            self.assertEqual(proof(original, result((s, p), renamed)), "bag")
            self.assertIsNone(proof(original, result((s, p), replace(renamed, args=renamed.args[::-1]))))
            self.assertIsNone(proof(original, result((s, p), renamed, discard_first=True)))
            if kind == "opaque":
                self.assertIsNone(proof(original, result((s, p), replace(renamed, fingerprint="another function"))))

    def test_original_limit_is_compared_when_terminal_order_is_peeled(self):
        s = self.scan
        ordered = Sort("sort", s.id, (SortOrder("n", True, True),), None, "undefined")
        limit = Limit("t", ordered.id, literal("Uint64", 1), None, "undefined")
        before = self.plan((s, ordered, limit), ("v",))
        aliases = project("aliases", s.id, ("v", "v"), ("n", "n"))
        after = self.plan((s, aliases, replace(ordered, input=aliases.id),
                           replace(limit, count=literal("Uint64", 2))), ("v",))
        self.assertIsNone(proof(before, after))
        if SOLVER:
            p = build_transformation_pair_problem(before, after, 2, 3000, observation_snapshot=before)
            self.assertEqual(solve(p, SOLVER, 2, 3000).status, "COUNTEREXAMPLE")

    def test_top_range_before_a_private_page_must_cover_offset_plus_count(self):
        scan = self.scan
        full = Sort("full", scan.id, (SortOrder("n", False, False),), None, "undefined")
        one, two, three, huge = (literal("Uint64", i) for i in (1, 2, 3, 2**64 - 1))
        take = Limit("take", full.id, two, one, "undefined")

        def match(page, cap):
            top = replace(full, limit=cap)
            a, b = (self.plan((scan, s, page), ("v",)) for s in (full, top))
            return projected_observation(ValidatedPlan(a), ValidatedPlan(b), require_layout_change=False,
                                         expand_top_sort=True)

        self.assertEqual(match(take, three), "sequence")
        self.assertEqual(match(take, huge), "sequence")
        self.assertIsNone(match(take, two))
        self.assertIsNone(match(replace(take, offset=huge), huge))
        self.assertIsNone(match(replace(take, count=replace(one, value=0)), huge))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_composed_offsets_and_visible_ties_match_explicit_sort(self):
        s = self.scan
        ordered = Sort("sort", s.id, (SortOrder("n", False, False),), None, "undefined")
        one, two, three = (literal("Uint64", i) for i in (1, 2, 3))
        take = Limit("take", ordered.id, two, one, "undefined")
        last = replace(take, id="last", input=take.id, count=one)
        original = self.plan((s, ordered, take, last), ("n",))
        self.assertIsNone(logical_terminal(ValidatedPlan(original)))
        terminal = logical_terminal(ValidatedPlan(original), allow_offset=True)
        self.assertEqual((terminal.start, terminal.limit), (2, 3))
        for cap, expected in ((three, "VERIFIED_BOUNDED"), (two, "COUNTEREXAMPLE")):
            candidate = self.plan((s, replace(ordered, limit=cap), replace(take, offset=two, count=one)), ("n",))
            for observer in (None, lambda *_: None):
                p = build_transformation_pair_problem(original, candidate, 3, 5000,
                                                      observation_snapshot=original, boundary_observer=observer)
                self.assertEqual(solve(p, SOLVER, 3, 5000).status, expected)

    def test_pruned_scan_preserves_storage_predicate_and_each_result_source(self):
        s = self.scan
        one = literal("Uint64", 1)

        def below(name):
            return Expr("lte", (col(name), one))

        before = self.plan((replace(s, predicate=below("m")),), ("v",))
        pruned = replace(s, columns=(ScanColumn("v", "v"),), predicate_columns=(ScanColumn("m", "private"),),
                         predicate=below("private"))
        after = self.plan((pruned,), ("v",))
        self.assertEqual(proof(before, after), "bag")
        for mutant in (replace(pruned, predicate_columns=(ScanColumn("n", "private"),)),
                       replace(pruned, columns=(ScanColumn("n", "v"),))):
            changed = self.plan((mutant,), ("v",))
            self.assertIsNone(proof(before, changed))
            if SOLVER:
                p = build_transformation_pair_problem(before, changed, 1, 2000, observation_snapshot=before)
                self.assertEqual(solve(p, SOLVER, 1, 2000).status, "COUNTEREXAMPLE")

    def test_total_expression_resolves_at_every_consumer(self):
        s = self.scan
        one = literal("Uint64", 1)
        addition = Expr("add", (col("v"), one), result_type="Uint64", nullable=False)
        fields = (Projection("sum", addition), Projection("copy", addition), Projection("v", col("v")))
        computed = Project("p", s.id, fields, False)
        pred = Expr("eq", (col("copy"), one))
        keep = Filter("keep", computed.id, pred)
        before = self.plan((s, computed, keep), ("sum",))
        after_filter = Filter("keep", s.id, replace(pred, args=(addition, one)))
        after = self.plan((s, after_filter, replace(computed, input="keep", columns=fields[:1])), ("sum",))
        self.assertEqual(proof(before, after), "bag")
        wrong = replace(after_filter, predicate=replace(pred, args=(col("v"), one)))
        mutant = self.plan((s, wrong, after.plan.nodes[-1]), ("sum",))
        self.assertIsNone(proof(before, mutant))
        if SOLVER:
            for other, expected in ((after, "VERIFIED_BOUNDED"), (mutant, "COUNTEREXAMPLE")):
                p = build_transformation_pair_problem(
                    before, other, 2, 2000, observation_snapshot=before, explicit_rows=True)
                self.assertEqual(solve(p, SOLVER, 2, 2000).status, expected)

    def test_subplan_roots_captures_and_consumers_survive_pruning(self):
        for raw, scan_id in ((_scan_scalar_snapshot(), "sub_scan"), (_correlated_scalar_snapshot(), "outer_scan"),
                             (_exists_snapshot(), "outer_scan"), (_in_snapshot(lookup_nullable=True), "inner_scan"),
                             (_nested_scalar_in_snapshot(correlated=True), "scalar_scan")):
            with self.subTest(scan=scan_id, bindings=len(raw["plan"]["subplans"])):
                source = next(n for n in raw["plan"]["nodes"] if n["id"] == scan_id)
                table = next(t for t in raw["schema"]["tables"] if t["name"] == source["table"])
                table["columns"].append({"name": "spare", "type": "Int64", "nullable": False})
                pruned = parse_snapshot(raw)
                source["columns"].append({"source": "spare", "output": "unused"})
                original = parse_snapshot(raw)
                self.assertEqual(proof(original, pruned), "bag")
                if SOLVER:
                    p = build_transformation_pair_problem(original, pruned, 1, 2000, observation_snapshot=original,
                                                          explicit_rows=True)
                    self.assertEqual(solve(p, SOLVER, 1, 2000).status, "VERIFIED_BOUNDED")

    def test_shared_scan_in_correlated_exists_uses_distinct_outer_and_inner_rows(self):
        raw = _exists_snapshot()
        nodes = raw["plan"]["nodes"]
        nodes[1] = {"id": "inner_scan", "op": "project", "ordered": False, "input": "outer_scan",
                    "columns": [{"output": "inner.x", "expression": {"kind": "column", "column": "outer.x"}}]}
        descriptor = raw["plan"]["subplans"][0]
        descriptor["predicate"]["kind"] = "lt"
        before = parse_snapshot(raw)
        nodes[0]["columns"].append({"source": "y", "output": "spare"})
        self.assertEqual(proof(before, parse_snapshot(raw)), "bag")
        predicate = descriptor["predicate"]
        predicate["left"], predicate["right"] = predicate["right"], predicate["left"]
        mutant = parse_snapshot(raw)
        self.assertIsNone(proof(before, mutant))
        if SOLVER:
            p = build_transformation_pair_problem(before, mutant, 2, 3000, observation_snapshot=before)
            self.assertEqual(solve(p, SOLVER, 2, 3000).status, "COUNTEREXAMPLE")

    def test_changed_nested_capture_and_membership_output(self):
        raw = _nested_scalar_in_snapshot(correlated=True)
        s = raw["plan"]
        before = parse_snapshot(raw)
        s["nodes"][0]["columns"].append({"source": "spare", "output": "spare"})
        raw["schema"]["tables"][0]["columns"].append({"name": "spare", "type": "Int32", "nullable": False})
        # Both plans share the same catalog; only the second reads the spare field.
        after = parse_snapshot(raw)
        before = replace(before, tables=after.tables)
        self.assertEqual(proof(before, after), "bag")

        def check_mutant():
            changed = parse_snapshot(raw)
            self.assertIsNone(proof(before, changed))
            if SOLVER:
                p = build_transformation_pair_problem(before, changed, 1, 3000, observation_snapshot=before,
                                                      explicit_rows=True)
                self.assertEqual(solve(p, SOLVER, 1, 3000).status, "COUNTEREXAMPLE")

        body = next(n for n in s["nodes"] if n["id"] == "scalar_filter")
        a, b = body["predicate"]["args"]
        a["left"], b["left"] = b["left"], a["left"]
        check_mutant()
        a["left"], b["left"] = b["left"], a["left"]
        s["subplans"][0]["output"]["column"] = "inner.group"
        check_mutant()

    def test_moving_a_scalar_consumer_across_an_empty_filter_changes_errors(self):
        before = parse_snapshot(_scan_scalar_snapshot())
        source, consumer, scan = before.plan.nodes
        discard = Filter("discard", consumer.id, literal("Bool", False))
        early = replace(before, plan=replace(before.plan, nodes=(source, scan, consumer, discard), root=discard.id))
        later = replace(before, plan=replace(before.plan, nodes=(source, scan, replace(discard, input=source.id),
                                                                 replace(consumer, input=discard.id))))
        self.assertIsNone(proof(early, later))
        if SOLVER:
            p = build_transformation_pair_problem(early, later, 2, 3000, observation_snapshot=early)
            result = solve(p, SOLVER, 2, 3000)
            self.assertEqual(result.status, "COUNTEREXAMPLE")
            self.assertEqual(len(result.witness["A"]), 2)

    def test_lateral_parameters_are_supplied_by_each_domain_row(self):
        s = self.scan
        read = project("inner", s.id, ("inner.v", "v"))
        bind = OuterBind("bind", read.id, "parameter", "Uint64", False, "arg")
        where = Filter("selected", bind.id, Expr("eq", (col("arg"), col("inner.v"))))
        # The body also has a v. The domain owns the public v column.
        body = project("body", where.id, ("v", "arg"), ("payload", "inner.v"))
        apply = LateralApply("apply", s.id, body.id, ((bind.id, "n"),))
        before = self.plan((s, read, bind, where, body, apply), ("payload", "v"))
        rename = project("rename", s.id, ("v", "v"), ("key", "n"), ("other", "m"))

        def candidate(key):
            node = replace(apply, left=rename.id, bindings=((bind.id, key),))
            return self.plan((s, read, bind, where, body, rename, node), ("payload", "v"))

        self.assertEqual(proof(before, candidate("key")), "bag")
        wrong = candidate("other")
        self.assertIsNone(proof(before, wrong))
        changed_domain = project("rename", s.id, ("v", "m"), ("key", "n"), ("other", "m"))
        matched = candidate("key")
        shadowed = self.plan((*matched.plan.nodes[:-2], changed_domain, matched.plan.nodes[-1]), ("payload", "v"))
        self.assertIsNone(proof(before, shadowed))
        if SOLVER:
            for other, expected in ((matched, "VERIFIED_BOUNDED"), (wrong, "COUNTEREXAMPLE"), (shadowed, "COUNTEREXAMPLE")):
                p = build_transformation_pair_problem(
                    before, other, 2, 3000, observation_snapshot=before, explicit_rows=True)
                self.assertEqual(solve(p, SOLVER, 2, 3000).status, expected)

    def test_duplicate_decimal_definitions_beside_a_partial_value(self):
        table = Table("t", (Column("d", "Decimal(7,2)", True), Column("n", "Uint64", False)), ())
        s = Scan("s", table.name, (ScanColumn("d", "d"), ScanColumn("n", "n")), None, None)
        safe = Filter("safe", s.id, Expr("lte", (col("n"), literal("Uint64", 1))))
        guard = Project("g", safe.id, (Projection("raw", col("d")), Projection("g", col("d"), require_at_most_one="n")), False)
        two = literal("Uint64", 2)

        def versions(operand):
            expr = Expr("mul", (col(operand), two), result_type="Decimal(7,2)", nullable=True)
            fields = (Projection("g", col("g")), Projection("a", expr), Projection("b", expr))
            both = Project("p", guard.id, fields, False)
            output = ("g", "a", "b")
            before = Snapshot((table,), Plan((s, safe, guard, both), both.id, output, ()))
            one = replace(both, columns=fields[:2])
            names = project("names", one.id, ("g", "g"), ("a", "a"), ("b", "a"))
            after = replace(before, plan=Plan((s, safe, guard, one, names), names.id, output, ()))
            return before, after

        before, after = versions("raw")
        self.assertEqual(proof(before, after), "bag")
        self.assertIsNone(proof(*versions("g")))
        if SOLVER:
            p = build_transformation_pair_problem(before, after, 1, 2000, observation_snapshot=before,
                                                  explicit_rows=True)
            self.assertEqual(solve(p, SOLVER, 1, 2000).status, "VERIFIED_BOUNDED")
