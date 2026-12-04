"""Cross-check projection forwarding and exercise its order and demand boundaries."""

import unittest
from dataclasses import replace

from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Aggregate, AggregateTrait, Column, Expr, Filter, Join, JoinKey, Limit, Plan, Project, Projection,
    Scan, ScanColumn, Snapshot, Sort, SortOrder, Table, UnionAll, UnionInput, parse_snapshot,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.projection_congruence import projected_observation
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import build_transformation_pair_problem, solve
from .test_join import SOLVER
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
            observed = build_transformation_pair_problem(before, after, 2, 5000, observation_snapshot=before,
                                                         boundary_observer=lambda *_: None)
            self.assertEqual(solve(observed, SOLVER, 2, 5000).status, "VERIFIED_BOUNDED")
        for wrong in ((JoinKey("a", "d"), JoinKey("b", "c")), (JoinKey("a", "c", True), JoinKey("b", "d")),
                      (JoinKey("b", "d"), JoinKey("b", "d"))):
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
                p = build_transformation_pair_problem(before, other, 2, 2000, observation_snapshot=before,
                                                       boundary_observer=lambda *_: None)
                self.assertEqual(solve(p, SOLVER, 2, 2000).status, expected)
