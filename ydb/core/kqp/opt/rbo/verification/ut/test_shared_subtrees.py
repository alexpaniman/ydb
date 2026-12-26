"""Cross-check copying of a repeatable producer and its joint observations."""

from dataclasses import replace
import unittest

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import decimal, decimal_probe, smt
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import TableRowBounds
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.explanations import explain_reductions
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Aggregate, AggregateTrait, AverageStateType, Column, Expr, Filter, Join, JoinKey, Limit, NativeContextBoundary,
    Plan, Project, Projection, Scan,
    ScanColumn, Snapshot, Sort, SortOrder, Table, UnionAll, UnionInput, UniqueKey, VarianceStateType, BINARY64_SEMANTIC_MODE,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.logical_congruence import input_cardinality_bound
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.shared_subtrees import shared_input_inclusion, shared_subtree_observation
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import (
    build_logical_kernel_problem_for_tests, build_transformation_pair_problem, solve,
)
from .test_join import SOLVER


def column(name):
    return Expr("column", column=name)


def literal(value):
    return Expr("literal", result_type="Uint64", nullable=False, value=value)


def table(name, *schema):
    return Table(name, tuple(Column(*c) for c in schema), ())


def scan(t, node, prefix):
    return Scan(node, t.name, tuple(ScanColumn(c.name, prefix + c.name) for c in t.columns), None, None)


def union(first, second, left, right):
    return UnionAll("both", (UnionInput(first, (left,)), UnionInput(second, (right,))), ("out",), False)


def snapshot(tables, *nodes):
    return Snapshot(tables, Plan(nodes, nodes[-1].id, ("out",), ()))


class SharedSubtreeTests(unittest.TestCase):
    def assertProof(self, a, b, expected, bound=2):
        for left, right in ((a, b), (b, a)):
            result = shared_subtree_observation(ValidatedPlan(left), ValidatedPlan(right), bound)
            self.assertEqual(result is not None, expected)

    def assertKernel(self, a, b, expected):
        if SOLVER:
            p = build_logical_kernel_problem_for_tests(a, b, 2, 10000)
            self.assertIsNone(p.proof_method)
            self.assertEqual(solve(p, SOLVER, 2, 10000).status, expected)

    def test_self_join_copy_resolves_input_ports_and_null_equality(self):
        t = table("t", ("k", "Uint64", True), ("v", "Uint64", False))
        left, right = scan(t, "a", "a."), scan(t, "b", "b.")
        predicate = Expr("literal", result_type="Bool", nullable=False, value=True)
        pair = Join("pairs", "a", "b", "inner", (JoinKey("a.k", "b.k"),), predicate)
        both = union("pairs", "pairs", "a.v", "b.v")
        before = snapshot((t,), left, right, pair, both)
        x, y = scan(t, "x", "x."), scan(t, "y", "y.")
        copy = replace(pair, id="copy", left="x", right="y", keys=(JoinKey("x.k", "y.k"),))
        alias = Project("alias", copy.id, (Projection("payload", column("y.v")),), False)
        roots = union("pairs", alias.id, "a.v", "payload")

        def after(join, project):
            return snapshot((t,), left, right, pair, x, y, join, project, roots)

        good = after(copy, alias)
        self.assertProof(before, good, True, 10**18)
        self.assertKernel(before, good, "VERIFIED_BOUNDED")
        # A self join is symmetric in this result. A constant payload and a
        # NULL-equal key each produce a genuinely different bag.
        for bad in (after(copy, replace(alias, columns=(Projection("payload", literal(0)),))),
                    after(replace(copy, keys=(JoinKey("x.k", "y.k", True),)), alias)):
            self.assertProof(before, bad, False)
            self.assertKernel(before, bad, "COUNTEREXAMPLE")

    def test_shared_choice_must_still_reach_both_uses(self):
        t = table("t", ("v", "Uint64", False), ("k", "Uint64", True))
        s = scan(t, "s", "")
        order = Sort("sorted", s.id, (SortOrder("k", True, False),), None, "undefined")
        take = Limit("take", order.id, literal(1), None, "undefined")
        f = Filter("selected", take.id, Expr("lte", (column("v"), literal(20))))
        before = snapshot((t,), s, order, take, f, union(f.id, f.id, "v", "v"))
        f2 = replace(f, id="second")
        both = union(f.id, f2.id, "v", "v")
        same = snapshot((t,), s, order, take, f, f2, both)
        self.assertProof(before, same, True, 10**18)
        self.assertKernel(before, same, "VERIFIED_BOUNDED")
        again = scan(t, "again", "")
        order2 = replace(order, id="ordered twice", input=again.id)
        take2 = replace(take, id="take twice", input=order2.id)
        independent = snapshot((t,), s, order, take, f, again, order2, take2, replace(f2, input=take2.id), both)
        self.assertProof(before, independent, False)
        self.assertIsNone(shared_input_inclusion(ValidatedPlan(before), ValidatedPlan(independent), False, 2))
        self.assertKernel(before, independent, "COUNTEREXAMPLE")

    def test_copying_decimal_sum_at_the_saturation_boundary(self):
        # SUM of A x B copies of +1 and one -1. A shared SUM returns
        # two identical values. Two separate SUMs can visit -1 at
        # different points and produce both infinity and a finite value.
        tables = tuple(table(name, ("k", "Int64", False)) for name in ("a", "b", "c"))
        kind = "Decimal(35,0)"
        truth = Expr("literal", result_type="Bool", nullable=False, value=True)

        def branch(prefix):
            def project(name, source, sign):
                value = Expr("literal", result_type=kind, nullable=False, value=decimal.Literal(decimal.FINITE, sign))
                return Project(prefix + name, source, (Projection("v", value),), False)

            a, b, c = (scan(t, prefix + t.name, t.name) for t in tables)
            pairs = Join(prefix + "product", a.id, b.id, "cross", (), truth)
            plus = project("plus", pairs.id, 1)
            minus = project("minus", c.id, -1)
            inputs = replace(union(plus.id, minus.id, "v", "v"), id=prefix + "inputs")
            trait = AggregateTrait("out", "sum", "s", kind, True, False, False)
            total = Aggregate(prefix + "sum", inputs.id, (), (trait,), "undefined", False)
            return a, b, c, pairs, plus, minus, inputs, total

        shared = snapshot(tables, *branch(""), union("sum", "sum", "s", "s"))
        copied = snapshot(tables, *branch(""), *branch("copy."), union("sum", "copy.sum", "s", "s"))
        schemas = ValidatedPlan(shared).schemas
        # Collapse the first 10**35 - 1 positive leaves to their exact subtotal.
        subtotal, plus, minus = map(smt.int_value, (decimal.INF - 1, 1, -1))
        self.assertEqual(decimal.add(decimal.add(subtotal, plus, kind), minus, kind), smt.int_value(decimal.INF))
        self.assertEqual(decimal.add(decimal.add(subtotal, minus, kind), plus, kind), subtotal)
        for width, extra, safe in ((10**17 - 1, 1, True), (10**17, 0, True), (10**17, 1, False)):
            bound = TableRowBounds(10**18, {"b": width, "c": extra})
            with self.subTest(width=width, extra=extra):
                self.assertEqual(input_cardinality_bound(shared, "inputs", bound, schemas), 10**18 * width + extra)
                self.assertProof(shared, copied, safe, bound)
                for left, right in ((shared, copied), (copied, shared)):
                    proof = build_transformation_pair_problem(
                        left, right, bound, observation_snapshot=left, structural_only=True)
                    self.assertEqual(proof is not None, safe)
        bound = TableRowBounds(10**18, {"b": 10**17, "c": 1})
        report = decimal_probe.explain(shared, copied, shared, bound, 5000, "unused")
        self.assertEqual((report["status"], report["row_bound"]), ("UNKNOWN", 10**18))
        proof = report["restricted_proofs"]["uniform_rows"]
        self.assertEqual((proof["status"], proof["row_bound"]), ("VERIFIED_BOUNDED", 316227766016837932))
        self.assertEqual(proof["table_row_bounds"]["c"], 1)
        # Changing a literal must defeat the smaller-domain proof as well.
        bad = copied.plan.node_map()
        plus = bad["copy.plus"]
        bad[plus.id] = replace(plus, columns=bad["copy.minus"].columns)
        changed = replace(copied, plan=replace(copied.plan, nodes=tuple(bad.values())))
        self.assertIsNone(decimal_probe.explain(shared, changed, shared, bound, 5000, "unused"))

    def test_consuming_rank_preserves_bag_observation_but_row_number_needs_an_order_proof(self):
        t = table("t", ("k", "Int64", False))
        shared = scan(t, "a", "")
        other = scan(t, "b", "")

        def plan(copied, kind, ascending=True):
            both = union("a", "b" if copied else "a", "k", "k")
            rank = Expr(kind, result_type="Uint64", nullable=False, partition_by=(), window_name="w",
                        execution_order=0, order_by=(SortOrder("out", ascending, ascending),),
                        window_frame="rows_unbounded_preceding_current_row")
            attach = Project("rank", both.id, (Projection("out", column("out")), Projection("r", rank)), False, True)
            sources = (shared, other) if copied else (shared,)
            return Snapshot((t,), Plan((*sources, both, attach), attach.id, ("out", "r"), ()))

        before, after = plan(False, "window_rank"), plan(True, "window_rank")
        self.assertProof(before, after, True, 10**18)
        self.assertKernel(before, after, "VERIFIED_BOUNDED")
        changed = plan(True, "window_rank", ascending=False)
        self.assertProof(before, changed, False)
        self.assertKernel(before, changed, "COUNTEREXAMPLE")
        self.assertProof(plan(False, "window_row_number"), plan(True, "window_row_number"), False)

    def test_same_checked_expression_and_changed_error_condition(self):
        t = table("t", ("v", "String", True))
        s = scan(t, "s", "")
        probe = scan(t, "probe", "left.")
        checked = Project("checked", s.id, (Projection("x", column("v"), error_on_null=True),), False)
        match = Join("match", probe.id, checked.id, "left_semi", (JoinKey("left.v", "x"),),
                     Expr("literal", result_type="Bool", nullable=False, value=True))
        original = snapshot((t,), probe, s, checked, match, union(match.id, match.id, "left.v", "left.v"))
        s2 = scan(t, "other", "")
        other = replace(checked, id="again", input=s2.id)
        match2 = replace(match, id="match2", right=other.id)
        both = union(match.id, match2.id, "left.v", "left.v")
        good = snapshot((t,), probe, s, checked, match, s2, other, match2, both)
        self.assertProof(original, good, True, 10**18)
        self.assertKernel(original, good, "VERIFIED_BOUNDED")
        # Make both branches total by eliminating their NULL rows. The
        # original can still fail before either branch forwards a value.
        f = Filter("filter", s.id, Expr("exists", (column("v"),)))
        f2 = replace(f, id="filter2", input=s2.id)
        changed = snapshot((t,), probe, s, f, replace(checked, input=f.id), match,
                           s2, f2, replace(other, input=f2.id), match2, both)
        self.assertProof(original, changed, False)
        self.assertKernel(original, changed, "COUNTEREXAMPLE")

    def test_duplicate_decimal_sum_requires_headroom_for_every_partial_sum(self):
        t = table("t", ("x", "Decimal(34,2)", True))
        s = scan(t, "s", "")
        group = Aggregate("g", s.id, (), (AggregateTrait("x", "sum", "y", "Decimal(35,2)", True, False, False),), "undefined", False)
        before = snapshot((t,), s, group, union(group.id, group.id, "y", "y"))
        s2 = scan(t, "other", "")
        g2 = replace(group, id="g2", input=s2.id)
        after = snapshot((t,), s, group, s2, g2, union(group.id, g2.id, "y", "y"))
        self.assertProof(before, after, True, 10)
        # Ten full-width inputs fit. With eleven, only the final addition
        # can overflow. A twelfth input could cancel an earlier overflow.
        self.assertProof(before, after, True, 11)
        self.assertProof(before, after, False, 12)
        self.assertKernel(before, after, "VERIFIED_BOUNDED")

    def test_computed_decimal_reductions_recheck_independent_row_and_value_limits(self):
        dtype = "Decimal(34,2)"
        t = table("t", ("x", dtype, True))

        def branch(prefix, trait, op="add"):
            source = scan(t, prefix + "read", "")
            twice = Expr(op, (column("x"), column("x")), result_type=dtype, nullable=True)
            project = Project(prefix + "twice", source.id, (Projection("v", twice),), False)
            total = Aggregate(prefix + "total", project.id, (), (trait,), "undefined", False)
            return source, project, total

        state = AverageStateType("Decimal(35,2)", "Uint64", True)
        for trait, bound in ((AggregateTrait("v", "sum", "s", state.sum_type, True, False, False), 12),
                             (AggregateTrait("v", "avg", "s", dtype, True, False, False, state), 10**18)):
            shared = snapshot((t,), *branch("", trait), union("total", "total", "s", "s"))

            def explain(op, boundaries=()):
                copied = snapshot((t,), *branch("", trait), *branch("copy.", trait, op),
                                  union("total", "copy.total", "s", "s"))
                return decimal_probe.explain(shared, copied, shared, bound, 5000, "unused", boundaries=boundaries)

            report = explain("add")
            self.assertEqual(report["status"], "UNKNOWN")
            proofs = report["restricted_proofs"]
            self.assertEqual(proofs["uniform_rows"]["replay_bounds"], ["--rows=11"])
            self.assertEqual(proofs["decimal_abs_sums"]["replay_bounds"], [
                f"--rows={bound}", f"--max-decimal-abs-sum=t.x={(10**35 - 1) // 2}"])
            self.assertIsNone(explain("sub"))
            self.assertIsNone(explain("add", (NativeContextBoundary(shared, "unresolved carrier"),)))

    def test_retained_scalar_check_before_sum_of_copied_join(self):
        source = table("t", ("k", "Uint64", False), ("x", "Decimal(34,2)", True))
        source = replace(source, unique_keys=(UniqueKey(("k",), False),))
        values = table("values", ("v", "Uint64", False))
        first = scan(source, "first", "")
        other = replace(first, id="other")
        lookup = scan(values, "lookup", "")
        true = Expr("literal", result_type="Bool", nullable=False, value=True)

        def case(copy, *, checked=True, explicit=False):
            nodes = [first, other] if copy else [first]
            alias = Project("alias", nodes[-1].id, (Projection("other_k", column("k")),), False)
            match = Join("match", first.id, alias.id, "inner", (JoinKey("k", "other_k"),), true)
            nodes.extend((alias, match, lookup))
            if explicit and checked:
                nodes.append(Limit("check", lookup.id, literal(2), None, "undefined", True))
            count = AggregateTrait("v", "count", "n", "Uint64", False, False, False)
            minimum = AggregateTrait("v", "min", "m", "Uint64", True, False, False)
            group = Aggregate("scalar", nodes[-1].id, (), (count, minimum), "undefined", False)
            value = Projection("key", column("m"), require_at_most_one="n" if checked and not explicit else None)
            select = Project("value", group.id, (value,), False)
            attach = Join("attach", match.id, select.id, "inner", (), Expr("gte", (column("k"), column("key"))))
            total = AggregateTrait("x", "sum", "out", "Decimal(35,2)", True, False, False)
            result = Aggregate("result", attach.id, (), (total,), "undefined", False)
            return snapshot((source, values), *nodes, group, select, attach, result)

        # A unique match contributes at most one amount per source row.
        # The proof needs the same check and headroom on successful inputs.
        a, b = case(False), case(True)
        self.assertProof(a, b, True, 10)
        self.assertProof(a, b, True, 11)
        self.assertProof(a, b, False, 12)
        self.assertProof(a, case(True, checked=False), False, 10)
        self.assertKernel(case(False, explicit=True), case(True, explicit=True), "VERIFIED_BOUNDED")
        self.assertKernel(case(False, explicit=True), case(True, checked=False), "COUNTEREXAMPLE")

    def test_exactly_one_copy_can_supply_the_visitation_for_a_retained_reduction(self):
        t = table("t", ("x", "Decimal(34,2)", True))
        s, other = scan(t, "s", ""), scan(t, "other", "")
        trait = AggregateTrait("x", "sum", "out", "Decimal(35,2)", True, False, False)
        reduction = Aggregate("g", s.id, (), (trait,), "undefined", False)
        # One use observes the scan as a bag. Keep the order of the
        # input that feeds the SUM, even if it is the second port.
        cross = Join("attach", s.id, reduction.id, "cross", (), Expr("literal", result_type="Bool", nullable=False, value=True))
        before = snapshot((t,), s, reduction, cross)
        for group, join in ((replace(reduction, input=other.id), cross), (reduction, replace(cross, left=other.id))):
            after = snapshot((t,), s, other, group, join)
            self.assertProof(before, after, True, 12)
            self.assertKernel(before, after, "VERIFIED_BOUNDED")

        # Both SUMs can observe visitation above the headroom bound.
        # Distinct output operators do not make those scan choices independent.
        other_sum = replace(reduction, id="second")
        both = union(reduction.id, other_sum.id, "out", "out")
        coupled = snapshot((t,), s, reduction, other_sum, both)
        independent = snapshot((t,), s, other, reduction, replace(other_sum, input=other.id), both)
        self.assertProof(coupled, independent, True, 10)
        self.assertProof(coupled, independent, True, 11)
        self.assertProof(coupled, independent, False, 12)

    def test_one_way_replay_keeps_the_original_observation_and_direction(self):
        t = table("t", ("x", "Decimal(34,2)", True), ("y", "Decimal(34,2)", True))
        shared, copy = scan(t, "s", ""), scan(t, "copy", "")
        total = AggregateTrait("x", "sum", "v", "Decimal(35,2)", True, False, False)
        a = Aggregate("a", shared.id, (), (total,), "undefined", False)
        b = replace(a, id="b")
        both = union("a", "b", "v", "v")
        ordered = Sort("sorted", both.id, (SortOrder("out", True, False),), None, "undefined")
        for suffix, kind in (((), "bag"), ((ordered,), "sequence")):
            original = snapshot((t,), shared, a, b, both, *suffix)

            def expanded(trait):
                second = replace(b, input=copy.id, aggregates=(trait,))
                return snapshot((t,), shared, copy, a, second, both, *suffix)

            # Two independent scans can replay a common input order.
            # Twelve rows suffice for different orders to saturate differently.
            separate = expanded(total)
            self.assertProof(original, separate, False, 12)
            for left, right, source, target in ((original, separate, "before", "after"),
                                                (separate, original, "after", "before")):
                report = {"status": "UNKNOWN"}
                explain_reductions(report, (left, right), original, 12)
                self.assertEqual(report["status"], "UNKNOWN")
                inclusion = report["outcome_inclusion"]
                self.assertEqual((inclusion["from"], inclusion["to"]), (source, target))
                self.assertEqual(inclusion["observation_kind"], kind)
                self.assertEqual(inclusion["shared_inputs"], [{"node": "s", "copies": 2}])
                self.assertEqual(inclusion["proof_method"], "logical_shared_input_replay")
            wrong = expanded(replace(total, input="y"))
            self.assertIsNone(shared_input_inclusion(ValidatedPlan(original), ValidatedPlan(wrong), bool(suffix), 12))
            if not suffix:
                self.assertIsNone(shared_input_inclusion(ValidatedPlan(original), ValidatedPlan(separate), True, 12))
                self.assertKernel(original, wrong, "COUNTEREXAMPLE")

    def test_replay_closed_subtotals_under_independent_rollups(self):
        bound = 10**18

        def plan(copied, *, precision=16, wrong=False):
            kind = f"Decimal({precision},2)"
            t = table("t", ("k", "Uint64", False), ("x", kind, True), ("y", kind, True))
            nodes = []
            total = AggregateTrait("x", "sum", "v", "Decimal(35,2)", True, False, False)
            for suffix in ("1", "2") if copied else ("1",):
                read, factor = scan(t, "s" + suffix, ""), scan(t, "r" + suffix, "r")
                measure = "y" if wrong and suffix == "2" else "x"
                group = Aggregate("g" + suffix, read.id, ("k",), (replace(total, input=measure),), "undefined", False)
                pairs = Join("pairs" + suffix, group.id, factor.id, "cross", (),
                             Expr("literal", result_type="Bool", nullable=False, value=True))
                nodes.extend((read, group, factor, pairs))
            a = Aggregate("a", "pairs1", (), (replace(total, input="v"),), "undefined", False)
            b = replace(a, id="b", input="pairs2" if copied else "pairs1")
            return snapshot((t,), *nodes, a, b, union("a", "b", "v", "v"))

        original, separate = plan(False), plan(True)
        # A subtotal fits. Repeating it for every row can saturate the
        # outer sum. Independent rollups can replay a common visitation.
        self.assertProof(original, separate, False, bound)
        for a, b, direction in ((original, separate, "before"), (separate, original, "after")):
            report = {"status": "UNKNOWN"}
            explain_reductions(report, (a, b), original, bound)
            self.assertEqual(report["status"], "UNKNOWN")
            self.assertEqual(report["outcome_inclusion"]["from"], direction)
            self.assertEqual(report["outcome_inclusion"]["shared_inputs"], [{"node": "pairs1", "copies": 2}])
        for a, b in ((original, plan(True, wrong=True)), (plan(False, precision=35), plan(True, precision=35))):
            self.assertIsNone(shared_input_inclusion(ValidatedPlan(a), ValidatedPlan(b), False, bound))

    def test_one_sensitive_copy_cannot_hide_a_second_ordered_dependency(self):
        t = table("t", ("v", "Uint64", False))
        s = scan(t, "s", "")
        other = replace(s, id="other")

        def plan(copy, *, both):
            prefix = Limit("first", s.id, literal(1), None, "undefined")
            right = other if copy else s
            nodes = [s, other, prefix] if copy else [s, prefix]
            if both:
                right = replace(prefix, id="second", input=right.id)
                nodes.append(right)
            return snapshot((t,), *nodes, union(prefix.id, right.id, "v", "v"))

        self.assertProof(plan(False, both=False), plan(True, both=False), True)
        self.assertKernel(plan(False, both=False), plan(True, both=False), "VERIFIED_BOUNDED")
        self.assertProof(plan(False, both=True), plan(True, both=True), False)

    def test_observer_can_see_a_copied_bags_encounter_order(self):
        t = table("t", ("v", "Uint64", False))
        s = scan(t, "s", "")
        copy = scan(t, "other", "")
        original = replace(union(s.id, s.id, "v", "v"), ordered=True)
        expanded = replace(union(s.id, copy.id, "v", "v"), ordered=True)
        self.assertProof(snapshot((t,), s, original), snapshot((t,), s, copy, expanded), False)

    def test_double_variance_has_no_integral_magnitude_certificate(self):
        t = table("t", ("x", "Double", True))
        s = scan(t, "s", "")
        variance = AggregateTrait("x", "stddev_samp", "y", "Double", True, False, False, VarianceStateType("Double", True))
        group = Aggregate("g", s.id, (), (variance,), "undefined", False)
        other = replace(group, id="independent")
        before = snapshot((t,), s, group, union(group.id, group.id, "y", "y"))
        after = snapshot((t,), s, group, other, union(group.id, other.id, "y", "y"))
        before, after = (replace(s, semantic_mode=BINARY64_SEMANTIC_MODE) for s in (before, after))
        self.assertProof(before, after, False, 10**18)
        self.assertIsNone(shared_input_inclusion(ValidatedPlan(before), ValidatedPlan(after), False, 10**18))

    def test_deeply_shared_union_uses_the_captured_ports(self):
        t = table("t", ("v", "Uint64", False))
        s = scan(t, "s", "")
        copy = scan(t, "other", "")

        def nest(scans, first):
            nodes = [*scans, first]
            for i in range(40):
                last = nodes[-1].id
                nodes.append(replace(union(last, last, "out", "out"), id=str(i)))
            return snapshot((t,), *nodes)

        before = nest((s,), union(s.id, s.id, "v", "v"))
        after = nest((s, copy), union(s.id, copy.id, "v", "v"))
        p = build_transformation_pair_problem(before, after, 10**18, 2000, observation_snapshot=before)
        self.assertEqual(p.proof_method, "logical_shared_subtree_congruence")
