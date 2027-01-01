"""Cross-check the sufficient logical equality certificate against the SMT row semantics."""
import copy
import subprocess
import unittest
from unittest import mock
from dataclasses import replace
from itertools import product

from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.boolean_lookup import (
    bound_boolean_filters, domain_exists_probes, membership_values, restricted_membership, sibling_probes,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import TableRowBounds
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.conditional_proofs import (
    logical_reduction_projection, verify_logical_inputs,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.conditions import Condition
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.group_cardinality import companion_group_rows
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.lateral_expansion import expand_lateral_joins
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.subquery_congruence import (
    _distinct_lateral_probes, _grouped_lateral_lookups, correlated_bag_observation, subquery_observation,
    grouped_boolean_observation, grouped_scalar_lookups,
    scalar_domain_lookups, singleton_scalar_lookups,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Aggregate, AggregateTrait, AverageStateType, Column, Expr, Filter, Join, JoinKey, LateralApply, Limit, MarkJoin, OuterBind, Plan, Project, Projection,
    ResultObservation, Scan, ScanColumn, Snapshot, SnapshotError, Sort, SortOrder, Table, UnionAll, UnionInput, UniqueKey, VarianceStateType,
    binary64_average_state,
    BINARY64_ORDER_COMPARISON, BINARY64_SEMANTIC_MODE, ExistsSubplan, InSubplan, ScalarSubplan, SubplanOutput, parse_snapshot,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.logical_congruence import (
    equivalent, input_cardinality_bound, moment_summary, proven_observation, signature_match,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.shared_subtrees import shared_subtree_observation
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.split_aggregate import split_aggregate_observation
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.types import INTEGER_TYPES
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import (
    build_logical_kernel_problem_for_tests, build_transformation_pair_problem, solve,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier import average_probe, decimal, decimal_probe, smt, verify
from .test_join import SOLVER, _snapshot
from .test_proof_contract import assert_abstract_candidate
from .test_subplans import (
    _bound_boolean_snapshot, _correlated_scalar_snapshot, _exists_snapshot, _in_snapshot, _lower_in_snapshot,
    _nested_scalar_in_snapshot,
)
from .test_union_all_variadic import _snapshot as union_spec
from .test_verify import scalar_subplan_inline_snapshot
from .test_window_rank import _snapshot as rank_spec
from .test_window_sum import _snapshot as window_sum_spec


def scalar_apply_pair(raw):
    """The native layout computes a scalar per distinct outer key and attaches it to all matching rows."""
    before = parse_snapshot(raw)
    sub, = (s for s in before.plan.subplans if isinstance(s, ScalarSubplan))
    nodes = before.plan.node_map()
    consumer = nodes[sub.consumers[0]]
    project = Project("domain_names", consumer.input, (
        Projection("domain.k", Expr("column", column="outer.k")),), True)
    group = Aggregate("domain", project.id, ("domain.k",), (), "undefined", False)
    bind = nodes["outer_bind"]
    nodes[bind.id] = replace(bind, dependency="domain.k", output=bind.local_column)
    apply = LateralApply("per_key", group.id, sub.root, ((bind.id, "domain.k"),))
    join = Join("attach", consumer.input, apply.id, "left", (JoinKey("outer.k", "domain.k", True),),
                Expr("literal", result_type="Bool", nullable=False, value=True))
    value = Projection("result", Expr("column", column=sub.output.column))
    nodes[consumer.id] = replace(consumer, input=join.id, columns=(consumer.columns[0], value))
    plan = replace(before.plan, nodes=(*nodes.values(), project, group, apply, join),
                   subplans=tuple(s for s in before.plan.subplans if s is not sub))
    return before, replace(before, plan=plan)


def lateral_exists_pair(*, mark=False):
    raw = _exists_snapshot()
    raw["schema"]["tables"][0]["columns"].append({"name": "z", "type": "Int64", "nullable": True})
    before = parse_snapshot(raw)
    outer, inner, selected = before.plan.nodes
    outer = replace(outer, columns=outer.columns + (ScanColumn("z", "outer.z"),))
    before = replace(before, unordered_result=True, plan=replace(before.plan, nodes=(outer, inner, selected)))
    true = Expr("literal", result_type="Bool", nullable=False, value=True)
    names = Project("names", outer.id, (Projection("d", Expr("column", column="outer.x")),), False)
    domain = Aggregate("domain", names.id, ("d",), (), "undefined", False)
    bind = OuterBind("bind", inner.id, "d", "Int64", True, "local")
    match = Expr("eq", (Expr("column", column="local"), Expr("column", column="inner.x")))
    where = Filter("where", bind.id, match)
    apply = LateralApply("apply", domain.id, where.id, ((bind.id, "d"),))
    hits = replace(domain, id="hits", input=apply.id)
    marked = Project("marked", hits.id, (
        Projection("key", Expr("column", column="d")), Projection("seen", true)), False)
    lookup = Join("lookup", outer.id, marked.id, "left", (JoinKey("outer.x", "key"),), true)
    flag = Expr("if_present", (Expr("column", column="seen"), Expr("bound", depth=0), replace(true, value=False)),
                result_type="Bool", nullable=False)
    if mark:
        lookup = MarkJoin("lookup", outer.id, apply.id, (JoinKey("outer.x", "d"),), (), "seen")
    nodes = (outer, inner, names, domain, bind, where, apply, *(() if mark else (hits, marked)), lookup,
             replace(selected, input=lookup.id, predicate=flag))
    return before, replace(before, plan=replace(before.plan, nodes=nodes, subplans=()))


def sum_requiring_headroom(nodes):
    # Either sign must be possible so saturation cannot by itself prove
    # order independence. Each row contributes almost 10**16 in magnitude.
    field = Expr("column", column=nodes[-1].keys[0].left)
    negative = Expr("lt", (field, Expr("literal", result_type="Int64", value=0, nullable=False)))
    values = tuple(Expr("literal", result_type="Decimal(16,0)", nullable=True,
                        value=decimal.Literal("finite", sign * (10**16 - 1))) for sign in (-1, 1))
    amount = Expr("if", (negative, *values), result_type="Decimal(16,0)", nullable=True)
    amounts = Project("amounts", nodes[-1].id, (Projection("v", amount),), False)
    total = AggregateTrait("v", "sum", "n", "Decimal(35,0)", True, False, False)
    group = Aggregate("total", amounts.id, (), (total,), "undefined", False)
    return Plan((*nodes, amounts, group), group.id, ("n",), ())


def grouped_pair():
    base = _snapshot(unique=False)
    left, right, join = base.plan.nodes
    cross = replace(join, kind="cross", keys=())
    a, b = (Expr("column", column=c) for c in ("L.k", "R.k"))
    where = Filter("select", cross.id, Expr("eq", args=(b, a)))
    trait = AggregateTrait("R.k", "count", "n", "Uint64", False, False, False)
    group = Aggregate("group", where.id, ("L.k",), (trait,), "undefined", False)
    before = replace(base, plan=Plan((left, right, cross, where, group), group.id, ("L.k", "n"), ()))
    swapped = replace(join, left=right.id, right=left.id, keys=(JoinKey("R.k", "L.k"),))
    after = replace(base, plan=replace(before.plan, nodes=(right, left, swapped, replace(group, input=swapped.id))))
    return before, after


def distinct_count_pair(inner_keys=("k", "x"), after_limit=1, after_ascending=False):
    columns = tuple(Column(name, "Int64", True) for name in ("k", "x", "extra"))
    table = Table("t", columns, ())
    scan = Scan("scan", "t", tuple(ScanColumn(c.name, c.name) for c in columns), None, None)
    count = AggregateTrait("x", "count", "n", "Uint64", False, True, False)
    group = Aggregate("counts", scan.id, ("k",), (count,), "undefined", False)
    dedup = Aggregate("pairs", scan.id, inner_keys, (), "undefined", False)
    expanded = replace(group, input=dedup.id, aggregates=(replace(count, distinct=False),))
    k = Expr("literal", result_type="Uint64", nullable=False, value=1)
    sort = Sort("sorted", group.id, (SortOrder("n", False, False),), None, "undefined")
    limit = Limit("limited", sort.id, k, None, "undefined", False)
    top = replace(sort, order=(SortOrder("n", after_ascending, False),), limit=replace(k, value=after_limit))
    return (Snapshot((table,), Plan((scan, group, sort, limit), limit.id, ("k", "n"), ())),
            Snapshot((table,), Plan((scan, dedup, expanded, top), top.id, ("k", "n"), ())))


def split_distinct_pair(grouped, average=False, required_value=None, source_type="Int64", distinct="count",
                        argument_type="Int64"):
    """One DISTINCT lane and an ordinary reduction over a shared scan."""
    keys = ("k",) if grouped else ()
    required = grouped if required_value is None else required_value
    table = Table("t", (Column("k", "Int64", True), Column("x", argument_type, True),
                        Column("v", source_type, not required)), ())
    scan = Scan("scan", "t", tuple(ScanColumn(c.name, c.name) for c in table.columns), None, None)
    counting = distinct == "count"
    first_type = "Uint64" if counting else argument_type
    state = None
    integral_distinct = distinct == "avg" and argument_type in INTEGER_TYPES
    if integral_distinct:
        first_type = "Double"
        state = AverageStateType("Double", "Uint64", True, "integral_double_v1", argument_type, 2)
    elif distinct == "avg" and argument_type == "Double":
        state = binary64_average_state(True)
    elif distinct == "avg":
        state = AverageStateType(decimal.sum_type(argument_type), "Uint64", True)
    first = AggregateTrait("x", distinct, "n", first_type, not counting, True, False, state)
    stat = AggregateTrait("v", "sum", "m", "Double" if source_type == "Double" else "Int64",
                          not (grouped and required), False, False)
    if average:
        state = (binary64_average_state(not required) if source_type == "Double" else
                 AverageStateType("Double", "Uint64", not required, "integral_double_v1", source_type, 2))
        stat = replace(stat, function="avg", output_type="Double", state=state)
    group = Aggregate("group", scan.id, keys, (first, stat), "undefined", False)
    before = Snapshot((table,), Plan((scan, group), group.id, keys + ("n", "m"), ()),
                      semantic_mode=BINARY64_SEMANTIC_MODE if average or integral_distinct
                      or "Double" in (source_type, argument_type) else None)

    def alias(field, output=None):
        return Projection(output or field, Expr("column", column=field))

    def absent(t):
        return Expr("null", result_type=t, nullable=True)

    def lift(field, t):
        true = Expr("literal", result_type="Bool", nullable=False, value=True)
        return Expr("if", (true, Expr("column", column=field), absent(t)), result_type=t, nullable=True)

    a = Project("a", scan.id, tuple(alias(c.name) for c in table.columns), False)
    b = Project("b", scan.id, (alias("k", "key"), alias("v", "value")), False)
    pairs = Aggregate("pairs", a.id, keys + ("x",), (), "undefined", False)
    left = Aggregate("left", pairs.id, keys, (replace(first, distinct=False),), "intermediate", False)
    partial_stat = replace(stat, input="value", output_nullable=not required)
    right = Aggregate("right", b.id, ("key",) if grouped else (), (partial_stat,), "intermediate", False)
    first_port = "cnt" if counting else "n"
    x = Project("x", left.id, tuple(alias(k) for k in keys) + (
        Projection(first_port, lift("n", first_type)) if counting else alias("n"),
        Projection("empty", absent(stat.output_type))), False)
    y = Project("y", right.id, tuple(alias(k) for k in right.keys) + (
        Projection("zero", absent(first_type)), Projection("val", lift("m", stat.output_type)) if required else alias("m", "val")), False)
    union = UnionAll("union", (UnionInput(x.id, keys + (first_port, "empty")), UnionInput(y.id, right.keys + ("zero", "val"))),
                     keys + ("counts", "stats"), False)
    final = Aggregate("merged", union.id, keys, (
        replace(first, input="counts", function="sum" if counting else distinct, output_nullable=True,
                distinct=False, unwrap=counting and not grouped),
        replace(stat, input="stats", output_nullable=True)), "final", False)
    nodes = (scan, a, b, pairs, left, right, x, y, union, final)
    if grouped:
        checked = Project("checked", final.id, (alias("k"),) + tuple(
            replace(alias(c), error_on_null=True, require_total=True) if unwrap else alias(c)
            for c, unwrap in (("n", counting), ("m", required))), True)
        nodes += (checked,)
    return before, replace(before, plan=replace(before.plan, nodes=nodes, root=nodes[-1].id))


class DecimalMeanDistinctTest(unittest.TestCase):
    @staticmethod
    def pair(dtype="Decimal(12,2)", *, keys=()):
        distinct, _ = split_distinct_pair(False, distinct="avg", argument_type=dtype)
        scan, group = distinct.plan.nodes
        first, companion = group.aggregates

        def plan(use_distinct):
            traits = (replace(first, distinct=use_distinct), companion)
            node = replace(group, keys=keys, aggregates=traits)
            return replace(distinct, plan=Plan((scan, node), node.id, (*keys, "n", "m"), ()))

        return plan(True), plan(False)

    def test_only_the_local_group_size_matters(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import KeyRowBound

        def proved(pair, bound):
            result = build_transformation_pair_problem(
                *pair, bound, 5000, observation_snapshot=pair[0], structural_only=True)
            return result is not None and result.unconditional_certificate

        global_mean = self.pair()
        per_key = self.pair(keys=("k",))
        local = TableRowBounds(10**18, {}, key_row_bounds=(KeyRowBound("t", ("k",), 2),))
        self.assertTrue(proved(global_mean, 2))
        self.assertFalse(proved(global_mean, 3))
        self.assertTrue(proved(per_key, local))
        self.assertFalse(proved(global_mean, local))
        self.assertTrue(proved(self.pair(keys=("x",)), 10**18))
        self.assertFalse(proved(self.pair(keys=("x",)), 1 << 64))
        self.assertTrue(proved(self.pair("Decimal(35,2)"), 1))
        self.assertFalse(proved(self.pair("Decimal(35,2)"), 2))
        self.assertFalse(proved(self.pair("Decimal(35,2)", keys=("x",)), 2))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_exact_decimal_states_with_duplicate_values(self):
        def replay(values, *, dtype="Decimal(12,2)", keys=()):
            pair = self.pair(dtype, keys=keys)
            data = {"t": [{"k": None, "x": price, "v": 1} for price in values]}
            result = verify.replay_transformation_input(
                *pair, len(values), SOLVER, data, observation_snapshot=pair[0], timeout_ms=5000)
            return result.status

        for value in (None, -35, 100, decimal.INF, -decimal.INF, decimal.NAN):
            with self.subTest(value=value):
                self.assertEqual(replay([value, value]), "WITNESS_NOT_REPRODUCED")
                self.assertEqual(replay([value] * 3, keys=("x",)), "WITNESS_NOT_REPRODUCED")
        self.assertEqual(replay([100, 100, 400]), "COUNTEREXAMPLE")
        self.assertEqual(replay([decimal.INF - 1] * 2, dtype="Decimal(35,2)"), "COUNTEREXAMPLE")


class LogicalCongruenceTest(unittest.TestCase):
    def _check_split_visits(self, a, b, bound):
        # A trace correspondence can match the rounded results. Keep
        # testing that the stronger order-independent proof fails.
        self.assertIsNone(split_aggregate_observation(ValidatedPlan(a), ValidatedPlan(b), bound))
        proof = build_transformation_pair_problem(
            a, b, bound, observation_snapshot=a, structural_only=True)
        self.assertEqual(proof.proof_method, "logical_split_reduction_visits")
        verdict = solve(proof, "unused", bound, 1000).to_json()
        self.assertEqual(verdict["proof_obligation"], "outcome_language_equality")

    @staticmethod
    def _copy_second_scan(split):
        nodes = split.plan.node_map()
        nodes["copy"] = replace(nodes["scan"], id="copy")
        nodes["b"] = replace(nodes["b"], input="copy")
        return replace(split, plan=replace(split.plan, nodes=tuple(nodes.values())))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_split_copied_filters_use_source_fields_and_keep_nulls(self):
        def filter_input(side, consumer, field="x", operation="gt"):
            nodes = side.plan.node_map()
            source = nodes[consumer].input
            test = Expr(operation, (Expr("column", column=field),
                                    Expr("literal", result_type="Int64", nullable=False, value=0)))
            gate = Filter("selected_" + source, source, test)
            nodes[gate.id] = gate
            nodes[consumer] = replace(nodes[consumer], input=gate.id)
            return replace(side, plan=replace(side.plan, nodes=tuple(nodes.values())))

        for grouped in (False, True):
            ordinary, split = split_distinct_pair(grouped, distinct="sum")
            left = filter_input(ordinary, "group")
            partial = filter_input(self._copy_second_scan(split), "a")
            nodes = partial.plan.node_map()
            scan = nodes["copy"]
            nodes["copy"] = replace(scan, columns=tuple(
                replace(c, output="new_x") if c.source == "x" else c for c in scan.columns))
            partial = replace(partial, plan=replace(partial.plan, nodes=tuple(nodes.values())))
            right = filter_input(partial, "b", "new_x")
            for a, b in ((left, right), (right, left)):
                self.assertEqual(split_aggregate_observation(ValidatedPlan(a), ValidatedPlan(b), 10**18), "bag")
            direct = build_logical_kernel_problem_for_tests(left, right, 2, 10000)
            self.assertEqual(solve(direct, SOLVER, 2, 10000).status, "VERIFIED_BOUNDED")
            for other in (partial, filter_input(partial, "b", "k"), filter_input(partial, "b", "new_x", "gte")):
                self.assertIsNone(split_aggregate_observation(ValidatedPlan(left), ValidatedPlan(other), 10**18))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_integer_join_comparisons_ignore_only_lossless_widening(self):
        for kind in ("inner", "full"):
            base = _snapshot(kind, unique=False)
            lhs, rhs = base.tables
            left, right, join = base.plan.nodes
            rhs = replace(rhs, columns=(Column("k", "Int32", True), Column("v", "Int32", True)))
            right = replace(right, columns=(*right.columns, ScanColumn("v", "other")))
            base = replace(base, tables=(lhs, rhs), plan=replace(base.plan, nodes=(left, right, join)))

            def materialized(field, *, narrow=False):
                expr = Expr("column", column=field)
                if narrow:
                    expr = Expr("cast_integral", (expr,), result_type="Int16", nullable=True)
                wide = Expr("widen_integral", (expr,), result_type="Int64", nullable=True)
                columns = (Projection("R.k", Expr("column", column="R.k")), Projection("key", wide))
                keys = Project("keys", right.id, columns, True)
                keyed = replace(join, right=keys.id, keys=(JoinKey("L.k", "key"),))
                return replace(base, plan=replace(base.plan, nodes=(left, right, keys, keyed)))

            for candidate, equal in ((materialized("R.k"), True), (materialized("other"), False),
                                     (materialized("R.k", narrow=True), False)):
                with self.subTest(kind=kind, expr=candidate.plan.nodes[-2].columns[-1]):
                    schemas = ValidatedPlan(base).schemas, ValidatedPlan(candidate).schemas
                    proof = proven_observation(base, candidate, before_evaluation=True, schemas=schemas, row_bound=10**18)
                    self.assertEqual(proof, "bag" if equal else None)
                    direct = build_logical_kernel_problem_for_tests(base, candidate, 2, 10000)
                    verdict = solve(direct, SOLVER, 2, 10000)
                    self.assertEqual(verdict.status, "VERIFIED_BOUNDED" if equal else "COUNTEREXAMPLE")

    def test_shared_scan_keeps_the_only_rounded_arm(self):
        for grouped in (False, True):
            for distinct in ("count", "sum", "min", "max"):
                with self.subTest(grouped=grouped, distinct=distinct):
                    unsplit, shared = split_distinct_pair(grouped, average=True, required_value=True, distinct=distinct)
                    copied = self._copy_second_scan(shared)
                    for a, b in ((shared, copied), (copied, shared)):
                        proof = build_transformation_pair_problem(
                            a, b, 10**18, observation_snapshot=a, structural_only=True)
                        self.assertEqual(proof.proof_method, "logical_shared_subtree_congruence")
                        verdict = solve(proof, "unused", 10**18, 1000).to_json()
                        self.assertEqual(verdict["proof_obligation"], "outcome_language_equality")
                    self._check_split_visits(unsplit, copied, 10**18)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_shared_scan_against_explicit_split_rows(self):
        for grouped in (False, True):
            for distinct in ("count", "sum", "min", "max"):
                _, shared = split_distinct_pair(grouped, average=True, required_value=True, distinct=distinct)
                copied = self._copy_second_scan(shared)
                for bound in (0, 2):
                    problem = build_transformation_pair_problem(
                        shared, copied, bound, observation_snapshot=shared, explicit_rows=True)
                    self.assertIsNone(problem.proof_method)
                    self.assertEqual(solve(problem, SOLVER, bound, 10000).status, "VERIFIED_BOUNDED")

    def test_two_distinct_means_cannot_assume_independent_scan_orders(self):
        # If both DISTINCTs emit groups in first-visit order and the
        # columns agree, one scan gives the same mean twice. Separate
        # scans can give different means on the same three rows. This
        # illustrates the missing premise, not a runtime schedule claim.
        large = float(2**53)
        self.assertNotEqual(((1.0 + 5.0) + large) / 3, ((1.0 + large) + 5.0) / 3)
        for grouped in (False, True):
            _, shared = split_distinct_pair(grouped, average=True, distinct="avg", required_value=True)
            nodes = shared.plan.node_map()
            right = nodes["right"]
            distinct = Aggregate("other_pairs", right.input, right.keys + ("value",), (), "undefined", False)
            nodes[distinct.id] = distinct
            nodes["right"] = replace(right, input=distinct.id)
            shared = replace(shared, plan=replace(shared.plan, nodes=tuple(nodes.values())))
            copied = self._copy_second_scan(shared)
            for a, b in ((shared, copied), (copied, shared)):
                self.assertIsNone(build_transformation_pair_problem(
                    a, b, 3, observation_snapshot=a, structural_only=True))

    def test_shared_scan_requires_private_padding_and_unobserved_group_order(self):
        def proof(a, b):
            return shared_subtree_observation(ValidatedPlan(a), ValidatedPlan(b), 10**18)

        def change(s, key, **kwargs):
            return replace(s, plan=replace(s.plan, nodes=tuple(
                replace(n, **kwargs) if n.id == key else n for n in s.plan.nodes)))

        _, shared = split_distinct_pair(True, average=True)
        copied = self._copy_second_scan(shared)
        nodes = copied.plan.node_map()
        self.assertEqual(proof(shared, copied), "bag")
        # If both visits can change rounding, keeping either order alone is insufficient.
        _, two = split_distinct_pair(True, average=True, distinct="avg")
        self.assertIsNone(proof(two, self._copy_second_scan(two)))
        # A filter on the copied scan or a wider deduplication key can
        # change rows even on exact inputs.
        self.assertIsNone(proof(shared, change(copied, "copy", predicate=Expr(
            "literal", result_type="Bool", nullable=False, value=False))))
        self.assertIsNone(proof(shared, change(copied, "pairs", keys=("k", "x", "v"))))
        y = nodes["y"]
        non_null = Projection("zero", Expr("literal", result_type="Uint64", nullable=True, value=1))
        wrong = change(shared, "y", columns=tuple(non_null if c.output == "zero" else c for c in y.columns))
        self.assertIsNone(proof(wrong, self._copy_second_scan(wrong)))

        def prefix(s, sorted_input):
            one = Expr("literal", result_type="Uint64", nullable=False, value=1)
            if sorted_input:
                root = Sort("sorted", s.plan.root, (SortOrder("k", True, True),), one, "undefined")
            else:
                root = Limit("take", s.plan.root, one, None, "undefined")
            return replace(s, plan=replace(s.plan, nodes=(*s.plan.nodes, root), root=root.id))

        self.assertIsNone(proof(prefix(shared, False), prefix(copied, False)))
        self.assertEqual(proof(prefix(shared, True), prefix(copied, True)), "sequence")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_split_distinct_integral_average_requires_order_independent_mean(self):
        for grouped in (False, True):
            before, after = split_distinct_pair(grouped, distinct="avg")
            pair = ValidatedPlan(before), ValidatedPlan(after)
            self.assertEqual(split_aggregate_observation(*pair, 2), "bag")
            explicit = build_logical_kernel_problem_for_tests(before, after, 2, 10000)
            self.assertEqual(solve(explicit, SOLVER, 2, 10000).status, "VERIFIED_BOUNDED")
            self.assertIsNone(split_aggregate_observation(*pair, 3))
            # One copy per distinct source integer gives a triangular sum
            # below 2**53 even when the table contains many duplicates.
            limited = TableRowBounds(10**18, {}, integer_ranges={("t", "x"): (0, 100_000_000)})
            self.assertEqual(split_aggregate_observation(*pair, limited), "bag")
            for a, b, node, source in ((before, after, "group", "scan"), (after, before, "left", "a")):
                self.assertTrue(average_probe.applicable(a, b, 3))
                expected = {"node": node, "input": source, "keys": ["k"] if grouped else [],
                            "argument": "x", "type": "Int64", "distinct": True}
                check = verify_logical_inputs(a, b, before, 10**18, Condition.AVERAGE)
                self.assertEqual(check.method.code, "logical_split_aggregate_congruence")
                self.assertEqual(check.inputs, [expected])
                probe = average_probe.prepare(a, b, before, 3, 5000)
                report = average_probe.check(probe, SOLVER, 3, 5000)
                self.assertEqual(report["status"], "UNKNOWN")
                example = report["rounding_example"]
                self.assertEqual(example["group"], dict(expected, function="avg"))
                self.assertEqual(example["counts"], [[1, 1], [5, 1], [1 << 53, 1]])
                self.assertEqual(len({r["mean_hex"] for r in example["reductions"]}), 2)

    def test_distinct_average_suggests_a_value_bound_without_limiting_duplicates(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier import average_limits

        before, after = split_distinct_pair(True, distinct="avg")
        maximum = (1 << 27) - 1
        expected = TableRowBounds(10**18, {}, integer_ranges={("t", "x"): (-maximum, maximum)})
        # The split arm takes a regular AVG over a deduplicated input.
        # Both forms must expose the same restriction on the base table.
        for left, right in ((before, after), (after, before)):
            limits = TableRowBounds(10**18, {})
            kind, candidate = next(average_limits._candidates(left, limits))
            self.assertEqual((kind, candidate), ("integer_ranges", expected))
            proofs = average_limits.restricted_proof(left, right, before, limits, 5000, "unused", ())
            self.assertEqual(proofs[kind]["replay_bounds"], [
                f"--rows={limits.default}", f"--integer-range=t.x={-maximum}..{maximum}",
            ])

    def test_split_distinct_average_needs_the_same_multiplicity_and_full_read(self):
        before, after = split_distinct_pair(True, distinct="avg")
        nodes = after.plan.node_map()
        del nodes["a"]
        nodes["pairs"] = replace(nodes["pairs"], input="scan")

        def proof(initial):
            split = replace(after, plan=replace(after.plan, nodes=tuple(nodes.values())))
            return verify_logical_inputs(initial, split, initial, 10**18, Condition.AVERAGE).proved

        self.assertTrue(proof(before))
        group = before.plan.node_map()["group"]
        first, second = group.aggregates
        ordinary = replace(group, aggregates=(replace(first, distinct=False), second))
        self.assertFalse(proof(replace(before, plan=replace(before.plan, nodes=(nodes["scan"], ordinary)))))
        nodes["pairs"] = replace(nodes["pairs"], input="copy")
        nodes["copy"] = replace(nodes["scan"], id="copy")
        self.assertTrue(proof(before))
        # A private scan that calls another stored column "x" changes the
        # values. Checking only the aliases would accept this rewrite.
        columns = (ScanColumn("k", "x"), ScanColumn("x", "k"), ScanColumn("v", "v"))
        nodes["copy"] = replace(nodes["copy"], columns=columns)
        self.assertFalse(proof(before))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_split_distinct_decimal_average_requires_sum_and_count_headroom(self):
        before, after = split_distinct_pair(False, distinct="avg", argument_type="Decimal(12,2)")
        pair = ValidatedPlan(before), ValidatedPlan(after)
        self.assertEqual(split_aggregate_observation(*pair, 10**18), "bag")
        self.assertIsNone(split_aggregate_observation(*pair, 1 << 64))
        large = split_distinct_pair(False, distinct="avg", argument_type="Decimal(30,2)")
        self.assertIsNone(split_aggregate_observation(*map(ValidatedPlan, large), 10**18))
        explicit = build_logical_kernel_problem_for_tests(before, after, 2, 10000)
        self.assertEqual(solve(explicit, SOLVER, 2, 10000).status, "VERIFIED_BOUNDED")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_split_integer_distinct_keeps_null_groups_and_neighboring_multiplicity(self):
        for grouped in (False, True):
            for fn in ("sum", "min", "max"):
                with self.subTest(grouped=grouped, function=fn):
                    before, after = split_distinct_pair(grouped, distinct=fn)
                    for a, b in ((before, after), (after, before)):
                        self.assertEqual(split_aggregate_observation(ValidatedPlan(a), ValidatedPlan(b), 10**18), "bag")
                    for bound in (0, 2):
                        explicit = build_logical_kernel_problem_for_tests(before, after, bound, 10000)
                        self.assertEqual(solve(explicit, SOLVER, bound, 10000).status, "VERIFIED_BOUNDED")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_split_distinct_sum_rejects_an_extra_key_and_unsafe_unwrap(self):
        before, after = split_distinct_pair(True, distinct="sum")
        nodes = after.plan.node_map()
        checked = nodes["checked"]
        for change in (
            replace(nodes["pairs"], keys=("k", "x", "v")),
            replace(checked, columns=tuple(
                replace(c, error_on_null=True, require_total=True) if c.output == "n" else c
                for c in checked.columns)),
        ):
            altered = replace(after, plan=replace(after.plan, nodes=tuple(
                change if n.id == change.id else n for n in after.plan.nodes)))
            self.assertIsNone(split_aggregate_observation(ValidatedPlan(before), ValidatedPlan(altered), 10**18))
            if change.id == "pairs":
                explicit = build_logical_kernel_problem_for_tests(before, altered, 2, 10000)
                self.assertEqual(solve(explicit, SOLVER, 2, 10000).status, "COUNTEREXAMPLE")
            else:
                # The added unwrap also narrows the visible result type.
                with self.assertRaises(verify.SchemaMismatch):
                    build_logical_kernel_problem_for_tests(before, altered, 2, 10000)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_split_aggregate_matches_explicit_empty_nullable_and_duplicate_rows(self):
        for grouped, required in product((False, True), repeat=2):
            before, after = split_distinct_pair(grouped, required_value=required)
            for a, b in ((before, after), (after, before)):
                with mock.patch.object(verify, "Database", side_effect=AssertionError("allocated input rows")):
                    problem = build_transformation_pair_problem(a, b, 10**18, 1000, observation_snapshot=before)
                self.assertEqual(problem.proof_method, "logical_split_aggregate_congruence")
                self.assertEqual(solve(problem, "unused", 10**18, 1000).status, "VERIFIED_BOUNDED")
            for bound in (0, 2):
                direct = build_logical_kernel_problem_for_tests(before, after, bound, 10000)
                self.assertIsNone(direct.proof_method)
                self.assertEqual(solve(direct, SOLVER, bound, 10000).status, "VERIFIED_BOUNDED")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_split_aggregate_rejects_wider_deduplication_and_non_null_padding(self):
        before, after = split_distinct_pair(False)
        nodes = after.plan.node_map()
        y = nodes["y"]
        one = Expr("literal", result_type="Uint64", nullable=True, value=1)
        for change in (replace(nodes["pairs"], keys=("x", "v")),
                       replace(y, columns=(Projection("zero", one), y.columns[1]))):
            with self.subTest(node=change.id):
                altered = replace(after, plan=replace(after.plan, nodes=tuple(
                    change if n.id == change.id else n for n in after.plan.nodes)))
                self.assertIsNone(split_aggregate_observation(ValidatedPlan(before), ValidatedPlan(altered), 2))
                direct = build_logical_kernel_problem_for_tests(before, altered, 2, 10000)
                self.assertEqual(solve(direct, SOLVER, 2, 10000).status, "COUNTEREXAMPLE")

    def test_split_aggregate_does_not_inherit_single_scan_average_order(self):
        left, right = map(ValidatedPlan, split_distinct_pair(True, average=True))
        self.assertEqual(split_aggregate_observation(left, right, 2), "bag")
        self.assertIsNone(split_aggregate_observation(left, right, 3))

    def test_split_projection_retains_top_count_but_not_rounded_average(self):
        bound = 10**18
        one = Expr("literal", result_type="Uint64", nullable=False, value=1)

        def top(s, ascending=False, *, by_mean=False):
            key = (SortOrder("m", True, True, BINARY64_ORDER_COMPARISON) if by_mean
                   else SortOrder("n", ascending, False))
            root = Sort("sorted", s.plan.root, (key,), one, "undefined")
            return replace(s, plan=replace(s.plan, nodes=(*s.plan.nodes, root), root=root.id))

        def select(s):
            return replace(s, plan=replace(s.plan, output=("k", "n")))

        def proof(a, b):
            return build_transformation_pair_problem(
                a, b, bound, 5000, observation_snapshot=a, structural_only=True)

        before, split = split_distinct_pair(True, average=True, source_type="Int16")
        for after in (split, self._copy_second_scan(split)):
            for a, b in ((top(before), top(after)), (top(after), top(before))):
                report = logical_reduction_projection(a, b, a, bound)
                self.assertIsNotNone(report)
                self.assertEqual(report["positions"], [0, 1])
                self.assertEqual(report["observation_kind"], "sequence")
                self.assertEqual(proof(a, b).proof_method, "logical_split_reduction_visits")
                self.assertEqual(proof(select(a), select(b)).proof_method, "logical_reduction_projection")
            self.assertIsNone(logical_reduction_projection(top(before), top(after, True), top(before), bound))
            left, right = top(before, by_mean=True), top(after, by_mean=True)
            self.assertIsNone(logical_reduction_projection(left, right, left, bound))
            self.assertIsNone(proof(select(left), select(right)))

        for node, name, source in (("a", "x", "k"), ("b", "key", "x")):
            nodes = split.plan.node_map()
            cols = tuple(replace(c, expression=Expr("column", column=source)) if c.output == name else c
                         for c in nodes[node].columns)
            nodes[node] = replace(nodes[node], columns=cols)
            changed = replace(split, plan=replace(split.plan, nodes=tuple(nodes.values())))
            self.assertIsNone(logical_reduction_projection(top(before), top(changed), top(before), bound))
            self.assertIsNone(proof(select(top(before)), select(top(changed))))

    def test_split_projection_preserves_a_small_distinct_mean(self):
        # A DISTINCT Int16 sum stays exact at any cardinality. The
        # adjacent Int64 mean can still change with visit order.
        pair = split_distinct_pair(True, average=True, distinct="avg", argument_type="Int16")
        for a, b in (pair, pair[::-1]):
            report = logical_reduction_projection(a, b, a, 10**18)
            self.assertEqual(report["columns"], ["k", "n"])
            self._check_split_visits(a, b, 10**18)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_split_projection_hides_only_the_distinct_mean(self):
        bound = 10**18
        for grouped in (False, True):
            before, after = split_distinct_pair(grouped, distinct="avg")
            expected = ["k", "m"] if grouped else ["m"]

            def hide(s):
                return replace(s, plan=replace(s.plan, output=tuple(expected)))

            for a, b in ((before, after), (after, before)):
                result = logical_reduction_projection(a, b, before, bound)
                self.assertIsNotNone(result)
                self.assertEqual(result["columns"], expected)
                self._check_split_visits(a, b, bound)

                proof = build_transformation_pair_problem(
                    hide(a), hide(b), bound, 5000, observation_snapshot=hide(a), structural_only=True)
                self.assertIsNotNone(proof)
                direct = build_logical_kernel_problem_for_tests(hide(a), hide(b), 2, 5000)
                self.assertEqual(solve(direct, SOLVER, 2, 5000).status, "VERIFIED_BOUNDED")

    def test_input_conditions_cannot_substitute_schedule_or_lookup_premises(self):
        before, after = split_distinct_pair(True, average=True)
        for condition in (Condition.SCHEDULE, Condition.SCALAR):
            with self.subTest(condition=condition), self.assertRaisesRegex(ValueError, "input condition"):
                verify_logical_inputs(before, after, before, 2, condition)
        with self.assertRaisesRegex(ValueError, "only a group check"):
            verify_logical_inputs(before, after, before, 2, Condition.MOMENT, group_limit=2)
        with self.assertRaisesRegex(ValueError, "nonnegative integer"):
            verify_logical_inputs(before, after, before, 2, Condition.GROUP)

    def test_split_aggregate_stability_condition_uses_original_group_leaves(self):
        before, after = split_distinct_pair(True, average=True)
        for a, b, node, source, key, value in ((before, after, "group", "scan", "k", "v"),
                                               (after, before, "right", "b", "key", "value")):
            for condition in (Condition.AVERAGE, Condition.MOMENT):
                small = verify_logical_inputs(a, b, before, 2, condition)
                self.assertEqual(small.method.code, "logical_split_aggregate_congruence")
                self.assertEqual(small.inputs, [])
                expected = {"node": node, "input": source, "keys": [key], "argument": value, "type": "Int64"}
                if condition is Condition.MOMENT:
                    expected["function"] = "avg"
                large = verify_logical_inputs(a, b, before, 10**18, condition)
                self.assertEqual(large.method, small.method)
                self.assertEqual((large.inputs, large.observation, large.semantic_mode),
                                 ([expected], "bag", BINARY64_SEMANTIC_MODE))

    def test_split_aggregate_stability_cannot_cover_changed_argument_or_keys(self):
        before, after = split_distinct_pair(True, average=True)
        aliases = after.plan.node_map()["b"]
        for index in (0, 1):
            # Use another field of the same type and nullability.
            field = "x" if index == 0 else "other"
            table = replace(before.tables[0], columns=(*before.tables[0].columns, Column("other", "Int64", False)))
            scan = before.plan.node_map()["scan"]
            scan = replace(scan, columns=(*scan.columns, ScanColumn("other", "other")))
            changed = replace(aliases, columns=tuple(
                replace(c, expression=Expr("column", column=field)) if i == index else c
                for i, c in enumerate(aliases.columns)))
            nodes = {"b": changed, "scan": scan}
            lhs, rhs = (replace(s, tables=(table,), plan=replace(s.plan, nodes=tuple(
                nodes.get(n.id, n) for n in s.plan.nodes))) for s in (before, after))
            for a, b in ((lhs, rhs), (rhs, lhs)):
                self.assertFalse(verify_logical_inputs(a, b, lhs, 10**18, Condition.MOMENT).proved)

    def test_split_aggregate_compact_rounding_proves_only_smaller_or_group_limited_inputs(self):
        before, after = split_distinct_pair(True, average=True, source_type="Int16")
        table = replace(before.tables[0], unique_keys=(UniqueKey(("k", "x"), False),))
        before, after = (replace(s, tables=(table,)) for s in (before, after))
        limit = 2**38 + 1
        self.assertFalse(average_probe.applicable(before, after, limit))
        for a, b in ((before, after), (after, before)):
            self.assertTrue(average_probe.applicable(a, b, limit + 1))
            with mock.patch.object(verify, "Database", side_effect=AssertionError("allocated input rows")):
                probe = average_probe.prepare(a, b, before, 10**18, 1000)
                report = average_probe.check(probe, "unused", 10**18, 1000)
            self.assertEqual((report["status"], report["row_bound"]), ("UNKNOWN", 10**18))
            self.assertTrue({"witness", "rounding_example", "proof_method"}.isdisjoint(report))
            small, grouped = report["smaller_bound_proof"], report["group_bound_proof"]
            for proof in (small, grouped):
                self.assertEqual(proof["status"], "VERIFIED_BOUNDED")
                self.assertEqual(proof["proof_method"], "logical_split_aggregate_congruence")
            self.assertEqual(small["row_bound"], limit)
            self.assertEqual(grouped["row_bound"], 10**18)
            self.assertEqual(grouped["key_row_bounds"], [{"table": "t", "columns": ["k"], "max": limit}])
            proofs = report["restricted_proofs"]
            self.assertEqual(proofs["uniform_rows"], {
                **small, "observation_kind": report["observation_kind"], "replay_bounds": [f"--rows={limit}"],
            })
            self.assertEqual(proofs["key_rows"], {
                **grouped, "observation_kind": report["observation_kind"],
                "replay_bounds": [f"--rows={10**18}", f"--max-key-rows=t:k={limit}"],
            })
            recipe = report["compact_rounding_example"]
            self.assertEqual(recipe["constants"], {"k": 0})
            self.assertEqual(recipe["zero_based_row_number"], ["x"])
            self.assertEqual(recipe["argument"], "v")
            self.assertEqual(recipe["counts"], [[-32768, 2**38], [-32767, 2]])
            self.assertEqual(recipe["rows"], limit + 1)
            bulk = -float(2**53)
            sums = (bulk - 2 * 32767, bulk - 32767 - 32767)
            self.assertEqual([r["mean_hex"] for r in recipe["reductions"]], [(s / (limit + 1)).hex() for s in sums])

    def test_compact_average_replay_keeps_explicit_table_limits(self):
        before, after = split_distinct_pair(True, average=True, source_type="Int16")
        limit = 2**38 + 1
        bound = TableRowBounds(10**18, {"t": limit + 1})
        probe = average_probe.prepare(before, after, before, bound, 1000)
        report = average_probe.check(probe, "unused", bound, 1000)
        self.assertEqual(report["status"], "UNKNOWN")
        proofs = report["restricted_proofs"]
        self.assertEqual(proofs["uniform_rows"]["replay_bounds"], [f"--rows={limit}", f"--table-rows=t={limit}"])
        self.assertEqual(proofs["key_rows"]["replay_bounds"], [
            f"--rows={10**18}", f"--table-rows=t={limit + 1}", f"--max-key-rows=t:k={limit}",
        ])

    def test_split_aggregate_compact_rounding_all_narrow_widths(self):
        for width in (8, 16, 32):
            for signed in (True, False):
                kind = ("Int" if signed else "Uint") + str(width)
                before, after = split_distinct_pair(True, average=True, source_type=kind)
                magnitude = 2**(width - 1) if signed else 2**width - 1
                rows = (2**53 // magnitude) + 2
                with self.subTest(kind=kind):
                    self._check_split_visits(before, after, rows)
                    probe = average_probe.prepare(before, after, before, rows, 1000)
                    report = average_probe.check(probe, "unused", rows, 1000)
                    self.assertEqual(report["smaller_bound_proof"]["row_bound"], rows - 1)
                    recipe = report["compact_rounding_example"]
                    self.assertEqual(sum(n for _, n in recipe["counts"]), rows)
                    self.assertEqual(len({r["mean_hex"] for r in recipe["reductions"]}), 2)

    def test_split_aggregate_compact_rounding_rejects_unreachable_groups(self):
        before, after = split_distinct_pair(True, average=True, source_type="Int16")
        for bound in (2**38 + 1, TableRowBounds(10**18, {"t": 2**38}),
                      TableRowBounds(10**18, {}, {("t", "v"): (0, 100)})):
            self.assertIsNone(average_probe.prepare(before, after, before, bound, 1000))
        for key in (("k",), ("v",), ("k", "v")):
            table = replace(before.tables[0], unique_keys=(UniqueKey(key, False),))
            pair = [replace(s, tables=(table,)) for s in (before, after)]
            self.assertIsNone(average_probe.prepare(*pair, pair[0], 10**18, 1000))
        scan, group = before.plan.nodes
        false = Expr("literal", result_type="Bool", nullable=False, value=False)
        filtered = replace(before, plan=replace(before.plan, nodes=(replace(scan, predicate=false), group)))
        self.assertIsNone(average_probe.prepare(filtered, after, before, 10**18, 1000))
        # A rekeyed distinct arm invalidates the plan proof even when the AVG leaves match.
        bad = replace(after, plan=replace(after.plan, nodes=tuple(
            replace(n, keys=("k", "x", "v")) if n.id == "pairs" else n for n in after.plan.nodes)))
        self.assertIsNone(average_probe.prepare(before, bad, before, 10**18, 1000))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_split_aggregate_expanded_scans_match_stored_columns(self):
        before, after = split_distinct_pair(False)
        nodes = after.plan.node_map()
        other = replace(before.tables[0], name="other")
        before = replace(before, tables=(*before.tables, other))
        copied = replace(nodes["scan"], id="copied", columns=(ScanColumn("v", "renamed"),))
        nodes["b"] = Project("b", copied.id, (Projection("value", Expr("column", column="renamed")),), False)
        limited = Limit("copied", "full", Expr("literal", result_type="Uint64", nullable=False, value=1), None, "undefined")
        for read in (copied, replace(copied, table="other"), replace(copied, columns=(ScanColumn("x", "renamed"),)),
                     replace(copied, predicate=Expr("literal", result_type="Bool", nullable=False, value=False)), limited):
            with self.subTest(read=read):
                branch = (replace(copied, id="full"), limited) if read == limited else (read,)
                plan = replace(after.plan, nodes=(*nodes.values(), *branch))
                expanded = replace(after, tables=before.tables, plan=plan)
                result = split_aggregate_observation(ValidatedPlan(before), ValidatedPlan(expanded), 2)
                self.assertEqual(result, "bag" if read == copied else None)
                direct = build_logical_kernel_problem_for_tests(before, expanded, 2, 10000)
                self.assertIsNone(direct.proof_method)
                expected = "VERIFIED_BOUNDED" if read == copied else "COUNTEREXAMPLE"
                self.assertEqual(solve(direct, SOLVER, 2, 10000).status, expected)

    def test_split_aggregate_expanded_scans_check_markers_keys_and_rounding(self):
        before, after = split_distinct_pair(True, average=True)
        nodes = after.plan.node_map()
        nodes["copy"] = replace(nodes["scan"], id="copy")
        a, b = nodes["a"], nodes["b"]
        row = Expr("void", result_type="Void", nullable=False)
        nodes["a"] = replace(a, columns=(*a.columns, Projection("row", row)))
        nodes["b"] = replace(b, input="copy", columns=(*b.columns, Projection("other_row", row)))

        def proof(n):
            expanded = replace(after, plan=replace(after.plan, nodes=tuple(nodes.values())))
            return split_aggregate_observation(ValidatedPlan(before), ValidatedPlan(expanded), n)

        self.assertEqual(proof(2), "bag")
        self.assertIsNone(proof(3))
        nodes["b"] = replace(b, input="copy", columns=(Projection("key", Expr("column", column="x")), b.columns[1]))
        self.assertIsNone(proof(2))

    def test_split_aggregate_checks_shared_group_domain_and_one_source_per_output(self):
        before, after = split_distinct_pair(True)
        nodes = after.plan.node_map()
        second, union = nodes["b"], nodes["union"]
        wrong_key = Projection("key", Expr("column", column="x"))
        for change in (replace(second, columns=(wrong_key, second.columns[1])),
                       replace(union, inputs=union.inputs + union.inputs[:1])):
            with self.subTest(node=change.id):
                altered = replace(after, plan=replace(after.plan, nodes=tuple(
                    change if n.id == change.id else n for n in after.plan.nodes)))
                self.assertIsNone(split_aggregate_observation(ValidatedPlan(before), ValidatedPlan(altered), 2))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_split_aggregate_retains_observed_order_and_limit(self):
        def prefix(s, n):
            sort = Sort("sorted", s.plan.root, (SortOrder("n", False, False),), None, "undefined")
            count = Expr("literal", result_type="Uint64", nullable=False, value=n)
            limit = Limit("limited", sort.id, count, None, "undefined", False)
            return replace(s, plan=replace(s.plan, nodes=(*s.plan.nodes, sort, limit), root=limit.id))

        before, after = split_distinct_pair(True)
        left = prefix(before, 1)
        for n in (1, 2):
            problem = build_transformation_pair_problem(left, prefix(after, n), 2, 10000, observation_snapshot=left)
            if n == 1:
                self.assertEqual((problem.proof_method, problem.observation_kind), ("logical_split_aggregate_congruence", "sequence"))
            else:
                self.assertIsNone(problem.proof_method)
            self.assertEqual(solve(problem, SOLVER, 2, 10000).status, "VERIFIED_BOUNDED" if n == 1 else "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_strict_filter_discards_only_the_padding_it_rejects(self):
        columns = (Column("k", "Int64", True), Column("v", "Int64", True))
        tables = tuple(Table(t, columns, ()) for t in ("a", "b"))
        scans = tuple(Scan(t, t, tuple(ScanColumn(c.name, t + c.name) for c in columns), None, None) for t in ("a", "b"))
        output = ("av", "bv")
        true = Expr("literal", result_type="Bool", nullable=False, value=True)
        a, b = (Expr("column", column=c) for c in output)
        zero = Expr("literal", result_type="Int64", nullable=False, value=0)
        equal = Expr("eq", (a, b))
        positive = Expr("gt", (b, zero))

        def plan(kind, predicate, *, shared=False, scalar=False, through=None):
            join = Join("pairs", "a", "b", kind, (JoinKey("ak", "bk"),), true)
            nodes = [*scans, join]
            calls = ()
            if scalar:
                # The scalar runs on each filter input, even when a strict
                # comparison on that same row cannot be TRUE.
                lookup = Scan("values", "a", (ScanColumn("k", "x"),), None, None)
                nodes.append(lookup)
                calls = (ScalarSubplan("s", lookup.id, SubplanOutput("x", "Int64", True), ("keep",)),)
                predicate = Expr("and", (predicate, Expr("eq", (a, Expr("column", column="s")))))
            if through:
                probe = Scan("probe", "a", (ScanColumn("k", "id"),), None, None)
                keys = () if through == "cross" else (JoinKey("ak", "id"),)
                nodes.extend((probe, Join("product", join.id, probe.id, through, keys, true)))
            nodes.append(Filter("keep", "product" if through else join.id, predicate))
            if shared:
                arms = (UnionInput("keep", output), UnionInput(join.id, output))
                nodes.append(UnionAll("also_unfiltered", arms, output, False))
            return Snapshot(tables, Plan(tuple(nodes), nodes[-1].id, output, calls))

        def check(kind, predicate, expected, **options):
            left, right = plan(kind, predicate, **options), plan("inner", predicate, **options)
            schemas = ValidatedPlan(left).schemas, ValidatedPlan(right).schemas
            proof = proven_observation(left, right, before_evaluation=True, row_bound=10**18,
                                       schemas=schemas, match_scalar_errors=True)
            self.assertEqual(proof, "bag" if expected == "VERIFIED_BOUNDED" else None)
            match = signature_match(left, right, before_evaluation=True, row_bound=10**18,
                                    schemas=schemas, match_scalar_errors=True)
            if expected == "VERIFIED_BOUNDED":
                self.assertEqual(match.observation, proof)
                self.assertEqual(dict(match.check.facts)["strategy"], "reject_outer_join_padding")
            else:
                self.assertIsNone(match)
            problem = build_logical_kernel_problem_for_tests(left, right, 2, 10000)
            self.assertIsNone(problem.proof_method)
            self.assertEqual(solve(problem, SOLVER, 2, 10000).status, expected)

        for kind in ("left", "right", "full"):
            check(kind, equal, "VERIFIED_BOUNDED")
        check("left", Expr("and", (positive, true)), "VERIFIED_BOUNDED")
        check("right", positive, "COUNTEREXAMPLE")
        check("full", positive, "COUNTEREXAMPLE")
        check("left", replace(equal, null_safe=True), "COUNTEREXAMPLE")
        check("left", Expr("or", (positive, true)), "COUNTEREXAMPLE")
        check("left", equal, "COUNTEREXAMPLE", shared=True)
        check("left", positive, "COUNTEREXAMPLE", scalar=True)

        # INNER and CROSS pass the padding through to the strict filter.
        check("left", positive, "VERIFIED_BOUNDED", through="cross")
        check("full", equal, "VERIFIED_BOUNDED", through="inner")
        check("left", Expr("or", (positive, true)), "COUNTEREXAMPLE", through="cross")
        check("left", positive, "COUNTEREXAMPLE", through="cross", shared=True)
        check("left", positive, "COUNTEREXAMPLE", through="cross", scalar=True)
        # A filter on the other branch says nothing about b.
        check("left", Expr("gt", (Expr("column", column="id"), zero)), "COUNTEREXAMPLE", through="inner")

        # A forwarding map separates just one filter from its join. Their
        # original outer-join signatures still agree without the reduction.
        original = plan("left", equal)
        *inputs, keep = original.plan.nodes
        forwarded = Project("aliases", keep.input, (Projection("av", a), Projection("bv", b)), False)
        mapped = replace(original, plan=Plan((*inputs, forwarded, replace(keep, input=forwarded.id)), keep.id, output, ()))
        self.assertEqual(proven_observation(
            original, mapped, before_evaluation=True, row_bound=10**18,
            schemas=(ValidatedPlan(original).schemas, ValidatedPlan(mapped).schemas),
        ), "bag")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_inner_join_eliminates_only_padding_that_cannot_match(self):
        tables = tuple(Table(t, (Column("k", "Int64", True), Column("v", "Int64", True)), ()) for t in "abcd")
        scans = tuple(Scan(t, t, tuple(ScanColumn(c, t + c) for c in "kv"), None, None) for t in "abcd")
        true = Expr("literal", result_type="Bool", nullable=False, value=True)
        output = ("av", "bv")

        def plan(kind, sources, *, safe=False, reverse=False, shared=False, residual=true):
            pairs = Join("pairs", "a", "b", kind, (JoinKey("ak", "bk"),), true)
            crossed = Join("crossed", pairs.id, "d", "cross", (), true)
            keys = tuple(JoinKey(x, "ck", safe) for x in sources)
            consumer = Join("use", crossed.id, "c", "inner", keys, residual)
            if reverse:
                consumer = replace(consumer, left="c", right=crossed.id,
                                   keys=tuple(JoinKey(k.right, k.left, safe) for k in keys))
            nodes = [*scans, pairs, crossed, consumer]
            if shared:
                arms = tuple(UnionInput(n.id, output) for n in (consumer, pairs))
                nodes.append(UnionAll("also_padded", arms, output, False))
            return Snapshot(tables, Plan(tuple(nodes), nodes[-1].id, output, ()))

        def check(kind, sources, equivalent, **options):
            left = plan(kind, sources, **options)
            right = plan("inner", sources, **options)
            with self.subTest(kind=kind, sources=sources, **options):
                match = signature_match(left, right, before_evaluation=True, row_bound=10**18,
                                        schemas=(ValidatedPlan(left).schemas, ValidatedPlan(right).schemas))
                if equivalent:
                    self.assertEqual(dict(match.check.facts)["strategy"], "reject_outer_join_padding")
                else:
                    self.assertIsNone(match)
                # The reference evaluator builds the padded rows and checks
                # actual key comparisons on them, including NULL = NULL.
                problem = build_logical_kernel_problem_for_tests(left, right, 2, 10000)
                self.assertIsNone(problem.proof_method)
                self.assertEqual(solve(problem, SOLVER, 2, 10000).status,
                                 "VERIFIED_BOUNDED" if equivalent else "COUNTEREXAMPLE")

        for kind in ("left", "right", "full"):
            check(kind, ("ak",), kind == "right")
            check(kind, ("bk",), kind == "left", reverse=True)
            check(kind, ("ak", "bk"), True)
            check(kind, ("ak", "bk"), False, safe=True)
        check("left", ("bk",), False, shared=True)
        positive = Expr("gt", (Expr("column", column="bv"),
                               Expr("literal", result_type="Int64", nullable=False, value=0)))
        check("full", ("ak",), True, residual=positive)
        check("full", ("ak",), False, residual=Expr("or", (positive, true)))

    def test_correlated_decimal_avg_requires_exact_proper_subtotals_on_each_invocation(self):
        raw = _correlated_scalar_snapshot("avg")
        raw["schema"]["tables"][1]["columns"][1]["type"] = "Decimal(34,2)"
        group = next(n for n in raw["plan"]["nodes"] if n["op"] == "aggregate")
        group["aggregates"][0]["type"] = "Decimal(34,2)"
        sub, = raw["plan"]["subplans"]
        sub["output"]["type"] = sub["type"] = "Decimal(34,2)"
        plan = ValidatedPlan(parse_snapshot(raw))
        for bound, expected in ((10, "bag"), (11, "bag"), (12, None)):
            proof = proven_observation(plan.snapshot, plan.snapshot, before_evaluation=True,
                                       row_bound=bound, schemas=(plan.schemas, plan.schemas))
            self.assertEqual(proof, expected)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_partial_correlated_projection_keeps_the_rows_demanding_the_value(self):
        base = parse_snapshot(_correlated_scalar_snapshot("sum"))
        nodes = base.plan.node_map()
        del nodes["scalar_aggregate"], nodes["scalar_result"]
        sub, = base.plan.subplans
        sub = replace(sub, root="inner_project", output=SubplanOutput("inner.v", "Int64", True))
        outer = nodes["outer_scan"]
        project = nodes["main_project"]
        zero = Expr("literal", result_type="Int64", nullable=False, value=0)
        predicate = Expr("eq", (Expr("column", column="outer.k"), zero))
        selected = Filter("selected", outer.id, predicate)
        lhs = {**nodes, selected.id: selected, project.id: replace(project, input=selected.id)}
        left = replace(base, plan=replace(base.plan, nodes=tuple(lhs.values()), subplans=(sub,)))
        for guard, expected in ((predicate, "VERIFIED_BOUNDED"), (None, "COUNTEREXAMPLE")):
            rhs = {**nodes, outer.id: replace(outer, predicate=guard)}
            right = replace(left, plan=replace(left.plan, nodes=tuple(rhs.values())))
            schemas = ValidatedPlan(left).schemas, ValidatedPlan(right).schemas
            plain = proven_observation(left, right, before_evaluation=True, row_bound=10**18, schemas=schemas)
            self.assertIsNone(plain)
            proof = proven_observation(left, right, before_evaluation=True, row_bound=10**18, schemas=schemas,
                                       match_scalar_errors=True)
            self.assertEqual(proof, "bag" if expected == "VERIFIED_BOUNDED" else None)
            problem = build_logical_kernel_problem_for_tests(left, right, 2, 5000)
            self.assertIsNone(problem.proof_method)
            self.assertEqual(solve(problem, SOLVER, 2, 5000).status, expected)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_moving_a_correlated_scalar_across_a_filter_requires_per_key_totality(self):
        base = parse_snapshot(_correlated_scalar_snapshot("sum"))
        nodes = base.plan.node_map()
        project = nodes["main_project"]
        zero = Expr("literal", result_type="Int64", nullable=False, value=0)
        keep = Filter("selected", project.id, Expr("eq", (Expr("column", column="outer.k"), zero)))
        sub, = base.plan.subplans

        def compare(snapshot, body, descriptor, status, mutation=None):
            left = replace(snapshot, plan=replace(snapshot.plan, nodes=(*body.values(), keep), root=keep.id, subplans=(descriptor,)))
            pushed = {**body, project.id: replace(project, input=keep.id), keep.id: replace(keep, input=project.input)}
            if mutation is not None:
                pushed[mutation.id] = mutation
            right = replace(left, plan=replace(left.plan, nodes=tuple(pushed.values()), root=project.id))
            proof = proven_observation(left, right, before_evaluation=True, row_bound=10**18,
                                       schemas=(ValidatedPlan(left).schemas, ValidatedPlan(right).schemas))
            self.assertEqual(proof, "bag" if status == "VERIFIED_BOUNDED" else None)
            problem = build_logical_kernel_problem_for_tests(left, right, 2, 5000)
            self.assertIsNone(problem.proof_method)
            self.assertEqual(solve(problem, SOLVER, 2, 5000).status, status)

        compare(base, nodes, sub, "VERIFIED_BOUNDED")
        group = nodes["scalar_aggregate"]
        trait, = group.aggregates
        compare(base, nodes, sub, "COUNTEREXAMPLE", replace(group, aggregates=(replace(trait, input="inner.k"),)))
        # A scalar that returns table rows directly can fail on the second
        # row even if both values are identical. A pushed filter can hide it.
        del nodes["scalar_aggregate"], nodes["scalar_result"]
        lookup = replace(sub, root="inner_project", output=SubplanOutput("inner.v", "Int64", True))
        outer, inner = base.tables
        where = nodes["correlation_filter"]
        for null_safe, nulls_distinct, expected in (
            (False, None, "COUNTEREXAMPLE"), (False, True, "VERIFIED_BOUNDED"),
            (True, True, "COUNTEREXAMPLE"), (True, False, "VERIFIED_BOUNDED"),
        ):
            with self.subTest(null_safe=null_safe, nulls_distinct=nulls_distinct):
                keys = () if nulls_distinct is None else (UniqueKey(("k",), nulls_distinct),)
                tables = outer, replace(inner, unique_keys=keys)
                nodes[where.id] = replace(where, predicate=replace(where.predicate, null_safe=null_safe))
                compare(replace(base, tables=tables), nodes, lookup, expected)

    def test_closed_scalar_errors_follow_their_own_consumer_inside_membership(self):
        source = parse_snapshot(_nested_scalar_in_snapshot())
        nodes = source.plan.node_map()
        main, inner = nodes["main_filter"], nodes["inner_filter"]
        key = Expr("column", column="outer.k")
        selected = Expr("eq", (key, Expr("literal", result_type="Int32", nullable=False, value=0)))

        def form(*changes):
            rebuilt = nodes | {n.id: n for n in changes}
            return replace(source, plan=replace(source.plan, nodes=tuple(rebuilt.values())))

        def check(left, right, matches, *, kernel_equivalent=None):
            schemas = ValidatedPlan(left).schemas, ValidatedPlan(right).schemas
            observed = proven_observation(left, right, before_evaluation=True, row_bound=10**18,
                                          schemas=schemas, match_scalar_errors=True)
            self.assertEqual(observed, "bag" if matches else None)
            if SOLVER:
                raw = build_logical_kernel_problem_for_tests(left, right, 2, 5000)
                self.assertIsNone(raw.proof_method)
                equivalent = matches if kernel_equivalent is None else kernel_equivalent
                self.assertEqual(solve(raw, SOLVER, 2, 5000).status, "VERIFIED_BOUNDED" if equivalent else "COUNTEREXAMPLE")

        before = form(replace(main, predicate=Expr("and", (main.predicate, selected))))
        narrowed = Filter("selected", main.input, selected)
        check(before, form(narrowed, replace(main, input=narrowed.id)), True)

        # Both membership sets are empty. Only the early scalar invocation
        # can fail when its body has two rows and the membership input a row.
        never = Expr("literal", result_type="Bool", nullable=False, value=False)
        early = form(replace(inner, predicate=Expr("and", (never, inner.predicate))))
        empty = Filter("empty", inner.input, never)
        check(early, form(empty, replace(inner, input=empty.id)), False)
        # The eager row kernel agrees on these. A shared-demand certificate
        # must also preserve the native filter's opportunity to short circuit.
        reversed_terms = form(replace(inner, predicate=Expr("and", (inner.predicate, never))))
        check(early, reversed_terms, False, kernel_equivalent=True)
        check(before, form(narrowed, replace(main, input=narrowed.id),
                           replace(inner, predicate=Expr("not", (inner.predicate,)))), False)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_boolean_body_proof_checks_parameters_result_and_consumer(self):
        def raw_solve(a, b, status):
            problem = build_logical_kernel_problem_for_tests(a, b, 1, 10000)
            self.assertIsNone(problem.proof_method)
            self.assertEqual(solve(problem, SOLVER, 1, 10000).status, status)

        for kind in ("exists", "in"):
            a = parse_snapshot(_bound_boolean_snapshot(kind))
            n = a.plan.node_map()
            sub, = a.plan.subplans
            where = n[sub.root]
            dep = Expr("column", column="outer.k")
            parameter = Expr("parameter", parameter="$rbo_verifier_formal_0", result_type="Int64", nullable=True)
            test = Expr("eq", (dep, parameter), null_safe=True)
            combined = replace(where, predicate=Expr("and", (where.predicate, test)))
            left = replace(a, plan=replace(a.plan, nodes=tuple(combined if k.id == where.id else k for k in a.plan.nodes)))
            split = Filter("selected", where.id, test)
            right = replace(a, plan=replace(a.plan, nodes=(*a.plan.nodes, split), subplans=(replace(sub, root=split.id),)))
            checked = ValidatedPlan(left)
            self.assertEqual(correlated_bag_observation(checked, ValidatedPlan(right), 10**18), "bag")
            raw_solve(left, right, "VERIFIED_BOUNDED")

            # Confusing the formal and an external parameter would make this
            # change appear valid. Their values can differ on a real input.
            wrong = replace(split, predicate=Expr("eq", (parameter, parameter), null_safe=True))
            bad = replace(right, plan=replace(right.plan, nodes=(*a.plan.nodes, wrong)))
            self.assertIsNone(correlated_bag_observation(checked, ValidatedPlan(bad), 10**18))
            raw_solve(left, bad, "COUNTEREXAMPLE")

            consumer = n[sub.consumers[0]]
            projected = tuple(replace(p, expression=Expr("not", (p.expression,))) if p.output == "result" else p
                              for p in consumer.columns)
            nodes = tuple(replace(k, columns=projected) if k.id == consumer.id else k for k in right.plan.nodes)
            bad = replace(right, plan=replace(right.plan, nodes=nodes))
            self.assertIsNone(correlated_bag_observation(checked, ValidatedPlan(bad), 10**18))
            raw_solve(left, bad, "COUNTEREXAMPLE")

    def check_bound_filter(self, initial, after, bad, *, valid_rows=2, witness_rows=1):
        # Cross-check the symbolic proof with explicit enumeration on small tables.
        for target, rows, proof, status in ((after, valid_rows, "bag", "VERIFIED_BOUNDED"),
                                            (bad, witness_rows, None, "COUNTEREXAMPLE")):
            result = subquery_observation(initial, target, ValidatedPlan(target).schemas, 10**18)
            self.assertEqual(result, proof)
            problem = build_logical_kernel_problem_for_tests(initial.snapshot, target, rows, 10000)
            self.assertEqual(solve(problem, SOLVER, rows, 10000).status, status)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_bound_membership_checks_each_union_arm(self):
        source = parse_snapshot(_bound_boolean_snapshot("in"))
        outer, project, inner, bind, where = source.plan.nodes
        sub, = source.plan.subplans
        selected = Filter(project.id, project.input, Expr("column", column=sub.binding))
        # An invocation can find a match exclusively in the second arm.
        other = Filter("other", bind.id, Expr("not", (where.predicate,)))
        union = UnionAll("both", tuple(UnionInput(n.id, ("inner.v",)) for n in (where, other)), ("member",), False)
        sub = replace(sub, root=union.id, output=replace(sub.output, column="member"))
        plan = replace(source.plan, nodes=(outer, selected, inner, bind, where, other, union),
                       subplans=(sub,), output=("outer.k",))
        before = replace(source, plan=plan)
        initial = ValidatedPlan(before)
        form, = bound_boolean_filters(initial)
        after = form.snapshot
        changed = tuple(replace(n, predicate=n.predicate.args[0])
                        if isinstance(n, Filter) and n.predicate.kind == "not" else n for n in after.plan.nodes)
        bad = replace(after, plan=replace(after.plan, nodes=changed))
        self.check_bound_filter(initial, after, bad, valid_rows=1)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_bound_exists_preserves_having_per_parameter_tuple(self):
        source = parse_snapshot(_bound_boolean_snapshot("exists"))
        outer, project, inner, bind, where = source.plan.nodes
        sub, = source.plan.subplans
        selected = Filter(project.id, project.input, Expr("column", column=sub.binding))
        count = AggregateTrait("inner.v", "count", "n", "Uint64", False, False, False)
        group = Aggregate("counts", where.id, ("inner.v",), (count,), "undefined", False)
        one = Expr("literal", result_type="Uint64", nullable=False, value=1)
        having = Filter("having", group.id, Expr("gt", (Expr("column", column="n"), one)))
        nodes = (outer, selected, inner, bind, where, group, having)
        plan = replace(source.plan, nodes=nodes, subplans=(replace(sub, root=having.id),), output=("outer.k",))
        before = replace(source, plan=plan)
        initial = ValidatedPlan(before)
        form, = bound_boolean_filters(initial)
        after = form.snapshot
        # A group with one present member must fail COUNT(v) > 1.
        changed = tuple(replace(n, predicate=replace(n.predicate, kind="gte"))
                        if isinstance(n, Filter) and n.predicate == having.predicate else n for n in after.plan.nodes)
        bad = replace(after, plan=replace(after.plan, nodes=changed))
        self.check_bound_filter(initial, after, bad)

        # Ordinary equality allows grouping the inner rows directly. The
        # resulting semijoin loses the NULL group for null-safe correlation.
        ordinary = replace(where, predicate=replace(where.predicate, null_safe=False))
        strict = replace(before, plan=replace(plan, nodes=tuple(ordinary if n == where else n for n in nodes)))
        left = ValidatedPlan(strict)
        _, keyed = bound_boolean_filters(left)
        target = keyed.snapshot
        self.assertEqual(subquery_observation(left, target, keyed.schemas, 10**18), "bag")
        self.assertIsNone(subquery_observation(initial, target, keyed.schemas, 10**18))
        for original, status in ((strict, "VERIFIED_BOUNDED"), (before, "COUNTEREXAMPLE")):
            explicit = build_logical_kernel_problem_for_tests(original, target, 2, 5000)
            self.assertEqual(solve(explicit, SOLVER, 2, 5000).status, status)

        # An alternative that admits other parameter tuples invalidates
        # the direct grouping even when one disjunct supplies the equality.
        either = replace(where, predicate=Expr("or", (ordinary.predicate, where.predicate)))
        mixed = replace(before, plan=replace(plan, nodes=tuple(either if n == where else n for n in nodes)))
        self.assertEqual(len(list(bound_boolean_filters(ValidatedPlan(mixed)))), 1)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_ordered_membership_requires_repeatable_values_at_the_cut(self):
        source = parse_snapshot(_bound_boolean_snapshot("in", limited=True))
        outer, project, inner, bind, where, limit = source.plan.nodes
        sub, = source.plan.subplans
        selected = Filter(project.id, project.input, Expr("column", column=sub.binding))

        def ordered(field, count=1):
            sort = Sort("sorted", where.id, (SortOrder(field, False, False),), None, "undefined")
            top = replace(limit, input=sort.id, count=replace(limit.count, value=count))
            nodes = (outer, selected, inner, bind, where, sort, top)
            return replace(source, plan=replace(source.plan, nodes=nodes, output=("outer.k",)))

        # Ordering by the member itself permits ties. Ordering by the
        # correlation key alone can choose different members on each call.
        tied = ordered("inner.k", 2)
        self.assertFalse(list(bound_boolean_filters(ValidatedPlan(tied))))
        table = replace(tied.tables[1], unique_keys=(UniqueKey(("k",), False),))
        unique = replace(tied, tables=(tied.tables[0], table))
        self.assertTrue(list(bound_boolean_filters(ValidatedPlan(unique))))
        before = ordered("inner.v")
        initial = ValidatedPlan(before)
        form, = bound_boolean_filters(initial)
        after = form.snapshot
        join, = (n for n in after.plan.nodes if isinstance(n, Join) and n.kind == "left_semi")
        parameter, member = join.keys
        self.assertTrue(parameter.equal_nulls)
        self.assertFalse(member.equal_nulls)
        wrong = replace(join, keys=(parameter, replace(member, equal_nulls=True)))
        bad = replace(after, plan=replace(after.plan, nodes=tuple(wrong if n == join else n for n in after.plan.nodes)))
        self.check_bound_filter(initial, after, bad)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_boolean_probe_domain_requires_complete_keys_and_compatible_choices(self):
        def plans(kind, *, limited=False, unique=False, strict=False, null_match=False, decimal_key=False):
            raw = _bound_boolean_snapshot(kind, limited=limited)
            if decimal_key:
                # The body can return a row for a NaN parameter. An ordinary
                # probe cannot reattach it, even when both keys are required.
                for table in raw["schema"]["tables"]:
                    table["columns"][0].update(type="Decimal(10,0)", nullable=False)
                bind = next(n for n in raw["plan"]["nodes"] if n["op"] == "outer_bind")
                bind.update(type="Decimal(10,0)", nullable=False)
            if unique:
                raw["schema"]["tables"][0]["unique_keys"] = [{"columns": ["k"], "nulls_distinct": False}]
            plan = raw["plan"]
            plan["output"] = ["outer.k"]
            plan["nodes"][1] = {"id": "main_project", "op": "filter", "input": "outer_scan",
                                "predicate": {"kind": "column", "column": plan["subplans"][0]["binding"]}}
            left = parse_snapshot(raw)
            nodes = left.plan.node_map()
            sub, = left.plan.subplans
            parameter = Project("p", "outer_scan", (Projection("param", Expr("column", column="outer.k")),), True)
            domain = Aggregate("d", parameter.id, ("param",), (), "undefined", False)
            bind = replace(nodes["outer_bind"], dependency="param", output="outer.k")
            apply = LateralApply("body", domain.id, sub.root, ((bind.id, "param"),))
            keys = (JoinKey("outer.k", "param", not strict),)
            if kind == "in":
                keys += (JoinKey("outer.k", "inner.v", null_match),)
            probe = Join("probe", "outer_scan", apply.id, "left_semi", keys,
                         Expr("literal", result_type="Bool", nullable=False, value=True))
            right = replace(left, plan=Plan(tuple(n for n in left.plan.nodes if n.id not in {"main_project", bind.id})
                                            + (bind, parameter, domain, apply, probe), probe.id, left.plan.output, ()))
            return left, right

        for kind, options, matches in (
            ("exists", {}, True), ("in", {}, True), ("exists", {"strict": True}, False),
            ("exists", {"decimal_key": True, "strict": True}, False),
            ("exists", {"decimal_key": True}, True),
            ("in", {"null_match": True}, False), ("in", {"limited": True, "unique": True}, True),
            ("in", {"limited": True}, False),
        ):
            with self.subTest(kind=kind, options=options):
                left, right = plans(kind, **options)
                proof = correlated_bag_observation(ValidatedPlan(left), ValidatedPlan(right), 10**18)
                self.assertEqual(proof, "bag" if matches else None)
                if options.get("decimal_key"):
                    observation = ResultObservation(left.tables, left.output_schema(), False, {}, None)
                    for explicit in (False, True):
                        problem = build_transformation_pair_problem(
                            left, right, 1, 10000, observation_snapshot=observation, explicit_rows=explicit)
                        result = solve(problem, SOLVER, 1, 10000)
                        self.assertEqual(result.status, "VERIFIED_BOUNDED" if matches else "COUNTEREXAMPLE")
                        if not matches:
                            self.assertEqual(result.witness["Outer"][0]["k"], decimal.NAN)
                            self.assertEqual(result.witness["Inner"][0]["k"], decimal.NAN)
                if options.get("limited"):
                    # Enumerate both result families on the same small database.
                    # Equal outer keys can independently keep zero, one or two
                    # rows before the fold. A shared lookup keeps zero or two.
                    from .test_subplans import _correlated_constants, _enabled_outcomes, _ground
                    from ydb.core.kqp.opt.rbo.verification.rbo_verifier import relation, scalar, smt

                    def counts(snapshot, outer):
                        script = smt.Script()
                        db = relation.Database(snapshot, 2, script)
                        family = relation.Evaluator(snapshot, db, scalar.Encoder(script)).root()
                        values = _correlated_constants(db, outer, ((2, 2), (2, None)))
                        outcomes = _enabled_outcomes(family, values)
                        self.assertTrue(all(not _ground(o.error, env) for o, env in outcomes))
                        return {sum(_ground(row.present, env) for row in o.relation.rows) for o, env in outcomes}

                    unique = options.get("unique", False)
                    outer = (1, 2) if unique else (2, 2)
                    self.assertEqual(counts(left, outer), {0, 1} if unique else {0, 1, 2})
                    self.assertEqual(counts(right, outer), {0, 1} if unique else {0, 2})
                    continue
                raw = build_logical_kernel_problem_for_tests(left, right, 2, 10000)
                self.assertIsNone(raw.proof_method)
                self.assertEqual(solve(raw, SOLVER, 2, 10000).status, "VERIFIED_BOUNDED" if matches else "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_row_local_filter_equivalence_lifts_from_one_row(self):
        table = Table("items", (Column("x", "Int32", True),), ())
        scan = Scan("s", table.name, (ScanColumn("x", "x"),), None, None)
        column = Expr("column", column="x")

        def threshold(op, value):
            return Expr(op, (column, Expr("literal", result_type="Int32", value=value, nullable=False)))

        before = Snapshot((table,), Plan((scan, Filter("f", "s", threshold("gt", 10))), "f", ("x",), ()))
        huge = 10**18
        for value, expected in ((11, "VERIFIED_BOUNDED"), (10, "COUNTEREXAMPLE")):
            after = Snapshot((table,), Plan((replace(scan, predicate=threshold("gte", value)),), "s", ("x",), ()))
            problem = build_transformation_pair_problem(before, after, huge, 3000, observation_snapshot=before)
            self.assertEqual(problem.proof_method, "single_row_bag_smt")
            self.assertEqual(len(problem.witness["items"]), 1)
            result = solve(problem, SOLVER, huge, 3000)
            self.assertEqual(result.status, expected)
            if expected == "COUNTEREXAMPLE":
                self.assertEqual(result.witness["items"], [{"x": 10}])

        # Both plans agree on every singleton. LIMIT 1 distinguishes duplicate
        # qualifying input rows, so the ordinary multi-row obligation is essential.
        limit = Limit("l", "f", Expr("literal", result_type="Uint64", value=1, nullable=False), None, "undefined")
        capped = replace(before, plan=replace(before.plan, nodes=(*before.plan.nodes, limit), root="l"))
        problem = build_transformation_pair_problem(before, capped, 2, 3000, observation_snapshot=before)
        self.assertNotEqual(problem.proof_method, "single_row_bag_smt")
        self.assertEqual(solve(problem, SOLVER, 2, 3000).status, "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_integer_complement_preserves_unknown_and_strictness(self):
        table = Table("items", (Column("x", "Int32", True),), ())
        scan = Scan("s", table.name, (ScanColumn("x", "x"),), None, None)
        args = (Expr("column", column="x"), Expr("literal", result_type="Int64", value=7, nullable=False))

        def selected(test):
            return Snapshot((table,), Plan((Filter("f", "s", test), scan), "f", ("x",), ()))

        for op, inverse, wrong in (("gt", "lte", "lt"), ("gte", "lt", "lte"),
                                   ("lt", "gte", "gt"), ("lte", "gt", "gte")):
            before = selected(Expr("not", (Expr(op, args),)))
            after = selected(Expr(inverse, args))
            self.assert_agrees_with_rows(before, after, "VERIFIED_BOUNDED")
            self.assert_agrees_with_rows(before, selected(Expr(wrong, args)), "COUNTEREXAMPLE")
        # A default of false under NOT admits NULL rows.
        coalesced = Expr("if_present", (Expr("gt", args), Expr("bound", depth=0),
                         Expr("literal", result_type="Bool", value=False, nullable=False)),
                         result_type="Bool", nullable=False)
        self.assert_agrees_with_rows(selected(Expr("not", (coalesced,))), selected(Expr("lte", args)), "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_positive_presence_matches_only_reflexive_filter_equality(self):
        x = Expr("column", column="x")
        exists = Expr("exists", (x,))
        same = Expr("eq", (x, x))

        def selected(predicate, dtype="Int32"):
            table = Table("items", (Column("x", dtype, True),), ())
            scan = Scan("s", table.name, (ScanColumn("x", "x"),), None, None)
            return Snapshot((table,), Plan((scan, Filter("f", "s", predicate)), "f", ("x",), ()))

        def check(before, after, expected):
            proof = proven_observation(before, after, before_evaluation=True, row_bound=10**18,
                                       schemas=(ValidatedPlan(before).schemas, ValidatedPlan(after).schemas),
                                       preserve_scan_order=False)
            self.assertEqual(proof is not None, expected)
            problem = build_logical_kernel_problem_for_tests(before, after, 1, 3000)
            self.assertEqual(solve(problem, SOLVER, 1, 3000).status,
                             "VERIFIED_BOUNDED" if expected else "COUNTEREXAMPLE")

        check(selected(exists), selected(same), True)
        check(selected(Expr("not", (exists,))), selected(Expr("not", (same,))), False)
        check(selected(exists), selected(replace(same, null_safe=True)), False)
        check(selected(exists, "Decimal(8,2)"), selected(same, "Decimal(8,2)"), False)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_self_comparison_needs_required_reflexive_results(self):
        table = Table("items", (Column("x", "Int32", False), Column("y", "Int32", False)), ())
        scan = Scan("s", table.name, (ScanColumn("x", "x"), ScanColumn("y", "y")), None, None)
        after = Snapshot((table,), Plan((scan,), "s", ("x",), ()))
        x, y = Expr("column", column="x"), Expr("column", column="y")

        def check(a, b, expected):
            keep = Filter("f", scan.id, Expr("eq", (a, b)))
            before = replace(after, plan=replace(after.plan, nodes=(scan, keep), root=keep.id))
            schemas = ValidatedPlan(before).schemas, ValidatedPlan(after).schemas
            proof = proven_observation(before, after, before_evaluation=True, row_bound=10**18,
                                       preserve_scan_order=False, schemas=schemas)
            self.assertEqual(proof, "bag" if expected else None)
            raw = build_logical_kernel_problem_for_tests(before, after, 2, 3000)
            if a.kind == "opaque" and not expected:
                # The two applications could agree, even on different arguments.
                assert_abstract_candidate(self, raw)
            else:
                self.assertEqual(solve(raw, SOLVER).status, "VERIFIED_BOUNDED" if expected else "COUNTEREXAMPLE")

        check(x, x, True)
        check(x, y, False)
        for output in ("Uint64", "String"):
            fn = Expr("opaque", (x,), result_type=output, nullable=False, fingerprint="f")
            check(fn, fn, True)
            check(fn, replace(fn, fingerprint="g"), False)
            check(fn, replace(fn, args=(y,)), False)
            optional = replace(fn, nullable=True)
            check(optional, optional, False)

        for dtype, nullable in (("Int32", True), ("Decimal(10,2)", False)):
            # SQL NULL is unknown under equality. Decimal NaN is unequal to itself.
            changed = replace(table, columns=(Column("x", dtype, nullable), table.columns[1]))
            after = replace(after, tables=(changed,))
            check(x, x, False)

    def test_integer_ranges_pushed_to_an_equal_join_column(self):
        def endpoints(kind, cutoff):
            snap = _snapshot(kind)
            left, right, join = snap.plan.nodes
            x, y = (Expr("column", column=c) for c in ("L.k", "R.k"))
            small = Expr("literal", result_type="Int32", nullable=False, value=6)
            wide = replace(small, result_type="Int64")
            original = Filter("selected", join.id, Expr("gte", (small, x)))
            left_filter = Filter("l", left.id, Expr("lte", (x, wide)))
            right_filter = Filter("r", right.id, Expr("lte", (y, replace(wide, value=cutoff))))
            pushed = replace(join, left=left_filter.id, right=right_filter.id)
            return (replace(snap, plan=replace(snap.plan, nodes=(left, right, join, original), root=original.id)),
                    replace(snap, plan=replace(snap.plan, nodes=(left, right, left_filter, right_filter, pushed))))

        for kind, cutoff, expected in (("inner", 6, "bag"), ("inner", 5, None), ("full", 6, None)):
            before, after = endpoints(kind, cutoff)
            schemas = ValidatedPlan(before).schemas, ValidatedPlan(after).schemas
            with self.subTest(kind=kind, cutoff=cutoff):
                self.assertEqual(proven_observation(before, after, before_evaluation=True,
                                                    preserve_scan_order=False, schemas=schemas), expected)

    def test_out_of_domain_integer_comparisons_keep_null_scalar_results(self):
        x = Expr("column", column="k")
        high = Expr("literal", result_type="Uint32", nullable=False, value=32768)
        low = Expr("literal", result_type="Int32", nullable=False, value=-32769)
        for nullable in (False, True):
            table = Table("items", (Column("k", "Int16", nullable),), ())
            scan = Scan("read", table.name, (ScanColumn("k", "k"),), None, None)

            def snapshot(expr):
                p = Project("p", scan.id, (Projection("result", expr),), False)
                return Snapshot((table,), Plan((scan, p), p.id, ("result",), ()))

            for kind, args, value in (("lt", (x, high), True), ("lte", (x, low), False),
                                      ("gt", (x, low), True), ("eq", (high, x), False)):
                a = snapshot(Expr(kind, args))
                b = snapshot(Expr("literal", result_type="Bool", nullable=False, value=value))
                schemas = ValidatedPlan(a).schemas, ValidatedPlan(b).schemas
                with self.subTest(op=kind, nullable=nullable):
                    self.assertEqual(proven_observation(a, b, before_evaluation=True, schemas=schemas,
                                                        preserve_scan_order=False), None if nullable else "bag")

    def test_coefficient_filter_must_hide_every_rounded_group(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import resolve_table_bounds

        table = Table("items", tuple(Column(k, "Int64", True) for k in ("v", "other")), ())
        scan = Scan("read", table.name, tuple(ScanColumn(c.name, c.name) for c in table.columns), None, None)
        variance = AggregateTrait("v", "stddev_samp", "s", "Double", True, False, False, VarianceStateType("Int64", True))
        mean = AggregateTrait("v", "avg", "a", "Double", True, False, False,
                              AverageStateType("Double", "Uint64", True, "integral_double_v1", "Int64", 2))
        group = Aggregate("g", scan.id, (), (variance, mean), "undefined", False)

        def col(name):
            return Expr("column", column=name)

        one = Expr("literal", result_type="Double", nullable=False, value=0x3ff0000000000000)
        ratio = Expr("div", (col("s"), col("a")), result_type="Double", nullable=True)
        keep = Filter("selected", group.id, Expr("gt", (ratio, one)))

        def proof(nodes, interval, bound):
            snapshot = Snapshot((table,), Plan(nodes, nodes[-1].id, ("a",), ()), semantic_mode=BINARY64_SEMANTIC_MODE)
            schema = ValidatedPlan(snapshot).schemas
            limits = resolve_table_bounds(bound, [], (table,), [f"items.v={interval}"])
            return proven_observation(snapshot, snapshot, before_evaluation=True, row_bound=limits,
                                      schemas=(schema, schema), preserve_scan_order=False)

        for n, interval, expected in ((10**18, f"{-2**63}..0", "bag"), (10**18, "-1..1", None),
                                      (10**6, "900..1000", "bag"), (10**12, "500..1000", "bag"),
                                      (2**46, "250..1000", "bag"), (2**46 + 1, "250..1000", None),
                                      (2**40, "201..1000", "bag"), (2**40 + 1, "201..1000", None),
                                      (2**40, "101..505", None), (2**46, f"{2**61}..{2**63-1}", "bag"),
                                      (2**40, f"{2**32}..{5*2**32-1}", "bag"),
                                      (2**40, f"{2**32+1}..{5*(2**32+1)-1}", None),
                                      (2**48, "500..1000", "bag"), (2**48 + 1, "950..1000", None),
                                      (10**18, "512..512", "bag"), (10**18, "512..513", None),
                                      (10**18, f"{2**62 - 256}..{2**62 + 512}", "bag"),
                                      (10**18, f"{2**62 - 257}..{2**62 + 512}", None),
                                      (10**6, "0..1000", None), (2**64, "-8..0", None)):
            with self.subTest(n=n, interval=interval):
                self.assertEqual(proof((scan, group, keep), interval, n), expected)

        # The complete path rejects every group, but the deviation can
        # differ before that filter. A consumer of g alone must recheck it.
        plan = Plan((scan, group, keep), keep.id, ("a",), ())
        side = ValidatedPlan(Snapshot((table,), plan, semantic_mode=BINARY64_SEMANTIC_MODE))
        limits = resolve_table_bounds(10**6, [], (table,), ["items.v=900..1000"])
        self.assertEqual(moment_summary(side, group, limits).unstable, {"s"})
        self.assertIsNone(input_cardinality_bound(side.snapshot, group.id, limits, side.schemas))
        self.assertEqual(input_cardinality_bound(side.snapshot, scan.id, limits, side.schemas), 10**6)

        # A visible branch can observe the rounded aggregate even when
        # every row of the other branch is filtered out.
        union = UnionAll("both", (UnionInput(group.id, ("a",)), UnionInput(keep.id, ("a",))), ("a",), False)
        wrong = replace(group, aggregates=(variance, replace(mean, input="other")))
        for nodes in ((scan, group), (scan, group, keep, union), (scan, wrong, keep),
                      (scan, group, replace(keep, predicate=Expr("gte", (ratio, one))))):
            self.assertIsNone(proof(nodes, "900..1000", 10**6))

        # A repeated Int64 can yield a nonzero rounded deviation. Only the
        # coefficient filter hides it, and both aggregates must use that value.
        fixed = replace(group, keys=("v",))
        full = f"{-2**63}..{2**63-1}"
        self.assertEqual(proof((scan, fixed, keep), full, 2**50), "bag")
        for nodes, n in (((scan, fixed, keep), 2**50 + 1), ((scan, fixed), 2**50),
                         ((scan, replace(wrong, keys=("v",)), keep), 2**50),
                         ((scan, replace(group, keys=("other",)), keep), 2**50)):
            self.assertIsNone(proof(nodes, full, n))

    def test_checked_text_width_uses_only_guards_below_the_payload(self):
        table = Table("names", tuple(Column(k, "Utf8", True) for k in ("first", "last")), ())
        scan = Scan("read", table.name, tuple(ScanColumn(c.name, c.name) for c in table.columns), None, None, storage="column")
        first, last = (Expr("column", column=c.name) for c in table.columns)
        separator = Expr("literal", result_type="Utf8", nullable=False, value=", ")

        def concat(a, b):
            return Expr("text_call", (a, b), fingerprint="Concat", result_type="Utf8", nullable=True)
        payload = concat(concat(last, separator), first)
        uint = Expr("literal", result_type="Uint32", nullable=False, value=2**31 - 1)

        def at_most(field, bound):
            raw = Expr("utf8_bytes", (field,), result_type="String", nullable=True)
            size = Expr("text_call", (raw,), fingerprint="Size", result_type="Uint32", nullable=True)
            return Expr("lte", (size, replace(uint, value=bound)))

        short, full = at_most(first, uint.value - 1), at_most(first, uint.value)
        either = Expr("or", (short, at_most(last, 32)))
        missing = Expr("not", (Expr("exists", (first,)),))
        for predicate, early, storage, safe in (
                (full, True, "column", False), (short, True, "column", True), (short, False, "column", False),
                (either, True, "column", True), (Expr("or", (short, missing)), True, "column", True),
                (Expr("or", (full, missing)), True, "column", False), (full, False, "row", True)):
            read = replace(scan, storage=storage)
            where = Filter("selected", read.id if early else "payload", predicate)
            project = Project("payload", where.id if early else read.id,
                              (Projection("name", payload), Projection("first", first), Projection("last", last)), False)
            nodes = (read, where, project) if early else (read, project, where)
            snap = Snapshot((table,), Plan(nodes, nodes[-1].id, ("name",), ()))
            schemas = ValidatedPlan(snap).schemas
            with self.subTest(predicate=predicate, early=early, storage=storage):
                self.assertEqual(proven_observation(snap, snap, before_evaluation=True, row_bound=10**18,
                                                    schemas=(schemas, schemas)), "bag" if safe else None)

    def test_combined_byte_limits_respect_multiplicity_and_intermediate_widths(self):
        table = Table("names", tuple(Column(k, "Utf8", True) for k in ("x", "y", "z")), ())
        scan = Scan("read", table.name, tuple(ScanColumn(c.name, c.name) for c in table.columns), None, None, storage="column")
        x, y, z = (Expr("column", column=c.name) for c in table.columns)
        limit = (1 << 32) - 1

        def number(n, kind="Uint32"):
            return Expr("literal", result_type=kind, nullable=False, value=n)

        def size(field):
            return Expr("text_call", (field,), result_type="Uint32", nullable=True, fingerprint="Size")

        def add(a, b):
            return Expr("add", (a, b), result_type=a.result_type, nullable=True)

        def wide(value):
            return Expr("widen_integral", (value,), result_type="Uint64", nullable=True)

        def le(value, n):
            return Expr("lte", (value, number(n, value.result_type)))

        def concat(a, b):
            return Expr("text_call", (a, b), result_type="Utf8", nullable=True, fingerprint="Concat")

        def check(gate, expected, *, last=y, early=True, separator="é"):
            sep = Expr("literal", result_type="Utf8", nullable=False, value=separator)
            payload = concat(concat(x, sep), last)
            where = Filter("selected", scan.id if early else "payload", gate)
            columns = (Projection("result", payload), Projection("x", x), Projection("y", y), Projection("z", z))
            project = Project("payload", where.id if early else scan.id, columns, False)
            nodes = (scan, where, project) if early else (scan, project, where)
            snap = Snapshot((table,), Plan(nodes, nodes[-1].id, ("result",), ()))
            schema = ValidatedPlan(snap).schemas
            kind = proven_observation(snap, snap, before_evaluation=True, row_bound=10**18, schemas=(schema, schema))
            self.assertEqual(kind, "bag" if expected else None)

        total = add(size(x), size(y))
        fits = le(total, limit - 2)
        check(fits, True)
        check(fits, False, early=False)
        check(fits, False, separator="é!")
        check(fits, False, last=z)
        check(fits, False, last=x)
        check(le(add(size(x), size(x)), limit - 2), True, last=x)
        check(le(total, limit - 1), False)
        check(Expr("or", (fits, le(size(z), 1))), False)
        check(Expr("or", (fits, le(size(x), 1))), True)
        # Two maximum column values plus two bytes wrap to zero in
        # Uint32. A widening *after* that addition still sees zero.
        wrapped = add(total, number(2))
        check(le(wrapped, limit), False)
        check(le(wide(wrapped), 1), False)
        check(le(add(wide(total), number(2, "Uint64")), limit), True)
        check(le(add(total, number(1)), limit - 1), True)
        check(le(add(total, number(1)), limit), False)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_disequality_follows_only_required_join_equalities(self):
        table = Table("T", (Column("x", "Int64", True), Column("y", "Int64", True)), ())
        scan = Scan("s", "T", (ScanColumn("x", "x"), ScanColumn("y", "y")), None, None)
        x, y = Expr("column", column="x"), Expr("column", column="y")
        seven = Expr("literal", result_type="Int64", nullable=False, value=7)
        same = Expr("eq", (x, y))

        def different(a, b):
            return Expr("not", (Expr("eq", (a, b)),))

        def selected(*terms):
            gate = Filter("f", "s", Expr("and", terms))
            return Snapshot((table,), Plan((scan, gate), gate.id, ("x", "y"), ()))

        initial = selected(same, different(x, seven))
        self.assert_agrees_with_rows(initial, selected(same, different(seven, y)), "VERIFIED_BOUNDED")
        self.assert_agrees_with_rows(initial, selected(same, different(y, replace(seven, value=8))), "COUNTEREXAMPLE")
        alternate = Expr("or", (same, Expr("exists", (x,))))
        self.assert_agrees_with_rows(selected(alternate, different(x, seven)),
                                     selected(alternate, different(y, seven)), "COUNTEREXAMPLE")
        self.assert_agrees_with_rows(selected(different(x, y), different(x, seven)),
                                     selected(different(x, y), different(y, seven)), "COUNTEREXAMPLE")

    def test_variance_needs_one_common_value_and_exact_weighted_means(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import resolve_table_bounds

        table = Table("items", (Column("k", "Int32", False), Column("v", "Int32", True)), ())
        scan = Scan("read", table.name, (ScanColumn("k", "k"), ScanColumn("v", "v")), None, None)
        variance = AggregateTrait("v", "stddev_samp", "s", "Double", True, False, False, VarianceStateType("Int32", True))
        for key, interval, n, expected in (
                ("v", None, 2**22 + 1, "bag"), ("v", None, 2**22 + 2, None),
                ("k", None, 3, None), ("k", "7..8", 3, "bag"),
                ("k", "-1..1", 3, "bag"), ("k", "0..3", 3, None), ("k", "0..2", 4, None),
                ("k", "-7..-7", 2**53 // 7 + 1, "bag"), ("k", "-7..-7", 2**53 // 7 + 2, None),
                ("k", "-1024..-1024", 2**64 - 1, "bag"), ("k", "-1024..-1024", 2**64, None),
                ("k", "1023..1024", 5, None),
                ("k", "0..0", 2**64 - 1, "bag"), ("k", "0..0", 2**64, None)):
            with self.subTest(key=key, interval=interval, n=n):
                group = Aggregate("groups", scan.id, (key,), (variance,), "undefined", False)
                snap = Snapshot((table,), Plan((scan, group), group.id, ("s",), ()), semantic_mode=BINARY64_SEMANTIC_MODE)
                bound = n if interval is None else resolve_table_bounds(n, [], (table,), [f"items.v={interval}"])
                schemas = ValidatedPlan(snap).schemas
                proof = proven_observation(snap, snap, before_evaluation=True, row_bound=bound,
                                           schemas=(schemas, schemas), preserve_scan_order=False)
                self.assertEqual(proof, expected)

        # A large fixed input can round the weighted mean at the third
        # contributor. The fourth can then have a nonzero delta.
        table = replace(table, columns=(table.columns[0], Column("v", "Int64", True)))
        variance = replace(variance, state=VarianceStateType("Int64", True))
        by_value = Aggregate("groups", scan.id, ("v",), (variance,), "undefined", False)
        snap = Snapshot((table,), Plan((scan, by_value), by_value.id, ("s",), ()), semantic_mode=BINARY64_SEMANTIC_MODE)
        schemas = ValidatedPlan(snap).schemas
        for n, expected in ((3, "bag"), (4, None)):
            self.assertEqual(proven_observation(snap, snap, before_evaluation=True, row_bound=n,
                                                schemas=(schemas, schemas), preserve_scan_order=False), expected)

        # With four or five copies the largest odd weight in a proper
        # partial mean is three. One more input unit can change HAVING.
        first = (1 << 53) // 3 + 1
        for n in (4, 5):
            for value, expected in ((first - 2, "bag"), (first - 1, "bag"), (first, None), (-first, None)):
                bound = resolve_table_bounds(n, [], (table,), [f"items.v={value}..{value}"])
                with self.subTest(n=n, value=value):
                    self.assertEqual(proven_observation(snap, snap, before_evaluation=True, row_bound=bound,
                                                        schemas=(schemas, schemas), preserve_scan_order=False), expected)

        # At a power of two the lower and upper midpoints have different
        # distances. Ties on both sides select the even significand.
        center = 1 << 62
        for kind, low, high, expected in (
                ("Int64", center - 256, center + 512, "bag"), ("Int64", center - 257, center + 512, None),
                ("Int64", -center - 512, -center + 256, "bag"), ("Int64", -center - 513, -center + 256, None),
                ("Uint64", 2**64 - 1024, 2**64 - 1, "bag"), ("Uint64", 2**64 - 1025, 2**64 - 1, None)):
            field = Column("v", kind, True)
            source = replace(table, columns=(table.columns[0], field))
            trait = replace(variance, state=VarianceStateType(kind, True))
            group = replace(by_value, keys=("k",), aggregates=(trait,))
            snap = Snapshot((source,), Plan((scan, group), group.id, ("s",), ()), semantic_mode=BINARY64_SEMANTIC_MODE)
            schemas = ValidatedPlan(snap).schemas
            bound = resolve_table_bounds(10**12, [], (source,), [f"items.v={low}..{high}"])
            with self.subTest(kind=kind, low=low, high=high):
                self.assertEqual(proven_observation(snap, snap, before_evaluation=True, row_bound=bound,
                                                    schemas=(schemas, schemas), preserve_scan_order=False), expected)

    def test_group_variance_follows_only_fixed_present_determinants(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import resolve_table_bounds

        variance = AggregateTrait("v", "stddev_samp", "s", "Double", True, False, False, VarianceStateType("Int32", True))
        dependencies = ("items:a,b=hidden", "items:hidden=v")
        for keys, nullable, deps, cap, expected in (
                (("a", "b"), (), dependencies, None, "bag"),
                (("a",), (), dependencies, None, None),
                (("a", "b"), ("b",), dependencies, None, None),
                (("a", "b"), ("hidden",), dependencies, None, None),
                (("a", "b"), (), ("items:a,b=hidden", "items:v=hidden"), None, None),
                (("a", "b"), ("a", "b"), (), 1, "bag"),
                (("a", "b"), ("a", "b"), (), 3, None)):
            with self.subTest(keys=keys, nullable=nullable, dependencies=deps, cap=cap):
                table = Table("items", tuple(Column(c, "Int32", c == "v" or c in nullable)
                                             for c in ("a", "b", "hidden", "v")), ())
                scan = Scan("read", table.name, tuple(ScanColumn(c, c) for c in ("a", "b", "v")), None, None)
                group = Aggregate("groups", scan.id, keys, (variance,), "undefined", False)
                snap = Snapshot((table,), Plan((scan, group), group.id, ("s",), ()), semantic_mode=BINARY64_SEMANTIC_MODE)
                row_caps = [] if cap is None else [f"items:a,b={cap}"]
                bound = resolve_table_bounds(10**6, [], (table,), dependencies=deps, key_row_bounds=row_caps)
                schema = ValidatedPlan(snap).schemas
                self.assertEqual(proven_observation(snap, snap, before_evaluation=True, row_bound=bound,
                                                    schemas=(schema, schema), preserve_scan_order=False), expected)

    def test_join_fanout_preserves_a_fixed_lookup_value_only_on_its_group_key(self):
        source = _snapshot()
        left, right, join = source.plan.nodes
        right = replace(right, columns=(*right.columns, ScanColumn("v", "v")))
        dimension = replace(source.tables[1], columns=(*source.tables[1].columns, Column("v", "Int32", True)))
        variance = AggregateTrait("v", "stddev_samp", "s", "Double", True, False, False, VarianceStateType("Int32", True))
        for unique, kind, expected in ((True, "inner", "bag"), (False, "inner", None), (True, "cross", None)):
            with self.subTest(unique=unique, kind=kind):
                matched = replace(join, kind=kind, keys=join.keys if kind == "inner" else ())
                group = Aggregate("groups", matched.id, ("L.k",), (variance,), "undefined", False)
                table = dimension if unique else replace(dimension, unique_keys=())
                snap = Snapshot((source.tables[0], table), Plan((left, right, matched, group), group.id, ("s",), ()),
                                semantic_mode=BINARY64_SEMANTIC_MODE)
                schema = ValidatedPlan(snap).schemas
                self.assertEqual(proven_observation(snap, snap, before_evaluation=True, row_bound=1000,
                                                    schemas=(schema, schema), preserve_scan_order=False), expected)

    def test_three_row_variance_on_a_filtered_power_of_two_grid(self):
        table = Table("items", (Column("v", "Int64", True),), ())
        scan = Scan("read", table.name, (ScanColumn("v", "v"),), None, None)
        value = Expr("column", column="v")
        variance = AggregateTrait("v", "stddev_samp", "s", "Double", True, False, False, VarianceStateType("Int64", True))
        step = 1 << 40
        edge = 1 << 52
        for choices, count, expected in (
                ((-step, 0, step), 3, "bag"), ((-step, 0, step), 4, None), ((0, step, 3 * step), 3, None),
                ((edge - 2, edge - 1, edge), 3, "bag"), ((edge, edge + 1, edge + 2), 3, None)):
            predicate = Expr("or", tuple(Expr("eq", (value, Expr("literal", result_type="Int64", nullable=False, value=n)))
                                         for n in choices))
            selected = Filter("selected", scan.id, predicate)
            group = Aggregate("g", selected.id, (), (variance,), "undefined", False)
            snap = Snapshot((table,), Plan((scan, selected, group), group.id, ("s",), ()), semantic_mode=BINARY64_SEMANTIC_MODE)
            schemas = ValidatedPlan(snap).schemas
            with self.subTest(choices=choices, count=count):
                self.assertEqual(proven_observation(snap, snap, before_evaluation=True, row_bound=count,
                                                    schemas=(schemas, schemas), preserve_scan_order=False), expected)

    def test_per_group_contributors_respect_nullable_composite_key_semantics(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import resolve_table_bounds

        scan = Scan("read", "T", tuple(ScanColumn(k, k) for k in ("key", "v")), None, None)
        variance = AggregateTrait("v", "stddev_samp", "s", "Double", False, False, False, VarianceStateType("Int64", False))
        group = Aggregate("g", scan.id, ("key",), (variance,), "undefined", False)
        columns = (Column("key", "Int64", True), Column("slot", "Int32", False), Column("v", "Int64", False))
        for nulls_distinct, cap, slots, expected in (
                (False, None, 2, "bag"), (True, None, 2, None),
                (True, 1, 2, "bag"), (False, None, 3, None),
                (True, 2, 1, "bag"), (True, 2, 2, None)):
            table = Table("T", columns, (UniqueKey(("key", "slot"), nulls_distinct),))
            snapshot = Snapshot((table,), Plan((scan, group), group.id, ("s",), ()), semantic_mode=BINARY64_SEMANTIC_MODE)
            bound = resolve_table_bounds(10**12, [], (table,), integer_ranges=[f"T.slot=1..{slots}"],
                                         key_row_bounds=[f"T:key,slot={cap}"] if cap else [])
            schemas = ValidatedPlan(snapshot).schemas
            with self.subTest(nulls_distinct=nulls_distinct, cap=cap, slots=slots):
                self.assertEqual(proven_observation(snapshot, snapshot, before_evaluation=True, row_bound=bound,
                                                    schemas=(schemas, schemas), preserve_scan_order=False), expected)

    def test_count_only_scan_can_swap_sides_but_must_keep_its_filter(self):
        table = Table("items", (Column("k", "Int32", True),), ())
        keys = Scan("read", table.name, (ScanColumn("k", "k"),), None, None)
        group = Aggregate("groups", keys.id, ("k",), (), "undefined", False)
        rows = Scan("rows", table.name, (), None, None)
        unit = Project("unit", rows.id, (Projection("v", Expr("void")),), False)
        trait = AggregateTrait("v", "count", "n", "Uint64", False, False, False)
        count = Aggregate("count", unit.id, (), (trait,), "undefined", False)
        truth = Expr("literal", result_type="Bool", nullable=False, value=True)
        product = Join("pairs", group.id, count.id, "cross", (), truth)

        def query(nodes):
            return Snapshot((table,), Plan(nodes, product.id, ("k", "n"), ()), unordered_result=True)

        before = query((keys, group, rows, unit, count, product))
        swapped = replace(product, left=count.id, right=group.id)
        for keep in (True, False):
            source = (rows,) if keep else (rows, Filter("none", rows.id, replace(truth, value=False)))
            after = query((*source, replace(unit, input=source[-1].id), count, keys, group, swapped))
            schemas = tuple(ValidatedPlan(s).schemas for s in (before, after))
            result = proven_observation(before, after, before_evaluation=True, row_bound=10**18, schemas=schemas)
            self.assertEqual(result, "bag" if keep else None)
            if SOLVER:
                explicit = build_logical_kernel_problem_for_tests(before, after, 2, 10000)
                self.assertEqual(solve(explicit, SOLVER, 2, 10000).status,
                                 "VERIFIED_BOUNDED" if keep else "COUNTEREXAMPLE")

    def test_self_join_observes_distinct_variance_groups(self):
        table = Table("items", (Column("k", "Int32", False), Column("v", "Int64", True)), ())
        scan = Scan("read", table.name, (ScanColumn("k", "k"), ScanColumn("v", "v")), None, None)
        variance = AggregateTrait("v", "stddev_samp", "s", "Double", True, False, False, VarianceStateType("Int64", True))
        group = Aggregate("groups", scan.id, ("k",), (variance,), "undefined", False)

        def col(name):
            return Expr("column", column=name)

        one = Expr("literal", result_type="Int32", nullable=False, value=1)
        zero = Expr("literal", result_type="Double", nullable=False, value=0)
        truth = Expr("literal", result_type="Bool", nullable=False, value=True)
        for key, left_guard, right_guard, join_kind, bound, expected in (
            (2, None, None, "cross", 3, "bag"), (2, None, None, "cross", 4, None),
            (2, "positive", "positive", "cross", 4, "bag"), (2, "positive", "positive", "cross", 5, None),
            (1, "positive", "positive", "cross", 3, None), (2, "positive", None, "cross", 4, None),
            (2, "positive", "positive", "left", 3, None),
            (2, "alternative", "positive", "cross", 4, None), (2, "nan", "positive", "cross", 4, None),
            (2, "conditional", "positive", "cross", 4, None),
        ):
            nodes = [scan, group]
            for side, wanted, guard in (("l", 1, left_guard), ("r", key, right_guard)):
                binding = Project(side, group.id, tuple(Projection(side + k, col(k)) for k in ("k", "s")), True)
                predicate = Expr("eq", (col(side + "k"), replace(one, value=wanted)))
                s = col(side + "s")
                if guard:
                    check = Expr("gt", (s, zero))
                    if guard == "alternative":
                        check = Expr("or", (check, predicate))
                    elif guard == "nan":
                        check = Expr("is_nan_double", (s,), result_type="Bool", nullable=True)
                    elif guard == "conditional":
                        one_double = replace(zero, value=0x3ff0000000000000)
                        check = Expr("gt", (Expr("if", (predicate, one_double, s), result_type="Double", nullable=True), zero))
                    predicate = Expr("and", (predicate, check))
                nodes.extend((binding, Filter(side + "f", side, predicate)))
            join = Join("pairs", "lf", "rf", join_kind, (), truth)
            snap = Snapshot((table,), Plan((*nodes, join), join.id, ("ls", "rs"), ()), semantic_mode=BINARY64_SEMANTIC_MODE)
            schema = ValidatedPlan(snap).schemas
            with self.subTest(key=key, checks=(left_guard, right_guard), join=join_kind, bound=bound):
                self.assertEqual(proven_observation(snap, snap, before_evaluation=True, row_bound=bound,
                                                    preserve_scan_order=False, schemas=(schema, schema)), expected)
                self.assertIsNone(input_cardinality_bound(snap, group.id, bound, schema))
                if join_kind == "cross":
                    filters = [n for n in nodes if isinstance(n, Filter)]
                    post = Filter("selected_pairs", join.id, Expr("and", tuple(f.predicate for f in filters)))
                    base = tuple(n for n in nodes if not isinstance(n, Filter))
                    plan = replace(snap.plan, nodes=(*base, replace(join, left="l", right="r"), post), root=post.id)
                    above = replace(snap, plan=plan)
                    schema = ValidatedPlan(above).schemas
                    self.assertEqual(proven_observation(above, above, before_evaluation=True, row_bound=bound,
                                                        preserve_scan_order=False, schemas=(schema, schema)), expected)

    def test_companion_must_share_the_capped_grouping_fields(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import resolve_table_bounds

        table = Table("items", (Column("bucket", "Int32", False), Column("month", "Int32", False),
                                Column("v", "Int64", True)), ())
        scan = Scan("read", table.name, tuple(ScanColumn(c.name, c.name) for c in table.columns), None, None)
        variance = AggregateTrait("v", "stddev_samp", "s", "Double", True, False, False, VarianceStateType("Int64", True))
        group = Aggregate("groups", scan.id, ("bucket", "month"), (variance,), "undefined", False)
        nodes = [scan, group]
        zero = Expr("literal", result_type="Double", nullable=False, value=0)
        truth = Expr("literal", result_type="Bool", nullable=False, value=True)

        def col(name):
            return Expr("column", column=name)

        for side, month in (("l", 1), ("r", 2)):
            binding = Project(side, group.id, tuple(Projection(side + k, col(k)) for k in ("bucket", "month", "s")), False)
            literal = Expr("literal", result_type="Int32", nullable=False, value=month)
            predicate = Expr("and", (Expr("eq", (col(side + "month"), literal)), Expr("gt", (col(side + "s"), zero))))
            nodes.extend((binding, Filter(side + "f", side, predicate)))
        bound = resolve_table_bounds(10**12, [], (table,), key_row_bounds=["items:bucket=4"])
        for right_key, expected in (("rbucket", "bag"), ("rmonth", None), (None, None)):
            keys = (JoinKey("lbucket", right_key),) if right_key else ()
            join = Join("pairs", "lf", "rf", "inner" if keys else "cross", keys, truth)
            snap = Snapshot((table,), Plan((*nodes, join), join.id, ("ls", "rs"), ()), semantic_mode=BINARY64_SEMANTIC_MODE)
            schemas = ValidatedPlan(snap).schemas
            with self.subTest(right_key=right_key):
                self.assertEqual(proven_observation(snap, snap, before_evaluation=True, row_bound=bound,
                                                    preserve_scan_order=False, schemas=(schemas, schemas)), expected)

    def test_deviation_search_leaves_room_for_the_other_group(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier import average_limits

        fact = Table("items", (Column("k", "Int32", False), Column("day", "Int32", False),
                               Column("v", "Int64", True)), ())
        days = Table("days", (Column("id", "Int32", False), Column("month", "Int32", False)),
                     (UniqueKey(("id",), False),))
        tables = (fact, days)
        scans = [Scan(t.name, t.name, tuple(ScanColumn(c.name, c.name) for c in t.columns), None, None) for t in tables]
        truth = Expr("literal", result_type="Bool", nullable=False, value=True)
        zero = Expr("literal", result_type="Double", nullable=False, value=0)
        lookup = Join("lookup", "items", "days", "inner", (JoinKey("day", "id"),), truth)
        deviation = AggregateTrait("v", "stddev_samp", "s", "Double", True, False, False, VarianceStateType("Int64", True))
        group = Aggregate("groups", lookup.id, ("k", "month"), (deviation,), "undefined", False)

        def col(name):
            return Expr("column", column=name)

        # Two months with a positive deviation require four rows. With no
        # singleton check the partner needs one row. Without the key equality
        # its rows need not count toward the same cap.
        for positive, same_key, expected in ((True, True, 4), (False, True, 3), (True, False, 2)):
            nodes = [*scans, lookup, group]
            for side, month in (("l", 1), ("r", 2)):
                names = tuple(Projection(side + k, col(k)) for k in ("k", "month", "s"))
                literal = Expr("literal", result_type="Int32", nullable=False, value=month)
                predicate = Expr("eq", (col(side + "month"), literal))
                if positive:
                    predicate = Expr("and", (predicate, Expr("gt", (col(side + "s"), zero))))
                nodes.extend((Project(side, group.id, names, False), Filter(side + "f", side, predicate)))
            keys = (JoinKey("lk", "rk"),) if same_key else ()
            join = Join("pairs", "lf", "rf", "inner" if keys else "cross", keys, truth)
            plan = Plan((*nodes, join), join.id, ("ls", "rs"), ())
            snap = Snapshot(tables, plan, semantic_mode=BINARY64_SEMANTIC_MODE)
            schemas = ValidatedPlan(snap).schemas

            def prove(candidate):
                if proven_observation(snap, snap, before_evaluation=True, row_bound=candidate,
                                      preserve_scan_order=False, schemas=(schemas, schemas)) == "bag":
                    return candidate

            with self.subTest(positive=positive, same_key=same_key):
                proof = average_limits.first_proof((snap,), TableRowBounds(10**12, {}), prove)
                cap, = proof["key_rows"].key_row_bounds
                self.assertEqual((cap.table, cap.columns, cap.maximum), ("items", ("k",), expected))

    def test_self_join_group_predicates_must_precede_selection(self):
        table = Table("items", (Column("k", "Int32", True),), ())
        scan = Scan("read", table.name, (ScanColumn("k", "k"),), None, None)
        group = Aggregate("groups", scan.id, ("k",), (), "undefined", False)
        aliases = tuple(Project(name, group.id, (Projection(name, Expr("column", column="k")),), False)
                        for name in ("left_key", "right_key"))
        terms = tuple(Expr("eq", (Expr("column", column=n.id),
                                  Expr("literal", result_type="Int32", nullable=False, value=i)))
                      for i, n in enumerate(aliases))
        predicate = Expr("and", terms)
        join = Join("pairs", aliases[0].id, aliases[1].id, "cross", (),
                    Expr("literal", result_type="Bool", nullable=False, value=True))
        take = Expr("literal", result_type="Uint64", nullable=False, value=1)
        for filter_first in (True, False):
            only = Limit("take", "match" if filter_first else join.id, take, None, "undefined")
            match = Filter("match", join.id if filter_first else only.id, predicate)
            tail = (match, only) if filter_first else (only, match)
            plan = Plan((scan, group, *aliases, join, *tail), tail[-1].id, ("left_key",), ())
            schemas = ValidatedPlan(Snapshot((table,), plan)).schemas
            with self.subTest(filter_first=filter_first):
                self.assertEqual(companion_group_rows(plan, plan.node_map(), group, schemas),
                                 (1, frozenset()) if filter_first else None)

    def test_filtered_integer_average_respects_the_magnitude_of_every_contributor(self):
        table = Table("items", tuple(Column(k, "Int64", True) for k in ("v", "other")), ())
        scan = Scan("read", table.name, tuple(ScanColumn(k, k) for k in ("v", "other")), None, None)
        val, other = (Expr("column", column=c.name) for c in table.columns)
        limit = Expr("literal", result_type="Int64", nullable=False, value=100)
        floor = replace(limit, value=-100)
        low = Expr("lte", (floor, val))
        high = Expr("lte", (val, limit))
        between = Expr("and", (low, high))
        choice = Expr("or", (Expr("eq", (val, limit)), Expr("eq", (val, floor))))
        state = AverageStateType("Double", "Uint64", True, "integral_double_v1", "Int64", 2)
        trait = AggregateTrait("v", "avg", "mean", "Double", True, False, False, state)
        maximum = (1 << 53) // 100 + 1
        multiples = (1 << 53) // 25 + 1
        for predicate, bound, expected in (
            (between, maximum, "bag"), (between, maximum + 1, None), (choice, multiples, "bag"),
            (choice, multiples + 1, None), (high, 1000, None), (low, 1000, None),
            (Expr("or", (choice, Expr("eq", (val, replace(limit, value=99))))), multiples, None),
            (Expr("or", (between, Expr("eq", (other, limit)))), 1000, None),
            (Expr("not", (between,)), 1000, None),
        ):
            selected = Filter("selected", scan.id, predicate)
            group = Aggregate("mean", selected.id, (), (trait,), "undefined", False)
            snap = Snapshot((table,), Plan((scan, selected, group), group.id, ("mean",), ()))
            schema = ValidatedPlan(snap).schemas
            with self.subTest(predicate=predicate, bound=bound):
                self.assertEqual(proven_observation(snap, snap, before_evaluation=True, row_bound=bound,
                                                    preserve_scan_order=False, schemas=(schema, schema)), expected)

    def test_composite_unique_lookup_needs_every_key_and_excludes_repeated_nulls(self):
        table = Table("items", tuple(Column(k, "Int32", True) for k in ("a", "b")),
                      (UniqueKey(("a", "b"), True),))
        scan = Scan("read", table.name, (ScanColumn("a", "a"), ScanColumn("b", "b")), None, None)
        a, b = (Expr("column", column=k) for k in ("a", "b"))
        one = Expr("literal", result_type="Int32", nullable=False, value=1)
        two = replace(one, value=2)
        fixed = Expr("eq", (a, one))
        for conditions, expected in (
            ((fixed,), 100),
            ((fixed, Expr("eq", (b, one))), 1),
            ((fixed, Expr("lte", (one, b)), Expr("lt", (b, two))), 1),
            ((fixed, Expr("lte", (b, two)), Expr("lte", (one, b))), 2),
            ((fixed, Expr("lt", (b, one)), Expr("gt", (b, one))), 0),
            ((fixed, Expr("not", (Expr("exists", (b,)),))), 100),
        ):
            condition = Expr("and", conditions) if len(conditions) > 1 else conditions[0]
            selected = Filter("selected", scan.id, condition)
            snap = Snapshot((table,), Plan((scan, selected), selected.id, ("a",), ()))
            with self.subTest(conditions=conditions):
                self.assertEqual(input_cardinality_bound(snap, selected.id, 100, ValidatedPlan(snap).schemas), expected)

    def test_group_count_includes_optional_values_in_declared_integer_ranges(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import resolve_table_bounds

        table = Table("items", (Column("a", "Int16", True), Column("b", "Int16", False)), ())
        scan = Scan("read", table.name, (ScanColumn("a", "a"), ScanColumn("b", "b")), None, None)
        bound = resolve_table_bounds(10**12, [], (table,), integer_ranges=["items.a=3..4", "items.b=11..13"])
        for keys, expected in ((("a",), 3), (("b",), 3), (("a", "b"), 9)):
            group = Aggregate("groups", scan.id, keys, (), "undefined", False)
            snap = Snapshot((table,), Plan((scan, group), group.id, keys, ()))
            with self.subTest(keys=keys):
                self.assertEqual(input_cardinality_bound(snap, group.id, bound, ValidatedPlan(snap).schemas), expected)

    def test_group_cardinality_from_required_finite_membership(self):
        table = Table("items", tuple(Column(k, "String", True) for k in ("x", "y")), ())
        scan = Scan("items", table.name, tuple(ScanColumn(k, k) for k in ("x", "y")), None, None)

        def choices(key):
            return Expr("in", (Expr("column", column=key), *(
                Expr("literal", result_type="String", nullable=False, value=v) for v in ("a", "a", "b"))))

        a, b = choices("x"), choices("y")
        for predicate, keys, expected in (
            (a, ("x",), 2), (a, ("x", "y"), 100),
            (Expr("and", (a, b)), ("x", "y"), 4),
            (Expr("not", (a,)), ("x",), 100), (Expr("or", (a, b)), ("x",), 100),
        ):
            filtered = Filter("selected", scan.id, predicate)
            group = Aggregate("groups", filtered.id, keys, (), "undefined", False)
            snap = Snapshot((table,), Plan((scan, filtered, group), group.id, keys, ()))
            with self.subTest(predicate=predicate.kind, keys=keys):
                self.assertEqual(input_cardinality_bound(snap, group.id, 100, ValidatedPlan(snap).schemas), expected)

    def test_dependency_across_grouping_requires_present_determinants(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import resolve_table_bounds

        for nullable, filter_null, extra, expected in (
                (False, False, False, 1), (True, False, False, 100),
                (True, True, False, 1), (True, True, True, 100)):
            with self.subTest(nullable=nullable, filter_null=filter_null, extra=extra):
                table = Table("t", tuple(Column(k, "Int64", nullable) for k in ("a", "b", "v", "z")), ())
                scan = Scan("read", "t", tuple(ScanColumn(c.name, c.name) for c in table.columns), None, None)
                keys = ("a", "b", "v", "z") if extra else ("a", "b", "v")
                group = Aggregate("groups", scan.id, keys, (), "undefined", False)
                nodes = [scan, group]
                if filter_null:
                    a, b = (Expr("column", column=c) for c in keys[:2])
                    nodes.append(Filter("present", group.id, Expr("eq", (a, b))))
                copy = Project("aliases", nodes[-1].id, tuple(
                    Projection(k + "1", Expr("column", column=k)) for k in keys), False)
                snap = Snapshot((table,), Plan((*nodes, copy), copy.id, ("v1",), ()))
                bound = resolve_table_bounds(100, [], (table,), dependencies=["t:a,b=v"])
                maximum = input_cardinality_bound(snap, copy.id, bound, ValidatedPlan(snap).schemas,
                                                  group_columns=("a1", "b1"))
                self.assertEqual(maximum, expected)

    def test_dependency_bounds_distinct_images_and_separately_bounds_rows(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import resolve_table_bounds

        columns = tuple(Column(k, "Int32", True) for k in ("a", "b", "v", "id"))
        scan = Scan("read", "t", tuple(ScanColumn(k, k) for k in ("a", "b", "v")), None, None)
        a, b, v = (Expr("column", column=k) for k in ("a", "b", "v"))
        one = Expr("literal", result_type="Int32", nullable=False, value=1)
        eq_a, eq_b = (Expr("eq", (c, one)) for c in (a, b))
        missing = Expr("not", (Expr("exists", (b,)),))
        for rhs, nulls_distinct, cond, expected_rows, expected_groups in (
                ("v", False, eq_b, 100, 1), ("v", False, missing, 100, 100),
                ("id", False, eq_b, 1, 1), ("id", True, eq_b, 100, 100),
                ("id", False, missing, 100, 100), ("v", False, Expr("eq", (v, one)), 100, 1)):
            table = Table("t", columns, (UniqueKey(("id",), nulls_distinct),))
            filt = Filter("selected", scan.id, Expr("and", (eq_a, cond)))
            expr = Expr("sub", (one, v), result_type="Int32", nullable=True)
            project = Project("image", filt.id, (Projection("i", expr),), False)
            group = Aggregate("groups", project.id, ("i",), (), "undefined", False)
            snap = Snapshot((table,), Plan((scan, filt, project, group), group.id, ("i",), ()))
            bound = resolve_table_bounds(100, [], (table,), dependencies=[f"t:a,b={rhs}"])
            schemas = ValidatedPlan(snap).schemas
            with self.subTest(rhs=rhs, key=nulls_distinct, predicate=cond):
                self.assertEqual(input_cardinality_bound(snap, filt.id, bound, schemas), expected_rows)
                self.assertEqual(input_cardinality_bound(snap, group.id, bound, schemas), expected_groups)

    def test_grouped_lookup_keeps_source_key_only_for_fields_of_one_occurrence(self):
        table = Table("items", (Column("id", "Int32", True), Column("v", "Int32", True)),
                      (UniqueKey(("id",), True),))
        truth = Expr("literal", result_type="Bool", nullable=False, value=True)
        first = Scan("first", table.name, (ScanColumn("id", "id"), ScanColumn("v", "a")), None, None)
        second = Scan("second", table.name, (ScanColumn("v", "b"),), None, None)
        probe = Scan("probe", table.name, (ScanColumn("v", "p"),), None, None)
        cross = Join("pairs", first.id, second.id, "cross", (), truth)
        for field in ("a", "b"):
            for aliases in (False, True):
                keys = ("id", field)
                traits = tuple(AggregateTrait(k, "distinct", k + "_out", "Int32", True, False, False)
                               for k in keys) if aliases else ()
                group = Aggregate("groups", cross.id, keys, traits, "undefined", aliases)
                joined = Join("matches", probe.id, group.id, "inner",
                              (JoinKey("p", "id_out" if aliases else "id"),), truth)
                snap = Snapshot((table,), Plan((first, second, probe, cross, group, joined), joined.id, ("p",), ()))
                rows = input_cardinality_bound(snap, joined.id, 100, ValidatedPlan(snap).schemas)
                with self.subTest(field=field, aliases=aliases):
                    if field == "a":
                        self.assertEqual(rows, 100)
                    else:
                        self.assertGreater(rows, 100)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_group_key_average_four_members_and_first_rounding_difference(self):
        # Integral conversion gives a normal finite binary64 or zero. Scaling a
        # normal significand by a power of two and changing its sign commute
        # with these additions throughout the range of four Int64/Uint64 inputs.
        query = """
(set-logic QF_FPBV)
(declare-const fraction (_ BitVec 52))
(define-fun x () (_ FloatingPoint 11 53) (fp #b0 (_ bv1075 11) fraction))
(define-fun twice () (_ FloatingPoint 11 53) (fp.add RNE x x))
(define-fun three () (_ FloatingPoint 11 53) (fp.add RNE twice x))
(assert (not (fp.eq (fp.add RNE twice twice) (fp.add RNE three x))))
(check-sat)
"""
        actual = subprocess.run([SOLVER, "-in"], input=query, text=True, capture_output=True, check=True, timeout=15)
        self.assertEqual(actual.stdout.strip(), "unsat")
        x = float(2**52 + 1)
        self.assertNotEqual(((2*x + x) + 2*x) / 5, (4*x + x) / 5)

        table = Table("items", tuple(Column(k, "Int64", True) for k in ("x", "y")), ())
        scan = Scan("items", table.name, tuple(ScanColumn(k, k) for k in ("x", "y")), None, None)
        state = AverageStateType("Double", "Uint64", True, "integral_double_v1", "Int64", 2)
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import resolve_table_bounds

        limit = (1 << 54) // 5 + 2
        cases = (("x", 4, None, "bag"), ("x", 5, None, None), ("y", 3, None, None),
                 ("x", 5, limit, "bag"), ("x", 5, limit + 1, None), ("y", 5, limit, None))
        for column, n, maximum, expected in cases:
            trait = AggregateTrait(column, "avg", "mean", "Double", True, False, False, state)
            group = Aggregate("g", scan.id, ("x",), (trait,), "undefined", False)
            snap = Snapshot((table,), Plan((scan, group), group.id, ("mean",), ()))
            schema = ValidatedPlan(snap).schemas
            bound = n if maximum is None else resolve_table_bounds(
                n, [], (table,), [f"items.{column}={-maximum}..{maximum}"])
            with self.subTest(column=column, rows=n, maximum=maximum):
                self.assertEqual(proven_observation(snap, snap, before_evaluation=True, preserve_scan_order=False,
                                                    schemas=(schema, schema), row_bound=bound), expected)
        x = float(limit + 1)
        self.assertEqual((4*x + x) / 5, x)
        self.assertEqual(((2*x + x) + 2*x) / 5, x - 0.5)

    def test_lookup_result_can_determine_another_lookup(self):
        base = _snapshot("left")
        dim = Scan("D", "D", (ScanColumn("k", "D.k"),), None, None)
        second = Join("second", base.plan.root, dim.id, "inner", (JoinKey("R.k", "D.k"),),
                      Expr("literal", result_type="Bool", nullable=False, value=True))
        plan = Plan((*base.plan.nodes, dim, second), second.id, ("L.k",), ())
        for keys, expected in (((UniqueKey(("k",), True),), 100), ((), 10000)):
            table = Table("D", (Column("k", "Int64", True),), keys)
            snap = Snapshot((*base.tables, table), plan)
            self.assertEqual(input_cardinality_bound(snap, second.id, 100, ValidatedPlan(snap).schemas), expected)

    def test_optional_scalar_preserves_the_outer_unique_join_bound(self):
        outer = _snapshot()
        table = Table("S", (Column("k", "Int64", False),), (UniqueKey(("k",), False),))
        scan = Scan("s", table.name, (ScanColumn("k", "s.k"),), None, None)
        predicate = Expr("eq", (Expr("column", column="s.k"), Expr("literal", result_type="Int64", nullable=False, value=7)))
        one = Filter("selected", scan.id, predicate)
        projected = Project("result", outer.plan.root, (Projection("v", Expr("column", column="$scalar")),), False)
        sub = ScalarSubplan("$scalar", one.id, SubplanOutput("s.k", "Int64", False), (projected.id,))
        plan = Plan((*outer.plan.nodes, scan, one, projected), projected.id, ("v",), (sub,))
        for source, expected in ((table, 100), (replace(table, unique_keys=()), None)):
            snap = Snapshot((*outer.tables, source), plan)
            self.assertEqual(input_cardinality_bound(snap, projected.id, 100, ValidatedPlan(snap).schemas), expected)

    def test_shared_input_budget_counts_explicit_ports_and_bounds_nested_duplication(self):
        base = _snapshot(unique=False)
        scan = base.plan.nodes[0]
        output = (scan.columns[0].output,)
        true = Expr("literal", result_type="Bool", nullable=False, value=True)
        nodes = [scan]
        for i in range(6):
            nodes.append(Filter(f"keep{i}", nodes[-1].id, true))
        arm = UnionInput(nodes[-1].id, output)

        def copies(n):
            union = UnionAll("result", (arm,) * n, output, False)
            return replace(base, plan=Plan((*nodes, union), union.id, output, ()))

        # Twenty explicit uses of a seven-node input require 141 visits.
        many = copies(20)
        self.assertEqual(proven_observation(many, many, before_evaluation=True), "bag")
        self.assertIsNone(proven_observation(many, copies(19), before_evaluation=True))
        nested = [scan]
        for i in range(12):
            branch = UnionInput(nested[-1].id, output)
            nested.append(UnionAll(f"double{i}", (branch, branch), output, False))
        deep = replace(base, plan=Plan(tuple(nested), nested[-1].id, output, ()))
        self.assertIsNone(proven_observation(deep, deep, before_evaluation=True))

    def test_shared_alias_chain_retains_every_union_input_and_its_column(self):
        base = _snapshot(unique=False)
        scan = base.plan.nodes[0]
        source = scan.columns[0].output
        previous = source
        nodes = [scan]
        for i in range(16):
            name = f"copy{i}"
            nodes.append(Project(name, nodes[-1].id, (Projection(name, Expr("column", column=previous)),), True))
            previous = name
        arm = UnionInput(nodes[-1].id, (previous,))
        union = UnionAll("result", (arm,) * 12, ("v",), False)
        direct = replace(union, inputs=(UnionInput(scan.id, (source,)),) * 12)
        before = replace(base, plan=Plan((scan, direct), direct.id, ("v",), ()))
        missing_arm = replace(union, inputs=union.inputs[:-1])
        for ordered in (True, False):
            copies = tuple(replace(n, ordered=ordered) if isinstance(n, Project) else n for n in nodes)
            after = replace(base, plan=Plan((*copies, union), union.id, ("v",), ()))
            self.assertEqual(proven_observation(before, after, before_evaluation=True), "bag")
            changed = replace(after, plan=replace(after.plan, nodes=(*copies, missing_arm)))
            self.assertIsNone(proven_observation(before, changed, before_evaluation=True))

    def test_distinct_expansion_under_rollup_requires_a_retained_key(self):
        before, after = distinct_count_pair(inner_keys=("k", "x", "extra"))
        for key, nulls_distinct, admitted in (
            (("k", "x"), False, True),
            (("x",), False, True),
            (("k", "x", "extra"), False, False),
            (("extra",), False, False),
            (("k", "x"), True, False),  # k can be NULL for two rows with the same x
        ):
            table = replace(before.tables[0], unique_keys=(UniqueKey(key, nulls_distinct),))
            left, right = (replace(s, tables=(table,)) for s in (before, after))
            with self.subTest(key=key, nulls_distinct=nulls_distinct):
                result = proven_observation(left, right, before_evaluation=True, row_bound=10**18)
                self.assertEqual(result is not None, admitted)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_distinct_grouping_and_binding_limit(self):
        for options, status in (
            ({}, "VERIFIED_BOUNDED"),
            ({"inner_keys": ("k", "x", "extra")}, "COUNTEREXAMPLE"),
            ({"after_limit": 2}, "COUNTEREXAMPLE"),
            ({"after_ascending": True}, "COUNTEREXAMPLE"),
        ):
            with self.subTest(**options):
                before, after = distinct_count_pair(**options)
                reference = build_transformation_pair_problem(
                    before, after, 3, 10000, observation_snapshot=before, explicit_rows=True)
                self.assertIsNone(reference.proof_method)
                self.assertEqual(solve(reference, SOLVER, 3, 10000).status, status)
                actual = build_transformation_pair_problem(before, after, 3, 10000, observation_snapshot=before)
                self.assertEqual(solve(actual, SOLVER, 3, 10000).status, status)
                self.assertEqual(actual.proof_method is not None, status == "VERIFIED_BOUNDED")

    def test_early_bag_proof_preserves_error_and_multiplicity_checks(self):
        before, after = grouped_pair()

        def minimum(s):
            group = s.plan.nodes[-1]
            trait = replace(group.aggregates[0], input="L.k", function="min", output_type="Int64", output_nullable=True)
            return replace(s, plan=replace(s.plan, nodes=(*s.plan.nodes[:-1], replace(group, aggregates=(trait,)))))
        before, after = map(minimum, (before, after))
        self.assertTrue(equivalent(before, after, before_evaluation=True))
        with mock.patch.object(verify, "Database", side_effect=AssertionError("allocated input rows")):
            problem = build_transformation_pair_problem(before, after, 50, 1000, observation_snapshot=before)
            self.assertEqual(problem.proof_method, "logical_bag_congruence")
            self.assertEqual(solve(problem, "unused", 50, 1000).status, "VERIFIED_BOUNDED")
        self.assertEqual(len(problem.witness["L"]), 50)
        self.assertIs(problem.witness["L"], problem.witness["L"])
        group = after.plan.nodes[-1]
        projected = Project("checked", group.id, (Projection("v", Expr("column", column="n"), error_on_null=True),), False)
        checked = replace(after, plan=Plan((*after.plan.nodes, projected), projected.id, ("v",), ()))
        self.assertFalse(equivalent(checked, checked, before_evaluation=True))
        changed_join = replace(after.plan.nodes[-2], kind="cross", keys=())
        changed = replace(after, plan=replace(after.plan, nodes=(*after.plan.nodes[:-2], changed_join, group)))
        self.assertFalse(equivalent(before, changed, before_evaluation=True))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_matched_join_average_still_checks_rounding_domain(self):
        before, _ = grouped_pair()
        group = before.plan.nodes[-1]
        state = AverageStateType("Double", "Uint64", False, "integral_double_v1", "Int64", 2)
        trait = replace(group.aggregates[0], function="avg", output_type="Double", state=state)
        plan = replace(before.plan, nodes=(*before.plan.nodes[:-1], replace(group, aggregates=(trait,))))
        snap = replace(before, plan=plan)
        self.assertFalse(equivalent(snap, snap, before_evaluation=True))
        problem = build_transformation_pair_problem(snap, snap, 2, 3000, observation_snapshot=snap)
        self.assertEqual(problem.proof_method, "logical_bag_congruence")
        verdict = solve(problem, SOLVER, 2, 3000)
        self.assertEqual(verdict.status, "UNKNOWN")
        self.assertIn("model-domain exclusion is reachable", verdict.reason)

    def assert_agrees_with_rows(self, before, after, status, bound=2):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.evaluation import Evaluation
        with mock.patch.object(Evaluation, "boundary", autospec=True, side_effect=Evaluation.boundary) as evaluate:
            actual = build_transformation_pair_problem(before, after, bound, 5000, observation_snapshot=before)
            self.assertEqual(evaluate.called, status != "VERIFIED_BOUNDED")
        self.assertEqual(solve(actual, SOLVER, bound, 5000).status, status)
        reference = build_transformation_pair_problem(
            before, after, bound, 5000, observation_snapshot=before, explicit_rows=True)
        self.assertIsNone(reference.proof_method)
        self.assertEqual(solve(reference, SOLVER, bound, 5000).status, status)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_running_window_choices_are_local_to_each_input_bag(self):
        base = _snapshot("inner", unique=False)
        left, right, join = base.plan.nodes

        def numbered(scan, ascending=True):
            key = scan.columns[0].output
            number = Expr("window_row_number", result_type="Uint64", nullable=False,
                          partition_by=(), order_by=(SortOrder(key, ascending, ascending),),
                          window_frame="rows_unbounded_preceding_current_row",
                          window_name="ordinal", execution_order=0)
            return Project(scan.id + "_numbered", scan.id, (
                Projection(key, Expr("column", column=key)),
                Projection(scan.id + "_n", number),
            ), ordered=False, logical_window=True)

        def plan(swap, ascending=True):
            a, b = numbered(left, ascending), numbered(right)
            inputs = (b, a) if swap else (a, b)
            product = Join("pairs", inputs[0].id, inputs[1].id, "cross", (), join.predicate)
            return replace(base, plan=Plan((left, right, a, b, product), product.id, ("L.k", "L_n", "R.k", "R_n"), ()))

        before = plan(False)
        for after, expected in ((plan(True), "VERIFIED_BOUNDED"), (plan(True, False), "COUNTEREXAMPLE")):
            kind = proven_observation(before, after, before_evaluation=True, row_bound=2)
            self.assertEqual(kind, "bag" if expected == "VERIFIED_BOUNDED" else None)
            problem = build_transformation_pair_problem(before, after, 2, 5000, observation_snapshot=before,
                                                        explicit_rows=True)
            self.assertEqual(solve(problem, SOLVER, 2, 5000).status, expected)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_row_number_certificate_preserves_input_bag_and_peer_keys(self):
        raw = rank_spec(rank_count=1)
        raw["plan"]["nodes"][1]["op"] = "logical_window"
        raw["plan"]["nodes"][1]["columns"][-1]["expression"].update(kind="window_row_number", partition_by=["key_b"])
        before = parse_snapshot(raw)
        scan, window = before.plan.nodes

        def filtered(predicate):
            selected = Filter("selected", scan.id, predicate)
            return replace(before, plan=replace(before.plan, nodes=(scan, selected, replace(window, input=selected.id))))

        same = filtered(Expr("literal", result_type="Bool", value=True, nullable=False))
        self.assertEqual(proven_observation(before, same, before_evaluation=True, row_bound=10**18), "bag")
        comparison = Expr("gt", (Expr("column", column="id"), Expr("literal", result_type="Int64", value=0, nullable=False)))
        selected = Filter("selected", window.id, comparison)
        late = replace(before, plan=replace(before.plan, nodes=(scan, window, selected), root=selected.id))
        early = filtered(comparison)
        self.assertIsNone(proven_observation(late, early, before_evaluation=True, row_bound=2))
        for left, right, expected in ((before, same, "VERIFIED_BOUNDED"), (late, early, "COUNTEREXAMPLE")):
            problem = build_transformation_pair_problem(left, right, 2, 5000, observation_snapshot=left,
                                                        explicit_rows=True)
            self.assertEqual(solve(problem, SOLVER, 2, 5000).status, expected)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_nested_union_keeps_duplicate_arms_and_positional_fields(self):
        left = union_spec(nested=True)
        right = union_spec()
        self.assert_agrees_with_rows(parse_snapshot(left), parse_snapshot(right), "VERIFIED_BOUNDED")
        for changed in ("field", "extra arm"):
            altered = copy.deepcopy(right)
            inputs = altered["plan"]["nodes"][-1]["inputs"]
            if changed == "field":
                inputs[1]["columns"] = ["t1.x"]
            else:
                inputs.append(copy.deepcopy(inputs[0]))
            self.assert_agrees_with_rows(parse_snapshot(left), parse_snapshot(altered), "COUNTEREXAMPLE")

    def test_group_bound_follows_the_correlated_exists_predicate(self):
        source = parse_snapshot(_exists_snapshot())
        outer, inner, selected = source.plan.nodes
        variance = AggregateTrait("outer.x", "stddev_samp", "s", "Double", True, False, False,
                                  VarianceStateType("Int64", True))
        group = Aggregate("g", selected.id, (), (variance,), "undefined", False)
        initial = replace(source, plan=replace(source.plan, nodes=(*source.plan.nodes, group), root=group.id,
                                               output=("s",)), semantic_mode=BINARY64_SEMANTIC_MODE)
        true = Expr("literal", result_type="Bool", nullable=False, value=True)
        semi = Join("matching", outer.id, inner.id, "left_semi", (JoinKey("outer.x", "inner.x"),), true)
        for right, cap, expected in ((inner, 2, "bag"), (inner, 3, None),
                                     (replace(inner, predicate=replace(true, value=False)), 2, None)):
            other = replace(initial, plan=replace(initial.plan, nodes=(outer, right, semi, replace(group, input=semi.id)),
                                                  subplans=()))
            schemas = (ValidatedPlan(initial).schemas, ValidatedPlan(other).schemas)
            with self.subTest(cap=cap, predicate=right.predicate):
                self.assertEqual(proven_observation(initial, other, before_evaluation=True, row_bound=10**18,
                                                    initial_group_limit=cap, schemas=schemas, preserve_scan_order=False),
                                 expected)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_lateral_exists_marker_preserves_duplicates_and_nulls(self):
        before, middle = lateral_exists_pair()
        nodes = middle.plan.node_map()
        hits = replace(nodes["hits"], input="inner_scan", keys=("inner.x",))
        marked = replace(nodes["marked"], columns=(
            Projection("key", Expr("column", column="inner.x")), nodes["marked"].columns[1]))
        after = replace(middle, plan=replace(middle.plan, nodes=(
            nodes["outer_scan"], nodes["inner_scan"], hits, marked, nodes["lookup"], nodes["main_filter"])))
        for a, b in ((before, middle), (middle, after)):
            with mock.patch.object(verify, "Database", side_effect=AssertionError("allocated input rows")):
                problem = build_transformation_pair_problem(a, b, 10**18, 1000, observation_snapshot=before)
            self.assertEqual(problem.proof_method, "logical_bag_congruence")
            for bound in (0, 3):
                direct = build_logical_kernel_problem_for_tests(a, b, bound, 10000)
                self.assertIsNone(direct.proof_method)
                self.assertEqual(solve(direct, SOLVER, bound, 10000).status, "VERIFIED_BOUNDED")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_lateral_exists_marker_checks_the_entire_parameter_tuple(self):
        _, middle = lateral_exists_pair()
        nodes = middle.plan.node_map()
        inner = nodes["inner_scan"]
        nodes[inner.id] = replace(inner, columns=inner.columns + (ScanColumn("x", "inner.z"),))
        names, marked = nodes["names"], nodes["marked"]
        nodes[names.id] = replace(names, columns=names.columns + (Projection("e", Expr("column", column="outer.z")),))
        nodes[marked.id] = replace(marked, columns=marked.columns + (Projection("key2", Expr("column", column="e")),))
        for key in ("domain", "hits"):
            nodes[key] = replace(nodes[key], keys=("d", "e"))
        nodes["bind2"] = OuterBind("bind2", "bind", "e", "Int64", True, "local2")
        second = Expr("eq", (Expr("column", column="inner.z"), Expr("column", column="local2")))
        nodes["where"] = Filter("where", "bind2", Expr("and", (nodes["where"].predicate, second)))
        nodes["apply"] = replace(nodes["apply"], bindings=(("bind", "d"), ("bind2", "e")))
        lookup = nodes["lookup"]
        nodes["lookup"] = replace(lookup, keys=(JoinKey("outer.z", "key2"), *lookup.keys))
        pair = replace(middle, plan=replace(middle.plan, nodes=tuple(nodes.values())))
        normalized = _distinct_lateral_probes(ValidatedPlan(pair), 2)
        self.assertIsNotNone(normalized)
        direct = build_logical_kernel_problem_for_tests(pair, normalized.snapshot, 2, 10000)
        self.assertIsNone(direct.proof_method)
        self.assertEqual(solve(direct, SOLVER, 2, 10000).status, "VERIFIED_BOUNDED")
        nodes["lookup"] = lookup
        partial = replace(middle, plan=replace(middle.plan, nodes=tuple(nodes.values())))
        self.assertIsNone(_distinct_lateral_probes(ValidatedPlan(partial), 2))
        direct = build_logical_kernel_problem_for_tests(partial, normalized.snapshot, 2, 10000)
        self.assertEqual(solve(direct, SOLVER, 2, 10000).status, "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_lateral_exists_marker_checks_domain_keys_and_residuals(self):
        before, middle = lateral_exists_pair()
        nodes = middle.plan.node_map()
        where, names = nodes["where"], nodes["names"]
        positive = Expr("gt", (Expr("column", column="inner.x"),
                               Expr("literal", result_type="Int64", nullable=False, value=0)))
        empty = Filter("empty", names.input, Expr("literal", result_type="Bool", nullable=False, value=False))
        for change, extra in (
            (replace(names, columns=(Projection("d", Expr("column", column="outer.z")),)), ()),
            (replace(names, input=empty.id), (empty,)),
            (replace(where, predicate=replace(where.predicate, kind="lt")), ()),
            (replace(where, predicate=Expr("and", (where.predicate, positive))), ()),
        ):
            changed = tuple(change if n.id == change.id else n for n in middle.plan.nodes)
            other = replace(middle, plan=replace(middle.plan, nodes=changed + extra))
            with self.subTest(change=change):
                problem = build_transformation_pair_problem(before, other, 2, 5000, observation_snapshot=before)
                self.assertEqual(solve(problem, SOLVER, 2, 5000).status, "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_lateral_mark_rechecks_other_conjuncts_after_key_substitution(self):
        _, middle = lateral_exists_pair(mark=True)
        nodes = middle.plan.node_map()
        where = nodes["where"]
        value = Expr("column", column="inner.x")
        extra = Expr("lt", (value, Expr("literal", result_type="Int64", value=5, nullable=False)))
        nodes["where"] = replace(where, predicate=Expr("and", (where.predicate, extra)))
        before = replace(middle, plan=replace(middle.plan, nodes=tuple(nodes.values())))
        marker = nodes["lookup"]
        keep = ("outer_scan", "inner_scan", "where", "lookup", "main_filter")
        nodes["lookup"] = replace(marker, right="where", keys=(JoinKey("outer.x", "inner.x"),))
        for test, expected in ((extra, "VERIFIED_BOUNDED"), (replace(extra, kind="gt"), "COUNTEREXAMPLE")):
            predicate = Expr("and", (test, Expr("exists", (value,))))
            nodes["where"] = replace(where, input="inner_scan", predicate=predicate)
            after = replace(middle, plan=replace(middle.plan, nodes=tuple(nodes[k] for k in keep)))
            proof = correlated_bag_observation(ValidatedPlan(before), ValidatedPlan(after), 10**18)
            self.assertEqual(proof, "bag" if test == extra else None)
            problem = build_logical_kernel_problem_for_tests(before, after, 2, 10000)
            self.assertIsNone(problem.proof_method)
            self.assertEqual(solve(problem, SOLVER, 2, 10000).status, expected)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_lateral_exists_mark_preserves_the_left_stream(self):
        before, middle = lateral_exists_pair(mark=True)
        self.assertEqual(correlated_bag_observation(ValidatedPlan(before), ValidatedPlan(middle), 10**18), "bag")
        # A mark, unlike the legacy left join, cannot move misses past
        # matches. Observe the actual position of a mark, including NULLs
        # and duplicate keys, through a prefix of the unfiltered stream.
        limit = Limit("first", "lookup", Expr("literal", result_type="Uint64", nullable=False, value=1),
                      None, "undefined")
        plan = Plan((*middle.plan.nodes[:-1], limit), limit.id, ("outer.z", "seen"), ())
        capped = replace(middle, plan=plan, unordered_result=False)
        normalized = _distinct_lateral_probes(ValidatedPlan(capped), 2)
        self.assertIsNotNone(normalized)
        direct = build_logical_kernel_problem_for_tests(capped, normalized.snapshot, 2, 10000)
        self.assertIsNone(direct.proof_method)
        self.assertEqual(solve(direct, SOLVER, 2, 10000).status, "VERIFIED_BOUNDED")
        lookup = plan.node_map()["lookup"]
        for change in (
            replace(lookup, keys=(JoinKey("outer.z", "d"),)),
            replace(lookup, mark_keys=(JoinKey("outer.z", "inner.x"),)),
        ):
            with self.subTest(change=change):
                other = replace(capped, plan=replace(plan, nodes=tuple(
                    change if n.id == change.id else n for n in plan.nodes)))
                self.assertIsNone(_distinct_lateral_probes(ValidatedPlan(other), 2))
                direct = build_logical_kernel_problem_for_tests(other, normalized.snapshot, 2, 10000)
                self.assertEqual(solve(direct, SOLVER, 2, 10000).status, "COUNTEREXAMPLE")

    def test_lateral_exists_marker_requires_ordinary_equality_and_bag_consumers(self):
        _, middle = lateral_exists_pair()
        nodes = middle.plan.node_map()
        self.assertIsNotNone(_distinct_lateral_probes(ValidatedPlan(middle), 2))
        for change in (
            replace(nodes["where"], predicate=replace(nodes["where"].predicate, null_safe=True)),
            replace(nodes["lookup"], keys=(JoinKey("outer.x", "key", True),)),
            replace(nodes["hits"], keys=("d", "inner.x")),
        ):
            other = replace(middle, plan=replace(middle.plan, nodes=tuple(
                change if n.id == change.id else n for n in middle.plan.nodes)))
            self.assertIsNone(_distinct_lateral_probes(ValidatedPlan(other), 2))
        limit = Limit("first", middle.plan.root, Expr("literal", result_type="Uint64", nullable=False, value=1),
                      None, "undefined")
        capped = replace(middle, plan=replace(middle.plan, nodes=(*middle.plan.nodes, limit), root=limit.id))
        self.assertIsNone(_distinct_lateral_probes(ValidatedPlan(capped), 2))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_marker_accepts_a_repeated_equality_only_for_the_same_probe(self):
        source = parse_snapshot(_exists_snapshot())
        outer, inner, selected = source.plan.nodes
        outer = replace(outer, columns=outer.columns + (ScanColumn("y", "outer.y"),))
        before = replace(source, plan=replace(source.plan, nodes=(outer, inner, selected)))
        true = Expr("literal", result_type="Bool", nullable=False, value=True)
        key = Expr("column", column="inner.x")
        aliases = Project("aliases", inner.id, (Projection("k", key), Projection("copy", key)), False)
        group = Aggregate("groups", aliases.id, ("k", "copy"), (), "undefined", False)
        marked = Project("marked", group.id, (Projection("k", Expr("column", column="k")),
                                              Projection("copy", Expr("column", column="copy")),
                                              Projection("hit", true)), False)
        probe = replace(selected, input="join", predicate=Expr("if_present", (
            Expr("column", column="hit"), Expr("bound", depth=0), replace(true, value=False)),
            result_type="Bool", nullable=False))
        for field, expected in (("outer.x", "VERIFIED_BOUNDED"), ("outer.y", "COUNTEREXAMPLE")):
            with self.subTest(field=field):
                keys = JoinKey("outer.x", "k"), JoinKey(field, "copy")
                join = Join("join", outer.id, marked.id, "left", keys, true)
                nodes = (outer, inner, aliases, group, marked, join, probe)
                after = replace(before, plan=replace(before.plan, nodes=nodes, subplans=()))
                self.assert_agrees_with_rows(before, after, expected)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_outer_join_to_distinct_keys_preserves_exists_marker(self):
        before = parse_snapshot(_exists_snapshot())
        outer, inner, selected = before.plan.nodes
        true = Expr("literal", result_type="Bool", nullable=False, value=True)
        false = replace(true, value=False)
        group = Aggregate("groups", inner.id, ("inner.x",), (), "undefined", False)
        for distinct, missing in ((True, False), (False, False), (True, True)):
            with self.subTest(distinct=distinct, missing=missing):
                keyed = Project("keyed", group.id if distinct else inner.id, (
                    Projection("inner.x", Expr("column", column="inner.x")), Projection("seen", true)), False)
                join = Join("lookup", outer.id, keyed.id, "left", (JoinKey("outer.x", "inner.x"),), true)
                marker = Expr("if_present", args=(Expr("column", column="seen"), Expr("bound", depth=0),
                                                  true if missing else false), result_type="Bool", nullable=False)
                nodes = (outer, inner) + ((group,) if distinct else ()) + (
                    keyed, join, replace(selected, input=join.id, predicate=marker))
                after = replace(before, plan=replace(before.plan, nodes=nodes, subplans=()))
                problem = build_transformation_pair_problem(before, after, 2, 4000, observation_snapshot=before)
                self.assertEqual(problem.proof_method == "logical_bag_congruence", distinct and not missing)
                reference = build_logical_kernel_problem_for_tests(before, after, 2, 4000)
                status = "VERIFIED_BOUNDED" if distinct and not missing else "COUNTEREXAMPLE"
                self.assertEqual(solve(reference, SOLVER, 2, 4000).status, status)
                if distinct and not missing:
                    zero = Expr("literal", result_type="Int64", nullable=False, value=0)
                    pred = Expr("gt", args=(Expr("column", column="inner.x"), zero))
                    filtered_keys = Filter("selected_keys", group.id, pred)
                    after = replace(after, plan=replace(after.plan, nodes=(
                        outer, inner, group, filtered_keys, replace(keyed, input=filtered_keys.id), join, nodes[-1])))
                    restricted = replace(before, plan=replace(before.plan, nodes=(outer, replace(inner, predicate=pred), selected)))
                    self.assert_agrees_with_rows(restricted, after, "VERIFIED_BOUNDED")
                    self.assert_agrees_with_rows(before, after, "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_grouped_scalar_guard_requires_every_group_key_to_be_fixed(self):
        def candidate(lowered, fixed_key, wrong_value=False):
            snap = scalar_subplan_inline_snapshot(lowered)
            table, other = snap.tables
            snap = replace(snap, tables=(replace(table, columns=tuple(
                replace(c, nullable=True) if c.name == "x" else c for c in table.columns)), other))
            a, b, group = snap.plan.nodes[:3]
            literal = Expr("literal", result_type="Int32", nullable=False, value=2)
            where = Filter("selected", a.id, Expr("eq", (Expr("column", column=fixed_key), literal)))
            group = replace(group, input=where.id, keys=("a.k",))
            nodes = [a, b, where, group]
            if lowered:
                marker = Expr("literal", result_type="Uint64", nullable=False, value=1)
                chosen = Expr("column", column="a.k" if wrong_value else "sub.value")
                project = Project("numbered", group.id, (Projection("one", marker), Projection("v", chosen)), True)
                count = AggregateTrait("one", "count", "rows", "Uint64", False, False, False)
                minimum = AggregateTrait("v", "min", "v", "Int64", True, False, False)
                summary = Aggregate("summary", project.id, (), (count, minimum), "undefined", False)
                guarded = Projection("sub.value", Expr("column", column="v"), require_at_most_one="rows")
                checked = Project("checked", summary.id, (guarded,), True)
                nodes.extend((project, summary, checked, replace(snap.plan.nodes[-2], right=checked.id)))
            nodes.append(snap.plan.nodes[-1])
            return ValidatedPlan(replace(snap, plan=replace(snap.plan, nodes=tuple(nodes)), stage_graph=None))

        for key, wrong, expected in (("a.k", False, "bag"), ("a.x", False, None), ("a.k", True, None)):
            before, after = candidate(False, key), candidate(True, key, wrong)
            proof = proven_observation(before.snapshot, after.snapshot, before_evaluation=True, row_bound=10**12,
                                       schemas=(before.schemas, after.schemas), preserve_scan_order=False)
            self.assertEqual(proof, expected)
            if key == "a.k":
                reference = build_logical_kernel_problem_for_tests(before.snapshot, after.snapshot, 2, 4000)
                self.assertEqual(solve(reference, SOLVER, 2, 4000).status,
                                 "COUNTEREXAMPLE" if wrong else "VERIFIED_BOUNDED")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_scalar_projection_requires_one_row_and_a_present_condition(self):
        false = Expr("literal", result_type="Bool", nullable=False, value=False)

        def candidate(staged, count, omit):
            snap = scalar_subplan_inline_snapshot(staged)
            a, b, aggregate = snap.plan.nodes[:3]
            trait, = aggregate.aggregates
            if count:
                trait = replace(trait, function="count", output_type="Uint64", output_nullable=False)
                aggregate = replace(aggregate, aggregates=(trait,))
            project = snap.plan.nodes[-1]
            value = project.columns[1].expression
            zero = Expr("literal", result_type=trait.output_type, nullable=False, value=0)
            positive = Expr("gt", (value, zero))
            if not staged:
                positive = Expr("if_present", (positive, Expr("bound", depth=0), false), result_type="Bool", nullable=False)
            missing = Expr("null", result_type="Int64", nullable=True)
            one = Expr("literal", result_type="Int64", nullable=False, value=1)
            observed = Expr("if", (positive, missing, one), result_type="Int64", nullable=True)
            project = replace(project, columns=(project.columns[0], Projection("result", observed)))
            nodes = [a, b, aggregate]
            root = aggregate.id
            if omit:
                nodes.append(Filter("empty", root, false))
                root = "empty"
            subplans = ()
            if staged:
                nodes.append(replace(snap.plan.nodes[-2], right=root))
            else:
                sub, = snap.plan.subplans
                subplans = (replace(sub, root=root, output=replace(sub.output, type=trait.output_type, nullable=trait.output_nullable)),)
            plan = replace(snap.plan, nodes=(*nodes, project), subplans=subplans)
            return replace(snap, plan=plan, stage_graph=None)

        for count, omit, expected in ((True, False, "VERIFIED_BOUNDED"), (False, False, "COUNTEREXAMPLE"),
                                      (True, True, "COUNTEREXAMPLE")):
            with self.subTest(count=count, omit=omit):
                self.assert_agrees_with_rows(candidate(False, count, omit), candidate(True, count, omit), expected)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_restricting_membership_preserves_hits_and_misses(self):
        for negate in (False, True):
            before = parse_snapshot(_in_snapshot(negate=negate))
            after, = restricted_membership(ValidatedPlan(before))
            domain_filter, project, domain, members = after.plan.nodes[-4:]
            empty = replace(domain_filter, predicate=Expr("literal", result_type="Bool", nullable=False, value=False))
            for where, expected in ((domain_filter, "VERIFIED_BOUNDED"), (empty, "COUNTEREXAMPLE")):
                nodes = (*after.plan.nodes[:-4], where, project, domain, members)
                changed = replace(after, plan=replace(after.plan, nodes=nodes))
                with self.subTest(negate=negate, expected=expected):
                    problem = build_logical_kernel_problem_for_tests(before, changed, 2, 4000)
                    self.assertEqual(solve(problem, SOLVER, 2, 4000).status, expected)
        for lookup, output in ((True, False), (False, True)):
            nullable = parse_snapshot(_in_snapshot(lookup_nullable=lookup, output_nullable=output))
            self.assertEqual(list(restricted_membership(ValidatedPlan(nullable))), [])

    def test_subquery_filter_respects_unknown_under_not(self):
        for nullable, negate, join_kind, expected in (
            (True, False, "left_semi", "VERIFIED_BOUNDED"),
            (False, True, "left_anti", "VERIFIED_BOUNDED"),
            (True, False, "left_anti", "COUNTEREXAMPLE"),
        ):
            raw = _in_snapshot(lookup_nullable=nullable, output_nullable=nullable, negate=negate)
            self.assert_agrees_with_rows(parse_snapshot(raw), parse_snapshot(_lower_in_snapshot(raw, join_kind)), expected)
        with self.assertRaisesRegex(SnapshotError, "direct positive"):
            parse_snapshot(_in_snapshot(lookup_nullable=True, output_nullable=True, negate=True))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_rank_keeps_the_input_and_peer_order(self):
        raw = rank_spec(rank_count=1)
        snap = parse_snapshot(raw)
        self.assert_agrees_with_rows(snap, snap, "VERIFIED_BOUNDED")
        rank = raw["plan"]["nodes"][-1]["columns"][-1]["expression"]
        rank["order_by"][0]["ascending"] = not rank["order_by"][0]["ascending"]
        self.assert_agrees_with_rows(snap, parse_snapshot(raw), "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_rank_after_a_null_safe_group_lookup(self):
        raw = rank_spec(rank_count=1)
        raw["schema"]["tables"][0]["columns"][0]["nullable"] = True
        base = parse_snapshot(raw)
        rows, rank = base.plan.nodes
        table = Table("keys", (Column("k", "Int64", True),), ())
        keys = Scan("keys", table.name, (ScanColumn("k", "k"),), None, None)
        group = Aggregate("groups", keys.id, ("k",), (), "undefined", False)
        true = Expr("literal", result_type="Bool", nullable=False, value=True)
        join = Join("match", rows.id, group.id, "inner", (JoinKey("id", "k", True),), true)

        def plan(match):
            nodes = (rows, keys, group, match, replace(rank, input=match.id))
            return replace(base, tables=(*base.tables, table), plan=replace(base.plan, nodes=nodes))

        before = plan(join)
        after = plan(replace(join, left=group.id, right=rows.id, keys=(JoinKey("k", "id", True),)))
        a, b = map(ValidatedPlan, (before, after))
        for bound, expected in ((2**64 - 1, "bag"), (2**64, None)):
            self.assertEqual(proven_observation(before, after, before_evaluation=True, row_bound=bound,
                                                schemas=(a.schemas, b.schemas)), expected)
        for other, expected in ((after, "VERIFIED_BOUNDED"),
                                (plan(replace(join, keys=(JoinKey("id", "k"),))), "COUNTEREXAMPLE")):
            raw = build_logical_kernel_problem_for_tests(before, other, 2, 10000)
            self.assertIsNone(raw.proof_method)
            self.assertEqual(solve(raw, SOLVER, 2, 10000).status, expected)

    def test_rank_capacity_depends_on_partition_multiplicity(self):
        raw = rank_spec(rank_count=1)
        raw["schema"]["tables"][0]["columns"][0]["nullable"] = True
        base = parse_snapshot(raw)
        rows, rank = base.plan.nodes
        table = Table("copies", (Column("k", "Int64", True),), ())
        copies = Scan("copies", table.name, (ScanColumn("k", "k"),), None, None)
        cross = Join("pairs", rows.id, copies.id, "cross", (),
                     Expr("literal", result_type="Bool", nullable=False, value=True))
        # The entire cross product may exceed Uint64. Each partition
        # fits only if even the NULL id can occur on at most one row.
        for distinct, partition, expected in ((False, ("id",), "bag"), (True, ("id",), None), (False, (), None)):
            key = UniqueKey(("id",), distinct)
            tables = (replace(base.tables[0], unique_keys=(key,)), table)
            *aliases, result = rank.columns
            result = replace(result, expression=replace(result.expression, partition_by=partition))
            window = replace(rank, input=cross.id, columns=(*aliases, result))
            plan = replace(base.plan, nodes=(rows, copies, cross, window))
            v = ValidatedPlan(replace(base, tables=tables, plan=plan))
            self.assertEqual(proven_observation(v.snapshot, v.snapshot, before_evaluation=True, row_bound=10**18,
                                                schemas=(v.schemas, v.schemas)), expected)

    def test_null_safe_join_fixes_part_of_a_composite_key_without_proving_presence(self):
        base = _snapshot(unique=False)
        left, right, join = base.plan.nodes
        right = replace(right, columns=(*right.columns, ScanColumn("t", "R.t")))
        for null_safe, distinct, maximum in ((True, False, 1), (True, True, 17), (False, True, 1)):
            columns = (Column("k", "Int64", True), Column("t", "Int64", False))
            key = UniqueKey(("k", "t"), distinct)
            tables = (base.tables[0], Table("R", columns, (key,)))
            match = replace(join, keys=(JoinKey("L.k", "R.k", null_safe),))
            plan = replace(base.plan, nodes=(left, right, match))
            v = ValidatedPlan(replace(base, tables=tables, plan=plan))
            # Fixing a left key alone can still match multiple right rows.
            self.assertEqual(input_cardinality_bound(v.snapshot, match.id, 17, v.schemas), 17**2)
            self.assertEqual(input_cardinality_bound(v.snapshot, match.id, 17, v.schemas,
                                                     group_columns=("L.k", "R.t")), 17 * maximum)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_partitioned_decimal_sum_keeps_its_partition(self):
        raw = window_sum_spec()
        raw["schema"]["tables"][0]["columns"][1].update(type="String", nullable=True)
        column = raw["plan"]["nodes"][-1]["columns"][-1]
        column["expression"] = column["expression"]["left"]
        snap = parse_snapshot(raw)
        self.assert_agrees_with_rows(snap, snap, "VERIFIED_BOUNDED")
        column["expression"]["partition_by"] = "item"
        self.assert_agrees_with_rows(snap, parse_snapshot(raw), "COUNTEREXAMPLE")

    def test_window_over_disjoint_group_sums_preserves_the_total_input_magnitude(self):
        raw = window_sum_spec()
        raw["schema"]["tables"][0]["columns"][2]["type"] = "Decimal(30,2)"
        plan = ValidatedPlan(parse_snapshot(raw))
        for rows, expected in ((10**5, "bag"), (10**5 + 1, None)):
            proof = proven_observation(plan.snapshot, plan.snapshot, before_evaluation=True, row_bound=rows,
                                       schemas=(plan.schemas, plan.schemas), preserve_scan_order=False)
            self.assertEqual(proof, expected)

    def test_partition_key_bounds_the_decimal_accumulator_on_wide_tables(self):
        raw = window_sum_spec()
        table, = raw["schema"]["tables"]
        table["columns"][2]["type"] = "Decimal(35,2)"
        scan, _, window = raw["plan"]["nodes"]
        window.update(op="logical_window", input=scan["id"], columns=[
            {"output": c["output"], "expression": {"kind": "column", "column": c["output"]}} for c in scan["columns"]])
        expr = {"kind": "window_avg", "type": "Decimal(35,2)", "nullable": True, "partition_by": ["item"], "input": "amount"}
        window["columns"].append({"output": "result", "expression": expr})
        raw["plan"].update(nodes=[scan, window], output=["item", "result"])
        for fn in ("window_sum", "window_avg"):
            expr["kind"] = fn
            for optional_key, nulls_distinct, expected in ((False, True, "bag"), (True, False, "bag"), (True, True, None)):
                table["columns"][1]["nullable"] = optional_key
                table["unique_keys"] = [{"columns": ["item"], "nulls_distinct": nulls_distinct}]
                plan = ValidatedPlan(parse_snapshot(raw))
                proof = proven_observation(plan.snapshot, plan.snapshot, before_evaluation=True, row_bound=10**30,
                                           schemas=(plan.schemas, plan.schemas))
                self.assertEqual(proof, expected)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_required_global_window_over_separately_pruned_scans(self):
        amount = Column("amount", "Decimal(9,3)", False)
        table = Table("sales", (Column("id", "Int64", False), amount), ())
        scan = Scan("scan", table.name, (ScanColumn("id", "id"), ScanColumn("amount", "amount")), None, None)
        detail = replace(scan, columns=scan.columns[:1])
        values = replace(scan, id="values", columns=scan.columns[1:])
        carry = Projection("id", Expr("column", column="id"))
        true = Expr("literal", result_type="Bool", nullable=False, value=True)
        for fn in ("sum", "avg"):
            result = decimal.window_type(fn, amount.type)
            expression = Expr("window_" + fn, result_type=result, nullable=False, window_input="amount", partition_by=())
            window = Project("window", scan.id, (carry, Projection("amount", Expr("column", column="amount")),
                                                 Projection("v", expression)), False, True)
            before = Snapshot((table,), Plan((scan, window), window.id, ("id", "v"), ()))
            state = AverageStateType(decimal.sum_type(amount.type), "Uint64", False) if fn == "avg" else None
            trait = AggregateTrait("amount", fn, "summary", result, True, False, False, state)
            group = Aggregate("group", values.id, (), (trait,), "undefined", False)
            join = Join("attach", group.id, detail.id, "cross", (), true)
            unwrap = Projection("v", Expr("column", column="summary"), error_on_null=True, require_total=True)
            checked = Project("checked", join.id, (carry, unwrap), False)
            for summary, status in ((values, "VERIFIED_BOUNDED"),
                                    (replace(values, predicate=replace(true, value=False)), "UNKNOWN"),
                                    (replace(values, table="other"), "COUNTEREXAMPLE")):
                with self.subTest(fn=fn, summary=summary):
                    tables = (table, replace(table, name="other"))
                    left = replace(before, tables=tables)
                    right = Snapshot(tables, Plan((detail, summary, group, join, checked), checked.id, ("id", "v"), ()))
                    proof = proven_observation(left, right, before_evaluation=True, row_bound=10**18,
                                               schemas=(ValidatedPlan(left).schemas, ValidatedPlan(right).schemas))
                    self.assertEqual(proof, "bag" if status == "VERIFIED_BOUNDED" else None)
                    raw = build_logical_kernel_problem_for_tests(left, right, 2, 5000)
                    self.assertIsNone(raw.proof_method)
                    verdict = solve(raw, SOLVER, 2, 5000)
                    self.assertEqual(verdict.status, status)
                    if status == "UNKNOWN":
                        self.assertIn("unwrap may receive NULL", verdict.reason)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_partition_lookup_matches_total_expressions_on_corresponding_fields(self):
        table = Table("t", tuple(Column(k, "Int32", True) for k in ("x", "k")), ())
        true = Expr("literal", result_type="Bool", nullable=False, value=True)

        def branch(alias, key="k", cutoff=0):
            scan = Scan(alias, "t", tuple(ScanColumn(k, alias + k) for k in ("x", "k")), None, None)
            flag = Expr("gt", (Expr("column", column=alias + key),
                               Expr("literal", result_type="Int32", nullable=False, value=cutoff)))
            columns = (Projection(alias + "key", flag), Projection(alias + "arg", Expr("column", column=alias + "x")))
            return scan, Project(alias + "map", scan.id, columns, False)

        detail = branch("a")
        carried = tuple(Projection(c.output, Expr("column", column=c.output)) for c in detail[-1].columns)
        maximum = Expr("window_max", result_type="Int32", nullable=True, window_input="aarg", partition_by=("akey",))
        window = Project("window", "amap", (*carried, Projection("v", maximum)), False, True)
        before = Snapshot((table,), Plan((*detail, window), "window", ("aarg", "v"), ()))
        trait = AggregateTrait("barg", "max", "v", "Int32", True, False, False)
        group = Aggregate("g", "bmap", ("bkey",), (trait,), "undefined", False)
        for key, threshold, nulls in (("k", 0, True), ("k", 1, True), ("x", 0, True), ("k", 0, False)):
            with self.subTest(key=key, threshold=threshold, nulls=nulls):
                copy = branch("b", key, threshold)
                join = Join("attach", "amap", "g", "inner", (JoinKey("akey", "bkey", nulls),), true)
                after = Snapshot((table,), Plan((*detail, *copy, group, join), join.id, ("aarg", "v"), ()))
                matched = key == "k" and threshold == 0 and nulls
                proof = proven_observation(before, after, before_evaluation=True, row_bound=10**18,
                                           schemas=(ValidatedPlan(before).schemas, ValidatedPlan(after).schemas))
                self.assertEqual(proof, "bag" if matched else None)
                raw = build_logical_kernel_problem_for_tests(before, after, 2, 5000)
                self.assertEqual(solve(raw, SOLVER, 2, 5000).status, "VERIFIED_BOUNDED" if matched else "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_partition_max_over_copied_outer_join_checks_both_ports(self):
        table = Table("t", tuple(Column(k, "Int32", True) for k in ("k", "x", "unused")), ())
        true = Expr("literal", result_type="Bool", nullable=False, value=True)

        def joined(a, b, *, pruned, kind="left", right="k", nulls=False, predicate=true):
            def read(alias):
                fields = ("k", "x") if pruned else ("k", "x", "unused")
                return Scan(alias, table.name, tuple(ScanColumn(k, alias + k) for k in fields), None, None)
            return read(a), read(b), Join(a + b, a, b, kind, (JoinKey(a + "k", b + right, nulls),), predicate)

        detail = joined("a", "b", pruned=False)
        carried = tuple(Projection(c.output, Expr("column", column=c.output)) for n in detail[:2] for c in n.columns)
        maximum = Expr("window_max", result_type="Int32", nullable=True, window_input="ax", partition_by=("bx",))
        window = Project("window", "ab", (*carried, Projection("v", maximum)), False, True)
        before = Snapshot((table,), Plan((*detail, window), "window", ("ax", "v"), ()))

        def attach(*, arg="cx", match_nulls=True, **changes):
            copied = joined("c", "d", pruned=True, **changes)
            trait = AggregateTrait(arg, "max", "v", "Int32", True, False, False)
            group = Aggregate("g", "cd", ("dx",), (trait,), "undefined", False)
            lookup = Join("attach", "ab", "g", "inner", (JoinKey("bx", "dx", match_nulls),), true)
            return Snapshot((table,), Plan((*detail, *copied, group, lookup), lookup.id, ("ax", "v"), ()))

        for change in ({}, {"arg": "dx"}, {"match_nulls": False}, {"kind": "inner"},
                       {"right": "x"}, {"nulls": True}, {"predicate": replace(true, value=False)}):
            with self.subTest(change=change):
                after = attach(**change)
                proof = proven_observation(before, after, before_evaluation=True, row_bound=10**18,
                                           schemas=(ValidatedPlan(before).schemas, ValidatedPlan(after).schemas))
                self.assertEqual(proof, None if change else "bag")
                raw = build_logical_kernel_problem_for_tests(before, after, 2, 5000)
                self.assertIsNone(raw.proof_method)
                self.assertEqual(solve(raw, SOLVER, 2, 5000).status, "COUNTEREXAMPLE" if change else "VERIFIED_BOUNDED")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_partition_count_over_separately_pruned_scans(self):
        table = Table("t", (Column("k", "Decimal(10,0)", False), Column("v", "Int64", True)), ())
        true = Expr("literal", result_type="Bool", nullable=False, value=True)
        unit = Expr("void", result_type="Void", nullable=False)
        scan = Scan("scan", table.name, (ScanColumn("k", "k"), ScanColumn("v", "v")), None, None)
        key = Projection("k", Expr("column", column="k"))
        detail = replace(scan, columns=scan.columns[:1])

        def direct(star):
            arg = Projection("arg", unit if star else Expr("column", column="v"))
            inputs = Project("map", scan.id, (key, arg), False)
            expr = Expr("window_count", result_type="Uint64", nullable=False, window_input="arg", partition_by=("k",))
            window = Project("window", inputs.id, (key, Projection("arg", Expr("column", column="arg")),
                                                   Projection("n", expr)), False, True)
            result = Project("out", window.id, (key, Projection("n", Expr("column", column="n"))), False)
            return Snapshot((table,), Plan((scan, inputs, window, result), result.id, ("k", "n"), ()))

        def joined(star, identity):
            other = replace(scan, id="other", columns=(ScanColumn("k", "g"), ScanColumn("v", "v")))
            arg = Projection("a", unit if star else Expr("column", column="v"))
            inputs = Project("map", other.id, (Projection("g", Expr("column", column="g")), arg), False)
            trait = AggregateTrait("a", "count", "n", "Uint64", False, False, False)
            group = Aggregate("group", inputs.id, ("g",), (trait,), "undefined", False)
            join = Join("attach", detail.id, group.id, "inner", (JoinKey("k", "g", identity),), true)
            return Snapshot((table,), Plan((detail, other, inputs, group, join), join.id, ("k", "n"), ()))

        for star in (True, False):
            for same, identity in ((True, True), (False, True), (True, False)):
                with self.subTest(star=star, same=same, identity=identity):
                    left, right = direct(star), joined(star == same, identity)
                    proof = proven_observation(left, right, before_evaluation=True, row_bound=10**18,
                                               schemas=(ValidatedPlan(left).schemas, ValidatedPlan(right).schemas))
                    self.assertEqual(proof, "bag" if same and identity else None)
                    raw = build_logical_kernel_problem_for_tests(left, right, 2, 5000)
                    self.assertIsNone(raw.proof_method)
                    result = solve(raw, SOLVER, 2, 5000)
                    self.assertEqual(result.status, "VERIFIED_BOUNDED" if same and identity else "COUNTEREXAMPLE")
                    if not identity:
                        self.assertIn(decimal.NAN, [r["k"] for r in result.witness["t"]])

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_partition_aggregate_join_preserves_duplicates_and_null_groups(self):
        raw = window_sum_spec()
        raw["schema"]["tables"][0]["columns"][1].update(type="String", nullable=True)
        project = raw["plan"]["nodes"][-1]
        project["op"] = "logical_window"
        project["columns"][-1]["expression"] = project["columns"][-1]["expression"]["left"]
        base = parse_snapshot(raw)
        scan, grouped, window = base.plan.nodes
        aliases = Project("aliases", grouped.id, tuple(
            Projection("r." + name, Expr("column", column=name)) for name in ("item", "class", "group_total")), False)
        key = JoinKey("class", "r.class", equal_nulls=True)
        true = Expr("literal", result_type="Bool", nullable=False, value=True)
        join = Join("attach", grouped.id, "partition", "inner", (key,), true)

        for fn in ("sum", "avg"):
            expr = replace(window.columns[-1].expression, kind="window_" + fn)
            win = replace(window, columns=(*window.columns[:-1], Projection("window_total", expr)))
            before = replace(base, plan=replace(base.plan, nodes=(scan, grouped, win)))
            state = AverageStateType(expr.result_type, "Uint64", True) if fn == "avg" else None
            trait = AggregateTrait("r.group_total", fn, "window_total", expr.result_type, True, False, False, state)
            partition = Aggregate("partition", aliases.id, ("r.class",), (trait,), "undefined", False)
            for label, group, attachment, status in (
                ("same", partition, join, "VERIFIED_BOUNDED"),
                ("opposite port", partition, replace(join, left=join.right, right=join.left,
                                                     keys=(JoinKey("r.class", "class", equal_nulls=True),)), "VERIFIED_BOUNDED"),
                ("lose NULL class", partition, replace(join, keys=(replace(key, equal_nulls=False),)), "COUNTEREXAMPLE"),
                ("other partition", partition, replace(join, keys=(replace(key, left="item"),)), "COUNTEREXAMPLE"),
                ("incomplete key", replace(partition, keys=("r.class", "r.item")), join, "COUNTEREXAMPLE"),
            ):
                with self.subTest(fn=fn, case=label):
                    after = replace(base, plan=replace(base.plan, root=join.id, nodes=(scan, grouped, aliases, group, attachment)))
                    schemas = ValidatedPlan(before).schemas, ValidatedPlan(after).schemas
                    for bound in (2, 10**18, 2**64):
                        expected = "bag" if status == "VERIFIED_BOUNDED" and (fn == "sum" or bound < 2**64) else None
                        proof = proven_observation(before, after, before_evaluation=True, row_bound=bound, schemas=schemas)
                        self.assertEqual(proof, expected)
                    raw_problem = build_logical_kernel_problem_for_tests(before, after, 2, 5000)
                    self.assertIsNone(raw_problem.proof_method)
                    self.assertEqual(solve(raw_problem, SOLVER, 2, 5000).status, status)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_reversed_outer_join_keeps_the_preserved_side_and_column_roles(self):
        base = _snapshot(kind="right", unique=False)
        # Both preserved-side variants must present the same client schema.
        base = replace(base, tables=tuple(replace(t, columns=(Column("k", "Int64", True),)) for t in base.tables))
        left, right, join = base.plan.nodes
        for kind, expected in (("left", "VERIFIED_BOUNDED"), ("right", "COUNTEREXAMPLE"),
                               ("full", "COUNTEREXAMPLE")):
            with self.subTest(kind=kind):
                swapped = replace(join, kind=kind, left=right.id, right=left.id, keys=(JoinKey("R.k", "L.k"),))
                after = replace(base, plan=replace(base.plan, nodes=(right, left, swapped)))
                self.assert_agrees_with_rows(base, after, expected)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_outer_sum_uses_live_rows_and_preserves_null_matches(self):
        tables = (
            Table("a", (Column("k", "Int64", True), Column("v", "Decimal(34,0)", True)), ()),
            Table("b", (Column("k", "Int64", True),), ()),
        )
        a = Scan("a", "a", (ScanColumn("k", "a.k"), ScanColumn("v", "v")), None, None)
        b = Scan("b", "b", (ScanColumn("k", "b.k"),), None, None)
        truth = Expr("literal", result_type="Bool", nullable=False, value=True)
        trait = AggregateTrait("v", "sum", "s", "Decimal(35,0)", True, False, False)
        total = Aggregate("total", "pairs", (), (trait,), "undefined", False)

        def plan(kind, left, right, equal_nulls=False):
            key = JoinKey(left.id + ".k", right.id + ".k", equal_nulls)
            pairs = Join("pairs", left.id, right.id, kind, (key,), truth)
            return Snapshot(tables, Plan((left, right, pairs, total), total.id, ("s",), ()))

        for kind, swapped in (("left", "right"), ("full", "full"), ("exclusion", "exclusion")):
            initial = plan(kind, a, b)
            # Ten signed Decimal(34,0) values always fit in Decimal(35,0).
            # Two left rows can supply ten values with five matches
            # each. In EXCLUSION, only unmatched left rows contribute.
            safe_width = 10 if kind == "exclusion" else 5
            # With no more than 10**18 matches per row, a finite
            # absolute sum of 10**17 reaches the exact saturation
            # boundary. EXCLUSION can only pass each value once.
            cap = decimal.INF if kind == "exclusion" else 10**17
            for amount in (cap, cap + 1):
                bound = TableRowBounds(10**18, {}, decimal_abs_sums={("a", "v"): amount})
                proof = build_transformation_pair_problem(
                    initial, plan(swapped, b, a), bound, observation_snapshot=initial, structural_only=True)
                self.assertEqual(proof is not None, amount == cap)
            for equal_nulls in (False, True):
                final = plan(swapped, b, a, equal_nulls)
                with self.subTest(kind=kind, null_safe=equal_nulls):
                    for n in (safe_width, safe_width + 1):
                        caps = {"a": n} if kind == "exclusion" else {"a": 2, "b": n}
                        bound = TableRowBounds(10**18, caps)
                        proof = build_transformation_pair_problem(
                            initial, final, bound, observation_snapshot=initial, structural_only=True)
                        self.assertEqual(proof is not None, n == safe_width and not equal_nulls)
                    explicit = build_logical_kernel_problem_for_tests(initial, final, 2, 5000)
                    self.assertIsNone(explicit.proof_method)
                    expected = "COUNTEREXAMPLE" if equal_nulls else "VERIFIED_BOUNDED"
                    self.assertEqual(solve(explicit, SOLVER, 2, 5000).status, expected)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_strict_filter_moves_one_level_through_nested_outer_joins(self):
        tables = tuple(Table(t, (Column("k", "Int64", True),), ()) for t in ("a", "b", "c"))
        scans = tuple(Scan(t.name, t.name, (ScanColumn("k", t.name),), None, None) for t in tables)
        true = Expr("literal", result_type="Bool", nullable=False, value=True)
        inside = Join("inside", "b", "c", "left", (JoinKey("b", "c", True),), true)
        outside = Join("outside", "a", inside.id, "left", (JoinKey("a", "b", True),), true)
        key = Expr("column", column="c")
        one = Expr("literal", result_type="Int64", nullable=False, value=1)
        strict = Expr("eq", (key, one))
        allows_missing = Expr("not", (Expr("exists", (key,)),))
        for predicate, expected in ((strict, "VERIFIED_BOUNDED"), (allows_missing, "COUNTEREXAMPLE")):
            with self.subTest(predicate=predicate.kind):
                selected = Filter("selected", outside.id, predicate)
                early = replace(selected, input=inside.id)
                pushed = replace(outside, right=early.id, kind="inner")
                output = ("a", "b", "c")
                before = Snapshot(tables, Plan((*scans, inside, outside, selected), selected.id, output, ()))
                after = Snapshot(tables, Plan((*scans, inside, early, pushed), pushed.id, output, ()))
                for source, target in ((before, after), (after, before)):
                    proof = build_transformation_pair_problem(source, target, 10**18, observation_snapshot=source,
                                                              structural_only=True)
                    self.assertEqual(proof is not None, expected == "VERIFIED_BOUNDED")
                explicit = build_logical_kernel_problem_for_tests(before, after, 2, 5000)
                self.assertEqual(solve(explicit, SOLVER, 2, 5000).status, expected)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_only_a_preserved_outer_join_filter_moves_past_null_padding(self):
        tables = tuple(Table(name, (Column("k", "Int64", True), Column("v", "Int64", True)), ())
                       for name in ("a", "b"))
        scans = tuple(Scan(t.name, t.name, (ScanColumn("k", t.name), ScanColumn("v", t.name + ".v")),
                           None, None) for t in tables)
        join = Join("j", "a", "b", "left", (JoinKey("a", "b"),),
                    Expr("literal", result_type="Bool", nullable=False, value=True))
        value = Expr("column", column="a.v")
        zero = Expr("literal", result_type="Int64", value=0, nullable=False)
        coalesce = Expr("if_present", (value, Expr("bound", depth=0), zero), result_type="Int64", nullable=False)
        exists = Expr("exists", (value,))
        for test in (exists, Expr("not", (exists,)), Expr("lte", (coalesce, zero))):
            for kind in ("left", "right", "full"):
                with self.subTest(condition=test.kind, kind=kind):
                    target = replace(join, kind=kind)
                    late = Filter("selected", target.id, test)
                    early = replace(late, input=target.left)
                    output = ("a", "a.v", "b", "b.v")
                    before = Snapshot(tables, Plan((*scans, target, late), late.id, output, ()))
                    after = Snapshot(tables, Plan((*scans, early, replace(target, left=early.id)), target.id, output, ()))
                    proof = build_transformation_pair_problem(before, after, 10**18, observation_snapshot=before,
                                                              structural_only=True)
                    self.assertEqual(proof is not None, kind == "left")
                    explicit = build_logical_kernel_problem_for_tests(before, after, 2, 5000)
                    expected = "VERIFIED_BOUNDED" if kind == "left" else "COUNTEREXAMPLE"
                    self.assertEqual(solve(explicit, SOLVER, 2, 5000).status, expected)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_coalesce_follows_only_a_present_join_key(self):
        # COALESCE(a, -1) < 0 and COALESCE(b, 1) < 0 agree when a = b.
        # Two matching NULLs would select opposite defaults.
        tables = tuple(Table(name, (Column("k", "Int64", True), Column("v", "Int64", True)), ())
                       for name in ("a", "b"))
        scans = tuple(Scan(t.name, t.name, (ScanColumn("k", t.name), ScanColumn("v", t.name + ".v")),
                           None, None) for t in tables)

        def below_zero(column, default):
            fallback = Expr("literal", result_type="Int64", nullable=False, value=default)
            coalesce = Expr("if_present", (Expr("column", column=column), Expr("bound", depth=0), fallback),
                            result_type="Int64", nullable=False)
            return Expr("lt", (coalesce, replace(fallback, value=0)))

        for null_safe, field, expected in ((False, "b", "VERIFIED_BOUNDED"),
                                           (True, "b", "COUNTEREXAMPLE"),
                                           (False, "b.v", "COUNTEREXAMPLE")):
            with self.subTest(null_safe=null_safe, field=field):
                join = Join("j", "a", "b", "inner", (JoinKey("a", "b", null_safe),), below_zero("a", -1))
                pushed = Filter("early", "b", below_zero(field, 1))
                before = Snapshot(tables, Plan((*scans, join), "j", ("a", "b"), ()))
                after = Snapshot(tables, Plan((*scans, pushed, replace(join, right=pushed.id)), "j", ("a", "b"), ()))
                for source, target in ((before, after), (after, before)):
                    proof = build_transformation_pair_problem(source, target, 10**18, observation_snapshot=source,
                                                              structural_only=True)
                    self.assertEqual(proof is not None, expected == "VERIFIED_BOUNDED")
                explicit = build_logical_kernel_problem_for_tests(before, after, 2, 5000)
                self.assertEqual(solve(explicit, SOLVER, 2, 5000).status, expected)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_outer_join_keeps_on_and_where_separate(self):
        base = _snapshot(kind="left")
        left, right, join = base.plan.nodes
        pred = Expr("eq", args=(Expr("column", column="R.k"), Expr("literal", result_type="Int64", nullable=False, value=0)))
        on = replace(base, plan=replace(base.plan, nodes=(left, right, replace(join, predicate=pred))))
        where = Filter("selected", join.id, pred)
        filtered = replace(base, plan=replace(base.plan, root=where.id, nodes=(*base.plan.nodes, where)))
        self.assert_agrees_with_rows(on, on, "VERIFIED_BOUNDED")
        self.assert_agrees_with_rows(on, filtered, "COUNTEREXAMPLE")
        selected = replace(right, predicate=pred)
        for kind, expected in (("left", "VERIFIED_BOUNDED"), ("right", "COUNTEREXAMPLE"),
                               ("full", "COUNTEREXAMPLE")):
            with self.subTest(kind=kind):
                source = replace(base, plan=replace(base.plan, nodes=(left, right, replace(join, kind=kind, predicate=pred))))
                pushed = replace(base, plan=replace(base.plan, nodes=(left, selected, replace(join, kind=kind))))
                self.assert_agrees_with_rows(source, pushed, expected)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_comparisons_follow_only_preserved_rows_and_group_keys(self):
        base = _snapshot(kind="left", unique=False)
        left, right, join = base.plan.nodes
        zero = Expr("literal", result_type="Int64", nullable=False, value=0)
        for kind, field, expected in (("left", "L.k", "VERIFIED_BOUNDED"), ("right", "R.k", "VERIFIED_BOUNDED"),
                                      ("full", "L.k", "COUNTEREXAMPLE")):
            with self.subTest(kind=kind):
                pred = Expr("gt", args=(Expr("column", column=field), zero))
                joined = replace(join, kind=kind)
                early = replace(left, predicate=pred) if field == "L.k" else left
                other = replace(right, predicate=pred) if field == "R.k" else right
                pushed = replace(base, plan=replace(base.plan, nodes=(early, other, joined)))
                where = Filter("selected", joined.id, pred)
                after = replace(base, plan=replace(base.plan, nodes=(left, right, joined, where), root=where.id))
                self.assert_agrees_with_rows(pushed, after, expected)

        pred = Expr("gt", args=(Expr("column", column="L.k"), zero))
        count = AggregateTrait("L.k", "count", "n", "Uint64", False, False, False)
        group = Aggregate("counts", left.id, ("L.k",), (count,), "undefined", False)
        early = replace(base, plan=Plan((replace(left, predicate=pred), group), group.id, ("L.k", "n"), ()))
        where = Filter("selected", group.id, pred)
        late = replace(base, plan=Plan((left, group, where), where.id, early.plan.output, ()))
        self.assert_agrees_with_rows(early, late, "VERIFIED_BOUNDED")
        global_group = replace(group, keys=())
        before = replace(base, plan=Plan((replace(left, predicate=pred), global_group), group.id, ("n",), ()))
        where = replace(where, predicate=Expr("gt", args=(Expr("column", column="n"), replace(zero, result_type="Uint64"))))
        after = replace(base, plan=Plan((left, global_group, where), where.id, ("n",), ()))
        self.assert_agrees_with_rows(before, after, "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_constant_folding_uses_fixed_width_arithmetic(self):
        base = _snapshot()
        scan = base.plan.nodes[0]

        def literal(n):
            return Expr("literal", result_type="Int32", nullable=False, value=n)

        def project(expr):
            node = Project("p", scan.id, (Projection("v", expr),), False)
            return replace(base, plan=Plan((scan, node), node.id, ("v",), ()))

        addition = Expr("add", args=(literal(2**31 - 1), literal(1)), result_type="Int32", nullable=False)
        self.assert_agrees_with_rows(project(addition), project(literal(-2**31)), "VERIFIED_BOUNDED")
        self.assert_agrees_with_rows(project(addition), project(literal(0)), "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_key_headroom_does_not_assume_uniqueness(self):
        before, after = grouped_pair()
        state = AverageStateType("Double", "Uint64", False, "integral_double_v1", "Int64", 2)

        def average(snap, with_key):
            group = snap.plan.nodes[-1]
            trait = replace(group.aggregates[0], function="avg", output_type="Double", state=state)
            tables = tuple(replace(t, unique_keys=(UniqueKey(("k",), True),))
                           if t.name == "R" and with_key else t for t in snap.tables)
            return replace(snap, tables=tables, plan=replace(snap.plan, nodes=(
                *snap.plan.nodes[:-1], replace(group, aggregates=(trait,)))))

        for with_key, bound, expected in ((True, 2, "VERIFIED_BOUNDED"), (True, 3, "UNKNOWN"), (False, 2, "UNKNOWN")):
            left, right = average(before, with_key), average(after, with_key)
            problem = build_transformation_pair_problem(left, right, bound, 3000, observation_snapshot=left)
            self.assertEqual(solve(problem, SOLVER, bound, 3000).status, expected)

    def test_outer_rows_can_determine_unique_dimension_matches(self):
        source = _snapshot("left", unique=False)
        outer = source.plan.nodes[-1]
        dimension = Scan("dimension", "D", (ScanColumn("k", "D.k"),), None, None)
        join = Join("lookup", outer.id, dimension.id, "inner", (JoinKey("R.k", "D.k"),), outer.predicate)
        plan = sum_requiring_headroom((*source.plan.nodes, dimension, join))
        for unique, expected in ((True, "bag"), (False, None)):
            keys = (UniqueKey(("k",), False),) if unique else ()
            table = Table("D", (Column("k", "Int64", False),), keys)
            snapshot = replace(source, tables=(*source.tables, table), plan=plan)
            schemas = ValidatedPlan(snapshot).schemas
            with self.subTest(unique=unique):
                self.assertEqual(proven_observation(snapshot, snapshot, before_evaluation=True,
                                                    row_bound=10_000_000, schemas=(schemas, schemas)), expected)

    def test_subtotal_across_outer_lookup_requires_uniqueness_in_both_directions(self):
        key = Column("k", "Int64", True)
        details = Table("details", (key, Column("amount", "Decimal(16,0)", True)), ())
        read = Scan("details", details.name, (ScanColumn("k", "dk"), ScanColumn("amount", "a")), None, None)
        scan = Scan("keys", "keys", (ScanColumn("k", "k"),), None, None)
        dtype = "Decimal(35,0)"
        subtotal = Aggregate("subtotals", read.id, ("dk",),
                             (AggregateTrait("a", "sum", "s", dtype, True, False, False),), "undefined", False)
        truth = Expr("literal", result_type="Bool", nullable=False, value=True)
        zero = Expr("literal", result_type=dtype, nullable=False, value=decimal.Literal("finite", 0))
        value = Expr("if_present", (Expr("column", column="s"), Expr("bound", depth=0), zero), result_type=dtype, nullable=False)
        amount = Expr("sub", (value, zero), result_type=dtype, nullable=False)
        project = Project("amounts", "joined", (Projection("v", amount),), False)
        total = Aggregate("total", project.id, (), (AggregateTrait("v", "sum", "t", dtype, True, False, False),),
                          "undefined", False)
        cases = ((True, True, False, "bag"), (True, False, True, "bag"),
                 (True, True, True, None), (False, False, False, None))
        for side in ("left", "right"):
            for unique, distinct_nulls, raw, expected in cases:
                kept = Table("keys", (key,), (UniqueKey(("k",), distinct_nulls),) if unique else ())
                join = (Join("joined", scan.id, subtotal.id, side, (JoinKey("k", "dk", raw),), truth) if side == "left"
                        else Join("joined", subtotal.id, scan.id, side, (JoinKey("dk", "k", raw),), truth))
                snap = Snapshot((kept, details), Plan((scan, read, subtotal, join, project, total), total.id, ("t",), ()))
                schemas = ValidatedPlan(snap).schemas
                with self.subTest(side=side, unique=unique, distinct_nulls=distinct_nulls, raw=raw):
                    self.assertEqual(proven_observation(snap, snap, before_evaluation=True, row_bound=10**14,
                                                        schemas=(schemas, schemas)), expected)

    def test_outer_lookup_bounds_require_unique_matches_under_the_join_null_policy(self):
        bound = 10**10
        for side in ("left", "right"):
            base = _snapshot(side, unique=False)
            a, b, join = base.plan.nodes
            cases = ((True, True, True, None), (True, False, True, "bag"),
                     (True, True, False, "bag"), (False, False, False, None))
            for unique, distinct_nulls, raw, expected in cases:
                dims = (UniqueKey(("k",), distinct_nulls),) if unique else ()
                tables = tuple(replace(t, columns=(Column("k", "Int64", True),),
                                       unique_keys=dims if t.name == ("R" if side == "left" else "L") else ()) for t in base.tables)
                edge = replace(join, keys=(replace(join.keys[0], equal_nulls=raw),))
                snap = Snapshot(tables, sum_requiring_headroom((a, b, edge)))
                schemas = ValidatedPlan(snap).schemas
                with self.subTest(side=side, unique=unique, distinct_nulls=distinct_nulls, raw=raw):
                    self.assertEqual(proven_observation(snap, snap, before_evaluation=True, row_bound=bound,
                                                        schemas=(schemas, schemas)), expected)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_removing_an_unobserved_outer_lookup_requires_one_match(self):
        for side in ("left", "right"):
            base = _snapshot(side, unique=False)
            a, b, join = base.plan.nodes
            kept, probe = (a, b) if side == "left" else (b, a)
            for unique in (False, True):
                keys = (UniqueKey(("k",), False),) if unique else ()
                tables = tuple(replace(t, unique_keys=keys) if t.name == probe.table else t for t in base.tables)
                before = Snapshot(tables, replace(base.plan, output=(kept.columns[0].output,)))
                after = Snapshot(tables, Plan((kept,), kept.id, before.plan.output, ()))
                schemas = (ValidatedPlan(before).schemas, ValidatedPlan(after).schemas)
                with self.subTest(side=side, unique=unique):
                    self.assertEqual(proven_observation(before, after, before_evaluation=True, schemas=schemas),
                                     "bag" if unique else None)
                    problem = build_logical_kernel_problem_for_tests(before, after, 2, 4000)
                    self.assertEqual(solve(problem, SOLVER, 2, 4000).status, "VERIFIED_BOUNDED" if unique else "COUNTEREXAMPLE")
            # The match predicate remains observable when the lookup supplies a result.
            live = replace(before, plan=replace(before.plan, output=(probe.columns[0].output,)))
            never = replace(join, predicate=replace(join.predicate, value=False))
            changed = replace(live, plan=replace(live.plan, nodes=(a, b, never)))
            schemas = (ValidatedPlan(live).schemas, ValidatedPlan(changed).schemas)
            self.assertIsNone(proven_observation(live, changed, before_evaluation=True, schemas=schemas))
            problem = build_logical_kernel_problem_for_tests(live, changed, 2, 4000)
            self.assertEqual(solve(problem, SOLVER, 2, 4000).status, "COUNTEREXAMPLE")

    def test_two_independent_rows_can_fix_a_composite_dimension_key(self):
        base = _snapshot(unique=False)
        a, b, join = base.plan.nodes
        product = replace(join, kind="cross", keys=())
        fields = (Column("a", "Int64", False), Column("b", "Int64", False))
        dimension = Table("D", fields, (UniqueKey(("a", "b"), False),))
        scan = Scan("d", dimension.name, tuple(ScanColumn(c.name, c.name) for c in fields), None, None)
        keys = (JoinKey("L.k", "a"), JoinKey("R.k", "b"))
        for count in (1, 2):
            lookup = Join("lookup", product.id, scan.id, "inner", keys[:count], join.predicate)
            snap = Snapshot((*base.tables, dimension), sum_requiring_headroom((a, b, product, scan, lookup)))
            schemas = ValidatedPlan(snap).schemas
            self.assertEqual(proven_observation(snap, snap, before_evaluation=True, row_bound=10**9, schemas=(schemas, schemas)),
                             "bag" if count == 2 else None)

    def test_count_after_join_preserves_uint64_wrap(self):
        before, after = grouped_pair()
        schemas = (ValidatedPlan(before).schemas, ValidatedPlan(after).schemas)
        # A many-to-many group may have over 2**64 contributing rows.
        self.assertEqual(proven_observation(before, after, before_evaluation=True,
                                            row_bound=2**40, schemas=schemas), "bag")
        group = after.plan.nodes[-1]
        changed = replace(group, aggregates=(replace(group.aggregates[0], distinct=True),))
        after = replace(after, plan=replace(after.plan, nodes=(*after.plan.nodes[:-1], changed)))
        self.assertIsNone(proven_observation(before, after, before_evaluation=True, row_bound=2**40,
                                             schemas=(schemas[0], ValidatedPlan(after).schemas)))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_closed_membership_preserves_all_three_projected_values(self):
        for nullable_needle, nullable_item in ((False, True), (True, False), (True, True)):
            raw = _in_snapshot(lookup_nullable=nullable_needle, output_nullable=nullable_item)
            descriptor, = raw["plan"]["subplans"]
            descriptor["nullable"] = True
            raw["plan"]["nodes"][-1] = {
                "id": "main_filter", "op": "project", "input": "outer_scan", "ordered": False,
                "columns": [{"output": "result", "expression": {"kind": "column", "column": descriptor["binding"]}}]}
            raw["plan"]["output"] = ["result"]
            before = parse_snapshot(raw)
            validated = ValidatedPlan(before)
            after, = membership_values(validated, 2**64 - 1)
            self.assertFalse(list(membership_values(validated, 2**64)))

            def check(nodes, status):
                candidate = replace(after, plan=replace(after.plan, nodes=tuple(nodes)))
                problem = build_logical_kernel_problem_for_tests(before, candidate, 2, 5000)
                self.assertEqual(solve(problem, SOLVER, 2, 5000).status, status)

            check(after.plan.nodes, "VERIFIED_BOUNDED")
            group = next(n for n in after.plan.nodes if isinstance(n, Aggregate) and not n.keys)
            present, total = group.aggregates
            if nullable_item:
                # Counting a constant for both makes a NULL in the RHS invisible.
                changed = replace(group, aggregates=(replace(present, input=total.input), total))
                check([changed if n == group else n for n in after.plan.nodes], "COUNTEREXAMPLE")
            if nullable_needle:
                # Treating the RHS as nonempty changes NULL IN an empty relation.
                value = next(n for n in after.plan.nodes if isinstance(n, Project)
                             and any(p.output == descriptor["binding"] for p in n.columns))
                binding = value.columns[-1]
                hit, nullable = binding.expression.args
                unknown, null = nullable.args
                rhs_null, conditional = unknown.args
                unsafe_unknown = Expr("or", (rhs_null, conditional.args[0]))
                changed = replace(binding, expression=Expr("or", (hit, Expr("and", (unsafe_unknown, null)))))
                project = replace(value, columns=(*value.columns[:-1], changed))
                check([project if n == value else n for n in after.plan.nodes], "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_correlated_membership_checks_presence_per_parameter_tuple(self):
        raw = _in_snapshot(lookup_nullable=True, output_nullable=True)
        for table, scan, field in zip(raw["schema"]["tables"], raw["plan"]["nodes"], ("outer.p", "inner.p")):
            table["columns"].append({"name": "p", "type": "Int32", "nullable": True})
            scan["columns"].append({"source": "p", "output": field})
        sub, = raw["plan"]["subplans"]
        sub.update(nullable=True, dependencies=["outer.p"])
        outer = {"kind": "column", "column": "outer.p"}
        inner = {"kind": "column", "column": "inner.p"}
        sub["predicate"] = {"kind": "or", "args": [
            {"kind": "not", "arg": {"kind": "exists", "arg": outer}},
            {"kind": "lt", "left": outer, "right": inner},
        ]}
        sub["element"] = {"kind": "add", "left": {"kind": "column", "column": "inner.k"}, "right": outer,
                          "type": "Int32", "nullable": True}
        raw["plan"]["nodes"][-1] = {
            "id": "main_filter", "op": "project", "input": "outer_scan", "ordered": False,
            "columns": [{"output": "result", "expression": {"kind": "column", "column": sub["binding"]}}]}
        raw["plan"]["output"] = ["result"]
        before = parse_snapshot(raw)
        after, = membership_values(ValidatedPlan(before), 2)

        def verify_rows(candidate):
            problem = build_logical_kernel_problem_for_tests(before, candidate, 2, 5000)
            return solve(problem, SOLVER, 2, 5000).status

        self.assertEqual(verify_rows(after), "VERIFIED_BOUNDED")
        # A NULL parameter may still select a nonempty RHS containing NULL.
        stats = next(n for n in after.plan.nodes if isinstance(n, Join) and n.kind == "left" and all(k.equal_nulls for k in n.keys))
        wrong = replace(stats, keys=tuple(replace(k, equal_nulls=False) for k in stats.keys))
        changed = tuple(wrong if n == stats else n for n in after.plan.nodes)
        self.assertEqual(verify_rows(replace(after, plan=replace(after.plan, nodes=changed))), "COUNTEREXAMPLE")
        # Using the stored member in place of its per-row expression can change a match.
        elements = next(n for n in after.plan.nodes if isinstance(n, Project) and any(c.expression.kind == "add" for c in n.columns))
        stored = tuple(replace(c, expression=Expr("column", column="inner.k")) if c.expression.kind == "add" else c for c in elements.columns)
        changed = tuple(replace(n, columns=stored) if n == elements else n for n in after.plan.nodes)
        self.assertEqual(verify_rows(replace(after, plan=replace(after.plan, nodes=changed))), "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_strict_exists_keys_reject_null_even_when_the_lookup_is_null_safe(self):
        source = parse_snapshot(_exists_snapshot(repeat_binding=True))
        sub, = source.plan.subplans
        after, = domain_exists_probes(ValidatedPlan(source), inner_keys=True)

        def check(candidate, expected):
            proof = correlated_bag_observation(ValidatedPlan(source), ValidatedPlan(candidate), 10**18)
            self.assertEqual(proof, "bag" if expected == "VERIFIED_BOUNDED" else None)
            problem = build_logical_kernel_problem_for_tests(source, candidate, 2, 5000)
            self.assertEqual(solve(problem, SOLVER, 2, 5000).status, expected)

        check(after, "VERIFIED_BOUNDED")
        # Dropping k = k admits a NULL parameter whenever the inner input
        # contains NULL. The NULL-safe lookup can now return a spurious hit.
        true = Expr("literal", result_type="Bool", nullable=False, value=True)
        nodes = tuple(replace(n, predicate=true) if isinstance(n, Filter) and n.input == sub.root else n
                      for n in after.plan.nodes)
        check(replace(after, plan=replace(after.plan, nodes=nodes)), "COUNTEREXAMPLE")
        for predicate in (replace(sub.predicate, null_safe=True), Expr("or", (sub.predicate, true))):
            altered = replace(source, plan=replace(source.plan, subplans=(replace(sub, predicate=predicate),)))
            self.assertFalse(list(domain_exists_probes(ValidatedPlan(altered), inner_keys=True)))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_correlated_membership_uses_only_complete_inner_keys(self):
        raw = _in_snapshot(lookup_nullable=True, output_nullable=True)
        table = raw["schema"]["tables"][1]
        table["columns"].append({"name": "p", "type": "Int32", "nullable": True})
        raw["plan"]["nodes"][1]["columns"].append({"source": "p", "output": "inner.p"})
        sub, = raw["plan"]["subplans"]
        sub.update(nullable=True, dependencies=["outer.k"])
        outer = {"kind": "column", "column": "outer.k"}
        inner = {"kind": "column", "column": "inner.p"}
        sub["predicate"] = {"kind": "eq", "left": outer, "right": inner}
        raw["plan"]["nodes"][-1] = {
            "id": "main_filter", "op": "project", "input": "outer_scan", "ordered": False,
            "columns": [{"output": "result", "expression": {"kind": "column", "column": sub["binding"]}}]}
        raw["plan"]["output"] = ["result"]
        source = parse_snapshot(raw)
        validated = ValidatedPlan(source)
        target, = membership_values(validated, 10**18, inner_keys=True)
        self.assertEqual(correlated_bag_observation(validated, ValidatedPlan(target), 10**18), "bag")
        self.assertFalse(list(membership_values(validated, 2**64, inner_keys=True)))
        problem = build_logical_kernel_problem_for_tests(source, target, 2, 5000)
        self.assertEqual(solve(problem, SOLVER, 2, 5000).status, "VERIFIED_BOUNDED")
        sub["predicate"]["kind"] = "lt"
        self.assertFalse(list(membership_values(ValidatedPlan(parse_snapshot(raw)), 2, inner_keys=True)))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_projected_exists_keeps_unmatched_and_duplicate_outer_rows(self):
        before = parse_snapshot(_exists_snapshot())
        sub, = before.plan.subplans
        x = Expr("column", column="outer.x")
        # A NULL parameter can match a row. Reattaching that parameter requires
        # null-safe equality even though the body uses ordinary SQL comparison.
        predicate = Expr("or", (Expr("not", (Expr("exists", (x,)),)),
                                Expr("lt", (x, Expr("column", column="inner.x")))))
        sub = replace(sub, predicate=predicate)
        old = before.plan.node_map()[sub.consumers[0]]
        hit = Expr("column", column=sub.binding)
        consumer = Project(old.id, old.input, (Projection("x", x), Projection("hit", hit),
                                               Projection("miss", Expr("not", (hit,)))), False)
        before = replace(before, plan=replace(before.plan, subplans=(sub,), output=("x", "hit", "miss"),
                                              nodes=tuple(consumer if n == old else n for n in before.plan.nodes)))
        after, = domain_exists_probes(ValidatedPlan(before))

        def check(candidate, status):
            problem = build_logical_kernel_problem_for_tests(before, candidate, 2, 5000)
            self.assertEqual(solve(problem, SOLVER, 2, 5000).status, status)

        check(after, "VERIFIED_BOUNDED")
        nodes = after.plan.node_map()
        attach = next(n for n in nodes.values() if isinstance(n, Join) and n.kind == "left")
        for changed in (replace(attach, kind="inner"), replace(attach, keys=(replace(attach.keys[0], equal_nulls=False),))):
            check(replace(after, plan=replace(after.plan, nodes=tuple(changed if n == attach else n for n in nodes.values()))),
                  "COUNTEREXAMPLE")
        marked = nodes[attach.right]
        hits = nodes[marked.input]
        expanded = tuple(replace(n, input=hits.input) if n == marked else n for n in nodes.values() if n != hits)
        check(replace(after, plan=replace(after.plan, nodes=expanded)), "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_sibling_filter_can_combine_a_domain_and_a_direct_semijoin(self):
        source = parse_snapshot(_in_snapshot())
        outer, inner, selected = source.plan.nodes
        member, = source.plan.subplans
        extra = replace(inner, id="other", table="Other", columns=(ScanColumn("k", "other.k"),))
        tables = (*source.tables, replace(source.tables[1], name=extra.table))
        predicate = Expr("lt", (Expr("column", column="other.k"), Expr("column", column="outer.k")))
        absent = ExistsSubplan("found", extra.id, predicate, ("outer.k",), (selected.id,))
        test = Expr("not", (Expr("column", column=absent.binding),))
        both = replace(selected, predicate=Expr("and", (test, selected.predicate)))
        plan = replace(source.plan, nodes=(outer, inner, extra, both), subplans=(absent, member))
        initial = ValidatedPlan(replace(source, tables=tables, plan=plan))
        partial, = domain_exists_probes(initial, absent)
        direct = Join(selected.id, partial.plan.node_map()[selected.id].input, inner.id, "left_semi",
                      (JoinKey("outer.k", "inner.k"),), Expr("literal", result_type="Bool", value=True, nullable=False))
        nodes = tuple(direct if n.id == selected.id else n for n in partial.plan.nodes)
        after = replace(partial, plan=replace(partial.plan, nodes=nodes, subplans=()))
        changed = tuple(replace(n, kind="left_anti") if n == direct else n for n in nodes)
        bad = replace(after, plan=replace(after.plan, nodes=changed))
        self.check_bound_filter(initial, after, bad)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_sibling_memberships_retain_independent_nulls_and_sources(self):
        before = parse_snapshot(_in_snapshot(lookup_nullable=True, output_nullable=True))
        first = replace(before.plan.subplans[0], nullable=True)
        scan = before.plan.node_map()[first.root]
        second_scan = replace(scan, id="second", table="Second")
        second = replace(first, binding="another", root=second_scan.id)
        old = before.plan.node_map()[first.consumers[0]]
        project = Project(old.id, old.input, (Projection("x", Expr("column", column=first.binding)),
                                              Projection("y", Expr("column", column=second.binding))), False)
        nodes = (*[n for n in before.plan.nodes if n != old], second_scan, project)
        before = replace(before, tables=(*before.tables, replace(before.table_map()[scan.table], name="Second")),
                         plan=replace(before.plan, nodes=nodes, subplans=(first, second), output=("x", "y")))
        validated = ValidatedPlan(before)

        def inline(left, survivors):
            target = replace(left.snapshot, plan=replace(left.snapshot.plan, subplans=survivors))
            return (form.snapshot for form in sibling_probes(left, target, 10**18))

        def verdict(candidate):
            problem = build_logical_kernel_problem_for_tests(before, candidate, 1, 5000)
            self.assertIsNone(problem.proof_method)
            return solve(problem, SOLVER, 1, 5000).status

        partial, = inline(validated, (second,))
        self.assertEqual(partial.plan.subplans, (second,))
        self.assertEqual(verdict(partial), "VERIFIED_BOUNDED")
        first_step, after, extended = inline(validated, ())
        self.assertEqual(first_step, partial)
        self.assertEqual(verdict(after), "VERIFIED_BOUNDED")
        self.assertEqual(verdict(extended), "VERIFIED_BOUNDED")
        self.assertEqual(correlated_bag_observation(validated, ValidatedPlan(extended), 10**18), "bag")
        # The second set of probes can instead read the extended rows.
        domains = [n for n in extended.plan.nodes if isinstance(n, Aggregate) and not n.aggregates]
        self.assertEqual(sum(getattr(extended.plan.node_map()[n.input], "input", None) == old.input
                             for n in domains), 1)
        domains = [n for n in after.plan.nodes if isinstance(n, Aggregate) and not n.aggregates]
        # Both sets of lookup keys come directly from the original rows.
        self.assertEqual(sum(getattr(after.plan.node_map()[n.input], "input", None) == old.input
                             for n in domains), 2)
        for variant in (after, extended):
            output = variant.plan.node_map()[project.id]
            first_value, second_value = output.columns
            wrong = replace(output, columns=(first_value, replace(second_value, expression=first_value.expression)))
            corrupt = tuple(wrong if n == output else n for n in variant.plan.nodes)
            mutant = replace(variant, plan=replace(variant.plan, nodes=corrupt))
            self.assertIsNone(correlated_bag_observation(validated, ValidatedPlan(mutant), 10**18))
            self.assertEqual(verdict(mutant), "COUNTEREXAMPLE")
        # A sibling taking an arbitrary first value cannot be evaluated once
        # for all equal outer parameters.
        one = Expr("literal", result_type="Uint64", nullable=False, value=1)
        prefix = Limit("first_item", second_scan.id, one, None, "undefined")
        limited = replace(before, plan=replace(before.plan, nodes=(*nodes, prefix), subplans=(first, replace(second, root=prefix.id))))
        self.assertFalse(list(inline(ValidatedPlan(limited), ())))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_positive_membership_filter_never_matches_two_null_members(self):
        raw = _in_snapshot(lookup_nullable=True, output_nullable=True)
        sub, = raw["plan"]["subplans"]
        present = {"kind": "exists", "arg": {"kind": "column", "column": "outer.k"}}
        sub.update(nullable=True, dependencies=["outer.k"], predicate={"kind": "or", "args": [present, {"kind": "not", "arg": present}]})
        before = parse_snapshot(raw)
        after, = membership_values(ValidatedPlan(before), 2**64)
        probe = next(n for n in after.plan.nodes if isinstance(n, Join) and n.kind == "left_semi")
        # The parameter tuple is null-safe. SQL equality on the selected
        # member remains ordinary even when both operands are NULL.
        changed = replace(probe, keys=(*probe.keys[:-1], replace(probe.keys[-1], equal_nulls=True)))
        wrong = replace(after, plan=replace(after.plan, nodes=tuple(changed if n == probe else n for n in after.plan.nodes)))
        for candidate, status in ((after, "VERIFIED_BOUNDED"), (wrong, "COUNTEREXAMPLE")):
            problem = build_logical_kernel_problem_for_tests(before, candidate, 2, 5000)
            self.assertEqual(solve(problem, SOLVER, 2, 5000).status, status)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_capped_row_count_observes_existence_only_for_a_nonnull_input_and_positive_prefix(self):
        before = parse_snapshot(_in_snapshot(output_nullable=True))
        member, = before.plan.subplans
        call = ExistsSubplan(member.binding, member.root, None, (), member.consumers)
        site = before.plan.node_map()[member.consumers[0]]
        hit = Projection("hit", Expr("column", column=member.binding))
        result = Project(site.id, site.input, (hit,), False)
        scans = tuple(n for n in before.plan.nodes if n != site)
        before = replace(before, plan=replace(before.plan, nodes=(*scans, result), subplans=(call,), output=("hit",)))
        zero = Expr("literal", result_type="Uint64", nullable=False, value=0)
        one = replace(zero, value=1)
        prefix = Limit("prefix", member.root, one, None, "undefined")
        cols = Project("unit", prefix.id, (Projection("value", Expr("column", column=member.output.column)), Projection("unit", zero)), False)
        size = Aggregate("counts", cols.id, (), (AggregateTrait("unit", "count", "n", "Uint64", False, False, False),), "final", False)
        nonempty = Expr("not", (Expr("eq", (Expr("column", column="n"), zero)),))
        join = Join("attach", site.input, size.id, "cross", (), Expr("literal", result_type="Bool", nullable=False, value=True))
        out = replace(result, input=join.id, columns=(Projection("hit", nonempty),))
        true_schema = ValidatedPlan(before).schemas
        for limit, group, expected in (
                (prefix, size, True), (replace(prefix, count=replace(one, value=2)), size, True),
                (replace(prefix, offset=one), size, False), (replace(prefix, count=zero), size, False),
                (prefix, replace(size, aggregates=(replace(size.aggregates[0], input="value"),)), False)):
            after = replace(before, plan=replace(before.plan, nodes=(*scans, limit, cols, group, join, out), subplans=()))
            proof = proven_observation(before, after, before_evaluation=True, row_bound=10**18,
                                       schemas=(true_schema, ValidatedPlan(after).schemas), preserve_scan_order=False)
            self.assertEqual(proof is not None, expected)
            problem = build_logical_kernel_problem_for_tests(before, after, 2, 5000)
            self.assertIsNone(problem.proof_method)
            self.assertEqual(solve(problem, SOLVER, 2, 5000).status, "VERIFIED_BOUNDED" if expected else "COUNTEREXAMPLE")

        # Observing the actual count distinguishes LIMIT 1 from LIMIT 2.
        observe_size = replace(out, columns=(Projection("n", Expr("column", column="n")),))
        sizes = []
        for limit in (prefix, replace(prefix, count=replace(one, value=2))):
            sizes.append(replace(before, plan=replace(before.plan, output=("n",), subplans=(),
                                                      nodes=(*scans, limit, cols, size, join, observe_size))))
        schemas = tuple(ValidatedPlan(s).schemas for s in sizes)
        self.assertIsNone(proven_observation(*sizes, before_evaluation=True, row_bound=10**18, schemas=schemas))
        problem = build_logical_kernel_problem_for_tests(*sizes, 2, 5000)
        self.assertEqual(solve(problem, SOLVER, 2, 5000).status, "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_equivalent_membership_bags_at_all_consumers_of_a_shared_filter(self):
        raw = _in_snapshot()
        call = parse_snapshot(raw)
        joined = parse_snapshot(_lower_in_snapshot(raw, "left_semi"))
        count = AggregateTrait("outer.k", "count", "n", "Uint64", False, False, False)
        total = AggregateTrait("outer.k", "sum", "s", "Int64", True, False, False)
        one = Expr("literal", result_type="Uint64", nullable=False, value=1)

        def finish(snapshot, *, cap=False, predicate=None):
            root = snapshot.plan.root
            prefix = (Limit("first", root, one, None, "undefined"),) if cap else ()
            rows = Aggregate("counts", root, (), (count,), "intermediate", False)
            summed = Aggregate("sums", prefix[0].id if cap else root, (), (total,), "undefined", False)
            join = Join("both", rows.id, summed.id, "inner", (), Expr("literal", result_type="Bool", nullable=False, value=True))
            nodes = (*snapshot.plan.nodes, *prefix, rows, summed, join)
            if predicate:
                nodes = (*nodes, Filter("observed", join.id, predicate))
            return replace(snapshot, plan=replace(snapshot.plan, nodes=nodes, root=nodes[-1].id, output=("n", "s")))

        left, right = finish(call), finish(joined)

        def certificate(a, b):
            return grouped_boolean_observation(ValidatedPlan(a), ValidatedPlan(b), 10**18)

        def reference(a, b):
            p = build_logical_kernel_problem_for_tests(a, b, 2, 5000)
            self.assertIsNone(p.proof_method)
            return solve(p, SOLVER, 2, 5000).status

        self.assertEqual(certificate(left, right), "bag")
        self.assertEqual(reference(left, right), "VERIFIED_BOUNDED")
        # A filter above the aggregate changes the context even with the correct input.
        bigger = Expr("gt", (Expr("column", column="n"), one))
        after = finish(joined, predicate=bigger)
        self.assertIsNone(certificate(left, after))
        self.assertEqual(reference(left, after), "COUNTEREXAMPLE")
        # A matching context cannot excuse an incorrect subquery rewrite.
        after = finish(parse_snapshot(_lower_in_snapshot(raw, "left_anti")))
        self.assertIsNone(certificate(left, after))
        self.assertEqual(reference(left, after), "COUNTEREXAMPLE")
        # The second branch can observe whichever value arrives first.
        self.assertIsNone(certificate(finish(call, cap=True), finish(joined, cap=True)))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_decimal_parameter_domain_keeps_required_nan_matches(self):
        for negated in (False, True):
            data = _exists_snapshot(negate=negated)
            for column in data["schema"]["tables"][0]["columns"]:
                column.update(type="Decimal(10,0)", nullable=False)
            sub, = data["plan"]["subplans"]
            sub["predicate"] = {"kind": "not", "arg": sub["predicate"]}
            before = parse_snapshot(data)
            after, = domain_exists_probes(ValidatedPlan(before))
            attach = next(n for n in after.plan.nodes if isinstance(n, Join) and n.kind.startswith("left_"))
            key, = attach.keys
            self.assertTrue(key.equal_nulls)
            for identity in (True, False):
                changed = replace(attach, keys=(replace(key, equal_nulls=identity),))
                nodes = tuple(changed if n == attach else n for n in after.plan.nodes)
                candidate = replace(after, plan=replace(after.plan, nodes=nodes))
                proof = correlated_bag_observation(ValidatedPlan(before), ValidatedPlan(candidate), 10**18)
                self.assertEqual(proof, "bag" if identity else None)
                raw = build_logical_kernel_problem_for_tests(before, candidate, 1, 5000)
                result = solve(raw, SOLVER, 1, 5000)
                self.assertEqual(result.status, "VERIFIED_BOUNDED" if identity else "COUNTEREXAMPLE")
                if not identity:
                    self.assertEqual(result.witness["A"][0]["x"], decimal.NAN)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_parameter_domains_match_row_invocations_and_retain_nulls(self):
        def admits_null_or_less(outer, inner):
            parameter = Expr("column", column=outer)
            return Expr("or", (Expr("not", (Expr("exists", (parameter,)),)),
                               Expr("lt", (parameter, Expr("column", column=inner)))))

        def check(before, after, status):
            problem = build_logical_kernel_problem_for_tests(before, after, 2, 5000)
            self.assertEqual(solve(problem, SOLVER, 2, 5000).status, status)

        for negated in (False, True):
            before = parse_snapshot(_exists_snapshot(negate=negated))
            sub, = before.plan.subplans
            sub = replace(sub, predicate=admits_null_or_less("outer.x", "inner.x"))
            before = replace(before, plan=replace(before.plan, subplans=(sub,)))
            after, = domain_exists_probes(ValidatedPlan(before))
            check(before, after, "VERIFIED_BOUNDED")
            attach = next(n for n in after.plan.nodes if isinstance(n, Join) and n.kind.startswith("left_"))
            wrong = replace(attach, keys=(replace(attach.keys[0], equal_nulls=False),))
            nodes = tuple(wrong if n == attach else n for n in after.plan.nodes)
            check(before, replace(after, plan=replace(after.plan, nodes=nodes)), "COUNTEREXAMPLE")
        # A second evaluation of an unordered LIMIT can pick another domain.
        one = Expr("literal", result_type="Uint64", nullable=False, value=1)
        limit = Limit("picked", "outer_scan", one, None, "undefined")
        original = before.plan.node_map()[before.plan.root]
        nodes = tuple(replace(n, input=limit.id) if n == original else n for n in before.plan.nodes)
        limited = replace(before, plan=replace(before.plan, nodes=(*nodes, limit)))
        self.assertFalse(list(domain_exists_probes(ValidatedPlan(limited))))

        raw = _correlated_scalar_snapshot("sum")
        raw["schema"]["tables"][1]["columns"][1]["nullable"] = False
        before = parse_snapshot(raw)
        sub, = before.plan.subplans
        nodes = before.plan.node_map()
        where = nodes["correlation_filter"]
        nodes[where.id] = replace(where, predicate=admits_null_or_less("outer.k", "inner.k"))
        group = nodes["scalar_aggregate"]
        nodes[group.id] = replace(group, aggregates=(replace(group.aggregates[0], function="max"),))
        value = Expr("column", column=sub.binding)
        root = Filter(before.plan.root, "outer_scan", Expr("not", (Expr("exists", (value,)),)))
        nodes[root.id] = root
        before = replace(before, plan=replace(before.plan, nodes=tuple(nodes.values()), output=("outer.k",)))
        candidates = list(grouped_scalar_lookups(ValidatedPlan(before), 2))
        self.assertTrue(candidates)
        for after in candidates:
            check(before, after, "VERIFIED_BOUNDED")
        grouped = after.plan.node_map()[group.id]
        self.assertFalse(grouped.aggregates[0].output_nullable)
        wrong = replace(after.plan.node_map()[where.id], predicate=Expr("literal", result_type="Bool", nullable=False, value=True))
        changed = tuple(wrong if n.id == where.id else n for n in after.plan.nodes)
        check(before, replace(after, plan=replace(after.plan, nodes=changed)), "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_singleton_scalar_lookup_requires_the_complete_unique_key(self):
        source = parse_snapshot(_correlated_scalar_snapshot("sum", composite=True))
        nodes = source.plan.node_map()
        del nodes["scalar_aggregate"]
        result = nodes["scalar_result"]
        nodes[result.id] = replace(result, input="inner_project", columns=(
            Projection("sub.value", Expr("column", column="inner.v")),))
        ordinary = nodes["correlation_filter"]
        unique = replace(source.tables[1], unique_keys=(UniqueKey(("k", "second"), False),))
        plan = replace(source.plan, nodes=tuple(nodes.values()))
        before = replace(source, tables=(source.tables[0], unique), plan=plan)
        forms = list(singleton_scalar_lookups(ValidatedPlan(before), 10**18))
        self.assertTrue(forms)
        for form in forms:
            problem = build_logical_kernel_problem_for_tests(before, form.snapshot, 2, 15000)
            self.assertIsNone(problem.proof_method)
            self.assertEqual(solve(problem, SOLVER, 2, 15000).status, "VERIFIED_BOUNDED")
        no_key = replace(before, tables=source.tables)
        self.assertFalse(list(singleton_scalar_lookups(ValidatedPlan(no_key), 2)))
        # Two matches generate a cardinality error even when their values agree.
        bad = replace(forms[0].snapshot, tables=no_key.tables)
        problem = build_logical_kernel_problem_for_tests(no_key, bad, 2, 15000)
        self.assertEqual(solve(problem, SOLVER, 2, 15000).status, "COUNTEREXAMPLE")
        nodes[ordinary.id] = replace(ordinary, predicate=ordinary.predicate.args[0])
        omitted = replace(before, plan=replace(plan, nodes=tuple(nodes.values())))
        self.assertFalse(list(singleton_scalar_lookups(ValidatedPlan(omitted), 2)))
        # NULL-safe correlation can match multiple NULLs under NULLS DISTINCT.
        nodes[ordinary.id] = replace(ordinary, predicate=replace(ordinary.predicate, args=tuple(
            replace(a, null_safe=True) for a in ordinary.predicate.args)))
        distinct_nulls = replace(unique, unique_keys=(UniqueKey(("k", "second"), True),))
        nullable = replace(before, tables=(before.tables[0], distinct_nulls),
                           plan=replace(plan, nodes=tuple(nodes.values())))
        self.assertFalse(list(singleton_scalar_lookups(ValidatedPlan(nullable), 2)))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_correlated_aggregate_arguments_respect_project_scope(self):
        before = parse_snapshot(_correlated_scalar_snapshot("sum"))
        sub, = before.plan.subplans
        nodes = before.plan.node_map()
        local = Expr("column", column="outer.k")
        amount = Expr("column", column="inner.v")
        project = nodes["inner_project"]
        added = Expr("add", (local, amount), result_type="Int64", nullable=True)
        nodes[project.id] = replace(project, columns=tuple(
            replace(c, expression=added) if c.output == "outer.k" else c for c in project.columns
        ))
        rename = Project("renamed", project.id, (Projection("argument", local),), False)
        nodes[rename.id] = rename
        group = nodes["scalar_aggregate"]
        nodes[group.id] = replace(group, input=rename.id, aggregates=(replace(group.aggregates[0], input="argument"),))
        zero = Expr("literal", result_type="Int64", nullable=False, value=0)
        nodes[before.plan.root] = Filter(before.plan.root, "outer_scan", Expr("gt", (Expr("column", column=sub.binding), zero)))
        where = nodes["correlation_filter"]
        for comparison in ("eq", "lt"):
            nodes[where.id] = replace(where, predicate=replace(where.predicate, kind=comparison))
            query = replace(before, plan=replace(before.plan, nodes=tuple(nodes.values()), output=("outer.k",)))
            forms = list(grouped_scalar_lookups(ValidatedPlan(query), 2))
            self.assertTrue(forms)
            for form in forms:
                problem = build_logical_kernel_problem_for_tests(query, form, 2, 10000)
                self.assertIsNone(problem.proof_method)
                self.assertEqual(solve(problem, SOLVER, 2, 10000).status, "VERIFIED_BOUNDED")
            # Reading an inner key here would lose the preceding map's addition.
            bad = replace(rename.columns[0], expression=Expr("column", column="inner.k"))
            mutated = tuple(replace(n, columns=(bad, *n.columns[1:])) if n.id == rename.id else n for n in form.plan.nodes)
            changed = replace(form, plan=replace(form.plan, nodes=mutated))
            problem = build_logical_kernel_problem_for_tests(query, changed, 1, 10000)
            self.assertEqual(solve(problem, SOLVER, 1, 10000).status, "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_row_valued_lateral_lookup_keeps_outer_multiplicity_and_selection(self):
        source = parse_snapshot(_correlated_scalar_snapshot("sum"))
        nodes = source.plan.node_map()
        body = tuple(nodes[k] for k in ("outer_scan", "inner_scan", "outer_bind", "correlation_filter"))
        value = Expr("column", column="inner.v")
        project = Project("result", "correlation_filter", (Projection("outer.k", value), Projection("v", value)), False)
        order = Sort("sorted", project.id, (SortOrder("v", True, False),), None, "undefined")
        apply = LateralApply("apply", "outer_scan", order.id, (("outer_bind", "outer.k"),))
        before = replace(source, plan=Plan((*body, project, order, apply), apply.id, ("outer.k", "v"), ()))
        validated = ValidatedPlan(before)
        after = expand_lateral_joins(validated).snapshot
        self.assertIsNot(before, after)
        problem = build_logical_kernel_problem_for_tests(before, after, 2, 10000)
        self.assertIsNone(problem.proof_method)
        self.assertEqual(solve(problem, SOLVER, 2, 10000).status, "VERIFIED_BOUNDED")
        changed = tuple(replace(n, predicate=Expr("literal", result_type="Bool", nullable=False, value=True))
                        if isinstance(n, Filter) else n for n in after.plan.nodes)
        bad = replace(after, plan=replace(after.plan, nodes=changed))
        problem = build_logical_kernel_problem_for_tests(before, bad, 1, 10000)
        self.assertEqual(solve(problem, SOLVER, 1, 10000).status, "COUNTEREXAMPLE")
        top = replace(order, limit=Expr("literal", result_type="Uint64", nullable=False, value=1))
        chosen = replace(before, plan=replace(before.plan, nodes=(*body, project, top, apply)))
        checked = ValidatedPlan(chosen)
        self.assertIs(expand_lateral_joins(checked), checked)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_lateral_aggregate_reuses_only_a_repeatable_grouped_domain(self):
        raw = _correlated_scalar_snapshot("sum")
        raw["schema"]["tables"][0]["columns"].append({"name": "v", "type": "Int64", "nullable": True})
        raw["plan"]["nodes"][0]["columns"].append({"source": "v", "output": "outer.v"})
        original = parse_snapshot(raw)
        nodes = original.plan.node_map()
        del nodes["main_project"]
        trait = AggregateTrait("outer.v", "sum", "total", "Int64", True, False, False)
        grouped = Aggregate("totals", "outer_scan", ("outer.k",), (trait,), "undefined", False)
        domain = Aggregate("parameters", grouped.id, ("total",), (), "undefined", False)
        apply = LateralApply("lookup", domain.id, "scalar_result", (("outer_bind", "total"),))
        plan = Plan((*nodes.values(), grouped, domain, apply), apply.id, ("total", "sub.value"), ())
        before = replace(original, plan=plan)
        validated = ValidatedPlan(before)
        after = expand_lateral_joins(validated)
        self.assertFalse(any(isinstance(n, LateralApply) for n in after.snapshot.plan.nodes))
        problem = build_logical_kernel_problem_for_tests(before, after.snapshot, 2, 10000)
        self.assertIsNone(problem.proof_method)
        self.assertEqual(solve(problem, SOLVER, 2, 10000).status, "VERIFIED_BOUNDED")

        # Evaluating the parameter domain twice could choose different
        # values of SOME. A checked producer may fail before the lookup.
        unstable = replace(grouped, aggregates=(replace(trait, function="some"),))
        guard = Limit("guard", "outer_scan", Expr("literal", result_type="Uint64", nullable=False, value=2),
                      None, "undefined", True)
        for prefix in ((unstable,), (guard, replace(grouped, input=guard.id))):
            changed = replace(plan, nodes=(*nodes.values(), *prefix, domain, apply))
            checked = ValidatedPlan(replace(before, plan=changed))
            self.assertIs(expand_lateral_joins(checked), checked)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_lateral_aggregate_preserves_duplicates_empty_groups_and_shadowed_fields(self):
        def check(before, after, status):
            problem = build_logical_kernel_problem_for_tests(before, after, 2, 10000)
            self.assertIsNone(problem.proof_method)
            self.assertEqual(solve(problem, SOLVER, 2, 10000).status, status)

        for function in ("count", "sum", "avg"):
            before = parse_snapshot(_correlated_scalar_snapshot(function))
            nodes = before.plan.node_map()
            del nodes["main_project"]
            bind = nodes["outer_bind"]
            nodes[bind.id] = replace(bind, dependency="captured.name", output="outer.k")
            where = nodes["correlation_filter"]
            nodes[where.id] = replace(where, predicate=replace(where.predicate, null_safe=True))
            # The right side reads its own "outer.k" in the second projection.
            # At the apply boundary the original left value wins that name.
            right = nodes["scalar_result"]
            nodes[right.id] = replace(right, columns=(replace(right.columns[0], output="outer.k"),))
            value = Expr("column", column="outer.k")
            result = Project("result", right.id, (Projection("outer.k", value), Projection("sub.value", value)), False)
            apply = LateralApply("apply", "outer_scan", result.id, ((bind.id, "outer.k"),))
            output = ("outer.k", "sub.value")
            before = replace(before, plan=Plan((*nodes.values(), result, apply), apply.id, output, ()))
            validated = ValidatedPlan(before)
            after = expand_lateral_joins(validated).snapshot
            self.assertFalse(any(isinstance(n, LateralApply) for n in after.plan.nodes))
            check(before, after, "VERIFIED_BOUNDED")
            if function == "count":
                def check_mutant(original, changed):
                    mutated = tuple(changed if n.id == original.id else n for n in after.plan.nodes)
                    check(before, replace(after, plan=replace(after.plan, nodes=mutated)), "COUNTEREXAMPLE")

                domain = next(n for n in after.plan.nodes if isinstance(n, Aggregate) and not n.aggregates)
                columns = tuple(Projection(k, Expr("column", column=k)) for k in domain.keys)
                check_mutant(domain, Project(domain.id, domain.input, columns, False))
                attach = next(n for n in after.plan.nodes if isinstance(n, Join) and n.kind == "left")
                check_mutant(attach, replace(attach, keys=(replace(attach.keys[0], equal_nulls=False),)))
                defaults = next(n for n in after.plan.nodes if isinstance(n, Project) and n.input == attach.id)
                count = defaults.columns[-1]
                arg, present, zero = count.expression.args
                wrong = replace(count, expression=replace(count.expression, args=(arg, present, replace(zero, value=1))))
                check_mutant(defaults, replace(defaults, columns=(*defaults.columns[:-1], wrong)))

        # A second consumer of the same apply observes its visitation order.
        one = Expr("literal", result_type="Uint64", nullable=False, value=1)
        limited = Limit("first", apply.id, one, None, "undefined")
        both = UnionAll("both", (UnionInput(apply.id, output), UnionInput(limited.id, output)), output, False)
        shared = replace(before, plan=replace(before.plan, root=both.id, nodes=(*before.plan.nodes, limited, both)))
        shared = ValidatedPlan(shared)
        self.assertIs(expand_lateral_joins(shared), shared)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_removing_the_scalar_domain_requires_null_on_miss_and_exact_probe_keys(self):
        def replace_node(plan, new):
            nodes = tuple(new if node.id == new.id else node for node in plan.plan.nodes)
            return replace(plan, plan=replace(plan.plan, nodes=nodes))

        def shortcut(plan):
            return _grouped_lateral_lookups(ValidatedPlan(plan), 10**18, direct=True)

        def rows(lhs, rhs):
            problem = build_logical_kernel_problem_for_tests(lhs, rhs, 2, 10000)
            self.assertIsNone(problem.proof_method)
            return solve(problem, SOLVER, 2, 10000).status

        _, count = scalar_apply_pair(_correlated_scalar_snapshot("count"))
        self.assertIsNone(shortcut(count))
        _, before = scalar_apply_pair(_correlated_scalar_snapshot("sum"))
        nodes = before.plan.node_map()
        scalar = nodes["scalar_result"]
        value, = scalar.columns
        two = Expr("literal", result_type="Int64", value=2, nullable=False)
        scaled = Expr("mul", (two, value.expression), result_type="Int64", nullable=True)
        before = replace_node(before, replace(scalar, columns=(replace(value, expression=scaled),)))
        # Even the domain field is observable for an unmatched outer row.
        root = nodes[before.plan.root]
        exposed = Projection("key", Expr("column", column="domain.k"))
        before = replace_node(before, replace(root, columns=(*root.columns, exposed)))
        before = replace(before, plan=replace(before.plan, output=(*before.plan.output, "key")))
        direct = shortcut(before)
        self.assertIsNotNone(direct)
        self.assertEqual(sum(isinstance(n, Join) for n in direct.snapshot.plan.nodes), 1)
        self.assertEqual(correlated_bag_observation(ValidatedPlan(before), direct, 10**18), "bag")
        self.assertEqual(rows(before, direct.snapshot), "VERIFIED_BOUNDED")

        attach = nodes["attach"]
        wrong = replace(attach, keys=(replace(attach.keys[0], equal_nulls=False),))
        changed = replace_node(before, wrong)
        self.assertIsNone(shortcut(changed))
        self.assertEqual(rows(changed, direct.snapshot), "VERIFIED_BOUNDED")
        # A predicate or key derived from a different domain can drop a
        # non-NULL match on the inner side of the final join.
        self.assertIsNone(shortcut(replace_node(before, replace(attach, predicate=replace(attach.predicate, value=False)))))
        domain = nodes["domain_names"]
        doubled = replace(scaled, args=(two, domain.columns[0].expression))
        altered = replace(domain, columns=(replace(domain.columns[0], expression=doubled),))
        self.assertIsNone(shortcut(replace_node(before, altered)))

        # COALESCE(SUM(...), 2) is 2 on an empty input. Moving it below
        # a single left join would produce NULL for that same input.
        coalesce = Expr("if_present", (value.expression, Expr("bound", depth=0), two), result_type="Int64", nullable=False)
        changed = replace_node(before, replace(scalar, columns=(replace(value, expression=coalesce),)))
        self.assertIsNone(shortcut(changed))
        producer = next(p for p in direct.snapshot.plan.nodes
                        if isinstance(p, Project) and any(c.expression == scaled for c in p.columns))
        moved = replace(producer, columns=tuple(
            replace(c, expression=coalesce) if c.expression == scaled else c for c in producer.columns))
        wrong = replace_node(direct.snapshot, moved)
        self.assertIsNone(correlated_bag_observation(ValidatedPlan(changed), ValidatedPlan(wrong), 10**18))
        self.assertEqual(rows(changed, wrong), "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_grouped_inner_lookup_matches_lateral_aggregate_on_each_parameter_tuple(self):
        def cross_check(before, after, expected):
            problem = build_logical_kernel_problem_for_tests(before, after, 2, 20000)
            self.assertIsNone(problem.proof_method)
            self.assertEqual(solve(problem, SOLVER, 2, 20000).status, expected)

        for function in ("count", "avg"):
            query = parse_snapshot(_correlated_scalar_snapshot(function, composite=True))
            nodes = query.plan.node_map()
            del nodes["main_project"]
            binds = []
            for name in ("outer_bind", "outer_bind_second"):
                b = nodes[name]
                binds.append((name, b.dependency))
                # The apply port supplies the actual value, independently of
                # the spelling of the formal parameter inside the body.
                nodes[name] = replace(b, dependency="formal." + name, output=b.local_column)
            apply = LateralApply("lookup", "outer_scan", "scalar_result", tuple(binds))
            before = replace(query, plan=Plan((*nodes.values(), apply), apply.id, ("outer.k", "outer.second", "sub.value"), ()))
            valid = ValidatedPlan(before)
            after = _grouped_lateral_lookups(valid, 10**18)
            self.assertIsNotNone(after)
            self.assertEqual(correlated_bag_observation(valid, after, 10**18), "bag")
            cross_check(before, after.snapshot, "VERIFIED_BOUNDED")

            def mutate(snapshot, old, new):
                ns = tuple(new if n.id == old.id else n for n in snapshot.plan.nodes)
                return replace(snapshot, plan=replace(snapshot.plan, nodes=ns))

            join = next(n for n in after.snapshot.plan.nodes if isinstance(n, Join))
            changed = mutate(after.snapshot, join, replace(join, keys=join.keys[:1]))
            self.assertIsNone(correlated_bag_observation(valid, ValidatedPlan(changed), 10**18))
            cross_check(before, changed, "COUNTEREXAMPLE")
            if function == "count":
                defaults = next(n for n in after.snapshot.plan.nodes if isinstance(n, Project) and n.input == join.id)
                value = defaults.columns[-1].expression
                wrong = replace(value, args=(*value.args[:2], replace(value.args[2], value=1)))
                changed = mutate(after.snapshot, defaults, replace(defaults, columns=(
                    *defaults.columns[:-1], replace(defaults.columns[-1], expression=wrong))))
                cross_check(before, changed, "COUNTEREXAMPLE")
            else:
                # The Decimal AVG counts in Uint64. An unrestricted inner
                # group can overflow at this bound even if no outer row asks for it.
                self.assertIsNone(_grouped_lateral_lookups(valid, 1 << 64))

            where = nodes["correlation_filter"]
            a, b = where.predicate.args
            mixed = replace(where.predicate, args=(a, replace(b, null_safe=True)))
            nulls_match = mutate(before, where, replace(where, predicate=mixed))
            with_nulls = _grouped_lateral_lookups(ValidatedPlan(nulls_match), 10**18)
            self.assertIsNotNone(with_nulls)
            cross_check(nulls_match, with_nulls.snapshot, "VERIFIED_BOUNDED")
            cross_check(nulls_match, after.snapshot, "COUNTEREXAMPLE")
            either = replace(where, predicate=replace(where.predicate, kind="or"))
            self.assertIsNone(_grouped_lateral_lookups(ValidatedPlan(mutate(before, where, either)), 2))
            limit = Limit("first", apply.id, Expr("literal", result_type="Uint64", nullable=False, value=1), None, "undefined")
            limited = replace(before, plan=replace(before.plan, root=limit.id, nodes=(*before.plan.nodes, limit)))
            self.assertIsNone(_grouped_lateral_lookups(ValidatedPlan(limited), 2))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_grouped_lookup_in_a_membership_set_keeps_the_consumer(self):
        before, after = scalar_apply_pair(_correlated_scalar_snapshot("sum"))

        def membership(s, comparison):
            nodes = s.plan.node_map()
            use = nodes["main_project"]
            zero = Expr("literal", result_type="Int64", nullable=False, value=0)
            nodes[use.id] = Filter(use.id, use.input, Expr(comparison, (use.columns[1].expression, zero)))
            probe = Scan("probe", "Outer", (ScanColumn("k", "key"),), None, None)
            choice = Filter("outer", probe.id, Expr("column", column="found"))
            member = InSubplan("found", use.id, SubplanOutput("key", "Int64", True),
                               SubplanOutput("outer.k", "Int64", True), (choice.id,), True)
            return replace(s, plan=Plan((*nodes.values(), probe, choice), choice.id, ("key",), (*s.plan.subplans, member)))

        left = membership(before, "gt")
        for comparison, expected in (("gt", "VERIFIED_BOUNDED"), ("lt", "COUNTEREXAMPLE")):
            right = membership(after, comparison)
            grouped = _grouped_lateral_lookups(ValidatedPlan(right), 10**18)
            self.assertEqual(grouped.snapshot.plan.subplans, right.plan.subplans)
            proof = correlated_bag_observation(ValidatedPlan(left), ValidatedPlan(right), 10**18)
            self.assertEqual(proof, "bag" if comparison == "gt" else None)
            problem = build_logical_kernel_problem_for_tests(left, right, 2, 10000)
            self.assertIsNone(problem.proof_method)
            self.assertEqual(solve(problem, SOLVER, 2, 10000).status, expected)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_grouped_lookup_preserves_inner_distinct_and_counts_rows_with_nulls(self):
        base = parse_snapshot(_correlated_scalar_snapshot("count"))
        nodes = base.plan.node_map()
        del nodes["main_project"]
        values = nodes["inner_project"]
        row = Projection("row", Expr("void", result_type="Void", nullable=False))
        nodes[values.id] = replace(values, columns=(*values.columns, row))
        group = nodes["scalar_aggregate"]
        nodes[group.id] = replace(group, aggregates=(replace(group.aggregates[0], input="row"),))
        apply = LateralApply("lookup", "outer_scan", "scalar_result", (("outer_bind", "outer.k"),))
        output = ("outer.k", "sub.value")
        duplicates = replace(base, plan=Plan((*nodes.values(), apply), apply.id, output, ()))
        distinct = Aggregate("unique", "inner_scan", ("inner.k", "inner.v"), (), "undefined", False)
        nodes["outer_bind"] = replace(nodes["outer_bind"], input=distinct.id)
        original = replace(base, plan=Plan((*nodes.values(), distinct, apply), apply.id, output, ()))
        target = _grouped_lateral_lookups(ValidatedPlan(original), 10**18)
        for source, expected in ((original, "VERIFIED_BOUNDED"), (duplicates, "COUNTEREXAMPLE")):
            proof = correlated_bag_observation(ValidatedPlan(source), target, 10**18)
            self.assertEqual(proof, "bag" if source is original else None)
            problem = build_logical_kernel_problem_for_tests(source, target.snapshot, 2, 10000)
            self.assertIsNone(problem.proof_method)
            self.assertEqual(solve(problem, SOLVER, 2, 10000).status, expected)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_grouped_lookup_checks_decimal_result_and_all_prefix_consumers(self):
        base = parse_snapshot(_correlated_scalar_snapshot("avg"))
        nodes = base.plan.node_map()
        del nodes["main_project"]
        result = nodes["scalar_result"]
        two = Expr("literal", result_type="Uint64", nullable=False, value=2)
        scale = Expr("mul", (result.columns[0].expression, two), result_type="Decimal(7,2)", nullable=True)
        nodes[result.id] = replace(result, columns=(Projection("sub.value", scale),))
        apply = LateralApply("lookup", "outer_scan", result.id, (("outer_bind", "outer.k"),))
        minimum = AggregateTrait("sub.value", "min", "v", "Decimal(7,2)", True, False, False)
        group = Aggregate("minimum", apply.id, (), (minimum,), "undefined", False)
        limit = Limit("first", group.id, replace(two, value=1), None, "undefined")
        source = replace(base, plan=Plan((*nodes.values(), apply, group, limit), limit.id, ("v",), ()))
        checked = ValidatedPlan(source)
        target = _grouped_lateral_lookups(checked, 10**18)
        self.assertIsNotNone(target)
        self.assertIsNone(_grouped_lateral_lookups(checked, 1 << 64))  # AVG count can wrap.
        problem = build_logical_kernel_problem_for_tests(source, target.snapshot, 1, 10000)
        self.assertIsNone(problem.proof_method)
        self.assertEqual(solve(problem, SOLVER, 1, 10000).status, "VERIFIED_BOUNDED")
        # An additional consumer selects one of several rows before the aggregate.
        picked = replace(limit, id="pick", input=apply.id)
        second = replace(group, id="other", input=picked.id)
        both = UnionAll("both", (UnionInput(limit.id, ("v",)), UnionInput(second.id, ("v",))), ("v",), False)
        shared = replace(source, plan=Plan((*source.plan.nodes, picked, second, both), both.id, ("v",), ()))
        self.assertIsNone(_grouped_lateral_lookups(ValidatedPlan(shared), 2))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_grouped_inner_lookup_preserves_a_failing_domain(self):
        source = Table("outer", (Column("key", "String", True),), ())
        target, checks = replace(source, name="inner"), replace(source, name="checks")
        outer = Scan("outer", source.name, (ScanColumn("key", "k"),), None, None)
        inner = Scan("inner", target.name, (ScanColumn("key", "v"),), None, None)
        read = Scan("checks", checks.name, (ScanColumn("key", "raw"),), None, None)
        guard = Project("checked", read.id, (Projection("checked.k", Expr("column", column="raw"), error_on_null=True),), False)
        semi = Join("eligible", outer.id, guard.id, "left_semi", (JoinKey("k", "checked.k"),),
                    Expr("literal", result_type="Bool", nullable=False, value=True))
        domain = Aggregate("domain", semi.id, ("k",), (), "undefined", False)
        bind = OuterBind("bind", inner.id, "p", "String", True)
        pred = Expr("eq", (Expr("column", column="p"), Expr("column", column="v")))
        filtered = Filter("selected", bind.id, pred)
        count = AggregateTrait("v", "count", "n", "Uint64", False, False, False)
        group = Aggregate("count", filtered.id, (), (count,), "undefined", False)
        apply = LateralApply("lookup", domain.id, group.id, ((bind.id, "k"),))
        nodes = (outer, read, guard, semi, domain, inner, bind, filtered, group, apply)
        before = Snapshot((source, target, checks), Plan(nodes, apply.id, ("k", "n"), ()))
        valid = ValidatedPlan(before)
        after = _grouped_lateral_lookups(valid, 10**18)
        self.assertIsNotNone(after)
        self.assertEqual(correlated_bag_observation(valid, after, 10**18), "bag")
        raw = build_logical_kernel_problem_for_tests(before, after.snapshot, 2, 10000)
        self.assertEqual(solve(raw, SOLVER, 2, 10000).status, "VERIFIED_BOUNDED")

        # Skipping the original failing row changes success versus error.
        present = Filter("present", read.id, Expr("exists", (Expr("column", column="raw"),)))
        changed = tuple(replace(n, input=present.id) if n.id == guard.id else n for n in after.snapshot.plan.nodes)
        mutant = replace(after.snapshot, plan=replace(after.snapshot.plan, nodes=(*changed, present)))
        self.assertIsNone(correlated_bag_observation(valid, ValidatedPlan(mutant), 10**18))
        raw = build_logical_kernel_problem_for_tests(before, mutant, 1, 10000)
        self.assertEqual(solve(raw, SOLVER, 1, 10000).status, "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_distinct_scalar_domain_preserves_duplicate_and_nullable_consumers(self):
        before, after = scalar_apply_pair(_correlated_scalar_snapshot())
        first = ValidatedPlan(before)
        distinct = after.plan.node_map()["domain"]
        attach = after.plan.node_map()["attach"]
        apply = after.plan.node_map()["per_key"]
        for changed, expected in (
            (attach, "VERIFIED_BOUNDED"),
            (replace(attach, keys=(JoinKey("outer.k", "domain.k", False),)), "COUNTEREXAMPLE"),
            (replace(attach, predicate=replace(attach.predicate, value=False)), "COUNTEREXAMPLE"),
            (replace(apply, left=distinct.input), "COUNTEREXAMPLE"),
        ):
            nodes = tuple(changed if n.id == changed.id else n for n in after.plan.nodes)
            # A missing DISTINCT also removes its unreachable producer.
            if changed.id == apply.id:
                nodes = tuple(n for n in nodes if n.id != distinct.id)
            target = replace(after, plan=replace(after.plan, nodes=nodes))
            right = ValidatedPlan(target)
            with self.subTest(changed=changed):
                result = correlated_bag_observation(first, right, 10**18)
                self.assertEqual(result, "bag" if expected == "VERIFIED_BOUNDED" else None)
                kernel = build_logical_kernel_problem_for_tests(before, target, 2, 6000)
                self.assertIsNone(kernel.proof_method)
                self.assertEqual(solve(kernel, SOLVER, 2, 6000).status, expected)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_correlated_domain_with_an_independent_scalar_at_the_same_filter(self):
        before, after = scalar_apply_pair(_correlated_scalar_snapshot())
        call, = before.plan.subplans
        scan = Scan("lookup", "Inner", (ScanColumn("v", "value"),), None, None)
        minimum = AggregateTrait("value", "min", "minimum", "Int64", True, False, False)
        group = Aggregate("single", scan.id, (), (minimum,), "undefined", False)
        sibling = ScalarSubplan("bound", group.id, SubplanOutput("minimum", "Int64", True), ("use",))

        def filtered(snapshot, inline):
            nodes = snapshot.plan.node_map()
            main = nodes["main_project"]
            zero = Expr("literal", result_type="Uint64", nullable=False, value=0)
            count = main.columns[1].expression
            test = Expr("and", (
                Expr("gt", (Expr("column", column="minimum" if inline else "bound"),
                            Expr("literal", result_type="Int64", nullable=False, value=0))),
                Expr("eq", (count, zero)),
            ))
            nodes.update({scan.id: scan, group.id: group, "use": Filter("use", main.input, test)})
            nodes[main.id] = replace(main, input="use", columns=main.columns[:1])
            if inline:
                # Both the distinct key set and the probes see the complete
                # product, including rows that will fail the first comparison.
                attach = nodes["attach"]
                product = Join("product", attach.left, group.id, "cross", (), attach.predicate)
                nodes[product.id] = product
                nodes[attach.id] = replace(attach, left=product.id)
                nodes["domain_names"] = replace(nodes["domain_names"], input=product.id)
            calls = () if inline else (sibling, replace(call, consumers=("use",)))
            return replace(snapshot, plan=replace(snapshot.plan, nodes=tuple(nodes.values()),
                                                  output=("outer.k",), subplans=calls))

        source, target = filtered(before, False), filtered(after, True)
        first = ValidatedPlan(source)
        attach = target.plan.node_map()["attach"]
        for change in (None, replace(group, aggregates=(replace(minimum, function="max"),)),
                       replace(attach, keys=(JoinKey("outer.k", "domain.k", False),))):
            with self.subTest(change=change):
                nodes = tuple(change if change and n.id == change.id else n for n in target.plan.nodes)
                right = replace(target, plan=replace(target.plan, nodes=nodes))
                result = correlated_bag_observation(first, ValidatedPlan(right), 10**18)
                self.assertEqual(result, None if change else "bag")
                kernel = build_logical_kernel_problem_for_tests(source, right, 2, 6000)
                self.assertIsNone(kernel.proof_method)
                self.assertEqual(solve(kernel, SOLVER, 2, 6000).status,
                                 "COUNTEREXAMPLE" if change else "VERIFIED_BOUNDED")

        # A non-aggregate sibling can have zero or multiple rows. Replacing
        # the global group with that raw scalar invalidates the certificate.
        raw = replace(sibling, root=scan.id, output=replace(sibling.output, column="value"))
        raw_plan = replace(source.plan, nodes=tuple(n for n in source.plan.nodes if n != group),
                           subplans=(raw, source.plan.subplans[1]))
        raw_source = replace(source, plan=raw_plan)
        self.assertIsNone(correlated_bag_observation(ValidatedPlan(raw_source), ValidatedPlan(target), 2))

        # A checked MIN preserves the raw scalar if the lookup has at most
        # one row, including when that row is NULL or the lookup is empty.
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import TableRowBounds
        marked = Project("marked", scan.id, (
            Projection("value", Expr("column", column="value")),
            Projection("one", Expr("literal", result_type="Uint64", nullable=False, value=1)),
        ), False)
        count = AggregateTrait("one", "count", "n", "Uint64", False, False, False)
        counted = replace(group, input=marked.id, aggregates=(minimum, count))
        checked = Project("checked", counted.id, (
            Projection("minimum", Expr("column", column="minimum"), require_at_most_one="n"),), False)
        nodes = target.plan.node_map()
        nodes.update({marked.id: marked, counted.id: counted, checked.id: checked,
                      "product": replace(nodes["product"], right=checked.id)})
        guarded = replace(target, plan=replace(target.plan, nodes=tuple(nodes.values())))
        for lhs, rhs in ((raw_source, guarded), (guarded, raw_source)):
            problem = build_transformation_pair_problem(lhs, rhs, TableRowBounds(10**18, {"Inner": 1}),
                                                        observation_snapshot=raw_source, structural_only=True)
            self.assertEqual(problem.proof_method, "logical_bag_congruence")
            self.assertIsNone(build_transformation_pair_problem(
                lhs, rhs, TableRowBounds(10**18, {"Outer": 1}), observation_snapshot=raw_source, structural_only=True))
        ordered = Sort("sorted", raw_plan.root, (SortOrder("outer.k", True, False),), None, "undefined")
        anchor = replace(raw_source, plan=replace(raw_plan, root=ordered.id, nodes=(*raw_plan.nodes, ordered)))
        self.assertIsNone(build_transformation_pair_problem(
            raw_source, guarded, TableRowBounds(10**18, {"Inner": 1}), observation_snapshot=anchor, structural_only=True))
        cap = TableRowBounds(2, {"Inner": 1})
        kernel = build_logical_kernel_problem_for_tests(raw_source, guarded, cap, 6000)
        self.assertIsNone(kernel.proof_method)
        self.assertEqual(solve(kernel, SOLVER, cap, 6000).status, "VERIFIED_BOUNDED")

    def test_scalar_domain_requires_a_singleton_body_and_an_order_insensitive_consumer(self):
        raw = _correlated_scalar_snapshot()
        group = next(n for n in raw["plan"]["nodes"] if n["op"] == "aggregate")
        # A grouped scalar can now have an independent cardinality error.
        group["keys"] = ["inner.v"]
        before, after = scalar_apply_pair(raw)
        self.assertFalse(list(scalar_domain_lookups(ValidatedPlan(before), ValidatedPlan(after), 2)))
        before, after = scalar_apply_pair(_correlated_scalar_snapshot())
        one = Expr("literal", value=1, result_type="Uint64", nullable=False)

        def prefix(s):
            limit = Limit("first", s.plan.root, one, None, "undefined")
            return ValidatedPlan(replace(s, plan=replace(s.plan, root=limit.id, nodes=(*s.plan.nodes, limit))))

        self.assertFalse(list(scalar_domain_lookups(prefix(before), prefix(after), 2)))

    def test_scalar_domain_decimal_sum_requires_headroom_for_every_invocation(self):
        raw = _correlated_scalar_snapshot("sum")
        raw["schema"]["tables"][1]["columns"][1]["type"] = "Decimal(34,2)"
        sub, = raw["plan"]["subplans"]
        sub["type"] = sub["output"]["type"] = "Decimal(35,2)"
        group = next(n for n in raw["plan"]["nodes"] if n["op"] == "aggregate")
        group["aggregates"][0]["type"] = sub["type"]
        before, after = map(ValidatedPlan, scalar_apply_pair(raw))
        self.assertEqual(correlated_bag_observation(before, after, 10), "bag")
        self.assertEqual(correlated_bag_observation(before, after, 11), "bag")
        self.assertFalse(list(scalar_domain_lookups(before, after, 12)))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_scalar_domain_left_join_returns_null_when_the_body_has_no_row(self):
        raw = _correlated_scalar_snapshot()
        raw["plan"]["nodes"].append({
            "id": "nonempty", "op": "filter", "input": "scalar_result",
            "predicate": {"kind": "gt", "left": {"kind": "column", "column": "sub.value"},
                          "right": {"kind": "literal", "type": "Uint64", "value": 0}},
        })
        raw["plan"]["subplans"][0]["root"] = "nonempty"
        before, after = scalar_apply_pair(raw)
        first = ValidatedPlan(before)
        self.assertEqual(correlated_bag_observation(first, ValidatedPlan(after), 10**18), "bag")
        good = build_logical_kernel_problem_for_tests(before, after, 1, 3000)
        self.assertIsNone(good.proof_method)
        self.assertEqual(solve(good, SOLVER, 1, 3000).status, "VERIFIED_BOUNDED")
        # Use a nullable result in the inner join so both public types still
        # match and SMT can distinguish a NULL value from a missing row.
        use = after.plan.node_map()["main_project"]
        value = use.columns[-1].expression
        lifted = Expr("if", (Expr("literal", result_type="Bool", nullable=False, value=True), value,
                             Expr("null", result_type="Uint64", nullable=True)), result_type="Uint64", nullable=True)
        nodes = after.plan.node_map()
        nodes["attach"] = replace(nodes["attach"], kind="inner")
        nodes[use.id] = replace(use, columns=(*use.columns[:-1], replace(use.columns[-1], expression=lifted)))
        wrong = replace(after, plan=replace(after.plan, nodes=tuple(nodes.values())))
        self.assertIsNone(correlated_bag_observation(first, ValidatedPlan(wrong), 10**18))
        kernel = build_logical_kernel_problem_for_tests(before, wrong, 1, 3000)
        self.assertEqual(solve(kernel, SOLVER, 1, 3000).status, "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_projected_scalar_aggregate_compares_returned_values_and_all_lookup_keys(self):
        for function in ("count", "sum", "avg"):
            before = parse_snapshot(_correlated_scalar_snapshot(function, composite=True))
            forms = list(grouped_scalar_lookups(ValidatedPlan(before), 2))
            self.assertEqual(len(forms), 1 if function == "count" else 2)
            for after in forms:
                # The actual Initial is often also the observation. Its
                # unordered result must enable the same proof at any bound.
                proof = build_transformation_pair_problem(
                    before, after, 10**18, observation_snapshot=before, structural_only=True)
                self.assertEqual((proof.proof_method, proof.observation_kind), ("logical_bag_congruence", "bag"))
                problem = build_logical_kernel_problem_for_tests(before, after, 2, 10000)
                self.assertIsNone(problem.proof_method)
                self.assertEqual(solve(problem, SOLVER, 2, 10000).status, "VERIFIED_BOUNDED")
                attach = after.plan.node_map()[after.plan.node_map()[after.plan.root].input]
                wrong = replace(attach, keys=attach.keys[:1])
                nodes = tuple(wrong if n == attach else n for n in after.plan.nodes)
                changed = replace(after, plan=replace(after.plan, nodes=nodes))
                self.assertIsNone(build_transformation_pair_problem(
                    before, changed, 10**18, observation_snapshot=before, structural_only=True))
                problem = build_logical_kernel_problem_for_tests(before, changed, 2, 10000)
                self.assertIsNone(problem.proof_method)
                self.assertEqual(solve(problem, SOLVER, 2, 10000).status, "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_repeated_scalar_group_preserves_a_terminal_slice(self):
        plan = parse_snapshot(_correlated_scalar_snapshot("count"))
        one = Expr("literal", result_type="Uint64", nullable=False, value=1)
        take = Limit("page", plan.plan.root, one, None, "undefined")
        before = replace(plan, plan=replace(plan.plan, nodes=(*plan.plan.nodes, take), root=take.id))
        left = ValidatedPlan(before)
        after, = grouped_scalar_lookups(left, 10**18)
        client = Limit("client", take.id, replace(one, value=1001), None, "undefined")
        capped = replace(before, plan=replace(before.plan, nodes=(*before.plan.nodes, client), root=client.id))
        for size in (1, 0):
            changed = replace(take, count=replace(one, value=size))
            nodes = tuple(changed if n.id == take.id else n for n in after.plan.nodes)
            candidate = replace(after, plan=replace(after.plan, nodes=nodes))
            self.assertEqual(subquery_observation(left, candidate, ValidatedPlan(candidate).schemas, 10**18)
                             is not None, size == 1)
            proof = build_transformation_pair_problem(
                before, candidate, 10**18, observation_snapshot=before, structural_only=True)
            self.assertEqual(proof is not None, size == 1)
            proof = build_transformation_pair_problem(
                capped, candidate, 10**18, observation_snapshot=capped, structural_only=True)
            self.assertEqual(proof is not None, size == 1)
            timeout_ms = 15000
            problem = build_logical_kernel_problem_for_tests(before, candidate, 2, timeout_ms)
            result = solve(problem, SOLVER, 2, timeout_ms)
            self.assertEqual(result.status, "VERIFIED_BOUNDED" if size else "COUNTEREXAMPLE", result.reason)

    def test_grouped_lookup_projection_requires_a_repeatable_outer_input_and_scalar(self):
        raw = _correlated_scalar_snapshot("sum")
        raw["schema"]["tables"][1]["columns"][1]["type"] = "Decimal(34,2)"
        sub, = raw["plan"]["subplans"]
        sub["type"] = sub["output"]["type"] = "Decimal(35,2)"
        group = next(n for n in raw["plan"]["nodes"] if n["op"] == "aggregate")
        group["aggregates"][0]["type"] = sub["type"]
        before = parse_snapshot(raw)
        self.assertTrue(list(grouped_scalar_lookups(ValidatedPlan(before), 10)))
        self.assertTrue(list(grouped_scalar_lookups(ValidatedPlan(before), 11)))
        self.assertFalse(list(grouped_scalar_lookups(ValidatedPlan(before), 12)))
        nodes = before.plan.node_map()
        consumer = nodes[before.plan.root]
        one = Expr("literal", result_type="Uint64", nullable=False, value=1)
        picked = Limit("picked", consumer.input, one, None, "undefined")
        nodes[picked.id] = picked
        nodes[consumer.id] = replace(consumer, input=picked.id)
        limited = replace(before, plan=replace(before.plan, nodes=tuple(nodes.values())))
        self.assertFalse(list(grouped_scalar_lookups(ValidatedPlan(limited), 2)))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_strict_filter_can_drop_the_empty_scalar_summary(self):
        for function, strict, safe in (("sum", True, True), ("sum", False, False), ("count", True, False)):
            initial = parse_snapshot(_correlated_scalar_snapshot(function))
            sub, = initial.plan.subplans
            value = Expr("column", column=sub.binding)
            zero = Expr("literal", result_type=sub.output.type, nullable=False, value=0)
            test = Expr("eq", (value, zero)) if strict else Expr("not", (Expr("exists", (value,)),))
            root = Filter(initial.plan.root, "outer_scan", test)
            nodes = tuple(root if n.id == root.id else n for n in initial.plan.nodes)
            before = replace(initial, plan=replace(initial.plan, nodes=nodes, output=("outer.k",)))
            left = ValidatedPlan(before)
            forms = list(grouped_scalar_lookups(left, 2))
            # Change both the outer attachment and the summary lookup.
            original = forms[0]
            inner = tuple(replace(n, kind="inner") if isinstance(n, Join) and n.kind == "left" else n
                          for n in original.plan.nodes)
            if function == "count":
                # The matched count is already required after the inner join.
                def direct_count(node):
                    if not isinstance(node, Project):
                        return node
                    return replace(node, columns=tuple(
                        replace(c, expression=c.expression.args[0]) if c.expression.kind == "if_present" else c
                        for c in node.columns))
                inner = tuple(map(direct_count, inner))
            target = replace(original, plan=replace(original.plan, nodes=inner))
            self.assertEqual(target in forms, safe)
            self.assertEqual(subquery_observation(left, target, ValidatedPlan(target).schemas, 10**18),
                             "bag" if safe else None)
            explicit = build_logical_kernel_problem_for_tests(before, target, 2, 5000)
            self.assertEqual(solve(explicit, SOLVER, 2, 5000).status, "VERIFIED_BOUNDED" if safe else "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_grouped_scalar_keeps_nested_membership_on_its_inner_row(self):
        original = parse_snapshot(_correlated_scalar_snapshot("sum"))
        sub, = original.plan.subplans
        member = Scan("items", "Items", (ScanColumn("k", "item"),), None, None)
        tables = (*original.tables, replace(original.tables[0], name=member.table))
        where = original.plan.node_map()["correlation_filter"]
        lookup = SubplanOutput("inner.v", "Int64", True)
        output = SubplanOutput("item", "Int64", True)
        test = Expr("lte", (Expr("column", column="item"), Expr("column", column="inner.k")))
        nested = InSubplan("member", member.id, lookup, output, (where.id,), True,
                           ("inner.k", "inner.v"), test)
        root = Filter(original.plan.root, "outer_scan", Expr("exists", (Expr("column", column=sub.binding),)))
        both = replace(where, predicate=Expr("and", (where.predicate, Expr("column", column=nested.binding))))
        changes = {root.id: root, where.id: both}
        nodes = (member, *(changes.get(n.id, n) for n in original.plan.nodes))
        plan = replace(original.plan, nodes=nodes, subplans=(nested, sub), output=("outer.k",))
        initial = ValidatedPlan(replace(original, tables=tables, plan=plan))
        form = next(grouped_scalar_lookups(initial, 10**18))
        selected = form.plan.node_map()[where.id]
        probe = Join("probe", selected.input, member.id, "left_semi", (JoinKey(lookup.column, output.column),), test)
        remainder = replace(selected, input=probe.id, predicate=selected.predicate.args[0])
        nodes = (probe, *(remainder if n.id == selected.id else n for n in form.plan.nodes))
        after = replace(form, plan=replace(form.plan, nodes=nodes, subplans=()))
        changed = replace(probe, predicate=replace(test, kind="gt"))
        bad = replace(after, plan=replace(after.plan, nodes=(changed, *nodes[1:])))
        self.check_bound_filter(initial, after, bad, valid_rows=1)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_nested_scalar_inside_membership_requires_one_value_per_key(self):
        source = parse_snapshot(_bound_boolean_snapshot("in"))
        member, = source.plan.subplans
        outer, project, inner, bound, where = source.plan.nodes
        root = Filter(project.id, project.input, Expr("column", column=member.binding))
        items = replace(source.tables[1], name="Items", unique_keys=(UniqueKey(("k",), True),))
        scan = Scan("items", items.name, (ScanColumn("k", "item.k"), ScanColumn("v", "item.v")), None, None)
        parameter = OuterBind("param", scan.id, "inner.k", "Int64", True, "key")

        def col(name):
            return Expr("column", column=name)

        lookup = Filter("value", parameter.id, Expr("eq", (col("item.k"), col("key"))))
        scalar = ScalarSubplan("price", lookup.id, SubplanOutput("item.v", "Int64", True), (where.id,), ("inner.k",))
        comparison = Expr("gte", (col("inner.v"), col(scalar.binding)))
        both = replace(where, predicate=Expr("and", (where.predicate, comparison)))
        plan = replace(source.plan, nodes=(outer, root, inner, bound, both, scan, parameter, lookup),
                       subplans=(scalar, member), output=("outer.k",))
        before = replace(source, tables=(*source.tables, items), plan=plan)
        initial = ValidatedPlan(before)
        form, = singleton_scalar_lookups(initial, 10**18)
        after = form.snapshot
        changed = tuple(replace(n, predicate=replace(n.predicate, value=False)) if isinstance(n, Join) and n.kind == "left" else n
                        for n in after.plan.nodes)
        bad = replace(after, plan=replace(after.plan, nodes=changed))
        self.check_bound_filter(initial, after, bad)

        # Two matches can fail the original scalar. MIN alone would erase
        # that error, even if some outer invocations never reach the lookup.
        no_key = replace(before, tables=(*source.tables, replace(items, unique_keys=())))
        self.assertFalse(list(singleton_scalar_lookups(ValidatedPlan(no_key), 2)))
        self.assertTrue(list(singleton_scalar_lookups(ValidatedPlan(no_key), 1)))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_grouped_scalar_lookup_matches_each_correlated_invocation(self):
        def verdict(before, after):
            problem = build_logical_kernel_problem_for_tests(before, after, 2, 5000)
            return solve(problem, SOLVER, 2, 5000).status

        for function in ("count", "sum", "avg"):
            before = parse_snapshot(_correlated_scalar_snapshot(function, composite=True))
            sub, = before.plan.subplans
            value = Expr("column", column=sub.binding)
            if function == "count":
                absent = Expr("eq", (value, Expr("literal", result_type="Uint64", nullable=False, value=0)))
                eligible = Expr("exists", (Expr("column", column="outer.k"),))
                pred = Expr("and", (eligible, absent))
            else:
                pred = Expr("not", (Expr("exists", (value,)),))
            root = Filter(before.plan.root, "outer_scan", pred)
            plan = replace(before.plan, nodes=tuple(root if n.id == root.id else n for n in before.plan.nodes), output=("outer.k",))
            before = replace(before, plan=plan)
            candidates = list(grouped_scalar_lookups(ValidatedPlan(before), 2))
            self.assertTrue(candidates)
            for after in candidates:
                self.assertEqual(verdict(before, after), "VERIFIED_BOUNDED")
            # Damage the domain-restoring variant specifically. The direct
            # NULL-on-miss lookup has no such intermediate join.
            after, lookup = next((form, n) for form in candidates for n in form.plan.nodes
                                 if isinstance(n, Join) and n.right == "scalar_aggregate")
            omitted_key = replace(lookup, keys=lookup.keys[:1])
            nodes = tuple(omitted_key if n == lookup else n for n in after.plan.nodes)
            self.assertEqual(verdict(before, replace(after, plan=replace(after.plan, nodes=nodes))), "COUNTEREXAMPLE")
            if function == "count":
                # With no matching inner rows, each outer occurrence must see zero.
                defaults = next(n for n in after.plan.nodes if isinstance(n, Project) and n.input == lookup.id)
                count = defaults.columns[-1]
                one = Expr("literal", result_type="Uint64", nullable=False, value=1)
                bad = replace(count, expression=replace(count.expression, args=(*count.expression.args[:2], one)))
                modified = replace(defaults, columns=(*defaults.columns[:-1], bad))
                nodes = tuple(modified if n == defaults else n for n in after.plan.nodes)
                self.assertEqual(verdict(before, replace(after, plan=replace(after.plan, nodes=nodes))), "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_null_safe_join_uses_presence_on_the_actual_join_input(self):
        base = _snapshot("inner", unique=False)
        left, right, join = base.plan.nodes
        tables = tuple(replace(t, columns=(replace(t.columns[0], nullable=True),)) for t in base.tables)
        key = Expr("column", column="R.k")
        safe = replace(join, keys=(replace(join.keys[0], equal_nulls=True),))
        for filtered in (False, True):
            scan = replace(right, predicate=Expr("eq", (key, key))) if filtered else right
            pair = [replace(base, tables=tables, plan=replace(base.plan, nodes=(left, scan, j))) for j in (join, safe)]
            schemas = tuple(ValidatedPlan(s).schemas for s in pair)
            self.assertEqual(proven_observation(*pair, before_evaluation=True, schemas=schemas, row_bound=10**18),
                             "bag" if filtered else None)
            problem = build_logical_kernel_problem_for_tests(*pair, 2, 5000)
            self.assertIsNone(problem.proof_method)
            self.assertEqual(solve(problem, SOLVER, 2, 5000).status, "VERIFIED_BOUNDED" if filtered else "COUNTEREXAMPLE")

    def test_union_cardinality_uses_unique_matches_before_and_after_each_arm(self):
        source = _snapshot(unique=False)
        first = source.plan.nodes[-1]
        arm = UnionInput(first.id, ("L.k",))
        union = UnionAll("both", (arm, arm), ("key",), False)
        dimension = Scan("dimension", "D", (ScanColumn("k", "D.k"),), None, None)
        joined = Join("lookup", union.id, dimension.id, "inner", (JoinKey("key", "D.k"),), first.predicate)
        plan = sum_requiring_headroom((*source.plan.nodes, union, dimension, joined))
        key = (UniqueKey(("k",), True),)
        for inner, outer, expected in ((key, key, "bag"), ((), key, None), (key, (), None)):
            tables = (source.tables[0], replace(source.tables[1], unique_keys=inner),
                      Table("D", (Column("k", "Int64", False),), outer))
            snap = Snapshot(tables, plan)
            schemas = ValidatedPlan(snap).schemas
            with self.subTest(inner=inner, outer=outer):
                self.assertEqual(proven_observation(snap, snap, before_evaluation=True,
                                                    schemas=(schemas, schemas), row_bound=10**10), expected)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_decimal_sum_one_sign_is_closed_commutative_and_associative(self):
        # Non-NULL partials include saturated values and the absorbing NaN.
        # Removing the sign restriction must give Z3 an actual counterexample.
        def plus(a, b):
            return decimal.add(a, b, "Decimal(35,2)")

        for lo, hi, expected in ((0, decimal.INF, "unsat"), (-decimal.INF, 0, "unsat"),
                                 (-decimal.INF, decimal.INF, "sat")):
            def admitted(v):
                return smt.or_(smt.eq(v, smt.int_value(decimal.NAN)),
                               smt.and_(smt.not_(smt.lt(v, smt.int_value(lo))),
                                        smt.not_(smt.lt(smt.int_value(hi), v))))

            script = smt.Script(5000)
            a, b, c = (script.fresh_constant(name, smt.INT) for name in "abc")
            pair = plus(a, b)
            laws = smt.and_(admitted(pair), smt.eq(pair, plus(b, a)),
                            smt.eq(plus(pair, c), plus(a, plus(b, c))))
            script.assert_obligation(smt.and_(admitted(a), admitted(b), admitted(c), smt.not_(laws)))
            actual = subprocess.run([SOLVER, "-in"], input=script.render(), text=True,
                                    capture_output=True, check=True, timeout=15)
            self.assertEqual(actual.stdout.strip(), expected)

    def test_decimal_sum_and_avg_one_sign_need_a_group_wide_guarantee(self):
        kind = "Decimal(35,2)"
        table = Table("t", (Column("v", kind, True), Column("w", kind, True)), ())
        scan = Scan("read", table.name, (ScanColumn("v", "v"), ScanColumn("w", "w")), None, None)
        amount = Expr("column", column="v")

        def literal(n):
            return Expr("literal", result_type=kind, value=decimal.Literal(decimal.FINITE, n), nullable=False)

        def plan(test, pushed, expr=amount, keys=()):
            nodes = ([replace(scan, predicate=test)] if pushed else [scan, Filter("f", scan.id, test)])
            nodes.append(Project("p", nodes[-1].id, (Projection("a", expr), Projection("v", amount)), False))
            trait = AggregateTrait("a", "sum", "s", kind, True, False, False)
            nodes.append(Aggregate("total", "p", keys, (trait,), "undefined", False))
            return Snapshot((table,), Plan(tuple(nodes), "total", ("s",), ()))

        def average(snapshot):
            *nodes, group = snapshot.plan.nodes
            trait, = group.aggregates
            nullable = ValidatedPlan(snapshot).schemas[group.input][trait.input].nullable
            avg = replace(trait, function="avg", state=AverageStateType(kind, "Uint64", nullable))
            return replace(snapshot, plan=replace(snapshot.plan, nodes=(*nodes, replace(group, aggregates=(avg,)))))

        def check(before, after, expected):
            for left, right in ((before, after), (average(before), average(after))):
                schemas = tuple(ValidatedPlan(s).schemas for s in (left, right))
                self.assertEqual(proven_observation(left, right, before_evaluation=True,
                                                    schemas=schemas, row_bound=10**18), expected)

        pos = Expr("gte", (amount, literal(0)))
        neg = Expr("lte", (amount, literal(0)))
        # A common saturated sum alone cannot discharge count wrap.
        left, right = (average(plan(pos, pushed)) for pushed in (False, True))
        schemas = tuple(ValidatedPlan(s).schemas for s in (left, right))
        self.assertIsNone(proven_observation(left, right, before_evaluation=True,
                                             schemas=schemas, row_bound=1 << 64))
        for test in (pos, neg, Expr("lt", (literal(5), amount)), Expr("gte", (literal(-1), amount)),
                     Expr("eq", (amount, literal(-1)))):
            check(plan(test, False), plan(test, True), "bag")
        for test in (Expr("gte", (amount, literal(-1))), Expr("gte", (literal(1), amount)),
                     Expr("or", (pos, neg)), Expr("gt", (Expr("column", column="w"), literal(0)))):
            check(plan(test, False), plan(test, True), None)
        check(plan(pos, False), plan(neg, True), None)
        any_sign = Expr("gt", (Expr("column", column="w"), literal(0)))
        for expr, keys in ((Expr("decimal_abs", (amount,), result_type=kind, nullable=True), ()),
                           (literal(-decimal.INF + 1), ()), (amount, ("v",))):
            check(plan(any_sign, False, expr, keys), plan(any_sign, True, expr, keys), "bag")

    def test_decimal_probe_rechecks_the_pair_and_keeps_user_restrictions(self):
        fact = Table("fact", (Column("amount", "Decimal(7,2)", True),), ())
        copies = Table("copies", (Column("id", "Int64", False),), ())
        scan = Scan("f", fact.name, (ScanColumn("amount", "v"),), None, None)
        other = Scan("c", copies.name, (ScanColumn("id", "id"),), None, None)
        truth = Expr("literal", result_type="Bool", nullable=False, value=True)
        join = Join("j", scan.id, other.id, "cross", (), truth)
        alias = Project("p", join.id, (Projection("x", Expr("column", column="v")),), False)
        trait = AggregateTrait("x", "sum", "s", "Decimal(35,2)", True, False, False)
        total = Aggregate("total", alias.id, (), (trait,), "undefined", False)
        before = Snapshot((fact, copies), Plan((scan, other, join, alias, total), total.id, ("s",), ()))
        swapped = replace(join, left=other.id, right=scan.id)
        after = replace(before, plan=replace(before.plan, nodes=(other, scan, swapped, alias, total)))
        bound = TableRowBounds(10**18, {"copies": 10**17}, integer_ranges={("copies", "id"): (0, 3)})
        report = decimal_probe.explain(before, after, before, bound, 5000, "unused")
        self.assertEqual((report["status"], report["row_bound"]), ("UNKNOWN", bound.default))
        self.assertNotIn("proof_method", report)
        self.assertNotIn("witness", report)
        proofs = report["restricted_proofs"]
        self.assertEqual(set(proofs), {"table_rows", "uniform_rows", "decimal_abs_sums"})
        for result in proofs.values():
            self.assertEqual(result["status"], "VERIFIED_BOUNDED")
            self.assertTrue(result["proof_method"])
            self.assertEqual(result["integer_ranges"], report["integer_ranges"])
            self.assertEqual(result["table_row_bounds"]["copies"], min(10**17, result["row_bound"]))
        self.assertEqual(proofs["table_rows"]["table_row_bounds"]["fact"], 10000001000)
        self.assertEqual(proofs["uniform_rows"]["row_bound"], 100000005000000)
        self.assertEqual(proofs["decimal_abs_sums"]["max_decimal_abs_sum"],
                         [{"table": "fact", "column": "amount", "max_scaled": 10**17 - 1}])
        # A second SUM sees one Decimal(35,2) subtotal. Its precision
        # suggests two rows, but the original safe bound still works.

        def summarize(snapshot):
            final = Aggregate("final", total.id, (), (replace(trait, input="s", output="grand"),), "undefined", False)
            return replace(snapshot, plan=replace(snapshot.plan, nodes=(*snapshot.plan.nodes, final),
                                                  root=final.id, output=("grand",)))

        left, right = summarize(before), summarize(after)
        nested = decimal_probe.explain(left, right, left, bound, 5000, "unused")
        self.assertEqual(nested["restricted_proofs"]["uniform_rows"]["row_bound"], 100000005000000)
        changed = replace(other, predicate=replace(truth, value=False))
        wrong = replace(after, plan=replace(after.plan, nodes=(changed, scan, swapped, alias, total)))
        self.assertIsNone(decimal_probe.explain(before, wrong, before, bound, 5000, "unused"))

    def test_decimal_probe_rechecks_composite_join_keys_in_both_directions(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import KeyRowBound

        fact = Table("fact", (Column("amount", "Decimal(7,2)", True), Column("id", "Int64", False),
                              Column("item", "Int64", False)), ())
        copies = Table("copies", fact.columns[1:], ())
        scan = Scan("f", fact.name, tuple(ScanColumn(c.name, "f." + c.name) for c in fact.columns), None, None)
        other = Scan("c", copies.name, tuple(ScanColumn(c.name, "c." + c.name) for c in copies.columns), None, None)
        truth = Expr("literal", result_type="Bool", nullable=False, value=True)
        cross = Join("j", scan.id, other.id, "cross", (), truth)
        keys = (JoinKey("f.item", "c.item"), JoinKey("f.id", "c.id"))
        match = Expr("and", tuple(Expr("eq", (Expr("column", column=k.left), Expr("column", column=k.right)))
                                  for k in keys))
        where = Filter("w", cross.id, match)
        amount = AggregateTrait("f.amount", "sum", "s", "Decimal(35,2)", True, False, False)
        total = Aggregate("total", where.id, (), (amount,), "undefined", False)
        left = Snapshot((fact, copies), Plan((scan, other, cross, where, total), total.id, ("s",), ()))
        inner = replace(cross, kind="inner", keys=keys)
        right = replace(left, plan=replace(left.plan, nodes=(scan, other, inner, replace(total, input=inner.id))))
        maximum = 10000001000
        limits = TableRowBounds(10**18, {}, key_row_bounds=(KeyRowBound("copies", ("id", "item"), maximum + 1),))
        for before, after in ((left, right), (right, left)):
            report = decimal_probe.explain(before, after, before, limits, 5000, "unused")
            self.assertEqual(report["status"], "UNKNOWN")
            self.assertEqual(report["key_row_bounds"][0]["max"], maximum + 1)
            proof = report["restricted_proofs"]["key_rows"]
            self.assertEqual(proof["status"], "VERIFIED_BOUNDED")
            self.assertEqual(proof["replay_bounds"], [f"--rows={limits.default}", f"--max-key-rows=copies:id,item={maximum}"])
        # A tighter user cap cannot be replaced with a looser suggestion.
        tight = replace(limits, key_row_bounds=tuple(KeyRowBound(t.name, ("id",), 5) for t in left.tables))
        self.assertEqual(decimal_probe._fanout_proof(ValidatedPlan(left), {"fact"}, tight, maximum,
                                                     lambda _: self.fail("redundant key cap")), {})
        changed = replace(inner, keys=keys[:1])
        wrong = replace(right, plan=replace(right.plan, nodes=(scan, other, changed, right.plan.nodes[-1])))
        self.assertIsNone(decimal_probe.explain(left, wrong, left, limits, 5000, "unused"))

    def test_decimal_probe_bounds_count_of_groups_across_projected_cross_join(self):
        columns = (Column("key", "Int64", True), Column("amount", "Decimal(7,2)", True))
        tables = tuple(Table(name, columns, ()) for name in ("a", "b"))
        nodes, totals = [], []
        for table in tables:
            name = table.name
            scan = Scan(name, name, tuple(ScanColumn(c.name, c.name) for c in columns), None, None)
            subtotal = AggregateTrait("amount", "sum", "subtotal", "Decimal(35,2)", True, False, False)
            group = Aggregate("g" + name, name, ("key",), (subtotal,), "undefined", False)
            alias = Project("p" + name, group.id, (Projection(name, Expr("column", column="subtotal")),), False)
            nodes.extend((scan, group, alias))
            totals.append(replace(subtotal, input=name, output="total" + name))
        truth = Expr("literal", result_type="Bool", nullable=False, value=True)
        cross = Join("j", "pa", "pb", "cross", (), truth)
        total = Aggregate("total", cross.id, (), tuple(totals), "undefined", False)
        left = Snapshot(tables, Plan((*nodes, cross, total), total.id, ("totala", "totalb"), ()))
        swapped = replace(cross, left="pb", right="pa")
        right = replace(left, plan=replace(left.plan, nodes=(*nodes, swapped, total)))
        limits = TableRowBounds(10**18, {}, integer_ranges={("a", "key"): (10, 10**17)})
        report = decimal_probe.explain(left, right, left, limits, 5000, "unused")
        self.assertEqual(report["status"], "UNKNOWN")
        proof = report["restricted_proofs"]["integer_ranges"]
        self.assertEqual(proof["status"], "VERIFIED_BOUNDED")
        # Each range leaves a slot for NULL and respects the caller's lower endpoint.
        self.assertEqual(proof["replay_bounds"], [f"--rows={limits.default}",
                                                  "--integer-range=a.key=10..10000001008",
                                                  "--integer-range=b.key=0..10000000998"])

    def test_only_suggest_dependencies_for_fixed_lookup_keys(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.scalar_lookup import propose_dependencies

        table = Table("t", tuple(Column(k, "Int64", True) for k in ("year", "seq")), ())
        field = Expr("column", column="year")
        literal = Expr("literal", result_type="Int64", value=2020, nullable=False)
        scan = Scan("t", table.name, tuple(ScanColumn(c.name, c.name) for c in table.columns), None, None)
        distinct = Aggregate("d", scan.id, ("seq",), (), "undefined", False)
        sub = ScalarSubplan("s", distinct.id, SubplanOutput("seq", "Int64", True), ("consumer",))
        limits = TableRowBounds(10**18, {})
        for op in ("eq", "gt"):
            source = replace(scan, predicate=Expr(op, (field, literal)))
            plan = Plan((source, distinct), distinct.id, ("seq",), (sub,))
            restricted = propose_dependencies(Snapshot((table,), plan), limits)
            self.assertEqual([(d.table, d.columns, d.dependent) for d in restricted.dependencies],
                             [("t", ("year",), "seq")] if op == "eq" else [])
            self.assertFalse(limits.dependencies)
            for distinct_nulls in (False, True):
                keyed = replace(table, unique_keys=(UniqueKey(("seq",), distinct_nulls),))
                raw = Plan((source,), source.id, ("seq",), (replace(sub, root=source.id),))
                domain = propose_dependencies(Snapshot((keyed,), raw), limits)
                expected = restricted.dependencies if not distinct_nulls else ()
                self.assertEqual(domain.dependencies, expected)

    def test_decimal_subtotal_fanout_uses_only_joined_unique_keys(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import resolve_table_bounds

        fact = Table("fact", (Column("k", "Int64", True), Column("v", "Decimal(7,2)", True)), ())
        dim = Table("dim", (Column("id", "Int64", False), Column("bucket", "Int64", True)),
                    (UniqueKey(("id",), False),))
        scan = Scan("f", fact.name, (ScanColumn("k", "k"), ScanColumn("v", "v")), None, None)
        lookup = Scan("d", dim.name, (ScanColumn("id", "id"), ScanColumn("bucket", "bucket")), None, None)
        subtotal = AggregateTrait("v", "sum", "subtotal", "Decimal(35,2)", True, False, False)
        grouped = Aggregate("g", scan.id, ("k",), (subtotal,), "undefined", False)
        total = Aggregate("total", "j", (), (replace(subtotal, input="subtotal", output="amount"),), "undefined", False)
        true = Expr("literal", result_type="Bool", nullable=False, value=True)
        for key, cap, expected in (("id", None, "bag"), ("bucket", None, None),
                                   ("bucket", 10**17, "bag"), ("bucket", 10**17+1, None)):
            join = Join("j", grouped.id, lookup.id, "inner", (JoinKey("k", key),), true)
            plan = Plan((scan, grouped, lookup, join, total), total.id, ("amount",), ())
            snap = Snapshot((fact, dim), plan)
            schemas = ValidatedPlan(snap).schemas
            limits = [] if cap is None else [f"fact.v={cap}"]
            bound = resolve_table_bounds(10**18, [], snap.tables, decimal_abs_sums=limits)
            with self.subTest(key=key, cap=cap):
                self.assertEqual(proven_observation(snap, snap, before_evaluation=True,
                                                    schemas=(schemas, schemas), row_bound=bound), expected)

    def test_decimal_absolute_sum_boundary_rejects_an_explicit_opposite_infinity(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import resolve_table_bounds

        kind = "Decimal(35,0)"
        amounts = Table("amounts", (Column("v", kind, False),), ())
        scan = Scan("scan", amounts.name, (ScanColumn("v", "v"),), None, None)
        other = replace(scan, id="other")
        for literal, cap, expected in ((decimal.Literal(decimal.FINITE, 0), decimal.INF, "bag"),
                                       (decimal.Literal(decimal.FINITE, 0), decimal.INF+1, None),
                                       (decimal.Literal(decimal.NEG_INF), decimal.INF, None),
                                       (decimal.Literal(decimal.NEG_INF), decimal.INF-1, "bag")):
            expr = Expr("literal", result_type=kind, nullable=False, value=literal)
            extra = Project("extra", other.id, (Projection("v", expr),), False)
            merged = UnionAll("both", (UnionInput(scan.id, ("v",)), UnionInput(extra.id, ("v",))), ("v",), False)
            trait = AggregateTrait("v", "sum", "s", kind, True, False, False)
            agg = Aggregate("total", merged.id, (), (trait,), "undefined", False)
            snap = Snapshot((amounts,), Plan((scan, other, extra, merged, agg), agg.id, ("s",), ()))
            schema = ValidatedPlan(snap).schemas
            bound = resolve_table_bounds(10**18, [], snap.tables, decimal_abs_sums=[f"amounts.v={cap}"])
            with self.subTest(literal=literal, cap=cap):
                self.assertEqual(proven_observation(snap, snap, before_evaluation=True,
                                                    schemas=(schema, schema), row_bound=bound), expected)

    def test_decimal_sum_headroom_across_disjoint_groups(self):
        table = Table("items", (Column("k", "Int64", False), Column("v", "Decimal(23,2)", True)), ())
        scan = Scan("items", table.name, (ScanColumn("k", "k"), ScanColumn("v", "v")), None, None)
        total = AggregateTrait("v", "sum", "subtotal", "Decimal(35,2)", True, False, False)
        groups = Aggregate("groups", scan.id, ("k",), (total,), "undefined", False)
        value = Expr("column", column="subtotal")
        twice = Expr("add", args=(value, value), result_type=total.output_type, nullable=True)
        amounts = Project("amounts", groups.id, (Projection("v", twice),), False)
        result = Aggregate("result", amounts.id, (), (replace(total, output="total"),), "undefined", False)
        for repeat, bound, expected in ((False, 1_000_000, "bag"), (False, 10**12, None),
                                        (True, 100_000, "bag"), (True, 1_000_000, None)):
            nodes = (scan, groups, amounts)
            if repeat:
                copies = replace(scan, id="copies", columns=(ScanColumn("k", "other"),))
                cross = Join("cross", amounts.id, copies.id, "cross", (), Expr("literal", result_type="Bool", nullable=False, value=True))
                nodes += (copies, cross)
            plan = Plan((*nodes, replace(result, input=nodes[-1].id)), result.id, ("total",), ())
            snap = Snapshot((table,), plan)
            schemas = ValidatedPlan(snap).schemas
            with self.subTest(repeat=repeat, rows=bound):
                self.assertEqual(proven_observation(snap, snap, before_evaluation=True,
                                                    schemas=(schemas, schemas), row_bound=bound), expected)
        for operation, expected in (("div", "bag"), ("mul", None)):
            expr = replace(twice, kind=operation, args=(value, Expr("column", column="k")))
            projected = replace(amounts, columns=(Projection("v", expr),))
            snap = Snapshot((table,), Plan((scan, groups, projected, result), result.id, ("total",), ()))
            schemas = ValidatedPlan(snap).schemas
            with self.subTest(operation=operation):
                self.assertEqual(proven_observation(snap, snap, before_evaluation=True,
                                                    schemas=(schemas, schemas), row_bound=1_000_000), expected)

    def test_grouped_join_predicates_and_multiplicity(self):
        before, after = grouped_pair()
        self.assertTrue(equivalent(before, after))
        nodes = after.plan.nodes
        group = nodes[-1]
        variants = [
            (*nodes[:-2], replace(nodes[-2], kind="cross", keys=()), group),
            (*nodes[:-1], replace(group, aggregates=(replace(group.aggregates[0], distinct=True),))),
            (*nodes[:-1], replace(group, keys=("R.k",))),
        ]
        for changed in variants:
            output = (changed[-1].keys[0], "n")
            self.assertFalse(equivalent(before, replace(after, plan=replace(after.plan, nodes=changed, output=output))))

    def test_sort_terms_and_shared_relation_occurrences(self):
        before, _ = grouped_pair()
        key = SortOrder("n", True, False)
        sort = Sort("sorted", before.plan.root, (key,), None, "undefined")

        def ordered(spec):
            return replace(before, plan=replace(before.plan, root=spec.id, nodes=(*before.plan.nodes, spec)))

        self.assertTrue(equivalent(ordered(sort), ordered(sort)))
        self.assertFalse(equivalent(ordered(sort), ordered(replace(sort, order=(replace(key, ascending=False),)))))
        base = _snapshot()
        left, right, join = base.plan.nodes
        other = Project(right.id, left.id, (Projection("R.k", Expr("column", column="L.k")),), True)
        shared = replace(base, plan=replace(base.plan, nodes=(left, other, join)))
        self.assertTrue(equivalent(shared, shared))
        cross = replace(shared, plan=replace(shared.plan, nodes=(left, other, replace(join, kind="cross", keys=()))))
        self.assertFalse(equivalent(shared, cross))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_expanded_self_join_copies_keep_independent_rows_and_predicates(self):
        table = Table("t", (Column("k", "Int64", False),), ())
        true = Expr("literal", result_type="Bool", nullable=False, value=True)

        def arm(left, right, *, swap=False, comparison="lt"):
            scans = [Scan(name, "t", (ScanColumn("k", name),), None, None) for name in (left, right)]
            if swap:
                scans.reverse()
            join = Join("join" + left, scans[0].id, scans[1].id, "cross", (), true)
            args = (Expr("column", column=left), Expr("column", column=right))
            selected = Filter("selected" + left, join.id, Expr(comparison, args))
            return (*scans, join, selected), UnionInput(selected.id, (left,))

        shared, port = arm("a", "b")
        union = UnionAll("both", (port, port), ("value",), False)
        before = Snapshot((table,), Plan((*shared, union), union.id, union.output, ()))
        first, x = arm("a", "b", swap=True)
        for comparison, expected in (("lt", "VERIFIED_BOUNDED"), ("lte", "COUNTEREXAMPLE")):
            second, y = arm("c", "d", swap=True, comparison=comparison)
            nodes = (*first, *second, replace(union, inputs=(x, y)))
            after = replace(before, plan=replace(before.plan, nodes=nodes))
            schemas = (ValidatedPlan(before).schemas, ValidatedPlan(after).schemas)
            self.assertEqual(proven_observation(before, after, before_evaluation=True,
                                                row_bound=10**12, schemas=schemas),
                             "bag" if comparison == "lt" else None)
            reference = build_logical_kernel_problem_for_tests(before, after, 2, 4000)
            self.assertEqual(solve(reference, SOLVER, 2, 4000).status, expected)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_unused_membership_marker_does_not_merge_independent_scans(self):
        table = Table("t", (Column("k", "Int64", True),), ())
        true = Expr("literal", result_type="Bool", nullable=False, value=True)
        a, b, extra = (Scan(n, "t", (ScanColumn("k", n),), None, None) for n in ("a", "b", "extra"))
        product = Join("pair", a.id, b.id, "cross", (), true)
        before = Snapshot((table,), Plan((a, b, product), product.id, ("a", "b"), ()))
        keys = Aggregate("keys", extra.id, ("extra",), (), "undefined", False)
        marker = Join("marked", a.id, keys.id, "left", (JoinKey("a", "extra"),), true)
        pair = replace(product, left=marker.id)
        for unique in (True, False):
            middle = (keys, marker) if unique else (replace(marker, right=extra.id),)
            after = replace(before, plan=replace(before.plan, nodes=(a, extra, *middle, b, pair)))
            observed = proven_observation(before, after, before_evaluation=True, row_bound=10**18,
                                          schemas=(ValidatedPlan(before).schemas, ValidatedPlan(after).schemas),
                                          preserve_scan_order=False)
            self.assertEqual(observed, "bag" if unique else None)
            reference = build_logical_kernel_problem_for_tests(before, after, 2, 5000)
            self.assertEqual(solve(reference, SOLVER, 2, 5000).status, "VERIFIED_BOUNDED" if unique else "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_self_join_permutation_keeps_row_identity_and_nullable_string_equalities(self):
        table = Table("t", (Column("key", "String", True), Column("value", "Int64", False)), ())
        true = Expr("literal", result_type="Bool", nullable=False, value=True)

        def plan(names, order, edges, outputs):
            def column(i, field):
                return Expr("column", column=names[i] + field)

            scans = [Scan(name, "t", tuple(ScanColumn(k, name + k) for k in ("key", "value")), None, None)
                     for name in names]
            join = Join("pair", names[order[0]], names[order[1]], "cross", (), true)
            triple = replace(join, id="triple", left=join.id, right=names[order[2]])
            tests = tuple(Expr("eq", args=(column(i, "key"), column(j, "key"))) for i, j in edges)
            where = Filter("selected", triple.id, Expr("and", args=tests))
            project = Project("result", where.id, tuple(Projection(str(i), column(j, "value"))
                                                        for i, j in enumerate(outputs)), True)
            return Snapshot((table,), Plan((*scans, join, triple, where, project), project.id, ("0", "1"), ()))

        before = plan("abc", (0, 1, 2), ((0, 1), (1, 2)), (0, 1))
        for edges, outputs, status in (
            (((0, 1), (1, 2), (0, 2)), (0, 1), "VERIFIED_BOUNDED"),
            (((0, 1), (1, 2), (0, 2)), (0, 0), "COUNTEREXAMPLE"),
            (((0, 1), (2, 2)), (0, 1), "COUNTEREXAMPLE"),
        ):
            after = plan("xyz", (2, 0, 1), edges, outputs)
            observed = proven_observation(before, after, before_evaluation=True, row_bound=1_000_000,
                                          schemas=(ValidatedPlan(before).schemas, ValidatedPlan(after).schemas),
                                          preserve_scan_order=False)
            self.assertEqual(observed, "bag" if status == "VERIFIED_BOUNDED" else None)
            reference = build_logical_kernel_problem_for_tests(before, after, 2, 5000)
            self.assertEqual(solve(reference, SOLVER, 2, 5000).status, status)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_regular_row_model_proof_and_key_mutation(self):
        before, after = grouped_pair()
        generic = build_logical_kernel_problem_for_tests(before, after, 2, 3000)
        self.assertEqual(solve(generic, SOLVER, 2, 3000).status, "VERIFIED_BOUNDED")
        optimized = build_transformation_pair_problem(before, after, 2, 3000, observation_snapshot=before)
        self.assertEqual(optimized.proof_method, "logical_bag_congruence")
        *scans, join, group = after.plan.nodes
        mutated = replace(after, plan=replace(after.plan, nodes=(*scans, replace(join, kind="cross", keys=()), group)))
        problem = build_transformation_pair_problem(before, mutated, 2, 3000, observation_snapshot=before)
        self.assertIsNone(problem.proof_method)
        self.assertEqual(solve(problem, SOLVER, 2, 3000).status, "COUNTEREXAMPLE")
