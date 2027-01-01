"""Unstaged split Double reductions retain distinct sets and partial AVG counts."""

from dataclasses import replace
from itertools import permutations, product
import subprocess
import unittest

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import aggregate, floating, smt
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.average_limits import double_group_proof
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import KeyRowBound, TableRowBounds
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.conditional_proofs import logical_reductions
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.double_reductions import scheduled_averages
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.errors import RelationError
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Expr, Filter, Project, Projection, SnapshotError, Sort, SortOrder, UniqueKey, parse_snapshot,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.reduction_projection import independent_projection
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.aggregate_evaluation import AggregateEvaluator, FloatingSchedule
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.relation import Outcome, Relation, RelationFamily, Row
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.scalar import Value
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.solver import replay_input
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.split_aggregate import split_aggregate_observation, split_reduction_visits
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import (
    build_logical_kernel_problem_for_tests, build_transformation_pair_problem, solve,
)
from .test_double_average import double_average
from .test_double_distinct import NEG_ZERO, _direct, _evaluator, _value
from .test_integral_average import SOLVER
from .test_logical_congruence import split_distinct_pair


def _restrict(plan, value=2., columns=("x", "v"), *, extra=()):
    scan, *tail = plan.plan.nodes
    literal = Expr("literal", result_type="Double", value=floating.exact_bits(value).atom, nullable=False)
    comparisons = tuple(Expr("eq", (Expr("column", column=c), literal)) for c in columns) + extra
    test = comparisons[0] if len(comparisons) == 1 else Expr("and", comparisons)
    keep = Filter("keep", scan.id, test)
    nodes = tuple(replace(n, input=keep.id) if getattr(n, "input", None) == scan.id else n for n in tail)
    return replace(plan, plan=replace(plan.plan, nodes=(scan, keep, *nodes)))


def _change(plan, name, **changes):
    nodes = tuple(replace(n, **changes) if n.id == name else n for n in plan.plan.nodes)
    return replace(plan, plan=replace(plan.plan, nodes=nodes))


def _append(snapshot, node, output):
    plan = snapshot.plan
    return replace(snapshot, plan=replace(plan, nodes=(*plan.nodes, node), root=node.id, output=output))


class DoubleSplitTest(unittest.TestCase):
    def test_integer_distinct_precedes_conversion_even_at_a_rounding_collision(self):
        base = 1 << 53
        for kind in ("Int64", "Uint64"):
            direct, split = split_distinct_pair(False, distinct="avg", argument_type=kind)
            for plan in (direct, split):
                original = ValidatedPlan(plan)
                compiled = scheduled_averages(original)
                self.assertEqual(original.schemas, compiled.schemas)
                for n in compiled.snapshot.plan.nodes:
                    for t in getattr(n, "aggregates", ()):
                        if t.function == "avg":
                            self.assertTrue(t.binary64_average)
                            self.assertEqual(t.state.source_type, kind)
            plan = scheduled_averages(ValidatedPlan(direct)).snapshot
            evaluator = _evaluator(plan)
            group = plan.plan.node_map()["group"]
            lane = group.aggregates[0]
            kernel = evaluator.scalar.binary64
            value = floating.Binary64(floating.exact_bits(base))
            expected = kernel.div(kernel.add(value, value), kernel.from_integer(smt.int_value(2), "Uint64"))
            # The two different integers have the same Double encoding.
            # Count both, skip the repeated integer and the NULL.
            for data in set(permutations((base, base + 1, None, base))):
                rows = tuple(Row(smt.TRUE, {"x": Value(kind, smt.bool_value(x is None), smt.int_value(x or 0))})
                             for x in data)
                source = Relation((plan.tables[0].column_map()["x"],), rows)
                schedule = FloatingSchedule((smt.ZERO, smt.ZERO), (), lambda: smt.ZERO)
                result = evaluator.aggregates._aggregate_value(
                    group, lane, source, (smt.TRUE,) * len(rows), schedule=schedule)
                self.assertEqual(result.is_null, smt.FALSE)
                self.assertEqual(result.value, expected.bits)

    def test_integer_visit_state_is_private_and_retains_the_raw_type(self):
        raw = double_average()
        state = raw["plan"]["nodes"][-1]["aggregates"][0]["state"]
        for kind in ("binary64_average_v1", "integer_average_visits"):
            state.update(kind=kind, source_type="Int64")
            with self.assertRaises(SnapshotError):
                parse_snapshot(raw)
        direct, split = split_distinct_pair(False, distinct="avg")
        for source, name in ((direct, "group"), (split, "left"), (split, "merged")):
            plan = scheduled_averages(ValidatedPlan(source)).snapshot
            lane, *rest = plan.plan.node_map()[name].aggregates
            self.assertEqual(lane.state.kind, "integer_average_visits")
            for state in (replace(lane.state, source_type="Int32"), replace(lane.state, kind="binary64_average_v1")):
                faulty = _change(plan, name, aggregates=(replace(lane, state=state), *rest))
                with self.assertRaises(SnapshotError):
                    ValidatedPlan(faulty)

    def test_integer_visit_proof_checks_hidden_integer_order(self):
        direct, split = split_distinct_pair(True, average=True)

        def sort(side, ascending, *, rename=False):
            root = Sort("sorted", side.plan.root, (SortOrder("k", ascending, ascending),), None, "undefined")
            side = _append(side, root, ("n", "m"))
            if rename:
                outputs = tuple(Projection(name, Expr("column", column=name)) for name in ("n", "m"))
                side = _append(side, Project("outputs", root.id, outputs, True), ("n", "m"))
            return side

        a = sort(direct, True)
        for ascending in (False, True):
            b = sort(split, ascending, rename=True)
            proof = build_transformation_pair_problem(a, b, 10**18, observation_snapshot=a, structural_only=True)
            if ascending:
                self.assertEqual(proof.proof_method, "logical_split_reduction_visits")
                self.assertEqual(proof.observation_kind, "sequence")
            else:
                self.assertIsNone(proof)

    def test_integer_visit_proof_tracks_shared_payloads_through_consumers(self):
        bound = 10**18
        # A Double DISTINCT has an independent visit. An integer
        # DISTINCT could depend on the input order of an ordinary sum.
        for raw, distinct, allowed in (("Int64", "Double", True), ("Double", "Int64", False)):
            views = split_distinct_pair(False, average=True, distinct="avg",
                                        source_type=raw, argument_type=distinct)
            self.assertEqual(split_reduction_visits(*map(ValidatedPlan, views), bound) is not None, allowed)
        pair = split_distinct_pair(False, average=True, distinct="avg")
        for sides in (pair, pair[::-1]):
            self.assertIsNone(split_reduction_visits(*map(ValidatedPlan, sides), bound))
            aliases = (Projection("mean", Expr("column", column="n")),
                       Projection("copy", Expr("column", column="m")))
            copied = tuple(_append(p, Project("aliases", p.plan.root, aliases, True), ("mean", "copy"))
                           for p in sides)
            self.assertIsNone(split_reduction_visits(*map(ValidatedPlan, copied), bound))
            field = Expr("column", column="copy")
            for predicate, expected in ((Expr("exists", (field,)), True), (Expr("gt", (field, field)), False)):
                filtered = tuple(_append(p, Filter("test", p.plan.root, predicate), ("mean",)) for p in copied)
                self.assertEqual(split_reduction_visits(*map(ValidatedPlan, filtered), bound) is not None, expected)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_compiled_integer_visits_replay_the_same_missing_distinct(self):
        original, split = (scheduled_averages(ValidatedPlan(s)).snapshot
                           for s in split_distinct_pair(False, distinct="avg"))
        first, other = original.plan.node_map()["group"].aggregates
        wrong = _change(original, "group", aggregates=(replace(first, distinct=False), other))
        problem = build_transformation_pair_problem(
            wrong, split, 3, 20000, observation_snapshot=original, explicit_rows=True)
        # This second encoding compares the actual visit and flush
        # choices, with no restriction on the proper subtotals.
        self.assertFalse(problem.soundness_exclusions)
        rows = [{"k": None, "v": None, "x": i} for i in (1, 1, 4)]
        result = replay_input(problem, SOLVER, {"t": rows}, timeout_ms=20000)
        self.assertEqual(result.status, "COUNTEREXAMPLE", result.reason)
        self.assertEqual(result.witness_method, "binary64_ground_replay")

    def test_filtered_integer_average_separates_group_size_and_value_multiplicity(self):
        pair = split_distinct_pair(True, average=True, required_value=False,
                                   source_type="Int64", argument_type="Double", distinct="avg")

        def between(column, lo, hi):
            field = Expr("column", column=column)
            lower = Expr("literal", result_type="Int64", value=lo, nullable=False)
            return Expr("and", (Expr("lte", (lower, field)), Expr("lte", (field, replace(lower, value=hi)))))

        narrow = between("v", 1, 100000000)
        key = between("k", 1, 1)
        escape = Expr("or", (narrow, key))
        cap = KeyRowBound("t", ("k", "v"), 1)
        limits = TableRowBounds(10**18, {}, key_row_bounds=(cap,))
        for predicate, bound, expected in (
                (narrow, 3, "bag"),
                (escape, 3, None),
                (key, 3, None),
                (narrow, 10**18, None),
                (narrow, limits, "bag"),
                (narrow, replace(limits, key_row_bounds=(replace(cap, maximum=2),)), None),
                (narrow, replace(limits, key_row_bounds=(replace(cap, columns=("k", "v", "x")),)), None),
                (between("v", 0, 0), 10**18, "bag"),
                (between("v", 1, 1), 10**18, None),
                (between("v", 2**53 + 1, 2**53 + 1), 3, "bag")):
            with self.subTest(predicate=predicate, bound=bound):
                sides = [ValidatedPlan(_restrict(s, columns=("x",), extra=(predicate,))) for s in pair]
                for a, b in (sides, sides[::-1]):
                    self.assertEqual(split_aggregate_observation(a, b, bound), expected)

    def test_distinct_uses_storage_range_on_the_aliased_argument_only(self):
        pair = split_distinct_pair(True, average=True, required_value=False,
                                   source_type="Double", argument_type="Int64", distinct="avg")
        sides = tuple(map(ValidatedPlan, pair))
        for column, maximum, expected in (("x", 100000000, [0, 1]), ("k", 100000000, [0]),
                                          ("x", 1000000000, [0])):
            limits = TableRowBounds(10**18, {}, integer_ranges={("t", column): (0, maximum)})
            self.assertEqual(independent_projection(sides, limits, (), require_all=False), expected)
            self.assertIsNone(independent_projection(sides, limits, (), require_all=True))

    def test_integer_average_padding_requires_definite_null(self):
        _, split = split_distinct_pair(True, average=True, source_type="Int16", argument_type="Double", distinct="avg")
        _, mean = split.plan.node_map()["merged"].aggregates

        def pad(value):
            relation = Relation((), (Row(smt.TRUE, {mean.input: value}),))
            padded = AggregateEvaluator.pad_average_states(relation, (mean,))
            return padded.rows[0].values[mean.input]

        empty = pad(_value(None))
        self.assertEqual(empty.is_null, smt.TRUE)
        self.assertEqual(empty.average_metadata.count, smt.ZERO)
        self.assertIsNone(empty.binary64_state)
        for flag in (smt.FALSE, smt.symbol("maybe_null", smt.BOOL)):
            with self.assertRaisesRegex(RelationError, "missing integral AVG state"):
                pad(replace(_value(0), is_null=flag))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_explicit_mixed_partial_averages(self):
        for grouped, raw in product((False, True), repeat=2):
            pair = split_distinct_pair(grouped, average=True, required_value=False, distinct="avg",
                                       source_type="Int16" if raw else "Double",
                                       argument_type="Double" if raw else "Int16")
            a, b = [_restrict(s, columns=("x" if raw else "v",)) for s in pair]
            problem = build_transformation_pair_problem(a, b, 2, observation_snapshot=a, explicit_rows=True)
            self.assertIsNone(problem.proof_method)
            result = solve(problem, SOLVER, 2, 15000)
            self.assertEqual(result.status, "VERIFIED_BOUNDED", result.reason)

    def test_integer_average_rounding_boundary_keeps_the_count(self):
        pair = split_distinct_pair(True, average=True, source_type="Int16")
        exact = (1 << 38) + 1
        for a, b in (pair, pair[::-1]):
            sides = tuple(map(ValidatedPlan, (a, b)))
            self.assertEqual(split_aggregate_observation(*sides, exact), "bag")
            for rows in (exact + 1, 10**18):
                self.assertIsNone(split_aggregate_observation(*sides, rows))
                problem = build_transformation_pair_problem(
                    a, b, rows, observation_snapshot=pair[0], structural_only=True)
                self.assertEqual(problem.proof_method, "logical_split_reduction_visits")
                check = logical_reductions(a, b, pair[0], rows)
                self.assertEqual(check.prove_projection()["positions"], [0, 1])
                site, = check.schedule_proof()["matched_reductions"]
                self.assertEqual([(t["function"], t["distinct"]) for t in site["double_group_traits"]],
                                 [("count", True), ("avg", False)])
            self.assertIsNone(logical_reductions(a, b, pair[0], 1 << 64).schedule_proof())
            self.assertIsNone(split_reduction_visits(*sides, 1 << 64))

    def test_mixed_averages_require_stable_inputs_on_both_arms(self):
        for grouped in (False, True):
            pair = split_distinct_pair(grouped, average=True, required_value=False,
                                       source_type="Int64", argument_type="Double", distinct="avg")
            sides = [_restrict(s, columns=("x",)) for s in pair]
            for a, b in (sides, sides[::-1]):
                checked = tuple(map(ValidatedPlan, (a, b)))
                self.assertEqual(split_aggregate_observation(*checked, 2), "bag")
                self.assertIsNone(split_aggregate_observation(*checked, 3))
                check = logical_reductions(a, b, sides[0], 3)
                self.assertIsNotNone(check.schedule_proof())
                self.assertEqual(check.prove_projection()["positions"], [0, 1] if grouped else [0])
            self.assertIsNone(split_aggregate_observation(*map(ValidatedPlan, pair), 2))
            changed = _restrict(pair[1], 4., columns=("x",))
            self.assertIsNone(logical_reductions(sides[0], changed, sides[0], 3).schedule_proof())

    def test_distinct_integer_width_and_group_result_aliases(self):
        for kind, expected in (("Int16", [0, 1]), ("Int64", [0])):
            a, b = split_distinct_pair(True, average=True, required_value=False,
                                       source_type="Double", argument_type=kind, distinct="avg")
            original = b.plan.node_map()["checked"].columns
            names = ("key", "n1", "m1")
            columns = tuple(replace(c, output=name) for c, name in zip(original, names, strict=True))
            a = _append(a, Project("outputs", a.plan.root, columns, True), names)
            b = _change(b, "checked", columns=columns)
            b = replace(b, plan=replace(b.plan, output=names))
            check = logical_reductions(a, b, a, 10**18)
            self.assertIsNotNone(check.schedule_proof())
            self.assertEqual(check.prove_projection()["positions"], expected)
            key, n, m = columns
            swapped = _change(b, "checked", columns=(key, replace(n, expression=m.expression),
                                                     replace(m, expression=n.expression)))
            wider = _change(b, "pairs", keys=("k", "x", "v"))
            for changed in (swapped, wider):
                self.assertIsNone(logical_reductions(a, changed, a, 10**18).schedule_proof())

    def test_independent_results_and_matched_visits_make_different_claims(self):
        pair = split_distinct_pair(True, average=True, source_type="Double", argument_type="Double")
        for (a, b), expected in ((pair, ("group", "merged")), (pair[::-1], ("merged", "group"))):
            check = logical_reductions(a, b, pair[0], 2)
            self.assertEqual(check.observation, "bag")
            visible = check.prove_projection()
            self.assertEqual(visible["positions"], [0, 1])
            self.assertEqual(visible["columns"], ["k", "n"])
            site, = check.schedule_proof()["matched_reductions"]
            self.assertEqual((site["before"], site["after"]), expected)
            self.assertEqual([(t["function"], t["distinct"]) for t in site["double_group_traits"]],
                             [("count", True), ("avg", False)])
            proof = build_transformation_pair_problem(
                a, b, 2, observation_snapshot=pair[0], structural_only=True)
            self.assertEqual(proof.proof_method, "logical_split_reduction_visits")
            self.assertEqual(proof.formula_metadata()["input_semantic_mode"], a.semantic_mode)
            sides = tuple(map(ValidatedPlan, (a, b)))
            self.assertIsNone(independent_projection(sides, 2, ((2, True, False),), require_all=False))
            self.assertEqual(independent_projection(sides, 2, ((1, True, False),), require_all=False), [0, 1])

    def test_only_one_row_per_actual_group_eliminates_rounding_choices(self):
        pair = split_distinct_pair(True, average=True, source_type="Double", argument_type="Double", distinct="avg")
        sides = tuple(map(ValidatedPlan, pair))
        for column, maximum, expected in (("x", 1, None), ("k", 2, None), ("k", 1, "bag")):
            bound = TableRowBounds(10**18, {}, key_row_bounds=(KeyRowBound("t", (column,), maximum),))
            self.assertEqual(split_aggregate_observation(*sides, bound), expected)
        for distinct_nulls in (True, False):
            unique = UniqueKey(("k",), distinct_nulls)
            table = replace(pair[0].tables[0], unique_keys=(unique,))
            restricted = [ValidatedPlan(replace(s, tables=(table,))) for s in pair]
            self.assertEqual(split_aggregate_observation(*restricted, 10**18), None if distinct_nulls else "bag")

    def test_double_group_rechecks_use_two_rows_only_for_proven_equal_arguments(self):
        for grouped, filtered in product((False, True), repeat=2):
            pair = split_distinct_pair(grouped, average=True, source_type="Double", argument_type="Double")
            a, b = map(_restrict, pair) if filtered else pair
            for left, right in ((a, b), (b, a)):
                proof = double_group_proof(left, right, a, 10**18, 2000, "unused")
                kind, flag = ("key_rows", "--max-key-rows=t:k=") if grouped else ("table_rows", "--table-rows=t=")
                self.assertEqual(proof[kind]["replay_bounds"], [f"--rows={10**18}", flag + ("2" if filtered else "1")])
            self.assertIsNone(double_group_proof(a, b, a, 1, 2000, "unused"))
            self.assertIsNone(double_group_proof(a, _restrict(pair[1], 4.), a, 10**18, 2000, "unused"))

    def test_filter_on_hidden_bits_needs_matched_visits(self):
        pair = split_distinct_pair(True, average=True, source_type="Double", argument_type="Double", distinct="sum")
        named = []
        for s in pair:
            columns = (Projection("key", Expr("column", column="k")), Projection("total", Expr("column", column="n")))
            named.append(_append(s, Project("alias", s.plan.root, columns, False), ("key", "total")))
        total = Expr("column", column="total")
        absent = Expr("not", (Expr("exists", (total,)),))
        zero = Expr("literal", result_type="Double", value=floating.exact_bits(0.).atom, nullable=False)
        mask = Project("mask", "alias", (Projection("empty", absent),), False)
        a, b = [_append(s, mask, ("empty",)) for s in named]
        proof = build_transformation_pair_problem(a, b, 10**18, observation_snapshot=a, structural_only=True)
        self.assertEqual(proof.proof_method, "logical_reduction_projection")
        for predicate, expected in ((absent, True), (Expr("gt", (total, zero)), False)):
            having = Filter("having", "alias", predicate)
            a, b = [_append(s, having, ("key",)) for s in named]
            proof = build_transformation_pair_problem(a, b, 10**18, observation_snapshot=a, structural_only=True)
            self.assertEqual(proof.proof_method, "logical_reduction_projection" if expected
                             else "logical_split_reduction_visits")
            check = logical_reductions(a, b, a, 10**18)
            self.assertIsNotNone(check.schedule_proof())
            self.assertEqual(check.prove_projection() is not None, expected)

    def test_tied_extrema_support_direct_comparisons_but_arithmetic_can_reveal_zero_sign(self):
        x = Expr("column", column="extreme")
        one = Expr("literal", result_type="Double", value=floating.exact_bits(1.).atom, nullable=False)
        inverse = Expr("div", (one, x), result_type="Double", nullable=True)
        tests = [(Expr(op, (x, one)), True) for op in ("eq", "lt", "lte", "gt", "gte")]
        tests.extend((Expr(name, (x,), result_type="Bool", nullable=True), True)
                     for name in ("is_nan_double", "is_inf_double", "is_finite_double"))
        tests.extend([(Expr("eq", (x, one), null_safe=True), True),
                      (Expr("gt", (inverse, one)), False), (Expr("eq", (x, inverse)), False)])
        for op in ("min", "max"):
            pair = split_distinct_pair(True, average=True, source_type="Double", argument_type="Double", distinct=op)
            for predicate, expected in tests:
                sides = []
                for s in pair:
                    columns = (Projection("k", Expr("column", column="k")),
                               Projection("extreme", Expr("column", column="n")))
                    alias = Project("alias", s.plan.root, columns, False)
                    named = _append(s, alias, ("k", "extreme"))
                    sides.append(ValidatedPlan(_append(named, Filter("test", alias.id, predicate), ("k",))))
                actual = independent_projection(tuple(sides), 10**18, (), require_all=True)
                self.assertEqual(actual, [0] if expected else None, (op, predicate.kind))

    def test_schedule_matching_checks_the_input_and_the_distinct_key(self):
        a, b = split_distinct_pair(True, average=True, source_type="Double", argument_type="Double", distinct="min")
        wrong_key = _change(b, "pairs", keys=("k", "x", "v"))
        for left, right in ((a, wrong_key), (_restrict(a), _restrict(b, 4.))):
            check = logical_reductions(left, right, left, 2)
            self.assertIsNone(check.schedule_proof())
            self.assertIsNone(check.prove_projection())
            self.assertIsNone(split_reduction_visits(ValidatedPlan(left), ValidatedPlan(right), 2))

    def test_ordinary_trees_cannot_be_split_into_independent_visits(self):
        a, b = split_distinct_pair(False, source_type="Double", argument_type="Double", distinct="sum")
        for bound in (2, 10**18):
            self.assertIsNotNone(split_reduction_visits(ValidatedPlan(a), ValidatedPlan(b), bound))
        # Delete the DISTINCT on both sides. A single input order and
        # merge tree now serve both sums on the direct side only.
        first, second = a.plan.node_map()["group"].aggregates
        direct = _change(a, "group", aggregates=(replace(first, distinct=False), second))
        b = _change(b, "left", input="a")
        split = replace(b, plan=replace(b.plan, nodes=tuple(n for n in b.plan.nodes if n.id != "pairs")))
        for x, y in ((direct, split), (split, direct)):
            self.assertIsNone(split_reduction_visits(ValidatedPlan(x), ValidatedPlan(y), 3))
            self.assertIsNone(build_transformation_pair_problem(x, y, 3, observation_snapshot=direct,
                                                                structural_only=True))

    def test_cover_every_tree_on_four_leaves_including_a_null(self):
        def trees(items):
            if len(items) == 1:
                yield items[0]
            for i in range(1, len(items)):
                for x, y in product(trees(items[:i]), trees(items[i:])):
                    yield x if y is None else y if x is None else (x, y)

        for items in ((0, 1, 2, 3), (0, 1, None, 2), (None, None)):
            direct, split = set(), set()
            for order in permutations(items):
                direct.update(trees(order))
                for boundary in product((False, True), repeat=len(items) - 1):
                    cuts = [0, *(i for i, cut in enumerate(boundary, 1) if cut), len(order)]
                    partials = [trees(order[i:j]) for i, j in zip(cuts, cuts[1:])]
                    for states in product(*partials):
                        for visit in permutations(states):
                            split.update(trees(visit))
            self.assertEqual(direct, split)

    def test_partial_averages_add_sums_and_counts_before_division(self):
        mean, = parse_snapshot(double_average()).plan.nodes[-1].aggregates
        kernel = floating.Kernel(smt.Script())

        def partial(*numbers):
            values = tuple(Value("Double", smt.bool_value(x is None), floating.exact_bits(x or 0)) for x in numbers)
            guards = tuple(smt.not_(v.is_null) for v in values)
            return aggregate.binary64_total(mean, values, guards, kernel, (smt.ZERO,) * max(len(values)-2, 0),
                                            phase="intermediate")

        left, right, absent = partial(1, None, 2), partial(4), partial(None)
        self.assertEqual(left.binary64_state.count, smt.int_value(2))
        self.assertEqual(right.binary64_state.count, smt.ONE)
        self.assertEqual(absent.binary64_state.count, smt.ZERO)
        self.assertEqual(absent.is_null, smt.TRUE)
        total = kernel.add(kernel.add(floating.ONE, floating.Binary64(floating.exact_bits(2))),
                           floating.Binary64(floating.exact_bits(4)))
        expected = kernel.div(total, kernel.from_integer(smt.int_value(3), "Uint64"))
        for merge in (smt.ZERO, smt.ONE):
            result = aggregate.binary64_total(mean, (left, absent, right), (smt.TRUE, smt.FALSE, smt.TRUE),
                                              kernel, (merge,), phase="final")
            self.assertEqual((result.is_null, result.value, result.binary64_state), (smt.FALSE, expected.bits, None))
        with self.assertRaises(RelationError):
            aggregate.binary64_total(mean, (_value(0),), (smt.TRUE,), kernel, (), phase="final")

    def test_final_state_must_come_from_one_matching_average(self):
        _, plan = split_distinct_pair(True, average=True, source_type="Double", argument_type="Double", distinct="avg")
        ValidatedPlan(plan)
        nodes = plan.plan.node_map()
        a, b = nodes["merged"].aggregates
        for final in ((a, replace(b, input=a.input)), (a, replace(b, state=replace(b.state, nullable=True)))):
            with self.assertRaises(SnapshotError):
                ValidatedPlan(_change(plan, "merged", aggregates=final))
        # A scalar in a padding column would be consumed as a state.
        *columns, pad = nodes["x"].columns
        altered = replace(pad, expression=Expr("column", column="n"))
        with self.assertRaises(SnapshotError):
            ValidatedPlan(_change(plan, "x", columns=(*columns, altered)))

    def test_split_proof_checks_bounds_filters_and_deduplication_keys(self):
        for grouped, op in product((False, True), ("avg", "sum", "min", "max", "count")):
            pair = split_distinct_pair(grouped, average=True, source_type="Double", argument_type="Double", distinct=op)
            a, b = map(ValidatedPlan, pair)
            self.assertEqual(split_aggregate_observation(a, b, 1), "bag")
            self.assertIsNone(split_aggregate_observation(a, b, 2))
            for x, y in ((a, b), (b, a)):
                self.assertIsNotNone(split_reduction_visits(x, y, 10**18))
                self.assertIsNone(split_reduction_visits(x, y, 1 << 64))
            left, right = map(ValidatedPlan, map(_restrict, pair))
            for before, after in ((left, right), (right, left)):
                self.assertEqual(split_aggregate_observation(before, after, 2), "bag")
                # The ordinary AVG still sees the full bag of repeated values.
                self.assertIsNone(split_aggregate_observation(before, after, 10**18))
            self.assertIsNone(split_aggregate_observation(left, ValidatedPlan(_restrict(pair[1], 4.)), 2))
            both_zeros = [ValidatedPlan(_restrict(plan, -0.)) for plan in pair]
            self.assertIsNone(split_aggregate_observation(*both_zeros, 2))
            inner = right.snapshot.plan.node_map()["pairs"]
            wrong = _change(right.snapshot, inner.id, keys=(*inner.keys, "v"))
            self.assertIsNone(split_aggregate_observation(left, ValidatedPlan(wrong), 2))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_one_input_exposes_an_incorrect_extremum_before_two_row_search(self):
        for op in ("min", "max"):
            direct, split = split_distinct_pair(True, source_type="Double", argument_type="Double")
            for name in ("group", "right", "merged"):
                where = direct if name == "group" else split
                *prefix, last = where.plan.node_map()[name].aggregates
                changed = _change(where, name, aggregates=(*prefix, replace(last, function=op)))
                if name == "group":
                    direct = changed
                else:
                    split = changed
            key, payload = split.plan.node_map()["b"].columns
            zero = Expr("literal", result_type="Double", nullable=False, value=0)
            wrong = _change(split, "b", columns=(key, replace(payload, expression=zero)))
            problem = build_transformation_pair_problem(direct, wrong, 2, 5000, observation_snapshot=direct)
            result = solve(problem, SOLVER, 2, 5000)
            self.assertEqual(result.status, "COUNTEREXAMPLE", result.reason)
            row, = result.witness["t"]
            self.assertEqual(row["v"]["bits"], "3ff0000000000000")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_two_distinct_sums_can_choose_opposite_zero_payloads(self):
        plan = _direct("sum")
        scan, group = plan.plan.nodes
        first, = group.aggregates
        group = replace(group, aggregates=(first, replace(first, output="other")))
        plan = replace(plan, plan=replace(plan.plan, nodes=(scan, group), output=("avg", "other")))
        evaluator = _evaluator(plan)
        rows = tuple(Row(smt.TRUE, {"k": Value("Int32", smt.FALSE, smt.ZERO), "v": _value(bits)})
                     for bits in (0, NEG_ZERO))
        source = RelationFamily((Outcome(smt.TRUE, Relation(plan.tables[0].columns, rows), smt.FALSE),))
        outcome, = evaluator.aggregates.floating_family(group, source).outcomes
        result, = outcome.relation.rows
        script = evaluator.scalar.script
        script.assert_term(outcome.enabled)
        for choice in outcome.choices:
            script.assert_term(smt.and_(*choice.range_constraints()))
        script.assert_obligation(smt.and_(smt.eq(result.values["avg"].value, smt.ZERO),
                                          smt.eq(result.values["other"].value, smt.int_value(NEG_ZERO))))
        answer = subprocess.run([SOLVER, "-in"], input=script.render(), text=True,
                                capture_output=True, check=True, timeout=10)
        self.assertEqual(answer.stdout.strip(), "sat")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_distinct_sum_and_average_replay_different_results(self):
        direct, split = split_distinct_pair(True, source_type="Double", argument_type="Double", distinct="avg")
        first, other = direct.plan.node_map()["group"].aggregates
        wrong = _change(direct, "group", aggregates=(replace(first, function="sum", state=None), other))
        problem = build_transformation_pair_problem(wrong, split, 2, observation_snapshot=direct, explicit_rows=True)
        result = solve(problem, SOLVER, 2, 10000)
        self.assertEqual(result.status, "COUNTEREXAMPLE", result.reason)
        self.assertEqual(result.witness_method, "binary64_ground_replay")
        a, b = result.witness["t"]
        self.assertEqual(a["k"], b["k"])
        self.assertEqual({a["x"]["bits"], b["x"]["bits"]}, {"0000000000000000", "3ff0000000000000"})

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_padded_average_and_sum_match_empty_and_singleton_groups(self):
        for grouped, average in product((False, True), repeat=2):
            a, b = split_distinct_pair(grouped, average=average, source_type="Double",
                                       argument_type="Double", distinct="avg")
            for bound in (0, 1):
                problem = build_logical_kernel_problem_for_tests(a, b, bound, 5000)
                result = solve(problem, SOLVER, bound, 5000)
                self.assertEqual(result.status, "VERIFIED_BOUNDED", result.reason)
            # Distinct and ordinary multiplicities remain separate. Change
            # the input field of the real partial without disturbing its type.
            if not grouped:
                right = b.plan.node_map()["b"]
                key, value = right.columns
                wrong = _change(b, "b", columns=(key, replace(value, expression=Expr("column", column="x"))))
                problem = build_transformation_pair_problem(a, wrong, 1, observation_snapshot=a)
                result = solve(problem, SOLVER, 1, 10000)
                self.assertEqual(result.status, "COUNTEREXAMPLE", result.reason)
