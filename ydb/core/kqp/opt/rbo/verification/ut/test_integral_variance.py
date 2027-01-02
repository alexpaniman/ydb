"""Regression cases for native Welford state updates, merges and finalization."""

from dataclasses import asdict, replace
from fractions import Fraction
from itertools import combinations, permutations
import math
import operator
import unittest

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import average_probe, floating, floating_replay, moment_inputs, smt
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import TableRowBounds
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.conditional_proofs import verify_logical_inputs
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.conditions import Condition
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.integral_variance import (
    rounded_sqrt, deviation_profile, sequential_sample_deviation, stable_variance_domain,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Column, Expr, Filter, Join, Project, Projection, ScanColumn, SnapshotError, VarianceStateType, parse_snapshot,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.logical_congruence import proven_observation
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.relation import Database, Evaluator, Relation, Row
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.scalar import Encoder, Value
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import build_transformation_pair_problem, replay_input, solve
from .test_integral_average import SOLVER, snapshot


def _distinct_deviation(*, grouped=True, source_type="Int64"):
    raw = snapshot(source_type, True, grouped=grouped, binary64=True)
    scan, group = raw["plan"]["nodes"]
    table = raw["schema"]["tables"][0]
    for name, kind in (("id", "Int64"), ("unused", "Double")):
        table["columns"].append({"name": name, "type": kind, "nullable": False})
        scan["columns"].append({"source": name, "output": name})
    table["unique_keys"] = [{"columns": ["id"], "nulls_distinct": False}]
    group["aggregates"][0].update(function="stddev_samp", distinct=True, output="sd",
                                  state=asdict(VarianceStateType(source_type, True)))
    raw["plan"]["output"][-1] = "sd"
    return parse_snapshot(raw)


def _expanded_deviation(direct, extra=()):
    scan, group = direct.plan.nodes
    inner = replace(group, id="unique", keys=(*group.keys, "v", *extra), aggregates=())
    plain = replace(group, input=inner.id, aggregates=(replace(group.aggregates[0], distinct=False),))
    return replace(direct, plan=replace(direct.plan, nodes=(scan, inner, plain)))


class DistinctDeviationTest(unittest.TestCase):
    def test_fold_checks_exact_keys_and_recomputes_order_independence(self):
        for grouped in (False, True):
            direct = _distinct_deviation(grouped=grouped)
            scan, group = direct.plan.nodes
            grouped_values = _expanded_deviation(direct)
            wrong = _expanded_deviation(direct, ("id",))
            for left, right in ((direct, grouped_values), (grouped_values, direct)):
                self.assertEqual(build_transformation_pair_problem(
                    left, right, 2, observation_snapshot=direct).proof_method, "logical_bag_congruence")
                # Welford can round differently. The structural proof
                # matches each order of the raw, deduplicated integers.
                self.assertEqual(build_transformation_pair_problem(
                    left, right, 10**18, observation_snapshot=direct).proof_method, "logical_distinct_reduction")
                self.assertFalse(verify_logical_inputs(left, right, direct, 3, Condition.AVERAGE).proved)
                for upper, stable in ((3, True), (4, False)):
                    bound = TableRowBounds(10**18, {}, integer_ranges={("T", "v"): (1, upper)})
                    self.assertEqual(verify_logical_inputs(left, right, direct, bound, Condition.AVERAGE).proved, stable)
                check = verify_logical_inputs(
                    left, right, direct, 10**18, Condition.MOMENT)
                self.assertTrue(check.proved)
                self.assertEqual(check.inputs, [{"argument": "v", "keys": list(group.keys), "type": "Int64",
                                                 "node": group.id, "input": scan.id, "function": "stddev_samp",
                                                 "distinct": True}])
            self.assertFalse(verify_logical_inputs(direct, wrong, direct, 2, Condition.AVERAGE).proved)
            self.assertFalse(verify_logical_inputs(direct, wrong, direct, 3, Condition.MOMENT).proved)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_rounding_example_uses_three_distinct_values_in_both_directions(self):
        direct = _distinct_deviation()
        expanded = _expanded_deviation(direct)
        for left, right in ((direct, expanded), (expanded, direct)):
            probe = average_probe.prepare(left, right, direct, 10**18, 5000)
            result = average_probe.check(probe, SOLVER, 10**18, 5000)
            self.assertEqual(result["status"], "UNKNOWN")
            example = result["rounding_example"]
            rows = example["witness"]["T"]
            self.assertEqual(example["sample_bounds"]["row_bound"], 3)
            self.assertEqual(sorted(r["v"] for r in rows), [1, 2, 4])
            self.assertEqual(len({r["k"] for r in rows}), 1)
            self.assertEqual(len({r["result_hex"] for r in example["reductions"]}), 2)

    def test_masks_raw_integer_duplicates_before_conversion(self):
        plan = _distinct_deviation()
        script = smt.Script()
        encoder = Encoder(script, semantic_mode=plan.semantic_mode)
        evaluator = Evaluator(plan, Database(plan, 1, script), encoder)
        _, group = plan.plan.nodes
        x = 2**53
        self.assertEqual(float(x), float(x + 1))
        rows = tuple(Row(smt.TRUE, {"k": Value("Int32", smt.FALSE, smt.int_value(key)),
                                    "v": Value("Int64", smt.bool_value(v is None), smt.int_value(v or 0))})
                     for key, v in ((0, x), (1, None), (0, x), (0, x + 1), (2, x)))
        result = evaluator.aggregates.reduce(group, Relation(plan.tables[0].columns[:2], rows))
        outputs = [row.values["sd"] for row in result.rows if row.present == smt.TRUE]
        self.assertEqual([v.is_null for v in outputs], [smt.FALSE, smt.TRUE, smt.FALSE])
        kernel = encoder.binary64
        first = kernel.variance_init(kernel.from_integer(smt.int_value(x), "Int64"))
        both = kernel.variance_update(first, kernel.from_integer(smt.int_value(x + 1), "Int64"))
        self.assertEqual(outputs[0].value, kernel.stddev_sample_finish(both).bits)
        self.assertEqual(outputs[2].value, kernel.stddev_sample_finish(first).bits)

    def test_rejects_distinct_deviation_with_independent_visits(self):
        for source in ("Int64", "Double"):
            plan = _distinct_deviation(source_type=source)
            scan, group = plan.plan.nodes
            additional = replace(group.aggregates[0], output="other", distinct=False)
            for change in (replace(group, phase="intermediate"),
                           replace(group, aggregates=(*group.aggregates, additional))):
                with self.assertRaises(SnapshotError):
                    ValidatedPlan(replace(plan, plan=replace(plan.plan, nodes=(scan, change))))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_deleting_distinct_has_a_replayable_two_row_witness(self):
        for grouped in (False, True):
            direct = _distinct_deviation(grouped=grouped)
            scan, group = direct.plan.nodes
            changed = replace(group, aggregates=(replace(group.aggregates[0], distinct=False),))
            ordinary = replace(direct, plan=replace(direct.plan, nodes=(scan, changed)))
            for left, right in ((direct, ordinary), (ordinary, direct)):
                problem = build_transformation_pair_problem(left, right, 2, observation_snapshot=direct)
                result = solve(problem, SOLVER, 2, 10000)
                self.assertEqual((result.status, result.witness_method), ("COUNTEREXAMPLE", "binary64_ground_replay"))
                a, b = result.witness["T"]
                self.assertNotEqual(a["id"], b["id"])
                self.assertIsNotNone(a["v"])
                self.assertEqual(a["v"], b["v"])
                if grouped:
                    self.assertEqual(a["k"], b["k"])


class IntegralVarianceTest(unittest.TestCase):
    def test_only_square_roots_need_rounding_in_the_deviation_samples(self):
        arithmetic = {"add": operator.add, "sub": operator.sub, "mul": operator.mul, "div": operator.truediv}
        for op, *args in floating_replay._deviation_operations():
            with self.subTest(op=op, args=args):
                for value in args:
                    self.assertEqual(value, float(value))
                if op == "sqrt":
                    self.assertEqual(rounded_sqrt(*args), math.sqrt(*args))
                else:
                    exact = arithmetic[op](*map(Fraction, args))
                    self.assertEqual(arithmetic[op](*map(float, args)), exact)
        triple = floating_replay.REPEATED_MEASURES
        self.assertEqual(sum(triple), 0)
        self.assertEqual(sum(set(triple)) / len(set(triple)), 1)
        for order in permutations(triple):
            self.assertEqual(sequential_sample_deviation(order), math.sqrt(12.))

    def test_exact_inputs_to_ground_deviation_equations(self):
        for pair in (floating_replay.DEVIATION_PAIR, floating_replay.UNIT_COEFFICIENT_PAIR):
            low, high = pair
            delta = high - low
            total = high + low
            self.assertEqual((total % 2, delta % 2), (0, 0))
            for value in (*pair, total, delta, delta**2):
                self.assertEqual(float(value), value)
            mean = total // 2
            m2 = delta**2 // 2
            root = rounded_sqrt(float(m2))
            if pair == floating_replay.DEVIATION_PAIR:
                self.assertEqual(mean, 1)
                self.assertEqual(root, math.sqrt(8.))
            else:
                self.assertEqual(mean**2 - m2, 1)
                self.assertEqual(root, mean)
            for order in (pair, pair[::-1]):
                self.assertEqual(sequential_sample_deviation(order), root)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_paired_groups_expose_a_changed_coefficient_filter(self):
        base = _distinct_deviation()
        scan, group = base.plan.nodes
        keys = tuple(Expr("eq", (Expr("column", column="k"),
                                Expr("literal", result_type="Int32", nullable=False, value=k))) for k in (11, 23))
        keep = Filter("keep", scan.id, Expr("or", keys))
        mean = parse_snapshot(snapshot("Int64", True, grouped=True, binary64=True)).plan.nodes[1].aggregates[0]
        group = replace(group, input=keep.id, aggregates=(replace(group.aggregates[0], distinct=False), mean))
        ratio = Expr("div", (Expr("column", column="sd"), Expr("column", column="avg")),
                     result_type="Double", nullable=True)

        def threshold(cutoff):
            value = Expr("literal", value=floating.exact_bits(cutoff).atom, nullable=False, result_type="Double")
            node = Filter("having", group.id, Expr("gt", (ratio, value)))
            return replace(base, plan=replace(base.plan, nodes=(scan, keep, group, node), root=node.id))

        before, after = threshold(1.5), threshold(3.)

        def build():
            return build_transformation_pair_problem(before, after, 4, observation_snapshot=before, explicit_rows=True)

        problem = build()
        self.assertIsNotNone(moment_inputs.deviation_groups(problem))
        result = solve(problem, SOLVER, 4, 10000)
        self.assertEqual((result.status, result.witness_method), ("COUNTEREXAMPLE", "binary64_ground_replay"))
        rows = result.witness["T"]
        self.assertEqual([(r["k"], r["v"]) for r in rows], [(11, -1), (11, 3), (23, -1), (23, 3)])
        self.assertEqual(len({r["id"] for r in rows}), 4)
        pinned = build()
        repeated = replay_input(pinned, SOLVER, result.witness, timeout_ms=10000)
        self.assertEqual(moment_inputs.deviation_groups(pinned), smt.TRUE)
        self.assertEqual(repeated.status, "COUNTEREXAMPLE", repeated.reason)
        self.assertEqual(repeated.witness_method, "binary64_ground_replay")
        # Replacing one measurement in each pair by its peer gives
        # zero deviation. The same replay path must reject these rows.
        same = {"T": [{**r, "v": 3} for r in rows]}
        self.assertNotEqual(replay_input(build(), SOLVER, same, timeout_ms=5000).status, "COUNTEREXAMPLE")

    def test_scan_choices_match_after_splitting_a_filter(self):
        # Both plans admit these two different answers for the same three rows.
        self.assertNotEqual(sequential_sample_deviation((1, 9, 10)), sequential_sample_deviation((1, 10, 9)))
        base = parse_snapshot(snapshot("Int64", True, grouped=True, binary64=True))
        scan, group = base.plan.nodes
        mean, = group.aggregates
        deviation = replace(mean, function="stddev_samp", output="sd", state=VarianceStateType("Int64", True))
        key, value = (Expr("gt", (Expr("column", column=c), Expr("literal", result_type=t, value=0, nullable=False)))
                      for c, t in (("k", "Int32"), ("v", "Int64")))
        both = Filter("both", scan.id, Expr("and", (key, value)))
        first = Filter("first", scan.id, value)
        last = Filter("last", first.id, key)
        mapped = Project("map", last.id, tuple(Projection(c, Expr("column", column=c)) for c in ("v", "k")), True)

        def plan(*inputs, traits=(mean, deviation), keys=("k",)):
            result = replace(group, input=inputs[-1].id, aggregates=traits, keys=keys)
            output = ("k", *(t.output for t in traits))
            return replace(base, plan=replace(base.plan, nodes=(scan, *inputs, result), output=output))

        def proof(a, b, allow_scan=True):
            return proven_observation(a, b, before_evaluation=True, row_bound=10**18,
                                      schemas=(ValidatedPlan(a).schemas, ValidatedPlan(b).schemas),
                                      preserve_scan_order=allow_scan)

        for traits in ((deviation,), (mean,), (mean, deviation)):
            left = plan(both, traits=traits)
            right = plan(first, last, mapped, traits=traits)
            for a, b in ((left, right), (right, left)):
                self.assertIsNone(proof(a, b, allow_scan=False))
                self.assertEqual(proof(a, b), "bag")
                problem = build_transformation_pair_problem(a, b, 10**18, 2000, observation_snapshot=a)
                self.assertEqual(problem.proof_method, "logical_bag_congruence")

        # Keep the visible column order when permuting or duplicating states.
        original = plan(both)
        permuted = plan(first, last, traits=(deviation, mean))
        copied = plan(first, last, traits=(mean, deviation, replace(mean, output="copy")))
        constant = Projection("v", Expr("literal", result_type="Int64", value=1, nullable=True))
        for changed in (plan(first), plan(first, last, keys=("k", "v")),
                        plan(first, last, replace(mapped, ordered=False)),
                        plan(first, last, replace(mapped, columns=(constant, mapped.columns[1]))),
                        replace(permuted, plan=replace(permuted.plan, output=original.plan.output)),
                        replace(copied, plan=replace(copied.plan, output=original.plan.output)),
                        replace(original, plan=replace(original.plan, nodes=(
                            replace(scan, storage="column"), *original.plan.nodes[1:])))):
            self.assertIsNone(proof(original, changed))
            self.assertIsNone(proof(changed, original))

    def test_reduction_arguments_may_agree_only_on_selected_rows(self):
        base = parse_snapshot(snapshot("Int64", True, grouped=True, binary64=True))
        scan, group = base.plan.nodes
        mean, = group.aggregates
        deviation = replace(mean, function="stddev_samp", output="sd", state=VarianceStateType("Int64", True))
        table, = base.tables
        extra = ("w", "z")
        table = replace(table, columns=(*table.columns, *(Column(c, "Int64", True) for c in extra)))
        scan = replace(scan, columns=(*scan.columns, *(ScanColumn(c, c) for c in extra)))
        v, w, z = (Expr("column", column=c) for c in ("v", "w", "z"))
        same = Expr("eq", (v, w))
        positive = Expr("gt", (v, Expr("literal", result_type="Int64", value=0, nullable=False)))
        transitive = Expr("and", (Expr("eq", (v, z)), Expr("eq", (z, w))))

        def plan(predicate, column):
            selected = Filter("selected", scan.id, predicate)
            traits = (replace(mean, input=column), replace(deviation, input=column))
            result = replace(group, input=selected.id, aggregates=traits)
            return ValidatedPlan(replace(base, tables=(table,), plan=replace(
                base.plan, nodes=(scan, selected, result), output=("k", "avg", "sd"))))

        for predicate, expected in ((same, "bag"), (transitive, "bag"), (Expr("and", (same, positive)), "bag"),
                                    (Expr("or", (same, positive)), None), (Expr("not", (same,)), None),
                                    (Expr("eq", (v, z)), None), (replace(same, null_safe=True), None)):
            for left, right in (("v", "w"), ("w", "v")):
                a, b = plan(predicate, left), plan(predicate, right)
                with self.subTest(predicate=predicate, left=left):
                    self.assertEqual(proven_observation(a.snapshot, b.snapshot, before_evaluation=True,
                                                        schemas=(a.schemas, b.schemas), row_bound=10**18), expected)

    def test_subbags_respect_observed_multiplicities_and_every_reduction(self):
        examples = [
            ([], True), ([None, 0, 0, 1, 1], True), ([0, 1, 1, 6], False),
            ([24, 103, 619, 968], False), ([3, 3, 3, 3, 3], True),
            ([2**62, 2**62 + 1, 2**62 + 2, 2**62 + 3], True),
        ]
        for values, expected in examples:
            with self.subTest(values=values):
                group = deviation_profile("Int64", [(v, 1) for v in values], check_subbags=True)
                self.assertTrue(group["admitted"])
                self.assertEqual(group["subbags_stable"], expected)
                separate = all(deviation_profile("Int64", [(v, 1) for v in subbag])["admitted"]
                               for size in range(len(values) + 1) for subbag in combinations(values, size))
                self.assertEqual(group["subbags_stable"], separate)

    def test_returned_deviation_and_all_proper_state_means(self):
        def check(values):
            return deviation_profile("Int64", [(v, 1) for v in values])
        # These three orders give two different M2 values that finish alike.
        self.assertEqual(check([0, 1, 7])["min_stddev_hex"], math.sqrt(43/3).hex())
        self.assertTrue(check([0, 1, 7])["admitted"])
        self.assertFalse(check([0, 1, 3])["admitted"])
        self.assertTrue(stable_variance_domain((2, 3), 6, 6))
        self.assertFalse(stable_variance_domain((2, 3), 7, 7))
        self.assertTrue(stable_variance_domain((0, 1), 2, 10**18))
        self.assertFalse(stable_variance_domain((0, 1), 3, 10**18))
        risk = check([2]*6 + [3])
        self.assertFalse(risk["admitted"])
        self.assertEqual((risk["min_stddev_hex"], risk["max_stddev_hex"]),
                         ("0x1.83091e6a7f7e6p-2", "0x1.83091e6a7f7e8p-2"))
        self.assertFalse(check([3002399751580331]*4)["admitted"])

    def test_partial_means_and_asymmetric_merge_corrections(self):
        # Using only the merged pair mean would certify the first triple.
        # Computing just one orientation of a 3+5 merge loses the second minimum.
        cases = [
            ([(-1001, 1), (2**53 - 1, 1), (2**53 + 1, 1)],
             "0x1.279a74590355dp+52", "0x1.279a74590355ep+52"),
            ([(23, 1), (423, 1), (2**45 - 3, 6)],
             "0x1.da051794f43c7p+43", "0x1.da051794f43c9p+43"),
        ]
        for runs, low, high in cases:
            result = deviation_profile("Int64", runs)
            self.assertFalse(result["admitted"])
            self.assertEqual((result["min_stddev_hex"], result["max_stddev_hex"]), (low, high))

    def test_repeated_triples_across_the_exact_pair_mean_boundary(self):
        # Check the arithmetic lemma against every row order and binary
        # merge, including differences whose squares need rounding.
        boundary = 1 << 52
        points = (-boundary, -boundary + 1, -3, 0, 1, 2**27 - 1, boundary - 1, boundary)
        for x in points:
            for y in points:
                for scale in (1, 1024):
                    profile = deviation_profile("Int64", [(scale * x, 2), (scale * y, 1)])
                    self.assertTrue(profile["admitted"], (x, y, scale, profile))
        for runs in ([(boundary, 2), (boundary + 1, 1)], [(1, 1), (2, 1), (4, 1)], [(7, 2), (9, 2)]):
            self.assertFalse(deviation_profile("Int64", runs)["admitted"], runs)

    def test_q39_second_coefficient_threshold(self):
        for last, expected in [(422, (False, False)), (423, (False, True)), (424, (True, True))]:
            result = deviation_profile("Int64", [(7, 2), (91, 1), (last, 1)])
            mean = (105 + last) / 4
            self.assertEqual(tuple(float.fromhex(result[key]) / mean > 1.5
                                   for key in ("min_stddev_hex", "max_stddev_hex")), expected)

    def test_checked_histograms_and_search_budget(self):
        for rows in ([], [(None, 10**18)], [(None, 100), (2**63-1, 2)], [(4, 10**18)]):
            self.assertTrue(deviation_profile("Int64", rows)["admitted"])
        self.assertFalse(deviation_profile("Int64", [(4, 9), (3, 1)])["admitted"])
        self.assertFalse(stable_variance_domain(tuple(range(20)), 1, 20))
        for rows in ([(True, 1)], [(2**64, 0)], [(1, True)], [(None, -1)]):
            with self.assertRaises(ValueError):
                deviation_profile("Uint64", rows)
        with self.assertRaises(ValueError):
            deviation_profile("Double", [])

    def test_square_root_at_binade_boundaries(self):
        for exp in range(-120, 132):
            value = math.ldexp(1.0, exp)
            for x in (value, math.nextafter(value, 0), math.nextafter(value, math.inf), 1.5*value):
                self.assertEqual(rounded_sqrt(x), math.sqrt(x))
        self.assertEqual(rounded_sqrt(0.0), 0.0)

    def test_conditional_self_join_rechecks_the_permuted_inputs(self):
        raw = snapshot("Int64", True, grouped=True, binary64=True)
        trait = raw["plan"]["nodes"][-1]["aggregates"][0]
        trait.update(function="stddev_samp", state=asdict(VarianceStateType("Int64", True)))
        original = parse_snapshot(raw)
        scan, group = original.plan.nodes

        def arm(label, value):
            alias = Project(label, group.id, (
                Projection(label + ".k", Expr("column", column="k")),
                Projection(label + ".sd", Expr("column", column=trait["output"])),
            ), True)
            condition = Expr("eq", (Expr("column", column=label + ".k"),
                                    Expr("literal", result_type="Int64", value=value, nullable=False)))
            return alias, Filter(label + ".filter", alias.id, condition)

        def plan(order, second=5, keys=group.keys):
            left = arm("left", 4)
            right = arm("right", second)
            join = Join("product", *(name + ".filter" for name in order), "cross", (),
                        Expr("literal", result_type="Bool", value=True, nullable=False))
            nodes = (scan, replace(group, keys=keys), *left, *right, join)
            roots = replace(original.plan, nodes=nodes, root=join.id, output=("left.sd", "right.sd"))
            return ValidatedPlan(replace(original, plan=roots))

        initial = plan(("left", "right"))

        def check(candidate, conditional=True):
            return proven_observation(initial.snapshot, candidate.snapshot, before_evaluation=True,
                                      schemas=(initial.schemas, candidate.schemas), row_bound=10**18,
                                      preserve_scan_order=False, exact_moment_inputs=conditional)

        order = ("right", "left")
        self.assertIsNone(check(plan(order), conditional=False))
        self.assertEqual(check(plan(order)), "bag")
        self.assertIsNone(check(plan(order, second=6)))
        self.assertIsNone(check(plan(order, keys=("k", "v"))))

    def test_conditional_proof_matches_the_function_argument_keys_and_bag(self):
        raw = snapshot("Int64", True, grouped=True, binary64=True)
        raw["schema"]["tables"][0]["columns"].append({"name": "other", "type": "Int64", "nullable": True})
        raw["plan"]["nodes"][0]["columns"].append({"source": "other", "output": "other"})
        agg = raw["plan"]["nodes"][-1]
        agg["aggregates"][0].update(function="stddev_samp", state=asdict(VarianceStateType("Int64", True)))
        initial = ValidatedPlan(parse_snapshot(raw))
        scan, group = initial.snapshot.plan.nodes
        select = Filter("selected", scan.id, Expr("literal", result_type="Bool", value=False, nullable=False))

        def prove(nodes, moments):
            plan = replace(initial.snapshot.plan, nodes=nodes)
            right = ValidatedPlan(replace(initial.snapshot, plan=plan))
            return proven_observation(initial.snapshot, right.snapshot, before_evaluation=True,
                                      schemas=(initial.schemas, right.schemas), row_bound=10**18,
                                      preserve_scan_order=False, exact_avg_inputs=not moments, exact_moment_inputs=moments)
        self.assertIsNone(prove((scan, group), False))
        self.assertEqual(prove((scan, group), True), "bag")
        self.assertIsNone(prove((scan, select, replace(group, input=select.id)), True))
        self.assertIsNone(prove((scan, replace(group, keys=("k", "v"))), True))
        self.assertIsNone(prove((scan, replace(group, aggregates=(replace(group.aggregates[0], input="other"),))), True))
