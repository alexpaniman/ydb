"""A Double group can have several observable payloads for a single key."""

from dataclasses import replace
from itertools import combinations_with_replacement, permutations, product
import math
import struct
import subprocess
import unittest

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import floating, smt
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.aggregate_evaluation import FloatingSchedule
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.conditional_proofs import logical_reductions
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.double_reductions import match_double_groups, private_distinct_visits
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import Expr, Filter, SnapshotError, parse_snapshot
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.projection_congruence import projected_observation
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.relation import (
    Database, Evaluator, Outcome, Relation, RelationFamily, Row,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.scalar import Encoder, Value
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.solver import replay_input
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import (
    build_logical_kernel_problem_for_tests, build_transformation_pair_problem, solve,
)
from .test_double_average import double_average
from .test_double_reduction import _raw
from .test_integral_average import SOLVER
from .test_integral_variance import _distinct_deviation


NAN_A, NAN_B = 0x7ff8000000000012, 0xfff8000000000042
NEG_ZERO = 1 << 63
PAYLOADS = (None, 0, NEG_ZERO, NAN_A, NAN_B, 1, NEG_ZERO + 1, 0x7ff0000000000000, 0xfff0000000000000)


def _class(bits):
    if bits is None:
        return None
    value, = struct.unpack(">d", bits.to_bytes(8, "big"))
    return "nan" if math.isnan(value) else value


def _value(bits):
    return Value("Double", smt.bool_value(bits is None), smt.int_value(bits or 0))


def _direct(op, grouped=False):
    if op == "stddev_samp":
        return _distinct_deviation(grouped=grouped, source_type="Double")
    raw = double_average(grouped=grouped) if op == "avg" else _raw(op, grouped=grouped)
    trait, = raw["plan"]["nodes"][-1]["aggregates"]
    trait["distinct"] = True
    if op == "count":
        trait.update(type="Uint64", nullable=False)
    return parse_snapshot(raw)


def _expand(direct, extra=()):
    *prefix, group = direct.plan.nodes
    trait, = group.aggregates
    inner = replace(group, id="unique", keys=(*group.keys, trait.input, *extra), aggregates=())
    outer = replace(group, input=inner.id, aggregates=(replace(trait, distinct=False),))
    return replace(direct, plan=replace(direct.plan, nodes=(*prefix, inner, outer)))


def _evaluator(plan):
    script = smt.Script()
    return Evaluator(plan, Database(plan, 1, script), Encoder(script, semantic_mode=plan.semantic_mode))


def _filtered(plan, op, literal, *, reverse=False):
    scan, group = plan.plan.nodes
    args = (Expr("column", column="v"),
            Expr("literal", result_type="Double", value=floating.exact_bits(literal).atom, nullable=False))
    predicate = Expr(op, args[::-1] if reverse else args)
    keep = Filter("keep", scan.id, predicate)
    return replace(plan, plan=replace(plan.plan, nodes=(scan, keep, replace(group, input=keep.id))))


def _traces(rows, direct):
    """Keep ordered operation trees as syntax, without evaluating any floating operations."""
    groups = sorted({key for key, _ in rows})

    def trees(leaves):
        if len(leaves) < 2:
            yield leaves[0] if leaves else (None,) * len(groups)
        for split in range(1, len(leaves)):
            for a, b in product(trees(leaves[:split]), trees(leaves[split:])):
                yield tuple(x if y is None else y if x is None else (x, y) for x, y in zip(a, b))

    classes = {}
    for key, bits in rows:
        classes.setdefault((key, _class(bits)), set()).add((key, bits))
    inputs = [rows] if direct else product(*classes.values())
    for bag in inputs:
        for order in permutations(bag):
            leaves, seen = [], set()
            for key, bits in order:
                token = key, _class(bits)
                keep = not direct or token not in seen
                leaves.append(tuple(bits if keep and key == group else None for group in groups))
                seen.add(token)
            yield from trees(leaves)


class DoubleDistinctTest(unittest.TestCase):
    def test_single_distinct_schedule_tracks_the_selected_payload(self):
        for op in ("sum", "avg", "min", "max", "stddev_samp"):
            direct = _direct(op, grouped=True)
            expanded = _expand(direct)
            for a, b in ((direct, expanded), (expanded, direct)):
                check = logical_reductions(a, b, direct, 10**18)
                site, = check.schedule_proof()["matched_reductions"]
                trait, = site["double_group_traits"]
                self.assertEqual((trait["function"], trait["distinct"]), (op, True))
                self.assertEqual(check.prove_projection()["positions"], [0])
                proof = build_transformation_pair_problem(
                    a, b, 10**18, observation_snapshot=direct, structural_only=True)
                self.assertEqual(proof.proof_method, "logical_distinct_reduction")
                self.assertIsNone(proof.equivalence_condition)
                groups = match_double_groups(ValidatedPlan(a), ValidatedPlan(b), 1)
                self.assertTrue(all(not side.unstable for side in groups))

    def test_expanded_visit_preserves_joint_operation_trees(self):
        # Compare every first-occurrence mask with independently chosen
        # representatives. One visit and one merge tree serve both groups.
        alphabet = tuple(product((0, 1), (None, 0, NEG_ZERO, NAN_A, NAN_B, 1)))
        for size in range(4):
            for rows in combinations_with_replacement(alphabet, size):
                self.assertEqual(set(_traces(rows, True)), set(_traces(rows, False)), rows)
        rows = ((0, 0), (0, NEG_ZERO), (1, NAN_A), (0, 1), (1, 0), (0, NAN_B))
        self.assertEqual(set(_traces(rows, True)), set(_traces(rows, False)))

    def test_private_expansion_requires_exact_classes_inputs_and_a_single_trait(self):
        direct = _direct("sum")
        expanded = _expand(direct)
        scan, outer = direct.plan.nodes
        second = replace(outer.aggregates[0], output="again")
        pair = replace(outer, aggregates=(*outer.aggregates, second))
        other = replace(direct, plan=replace(direct.plan, nodes=(scan, pair), output=("avg", "again")))
        for a, b in ((direct, _expand(direct, ("k",))), (direct, _expand(_filtered(direct, "gt", 0.))),
                     (_direct("max"), expanded), (other, expanded)):
            for x, y in ((a, b), (b, a)):
                self.assertIsNone(private_distinct_visits(ValidatedPlan(x), ValidatedPlan(y), 10**18))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_matching_operations_does_not_assert_independent_schedule_agreement(self):
        direct = _direct("sum")
        expanded = _expand(direct)
        matched = build_transformation_pair_problem(direct, expanded, 2, observation_snapshot=direct)
        verdict = solve(matched, SOLVER, 2, 5000).to_json()
        self.assertEqual(verdict["status"], "VERIFIED_BOUNDED")
        self.assertEqual(verdict["proof_obligation"], "outcome_language_equality")
        explicit = build_transformation_pair_problem(direct, expanded, 2, observation_snapshot=direct,
                                                     explicit_rows=True)
        self.assertIsNone(explicit.proof_method)
        self.assertEqual(solve(explicit, SOLVER, 2, 5000).status, "UNKNOWN")

    def test_no_presence_shortcut_with_unrepresentable_counts(self):
        for op in ("avg", "stddev_samp"):
            direct = _direct(op)
            sides = tuple(map(ValidatedPlan, (direct, _expand(direct))))
            self.assertIsNone(match_double_groups(*sides, 1 << 64))

    def test_grouping_and_observed_bits_are_separate(self):
        encoder = Encoder(smt.Script(), semantic_mode=floating.SEMANTIC_MODE)
        for a, b in product(PAYLOADS, repeat=2):
            x, y = _value(a), _value(b)
            self.assertEqual(encoder.same_group(x, y), smt.bool_value(_class(a) == _class(b)))
            self.assertEqual(Encoder.not_distinct(x, y), smt.bool_value(a == b))
        self.assertEqual(floating.equal(floating.literal_bits(NAN_A), floating.literal_bits(NAN_A)), smt.FALSE)
        self.assertEqual(floating.equal(floating.ZERO, floating.literal_bits(NEG_ZERO)), smt.TRUE)

    def test_distinct_counts_exhaustive_triples_global_and_grouped(self):
        for grouped in (False, True):
            plan = _direct("count", grouped)
            evaluator = _evaluator(plan)
            group = plan.plan.nodes[-1]
            for triple in product(PAYLOADS, repeat=3):
                rows = tuple(Row(smt.TRUE, {"k": Value("Int32", smt.FALSE, smt.int_value(i % 2)),
                                            "v": _value(bits)}) for i, bits in enumerate(triple))
                result = evaluator.aggregates.reduce(group, Relation(plan.tables[0].columns, rows))
                observed = [row.values["avg"].value.atom for row in result.rows if row.present == smt.TRUE]
                expected = [len(set(map(_class, values)) - {None}) for values in
                            ((triple[::2], triple[1::2]) if grouped else (triple,))]
                self.assertEqual(observed, expected, triple)

    def test_key_choice_keeps_tied_tuples_and_excludes_absent_rows(self):
        raw = double_average()
        raw["schema"]["tables"][0]["columns"][0]["type"] = "Double"
        group = raw["plan"]["nodes"][-1]
        group.update(keys=["k", "v"], aggregates=[])
        raw["plan"]["output"] = ["k", "v"]
        plan = parse_snapshot(raw)
        evaluator = _evaluator(plan)
        node = plan.plan.nodes[-1]
        pairs = ((NEG_ZERO, NAN_A), (0, NAN_B), (0, NAN_A), (1, NAN_B))
        rows = tuple(Row(smt.bool_value(i != 2), {"k": _value(k), "v": _value(v)})
                     for i, (k, v) in enumerate(pairs))
        source = Relation(plan.tables[0].columns, rows)
        for index in range(len(rows)):
            schedule = FloatingSchedule((), (), lambda: smt.int_value(index))
            result = evaluator.aggregates.reduce(node, source, schedule)
            self.assertEqual([tuple(r.values[k].value.atom for k in node.keys)
                              for r in result.rows if r.present == smt.TRUE],
                             [pairs[1 if index == 1 else 0], pairs[3]])

    def test_float_and_double_keys_keep_one_representative_and_both_widths(self):
        raw = double_average()
        raw["schema"]["tables"][0]["columns"][0]["type"] = "Float"
        raw["plan"]["nodes"][-1].update(keys=["k", "v"], aggregates=[])
        raw["plan"]["output"] = ["k", "v"]
        plan = parse_snapshot(raw)
        node = plan.plan.nodes[-1]
        evaluator = _evaluator(plan)
        # A mixed-width key must not mix fields from different rows.
        pairs = ((1 << 31, NAN_A), (0, NAN_B), (1, NAN_B))
        rows = tuple(Row(smt.TRUE, {"k": Value("Float", smt.FALSE, smt.int_value(x)), "v": _value(y)})
                     for x, y in pairs)
        source = Relation(plan.tables[0].columns, rows)
        for index in range(len(rows)):
            schedule = FloatingSchedule((), (), lambda: smt.int_value(index))
            result = evaluator.aggregates.reduce(node, source, schedule)
            actual = [r for r in result.rows if r.present == smt.TRUE]
            self.assertEqual([tuple(r.values[k].value.atom for k in node.keys) for r in actual],
                             [pairs[1 if index == 1 else 0], pairs[2]])
            for row in actual:
                self.assertEqual(tuple(row.values[k].type for k in node.keys), ("Float", "Double"))

        # The same choice can be coupled across identical logical plans.
        problem = build_transformation_pair_problem(plan, plan, 10**18, 2000, observation_snapshot=plan)
        self.assertEqual(problem.proof_method, "logical_projection_congruence")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_signed_zero_uses_one_surviving_payload_even_after_sort(self):
        for op in ("min", "max", "sum"):
            plan = _direct(op)
            node = plan.plan.nodes[-1]
            for first, last in ((0, NEG_ZERO), (NEG_ZERO, 0)):
                evaluator = _evaluator(plan)
                rows = tuple(Row(smt.TRUE, {"k": Value("Int32", smt.FALSE, smt.ZERO), "v": _value(bits)})
                             for bits in (first, last))
                source = Relation(plan.tables[0].columns, rows, sequence=True)
                schedule = FloatingSchedule((), (smt.FALSE,), lambda: smt.ONE)
                result = evaluator.aggregates.reduce(node, source, schedule)
                self.assertEqual(result.rows[0].values["avg"].value.atom, first)
                family = RelationFamily((Outcome(smt.TRUE, source, smt.FALSE),))
                visited, = evaluator.aggregates.floating_family(node, family).outcomes
                # The set may choose the second input even for an ordered scan.
                # The reverse loop iteration checks the other sign.
                script = evaluator.scalar.script
                script.assert_term(visited.enabled)
                for choice in visited.choices:
                    script.assert_term(smt.not_(smt.lt(choice.term, smt.ZERO)))
                    script.assert_term(smt.lt(choice.term, smt.int_value(choice.bound)))
                output = visited.relation.rows[0].values["avg"]
                script.assert_obligation(smt.and_(smt.not_(output.is_null), smt.eq(output.value, smt.int_value(last))))
                answer = subprocess.run([SOLVER, "-in"], input=script.render(), text=True,
                                        capture_output=True, check=True, timeout=10)
                self.assertEqual(answer.stdout.strip(), "sat")

    def test_distinct_inputs_can_only_be_deduplicated_in_the_logical_group(self):
        for op in ("min", "max", "sum", "avg"):
            plan = _direct(op)
            scan, node = plan.plan.nodes
            other = replace(node.aggregates[0], output="other", distinct=False)
            mixed = replace(node, aggregates=(*node.aggregates, other))
            ValidatedPlan(replace(plan, plan=replace(plan.plan, nodes=(scan, mixed))))
            for phase in ("intermediate", "final"):
                changed = replace(mixed, phase=phase)
                with self.assertRaises(SnapshotError):
                    ValidatedPlan(replace(plan, plan=replace(plan.plan, nodes=(scan, changed))))

    def test_only_fold_when_every_returned_payload_is_fixed(self):
        for op in ("count", "min", "max", "sum", "avg", "stddev_samp"):
            for predicate, value, reverse in (("eq", 2., True), ("eq", -0., False), ("lt", 0., True),
                                              ("gte", 0., False), ("lte", -1., False), ("gt", -1., False)):
                direct = _filtered(_direct(op), predicate, value, reverse=reverse)
                a, b = ValidatedPlan(direct), ValidatedPlan(_expand(direct))
                safe = (op == "count" or predicate == "eq" and value != 0.
                        or op in {"min", "max"} and predicate in {"lt", "lte"})
                for left, right in ((a, b), (b, a)):
                    self.assertEqual(projected_observation(left, right), "bag" if safe else None,
                                     (op, predicate, value))
            direct = _direct(op)
            self.assertIsNone(projected_observation(ValidatedPlan(direct), ValidatedPlan(_expand(direct, ("k",)))))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_too_wide_distinct_key_changes_a_three_row_mean_in_every_visit(self):
        direct = _direct("avg")
        split = _expand(direct, extra=("k",))
        for a, b in ((direct, split), (split, direct)):
            problem = build_transformation_pair_problem(a, b, 3, 5000, observation_snapshot=direct)
            self.assertIsNone(problem.proof_method)
            result = solve(problem, SOLVER, 3, 5000)
            self.assertEqual((result.status, result.witness_method), ("COUNTEREXAMPLE", "binary64_ground_replay"))
            rows = result.witness["T"]
            values = [struct.unpack(">d", bytes.fromhex(row["v"]["bits"]))[0] for row in rows]
            self.assertEqual(sorted(values), [1., 1., 4.])
            self.assertEqual(len({(v, r["k"]) for v, r in zip(values, rows)}), 3)
            fresh = build_transformation_pair_problem(a, b, 3, 5000, observation_snapshot=direct, explicit_rows=True)
            replay = replay_input(fresh, SOLVER, result.witness, timeout_ms=5000)
            self.assertEqual(replay.status, "COUNTEREXAMPLE", replay.reason)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_removing_distinct_before_deviation_replays_two_equal_doubles(self):
        direct = _direct("stddev_samp", grouped=True)
        scan, group = direct.plan.nodes
        plain = replace(group, aggregates=(replace(group.aggregates[0], distinct=False),))
        changed = replace(direct, plan=replace(direct.plan, nodes=(scan, plain)))
        for left, right in ((direct, changed), (changed, direct)):
            problem = build_transformation_pair_problem(left, right, 2, observation_snapshot=direct)
            result = solve(problem, SOLVER, 2, 10000)
            self.assertEqual((result.status, result.witness_method), ("COUNTEREXAMPLE", "binary64_ground_replay"))
            a, b = result.witness["T"]
            self.assertNotEqual(a["id"], b["id"])
            self.assertEqual(a["k"], b["k"])
            self.assertEqual(a["v"], b["v"])
            self.assertIn(_class(int(a["v"]["bits"], 16)), {1., 2., 4.})

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_count_proof_and_replay_when_extra_key_splits_a_class(self):
        direct = _direct("count")
        for a, b in ((direct, _expand(direct)), (_expand(direct), direct)):
            problem = build_transformation_pair_problem(a, b, 10**18, observation_snapshot=direct)
            self.assertEqual(problem.proof_method, "logical_projection_congruence")
            self.assertEqual(solve(problem, SOLVER, 10**18, 5000).status, "VERIFIED_BOUNDED")
            explicit = build_logical_kernel_problem_for_tests(a, b, 2, 5000)
            self.assertEqual(solve(explicit, SOLVER, 2, 5000).status, "VERIFIED_BOUNDED")
        wrong = _expand(direct, ("k",))
        problem = build_transformation_pair_problem(direct, wrong, 2, observation_snapshot=direct)
        result = solve(problem, SOLVER, 2, 5000)
        self.assertEqual(result.status, "COUNTEREXAMPLE", result.reason)
        a, b = result.witness["T"]
        self.assertNotEqual(a["k"], b["k"])
        self.assertIsNotNone(a["v"])
        self.assertEqual(_class(int(a["v"]["bits"], 16)), _class(int(b["v"]["bits"], 16)))
