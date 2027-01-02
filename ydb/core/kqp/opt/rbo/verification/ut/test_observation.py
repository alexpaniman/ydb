"""Compare the observable result of two executions against small concrete bags and lists."""

from collections import Counter
from dataclasses import replace
from itertools import product
import unittest
from unittest.mock import Mock

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import floating, observation, smt
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import Column
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.errors import RelationError
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.family_comparison import family_mismatch
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.rows import (
    BoundedChoice, Outcome, PartitionFact, Relation, RelationFamily, Row, combine_families,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.scalar import Encoder, Value


ABSENT = object()


def sequences(column, hidden):
    """Use different names and hidden payloads on the two sides."""
    columns = (Column(column, "Int64", True),)
    for slots in product((ABSENT, None, 0, 1), repeat=2):
        rows = []
        for item in slots:
            payload = hidden if item is ABSENT or item is None else item
            value = Value("Int64", smt.bool_value(item is None), smt.int_value(payload))
            rows.append(Row(smt.bool_value(item is not ABSENT), {column: value}))
        present = tuple(item for item in slots if item is not ABSENT)
        yield Relation(columns, tuple(rows), sequence=True), present
        yield Relation(columns, tuple(rows), sequence=True, ordinals=(smt.ONE, smt.ZERO)), present[::-1]
        if slots[0] is not ABSENT or slots[1] is ABSENT:
            yield Relation(columns, tuple(rows), sequence=True, present_prefix=True), present


def languages(column, ordered):
    """All subsets of four successful results and a query error."""
    values = ((), (0, 0), (0, None), (None, 0))
    examples = {result: relation for relation, result in sequences(column, -1)}
    for selected in product((False, True), repeat=len(values) + 1):
        answers, outcomes = set(), []
        for result, enabled in zip(values, selected[:-1], strict=True):
            if enabled:
                answers.add(result if ordered else frozenset(Counter(result).items()))
                outcomes.append(Outcome(smt.TRUE, examples[result], smt.FALSE))
        if selected[-1]:
            answers.add("error")
            outcomes.append(Outcome(smt.TRUE, examples[()], smt.TRUE))
        if not outcomes:
            # A disabled execution and a successful empty answer are distinct.
            outcomes.append(Outcome(smt.FALSE, examples[()], smt.FALSE))
        yield answers, RelationFamily(tuple(outcomes))


class ExecutionContractTest(unittest.TestCase):
    def test_exact_boolean_guards(self):
        with self.assertRaisesRegex(ValueError, "presence"):
            Row(smt.ONE, {})
        with self.assertRaisesRegex(ValueError, "partition"):
            PartitionFact(smt.TRUE, 1)
        for flag in ("sequence", "present_prefix"):
            with self.assertRaisesRegex(ValueError, "Boolean"):
                Relation((), (), **{flag: 0})

    def test_no_outcome_can_change_the_result_interface(self):
        first = Outcome(smt.TRUE, Relation((), ()), smt.FALSE)
        with self.assertRaisesRegex(RelationError, "nonempty"):
            RelationFamily(())
        for other in (Relation((Column("k", "Int64", False),), ()), Relation((), (), sequence=True)):
            with self.assertRaisesRegex(RelationError, "schema|sequence"):
                RelationFamily((first, replace(first, relation=other, enabled=smt.FALSE)))

    def test_duplicate_choices_cannot_disappear_in_a_product(self):
        a = BoundedChoice(smt.symbol("a", smt.INT), 2)
        source = Outcome(smt.TRUE, Relation((), ()), smt.FALSE)
        for options in (
            {"choices": (a, a)},
            {"choices": (a, replace(a, bound=3))},
            {"decisions": (("x", 0), ("x", 1))},
            {"decisions": (("x", 1), ("x", 1))},
            {"decisions": (("x", True),)},
            {"decisions": (["x", 0],)},
        ):
            with self.subTest(options=options), self.assertRaises(RelationError):
                replace(source, **options)

        # Two consumers share the same two alternatives and the same
        # symbolic choice. They cannot select independent alternatives.
        family = RelationFamily(tuple(
            replace(source, decisions=(("x", index),), choices=(a,)) for index in range(2)
        ))
        product = combine_families((family, family), lambda pair: pair[0])
        self.assertEqual(product, family)


class ObservationTest(unittest.TestCase):
    def test_repeated_cells_keep_nulls_multiplicity_and_sequence_positions(self):
        x = Value("Int64", smt.FALSE, smt.ONE)
        missing = replace(x, is_null=smt.TRUE)

        def result(*values):
            return Relation((Column("x", "Int64", True),),
                            tuple(Row(smt.TRUE, {"x": v}) for v in values), sequence=True)

        left = result(x, missing, x, missing, x, missing)
        moved = result(x, x, x, missing, missing, missing)
        fewer = result(x, x, missing, missing, missing, missing)
        for right, ordered, expected in ((moved, False, True), (moved, True, False), (fewer, False, False)):
            scalar = Mock(wraps=Encoder(smt.Script()))
            same = observation.relations_equal(left, right, scalar, ordered)
            self.assertEqual(same, smt.bool_value(expected))
            self.assertEqual(scalar.not_distinct.call_count, 4)

    def test_duplicates_nulls_and_guarded_slots(self):
        scalar = Encoder(smt.Script())
        for (lhs, left), (rhs, right) in product(sequences("a", -1), sequences("b", 9)):
            self.assertEqual(observation.bag_equal(lhs, rhs, scalar), smt.bool_value(Counter(left) == Counter(right)))
            self.assertEqual(observation.sequence_equal(lhs, rhs, scalar), smt.bool_value(left == right))

    def test_error_hides_only_its_own_result(self):
        # The same two rows in opposite orders have the same bag.
        def family(column, order):
            result = next(r for r, values in sequences(column, 0) if values == order)
            return RelationFamily(tuple(Outcome(smt.TRUE, result, failed) for failed in (smt.FALSE, smt.TRUE)))

        left, right = family("l", (0, 1)), family("r", (1, 0))
        for ordered in (False, True):
            matrix = observation.outcome_equal_matrix(left, right, Encoder(smt.Script()), ordered)
            self.assertEqual(matrix, (
                (smt.bool_value(not ordered), smt.FALSE),
                (smt.FALSE, smt.TRUE),
            ))

    def test_execution_languages_match_concrete_sets(self):
        for ordered, universal in product((False, True), repeat=2):
            scalar = Encoder(smt.Script(), semantic_mode=floating.SEMANTIC_MODE if universal else None)
            for (a, left), (b, right) in product(languages("x", ordered), languages("y", ordered)):
                # Both languages must be nonempty. Universal agreement also
                # requires a single common answer across every schedule.
                agree = bool(a) and a == b and (not universal or len(a) == 1)
                expected = smt.bool_value(not agree)
                mismatch = family_mismatch(left, right, scalar, observed_order=ordered)
                case = (ordered, universal, a, b)
                self.assertEqual(mismatch.counterexample, expected, case)
                flags = mismatch.witness_errors or (smt.FALSE, smt.FALSE)
                for flag, failing, succeeding in zip(flags, (a, b), (b, a), strict=True):
                    # The diagnostic describes the two whole languages
                    # independently of which form of agreement we ask for.
                    forced = failing == {"error"} and bool(succeeding) and "error" not in succeeding
                    self.assertEqual(flag, smt.bool_value(forced), case)
                for branches in (mismatch.branches, mismatch.preferred_branches):
                    if branches is not None:
                        self.assertEqual(smt.or_(*(branch.predicate for branch in branches)), expected, case)
