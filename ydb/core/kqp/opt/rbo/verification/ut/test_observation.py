"""Compare the observable result of two executions against small concrete bags and lists."""

from collections import Counter
from itertools import product
import unittest

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import floating, observation, smt
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import Column
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.relation import Outcome, Relation, RelationFamily, Row, family_mismatch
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


class ObservationTest(unittest.TestCase):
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
                    forced = failing == {"error"} and bool(succeeding) and "error" not in succeeding
                    self.assertEqual(flag, smt.bool_value(forced and not universal), case)
                for branches in (mismatch.branches, mismatch.preferred_branches):
                    if branches is not None:
                        self.assertEqual(smt.or_(*(branch.predicate for branch in branches)), expected, case)
