"""Compare complete families of observable outcomes, including buffered slots.

Normalize choices before comparing results. Nonempty execution sets, shared
errors and the joint success of all result slots are separate obligations."""

from __future__ import annotations

from dataclasses import replace
from typing import Callable

from . import construction, floating, ordering, smt
from .comparison_proofs import FamilyComparison, compare_normalized
from .errors import RelationError
from .observation import outcome_equal_matrix, relations_equal
from .outcomes import ExecutionStatus, FamilyMismatch, MAX_OUTCOME_COMPARISONS, MismatchBranch, language_mismatch
from .rows import BoundedChoice, Outcome, Relation, RelationFamily, Row
from .scalar import Encoder as ScalarEncoder, Value, average_metadata_terms, decimal_sum_state_terms
from .types import DOUBLE, is_scalar_type, smt_sort


_MIN_ENDPOINT_BAG_COMPARISON_PAIRS = 4096


def _comparison_inputs(
    left: RelationFamily,
    right: RelationFamily,
    script: smt.Script,
    scope: str,
    observed_order: bool | None = None,
) -> tuple[RelationFamily, RelationFamily, bool]:
    ordered = left.sequence if observed_order is None else observed_order
    if ordered and not left.sequence:
        left = ordering.as_sequence_family(left, script, f"{scope}:left")
    if ordered and not right.sequence:
        right = ordering.as_sequence_family(right, script, f"{scope}:right")
    left_choices = {
        choice.term
        for outcome in left.outcomes
        for choice in outcome.choices
    }
    right_choices = {
        choice.term
        for outcome in right.outcomes
        for choice in outcome.choices
    }
    shared_choices = left_choices.intersection(right_choices)
    if shared_choices:
        names = ", ".join(
            repr(term.atom)
            for term in sorted(
                shared_choices,
                key=lambda term: str(term.atom),
            )
        )
        raise RelationError(
            "comparison sides share bounded choice symbol(s) "
            f"{names}; quantified choice scopes must be disjoint"
        )
    _register_family_choices(left, script)
    _register_family_choices(right, script)
    left = _bounded_choice_family(left, script, f"{scope}:left")
    right = _bounded_choice_family(right, script, f"{scope}:right")
    comparisons = len(left.outcomes) * len(right.outcomes)
    if comparisons > MAX_OUTCOME_COMPARISONS:
        raise RelationError(
            f"outcome comparison requires {comparisons} pairs, exceeding "
            f"the {MAX_OUTCOME_COMPARISONS} pair audit bound"
        )
    return left, right, ordered


def _register_family_choices(
    family: RelationFamily,
    script: smt.Script,
) -> None:
    """Make hand-built and evaluator-produced family choices equally safe."""

    for outcome in family.outcomes:
        for choice in outcome.choices:
            script.register_quantified_choice(choice.term, choice.bound)


def _bounded_choice_family(
    family: RelationFamily,
    script: smt.Script,
    scope: str,
) -> RelationFamily:
    """Audit choice flow and make every outcome's legal range explicit."""

    bounded: list[Outcome] = []
    for index, outcome in enumerate(family.outcomes):
        carried: dict[smt.Term, BoundedChoice] = {}
        ranges: list[smt.Term] = []
        for choice in outcome.choices:
            if choice.term in carried:
                raise RelationError(
                    f"{scope} outcome {index} carries a duplicate bounded choice"
                )
            registered_bound = script.quantified_choice_bound(choice.term)
            if registered_bound != choice.bound:
                raise RelationError(
                    f"{scope} outcome {index} carries bounded choice "
                    f"{choice.term.atom!r} with bound {choice.bound}, "
                    f"but the SMT script registered {registered_bound}"
                )
            carried[choice.term] = choice
            ranges.extend(choice.range_constraints())

        observable_terms = [outcome.enabled, outcome.error]
        relation = outcome.relation
        if relation.ordinals is not None:
            observable_terms.extend(relation.ordinals)
        for row in relation.rows:
            observable_terms.append(row.present)
            observable_terms.extend(
                fact.term
                for fact in row.partition_facts
            )
            for value in row.values.values():
                observable_terms.extend((value.is_null, value.value))
                state = value.average_metadata
                if state is not None:
                    observable_terms.extend(average_metadata_terms(state))
                sum_state = value.decimal_sum_state
                if sum_state is not None:
                    observable_terms.extend(decimal_sum_state_terms(sum_state))
                if value.binary64_state is not None:
                    observable_terms.extend(floating.state_terms(value.binary64_state))
        dependencies = set(
            script.quantified_choice_dependencies(observable_terms)
        )
        missing = dependencies.difference(carried)
        if missing:
            names = ", ".join(
                repr(term.atom)
                for term in sorted(missing, key=lambda term: str(term.atom))
            )
            raise RelationError(
                f"{scope} outcome {index} uses registered bounded "
                f"choice(s) {names} without carrying them"
            )

        bounded.append(
            Outcome(
                smt.and_(outcome.enabled, *ranges),
                relation,
                outcome.error,
                outcome.decisions,
                outcome.choices,
            )
        )
    return RelationFamily(tuple(bounded))


def successful_family_reachable(
    family: RelationFamily,
    script: smt.Script,
    scope: str,
    predicate: Callable[[Relation], smt.Term],
) -> smt.Term:
    """Existentially test one successful outcome under its exact choice bounds."""

    _register_family_choices(family, script)
    bounded = _bounded_choice_family(family, script, scope)
    return smt.or_(
        *(
            smt.exists(
                tuple(choice.term for choice in outcome.choices),
                smt.and_(
                    outcome.enabled,
                    smt.not_(outcome.error),
                    predicate(outcome.relation),
                ),
            )
            for outcome in bounded.outcomes
        )
    )


def compare_families(
    left: RelationFamily,
    right: RelationFamily,
    scalar: ScalarEncoder,
    *,
    observed_order: bool | None = None,
) -> FamilyComparison:
    """Expose the exact normalized outcome pairs used by family equivalence."""

    left, right, ordered = _comparison_inputs(
        left,
        right,
        scalar.script,
        "compare_families",
        observed_order,
    )
    return compare_normalized(left, right, scalar, ordered)


def endpoint_bag_mismatch(
    left: RelationFamily,
    right: RelationFamily,
    scalar: ScalarEncoder,
) -> FamilyMismatch | None:
    """Use an existential distinguishing tuple for a standalone bag comparison.

    For each fixed database/routing valuation, some tuple has unequal bag
    multiplicities iff the two bags differ. Free probe constants are therefore
    sound in the final SAT counterexample query, but this predicate is NOT a
    pointwise replacement for bag_equal or a language-membership predicate.
    In particular, never insert it under execution-choice quantifiers.
    """
    if (scalar.binary64 is not None or scalar.uses_abstract_integral_average
            or len(left.outcomes) != 1 or len(right.outcomes) != 1):
        return None
    for outcome in left.outcomes + right.outcomes:
        relation = outcome.relation
        if (outcome.enabled != smt.TRUE or outcome.error != smt.FALSE
                or outcome.choices or outcome.decisions or relation.sequence
                or relation.order is not None or relation.ordinals is not None):
            return None
    lrel, rrel = left.outcomes[0].relation, right.outcomes[0].relation

    def signature(relation):
        return tuple(
            (column.type, column.nullable, column.integral_avg_rank)
            for column in relation.columns
        )

    if signature(lrel) != signature(rrel):
        return None
    if any(column.integral_avg_rank or column.type == DOUBLE
           or not is_scalar_type(column.type) for column in lrel.columns):
        return None
    for relation in (lrel, rrel):
        if len({column.name for column in relation.columns}) != len(relation.columns):
            return None
        for row in relation.rows:
            for column in relation.columns:
                value = row.values[column.name]
                if (value.type != column.type or value.average_metadata is not None
                        or value.decimal_sum_state is not None or value.binary64_state is not None):
                    return None
    lrows = tuple(row for row in lrel.rows if row.present != smt.FALSE)
    rrows = tuple(row for row in rrel.rows if row.present != smt.FALSE)
    if min(len(lrows), len(rrows)) * (len(lrows) + len(rrows)) < _MIN_ENDPOINT_BAG_COMPARISON_PAIRS:
        return None

    # Keep the existing audit of registered choices and hidden dependencies.
    # No declarations are added until it succeeds, including for hand-built IR.
    _comparison_inputs(left, right, scalar.script, "endpoint_bag_probe", False)
    probe = tuple(Value(
        column.type,
        scalar.script.fresh_constant(f"endpoint_bag_probe:{position}:null", smt.BOOL),
        scalar.script.fresh_constant(f"endpoint_bag_probe:{position}:value", smt_sort(column.type)),
    ) for position, column in enumerate(lrel.columns))

    def multiplicity(relation: Relation, rows: tuple[Row, ...]) -> smt.Term:
        return smt.add(*(smt.ite(smt.and_(
            row.present,
            *(scalar.not_distinct(row.values[column.name], value)
              for column, value in zip(relation.columns, probe)),
        ), smt.ONE, smt.ZERO) for row in rows))

    # Do not register the probe as a query parameter or String-domain value.
    # Any tuple outside the actual output domain counts zero on both sides;
    # a differing count necessarily identifies an existing present row value.
    predicate = smt.not_(smt.eq(multiplicity(lrel, lrows), multiplicity(rrel, rrows)))
    branch = MismatchBranch("endpoint_bag_multiplicity", predicate)
    return FamilyMismatch(predicate, (branch,), (branch,))


def family_mismatch(
    left: RelationFamily,
    right: RelationFamily,
    scalar: ScalarEncoder,
    *,
    observed_order: bool | None = None,
) -> FamilyMismatch:
    """Return the canonical mismatch and exact independently solvable branches."""

    left, right, ordered = _comparison_inputs(
        left,
        right,
        scalar.script,
        "family_mismatch",
        observed_order,
    )
    return compare_normalized(left, right, scalar, ordered).mismatch


def check_bundle_choices(pairs, script):
    """Validate independent result choices on both sides for one shared database."""
    if not pairs:
        raise RelationError("a result bundle must contain at least one result")
    side_choices: tuple[set[smt.Term], ...] = (set(), set())
    for side in (0, 1):
        seen_choices = side_choices[side]
        seen_decisions: set[str] = set()
        for pair in pairs:
            choices = {choice.term for outcome in pair[side].outcomes for choice in outcome.choices}
            decisions = {name for outcome in pair[side].outcomes for name, _ in outcome.decisions}
            if choices & seen_choices or decisions & seen_decisions:
                raise RelationError("result roots share local choices; independent root scopes are required")
            seen_choices.update(choices)
            seen_decisions.update(decisions)
    if side_choices[0] & side_choices[1]:
        raise RelationError("comparison sides share bounded choice symbols")
    # Audit every root against the whole registry, including choices declared
    # by later hand-built roots. Evaluator-produced choices are already known.
    script.register_quantified_choices(
        (choice.term, choice.bound)
        for pair in pairs for family in pair for outcome in family.outcomes for choice in outcome.choices
    )


def bundle_mismatch(
    pairs: tuple[tuple[RelationFamily, RelationFamily], ...],
    scalar: ScalarEncoder,
    *, unordered_slots: frozenset[int] = frozenset(),
) -> FamilyMismatch:
    """Compare joint buffered tuples, or one query error, with independent choices per result."""
    check_bundle_choices(pairs, scalar.script)
    normalized = tuple(
        _comparison_inputs(left, right, scalar.script, f"bundle:result:{index}",
                           False if index in unordered_slots else None)
        for index, (left, right) in enumerate(pairs)
    )
    for left, right, _ in normalized:
        if tuple((column.name, column.value_type) for column in left.columns) != tuple(
            (column.name, column.value_type) for column in right.columns
        ):
            raise RelationError("bundle result schemas differ")
    for side in (0, 1):
        construction.require_rows(sum(max(len(o.relation.rows) for o in pair[side].outcomes) for pair in normalized),
                               "result bundle")
    if sum(len(left.outcomes) * len(right.outcomes) for left, right, _ in normalized) > MAX_OUTCOME_COMPARISONS:
        raise RelationError("result bundle outcome comparison exceeds the pair audit bound")

    if len(normalized) == 1:
        left, right, ordered = normalized[0]
        forward = outcome_equal_matrix(left, right, scalar, ordered)
        return language_mismatch(left.outcomes, right.outcomes, forward,
                                  universal=scalar.binary64 is not None)

    def status(side):
        return ExecutionStatus.buffered(tuple(ExecutionStatus.of(pair[side].outcomes) for pair in normalized))

    # For one shared database, successes form a Cartesian product, and any
    # failed slot collapses the entire tuple to one error. Two nonempty
    # Cartesian products agree exactly when their component languages agree.
    left_enabled, lhs = status(0)
    right_enabled, rhs = status(1)
    universal = scalar.binary64 is not None
    if universal:
        # All enabled schedule pairs must agree, including error vs success.
        different_status = smt.or_(smt.and_(lhs.failure, rhs.success), smt.and_(rhs.failure, lhs.success))
    else:
        different_status = smt.or_(smt.not_(smt.eq(lhs.failure, rhs.failure)), smt.not_(smt.eq(lhs.success, rhs.success)))
    branches = [MismatchBranch("left_language_empty", smt.not_(left_enabled)),
                MismatchBranch("right_language_empty", smt.not_(right_enabled)),
                MismatchBranch("bundle_status", different_status)]

    def successful(family):
        return tuple(replace(o, enabled=smt.and_(o.enabled, smt.not_(o.error)), error=smt.FALSE) for o in family.outcomes)

    both_succeed = smt.and_(lhs.success, rhs.success)
    shared_slots = []
    if both_succeed != smt.FALSE:
        for i, (left, right, ordered) in enumerate(normalized):
            a, b = successful(left), successful(right)
            equal = tuple(tuple(relations_equal(lhs.relation, rhs.relation, scalar, ordered) for rhs in b) for lhs in a)
            slot = language_mismatch(a, b, equal, universal=universal)
            branches.append(MismatchBranch(f"successful_result_{i}", smt.and_(both_succeed, slot.counterexample)))
            if universal:
                # With both successes possible, neither slot's successful
                # language is empty. A missing replay check must allow overlap.
                shared_slots.append(slot.disjointness_blocker if slot.disjointness_blocker is not None else smt.TRUE)
    mismatch = FamilyMismatch(smt.or_(*(b.predicate for b in branches)), tuple(branches))
    if not universal:
        return mismatch.with_status(lhs, rhs)
    # Independent slots can agree simultaneously on a successful tuple.
    # A possible error on each side masks every difference between slots.
    blocker = smt.or_(smt.not_(left_enabled), smt.not_(right_enabled),
                      smt.and_(lhs.failure, rhs.failure), smt.and_(both_succeed, *shared_slots))
    return replace(mismatch, disjointness_blocker=blocker)


def family_equal(
    left: RelationFamily,
    right: RelationFamily,
    scalar: ScalarEncoder,
) -> smt.Term:
    """Mutual inclusion of enabled bags or initial-query result sequences."""

    return smt.not_(family_mismatch(left, right, scalar).counterexample)
