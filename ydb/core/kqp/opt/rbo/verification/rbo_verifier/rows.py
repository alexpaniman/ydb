"""Symbolic rows, relations and families of possible executions.

A row belongs to a relation when its presence predicate holds. An outcome
adds enabledness, error and choices. Family composition preserves shared
decisions instead of taking an unrestricted Cartesian product."""

from __future__ import annotations

from dataclasses import dataclass, field, replace
from typing import Callable, Mapping, TypeAlias

from . import construction, smt
from .errors import RelationError
from .ir import Column, SortOrder
from .keys import MatchedKey
from .observation import live_row_indices
from .scalar import Value


@dataclass(frozen=True, slots=True)
class Occurrence:
    """One logical bag occurrence, independent of task routing copies."""

    operation: str
    node: str
    ordinal: int | None = None
    inputs: tuple["Occurrence", ...] = ()


@dataclass(frozen=True, slots=True)
class PartitionFact:
    """A routing choice whose value is implied whenever a row is present."""

    term: smt.Term
    value: bool

    def __post_init__(self) -> None:
        if self.term.sort != smt.BOOL or type(self.value) is not bool:
            raise ValueError("partition fact must bind an SMT Boolean to a Boolean value")


@dataclass(frozen=True, slots=True)
class Row:
    present: smt.Term
    values: Mapping[str, Value]
    occurrence: Occurrence | None = None
    partition_facts: frozenset[PartitionFact] = frozenset()

    def __post_init__(self) -> None:
        if self.present.sort != smt.BOOL:
            raise ValueError("row presence must be an SMT Boolean")


@dataclass(frozen=True, slots=True)
class Relation:
    """Slots and their interpretation as a bag or a sequence.

    A sequence without ordinals follows slot order. Ordinals can also
    describe local positions in the input groups of a merge. Such a
    collection has no single result order until the merge runs.
    """

    columns: tuple[Column, ...]
    rows: tuple[Row, ...]
    sequence: bool = False
    order: tuple[SortOrder, ...] | None = None
    ordinals: tuple[smt.Term, ...] | None = None
    present_prefix: bool = False
    # Private semantic certificates.  They are derived from the modeled plan
    # and deliberately never enter the snapshot wire format.
    null_safe_unique_key: frozenset[str] | None = None
    task_partition_key: frozenset[str] | None = None
    matched_key: MatchedKey | None = None

    def __post_init__(self) -> None:
        construction.require_rows(len(self.rows), "relation")
        if type(self.sequence) is not bool or type(self.present_prefix) is not bool:
            raise ValueError("relation sequence and present-prefix flags must be Boolean")
        column_names = frozenset(column.name for column in self.columns)
        if self.matched_key is not None and (
            not isinstance(self.matched_key, MatchedKey) or not self.matched_key.producer
            or self.null_safe_unique_key is not None
        ):
            raise ValueError("a matched key requires a producer and no unconditional key")
        for name, key in (
            ("null-safe unique key", self.null_safe_unique_key),
            ("task partition key", self.task_partition_key),
            ("matched key", self.matched_key.columns if self.matched_key is not None else None),
        ):
            if key is None:
                continue
            if (
                type(key) is not frozenset
                or not key
                or any(type(column) is not str or not column for column in key)
            ):
                raise ValueError(
                    f"relation {name} must be a non-empty frozenset of column names"
                )
            missing = key - column_names
            if missing:
                raise ValueError(
                    f"relation {name} columns are absent: "
                    f"{', '.join(sorted(missing))}"
                )
        if self.ordinals is not None:
            if len(self.ordinals) != len(self.rows):
                raise ValueError("relation ordinals must align with rows")
            if any(ordinal.sort != smt.INT for ordinal in self.ordinals):
                raise ValueError("relation ordinals must be SMT integers")
        if self.present_prefix and (
            not self.sequence or self.ordinals is not None
        ):
            raise ValueError(
                "present-prefix relations require a fixed sequence without ordinals"
            )


@dataclass(frozen=True, slots=True)
class BoundedChoice:
    """One globally inspectable, locally quantified relational choice."""

    term: smt.Term
    bound: int
    # Optional candidate for the nonemptiness check. Never a constraint.
    candidate: smt.Term | None = field(default=None, compare=False, repr=False)

    def __post_init__(self) -> None:
        if self.term.operation != "symbol" or self.term.sort != smt.INT:
            raise ValueError("bounded choice must be a named SMT integer")
        if type(self.bound) is not int or self.bound <= 0:
            raise ValueError("bounded choice bound must be positive")
        if self.candidate is not None and self.candidate.sort != smt.INT:
            raise ValueError("bounded choice candidate must be an SMT integer")

    def range_constraints(self) -> tuple[smt.Term, smt.Term]:
        return smt.not_(smt.lt(self.term, smt.ZERO)), smt.lt(self.term, smt.int_value(self.bound))


Decisions: TypeAlias = tuple[tuple[str, int], ...]


@dataclass(frozen=True, slots=True)
class Outcome:
    """One possible execution, conditional on its enabled predicate.

    Decisions name concrete alternatives selected by enumeration. Choices
    are symbolic bounded integers. Each identity can occur once per
    execution. Two consumers of a producer must agree on both kinds.
    """

    enabled: smt.Term
    relation: Relation
    error: smt.Term
    decisions: Decisions = ()
    choices: tuple[BoundedChoice, ...] = ()

    def __post_init__(self) -> None:
        if self.enabled.sort != smt.BOOL:
            raise ValueError("outcome enabled condition must be Boolean")
        if self.error.sort != smt.BOOL:
            raise ValueError("outcome error condition must be Boolean")
        if not isinstance(self.decisions, tuple) or not isinstance(self.choices, tuple):
            raise RelationError("outcome choices and decisions must be immutable tuples")
        if self.decisions:
            names = set()
            for decision in self.decisions:
                if not isinstance(decision, tuple) or len(decision) != 2:
                    raise RelationError("an enumerated decision must be an immutable pair")
                name, value = decision
                if type(name) is not str or not name or type(value) is not int or value < 0:
                    raise RelationError("an enumerated decision needs a name and a nonnegative index")
                if name in names:
                    raise RelationError(f"duplicate enumerated decision {name!r}")
                names.add(name)
        if self.choices:
            if any(not isinstance(choice, BoundedChoice) for choice in self.choices):
                raise RelationError("expected bounded choices")
            if len({choice.term for choice in self.choices}) != len(self.choices):
                raise RelationError("outcome carries a duplicate bounded choice")

    def decisions_with(self, name: str, alternative: int) -> Decisions:
        return tuple(sorted((*self.decisions, (name, alternative))))


@dataclass(frozen=True, slots=True)
class RelationFamily:
    """Alternative executions with one result schema and order contract.

    A disabled outcome represents an execution that cannot run. A successful
    execution with zero live rows is still an observable result.
    """

    outcomes: tuple[Outcome, ...]

    def __post_init__(self) -> None:
        if not isinstance(self.outcomes, tuple) or not self.outcomes:
            raise RelationError("relation family requires a nonempty tuple of outcomes")
        first = self.outcomes[0].relation
        for outcome in self.outcomes[1:]:
            if outcome.relation.columns != first.columns:
                raise RelationError("relation-family outcome schemas differ")
            if outcome.relation.sequence != first.sequence:
                raise RelationError("relation-family outcomes disagree on sequence semantics")

    @property
    def columns(self) -> tuple[Column, ...]:
        return self.outcomes[0].relation.columns

    @property
    def sequence(self) -> bool:
        return self.outcomes[0].relation.sequence

    def certain(self) -> Relation:
        """Return the sole unconditional relation, primarily for diagnostics/tests."""

        if (
            len(self.outcomes) != 1
            or self.outcomes[0].enabled != smt.TRUE
            or self.outcomes[0].error != smt.FALSE
            or self.outcomes[0].decisions
            or self.outcomes[0].choices
        ):
            raise RelationError("relation has multiple, conditional, or error outcomes")
        return self.outcomes[0].relation


NodeObserver: TypeAlias = Callable[[str, str, RelationFamily], None]


def live_row_count(relation: Relation) -> int:
    return len(live_row_indices(relation.rows))


def derived_occurrence(
    operation: str,
    node: str,
    *inputs: Occurrence | None,
    ordinal: int | None = None,
) -> Occurrence | None:
    """Retain provenance only when every input occurrence is known exactly."""

    if any(item is None for item in inputs):
        return None
    return Occurrence(
        operation,
        node,
        ordinal,
        tuple(item for item in inputs if item is not None),
    )


def common_partition_facts(rows: tuple[Row, ...]) -> frozenset[PartitionFact]:
    """Facts implied by the disjunction of all candidate-row guards."""

    if not rows:
        return frozenset()
    common = set(rows[0].partition_facts)
    for row in rows[1:]:
        common.intersection_update(row.partition_facts)
    return frozenset(common)


def single(relation: Relation) -> RelationFamily:
    return RelationFamily((Outcome(smt.TRUE, relation, smt.FALSE),))


def map_family(
    family: RelationFamily,
    transform: Callable[[Relation], Relation],
) -> RelationFamily:
    return RelationFamily(tuple(
        replace(outcome, relation=transform(outcome.relation))
        for outcome in family.outcomes
    ))


@dataclass(frozen=True, slots=True)
class ExecutionProduct:
    """Joint execution of several inputs, before applying an operator.

    A conflicting enumeration means this combination cannot occur. A shared
    symbolic choice must have a single bound. Keep errors separate until
    the operator knows which inputs are demanded.
    """

    enabled: smt.Term = smt.TRUE
    relations: tuple[Relation, ...] = ()
    errors: tuple[smt.Term, ...] = ()
    decisions: Decisions = ()
    choices: tuple[BoundedChoice, ...] = ()

    def extend(self, outcome: Outcome) -> ExecutionProduct | None:
        decisions = _merge_decisions(self.decisions, outcome.decisions)
        if decisions is None:
            return None
        return ExecutionProduct(
            smt.and_(self.enabled, outcome.enabled),
            self.relations + (outcome.relation,),
            self.errors + (outcome.error,),
            decisions,
            merge_choices(self.choices, outcome.choices),
        )


def _family_products(families: tuple[RelationFamily, ...]) -> tuple[ExecutionProduct, ...]:
    """Compatible joint executions, before combining their observations."""
    partials = [ExecutionProduct()]
    for relation_family in families:
        expanded: list[ExecutionProduct] = []
        for partial in partials:
            for outcome in relation_family.outcomes:
                joint = partial.extend(outcome)
                if joint is not None:
                    expanded.append(joint)
                    construction.require_alternatives(len(expanded), "outcome product")
        partials = expanded
    if not partials:
        raise RelationError("relation family has no compatible outcomes")
    return tuple(partials)


def combine_families(
    families: tuple[RelationFamily, ...],
    combine: Callable[[tuple[Relation, ...]], Relation],
    combine_errors: Callable[
        [tuple[Relation, ...], tuple[smt.Term, ...]],
        smt.Term,
    ] | None = None,
) -> RelationFamily:
    """Take a compatible product, preserving choices and observable errors."""

    return RelationFamily(
        tuple(
            Outcome(
                partial.enabled,
                combine(partial.relations),
                (
                    smt.or_(*partial.errors)
                    if combine_errors is None
                    else combine_errors(partial.relations, partial.errors)
                ),
                partial.decisions,
                partial.choices,
            )
            for partial in _family_products(families)
        )
    )


def _merge_decisions(left: Decisions, right: Decisions) -> Decisions | None:
    merged = dict(left)
    for key, value in right:
        previous = merged.get(key)
        if previous is not None and previous != value:
            return None
        merged[key] = value
    return tuple(sorted(merged.items()))


def merge_choices(
    left: tuple[BoundedChoice, ...],
    right: tuple[BoundedChoice, ...],
) -> tuple[BoundedChoice, ...]:
    merged = {choice.term: choice for choice in left}
    for choice in right:
        previous = merged.get(choice.term)
        if previous is not None and previous.bound != choice.bound:
            raise RelationError("shared bounded choice has inconsistent bounds")
        merged[choice.term] = choice
    return tuple(merged.values())
