"""Symbolic rows, relations and families of possible executions.

A row belongs to a relation when its presence predicate holds. An outcome
adds enabledness, error and choices. Family composition preserves shared
decisions instead of taking an unrestricted Cartesian product."""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Callable, Mapping, TypeAlias

from . import construction, smt
from .errors import RelationError
from .ir import Column, SortOrder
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
        if self.term.sort != smt.BOOL:
            raise ValueError("partition fact must use an SMT Boolean")


@dataclass(frozen=True, slots=True)
class Row:
    present: smt.Term
    values: Mapping[str, Value]
    occurrence: Occurrence | None = None
    partition_facts: frozenset[PartitionFact] = frozenset()


@dataclass(frozen=True, slots=True)
class Relation:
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

    def __post_init__(self) -> None:
        construction.require_rows(len(self.rows), "relation")
        column_names = frozenset(column.name for column in self.columns)
        for name, key in (
            ("null-safe unique key", self.null_safe_unique_key),
            ("task partition key", self.task_partition_key),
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


@dataclass(frozen=True, slots=True)
class Outcome:
    """One enabled query observation and its correlated relational choices."""

    enabled: smt.Term
    relation: Relation
    error: smt.Term
    decisions: tuple[tuple[str, int], ...] = ()
    choices: tuple[BoundedChoice, ...] = ()

    def __post_init__(self) -> None:
        if self.enabled.sort != smt.BOOL:
            raise ValueError("outcome enabled condition must be Boolean")
        if self.error.sort != smt.BOOL:
            raise ValueError("outcome error condition must be Boolean")


@dataclass(frozen=True, slots=True)
class RelationFamily:
    """All bags a plan may produce for one symbolic database."""

    outcomes: tuple[Outcome, ...]

    @property
    def columns(self) -> tuple[Column, ...]:
        if not self.outcomes:
            raise RelationError("relation family has no outcomes")
        columns = self.outcomes[0].relation.columns
        if any(outcome.relation.columns != columns for outcome in self.outcomes[1:]):
            raise RelationError("relation-family outcome schemas differ")
        return columns

    @property
    def sequence(self) -> bool:
        if not self.outcomes:
            raise RelationError("relation family has no outcomes")
        sequence = self.outcomes[0].relation.sequence
        if any(outcome.relation.sequence != sequence for outcome in self.outcomes[1:]):
            raise RelationError("relation-family outcomes disagree on sequence semantics")
        return sequence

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
    return RelationFamily(
        tuple(
            Outcome(
                outcome.enabled,
                transform(outcome.relation),
                outcome.error,
                outcome.decisions,
                outcome.choices,
            )
            for outcome in family.outcomes
        )
    )


@dataclass(frozen=True, slots=True)
class _FamilyProduct:
    """One compatible partial product, before the operator combines its rows."""

    enabled: smt.Term = smt.TRUE
    relations: tuple[Relation, ...] = ()
    errors: tuple[smt.Term, ...] = ()
    decisions: tuple[tuple[str, int], ...] = ()
    choices: tuple[BoundedChoice, ...] = ()


def _family_products(families: tuple[RelationFamily, ...]) -> tuple[_FamilyProduct, ...]:
    """Compatible joint executions, before combining their observations."""
    partials = [_FamilyProduct()]
    for relation_family in families:
        expanded: list[_FamilyProduct] = []
        for partial in partials:
            for outcome in relation_family.outcomes:
                merged = merge_decisions(partial.decisions, outcome.decisions)
                if merged is None:
                    continue
                expanded.append(
                    _FamilyProduct(
                        smt.and_(partial.enabled, outcome.enabled),
                        partial.relations + (outcome.relation,),
                        partial.errors + (outcome.error,),
                        merged,
                        merge_choices(partial.choices, outcome.choices),
                    )
                )
                if len(expanded) > construction.MAX_OUTCOME_ALTERNATIVES:
                    raise RelationError(
                        "outcome product exceeds "
                        f"the {construction.MAX_OUTCOME_ALTERNATIVES} alternative audit bound"
                    )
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


def merge_decisions(
    left: tuple[tuple[str, int], ...],
    right: tuple[tuple[str, int], ...],
) -> tuple[tuple[str, int], ...] | None:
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
