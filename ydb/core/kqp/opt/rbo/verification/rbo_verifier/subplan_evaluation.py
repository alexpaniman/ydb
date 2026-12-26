"""Bind subplan results to their consumers without changing the physical row.

A closed root can be shared by multiple rows. Its inherited errors are
eager but its scalar cardinality error requires a live consumer row. A body
that captures a value runs once per present outer row. Its caller supplies
an invocation-specific choice and a row-guarded error.
"""

from __future__ import annotations

from collections import ChainMap
from dataclasses import dataclass, replace
from typing import Callable, Mapping

from . import construction, smt
from .errors import RelationError
from .ir import Column, ExistsSubplan, InSubplan, ScalarSubplan, Subplan
from .rows import ExecutionProduct, Occurrence, Outcome, Relation, RelationFamily, Row
from .scalar import Encoder, Value
from .types import BOOL
from .value_transport import select_scalar


@dataclass(frozen=True, slots=True)
class SubplanOutcome:
    """One subplan relation plus any local cardinality error."""

    outcome: Outcome
    cardinality_error: smt.Term

    def __post_init__(self) -> None:
        if self.cardinality_error.sort != smt.BOOL:
            raise ValueError("subplan cardinality error condition must be Boolean")


@dataclass(frozen=True, slots=True)
class SubplanFamily:
    """Subplan outcomes whose local cardinality error is demand-gated later."""

    outcomes: tuple[SubplanOutcome, ...]


def _physical_values(index: int, row: Row) -> Mapping[str, Value]:
    return row.values


@dataclass(frozen=True, slots=True)
class ConsumerInput:
    """One execution and the columns visible while evaluating a Filter or Project."""

    outcome: Outcome
    values: Callable[[int, Row], Mapping[str, Value]] = _physical_values


@dataclass(frozen=True, slots=True)
class BindingProduct:
    """Outer rows followed by one relation per closed binding in plan order."""

    execution: ExecutionProduct
    row_bindings: tuple[Mapping[str, Value], ...]
    correlated_errors: tuple[smt.Term, ...]
    cardinality_errors: tuple[smt.Term, ...] = ()

    def extend(self, candidate: SubplanOutcome) -> BindingProduct | None:
        execution = self.execution.extend(candidate.outcome)
        if execution is None:
            return None
        return replace(
            self,
            execution=execution,
            cardinality_errors=self.cardinality_errors + (candidate.cardinality_error,),
        )

    def bind(
        self,
        closed: tuple[Subplan, ...],
        scalar: Encoder,
        budget: construction.PairBudget,
    ) -> ConsumerInput:
        joint = self.execution
        outer, *inner = joint.relations
        if len(outer.rows) != len(self.row_bindings) or len(closed) != len(inner):
            raise RelationError("subplan bindings must align with outer rows and closed roots")
        budget.charge(len(outer.rows) * sum(
            len(root.rows) for plan, root in zip(closed, inner)
            if isinstance(plan, (ExistsSubplan, InSubplan))
        ))

        def values(index: int, row: Row) -> Mapping[str, Value]:
            # Validation excludes collisions with physical columns. Keep
            # virtual columns local to this expression evaluation.
            result = dict(row.values)
            for plan, root in zip(closed, inner):
                result[plan.binding] = binding_value(scalar, plan, row, root)
            result.update(self.row_bindings[index])
            return result

        # A dead expression branch still demands the binding on a live row.
        demanded = smt.or_(*(row.present for row in outer.rows))
        error = smt.or_(
            *joint.errors,
            *self.correlated_errors,
            *(smt.and_(demanded, failure) for failure in self.cardinality_errors),
        )
        return ConsumerInput(Outcome(joint.enabled, outer, error, joint.decisions, joint.choices), values)


def bind_closed(
    products: list[BindingProduct], family: SubplanFamily,
) -> list[BindingProduct]:
    """Append one closed root to every compatible execution of the consumer."""
    expanded = []
    for product in products:
        for candidate in family.outcomes:
            joint = product.extend(candidate)
            if joint is not None:
                expanded.append(joint)
                construction.require_alternatives(len(expanded), "subplan outcome product")
    if not expanded:
        raise RelationError("subplan binding family has no compatible outcomes")
    return expanded


def scalarize(
    scalar: Encoder, subplan: ScalarSubplan, family: RelationFamily,
) -> SubplanFamily:
    """Zero rows give NULL. A second row is a deferred cardinality error."""
    binding = subplan.binding
    column = Column(binding, subplan.output.type, True)
    outcomes = []
    for outcome in family.outcomes:
        rows = outcome.relation.rows
        # The selected payload is observable only when at most one row is live.
        selected = select_scalar(
            tuple((row.present, row.values[subplan.output.column]) for row in reversed(rows)),
            scalar.null(subplan.output.type),
        )
        count = smt.add(*(smt.ite(row.present, smt.ONE, smt.ZERO) for row in rows))
        row = Row(smt.TRUE, {binding: selected}, Occurrence("scalar_subplan", binding))
        result = replace(outcome, relation=Relation((column,), (row,)))
        outcomes.append(SubplanOutcome(result, smt.lt(smt.ONE, count)))
    return SubplanFamily(tuple(outcomes))


def binding_value(
    scalar: Encoder,
    subplan: Subplan,
    outer_row: Row,
    relation: Relation,
) -> Value:
    if isinstance(subplan, ScalarSubplan):
        return relation.rows[0].values[subplan.binding]
    if not isinstance(subplan, (ExistsSubplan, InSubplan)):
        raise RelationError(f"unrecognized subplan {type(subplan).__name__}")
    matches = []
    unknowns = []
    captures = {name: outer_row.values[name] for name in subplan.dependencies}
    for inner_row in relation.rows:
        match = inner_row.present
        scope = ChainMap(inner_row.values, captures) if captures else inner_row.values
        if subplan.predicate is not None:
            match = smt.and_(match, scalar.is_true(scalar.evaluate(subplan.predicate, scope)))
        if isinstance(subplan, InSubplan):
            outer_value = outer_row.values[subplan.lookup.column]
            inner_value = (inner_row.values[subplan.output.column] if subplan.element is None
                           else scalar.evaluate(subplan.element, scope))
            # Payload identity is not SQL equality for Decimal. Align scales
            # and compare special values just as for a mark join.
            equal = scalar.equal(outer_value, inner_value)
            if subplan.nullable:
                unknowns.append(smt.and_(match, equal.is_null))
            match = smt.and_(match, scalar.is_true(equal))
        matches.append(match)
    matched = smt.or_(*matches)
    return Value(BOOL, smt.and_(smt.not_(matched), smt.or_(*unknowns)), matched)
