"""Proof rules for uniqueness and partitioning of present rows.

A null-safe key identifies at most one row, counting two NULLs as equal.
A partition key only places equal values in the same task. Neither fact
implies the other. Unknown facts use None and must disable the shortcut.
These facts belong to a single enabled outcome, for fixed choices.
"""

from __future__ import annotations

from typing import TYPE_CHECKING, Iterable

from .ir import Aggregate, Project, SortOrder

if TYPE_CHECKING:
    from .relation import Relation


Key = frozenset[str]


def retained_key(
    key: frozenset[str] | None,
    output: tuple[str, ...],
) -> frozenset[str] | None:
    """Retain a certificate only when its complete key remains observable."""

    if key is None:
        return None
    return key if key <= frozenset(output) else None


def projected_key(
    key: frozenset[str] | None,
    project: Project,
) -> frozenset[str] | None:
    """Map a certificate through exact, null-preserving column aliases."""

    if key is None:
        return None
    aliases: dict[str, list[str]] = {}
    for projection in project.columns:
        expression = projection.expression
        if (
            expression.kind == "column"
            and expression.column is not None
            and not projection.error_on_null
        ):
            aliases.setdefault(expression.column, []).append(projection.output)

    result: list[str] = []
    for source in sorted(key):
        outputs = aliases.get(source, ())
        if not outputs:
            return None
        result.append(source if source in outputs else outputs[0])
    projected = frozenset(result)
    return projected if len(projected) == len(key) else None


def aggregate_unique_key(node: Aggregate) -> frozenset[str] | None:
    """Mint the complete null-safe grouping key in the output schema."""

    if not node.keys:
        return None
    if node.distinct_all:
        return frozenset(trait.output for trait in node.aggregates)
    return frozenset(node.keys)


def aggregate_partition_key(
    node: Aggregate,
    key: frozenset[str] | None,
) -> frozenset[str] | None:
    """Retain task disjointness only when grouping cannot combine its key."""

    if key is None or not key <= frozenset(node.keys):
        return None
    if not node.distinct_all:
        return key
    aliases = {
        trait.input: trait.output
        for trait in node.aggregates
    }
    return frozenset(aliases[source] for source in key)


def join_key(kind: str, left: Key | None, right: Key | None) -> Key | None:
    """The reference kernel emits each retained occurrence or pair at most once."""
    if kind in {"left_semi", "left_anti"}:
        return left
    if kind in {"right_semi", "right_anti"}:
        return right
    if kind in {"cross", "inner"} and left is not None and right is not None:
        # The validator requires disjoint schemas for both kinds.
        return left | right
    # In particular, two NULL-extended misses in a full join can collide.
    return None


def lateral_key(domain: Relation, bodies: Iterable[Relation]) -> Key | None:
    """The domain key identifies the invocation. Its selected body emits
    one outcome, so a superset of every possible body key suffices inside it.
    Domain fields shadow body fields in this operator.
    """
    outer = domain.null_safe_unique_key
    if outer is None:
        return None
    shadowed = {column.name for column in domain.columns}
    combined = set(outer)
    for body in bodies:
        key = body.null_safe_unique_key
        if key is None or not key.isdisjoint(shadowed):
            return None
        combined.update(key)
    return frozenset(combined)


def order_covers_unique_key(relation: Relation, order: tuple[SortOrder, ...]) -> bool:
    return covers_unique_key(relation, {item.column for item in order})


def covers_unique_key(relation: Relation, columns: set[str]) -> bool:
    """An alias carries the same Value object, including its NULL bit.

    Require one fixed alias per missing key field across all rows. Picking
    different aliases on different rows would not establish uniqueness.
    """
    key = relation.null_safe_unique_key
    if key is None:
        return False

    def aliases(name: str, candidate: str) -> bool:
        return all(row.values[name] is row.values[candidate] for row in relation.rows)

    for name in key - columns:
        if not any(aliases(name, candidate) for candidate in columns):
            return False
    return True
