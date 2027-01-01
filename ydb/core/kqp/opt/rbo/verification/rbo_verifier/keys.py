"""Proof rules for uniqueness and partitioning of present rows.

A null-safe key identifies at most one row, counting two NULLs as equal.
A partition key only places equal values in the same task. Neither fact
implies the other. Unknown facts use None and must disable the shortcut.
These facts belong to a single enabled outcome, for fixed choices.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import TYPE_CHECKING, Iterable

from .errors import RelationError
from .ir import Aggregate, Expr, Filter, Join, Project, Scan, SortOrder, Table
from .join import Payload, shape
from .types import FLOAT_TYPES, is_decimal_type

if TYPE_CHECKING:
    from .analysis import AnalyzedPlan
    from .rows import Relation


Key = frozenset[str]


@dataclass(frozen=True, slots=True)
class MatchedKey:
    """The probe key identifies matches. Every miss has all its fields NULL.

    Only the immediate consuming join can use this fact. One strict
    comparison on a component excludes every padded miss from its matches.
    """

    producer: str
    columns: Key

    def for_join(self, source: str, strict: Iterable[str]) -> Key | None:
        if self.producer == source and not self.columns.isdisjoint(strict):
            return self.columns
        return None


def direct_equalities(conjuncts: Iterable[Expr]) -> list[tuple[str, str]]:
    """Local column comparisons eligible for the filtered cross join planner."""
    pairs = []
    for term in conjuncts:
        if (term.kind != "eq" or term.null_safe or len(term.args) != 2
                or any(c.kind != "column" or c.column is None or c.depth is not None for c in term.args)):
            continue
        left, right = term.args
        assert left.column is not None and right.column is not None
        pairs.append((left.column, right.column))
    return pairs


def scan_unique_key(scan: Scan, table: Table) -> Key | None:
    """A complete stored key whose uniqueness also covers present NULLs."""
    aliases = {c.source: c.output for c in scan.columns}
    columns = table.column_map()
    for key in table.unique_keys:
        if all(name in aliases and (not key.nulls_distinct or not columns[name].nullable)
               and columns[name].type not in FLOAT_TYPES and not is_decimal_type(columns[name].type)
               for name in key.columns):
            return frozenset(aliases[name] for name in key.columns)
    return None


def _copy_origin(context: AnalyzedPlan, source: str, name: str):
    """Follow exact copies on one port. A self-join has two distinct occurrences."""
    ports = []
    while True:
        node = context.nodes[source]
        if isinstance(node, Project):
            field = next((c for c in node.columns if c.output == name), None)
            if (field is None or field.error_on_null or field.expression.kind != "column"
                    or field.expression.column is None or field.expression.depth is not None):
                break
            name, source = field.expression.column, node.input
        elif isinstance(node, Filter):
            source = node.input
        elif isinstance(node, Join):
            left = name in context.schemas[node.left]
            if left == (name in context.schemas[node.right]):
                break
            ports.append((source, left))
            source = node.left if left else node.right
        else:
            break
    return tuple(ports), source, name


def _covered(context, source, key, compared, rows):
    if key <= compared:
        return True
    if context is None or not compared:
        return False
    # Alias selection in projected_key may keep a different copy from
    # the one used in the join. Require one origin for every component.
    origins = {_copy_origin(context, source, name) for name in compared}
    if not all(_copy_origin(context, source, name) in origins for name in key - compared):
        return False
    if rows is not None and not covers_unique_key(rows, compared):
        raise RelationError("join key aliases do not carry the same input values")
    return True


def unique_lookup_side(node: Join, left: Relation, right: Relation, context: AnalyzedPlan | None = None) -> str | None:
    return lookup_side(node, left.null_safe_unique_key, right.null_safe_unique_key, left.columns, right.columns,
                       context=context, left=left, right=right,
                       matched_left=left.matched_key, matched_right=right.matched_key)


def lookup_side(node: Join, lhs: Key | None, rhs: Key | None, left_columns, right_columns,
                *, context: AnalyzedPlan | None = None, left=None, right=None,
                matched_left: MatchedKey | None = None, matched_right: MatchedKey | None = None) -> str | None:
    """A probe fixes every component of one input's null-safe unique key.

    Ordinary equality can only remove NULL matches. A residual may only
    remove matches too. Require identical types with exact key equality.
    """
    if node.kind not in {"inner", "left", "right"}:
        return None
    if matched_left is not None:
        lhs = lhs or matched_left.for_join(node.left, (k.left for k in node.keys if not k.equal_nulls))
    if matched_right is not None:
        rhs = rhs or matched_right.for_join(node.right, (k.right for k in node.keys if not k.equal_nulls))
    if not (lhs or rhs):
        return None
    ltypes = {c.name: c.type for c in left_columns}
    rtypes = {c.name: c.type for c in right_columns}
    exact = [k for k in node.keys if ltypes[k.left] == rtypes[k.right]
             and ltypes[k.left] not in FLOAT_TYPES and not is_decimal_type(ltypes[k.left])]
    # Prefer keeping the ordinary driving order. Looking up the preserved
    # side of an outer join requires a separate set of unmatched rows.
    order = ("left", "right") if node.kind == "right" else ("right", "left")
    for side in order:
        if side == "right" and rhs and _covered(context, node.right, rhs, {k.right for k in exact}, right):
            return side
        if side == "left" and lhs and _covered(context, node.left, lhs, {k.left for k in exact}, left):
            return side
    return None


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
            and expression.depth is None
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


def join_partition_key(kind: str, left: Key | None, right: Key | None) -> Key | None:
    """Keep only a side that contributes a real row to every result.

    Extra matches may repeat a key on the same task. A NULL extension,
    however, could introduce the same all-NULL tuple on several tasks.
    """
    left_payload, right_payload = shape(kind).payloads
    if left_payload is Payload.PRESENT:
        if right_payload is Payload.PRESENT:
            return left or right
        return left
    return right if right_payload is Payload.PRESENT else None


def join_key(kind: str, left: Key | None, right: Key | None) -> Key | None:
    """The reference kernel emits each retained occurrence or pair at most once."""
    left_payload, right_payload = shape(kind).payloads
    if right_payload is Payload.ABSENT:
        return left
    if left_payload is Payload.ABSENT:
        return right
    # In particular, two NULL-extended misses in a full join can collide.
    if Payload.NULL_EXTENDED in (left_payload, right_payload) or left is None or right is None:
        return None
    return left | right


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
