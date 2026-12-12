"""Trace the base columns of closed scalar lookups and their integer filters."""

from dataclasses import dataclass

from .group_cardinality import _integer_constant
from .ir import Aggregate, Filter, Project, Scan, _conjuncts
from .types import INTEGER_TYPES


@dataclass(frozen=True)
class Lookup:
    table: str
    filters: tuple[tuple[str, tuple[int | None, ...]], ...]
    group_columns: tuple[str, ...] | None


def _group_sources(expr, inputs):
    """Equal stored tuples give equal results, including NULL and integer overflow."""
    if expr.kind == "column":
        return inputs.get(expr.column)
    if expr.kind in {"literal", "null"} and expr.result_type in INTEGER_TYPES:
        return frozenset()
    if expr.kind in {"add", "sub", "mul"} and expr.result_type in INTEGER_TYPES:
        args = [_group_sources(arg, inputs) for arg in expr.args]
        if all(arg is not None for arg in args):
            return frozenset().union(*args)
    return None


def _integer_filter(term):
    """Return a necessary set of values for a single integer filter column."""
    if term.kind == "not" and term.args[0].kind == "exists":
        return term.args[0].args[0], {None}
    if term.kind == "eq":
        column, literal = term.args
        if literal.kind == "column":
            column, literal = literal, column
        value = _integer_constant(literal)
        if value is not None:
            return column, {value}
    if term.kind == "in":
        values = set()
        for item in term.args[1:]:
            if item.kind == "null":
                continue  # An ordinary IN comparison with NULL cannot be TRUE.
            value = _integer_constant(item)
            if value is None:
                return None
            values.add(value)
        return term.args[0], values
    return None


def source_lookup(snapshot, root):
    """Necessary row predicates and all DISTINCT keys of one Initial scan."""
    nodes = snapshot.plan.node_map()
    node = nodes[root]
    path = []
    while isinstance(node, (Project, Filter, Aggregate)):
        path.append(node)
        node = nodes[node.input]
    if not isinstance(node, Scan) or snapshot.table_map()[node.table].derived_from:
        raise ValueError(f"{root}: scalar lookup must trace to one base table")
    table = snapshot.table_map()[node.table]
    columns = table.column_map()
    aliases = {c.output: c.source for c in node.columns}
    predicates = {}

    def restrict(expr, names):
        # Dropping an unrecognized conjunct can only increase the counted bag.
        for term in _conjuncts(expr):
            test = _integer_filter(term)
            if test is None:
                continue
            column, values = test
            field = names.get(column.column) if column.kind == "column" else None
            if field is not None and columns[field].type in INTEGER_TYPES:
                predicates.setdefault(field, values).intersection_update(values)

    if node.predicate is not None:
        restrict(node.predicate, aliases | {c.output: c.source for c in node.predicate_columns})
    sources = {c: frozenset((f,)) for c, f in aliases.items() if columns[f].type in INTEGER_TYPES}
    keys = None
    for op in reversed(path):
        if isinstance(op, Filter):
            restrict(op.predicate, aliases)
        elif isinstance(op, Project):
            sources = {c.output: _group_sources(c.expression, sources) for c in op.columns}
            aliases = {c.output: aliases[c.expression.column] for c in op.columns
                       if c.expression.kind == "column" and c.expression.column in aliases}
        else:
            if not op.keys or op.phase != "undefined" or not (op.distinct_all or not op.aggregates):
                raise ValueError(f"{root}: expected a logical aggregate with nonempty grouping keys")
            if all(sources.get(k) is not None for k in op.keys):
                keys = tuple(sorted(frozenset().union(*(sources[k] for k in op.keys))))
            # Later filters and projections still cannot increase the row count.
            # Do not trace computed group values back across the aggregate.
            aliases = {}
            sources = {}
    filters = tuple((name, tuple(sorted(values, key=lambda v: (v is not None, v)))) for name, values in sorted(predicates.items()))
    return Lookup(table.name, filters, keys)
