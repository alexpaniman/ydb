"""Bound the cardinality of closed Initial scalar lookups on complete source exports."""

from dataclasses import dataclass

from rbo_verifier.group_cardinality import _integer_constant
from rbo_verifier.ir import Aggregate, Filter, Project, Scan, _conjuncts
from rbo_verifier.types import INTEGER_TYPES, integer_bounds

from .source_csv import source_paths, source_records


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


def _source_lookup(snapshot, root):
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


def _integer(raw, column, limits):
    if raw in ("", "\\N") and column.nullable:
        return None
    digits = raw[1:] if raw.startswith(("-", "+")) else raw
    if not (digits.isascii() and digits.isdecimal()):
        raise ValueError(f"{column.name}: expected a decimal {column.type} or a nullable integer marker")
    value = int(raw)
    if not limits[0] <= value < limits[1]:
        raise ValueError(f"{column.name}: integer outside {column.type}")
    return value


def _measure(table, shards, lookups, cap, delimiter):
    fields = sorted({name for lookup in lookups for name, _ in lookup.filters}
                    | {name for lookup in lookups for name in (lookup.group_columns or ())})
    declarations = table.column_map()
    types = [(declarations[name], integer_bounds(declarations[name].type)) for name in fields]
    indexes = {name: i for i, name in enumerate(fields)}
    # Share a measurement across result slots or bindings with the same lookup.
    # Remember at most two different keys across all shards, including NULL.
    groups = {lookup: {} for lookup in lookups}
    matches = dict.fromkeys(lookups, 0)
    rules = [(lookup, [(indexes[n], frozenset(v)) for n, v in lookup.filters], [indexes[n] for n in (lookup.group_columns or ())])
             for lookup in lookups]
    pieces = []
    for path in shards:
        with source_records(path, delimiter) as (header, records, digest, _):
            if any(name not in header for name in fields):
                raise ValueError(f"{path}: missing required integer lookup column")
            positions = [header[name] for name in fields]
            rows = 0
            for row in records:
                rows += 1
                values = [_integer(row[i], col, limits) for i, (col, limits) in zip(positions, types)]
                for lookup, conditions, keys in rules:
                    if all(values[i] in allowed for i, allowed in conditions):
                        matches[lookup] += 1
                        if lookup.group_columns is not None and len(groups[lookup]) < 2:
                            groups[lookup][tuple(values[i] for i in keys)] = None
            pieces.append({"path": str(path), "rows": rows, "sha256": digest.hexdigest()})
    checks = []
    for lookup, bindings in lookups.items():
        count = len(groups[lookup]) if lookup.group_columns is not None else min(2, matches[lookup])
        checks.append({"bindings": bindings, "integer_filters": dict(lookup.filters),
                       "sample_source_groups": list(groups[lookup]),
                       "source_group_columns": lookup.group_columns, "matching_source_rows": matches[lookup],
                       "upper_bound_capped_at_two": count, "at_most_one_proved": count <= 1})
    total = sum(piece["rows"] for piece in pieces)
    return {"table": table.name, "files": pieces, "rows": total, "row_bound": cap, "checks": checks,
            "satisfied": total <= cap and all(c["at_most_one_proved"] for c in checks)}


def check_scalar_files(files, slots, pairs, catalog, bound, delimiter):
    by_table = {}
    for slot, (initial, _) in zip(slots, pairs, strict=True):
        for req in slot["initial_scalar_lookups"]:
            lookup = _source_lookup(initial, req["root"])
            bindings = by_table.setdefault(lookup.table, {}).setdefault(lookup, [])
            bindings.append({"result_ordinal": slot["result_ordinal"], **req})
    paths = source_paths(files, catalog, by_table.keys(), "--source-utf8-csv")
    tables = {t.name: t for t in catalog}
    checks = [_measure(tables[name], shards, by_table.get(name, {}), bound.caps.get(name, bound.default), delimiter)
              for name, shards in paths.items()]
    return {"satisfied": all(t["satisfied"] for t in checks), "method": "scalar_lookup_records",
            "delimiter": delimiter, "integer_null_markers": ["", "\\N"], "tables": checks}
