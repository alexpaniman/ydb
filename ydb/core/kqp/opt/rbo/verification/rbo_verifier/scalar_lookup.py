"""Trace the base columns of closed scalar lookups and their integer filters."""

from dataclasses import dataclass, replace

from .bounds import FunctionalDependency, KeyRowBound, TableRowBounds, table_rows
from .group_cardinality import _integer_constant, trace_group_input
from .ir import Aggregate, Filter, Join, Project, ScalarSubplan, Scan, _conjuncts
from .types import INTEGER_TYPES, STRING_TYPES


@dataclass(frozen=True)
class Lookup:
    table: str
    filters: tuple[tuple[str, tuple[int | None, ...]], ...]
    group_columns: tuple[str, ...] | None


def _lookup_dependencies(table, lookup):
    fixed = tuple(c for c, values in lookup.filters if len(values) == 1 and values[0] is not None)
    if not fixed:
        return ()
    targets = lookup.group_columns
    if targets is None:
        columns = table.column_map()
        targets = next((key.columns for key in table.unique_keys if all(
            columns[c].type in INTEGER_TYPES and not (key.nulls_distinct and columns[c].nullable)
            for c in key.columns)), ())
    return tuple(FunctionalDependency(table.name, fixed, c) for c in targets if c not in fixed)


def _with_dependencies(limits, dependencies):
    return replace(limits, dependencies=tuple(sorted(dependencies, key=lambda d: (d.table, d.columns, d.dependent))))


def propose_dependencies(before, limits):
    """Propose explicit restrictions for a lookup with fixed integer keys.

    Fixed fields might determine the DISTINCT key or a stored unique key.
    The caller must recheck the complete plans under the proposed domain.
    """
    dependencies = set(limits.dependencies)
    for sub in before.plan.subplans:
        if not isinstance(sub, ScalarSubplan):
            continue
        try:
            lookup = source_lookup(before, sub.root)
        except ValueError:
            continue
        dependencies.update(_lookup_dependencies(before.table_map()[lookup.table], lookup))
    return _with_dependencies(limits, dependencies)


def _grouped_dependencies(snapshot, group, table, names):
    """COUNT over GROUP BY (k, v) only needs one distinct v per k."""
    columns = table.column_map()
    if not group.keys or not names or any(columns[c].type not in INTEGER_TYPES for c in names):
        return ()
    try:
        lookup = source_lookup(snapshot, group.input)
    except ValueError:
        return ()
    return tuple(FunctionalDependency(table.name, names, c) for c in lookup.group_columns or () if c not in names)


def _lookup_by_domain(nodes, group):
    """Suggest the lookup key joined to distinct invocation keys.

    The recheck must still prove the join, its multiplicity and all
    other uses of the same table under the suggested restriction.
    """
    node, fixed = nodes[group.input], set(group.keys)
    while isinstance(node, (Project, Filter)):
        if isinstance(node, Project):
            fixed = {c.expression.column for c in node.columns
                     if c.output in fixed and c.expression.kind == "column"}
        else:
            for predicate in _conjuncts(node.predicate):
                if predicate.kind == "eq" and all(c.kind == "column" for c in predicate.args):
                    pair = {c.column for c in predicate.args}
                    if pair & fixed:
                        fixed.update(pair)
        node = nodes[node.input]
    if not isinstance(node, Join) or node.kind not in {"inner", "cross"}:
        return None, set()
    domain = nodes[node.left]
    if not isinstance(domain, Aggregate) or domain.aggregates or not domain.keys:
        return None, set()
    fixed.update(k.right for k in node.keys if k.left in fixed)
    return trace_group_input(nodes, node.right, fixed)


def propose_guard_limits(snapshots, bound):
    """Try constraints on grouped values before restricting raw row counts.

    Collect restrictions across all supplied plans. Every suggestion
    still needs a fresh proof on the complete comparison.
    """
    limits = TableRowBounds(bound, {}) if isinstance(bound, int) else bound
    caps = dict(limits.caps)
    per_key = {(k.table, k.columns): k.maximum for k in limits.key_row_bounds}
    dependencies = set(limits.dependencies)
    grouped = set()
    by_value = set()
    for snapshot in snapshots:
        nodes = snapshot.plan.node_map()
        tables = snapshot.table_map()
        for node in snapshot.plan.nodes:
            if not isinstance(node, Project) or not any(c.require_at_most_one for c in node.columns):
                continue
            group = nodes[node.input]
            if not isinstance(group, Aggregate) or group.phase != "undefined":
                continue
            scan, fields = trace_group_input(nodes, group.input, group.keys)
            if group.keys and isinstance(scan, Join):
                scan, fields = _lookup_by_domain(nodes, group)
            if not isinstance(scan, Scan):
                continue
            table = tables[scan.table]
            if table.derived_from or table_rows(limits, table) <= 1:
                continue
            names = tuple(sorted({c.source for c in scan.columns if c.output in fields}))
            if not group.keys:
                # A global lookup can still fix a calendar key, for example.
                # A dependency permits duplicate rows of the same DISTINCT value.
                try:
                    lookup = source_lookup(snapshot, group.input)
                except ValueError:
                    continue
                if proposed := _lookup_dependencies(table, lookup):
                    dependencies.update(proposed)
                    continue
                names = tuple(c for c, values in lookup.filters if len(values) == 1)
                if not names:
                    caps[table.name] = 1
                    continue
            columns = table.column_map()
            if names and all(columns[c].type in INTEGER_TYPES | STRING_TYPES for c in names):
                key = table.name, names
                if proposed := _grouped_dependencies(snapshot, group, table, names):
                    grouped.add(key)
                    by_value.update(proposed)
                else:
                    per_key[key] = min(1, per_key.get(key, 1))

    def candidate(required):
        keys = tuple(sorted(KeyRowBound(t, cols, n) for (t, cols), n in per_key.items()))
        return replace(_with_dependencies(limits, required), caps=caps, key_row_bounds=keys)

    if grouped:
        weaker = candidate(dependencies | by_value)
        if weaker != limits:
            yield weaker
        # A nullable determinant, another guard or a native join obligation
        # can still require the stronger NULL-safe row cap.
        for key in grouped:
            per_key[key] = min(1, per_key.get(key, 1))
    by_count = candidate(dependencies)
    if by_count != limits:
        yield by_count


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
