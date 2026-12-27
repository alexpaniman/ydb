"""Check the shared visit order of a local and final SOME reduction."""

from dataclasses import dataclass

from .bounds import table_rows
from .ir import (
    Aggregate, Expr, Filter, Limit, Plan, Project, Scan, ScanColumn, Snapshot, SnapshotError, Sort, Table,
    _total_probe_expression,
)
from .scan_matching import filtered_scan, rename_predicate
from .types import DOUBLE


@dataclass(frozen=True)
class Selection:
    table: Table
    columns: tuple[str, ...]
    keys: tuple[str, ...]
    outputs: tuple[tuple[str, str | None], ...] | None
    predicates: tuple[Expr, ...]

    def needs_schedule(self, bound) -> bool:
        # A single lane can choose any non-NULL input. Required lanes
        # choose one complete row together. Neither depends on chunking.
        if len(set(self.columns)) <= 1 or table_rows(bound, self.table) <= 2:
            return False
        schema = self.table.column_map()
        return any(schema[name].nullable for name in self.columns)


def staged_some(snapshot):
    return snapshot.stage_graph is not None and any(
        isinstance(node, Aggregate) and any(t.function == "some" for t in node.aggregates)
        for node in snapshot.plan.nodes)


def _projection(node, *, allow_void=False):
    if node.logical_window or any(
            c.expression.kind not in ({"column", "void"} if allow_void else {"column"})
            or c.error_on_null or c.require_total or c.require_at_most_one is not None for c in node.columns):
        return None
    return {c.output: c.expression.column for c in node.columns}


def _group(node, phase):
    return (isinstance(node, Aggregate) and node.phase == phase and not node.distinct_all
            and any(t.function == "some" for t in node.aggregates)
            and all(not t.distinct and not t.unwrap and t.state is None for t in node.aggregates))


def _split(graph, group, nodes):
    """Match the actual lane wiring and the exchange at the group boundary."""
    if not _group(group, "final"):
        return None
    partial = nodes[group.input]
    if not _group(partial, "intermediate") or partial.keys != group.keys:
        return None
    stages = graph.stage_map()
    edges = [e for e in graph.edges if group.id in stages[e.consumer].nodes]
    if len(edges) != 1:
        return None
    edge, = edges
    if (stages[edge.consumer].inputs != (partial.id,) or partial.id not in stages[edge.producer].nodes
            or stages[edge.producer].inputs):
        return None
    # A serial gather receives all groups. A hash on a subset of the
    # grouping key sends every partial of the same group to one task.
    if not ((edge.kind == "union_all" and not edge.parallel)
            or (edge.kind == "hash_shuffle" and edge.keys and set(edge.keys) <= set(group.keys))):
        return None
    starts = {t.output: t for t in partial.aggregates}
    aliases = {key: key for key in group.keys}
    for t in group.aggregates:
        start = starts.get(t.input)
        if (start is None or t.function != ("sum" if start.function == "count" else start.function)
                or start.output_type != t.output_type or start.function == "count" and t.output_nullable):
            return None
        aliases[t.output] = start.output
    return partial, aliases


def selection(snapshot: Snapshot) -> Selection | None:
    """Trace fields through column copies, a single reduction and total filters.

    A tail with a limit or sort can use the explicit evaluator. It cannot
    use the bag shortcut, which compares only the reduction outputs.
    """
    if snapshot.plan.subplans:
        return None
    nodes = snapshot.plan.node_map()
    group, fields = nodes[snapshot.plan.root], snapshot.plan.output
    while isinstance(group, (Project, Sort, Limit)):
        if isinstance(group, Project):
            aliases = _projection(group)
            if aliases is None:
                return None
            if fields is not None:
                fields = tuple(aliases[k] for k in fields)
        else:
            fields = None
        group = nodes[group.input]
    if snapshot.stage_graph is not None:
        split = _split(snapshot.stage_graph, group, nodes)
        if split is None:
            return None
        group, aliases = split
        if fields is not None:
            if len(snapshot.stage_graph.stages) != 2:
                return None
            fields = tuple(aliases[k] for k in fields)
    elif not _group(group, "undefined"):
        return None

    arguments = {name: name for name in (*group.keys, *(t.input for t in group.aggregates))}
    node = nodes[group.input]
    while isinstance(node, Project):
        aliases = _projection(node, allow_void=True)
        if aliases is None:
            return None
        arguments = {k: aliases[v] if v is not None else None for k, v in arguments.items()}
        node = nodes[node.input]
    scan, filters = filtered_scan(node, nodes)
    if scan is None or scan.pushed_limit is not None or scan.open_error is not None:
        return None
    table = snapshot.table_map()[scan.table]
    if table.derived_from is not None:
        return None
    stored = {c.output: c.source for c in scan.columns + scan.predicate_columns}
    predicates = [f.predicate for f in filters]
    if scan.predicate is not None:
        if not _total_probe_expression(scan.predicate):
            return None
        predicates.append(scan.predicate)
    sources = {k: stored[v] if v is not None else None for k, v in arguments.items()}
    result = {k: ("key", sources[k]) for k in group.keys}
    result.update((t.output, (t.function, sources[t.input])) for t in group.aggregates)
    lanes = tuple(sources[t.input] for t in group.aggregates if t.function == "some")
    return Selection(table, lanes, tuple(sources[k] for k in group.keys),
                     tuple(result[k] for k in fields) if fields is not None else None,
                     tuple(rename_predicate(p, stored) for p in predicates))


def _input(s: Selection):
    """Check filter membership on a projection without floating payloads.

    With no keys or other constraints this includes every projected row.
    Validation fails if a predicate reads a dropped field. Equal filtered
    bags then keep exactly the same occurrences of every input tuple,
    including its unobserved Double payloads.
    """
    from .analysis import ValidatedPlan
    table = Table(s.table.name, tuple(c for c in s.table.columns if c.type != DOUBLE), ())
    columns = tuple(ScanColumn(c.name, c.name) for c in table.columns)
    nodes = [Scan("source", s.table.name, columns, None, None)]
    for i, predicate in enumerate(s.predicates):
        nodes.append(Filter(f"filter{i}", nodes[-1].id, predicate))
    plan = Plan(tuple(nodes), nodes[-1].id, tuple(c.output for c in columns), ())
    return ValidatedPlan(Snapshot((table,), plan))


def equivalent(before, after, bound):
    """Prove the two reductions have the same possible output bags.

    For at most two rows per input, both orders within a group are
    available either locally or between singleton partials. Orders of
    disjoint groups can be concatenated. More rows can interleave in a
    way that cannot survive a local choice of several nullable lanes.
    """
    if before.stage_graph is not None or after.stage_graph is None or before.semantic_mode != after.semantic_mode:
        return False
    a, b = selection(before), selection(after)
    if (a is None or b is None or a.outputs is None or a.outputs != b.outputs or a.table != b.table
            or a.keys != b.keys or b.needs_schedule(bound)):
        return False
    if a.predicates == b.predicates:
        return True
    from .logical_congruence import proven_observation
    try:
        left, right = _input(a), _input(b)
    except SnapshotError:
        return False
    return proven_observation(left.snapshot, right.snapshot, before_evaluation=True, row_bound=bound,
                              schemas=(left.schemas, right.schemas), preserve_scan_order=False) is not None
