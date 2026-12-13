"""Replay complete reduction inputs across a downstream join assignment.

The native adapter has checked routing and the observability of sort peers.
An arithmetic cap on a private pre-join group can be avoided if we can
replay that exact group, including the reduction schedule, on either side.
This rule never identifies two different implementations of a reduction.
"""

from dataclasses import replace

from .bounds import RowBound, table_rows
from .ir import (
    Aggregate, Join, NativeContextBoundary, Project, Scan, Snapshot, Sort, expression_columns, plan_node_inputs,
)


def _branch(node, nodes, tables, row_bound, needed):
    """Match the full stack of grouping operations down to a plain read."""
    groups = []
    while isinstance(node, Aggregate):
        if not node.keys or node.phase != "undefined" or node.distinct_all:
            return None
        groups.append(replace(node, id="", input=""))
        needed = set(node.keys) | {t.input for t in node.aggregates}
        node = nodes[node.input]
    if (not isinstance(node, Scan) or node.predicate or node.pushed_limit or node.predicate_columns
            or tables[node.table].derived_from is not None or table_rows(row_bound, tables[node.table]) >= 1 << 64):
        return None
    # Reading an unused field cannot change which stored occurrences reach
    # the group. Preserve every used binding and the storage implementation.
    kept = tuple(c for c in node.columns if c.output in needed)
    if {c.output for c in kept} != needed:
        return None
    return groups, replace(node, id="", columns=kept)


def _plain(p):
    return not p.error_on_null and not p.require_total and p.require_at_most_one is None


def _consumer(result, nodes):
    """Trace visible fields through a complete sort, optional RANK and column copies."""
    if (not isinstance(result, Project) or not result.ordered or result.logical_window
            or any(not _plain(p) or p.expression.kind != "column" for p in result.columns)):
        return None
    sort = nodes[result.input]
    if not isinstance(sort, Sort) or sort.phase != "undefined" or sort.limit is not None or not sort.order:
        return None
    needed = {p.expression.column for p in result.columns} | {k.column for k in sort.order}
    node = nodes[sort.input]
    rank = None
    if isinstance(node, Project) and node.logical_window:
        # RANK is determined by the bag, including multiplicity of peers.
        # The order of the carried fields in the window schema is immaterial.
        calls = [p for p in node.columns if p.expression.kind != "column"]
        if len(calls) != 1 or calls[0].expression.kind != "window_rank":
            return None
        rank = calls[0]
        if (any(not _plain(p) for p in node.columns)
                or any(p.output != p.expression.column for p in node.columns if p is not rank)):
            return None
        needed.discard(rank.output)
        needed.update(expression_columns(rank.expression))
        node = nodes[node.input]
    if isinstance(node, Project):
        if (node.logical_window or not node.ordered or any(
                not _plain(p) or p.expression.kind != "column" or p.output != p.expression.column
                for p in node.columns)):
            return None
        node = nodes[node.input]
    if (not isinstance(node, Join) or node.kind != "inner" or not node.keys
            or node.predicate.kind != "literal" or node.predicate.value is not True):
        return None
    return node, needed, (rank, sort.order, result.columns)


def _signature(snapshot, limits, row_bound):
    plan = snapshot.plan
    if snapshot.stage_graph or snapshot.unordered_result or plan.subplans:
        return None
    nodes = plan.node_map()
    # All nodes in a validated plan are reachable. A second consumer of
    # any one producer would make its execution choices observable twice.
    if sum(len(plan_node_inputs(n)) for n in plan.nodes) != len(nodes) - 1:
        return None
    consumer = _consumer(nodes[plan.root], nodes)
    if consumer is None:
        return None
    join, needed, observation = consumer
    group = nodes[join.right]
    if not isinstance(group, Aggregate) or set(group.keys) != {k.right for k in join.keys}:
        return None
    if any(limit.reduction != group.id or limit.input != group.input or limit.keys != group.keys
           or limit.guard_project is not None for limit in limits):
        return None

    # A full grouping key gives at most one right partner per left row.
    # Neither a grouped input nor the join can increase the scan bound.
    outputs = set(group.keys) | {t.output for t in group.aggregates}
    left = nodes[join.left]
    if isinstance(left, Scan):
        columns = {c.output for c in left.columns}
    elif isinstance(left, Aggregate):
        columns = set(left.keys) | {t.output for t in left.aggregates}
    else:
        return None
    if columns & outputs:
        return None
    tables = snapshot.table_map()
    rows = _branch(left, nodes, tables, row_bound, (needed - outputs) | {k.left for k in join.keys})
    groups = _branch(group, nodes, tables, row_bound, outputs)
    if rows is None or groups is None:
        return None
    return rows, groups, join.keys, observation


def matches(before: Snapshot, after: Snapshot, boundaries: tuple[NativeContextBoundary, ...], row_bound: RowBound) -> bool:
    """Only native arithmetic obligations can be discharged by this proof."""
    if not boundaries or any(not b.group_bounds or any(limit.reduction is None for limit in b.group_bounds)
                             or b.snapshot not in (before, after) for b in boundaries):
        return False

    def signature(snapshot):
        limits = [limit for b in boundaries if b.snapshot == snapshot for limit in b.group_bounds]
        return _signature(snapshot, limits, row_bound)

    left = signature(before)
    return left is not None and left == signature(after)
