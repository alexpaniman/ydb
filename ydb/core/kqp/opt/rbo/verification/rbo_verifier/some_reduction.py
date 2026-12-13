"""A shared visit order for a split, global integer SOME reduction."""

from dataclasses import dataclass

from .bounds import table_rows
from .ir import Aggregate, Project, Scan, Snapshot, Table


@dataclass(frozen=True)
class Selection:
    table: Table
    columns: tuple[str, ...]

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


def _copies(node, fields, nodes):
    while isinstance(node, Project):
        if node.logical_window or any(
                c.expression.kind != "column" or c.error_on_null or c.require_total or c.require_at_most_one is not None
                for c in node.columns):
            return None, ()
        aliases = {c.output: c.expression.column for c in node.columns}
        fields = tuple(aliases[k] for k in fields)
        node = nodes[node.input]
    return node, fields


def _global_some(node, phase):
    return (isinstance(node, Aggregate) and node.phase == phase and not node.keys and not node.distinct_all
            and all(t.function == "some" and not t.distinct and not t.unwrap and t.state is None
                    for t in node.aggregates))


def selection(snapshot: Snapshot) -> Selection | None:
    """Trace every returned lane to the same scan through exact column copies.

    The physical form needs one intermediate per source task and a
    serial gather. This check is called after ordinary graph validation.
    """
    if snapshot.plan.subplans or snapshot.semantic_mode:
        return None
    nodes = snapshot.plan.node_map()
    group, fields = _copies(nodes[snapshot.plan.root], snapshot.plan.output, nodes)
    graph = snapshot.stage_graph
    if graph is not None:
        if not _global_some(group, "final") or len(graph.edges) != 1 or len(graph.stages) != 2:
            return None
        edge, = graph.edges
        if (edge.kind != "union_all" or edge.parallel or edge.consumer != graph.root_stage
                or graph.stage_map()[edge.consumer].inputs != (group.input,)):
            return None
        aliases = {t.output: t.input for t in group.aggregates}
        fields = tuple(aliases[k] for k in fields)
        group = nodes[group.input]
    if not _global_some(group, "intermediate" if graph else "undefined"):
        return None
    aliases = {t.output: t.input for t in group.aggregates}
    scan, fields = _copies(nodes[group.input], tuple(aliases[k] for k in fields), nodes)
    if not isinstance(scan, Scan) or scan.pushed_limit is not None or scan.predicate is not None:
        return None
    columns = {c.output: c.source for c in scan.columns}
    table = snapshot.table_map()[scan.table]
    if table.derived_from is not None:
        return None
    return Selection(table, tuple(columns[k] for k in fields))


def equivalent(before, after, bound):
    """At most two rows give exactly the same choices for every routing.

    They either meet in a partial (both orders available there), or
    they meet as singletons at the gather (both orders available there).
    Three rows can interleave differently across two source tasks.
    """
    if before.stage_graph is not None or after.stage_graph is None:
        return False
    result = selection(after)
    return result is not None and not result.needs_schedule(bound) and result == selection(before)
