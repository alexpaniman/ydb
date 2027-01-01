"""Identify full-scan Unwrap failures observable in returned fields or DISTINCT keys."""

from dataclasses import dataclass, replace

from .bounds import as_table_bounds
from .ir import Aggregate, Expr, Filter, Limit, Project, Scan, Snapshot, Sort, _total_probe_expression


def stored_unwraps(snapshot: Snapshot):
    """Trace direct checked operands across copies and row-selection operators.

    Stop at any join, aggregate, computed field or subquery binding.
    Presence of a stored value says nothing about a NULL added by padding.
    """
    nodes = snapshot.plan.node_map()
    catalog = snapshot.table_map()
    calls = {site for sub in snapshot.plan.subplans for site in sub.consumers}
    result = {}
    for project in snapshot.plan.nodes:
        if not isinstance(project, Project) or project.id in calls:
            continue
        for checked in project.columns:
            if not checked.require_total or not checked.error_on_null or checked.expression.kind != "column":
                continue
            field = checked.expression.column
            node = nodes[project.input]
            while isinstance(node, (Project, Filter, Sort, Limit)) and node.id not in calls:
                if isinstance(node, Project):
                    origin = next((c for c in node.columns if c.output == field), None)
                    if origin is None or origin.expression.kind != "column":
                        break
                    field = origin.expression.column
                node = nodes[node.input]
            if isinstance(node, Scan):
                source = next((c.source for c in node.columns if c.output == field), None)
                if source is not None:
                    table = catalog[node.table]
                    result[project.id, checked.output] = (table.derived_from or table.name, source)
    return result


def present_columns(snapshots, bound):
    """Propose a restriction. The caller must recheck the complete comparison."""
    columns = {field for snapshot in snapshots for field in stored_unwraps(snapshot).values()}
    limits = as_table_bounds(bound)
    if columns - limits.not_null_columns:
        return replace(limits, not_null_columns=limits.not_null_columns | columns)
    return None


@dataclass(frozen=True)
class CheckedKeys:
    project: str
    scan: str
    table: str
    columns: tuple[tuple[str, str], ...]  # (local field, stored column)

    @property
    def failures(self):
        # A present NULL in any one of these stored columns fails the query.
        return frozenset((self.table, source) for _, source in self.columns)

    def successful_inputs(self, snapshot: Snapshot) -> Snapshot | None:
        """On databases without a failure this new filter passes every row."""
        return checked_input(snapshot, self.project, self.scan, tuple(k for k, _ in self.columns))


def checked_input(snapshot: Snapshot, project: str, source: str, columns: tuple[str, ...]) -> Snapshot | None:
    """Insert a presence test immediately below the original Unwrap site."""
    assert snapshot.stage_graph is None
    name = project + ".present"
    if name in snapshot.plan.node_map():
        return None
    tests = tuple(Expr("exists", (Expr("column", column=k),)) for k in columns)
    present = Filter(name, source, tests[0] if len(tests) == 1 else Expr("and", tests))
    nodes = []
    for node in snapshot.plan.nodes:
        if node.id == project:
            nodes.append(present)
            node = replace(node, input=present.id)
        nodes.append(node)
    return replace(snapshot, plan=replace(snapshot.plan, nodes=tuple(nodes)))


def demanded_keys(snapshot: Snapshot, nodes) -> CheckedKeys | None:
    """Trace returned fields and DISTINCT keys to checked columns of a complete scan.

    Each returned occurrence needs the value. So does every occurrence
    forming a DISTINCT key, including a duplicate.
    Copies, unlimited sorts and the admitted routes drain their inputs.
    A filter, slice, hidden key or unrelated reduction ends the argument.
    """
    if snapshot.plan.subplans:
        return None
    graph = snapshot.stage_graph
    if graph is not None and (any(len(s.outputs) != 1 for s in graph.stages)
                              or any(e.kind not in {"map", "hash_shuffle", "union_all", "merge"} for e in graph.edges)):
        return None
    live = set(snapshot.plan.output)
    node = nodes[snapshot.plan.root]
    while True:
        if isinstance(node, Sort) and node.limit is None:
            pass
        elif isinstance(node, Aggregate) and node.distinct_all and node.keys:
            if any(t.function != "distinct" or t.input not in node.keys or t.unwrap or t.distinct or t.state
                   for t in node.aggregates):
                return None
            live = {t.input for t in node.aggregates if t.output in live}
        elif isinstance(node, Project) and not node.logical_window:
            if any(c.require_at_most_one is not None or not _total_probe_expression(c.expression)
                   for c in node.columns):
                return None
            checked = [c for c in node.columns if c.error_on_null]
            if checked:
                scan = nodes[node.input]
                if (not isinstance(scan, Scan) or scan.predicate is not None
                        or scan.pushed_limit is not None or any(
                            not c.require_total or c.output not in live or c.expression.kind != "column" for c in checked)):
                    return None
                sources = {c.output: c.source for c in scan.columns}
                columns = tuple((c.expression.column, sources[c.expression.column]) for c in checked)
                return CheckedKeys(node.id, scan.id, scan.table, columns)
            if any(c.expression.kind != "column" for c in node.columns):
                return None
            live = {c.expression.column for c in node.columns if c.output in live}
        else:
            return None
        node = nodes[node.input]


def common_success(before: Snapshot, after: Snapshot, folded: Snapshot):
    """Cover the error case on the actual endpoints before comparing successes."""
    if before.stage_graph is not None or folded.stage_graph is not None:
        return None
    left = demanded_keys(before, before.plan.node_map())
    if left is None:
        return None
    physical = demanded_keys(after, after.plan.node_map())
    right = demanded_keys(folded, folded.plan.node_map())
    if physical is None or right is None or not left.failures == physical.failures == right.failures:
        return None
    a, b = left.successful_inputs(before), right.successful_inputs(folded)
    return (a, b) if a is not None and b is not None else None
