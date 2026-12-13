"""Reduce a pair of bag observations to zero or one row of one base table.

The body is an independent map/filter on each occurrence. A common outer
DISTINCT on exactly the visible tuple, followed by a common unordered TAKE,
preserves equality of the complete bags. On a singleton both are identities,
so every distinguishing singleton is still an actual counterexample.
"""
from dataclasses import dataclass

from .ir import Aggregate, Filter, Limit, Project, Scan, Snapshot, _total_probe_expression
from .output_contract import without_optional_lift


@dataclass(frozen=True, slots=True)
class BagShape:
    table: str
    distinct: bool
    limit: int | None


def bag_shape(snapshot: Snapshot, *, plain_only=False) -> BagShape | None:
    """Track visible aliases backwards until the first row-local computation.

    The observation shortcut accepts only a plain scan, map and filter.
    The SMT reduction also supports pure calls, DISTINCT and TAKE.
    """
    if snapshot.stage_graph is not None or snapshot.plan.subplans:
        return None
    nodes = snapshot.plan.node_map()
    node = nodes[snapshot.plan.root]
    visible = set(snapshot.plan.output)
    distinct = False
    limit = None
    extended = not plain_only and snapshot.semantic_mode is None

    def total(expr):
        return _total_probe_expression(expr, native_udfs=extended)

    while not isinstance(node, Scan):
        if isinstance(node, Project):
            if node.logical_window or any(c.error_on_null or c.require_total or c.require_at_most_one is not None
                                          or not total(c.expression) for c in node.columns):
                return None
            if visible is not None:
                fields = [without_optional_lift(c.expression) for c in node.columns if c.output in visible]
                visible = {v.column for v in fields} if all(v.kind == "column" for v in fields) else None
        elif isinstance(node, Filter):
            if not total(node.predicate):
                return None
            # A filter above TAKE can discard a chosen row. Matching the
            # filtered singleton outputs would then conceal a difference.
            visible = None
        elif isinstance(node, Limit):
            if (not extended or visible is None or distinct or limit is not None
                    or node.phase != "undefined" or node.ensure_at_most_one or node.offset is not None
                    or node.count.kind != "literal" or node.count.result_type != "Uint64" or node.count.value <= 0):
                return None
            limit = node.count.value
        elif isinstance(node, Aggregate):
            if not extended or visible is None or distinct or node.phase != "undefined" or not node.keys:
                return None
            if node.distinct_all:
                # Validation guarantees plain distinct aliases of grouping keys.
                visible = {t.input for t in node.aggregates if t.output in visible}
            elif node.aggregates:
                return None
            # Hidden grouping fields can produce multiple copies of one
            # visible tuple. A single row cannot expose this difference.
            if visible != set(node.keys):
                return None
            distinct = True
            visible = None
        else:
            return None
        node = nodes[node.input]

    if (node.pushed_limit is not None or snapshot.table_map()[node.table].derived_from
            or node.predicate is not None and not total(node.predicate)):
        return None
    return BagShape(node.table, distinct, limit)


def _visible_call(snapshot):
    """Trace one result to a pure call on a stored column and literal arguments."""
    plan = snapshot.plan
    if len(plan.output) != 1:
        return None
    name, = plan.output
    nodes = plan.node_map()
    node = nodes[plan.root]
    call = None
    while not isinstance(node, Scan):
        if isinstance(node, Project):
            expr = next(c.expression for c in node.columns if c.output == name)
            if expr.kind == "opaque" and call is None and expr.args:
                call = expr
                expr = call.args[0]
            if expr.kind != "column":
                return None
            name = expr.column
        elif isinstance(node, Aggregate) and node.distinct_all:
            name = next(t.input for t in node.aggregates if t.output == name)
        elif not isinstance(node, (Aggregate, Limit)):
            return None
        node = nodes[node.input]
    # A storage projection may retain a literal TRUE for the original
    # read, including hidden predicate columns. It accepts every row.
    predicate = node.predicate
    if call is None or (predicate is not None and not (predicate.kind == "literal" and predicate.value is True)):
        return None
    if any(v.kind != "literal" or type(v.value) not in (str, bool, int) for v in call.args[1:]):
        return None
    column = next(c.source for c in node.columns if c.output == name)
    return column, call


def function_condition(before: Snapshot, after: Snapshot) -> dict | None:
    """Explain a one-row mismatch without treating the solver's UF model as data."""
    shape = bag_shape(before)
    if shape is None or shape != bag_shape(after):
        return None
    left, right = _visible_call(before), _visible_call(after)
    if left is None or right is None or left[0] != right[0]:
        return None
    a, b = left[1], right[1]
    if (a.fingerprint == b.fingerprint or a.args[1:] != b.args[1:]
            or a.result_type != b.result_type or a.nullable != b.nullable):
        return None
    # With no filters, every legal row can appear alone. The common
    # suffix then emits exactly the one result, including a NULL result.
    return {
        "kind": "same_function_result_per_row", "comparison": "null_safe_equality",
        "table": shape.table, "column": left[0],
        "before": a.fingerprint, "after": b.fingerprint,
        "literal_arguments": [{"type": v.result_type, "value": v.value} for v in a.args[1:]],
    }
