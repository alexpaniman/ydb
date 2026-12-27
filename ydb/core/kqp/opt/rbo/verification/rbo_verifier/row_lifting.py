"""Reduce matching observations to zero or one row of one base table.

The body is an independent map/filter on each occurrence. A common outer
DISTINCT on exactly the visible tuple, followed by a common unordered TAKE,
preserves equality of the complete bags. A common visible sort and positive
prefix also preserve equality, including every choice of tie order.
On a singleton these suffixes are identities. A scan opening error is
independent of rows. A failed initialization on a nonempty read is the
disjunction of the same error on each singleton. The empty case is
checked separately by allowing the singleton's presence bit to be false.
"""
from dataclasses import dataclass

from .ir import Aggregate, Filter, Limit, Project, Scan, Snapshot, Sort, _total_probe_expression
from .methods import Method
from .output_contract import without_optional_lift


def _pure_project(node, total):
    return not node.logical_window and all(
        not c.error_on_null and not c.require_total and c.require_at_most_one is None and total(c.expression)
        for c in node.columns)


def _base_scan(snapshot, node, total):
    return (node.pushed_limit is None and not snapshot.table_map()[node.table].derived_from
            and (node.predicate is None or total(node.predicate)))


@dataclass(frozen=True, slots=True)
class BagShape:
    method = Method.SINGLE_ROW_BAG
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
            if not _pure_project(node, total):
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

    return BagShape(node.table, distinct, limit) if _base_scan(snapshot, node, total) else None


@dataclass(frozen=True, slots=True)
class OrderedShape:
    method = Method.SINGLE_ROW_ORDERED
    table: str
    order: tuple[tuple[int, bool, bool, str | None], ...]
    limit: int | None


def ordered_shape(snapshot: Snapshot) -> OrderedShape | None:
    """Trace the full comparator to positions in the observed tuple.

    A total map may move across a sort or prefix when the ordering fields
    are still visible. A filter may not move across a prefix. Reject every
    filter in the suffix and every cap below the sort.
    """
    if snapshot.stage_graph is not None or snapshot.plan.subplans:
        return None
    nodes = snapshot.plan.node_map()
    node = nodes[snapshot.plan.root]
    visible = list(snapshot.plan.output)
    limit = order = None

    def total(expr):
        return _total_probe_expression(expr, native_udfs=True)

    while not isinstance(node, Scan):
        count = None
        if isinstance(node, Project):
            if not _pure_project(node, total):
                return None
            if order is None:
                # Only a direct copy witnesses a visible sort key. Other
                # results may be computed from the selected input row.
                copies = {c.output: c.expression.column for c in node.columns if c.expression.kind == "column"}
                visible = [copies.get(name) for name in visible]
        elif isinstance(node, Limit):
            if order is not None or node.phase != "undefined" or node.ensure_at_most_one or node.offset is not None:
                return None
            count = node.count
        elif isinstance(node, Sort):
            if (order is not None or node.phase != "undefined" or not node.order
                    or any(key.column not in visible for key in node.order)):
                return None
            order = tuple((visible.index(k.column), k.ascending, k.nulls_first, k.comparison) for k in node.order)
            count = node.limit
        elif not (isinstance(node, Filter) and order is not None and total(node.predicate)):
            return None
        if count is not None:
            if count.kind != "literal" or count.result_type != "Uint64" or count.value <= 0:
                return None
            limit = count.value if limit is None else min(limit, count.value)
        node = nodes[node.input]
    if order is None or not _base_scan(snapshot, node, total):
        return None
    return OrderedShape(node.table, order, limit)


def single_row_shape(snapshot: Snapshot, *, allow_bag=True) -> BagShape | OrderedShape | None:
    if allow_bag and (shape := bag_shape(snapshot)) is not None:
        return shape
    return ordered_shape(snapshot)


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
