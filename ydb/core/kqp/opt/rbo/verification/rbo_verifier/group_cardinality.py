"""Contributor bounds for the observable groups of a self-join."""

import math
import struct

from .ir import Filter, Join, Limit, Project, Scan, Sort, _conjuncts, _plan_descendants
from .types import DOUBLE, INTEGER_TYPES, integer_bounds


def _integer_constant(expr):
    if expr.kind == "literal" and expr.result_type in INTEGER_TYPES:
        return expr.value
    if (expr.kind in {"add", "sub"} and expr.result_type in INTEGER_TYPES
            and all(a.kind == "literal" and a.result_type in INTEGER_TYPES for a in expr.args)):
        a, b = (arg.value for arg in expr.args)
        value = a + b if expr.kind == "add" else a - b
        low, high = integer_bounds(expr.result_type)
        if low <= value < high:
            return value
    return None


def _float_constant(expr):
    if expr.kind == "literal" and expr.result_type == DOUBLE:
        value, = struct.unpack(">d", expr.value.to_bytes(8, "big"))
        return value if math.isfinite(value) else None
    if expr.kind == "cast_double" and expr.args[0].kind == "literal" and expr.args[0].result_type in INTEGER_TYPES:
        return float(expr.args[0].value)
    return None


def _singleton_upper(expr, columns):
    # -inf represents only NULL or NaN. Literal infinities get no bound.
    # A one-input integer Welford state finishes with sqrt(+0 / +0).
    if expr.kind == "column":
        return columns.get(expr.column)
    if expr.result_type != DOUBLE:
        return None
    if expr.kind == "null" or (expr.kind == "div" and _singleton_upper(expr.args[0], columns) == -math.inf):
        return -math.inf
    if expr.kind == "if":
        yes, no = (_singleton_upper(branch, columns) for branch in expr.args[1:])
        if yes is not None and no is not None:
            return max(yes, no)
    return _float_constant(expr)


def _row_local(node):
    if not isinstance(node, Project):
        return isinstance(node, Filter)
    return not node.logical_window and all(
        not (col.error_on_null or col.require_total or col.require_at_most_one is not None
             or col.expression.kind == "checked_concat") for col in node.columns
    )


def companion_group_rows(plan, nodes, group, schemas):
    """Minimum rows in a distinct companion and grouping fields shared by both arms.

    Both arms must read the same deterministic grouped bag. If a group is
    larger than the total input bound minus this reserve, the other groups
    cannot supply a partner, whatever value that large group's aggregate takes.
    """
    if schemas is None or plan.subplans or group.distinct_all or not group.keys:
        return None
    node = nodes[plan.root]
    trunk = []
    while _row_local(node) or isinstance(node, Sort) or (isinstance(node, Limit) and not node.ensure_at_most_one):
        if isinstance(node, (Sort, Limit)):
            # Rows discarded after selection could already have influenced a
            # top/limit. Only predicates below this boundary restrict its input.
            trunk.clear()
        else:
            trunk.append(node)
        node = nodes[node.input]
    if not isinstance(node, Join) or node.kind not in {"inner", "cross"}:
        return None
    join = node
    if schemas[join.left].keys() & schemas[join.right].keys():
        return None
    paths = []
    for arm in (join.left, join.right):
        node = nodes[arm]
        path = []
        while _row_local(node):
            path.append(node)
            node = nodes[node.input]
        if node.id != group.id:
            return None
        paths.append(path)
    for name in _plan_descendants(nodes, group.input):
        node = nodes[name]
        if not (_row_local(node) or (isinstance(node, Scan) and node.pushed_limit is None)
                or (isinstance(node, Join) and node.kind in {"inner", "cross"})):
            return None

    fixed = [{}, {}]
    rejects_singleton = [False, False]
    shared_keys = set()

    def match_columns(left, right, fields):
        a, b = fields.get(left), fields.get(right)
        if a is not None and b is not None and a[0] != b[0] and a[1] == b[1]:
            shared_keys.add(a[1])

    def constrain(predicate, fields, singleton_columns):
        for term in _conjuncts(predicate):
            if term.kind == "eq" and all(arg.kind == "column" for arg in term.args):
                match_columns(term.args[0].column, term.args[1].column, fields)
            if term.kind == "eq" and not term.null_safe:
                for field, literal in (term.args, term.args[::-1]):
                    if field.kind == "column" and field.column in fields:
                        constant = _integer_constant(literal)
                        if constant is not None:
                            arm, key = fields[field.column]
                            fixed[arm][key] = constant
            if term.kind == "gt" and not term.null_safe:
                left, right = term.args
                threshold = _float_constant(right)
                if threshold is not None:
                    for side, columns in singleton_columns.items():
                        upper = _singleton_upper(left, columns)
                        if upper is not None and upper <= threshold:
                            rejects_singleton[side] = True

    def trace(path, fields, singleton_columns):
        for node in reversed(path):
            if isinstance(node, Project):
                fields = {c.output: fields[c.expression.column] for c in node.columns
                          if c.expression.kind == "column" and c.expression.column in fields}
                singleton_columns = {
                    side: {c.output: value for c in node.columns
                           if (value := _singleton_upper(c.expression, columns)) is not None}
                    for side, columns in singleton_columns.items()
                }
            elif isinstance(node, Filter):
                constrain(node.predicate, fields, singleton_columns)
        return fields, singleton_columns

    joined = {}
    singleton_columns = {}
    for side, path in enumerate(paths):
        fields = {k: (side, k) for k in group.keys if schemas[group.id][k].type in INTEGER_TYPES}
        uppers = {t.output: -math.inf for t in group.aggregates if t.function == "stddev_samp" and t.state
                  and t.state.kind == "binary64_variance_v1" and t.state.source_type in INTEGER_TYPES}
        aliases, columns = trace(path, fields, {side: uppers})
        joined.update(aliases)
        singleton_columns.update(columns)
    # Check each singleton hypothesis with the opposite arm unconstrained.
    for key in join.keys:
        match_columns(key.left, key.right, joined)
    constrain(join.predicate, joined, singleton_columns)
    trace(trunk, joined, singleton_columns)
    if not any(fixed[0][k] != fixed[1][k] for k in fixed[0].keys() & fixed[1].keys()):
        return None
    shared_keys.update(k for k in fixed[0].keys() & fixed[1].keys() if fixed[0][k] == fixed[1][k])
    return (2 if all(rejects_singleton) else 1), frozenset(shared_keys)
