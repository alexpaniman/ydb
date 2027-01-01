"""Local reasons why a logical Join never needs a NULL/NULL match.

These facts apply to one pair of original ports. They do not rewrite
input nullability, change physical keys or certify a whole comparison.
"""

from __future__ import annotations

from typing import TYPE_CHECKING

from .effects import total_paired_input
from .ir import Aggregate, Expr, Filter, Join, JoinKey, Limit, Project, Scan, Sort
from .join import Payload, shape
from .operations import ARITHMETIC
from .predicate_facts import equality_components, required_by_filter
from .types import INTEGER_TYPES, REFLEXIVE_TYPES

if TYPE_CHECKING:
    from .analysis import AnalyzedPlan


_TRUE = Expr("literal", result_type="Bool", nullable=False, value=True)
_MATCHED = {"inner", "left_semi", "right_semi"}


def _same_lookup(context: AnalyzedPlan, root: Join, column: str) -> str | None:
    """Two scan occurrences tied on a full unique key denote one stored row.

    Every result of an inner or semi join needs a match from both ports.
    Pick one witness for each semi join. Use only strict equalities on
    identical reflexive types to link stored columns. Stop on a repeated
    producer so that two uses never share a row variable by accident.
    """
    seen, present, links = set(), {}, []

    def visit(name):
        if name in seen:
            return {}
        seen.add(name)
        node = context.nodes[name]
        if isinstance(node, Scan):
            return {c.output: (name, c.source) for c in node.columns}
        if not isinstance(node, Join) or node.kind not in _MATCHED:
            return {}
        left, right = visit(node.left), visit(node.right)
        for key in node.keys:
            if not key.sql_equality:
                continue
            a, b = left.get(key.left), right.get(key.right)
            for value in (a, b):
                if value is not None:
                    present[value] = name
            if a and b:
                lhs = context.schemas[node.left][key.left]
                rhs = context.schemas[node.right][key.right]
                if lhs.type == rhs.type and lhs.type in REFLEXIVE_TYPES:
                    links.append((a, b))
        if node.kind == "inner":
            return left | right
        return left if node.kind == "left_semi" else right

    origin = visit(root.id).get(column)
    if not origin or not links:
        return None
    scan, field = origin
    table = context.snapshot.table_map()[context.nodes[scan].table]
    leaders, _ = equality_components(links)
    for (peer, stored), test in present.items():
        if peer == scan or field != stored or context.nodes[peer].table != table.name:
            continue
        # A nullable UNIQUE constraint suffices. Every link witnesses
        # a non-NULL equality, including every component of the key.
        for key in table.unique_keys:
            if key.columns and all((scan, k) in leaders and leaders[scan, k] == leaders.get((peer, k))
                                   for k in key.columns):
                return f"strict join {test} on {peer}.{field}, same row as {scan} by {key.columns}"
    return None


def _input_presence(context: AnalyzedPlan, source: str, column: str) -> str | None:
    """Find an earlier check of this exact value on every contributing row."""
    in_match = False
    while True:
        node = context.nodes[source]
        if source in context.subplans_by_consumer:
            return None
        if isinstance(node, Filter):
            if column in required_by_filter(node.predicate):
                return f"filter {source}.{column}"
        elif isinstance(node, Project):
            field = next((p for p in node.columns if p.output == column), None)
            if (field is None or field.expression.kind != "column" or field.error_on_null
                    or field.require_total or field.require_at_most_one is not None):
                return None
            column = field.expression.column
        elif isinstance(node, Aggregate):
            # A nonempty grouping key comes from an actual contributor.
            keys = node.copied_keys((column,))
            if node.phase != "undefined" or len(keys) != 1:
                return None
            column, = keys
        elif isinstance(node, Join):
            # Resolve the original port before inspecting any key. One-sided
            # joins can have overlapping names and outer joins add new NULLs.
            for index, port in enumerate((node.left, node.right)):
                if shape(node.kind).payloads[index] is not Payload.PRESENT or column not in context.schemas[port]:
                    continue
                if node.kind in _MATCHED:
                    for key in node.keys:
                        if key.sql_equality and column == (key.left, key.right)[index]:
                            return f"strict join {source}.{column}"
                    if not in_match and (lookup := _same_lookup(context, node, column)):
                        return lookup
                in_match = node.kind in _MATCHED
                source = port
                break
            else:
                return None
            continue
        elif not isinstance(node, (Sort, Limit)):
            return None
        in_match = False
        source = node.input


def required_operand(context: AnalyzedPlan, node: Join, key: JoinKey) -> str | None:
    """Prefer a direct schema fact to a derivation through earlier operators."""
    inputs = (("left", node.left, key.left), ("right", node.right, key.right))
    for side, source, field in inputs:
        if not context.schemas[source][field].nullable:
            return f"{side}.{field}"
    for side, source, field in inputs:
        if reason := _input_presence(context, source, field):
            return f"{side}.{field} via {reason}"
    return None


def _null_on_pair(context: AnalyzedPlan, node: Join, key: JoinKey, field: str) -> bool:
    if field in (key.left, key.right):
        return True
    # A sibling expression of a direct copy sees exactly the same input
    # occurrence. Integer arithmetic propagates NULL from either operand.
    for port, name in ((node.left, key.left), (node.right, key.right)):
        producer = context.nodes[port]
        if isinstance(producer, Project) and field in context.schemas[port]:
            exprs = {p.output: p.expression for p in producer.columns}
            alias, test = exprs[name], exprs[field]
            return (alias.kind == "column" and test.kind in ARITHMETIC and test.result_type in INTEGER_TYPES
                    and alias in test.args)
    return False


def rejecting_parent(context: AnalyzedPlan, node: Join, key: JoinKey) -> str | None:
    """A private inner pair with two NULLs cannot pass its only strict reader.

    Both joins have total, constant residuals. Every extra pair would be
    discarded immediately, before any computation can inspect it. The
    caller still compares traversal of the two original graphs.
    """
    readers = context.parents[node.id]
    plan = context.snapshot.plan
    if (node.kind != "inner" or node.predicate != _TRUE or len(readers) != 1
            or node.id == plan.root or plan.subplans or context.lateral_closed_inputs):
        return None
    parent = context.nodes[next(iter(readers))]
    if (not isinstance(parent, Join) or parent.kind != "inner" or parent.predicate != _TRUE
            or parent.left == parent.right):
        return None
    # An additional child pair can cause the other input to be read.
    # Require the entire two-join input to be closed and total.
    if not total_paired_input(parent.id, context.nodes, context.subplans_by_consumer):
        return None
    for i, other in enumerate(parent.keys):
        field = other.left if parent.left == node.id else other.right
        if not other.sql_equality or not _null_on_pair(context, node, key, field):
            continue
        a = context.schemas[parent.left][other.left]
        b = context.schemas[parent.right][other.right]
        if a.type == b.type and a.type in REFLEXIVE_TYPES:
            return f"{parent.id}[{i}] on {field}"
    return None
