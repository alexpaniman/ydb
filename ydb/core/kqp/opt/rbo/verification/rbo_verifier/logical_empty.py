"""An empty logical result needs both a row argument and a totality check."""

from . import join
from .ir import Aggregate, Filter, Join, Limit, MarkJoin, Project, Snapshot, Sort, UnionAll, _conjuncts
from .logical_algebra import result_signature
from .logical_terms import OutsideAlgebra
from .types import BOOL, INTEGER_TYPES, STRING_TYPES


def _excludes_all_arms(where: Filter, nodes) -> bool:
    """A required tag must match the literal at a UNION ALL input port."""
    union = nodes[where.input]
    if not isinstance(union, UnionAll):
        return False
    for term in _conjuncts(where.predicate):
        if term.kind != "eq" or term.null_safe:
            continue
        column, literal = term.args
        if column.kind == "literal":
            column, literal = literal, column
        if (column.kind != "column" or column.column not in union.output or literal.kind != "literal"
                or literal.result_type not in INTEGER_TYPES | STRING_TYPES | {BOOL}):
            continue
        position = union.output.index(column.column)
        for arm in union.inputs:
            source = nodes[arm.node]
            if not isinstance(source, Project):
                break
            name = arm.columns[position]
            tag = next((p.expression for p in source.columns if p.output == name), None)
            if (tag is None or tag.kind != "literal" or tag.result_type != literal.result_type
                    or tag.value == literal.value):
                break
        else:
            return True
    return False


def _empty_on_success(snapshot: Snapshot) -> bool:
    """Every result row needs a row from each visited input occurrence."""
    if snapshot.stage_graph is not None or snapshot.semantic_mode is not None or snapshot.has_scan_error:
        return False
    nodes = snapshot.plan.node_map()
    pending, seen = [snapshot.plan.root], set()
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        node = nodes[name]
        if isinstance(node, Join):
            # A padded output can exist without any row on the opposite side.
            layout = join.shape(node.kind)
            if layout.right is not join.Retain.UNMATCHED:
                pending.append(node.left)
            if layout.left is not join.Retain.UNMATCHED:
                pending.append(node.right)
        elif isinstance(node, MarkJoin):
            pending.append(node.left)
        elif isinstance(node, Aggregate):
            # A global aggregate can emit one row even on empty input.
            if node.keys and node.phase == "undefined":
                pending.append(node.input)
        elif isinstance(node, (Project, Filter, Sort, Limit)):
            if isinstance(node, Filter):
                test = node.predicate
                if (test.kind == "literal" and test.value is False) or _excludes_all_arms(node, nodes):
                    return True
            if isinstance(node, (Limit, Sort)):
                count = node.count if isinstance(node, Limit) else node.limit
                if count is not None and count.kind == "literal" and count.value == 0:
                    return True
            pending.append(node.input)
    return False


def total_empty_results(roots, bound):
    """Prove that the only observable result on both sides is empty.

    Check the original roots. A scalar cardinality error, a checked
    conversion or an overflowing aggregate can precede a zero Take.
    """
    if not all(_empty_on_success(v.snapshot) for v in roots):
        return False
    for root in roots:
        identifiers = {}

        def intern(key):
            return identifiers.setdefault(key, len(identifiers))

        try:
            result = result_signature(root.snapshot, intern, before_evaluation=True,
                                      row_bound=bound, schemas=root.schemas)
        except OutsideAlgebra:
            return False
        if result.scalar_errors:
            return False
    return True
