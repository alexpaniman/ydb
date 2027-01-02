"""An empty logical result needs both a row argument and a totality check."""

from collections import defaultdict

from . import join
from .bounds import table_rows
from .evidence import Step, step
from .group_cardinality import companion_groups, requires_multiple_rows, scan_source
from .ir import Aggregate, BINARY64_SEMANTIC_MODE, Filter, Join, Limit, MarkJoin, Project, Sort, UnionAll, _conjuncts
from .logical_algebra import input_cardinality_bound, result_signature
from .logical_terms import OutsideAlgebra
from .rank_cardinality import missing_rank_peer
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


def _integer_requirements(plan, nodes, where: Filter):
    """Each successful equality needs that value in the original stored column.

    Follow only direct copies, including grouping keys. Join padding
    cannot supply an integer. The two sides can have different integer
    widths since the comparison uses their mathematical values.
    """
    for term in _conjuncts(where.predicate):
        if term.kind != "eq" or term.null_safe:
            continue
        column, literal = term.args
        if column.kind == "literal":
            column, literal = literal, column
        if (column.kind != "column" or literal.kind != "literal" or literal.result_type not in INTEGER_TYPES
                or type(literal.value) is not int):
            continue
        field = plan.schemas[where.input].get(column.column)
        if field is None or field.type not in INTEGER_TYPES:
            continue
        if origin := scan_source(plan, nodes, where.input, column.column):
            yield origin, literal.value


def _missing_companion(plan, nodes, bound) -> Step | None:
    """Both groups have to fit in one slice of the same input bag."""
    pair = companion_groups(plan.snapshot.plan, nodes, plan.schemas)
    if pair is None:
        return None
    fixed = tuple(sorted(pair.shared_keys))
    maximum = input_cardinality_bound(plan.snapshot, pair.group.input, bound, plan.schemas, group_columns=fixed)
    left, right = pair.minimum_rows
    if maximum is not None and left + right > maximum:
        return step("insufficient_group_inputs", group=pair.group.id, shared_keys=fixed,
                    left_minimum=left, right_minimum=right, maximum_rows=maximum)
    return None


def _empty_on_success(plan, bound) -> Step | None:
    """Every result row needs a row from each visited input occurrence."""
    snapshot = plan.snapshot
    if snapshot.stage_graph is not None or snapshot.has_scan_error:
        return None
    nodes = snapshot.plan.node_map()
    binary64 = snapshot.semantic_mode == BINARY64_SEMANTIC_MODE
    if binary64 and (reason := _missing_companion(plan, nodes, bound)):
        return reason
    if not binary64 and snapshot.semantic_mode is not None:
        return None
    tables = snapshot.table_map()
    ranked = not binary64 and any(isinstance(n, Project) and n.logical_window for n in nodes.values())
    required = defaultdict(set)
    pending, seen = [snapshot.plan.root], set()
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        node = nodes[name]
        if isinstance(node, Join):
            if ranked and (reason := missing_rank_peer(plan, nodes, node, bound)):
                return reason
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
            pending.append(node.input)
            if binary64:
                # The two arms might reuse one group. Even then a
                # mandatory filter can require two rows in that group.
                group = nodes[node.input]
                if isinstance(node, Filter) and requires_multiple_rows(group, node.predicate):
                    maximum = input_cardinality_bound(snapshot, group.input, bound, plan.schemas,
                                                      group_columns=group.keys)
                    if maximum is not None and maximum < 2:
                        return step("singleton_group_rejected", group=group.id, filter=node.id, maximum_rows=maximum)
                continue
            if isinstance(node, Filter):
                test = node.predicate
                if test.kind == "literal" and test.value is False:
                    return step("always_false_filter", node=node.id)
                if _excludes_all_arms(node, nodes):
                    return step("absent_union_tag", node=node.id, union=node.input)
                for origin, value in _integer_requirements(plan, nodes, node):
                    table = tables[origin[0]]
                    if table.derived_from is None:
                        required[origin].add(value)
                        limit = table_rows(bound, table)
                        if len(required[origin]) > limit:
                            return step("insufficient_distinct_values", table=origin[0], column=origin[1],
                                        required_values=len(required[origin]), maximum_rows=limit)
            if isinstance(node, (Limit, Sort)):
                count = node.count if isinstance(node, Limit) else node.limit
                if count is not None and count.kind == "literal" and count.value == 0:
                    return step("zero_take", node=node.id)
    return None


def total_empty_results(roots, bound) -> Step | None:
    """Prove that the only observable result on both sides is empty.

    Check the original roots. A scalar cardinality error, a checked
    conversion or an overflowing aggregate can precede a zero Take.
    """
    reasons = []
    for root in roots:
        reason = _empty_on_success(root, bound)
        if reason is None:
            return None
        reasons.append(reason)
    checks = []
    for role, root, reason in zip(("before", "after"), roots, reasons, strict=True):
        identifiers = {}

        def intern(key):
            return identifiers.setdefault(key, len(identifiers))

        try:
            result = result_signature(root.snapshot, intern, before_evaluation=True,
                                      row_bound=bound, schemas=root.schemas)
        except OutsideAlgebra:
            return None
        if result.scalar_errors:
            return None
        checks.append(step("total_plan", (reason,), side=role, root=root.snapshot.plan.root))
    return step("total_empty_results", tuple(checks))
