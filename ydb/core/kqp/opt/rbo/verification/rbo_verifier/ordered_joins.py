"""Compare private inner joins as filtered products in the original port order.

This is a proof representation only. The row evaluator may reorder a
product while factoring a filter, so check the traversal of each original
tree before comparing the two representations.
"""

from dataclasses import replace

from .analysis import AnalysisError, ValidatedPlan, analyze_validated
from .ir import (
    Aggregate, Expr, Filter, Join, Project, Scan, SnapshotError, UnionAll, _conjuncts,
    plan_node_inputs,
)
from .keys import aggregate_unique_key, projected_key, scan_unique_key
from .projection_congruence import projected_observation
from .subquery_rules import fresh_names
from .types import INTEGER_TYPES, STRING_TYPES


_TRUE = Expr("literal", result_type="Bool", nullable=False, value=True)


class _OutsideProduct(Exception):
    pass


def _seed_key(node, nodes, tables):
    """A surviving prefix key must include the complete first input key."""
    if isinstance(node, Project):
        return projected_key(_seed_key(nodes[node.input], nodes, tables), node)
    if isinstance(node, Scan):
        return scan_unique_key(node, tables[node.table])
    if isinstance(node, UnionAll):
        return None
    if isinstance(node, Aggregate):
        return aggregate_unique_key(node)
    raise _OutsideProduct


def _singleton(node, nodes):
    while isinstance(node, Project):
        node = nodes[node.input]
    return isinstance(node, Aggregate) and not node.keys and not node.distinct_all and bool(node.aggregates)


def _left_major(seed, joins, nodes, tables):
    """Exclude both ways that a right occurrence can become the outer loop."""
    key = _seed_key(seed, nodes, tables)
    for i, (join, right) in enumerate(joins):
        if join.kind == "cross":
            # The delayed filter can swap its first two factors when
            # the first is a unique scan. A singleton cannot reorder it.
            if i == 0 and isinstance(seed, Scan) and tables[seed.table].unique_keys and not _singleton(right, nodes):
                return False
            # Later promotions only move a lookup with at most one hit
            # for the prefix already fixed. Keep its key unambiguous.
            if isinstance(right, Scan) and len(tables[right.table].unique_keys) > 1:
                return False
        elif key and key <= {k.left for k in join.keys}:
            # Compaction can use the left key to probe from the right.
            # A private scan with a covered right key takes precedence.
            rhs = scan_unique_key(right, tables[right.table]) if isinstance(right, Scan) else None
            if not rhs or not rhs <= {k.right for k in join.keys}:
                return False
    return True


def _collect_product(context, root, tables, fresh, result):
    nodes, schemas = context.nodes, context.schemas
    tests = []

    def unfiltered(node):
        while isinstance(node, Filter):
            tests.extend(_conjuncts(node.predicate))
            node = nodes[node.input]
        return node

    seed = unfiltered(root)
    if not isinstance(seed, Join):
        while isinstance(root, Filter):
            result[root.id] = root
            root = nodes[root.input]
        return
    joins = []
    while isinstance(seed, Join):
        right = unfiltered(nodes[seed.right])
        if seed.kind not in {"inner", "cross"} or isinstance(right, Join):
            raise _OutsideProduct
        for key in seed.keys:
            kind = schemas[seed.left][key.left].type
            if (key.equal_nulls or kind not in INTEGER_TYPES | STRING_TYPES
                    or kind != schemas[seed.right][key.right].type):
                raise _OutsideProduct
            tests.append(Expr("eq", (Expr("column", column=key.left), Expr("column", column=key.right))))
        tests.extend(_conjuncts(seed.predicate))
        joins.append((seed, right))
        seed = unfiltered(nodes[seed.left])

    joins.reverse()
    if not _left_major(seed, joins, nodes, tables):
        raise _OutsideProduct
    # Keep every occurrence and input port. Only the location of pure
    # predicates changes. The conjunction is true exactly on survivors.
    left = seed.id
    for _, right in joins:
        cross = Join(fresh("product"), left, right.id, "cross", (), _TRUE)
        result[cross.id] = cross
        left = cross.id
    terms = tuple(t for t in tests if t != _TRUE) or (_TRUE,)
    predicate = terms[0] if len(terms) == 1 else Expr("and", terms)
    result[root.id] = Filter(root.id, left, predicate)


def _product_form(validated):
    snapshot = validated.snapshot
    if snapshot.stage_graph is not None or snapshot.semantic_mode is not None or snapshot.plan.subplans:
        raise _OutsideProduct
    context = analyze_validated(validated)
    tables = snapshot.table_map()
    fresh = fresh_names(validated)
    result = {}
    seen = set()
    for node in snapshot.plan.nodes:
        for source in plan_node_inputs(node):
            if source in seen:
                raise _OutsideProduct
            seen.add(source)
        if isinstance(node, (Join, Filter)):
            if not any(isinstance(context.nodes[p], (Join, Filter)) for p in context.parents[node.id]):
                _collect_product(context, node, tables, fresh, result)
            continue
        if isinstance(node, Project):
            if node.logical_window or any(c.require_total or c.error_on_null or c.require_at_most_one is not None
                                          for c in node.columns):
                raise _OutsideProduct
        elif isinstance(node, Aggregate):
            if node.phase != "undefined" or any(t.unwrap or t.function not in {"distinct", "count", "min", "sum"}
                                                for t in node.aggregates):
                raise _OutsideProduct
        elif isinstance(node, UnionAll):
            if node.ordered:
                raise _OutsideProduct
        elif not isinstance(node, Scan):
            raise _OutsideProduct
        result[node.id] = node
    return ValidatedPlan(replace(snapshot, plan=replace(snapshot.plan, nodes=tuple(result.values()))))


def matching_filtered_products(before, after):
    """Match complete typed graphs once both traversals are known to be left-major."""
    try:
        lhs, rhs = _product_form(before), _product_form(after)
    except (_OutsideProduct, SnapshotError, AnalysisError, RecursionError):
        return False
    return projected_observation(lhs, rhs, require_layout_change=False,
                                 preserve_traits=True, product_filters=True) is not None
