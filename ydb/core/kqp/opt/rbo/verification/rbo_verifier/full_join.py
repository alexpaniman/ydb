"""Recognize a FULL JOIN implemented by reattaching a bag of matching pairs.

Let M contain exactly the pairs of A and B that satisfy the join predicate.
In (A LEFT JOIN M ON A.id = M.a) FULL JOIN B ON M.b = B.id, each pair
reattaches exactly once if both ids are complete, non-NULL unique keys.
A missing left match carries a NULL M.b and cannot reattach to B. Each
unmatched B appears once as well. This says nothing about the extra columns
of M, so the restored plan must remain valid without them.
"""

from dataclasses import replace

from .analysis import ValidatedPlan
from .ir import Expr, Filter, Join, Project, Scan, SnapshotError, _total_probe_expression
from .subquery_rules import bag_consumer
from .types import INTEGER_TYPES


_TRUE = Expr("literal", result_type="Bool", nullable=False, value=True)


def _identity_link(scan, copy, links, catalog):
    """Match the same physical columns on both sides of a strict lookup."""
    if (scan.table != copy.table or scan.storage != copy.storage
            or any(s.predicate or s.pushed_limit is not None for s in (scan, copy))):
        return None
    table = catalog[scan.table]
    originals = {c.output: c.source for c in scan.columns}
    sources = {c.output: c.source for c in copy.columns}
    columns = table.column_map()
    key = set()
    for original, duplicate in links:
        field = originals.get(original)
        if field is None or sources.get(duplicate) != field:
            return None
        if columns[field].nullable or columns[field].type not in INTEGER_TYPES:
            return None
        key.add(field)
    if not any(k.columns and set(k.columns) <= key for k in table.unique_keys):
        return None
    aliases = {source: name for name, source in originals.items()}
    if not set(sources.values()) <= aliases.keys():
        return None
    return {name: aliases[source] for name, source in sources.items()}


def _rename(expr, aliases):
    if expr.kind == "column":
        return replace(expr, column=aliases[expr.column])
    return replace(expr, args=tuple(_rename(a, aliases) for a in expr.args)) if expr.args else expr


def _matching_scan(node, nodes, conditions):
    while isinstance(node, Filter):
        if not _total_probe_expression(node.predicate):
            return None
        conditions.append(node.predicate)
        node = nodes[node.input]
    return node if isinstance(node, Scan) else None


def restore_full_join(validated):
    """Return a validated bag with the pair lookup replaced by one FULL JOIN."""
    snapshot = validated.snapshot
    plan = snapshot.plan
    if (snapshot.stage_graph or snapshot.semantic_mode or plan.subplans
            or not any(isinstance(n, Join) and n.kind == "full" for n in plan.nodes)):
        return None
    nodes = plan.node_map()
    suffix = []
    full = nodes[plan.root]
    while isinstance(full, (Filter, Project)):
        if not bag_consumer(full):
            return None
        suffix.append(full)
        full = nodes[full.input]
    if not isinstance(full, Join) or full.kind != "full" or full.predicate != _TRUE:
        return None
    left, b = nodes[full.left], nodes[full.right]
    if not isinstance(left, Join) or left.kind != "left" or left.predicate != _TRUE:
        return None
    a, pairs = nodes[left.left], nodes[left.right]
    if (not isinstance(pairs, Join) or pairs.kind != "inner" or not _total_probe_expression(pairs.predicate)
            or not isinstance(a, Scan) or not isinstance(b, Scan)
            or any(k.equal_nulls for k in (*left.keys, *full.keys))):
        return None
    conditions = [] if pairs.predicate == _TRUE else [pairs.predicate]
    first = _matching_scan(nodes[pairs.left], nodes, conditions)
    second = _matching_scan(nodes[pairs.right], nodes, conditions)
    if first is None or second is None:
        return None
    catalog = snapshot.table_map()
    lhs = _identity_link(a, first, ((k.left, k.right) for k in left.keys), catalog)
    rhs = _identity_link(b, second, ((k.right, k.left) for k in full.keys), catalog)
    if lhs is None or rhs is None:
        return None

    # Only the predicate that generated M decides which rows are paired.
    # Pull its total filters into ON, including those applied before pairing.
    aliases = lhs | rhs
    keys = tuple(replace(k, left=lhs[k.left], right=rhs[k.right]) for k in pairs.keys)
    terms = tuple(_rename(p, aliases) for p in conditions)
    predicate = _TRUE
    if terms:
        predicate = terms[0] if len(terms) == 1 else Expr("and", terms)
    joined = replace(full, left=a.id, keys=keys, predicate=predicate)
    restored = replace(plan, nodes=(a, b, joined, *reversed(suffix)))
    try:
        # A filter, projection or output that reads a field of M must fail
        # validation once those fields disappear.
        return ValidatedPlan(replace(snapshot, plan=restored))
    except SnapshotError:
        return None
