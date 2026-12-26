"""Match the live input stream of a logical reduction across private lookups.

The reference join emits matches in left-major order, then unmatched left
rows. Permuting the right input cannot change this stream for a semi/anti
join, a mark join or a left join with at most one match. This does not hold for a
general join or for physical routing.
"""

from dataclasses import replace

from .analysis import AnalysisError, ValidatedPlan, analyze_validated
from .ir import (
    Aggregate, Expr, Filter, Join, MarkJoin, Project, Scan, SnapshotError, _closed_probe_input, _plan_descendants, _total_probe_expression,
)
from .keys import aggregate_unique_key, projected_key
from .logical_congruence import proven_observation
from .logical_reductions import scheduled_trait
from .projection_congruence import same_enclosure
from .row_lifting import _pure_project
from .subquery_congruence import distinct_lateral_form
from .subquery_rules import is_key_only_group
from .types import INTEGER_TYPES


_LOOKUPS = {"left_semi", "left_anti", "left"}


def _reduction_input(snapshot):
    """Find a single complete reduction above a candidate lookup tree."""
    plan = snapshot.plan
    if snapshot.stage_graph is not None or plan.subplans:
        return None
    nodes = plan.node_map()
    node = nodes[plan.root]
    while isinstance(node, Project) and _pure_project(node, lambda e: e.kind == "column"):
        node = nodes[node.input]
    if (not isinstance(node, Aggregate) or node.phase != "undefined" or node.distinct_all
            or not any(scheduled_trait(t, snapshot.semantic_mode is None) for t in node.aggregates)):
        return None
    return node.input if any(_is_lookup(n) for n in plan.nodes) else None


def _is_lookup(node):
    return isinstance(node, MarkJoin) or (isinstance(node, Join) and node.kind in _LOOKUPS)


def _matchable_groups(plan, group, join):
    """An ordinary equality cannot hit a NULL in any component of the covered key."""
    if any(k.equal_nulls for k in join.keys):
        return plan
    fields = tuple(Expr("column", column=k) for k in group.keys)
    tests = tuple(Expr("eq", (c, c)) for c in fields)
    # The outer join ID is free in the extracted right input.
    keep = Filter(join.id, group.input, tests[0] if len(tests) == 1 else Expr("and", tests))
    nodes = tuple(replace(n, input=keep.id) if n.id == group.id else n for n in plan.nodes)
    return replace(plan, nodes=(*nodes, keep))


def _lookup_bag(context, join):
    """Require a closed, total, private right input. Preserve every field."""
    nodes, schemas = context.nodes, context.schemas
    if isinstance(join, Join) and (join.predicate.kind != "literal" or join.predicate.value is not True):
        return None
    comparisons = join.keys + (join.mark_keys if isinstance(join, MarkJoin) else ())
    if not comparisons or any(schemas[join.left][k.left].type != schemas[join.right][k.right].type
                              or schemas[join.right][k.right].type not in INTEGER_TYPES for k in comparisons):
        return None
    rhs = nodes[join.right]
    group = None
    if isinstance(join, Join) and join.kind == "left":
        # A key-only GROUP BY, optionally followed by aliases and markers.
        projection = rhs if isinstance(rhs, Project) else None
        if projection:
            if not _pure_project(projection, lambda e: e.kind in {"column", "literal"}):
                return None
            rhs = nodes[projection.input]
        if not is_key_only_group(rhs):
            return None
        key = aggregate_unique_key(rhs)
        if projection:
            key = projected_key(key, projection)
        if not key or not key <= {k.right for k in join.keys}:
            return None
        group = rhs
        rhs = nodes[group.input]
    if not _closed_probe_input(rhs.id, nodes, {}):
        return None
    keep = _plan_descendants(nodes, join.right)
    if (context.parents[join.right] != {join.id}
            or any(not context.parents[k] <= keep for k in keep if k != join.right)):
        return None
    # Align renamed lookup keys by their probe position. Every payload
    # stays in the bag comparison and in the enclosure's typed inputs.
    keys = tuple(dict.fromkeys(k.right for k in comparisons))
    output = keys + tuple(sorted(schemas[join.right].keys() - set(keys)))
    plan = replace(context.snapshot.plan, root=join.right, output=output,
                   nodes=tuple(n for n in context.snapshot.plan.nodes if n.id in keep))
    if group is not None:
        plan = _matchable_groups(plan, group, join)
    return ValidatedPlan(replace(context.snapshot, plan=plan, unordered_result=True))


def _visit_tree(validated, root):
    """Keep the original ports and map order up to each private right bag."""
    # A query over the distinct probe domain can be expanded to all
    # possible keys. Extra keys have no left match. Check each rewritten
    # join below, including its uniqueness and its position in the tree.
    form, changed = distinct_lateral_form(validated) or (validated, set())
    context = analyze_validated(form)
    pending = [root]
    shape, lookups = [], {}
    while pending:
        key = pending.pop()
        node = context.nodes[key]
        if len(context.parents[key]) != 1:
            return None
        if isinstance(node, Scan):
            if not _closed_probe_input(key, context.nodes, {}):
                return None
            shape.append(replace(node, id=""))
        elif isinstance(node, Project):
            if not _pure_project(node, lambda e: e.kind == "void" or _total_probe_expression(e)):
                return None
            shape.append((Project, node.ordered))
            pending.append(node.input)
        elif isinstance(node, Filter) and _total_probe_expression(node.predicate):
            shape.append(Filter)
            pending.append(node.input)
        elif _is_lookup(node) and node.left != node.right:
            bag = _lookup_bag(context, node)
            if bag is None:
                return None
            lookups[key] = bag
            shape.append((Join, node.kind) if isinstance(node, Join) else MarkJoin)
            pending.append(node.left)
        elif (isinstance(node, Join) and node.kind in {"inner", "cross"} and node.left != node.right
              and _total_probe_expression(node.predicate)):
            shape.append((Join, node.kind))
            pending.extend((node.right, node.left))
        else:
            return None
    if not lookups or not changed <= lookups.keys():
        return None
    return context, shape, tuple(lookups.values())


def matching_lookup_reductions(before, after, bound):
    """Transport every visit and merge choice at a single logical group in both directions."""
    roots = _reduction_input(before.snapshot), _reduction_input(after.snapshot)
    if None in roots or before.output_schema != after.output_schema:
        return False
    try:
        first, second = _visit_tree(before, roots[0]), _visit_tree(after, roots[1])
        if first is None or second is None:
            return False
        left, left_shape, lhs = first
        right, right_shape, rhs = second
        if left_shape != right_shape or len(lhs) != len(rhs):
            return False
        # Compare actual expressions, ports and output uses assuming the
        # paired right inputs agree. Discharge every premise separately.
        return same_enclosure(left, right, inputs=(lhs, rhs)) and all(
            proven_observation(a.snapshot, b.snapshot, before_evaluation=True, row_bound=bound,
                               schemas=(a.schemas, b.schemas)) == "bag"
            for a, b in zip(lhs, rhs)
        )
    except (AnalysisError, SnapshotError, RecursionError):
        return False
