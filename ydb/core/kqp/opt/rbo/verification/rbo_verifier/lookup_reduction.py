"""Match the live input stream of a logical reduction across private lookups.

The reference join emits matches in left-major order, then unmatched left
rows. Permuting the right input cannot change this stream for a semi/anti
join or a left join with at most one match. This does not hold for a
general join or for physical routing.
"""

from dataclasses import replace

from .analysis import AnalysisError, analyze_validated
from .ir import (
    Aggregate, Filter, Join, Project, Scan, _closed_probe_input, _plan_descendants, _total_probe_expression,
)
from .keys import aggregate_unique_key, projected_key
from .logical_congruence import _scheduled_trait, proven_observation
from .projection_congruence import same_enclosure
from .row_lifting import _pure_project
from .types import INTEGER_TYPES


_LOOKUPS = {"left_semi", "left_anti", "left"}


def _lookup_path(snapshot):
    """Keep every map and filter between the final lookup and the reduction."""
    plan = snapshot.plan
    if snapshot.stage_graph is not None or plan.subplans:
        return None
    nodes = plan.node_map()
    node = nodes[plan.root]
    while isinstance(node, Project) and _pure_project(node, lambda e: e.kind == "column"):
        node = nodes[node.input]
    if (not isinstance(node, Aggregate) or node.phase != "undefined" or node.distinct_all
            or not any(_scheduled_trait(t, snapshot.semantic_mode is None) for t in node.aggregates)):
        return None
    node = nodes[node.input]
    path = []
    while isinstance(node, (Project, Filter)):
        if isinstance(node, Project):
            if not _pure_project(node, lambda e: e.kind == "void" or _total_probe_expression(e)):
                return None
        elif not _total_probe_expression(node.predicate):
            return None
        path.append(replace(node, id="", input=""))
        node = nodes[node.input]
    if isinstance(node, Join) and node.kind in _LOOKUPS:
        return node.id, path
    return None


def _lookup_bag(context, join):
    """Require a closed, total, private right input. Preserve every field."""
    nodes, schemas = context.nodes, context.schemas
    if (join.predicate.kind != "literal" or join.predicate.value is not True or not join.keys
            or any(schemas[join.left][k.left].type != schemas[join.right][k.right].type
                   or schemas[join.right][k.right].type not in INTEGER_TYPES for k in join.keys)):
        return None
    rhs = nodes[join.right]
    if join.kind == "left":
        # A key-only GROUP BY, optionally followed by aliases and markers.
        projection = rhs if isinstance(rhs, Project) else None
        if projection:
            if not _pure_project(projection, lambda e: e.kind in {"column", "literal"}):
                return None
            rhs = nodes[projection.input]
        if (not isinstance(rhs, Aggregate) or rhs.phase != "undefined" or rhs.distinct_all
                or rhs.aggregates or not rhs.keys):
            return None
        key = aggregate_unique_key(rhs)
        if projection:
            key = projected_key(key, projection)
        if not key or not key <= {k.right for k in join.keys}:
            return None
        rhs = nodes[rhs.input]
    if not _closed_probe_input(rhs.id, nodes, {}):
        return None
    keep = _plan_descendants(nodes, join.right)
    if (context.parents[join.right] != {join.id}
            or any(not context.parents[k] <= keep for k in keep if k != join.right)):
        return None
    plan = replace(context.snapshot.plan, root=join.right, output=tuple(sorted(schemas[join.right])),
                   nodes=tuple(n for n in context.snapshot.plan.nodes if n.id in keep))
    return replace(context.snapshot, plan=plan, unordered_result=True)


def _same_visits(left, right, roots, bound):
    """Compare trees port by port. Only a proved lookup may hide its right subtree."""
    pending = [roots]
    while pending:
        i, j = pending.pop()
        a, b = left.nodes[i], right.nodes[j]
        if (type(a) is not type(b) or len(left.parents[i]) != 1 or len(right.parents[j]) != 1
                or left.schemas[i] != right.schemas[j]):
            return False
        if isinstance(a, Scan):
            if replace(a, id=j) != b or not _closed_probe_input(i, left.nodes, {}):
                return False
        elif isinstance(a, (Filter, Project)):
            if replace(a, id=j, input=b.input) != b:
                return False
            if isinstance(a, Project) and not _pure_project(a, _total_probe_expression):
                return False
            if isinstance(a, Filter) and not _total_probe_expression(a.predicate):
                return False
            pending.append((a.input, b.input))
        elif isinstance(a, Join):
            if (a.left == a.right or b.left == b.right or replace(a, id=j, left=b.left, right=b.right) != b
                    or not _total_probe_expression(a.predicate)):
                return False
            pending.append((a.left, b.left))
            if a.kind in {"inner", "cross"}:
                pending.append((a.right, b.right))
                continue
            if a.kind not in _LOOKUPS or left.schemas[a.right] != right.schemas[b.right]:
                return False
            first, second = _lookup_bag(left, a), _lookup_bag(right, b)
            if first is None or second is None or proven_observation(
                    first, second, before_evaluation=True, row_bound=bound,
                    schemas=(left.schemas, right.schemas)) != "bag":
                return False
        else:
            return False
    return True


def matching_lookup_reductions(before, after, bound):
    """Transport every visit and merge choice at a single logical group in both directions."""
    first = _lookup_path(before.snapshot)
    if first is None:
        return False
    second = _lookup_path(after.snapshot)
    if second is None or first[1] != second[1] or before.output_schema != after.output_schema:
        return False
    roots = first[0], second[0]
    try:
        left, right = analyze_validated(before), analyze_validated(after)
        return same_enclosure(left, right, inputs=roots) and _same_visits(left, right, roots, bound)
    except (AnalysisError, RecursionError):
        return False
