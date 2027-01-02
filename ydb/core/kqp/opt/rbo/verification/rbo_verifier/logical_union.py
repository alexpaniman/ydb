"""Preserve surviving UNION ALL arms when other inputs cannot pass a filter."""

from dataclasses import replace

from .analysis import AnalysisError, ValidatedPlan, analyze_validated
from .effects import discardable_input
from .evidence import ObservationMatch, step
from .ir import EmptySource, Filter, Join, Project, Scan, SnapshotError, Sort, UnionAll, _plan_descendants
from .logical_empty import excluded_union_inputs
from .projection_congruence import projection_match
from .subquery_rules import copy_column


def _bag_readers(context):
    """Admit only complete paths with no sensitive use of the input order.

    All operators have already passed the totality check. Maps and joins
    preserve bag equality. A Sort, including TopSort, can choose the same
    permutation of ties. Stop before a reduction, window or separate slice.
    """
    readers = set()
    for name in reversed(context.schemas):
        if (isinstance(context.nodes[name], (Filter, Project, Join, Sort))
                and context.parents[name] <= readers):
            readers.add(name)
    return readers


def _retained(validated):
    snapshot = validated.snapshot
    plan = snapshot.plan
    unions = {n.id for n in plan.nodes if isinstance(n, UnionAll) and not n.ordered}
    if not unions or not any(isinstance(n, Filter) and n.input in unions for n in plan.nodes):
        return validated, ()
    nodes = plan.node_map()
    if not discardable_input(snapshot, plan.root, nodes):
        return validated, ()
    context = analyze_validated(validated)
    readers = _bag_readers(context)
    checks = []
    removed = set()
    for union in plan.nodes:
        if not isinstance(union, UnionAll) or union.ordered:
            continue
        parents = context.parents[union.id]
        if len(parents) != 1 or not parents <= readers:
            continue
        where = nodes[next(iter(parents))]
        if not isinstance(where, Filter):
            continue
        excluded = excluded_union_inputs(where, union, nodes)
        if not excluded or len(excluded) == len(union.inputs):
            continue
        removed.update(union.inputs[i].node for i in excluded)
        keep = tuple(arm for i, arm in enumerate(union.inputs) if i not in excluded)
        if len(keep) == 1:
            arm, = keep
            columns = tuple(copy_column(k, v) for k, v in zip(union.output, arm.columns, strict=True))
            nodes[union.id] = Project(union.id, arm.node, columns, False)
        else:
            nodes[union.id] = replace(union, inputs=keep)
        checks.append(step("rejected_union_inputs", union=union.id, filter=where.id,
                           excluded_ports=tuple(f"{i}={union.inputs[i].node}" for i in sorted(excluded))))
    if not checks:
        return validated, ()

    # Do not change the consumers of a surviving choice or reduction.
    # Full base scans may be shared. Neither the filter nor a retained
    # operator may lose a field or change nullability.
    live = _plan_descendants(nodes, plan.root)
    if removed & live or any(not isinstance(nodes[k], (Scan, EmptySource)) and context.parents[k] - live
                             for k in live):
        return validated, ()
    reduced = replace(plan, nodes=tuple(n for k, n in nodes.items() if k in live))
    result = ValidatedPlan(replace(snapshot, plan=reduced))
    if any(result.schemas[k] != validated.schemas[k] for k in live):
        return validated, ()
    return result, tuple(checks)


def filtered_union_match(before: ValidatedPlan, after: ValidatedPlan) -> ObservationMatch | None:
    """Discard total rejected inputs and compare all remaining operators, including visits."""
    try:
        left, first = _retained(before)
        right, second = _retained(after)
    except (AnalysisError, SnapshotError):
        return None
    if not first and not second:
        return None
    match = projection_match(left, right, require_layout_change=False, preserve_traits=True)
    if not match:
        return None
    checks = tuple(step("visible_union_inputs", items, side=side)
                   for side, items in (("before", first), ("after", second)) if items)
    return ObservationMatch(match.observation, step("same_retained_arms", (*checks, match.check)))
