"""Compare the observable part of a group without coupling rounding choices.

Remove only total reductions and their pure scalar consumers. A retained
filter or sort must still see every field it reads. Reprove the joint bag
of all surviving output positions, including multiplicity and errors.
"""

from dataclasses import dataclass, replace

from .analysis import AnalysisError, ValidatedPlan, analyze_validated
from .bounds import RowBound
from .integral_average import integral_average_input
from .integral_variance import integral_deviation_input
from .ir import (
    Aggregate, BINARY64_SEMANTIC_MODE, Expr, Filter, Plan, Project, SnapshotError, expression_columns,
)
from .logical_congruence import input_cardinality_bound, proven_observation
from .subquery_rules import repeatable_lookup_group
from .types import DOUBLE


@dataclass(frozen=True, slots=True)
class _Projection:
    plan: Plan
    visible: frozenset[int]
    changed_group: Aggregate | None


def _pure_consumer(expr: Expr) -> bool:
    """Only total operations may disappear, including IEEE division."""
    pending = [expr]
    while pending:
        term = pending.pop()
        if term.kind not in {"column", "bound", "null", "literal", "if", "if_present", "is_nan_double"} and not (
                term.kind in {"add", "sub", "mul", "div"} and term.result_type == DOUBLE):
            return False
        pending.extend(term.args)
    return True


def _erase(side: ValidatedPlan) -> _Projection | None:
    snapshot = side.snapshot
    plan = snapshot.plan
    if snapshot.stage_graph or snapshot.semantic_mode != BINARY64_SEMANTIC_MODE or plan.subplans:
        return None
    nodes = plan.node_map()
    current = nodes[plan.root]
    consumers = []
    while isinstance(current, (Project, Filter)):
        consumers.append(current)
        current = nodes[current.input]
    if not isinstance(current, Aggregate) or sum(isinstance(n, Aggregate) for n in plan.nodes) != 1:
        return None
    group = current
    hidden = {t.output for t in group.aggregates if integral_average_input(t) or integral_deviation_input(t)}
    retained = replace(group, aggregates=tuple(t for t in group.aggregates if t.output not in hidden))
    if not repeatable_lookup_group(retained):
        return None
    if not hidden:
        # A pruning rule may already have removed the unused reductions.
        return _Projection(plan, frozenset(range(len(plan.output))), None)
    nodes[group.id] = retained
    for node in reversed(consumers):
        if isinstance(node, Filter):
            if hidden.intersection(expression_columns(node.predicate)):
                return None
            continue
        if node.logical_window:
            return None
        keep = []
        for column in node.columns:
            if column.error_on_null or column.require_total or column.require_at_most_one is not None:
                return None
            if hidden.intersection(expression_columns(column.expression)):
                if not _pure_consumer(column.expression):
                    return None
            else:
                keep.append(column)
        hidden = {c.output for c in node.columns} - {c.output for c in keep}
        nodes[node.id] = replace(node, columns=tuple(keep))
    visible = frozenset(i for i, name in enumerate(plan.output) if name not in hidden)
    return _Projection(replace(plan, nodes=tuple(nodes.values())), visible, group)


def independent_projection(sides: tuple[ValidatedPlan, ValidatedPlan], bound: RowBound,
                           order: tuple[tuple[int, bool, bool], ...], *, require_all: bool) -> list[int] | None:
    """Indices in the original result, or None if the projected proof fails.

    The caller validates the original output contract, removes a common
    terminal sort and slice, and supplies its visible sort positions.
    """
    left, right = map(_erase, sides)
    if left is None or right is None or not (left.changed_group or right.changed_group):
        return None
    common = left.visible & right.visible
    if (not common or (require_all and len(common) != len(sides[0].snapshot.plan.output))
            or any(i not in common for i, _, _ in order)):
        return None
    indices = sorted(common)
    projected = []
    for side, form in zip(sides, (left, right)):
        if group := form.changed_group:
            # A dropped AVG must not overflow its Uint64 denominator. Include
            # every occurrence even if a later consumer discards the group.
            maximum = input_cardinality_bound(side.snapshot, group.input, bound, side.schemas,
                                              group_columns=group.keys)
            if maximum is None or maximum >= 1 << 64:
                return None
        plan = form.plan
        result = replace(plan, output=tuple(plan.output[i] for i in indices))
        try:
            reduced = ValidatedPlan(replace(side.snapshot, plan=result))
            analyze_validated(reduced)
        except (SnapshotError, AnalysisError):
            return None
        original = side.output_schema
        if reduced.output_schema != tuple(original[i] for i in indices):
            return None
        projected.append(reduced)
    a, b = projected
    if proven_observation(a.snapshot, b.snapshot, before_evaluation=True, row_bound=bound,
                          schemas=(a.schemas, b.schemas)) == "bag":
        return indices
    return None
