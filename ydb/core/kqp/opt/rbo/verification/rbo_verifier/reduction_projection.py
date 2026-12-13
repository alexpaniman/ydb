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
    Aggregate, AggregateTrait, BINARY64_SEMANTIC_MODE, Expr, Filter, Plan, Project, SnapshotError, expression_columns,
)
from .logical_congruence import moment_summary, proven_observation
from .subquery_rules import repeatable_lookup_group
from .types import DOUBLE


@dataclass(frozen=True, slots=True)
class _Projection:
    plan: Plan
    visible: frozenset[int]
    has_moments: bool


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


def _presence(expr: Expr, hidden: set[str], counts: set[str]) -> Expr | None:
    """Only direct presence tests may consume the private non-NULL counts."""
    if not hidden:
        return expr
    if expr.kind in {"and", "or", "not"}:
        args = tuple(_presence(a, hidden, counts) for a in expr.args)
        return None if None in args else replace(expr, args=args)
    if not hidden.intersection(expression_columns(expr)):
        return expr
    if expr.kind == "exists":
        arg, = expr.args
        if arg.kind == "column" and arg.column in counts:
            zero = Expr("literal", result_type="Uint64", nullable=False, value=0)
            return Expr("gt", (arg, zero))
    return None


def _erase(side: ValidatedPlan, bound: RowBound) -> _Projection | None:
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
    moments = {t.output for t in group.aggregates if integral_average_input(t) or integral_deviation_input(t)}
    others = replace(group, aggregates=tuple(t for t in group.aggregates if t.output not in moments))
    if not repeatable_lookup_group(others):
        return None
    if not moments:
        # A pruning rule may already have removed the unused reductions.
        return _Projection(plan, frozenset(range(len(plan.output))), False)
    # Include every occurrence, even in groups discarded by a later consumer.
    summary = moment_summary(side, group, bound)
    if summary is None or summary.maximum >= 1 << 64:
        return None
    hidden = set(summary.unstable)
    if not hidden:
        return _Projection(plan, frozenset(range(len(plan.output))), True)
    # Raw AVG and sample deviation exist iff a non-NULL member was seen.
    # Required outputs come from nonempty groups of required members.
    # A singleton deviation is a present NaN.
    # Never infer presence through a computation such as NaN cleanup.
    counts = hidden
    nodes[group.id] = replace(group, aggregates=tuple(
        AggregateTrait(t.input, "count", t.output, "Uint64", False, False, False)
        if t.output in hidden else t for t in group.aggregates))
    for node in reversed(consumers):
        if isinstance(node, Filter):
            predicate = _presence(node.predicate, hidden, counts)
            if predicate is None:
                return None
            nodes[node.id] = replace(node, predicate=predicate)
            continue
        if node.logical_window:
            return None
        keep = []
        aliases = set()
        for column in node.columns:
            if column.error_on_null or column.require_total or column.require_at_most_one is not None:
                return None
            expr = column.expression
            if expr.kind == "column" and expr.column in counts:
                # The copy transports a count. Keep it private at this output too.
                aliases.add(column.output)
                keep.append(column)
            elif (value := _presence(expr, hidden, counts)) is not None:
                keep.append(replace(column, expression=value))
            elif not _pure_consumer(expr):
                return None
        counts = aliases
        hidden = aliases | ({c.output for c in node.columns} - {c.output for c in keep})
        nodes[node.id] = replace(node, columns=tuple(keep))
    visible = frozenset(i for i, name in enumerate(plan.output) if name not in hidden)
    return _Projection(replace(plan, nodes=tuple(nodes.values())), visible, True)


def independent_projection(sides: tuple[ValidatedPlan, ValidatedPlan], bound: RowBound,
                           order: tuple[tuple[int, bool, bool], ...], *, require_all: bool) -> list[int] | None:
    """Indices in the original result, or None if the projected proof fails.

    The caller validates the original output contract, removes a common
    terminal sort and slice, and supplies its visible sort positions.
    """
    left, right = (_erase(s, bound) for s in sides)
    if left is None or right is None or not (left.has_moments or right.has_moments):
        return None
    common = left.visible & right.visible
    if (not common or (require_all and len(common) != len(sides[0].snapshot.plan.output))
            or any(i not in common for i, _, _ in order)):
        return None
    indices = sorted(common)
    projected = []
    for side, form in zip(sides, (left, right)):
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
                          schemas=(a.schemas, b.schemas), preserve_scan_order=False) == "bag":
        return indices
    return None
