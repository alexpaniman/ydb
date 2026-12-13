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
        if term.kind not in {"column", "bound", "null", "literal", "if", "if_present", "is_nan_double", "exists"} and not (
                term.kind in {"add", "sub", "mul", "div"} and term.result_type == DOUBLE):
            return False
        pending.extend(term.args)
    return True


def _value_columns(expr: Expr) -> frozenset[str]:
    """Fields read for more than their presence in a supported Boolean tree."""
    if expr.kind in {"and", "or", "not"}:
        return frozenset().union(*map(_value_columns, expr.args))
    if expr.kind == "exists" and expr.args[0].kind == "column":
        return frozenset()
    return expression_columns(expr)


def _value_demand(outputs, consumers) -> set[str]:
    """Prefer a presence marker even for a stable moment if its value is unused.

    Walk from the result toward the group. This only selects candidates.
    The forward pass must still check every use of a private field.
    """
    needed = set(outputs)
    for node in consumers:
        if isinstance(node, Filter):
            needed.update(_value_columns(node.predicate))
        else:
            inputs = set()
            for col in node.columns:
                if col.expression.kind != "column" or col.output in needed:
                    inputs.update(_value_columns(col.expression))
            needed = inputs
    return needed


def _private_minimum(trait: AggregateTrait) -> AggregateTrait:
    """Keep the original column's declared nullability, including keyless groups."""
    return AggregateTrait(trait.input, "min", trait.output, trait.state.source_type,
                          trait.output_nullable, False, False)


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
    if summary is None:
        return None
    hidden = summary.unstable | (moments - _value_demand(plan.output, consumers))
    if not hidden:
        return _Projection(plan, frozenset(range(len(plan.output))), True)
    # MIN sees a present integer iff the original reduction has a member.
    # A singleton deviation is a present NaN. Its Double count cannot
    # wrap to zero. AVG uses Uint64, and block finalization can emit NULL
    # on wrap. An unused nullable AVG is still total in that case, but
    # even its presence must stay private.
    dropped = set()
    if summary.maximum >= 1 << 64:
        for trait in group.aggregates:
            if trait.output in hidden and integral_average_input(trait):
                if not trait.output_nullable:
                    return None
                dropped.add(trait.output)
    markers = hidden - dropped

    def safe_use(expr):
        # A dropped computation has no surviving value or NULL flag.
        # A private minimum exposes its NULL flag but never its number.
        return ((not dropped or dropped.isdisjoint(expression_columns(expr)))
                and (not markers or markers.isdisjoint(_value_columns(expr))))

    nodes[group.id] = replace(group, aggregates=tuple(
        _private_minimum(t) if t.output in hidden else t for t in group.aggregates))
    for node in reversed(consumers):
        if isinstance(node, Filter):
            if not safe_use(node.predicate):
                return None
            continue
        if node.logical_window:
            return None
        keep = []
        aliases = set()
        for column in node.columns:
            if column.error_on_null or column.require_total or column.require_at_most_one is not None:
                return None
            expr = column.expression
            if expr.kind == "column" and expr.column in markers:
                # Direct aliases transport presence. NaN cleanup and
                # other computations may change it.
                aliases.add(column.output)
                keep.append(column)
            elif safe_use(expr):
                keep.append(column)
            elif not _pure_consumer(expr):
                return None
        markers = aliases
        dropped = {c.output for c in node.columns} - {c.output for c in keep}
        nodes[node.id] = replace(node, columns=tuple(keep))
    visible = frozenset(i for i, name in enumerate(plan.output) if name not in markers and name not in dropped)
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
