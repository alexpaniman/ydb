"""Compare the observable part of a group without coupling rounding choices.

Remove only total reductions and their pure scalar consumers. A retained
filter or sort must still see every field it reads. Reprove the joint bag
of all surviving output positions, including multiplicity and errors.
Only leading sort keys may be observed when discarding a tie-breaker.
"""

from dataclasses import dataclass, replace

from .aggregate_stability import decimal_reduction
from .analysis import AnalysisError, ValidatedPlan, analyze_validated
from .bounds import RowBound
from .integral_average import integral_average_input
from .integral_variance import integral_deviation_input
from .ir import (
    Aggregate, AggregateTrait, BINARY64_SEMANTIC_MODE, Expr, Filter, LateralApply, Plan, Project, SnapshotError, UnionAll,
    DOUBLE_TESTS, DOUBLE_UNARY, expression_columns, plan_node_inputs,
)
from .logical_congruence import moment_summary, proven_observation
from .split_aggregate_inputs import collapse_for_bag_proof
from .subquery_rules import repeatable_lookup_group
from .terminal_order import common_leading_keys
from .types import DOUBLE


@dataclass(frozen=True, slots=True)
class _Projection:
    plan: Plan
    visible: frozenset[int]
    has_reductions: bool


_PURE_CONSUMERS = DOUBLE_UNARY | {"column", "bound", "null", "literal", "if", "if_present", "exists"}


def _pure_consumer(expr: Expr) -> bool:
    """Only total operations may disappear, including IEEE division."""
    pending = [expr]
    while pending:
        term = pending.pop()
        if term.kind not in _PURE_CONSUMERS and not (
                term.kind in {"add", "sub", "mul", "div", "rem"} and term.result_type == DOUBLE):
            return False
        pending.extend(term.args)
    return True


def _value_columns(expr: Expr, extrema: frozenset[str] = frozenset()) -> frozenset[str]:
    """Fields whose exact payload a supported Boolean tree can observe."""
    if expr.kind in {"and", "or", "not"}:
        return frozenset().union(*(_value_columns(arg, extrema) for arg in expr.args))
    if expr.kind == "exists" and expr.args[0].kind == "column":
        return frozenset()
    if extrema and (expr.kind in DOUBLE_TESTS or expr.kind in {"eq", "lt", "lte", "gt", "gte"}):
        # Ties in aggregate order differ only by zero sign or NaN bits.
        # SQL comparisons and classifications cannot tell those apart. Require a
        # direct operand since even 1.0 / x can expose a zero sign.
        return frozenset().union(*(expression_columns(arg) for arg in expr.args
                                   if arg.kind != "column" or arg.column not in extrema))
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


@dataclass(frozen=True, slots=True)
class _Private:
    # A presence marker may be copied or tested for NULL. A discarded
    # value cannot be read at all, even by a NULL test.
    markers: frozenset[str] = frozenset()
    discarded: frozenset[str] = frozenset()
    # Subset of markers whose aggregate equivalence class is also known.
    extrema: frozenset[str] = frozenset()

    def visible(self, name):
        return name not in self.markers and name not in self.discarded

    def safe_use(self, expr):
        return ((not self.discarded or self.discarded.isdisjoint(expression_columns(expr)))
                and (not self.markers or self.markers.isdisjoint(_value_columns(expr, self.extrema))))


def _moment(trait: AggregateTrait) -> bool:
    return integral_average_input(trait, allow_distinct=True) or integral_deviation_input(trait)


def _hide_reductions(side, group, bound, needed):
    """Keep the groups and their multiplicities. Only hide total reductions."""
    if group.phase != "undefined" or group.distinct_all:
        return None
    floating = side.snapshot.semantic_mode == BINARY64_SEMANTIC_MODE
    moments = {t.output for t in group.aggregates if floating and _moment(t)}
    decimals = {t.output for t in group.aggregates if decimal_reduction(t)}
    if not (moments or decimals):
        return group, _Private(), False

    # This summary chooses candidates only. Reprove every surviving lane
    # and the complete row selection on the reduced plans below.
    summary = moment_summary(side, group, bound)
    unstable = summary.unstable if summary else moments | decimals
    maximum = summary.maximum if summary else 1 << 64
    hidden = unstable | (moments - needed)
    markers, discarded, kept = set(), set(), []
    for t in group.aggregates:
        if t.output not in hidden:
            kept.append(t)
        elif t.output in decimals:
            # Infinity and NaN are values. Never expose a replacement's
            # presence, and require a representable count for Decimal AVG.
            if t.function == "avg" and maximum >= 1 << 64:
                return None
            discarded.add(t.output)
        else:
            # MIN sees a member iff the raw moment does. DISTINCT preserves
            # presence and cannot increase the row count. Singleton sample
            # deviation is a present NaN. AVG's Uint64 count can wrap and
            # block finalization can then emit NULL.
            if integral_average_input(t, allow_distinct=True) and maximum >= 1 << 64:
                if not t.output_nullable:
                    return None
                discarded.add(t.output)
            else:
                markers.add(t.output)
            kept.append(_private_minimum(t))
    if not kept and not group.keys:
        # Keep a global group's one row, including on an empty input.
        first = group.aggregates[0]
        kept.append(AggregateTrait(first.input, "count", first.output, "Uint64", False, False, False))
    return replace(group, aggregates=tuple(kept)), _Private(frozenset(markers), frozenset(discarded)), bool(hidden)


def _forward(node, private):
    if isinstance(node, Filter):
        return (node, private) if private.safe_use(node.predicate) else None
    if node.logical_window:
        return None
    keep, aliases, dropped, extrema = [], set(), set(), set()
    for column in node.columns:
        if column.error_on_null or column.require_total or column.require_at_most_one is not None:
            return None
        expr = column.expression
        if expr.kind == "column" and expr.column in private.markers:
            aliases.add(column.output)
            if expr.column in private.extrema:
                extrema.add(column.output)
        elif not private.safe_use(expr):
            if not _pure_consumer(expr):
                return None
            dropped.add(column.output)
            continue
        keep.append(column)
    return replace(node, columns=tuple(keep)), _Private(frozenset(aliases), frozenset(dropped), frozenset(extrema))


def _erase(side: ValidatedPlan, bound: RowBound) -> _Projection | None:
    # Split reductions use disjoint, NULL-padded columns. Reconstruct the
    # complete inputs before deciding which results may be hidden. The
    # surviving bags must still agree without any shared scan order.
    side = collapse_for_bag_proof(side)
    if side is None:
        return None
    snapshot = side.snapshot
    plan = snapshot.plan
    nodes = plan.node_map()
    protected = {k for s in plan.subplans for k in (s.root, *s.consumers)}
    visited = set()
    has_reductions = False

    def visit(key, outputs):
        nonlocal has_reductions
        consumers = []
        while True:
            # Only change a private tree above the groups. Shared scans,
            # subquery bindings and all group inputs stay intact.
            if key in visited or key in protected:
                return None
            visited.add(key)
            node = nodes[key]
            if not isinstance(node, (Project, Filter)):
                break
            consumers.append(node)
            key = node.input
        if isinstance(node, Aggregate):
            result = _hide_reductions(side, node, bound, _value_demand(outputs, consumers))
            if result is None:
                return None
            nodes[key], private, found = result
            has_reductions |= found
        elif isinstance(node, UnionAll) and not node.ordered:
            arms = [visit(arm.node, arm.columns) for arm in node.inputs]
            if any(a is None for a in arms):
                return None
            # One unstable arm hides this position in the entire union.
            # Match by port, including reordered columns and repeated names.
            keep = [i for i in range(len(node.output))
                    if all(a.visible(port.columns[i]) for a, port in zip(arms, node.inputs))]
            output = tuple(node.output[i] for i in keep)
            inputs = tuple(replace(port, columns=tuple(port.columns[i] for i in keep)) for port in node.inputs)
            nodes[key] = replace(node, inputs=inputs, output=output)
            private = _Private(discarded=frozenset(node.output) - set(output))
        else:
            return None
        for consumer in reversed(consumers):
            result = _forward(consumer, private)
            if result is None:
                return None
            nodes[consumer.id], private = result
        return private

    private = visit(plan.root, plan.output)
    if private is None or any(visited.intersection(plan_node_inputs(n)) for n in plan.nodes if n.id not in visited):
        return None
    visible = frozenset(i for i, name in enumerate(plan.output) if private.visible(name))
    return _Projection(replace(plan, nodes=tuple(nodes.values())), visible, has_reductions)


def has_reduction(sides):
    return any(_moment(t) or decimal_reduction(t) or t.uses_floating_schedule
               for s in sides for n in s.snapshot.plan.nodes if isinstance(n, Aggregate) for t in n.aggregates)


def unaffected_outputs(matched, payloads: frozenset[str]) -> frozenset[int]:
    """Output positions independent of the named reduction payloads.

    A change to a filter can affect the complete observation. Presence
    is stable for these reductions since counts cannot wrap. For extrema
    the winning class is stable too, including for signed zero and NaNs.
    """
    extrema = frozenset(t.output for t in matched.group.aggregates
                        if t.function in {"min", "max"} and t.output in payloads)
    private = _Private(markers=payloads, extrema=extrema)
    for node in matched.consumers:
        step = _forward(node, private)
        if step is None:
            return frozenset()
        _, private = step
    return frozenset(i for i, name in enumerate(matched.direct.snapshot.plan.output)
                     if private.visible(name))


def _double_projection(groups, order, require_all):
    """Unstable payloads may only affect positions excluded from the result."""
    outputs = groups[0].direct.snapshot.plan.output
    visible = set(range(len(outputs)))
    for matched in groups:
        visible.intersection_update(unaffected_outputs(matched, matched.unstable))
    if not visible or any(i not in visible for i, _, _ in order):
        return None
    if require_all and len(visible) != len(outputs):
        return None
    return sorted(visible)


def independent_projection(sides: tuple[ValidatedPlan, ValidatedPlan], bound: RowBound,
                           order: tuple[tuple[int, bool, bool], ...], *, require_all: bool) -> list[int] | None:
    """Indices in the original result, or None if the projected proof fails.

    The caller validates the original output contract, removes a common
    terminal sort and slice, and supplies its visible sort positions.
    """
    if not has_reduction(sides):
        return None
    from .double_reductions import match_double_groups
    groups = match_double_groups(*sides, bound)
    if groups is not None:
        # Leave completely stable split plans to the split certificate.
        if require_all and not any(g.unstable for g in groups) and any(
                n.phase == "final" for s in sides for n in s.snapshot.plan.nodes if isinstance(n, Aggregate)):
            return None
        return _double_projection(groups, order, require_all)
    left, right = (_erase(s, bound) for s in sides)
    if left is None or right is None or not (left.has_reductions or right.has_reductions):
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
    if (any(s.snapshot.plan.subplans or any(isinstance(n, LateralApply) for n in s.snapshot.plan.nodes)
            for s in projected)
            and all(repeatable_lookup_group(n) for s in projected for n in s.snapshot.plan.nodes
                    if isinstance(n, Aggregate))):
        # A correlated EXISTS can become a join with a set of marker
        # keys. Recheck all consumers of the surviving, exact reductions.
        from .subquery_congruence import correlated_bag_observation
        if correlated_bag_observation(a, b, bound) == "bag" or correlated_bag_observation(b, a, bound) == "bag":
            return indices
    return None


def leading_key_projection(sides: tuple[ValidatedPlan, ValidatedPlan], bound: RowBound,
                           *, require_all: bool) -> list[int] | None:
    """Prove the sorted key sequence even when a later key depends on rounding.

    A bag of leading keys fixes their sorted sequence. Every row tied on
    that prefix contributes the same projected tuple, including where a
    LIMIT or OFFSET cuts a tie. Never retain a payload or skip over a key.
    """
    if not has_reduction(sides):
        return None
    prefix = common_leading_keys(sides)
    if prefix is None:
        return None
    bags, keys = prefix
    width = len(sides[0].snapshot.plan.output)
    if require_all and len(set(keys)) != width:
        return None
    proven = independent_projection(bags, bound, (), require_all=require_all)
    if not proven:
        return None
    if require_all:
        # All output positions occur before the first unobserved sort key.
        return proven if len(proven) == width else None
    available = set(proven)
    visible = set()
    for position in keys:
        if position not in available:
            break
        visible.add(position)
    return sorted(visible) or None
