"""Discard unobservable padding without changing reduction schedules.

The local algebra can reject padding at an individual use of a stable
group. Here every use must reject it. This permits matching the original
visits of order-sensitive reductions instead of proving order independence.
"""

from dataclasses import replace

from .analysis import AnalysisError, AnalyzedPlan, ValidatedPlan, analyze_validated
from .bounds import RowBound
from .effects import closed_probe_input, preserve_demand, row_local
from .evidence import ObservationMatch, Step, step
from .integral_average import integral_average_input
from .integral_variance import integral_deviation_input
from .ir import Aggregate, BINARY64_SEMANTIC_MODE, Filter, Join, SnapshotError
from .join_padding import consumers, join_inputs
from .join_traversal import same_matched_visits
from .logical_algebra import input_cardinality_bound
from .predicate_facts import required_by_filter, required_for_value
from .projection_congruence import projection_match
from .types import INTEGER_TYPES


def _discardable(expr) -> bool:
    pending = [expr]
    while pending:
        term = pending.pop()
        if preserve_demand(term):
            return False
        pending.extend(term.args)
    return True


def _rejected(context: AnalyzedPlan, group: Aggregate, keys: frozenset[str]) -> bool:
    """Follow a group with NULL keys until every branch discards it.

    Only unary, total filters and projections can intervene. Stop at a
    selection, join, window or any computation that might fail. A unary
    consumer has only one producer, so this walk is linear even for fanout.
    """
    pending = [(group.id, keys)]
    while pending:
        node, absent = pending.pop()
        if not absent or node == context.snapshot.plan.root or not context.parents[node]:
            return False
        for parent in context.parents[node]:
            reader = context.nodes[parent]
            if not row_local(reader, total=_discardable):
                return False
            if isinstance(reader, Filter):
                if absent.isdisjoint(required_by_filter(reader.predicate)):
                    pending.append((parent, absent))
            else:
                nulls = frozenset(c.output for c in reader.columns
                                  if not absent.isdisjoint(required_for_value(c.expression)))
                pending.append((parent, nulls))
    return True


def _hidden_group(context: AnalyzedPlan, group: Aggregate, link: Join, bound: RowBound) -> Step | None:
    if (context.parents[link.id] != {group.id} or not group.aggregates
            or not all(integral_average_input(t, allow_distinct=True)
                       or integral_deviation_input(t) for t in group.aggregates)):
        return None
    padded = link.right if link.kind == "left" else link.left
    keys = frozenset(k for k in group.keys if k in context.schemas[padded]
                     and context.schemas[padded][k].type in INTEGER_TYPES)
    if not keys or not _rejected(context, group, keys):
        return None

    # A discarded group can still run. Require a safe count on the entire
    # original input, including unmatched occurrences. Finite integer
    # inputs and IEEE division/square root do not raise a query error.
    maximum = input_cardinality_bound(context.snapshot, link.id, bound, context.schemas)
    if maximum is None or maximum >= 1 << 64:
        return None
    return step("unobserved_padded_groups", join=link.id, group=group.id,
                padding=padded, null_keys=tuple(sorted(keys)), maximum_rows=maximum)


def _padding_sites(context: AnalyzedPlan, group: Aggregate, bound: RowBound, requirements, any_permutation):
    """Find a private join whose misses disappear before or after grouping."""
    root = context.nodes[group.input]
    if (not isinstance(root, (Filter, Join)) or group.phase != "undefined" or not group.keys
            or group.distinct_all or group.has_floating_keys(context.schemas[group.input])):
        return
    if isinstance(root, Join) and root.kind in {"left", "right"}:
        if check := _hidden_group(context, group, root, bound):
            yield root, check
        return

    # Exclude all partial inputs. An extra pair can cause an otherwise
    # unused sibling to be read. Match the retained visits separately.
    if not any_permutation and not any(integral_average_input(t, allow_distinct=True) for t in group.aggregates):
        return
    if not closed_probe_input(root.id, context.nodes, context.subplans_by_consumer, allow_outer_joins=True):
        return
    pending = [(group.id, root, frozenset())]
    while pending:
        reader, node, required = pending.pop()
        if context.parents[node.id] != {reader}:
            continue
        required = required | requirements.get(node.id, frozenset())
        if isinstance(node, Filter):
            pending.append((node.id, context.nodes[node.input], required))
            continue
        if not isinstance(node, Join) or node.left == node.right:
            continue
        normalized, left, right = join_inputs(node, required, context.schemas)
        if node.kind in {"inner", "cross"}:
            pending.append((node.id, context.nodes[node.left], left))
            pending.append((node.id, context.nodes[node.right], right))
        elif node.kind in {"left", "right"} and normalized.kind == "inner":
            padded = node.right if node.kind == "left" else node.left
            rejected = required.intersection(context.schemas[padded])
            yield node, step("padding_rejected_before_group", join=node.id, group=group.id,
                             padding=padded, null_keys=tuple(sorted(rejected)),
                             order="any permutation" if any_permutation else "matched visits")


def _without_padding(plan: ValidatedPlan, bound: RowBound):
    snapshot = plan.snapshot
    if (snapshot.stage_graph is not None or snapshot.plan.subplans or snapshot.semantic_mode != BINARY64_SEMANTIC_MODE
            or not any(isinstance(n, Join) and n.kind in ("left", "right") for n in snapshot.plan.nodes)):
        return
    try:
        context = analyze_validated(plan)
    except AnalysisError:
        return
    requirements = consumers(snapshot.plan)
    for group in snapshot.plan.nodes:
        if not isinstance(group, Aggregate):
            continue
        any_permutation = any(integral_deviation_input(t) for t in group.aggregates)
        for link, check in _padding_sites(context, group, bound, requirements, any_permutation):
            nodes = tuple(replace(n, kind="inner") if n.id == link.id else n for n in snapshot.plan.nodes)
            try:
                inner = ValidatedPlan(replace(snapshot, plan=replace(snapshot.plan, nodes=nodes)))
                # A logical sample deviation can visit any permutation of
                # this bag, shared with every ordinary companion. Otherwise
                # compare the original traversal even for an integral mean.
                if not any_permutation and not same_matched_visits(context, analyze_validated(inner), link):
                    continue
            except (SnapshotError, AnalysisError):
                continue
            # Dropping padding can make a field required. Only unused
            # columns may change type or nullability at the group input.
            fields = (*group.keys, *(t.input for t in group.aggregates))
            if all(k in plan.schemas[group.input] and inner.schemas[group.input][k] == plan.schemas[group.input][k]
                   for k in fields):
                yield inner, check


def grouped_padding_match(before: ValidatedPlan, after: ValidatedPlan, bound: RowBound) -> ObservationMatch | None:
    """A surviving group permits exactly the same visits in both plans.

    Deleting the other groups preserves every within-group visit. Any
    retained visit can be extended by inserting the discarded occurrences.
    Recheck the whole graph, preserving even shared reduction lanes.
    """
    for side, (outer, other) in (("before", (before, after)), ("after", (after, before))):
        for inner, check in _without_padding(outer, bound):
            pair = (inner, other) if side == "before" else (other, inner)
            match = projection_match(*pair, require_layout_change=False, preserve_traits=True)
            if match:
                return ObservationMatch(match.observation, step("same_retained_groups", (check, match.check), side=side))
    return None
