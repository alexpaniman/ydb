"""Prove expansion of a shared logical producer against its actual consumer ports."""

from collections import Counter, defaultdict
from dataclasses import dataclass, replace
from functools import cache

from .analysis import AnalysisError, ValidatedPlan, _order_insensitive_limits, analyze_validated
from .group_stability import order_independent_groups
from .ir import (
    Aggregate, EmptySource, Filter, Join, LateralApply, Project, Scan, SnapshotError, Sort, UnionAll,
    _total_probe_expression, plan_node_inputs,
)
from .methods import ReportMethod
from .projection_congruence import _total_at_site, projected_observation
from .row_lifting import _pure_project
from .split_aggregate_inputs import order_insensitive_split_arms


class _OutsideExpansion(Exception):
    pass


def _aliases(node):
    return isinstance(node, Project) and not node.logical_window and all(
        c.expression.kind == "column" and not c.error_on_null and not c.require_total and c.require_at_most_one is None
        for c in node.columns)


def _template_size(validated):
    return sum(not _aliases(n) for n in validated.snapshot.plan.nodes)


def _copyable_nodes(context, bound, families, work_limit):
    """Check both the produced values and every path that could observe a different visitation."""
    snapshot, nodes = context.snapshot, context.nodes
    inert = _order_insensitive_limits(snapshot, nodes)
    # A retained COUNT check either fails or returns its direct input.
    # For arithmetic bounds on successful reductions use that input, even
    # when the count can exceed one. The expansion and the final projection
    # comparison still use the original checks at their original sites.
    checks = {n.id for n in nodes.values() if isinstance(n, Project)
              and any(c.require_at_most_one is not None for c in n.columns)}
    for copies in families:
        checks.difference_update(copies)
    reductions = context
    if checks:
        values = tuple(replace(n, columns=tuple(replace(c, require_at_most_one=None) for c in n.columns))
                       if n.id in checks else n for n in snapshot.plan.nodes)
        plan = replace(snapshot.plan, nodes=values)
        reductions = analyze_validated(ValidatedPlan(replace(snapshot, plan=plan)))
    stable_group = order_independent_groups(reductions, bound, work_limit)

    def rowwise(n):
        # The separate congruence check must still match each typed expression,
        # invocation-free evaluation site, input field and checked projection.
        return isinstance(n, (Join, Filter)) or isinstance(n, Project) and not n.logical_window

    def repeatable(n):
        return (rowwise(n) or isinstance(n, Scan) and n.pushed_limit is None or isinstance(n, EmptySource)
                or isinstance(n, UnionAll) and not n.ordered
                or isinstance(n, Aggregate) and n.phase == "undefined" and stable_group(n.id))

    @cache
    def split_arms(key):
        return order_insensitive_split_arms(context, nodes[key])

    @cache
    def bag_observed(key):
        if key == snapshot.plan.root:
            return not context.logical_result_ordered()
        for parent in context.parents[key]:
            n = nodes[parent]
            if isinstance(n, Sort) and n.phase == "undefined":
                continue  # A fresh sort admits every ordering of its peers.
            if isinstance(n, Aggregate) and n.at_most_one_row_per_task and stable_group(parent):
                continue  # A single group has no output visitation to preserve.
            if isinstance(n, UnionAll) and (final := split_arms(parent).get(key)) is not None:
                # This input contributes nothing to order-sensitive states.
                # Encounter order can still affect which group is seen first.
                if final.keys and not bag_observed(final.id):
                    return False
                continue
            # RANK counts strictly preceding occurrences in the partition.
            # Reordering peers cannot change it. ROW_NUMBER or an ordered
            # aggregate in the same window would invalidate this argument.
            rank_only = (isinstance(n, Project) and n.logical_window
                         and all(c.expression.kind in {"column", "window_rank"} for c in n.columns))
            if not (rowwise(n) or rank_only or parent in inert or isinstance(n, UnionAll) and not n.ordered
                    or isinstance(n, Aggregate) and stable_group(parent)):
                return False
            if not bag_observed(parent):
                return False
        return True

    # From a shared execution, replay the producer at every copy. In the
    # reverse direction keep the exact execution of the one copy whose
    # visitation can matter. Every other copy must produce the same bag
    # and have only bag consumers. The parent walk propagates this choice
    # to its inputs, so a shared dependency cannot get two different orders.
    for copies in families:
        if not all(repeatable(nodes[k]) for k in copies):
            return False
        if sum(not bag_observed(k) for k in copies) > 1:
            return False
    return True


@dataclass(frozen=True)
class _Expansion:
    """A proposed graph alignment. Neither direction has been proved yet."""
    source: ValidatedPlan
    template: ValidatedPlan
    expanded: ValidatedPlan
    copies: dict[str, list[str]]
    work_limit: int


def _expanded(source, template):
    """Copy source occurrences only where the other native graph has distinct uses."""
    nodes, targets = source.snapshot.plan.node_map(), template.snapshot.plan.node_map()
    copies, matched, rebuilt = defaultdict(list), {}, []
    # Each non-alias template operator must correspond to one source operator.
    # Limit extra matches through chains of aliases to linear work in the two DAGs.
    remaining = work_limit = 4 * (len(nodes) + len(targets) + sum(len(plan_node_inputs(n)) for n in targets.values()))

    def emit(node, inputs):
        ident = str(len(rebuilt))
        if isinstance(node, Join):
            new = replace(node, id=ident, left=inputs[0], right=inputs[1])
        elif isinstance(node, UnionAll):
            new = replace(node, id=ident, inputs=tuple(replace(a, node=k) for a, k in zip(node.inputs, inputs)))
        elif not inputs:
            new = replace(node, id=ident)
        elif len(inputs) == 1:
            new = replace(node, id=ident, input=inputs[0])
        else:
            raise _OutsideExpansion
        copies[node.id].append(ident)
        rebuilt.append(new)
        return ident

    @cache
    def align(key, other):
        nonlocal remaining
        remaining -= 1
        if remaining < 0:
            raise _OutsideExpansion
        node, target = nodes[key], targets[other]
        if _aliases(target):
            return align(key, target.input)
        if _aliases(node):
            return emit(node, (align(node.input, other),))
        left, right = plan_node_inputs(node), plan_node_inputs(target)
        if type(node) is not type(target) or len(left) != len(right) or matched.setdefault(other, key) != key:
            raise _OutsideExpansion
        return emit(node, tuple(align(a, b) for a, b in zip(left, right)))

    root = align(source.snapshot.plan.root, template.snapshot.plan.root)
    families = {key: ids for key, ids in copies.items() if len(ids) > 1}
    if not families:
        return None
    expanded = ValidatedPlan(replace(source.snapshot, plan=replace(source.snapshot.plan, nodes=tuple(rebuilt), root=root)))
    return _Expansion(source, template, expanded, families, work_limit)


def _match_expansion(left, right):
    if any(v.snapshot.stage_graph is not None or v.snapshot.plan.subplans
           or any(isinstance(n, LateralApply) for n in v.snapshot.plan.nodes) for v in (left, right)):
        return None
    a, b = _template_size(left), _template_size(right)
    if a == b:
        return None
    source, template = (left, right) if a < b else (right, left)
    ports = [k for node in source.snapshot.plan.nodes for k in plan_node_inputs(node)]
    if len(ports) == len(set(ports)):
        return None
    return _expanded(source, template)


def shared_subtree_observation(left, right, bound):
    """Match the completely checked expansion, keeping choices and errors at their sites."""
    try:
        match = _match_expansion(left, right)
        if match is not None and _copyable_nodes(
                analyze_validated(match.expanded), bound, match.copies.values(), match.work_limit):
            return projected_observation(match.expanded, match.template, require_layout_change=False)
    except (_OutsideExpansion, AnalysisError, SnapshotError, RecursionError):
        pass
    return None


def _replayable_input(node, stable_group):
    """Only copy complete reads and deterministic operations on the same rows."""
    if isinstance(node, Scan):
        return node.pushed_limit is None and node.predicate is None
    if isinstance(node, Filter) or isinstance(node, Join) and node.kind in {"inner", "left", "cross"}:
        return _total_probe_expression(node.predicate, decimal_arithmetic=True)
    if isinstance(node, Project):
        return _pure_project(node, _total_at_site)
    if isinstance(node, UnionAll):
        return not node.ordered
    if isinstance(node, Aggregate):
        return (node.phase == "undefined" and not node.distinct_all
                and all(not t.unwrap and not t.distinct for t in node.aggregates)
                and stable_group(node.id))
    return False


def shared_input_inclusion(before, after, ordered, row_bound):
    """Replay a shared scan order at every copy, without claiming the converse.

    Replay each closed producer with the same input visits and group
    enumeration. Its subtotals must be stable at the requested bound.
    The reverse direction would need a single execution explaining
    *all* independent copies seen by the downstream reductions.
    """
    try:
        match = _match_expansion(before, after)
        if match is None:
            return None
        context = analyze_validated(match.source)
        nodes = context.nodes
        stable_group = order_independent_groups(context, row_bound, match.work_limit)
        for key in match.copies:
            if not _replayable_input(nodes[key], stable_group) or any(
                    child not in match.copies for child in plan_node_inputs(nodes[key])):
                return None
        ports = Counter(k for n in nodes.values() for k in plan_node_inputs(n))
        producers = [{"node": key, "copies": len(ids)} for key, ids in sorted(match.copies.items()) if ports[key] > 1]
        if not producers:
            return None
        kind = projected_observation(match.expanded, match.template, require_layout_change=False, preserve_traits=True)
        if kind is None or ordered and kind != "sequence":
            return None
        source, target = ("before", "after") if match.source is before else ("after", "before")
        return {
            "proof_method": ReportMethod.SHARED_REPLAY.code,
            "observation_kind": "sequence" if ordered else "bag",
            "from": source, "to": target, "shared_inputs": producers,
            "claim": f"Every outcome possible {source} the rewrite is also possible {target} it. "
                     "The reverse direction is unproved.",
        }
    except (_OutsideExpansion, AnalysisError, SnapshotError, RecursionError):
        return None
