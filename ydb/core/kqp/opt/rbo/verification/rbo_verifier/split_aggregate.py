"""Recognize independent aggregate columns split over the same logical input bag."""

from collections import defaultdict
from dataclasses import replace

from .aggregate_inputs import direct_scan_group_bound, fold_argument_deduplication, stable_double_reduction
from .aggregate_stability import AggregateFacts, stable_aggregate
from .analysis import AnalysisError, ValidatedPlan, analyze_validated
from .integral_average import integral_average_input
from .ir import Aggregate, Expr, Filter, Project, Projection, Scan, SnapshotError, UnionAll, _total_probe_expression, plan_node_inputs
from .logical_congruence import _padded_column, proven_observation
from .scan_matching import filtered_scan, rename_predicate
from .types import DOUBLE, INTEGER_TYPES, is_exact_group_type


class _OutsideSplit(Exception):
    pass


def _combined_trait(start, end, grouped):
    # Each non-padding column has exactly one producer per group. With
    # no keys, empty input produces no partial and the final still emits
    # a row. Only a COUNT needs the explicit empty-sum default of zero.
    count = start.function == "count"
    if (start.unwrap or end.distinct or start.output_type != end.output_type
            or end.function != ("sum" if count else start.function)
            or not end.output_nullable or end.unwrap != (count and not grouped)
            or (count and start.output_nullable)):
        raise _OutsideSplit
    if start.function == "avg":
        if (not start.state or start.state.kind not in {"decimal", "integral_double_v1", "binary64_average_v1"}
                or start.state != end.state):
            raise _OutsideSplit
    elif (start.function not in {"count", "min", "max", "sum"} or start.state or end.state
          or (count and start.output_type != "Uint64")
          or (start.distinct and not count and start.output_type not in INTEGER_TYPES and not start.binary64_reduction)):
        raise _OutsideSplit
    return replace(start, output=end.output, output_nullable=start.output_nullable or (not grouped and not count))


def _padded_partial(arm, union, final, take):
    pad = take(arm.node, Project)
    if pad.logical_window or any(c.error_on_null or c.require_total or c.require_at_most_one is not None
                                 for c in pad.columns):
        raise _OutsideSplit
    values = {c.output: _padded_column(c.expression) for c in pad.columns}
    if None in values.values():
        raise _OutsideSplit
    lanes = dict(zip(union.output, (values[c] for c in arm.columns)))
    partial = take(pad.input, Aggregate)
    if (partial.phase != "intermediate" or partial.distinct_all or not partial.aggregates
            or any(t.distinct for t in partial.aggregates)
            or tuple(lanes[k] for k in final.keys) != tuple(Expr("column", column=k) for k in partial.keys)):
        raise _OutsideSplit
    return partial, lanes


def _contributions(partial, lanes, final):
    """Match every partial exactly once to a final input, skipping literal NULLs."""
    starts = {t.output: t for t in partial.aggregates}
    for end in final.aggregates:
        lane = lanes[end.input]
        if lane.kind == "null":
            continue
        start = starts.pop(lane.column, None)
        if start is None:
            raise _OutsideSplit
        yield _combined_trait(start, end, bool(final.keys))
    if starts:
        raise _OutsideSplit


def order_insensitive_split_arms(context, union: UnionAll) -> dict[str, Aggregate]:
    """Map private union arms to the final group that absorbs their order.

    Keep the original reduction trees. Permuting an arm with only counts,
    integer sums or exact extrema preserves each of its final results.
    Its rows contribute only NULLs to the other accumulators, which can
    retain their exact visits, flushes and merge order. The caller must
    still check uses of the resulting groups.
    """
    parents = context.parents[union.id]
    if union.ordered or len(parents) != 1:
        return {}
    final = context.nodes[next(iter(parents))]
    if (not isinstance(final, Aggregate) or final.phase != "final" or final.distinct_all
            or any(context.schemas[union.id][key].type == DOUBLE for key in final.keys)):
        return {}
    seen = set()

    def take(name, kind):
        node = context.nodes[name]
        if not isinstance(node, kind) or name in seen or len(context.parents[name]) != 1:
            raise _OutsideSplit
        seen.add(name)
        return node

    owners = set()
    insensitive = {}
    unknown = AggregateFacts(finite_sum_bound=None, units=None)
    try:
        for arm in union.inputs:
            partial, lanes = _padded_partial(arm, union, final, take)
            stable = True
            for trait in _contributions(partial, lanes, final):
                if trait.output in owners:
                    return {}
                owners.add(trait.output)
                if not stable_aggregate(trait, None, unknown):
                    stable = False
            if stable:
                insensitive[arm.node] = final
    except _OutsideSplit:
        return {}
    return insensitive if len(owners) == len(final.aggregates) else {}


def _merge_arm(arm, union, final, nodes, take, merged, arm_input):
    partial, lanes = _padded_partial(arm, union, final, take)

    # Fold deduplication only for a single reduction on that exact value.
    # Independent lanes must retain their own multiplicities.
    folded = fold_argument_deduplication(partial, nodes, split_double=True)
    if folded is not partial:
        take(partial.input, Aggregate)
    source, inputs = arm_input(folded.input)
    domain = source, tuple(inputs[k] for k in folded.keys)
    for trait in _contributions(folded, lanes, final):
        if trait.output in merged:
            raise _OutsideSplit
        merged[trait.output] = replace(trait, input=inputs[trait.input])
    return domain


def _group_consumer(project, final, keys, merged):
    """Rebind the private group's keys, preserving every observed expression."""
    names = dict(zip(final.keys, keys, strict=True))
    if all(t.output_nullable for t in merged.values()):
        # No required result needs an unwrap. The first consumer can
        # already be the result projection or compute a NULL test.
        if any(c.error_on_null or c.require_total or c.require_at_most_one is not None
               or not _total_probe_expression(c.expression) for c in project.columns):
            raise _OutsideSplit
        names.update({k: k for k in merged})
        return replace(project, columns=tuple(
            replace(c, expression=rename_predicate(c.expression, names)) for c in project.columns))

    # A required lane has a non-NULL producer in every group. Only
    # remove the generated unwraps for exactly those lanes.
    expected = {
        name: Projection(name, Expr("column", column=name),
                         error_on_null=not trait.output_nullable, require_total=not trait.output_nullable)
        for name, trait in merged.items()
    }
    expected.update({k: Projection(k, Expr("column", column=k)) for k in final.keys})
    if {c.output: c for c in project.columns} != expected:
        raise _OutsideSplit
    return replace(project, columns=tuple(
        Projection(c.output, Expr("column", column=names.get(c.output, c.output))) for c in project.columns))


def _collapse(validated):
    snapshot = validated.snapshot
    plan = snapshot.plan
    finals = [n for n in plan.nodes if isinstance(n, Aggregate) and n.phase == "final"]
    if not finals:
        return validated
    nodes = plan.node_map()
    parents = defaultdict(list)
    for n in plan.nodes:
        for child in plan_node_inputs(n):
            parents[child].append(n)
    protected = {plan.root}
    for sub in plan.subplans:
        protected.add(sub.root)
        protected.update(sub.consumers)
    removed = set()
    changed = {}

    def take(name, kind):
        node = nodes[name]
        if (not isinstance(node, kind) or name in protected or len(parents[name]) != 1
                or name in removed or name in changed):
            raise _OutsideSplit
        removed.add(name)
        return node

    def arm_input(key):
        nonlocal primary
        # A redundant copy can disappear independently on any arm.
        aliases = None if isinstance(nodes[key], (Scan, Filter)) else take(key, Project)
        if aliases is not None and (aliases.logical_window or any(
                c.expression.kind not in {"column", "void"} or c.error_on_null or c.require_total
                or c.require_at_most_one is not None for c in aliases.columns)):
            raise _OutsideSplit
        source_node = nodes[aliases.input] if aliases else nodes[key]
        scan, filters = filtered_scan(source_node, nodes)
        if (scan is not None and scan.pushed_limit is None and scan.predicate is None
                and (not filters or snapshot.stage_graph is None)
                and all(len(parents[n.id]) == 1 and n.id not in protected for n in (scan, *filters))):
            # Keep one read, its filters and its map, including the Void
            # marker. Compare every copied predicate on the stored fields
            # before using one arm's rows to stand for all the others.
            stored = {c.output: c.source for c in scan.columns}
            signature = scan.table, scan.storage, tuple(rename_predicate(f.predicate, stored) for f in filters)
            fields = stored if aliases is None else {
                c.output: None if c.expression.kind == "void" else stored[c.expression.column] for c in aliases.columns}
            if primary is None:
                primary = signature, key, {v: k for k, v in fields.items()}
                removed.discard(key)
            else:
                for f in filters:
                    take(f.id, Filter)
                take(scan.id, Scan)
            first, source, names = primary
            if first != signature or any(v not in names for v in fields.values()):
                raise _OutsideSplit
            return source, {k: names[v] for k, v in fields.items()}
        if aliases is None:
            if not isinstance(source_node, Scan) or scan.pushed_limit is not None or scan.predicate is not None:
                raise _OutsideSplit
            return key, {k: k for k in validated.schemas[key]}
        if any(c.expression.kind != "column" for c in aliases.columns):
            raise _OutsideSplit
        return aliases.input, {c.output: c.expression.column for c in aliases.columns}

    for final in finals:
        union = take(final.input, UnionAll)
        if union.ordered or final.distinct_all or not final.aggregates:
            raise _OutsideSplit
        grouped = bool(final.keys)
        common = None
        merged = {}
        primary = None
        for arm in union.inputs:
            domain = _merge_arm(arm, union, final, nodes, take, merged, arm_input)
            if common is not None and common != domain:
                raise _OutsideSplit
            common = domain
        if common is None or len(merged) != len(final.aggregates):
            raise _OutsideSplit
        source, keys = common
        changed[final.id] = replace(final, input=source, keys=keys, phase="undefined",
                                    aggregates=tuple(merged[t.output] for t in final.aggregates))
        if grouped:
            if final.id in protected or len(parents[final.id]) != 1:
                raise _OutsideSplit
            project, = parents[final.id]
            if (not isinstance(project, Project) or project.logical_window or project.id in removed
                    or project.id in changed or any(project.id in sub.consumers for sub in plan.subplans)):
                raise _OutsideSplit
            changed[project.id] = _group_consumer(project, final, keys, merged)

    candidate = ValidatedPlan(replace(snapshot, plan=replace(
        plan, nodes=tuple(changed.get(n.id, n) for n in plan.nodes if n.id not in removed))))
    for name in changed:
        if isinstance(nodes[name], Aggregate) and nodes[name].keys:
            continue  # private input to the checked projection
        if validated.schemas[name] != candidate.schemas[name]:
            raise _OutsideSplit
    analyze_validated(validated)
    return candidate


def collapse_for_bag_proof(validated: ValidatedPlan) -> ValidatedPlan | None:
    """Expose the input bag of each aggregate, never its visitation order.

    Every retained reduction still needs a stability proof. Discarding an
    unobserved one also requires checking its errors and NULL behavior.
    """
    if validated.snapshot.stage_graph is not None:
        return None
    try:
        return _collapse(validated)
    except (_OutsideSplit, SnapshotError, AnalysisError):
        return None


def split_unwraps_total(validated):
    """Certify only the unwraps removed by the grouped split recognizer.

    The caller keeps both original reduction trees. The unique non-padding
    producer per group establishes presence regardless of rounding order.
    """
    try:
        candidate = _collapse(validated)
    except (_OutsideSplit, SnapshotError, AnalysisError):
        return False
    return candidate is not validated and not any(
        p.error_on_null or p.require_total or p.require_at_most_one is not None
        for node in candidate.snapshot.plan.nodes if isinstance(node, Project) for p in node.columns)


def _has_binary64_partials(plan):
    return any(isinstance(n, Aggregate) and n.phase == "intermediate"
               and any(plan.schemas[n.input][t.input].type == DOUBLE or integral_average_input(t)
                       for t in n.aggregates)
               for n in plan.snapshot.plan.nodes)


def _stable_split(original, collapsed, bound):
    """Prove every reconstructed group insensitive to set visits, flushes and final merges."""
    if original is collapsed:
        return True
    snapshot = collapsed.snapshot
    if snapshot.plan.subplans:
        return False
    nodes = snapshot.plan.node_map()
    for final in original.snapshot.plan.nodes:
        if not isinstance(final, Aggregate) or final.phase != "final":
            continue
        group = nodes[final.id]
        schema = collapsed.schemas[group.input]
        if any(not is_exact_group_type(schema[key].type) for key in group.keys):
            return False
        rows = direct_scan_group_bound(group, snapshot, nodes, bound)
        if rows is None:
            return False
        source = nodes[group.input]
        for trait in group.aggregates:
            if trait.function == "count" or trait.output_type in INTEGER_TYPES:
                continue
            if not (trait.binary64_reduction or integral_average_input(trait, allow_distinct=True)):
                return False
            if not stable_double_reduction(source, trait, nodes, distinct=trait.distinct, max_rows=rows):
                return False
    return True


def split_aggregate_observation(before, after, row_bound, *, exact_avg_inputs=False):
    """Prove the normalized bags, including aggregate bounds on both sides."""
    left, right = collapse_for_bag_proof(before), collapse_for_bag_proof(after)
    if left is None or right is None:
        return None
    if left is before and right is after:
        return None
    if ((_has_binary64_partials(before) or _has_binary64_partials(after))
            and _stable_split(before, left, row_bound) and _stable_split(after, right, row_bound)):
        from .projection_congruence import projected_observation
        result = projected_observation(left, right, require_layout_change=False)
        if result == "bag":
            return result
    # A two-phase AVG may regroup partial sums. Require a proof independent
    # of visitation order, even when both inputs are the very same scan.
    # For the optional stability premise, _merge_arm preserves the full
    # input group of each AVG, tracing keys and argument through aliases.
    # Deduplication preserves the value set, but cannot preserve visitation
    # order. Integral AVG therefore needs the full rounding stability check.
    return proven_observation(left.snapshot, right.snapshot, before_evaluation=True,
                              row_bound=row_bound, schemas=(left.schemas, right.schemas), preserve_scan_order=False,
                              exact_avg_inputs=exact_avg_inputs)
