"""Prove a logical comparison under explicit premises or project independent columns.

The observation fixes bag or sequence semantics. Input assumptions refer
to the before plan. Schedule assumptions relate both plans. A projection
proves only the reported tuple of positions. A physical result also has to
justify its stage fold before it can use the projection check.
"""

from __future__ import annotations

from dataclasses import replace

from .admission import admit_bundle, admit_pair, validate_transformation
from .aggregate_inputs import aggregate_groups, moment_requirements
from .analysis import ValidatedPlan, analyze_validated
from .bounds import as_table_bounds, validate_group_limit
from .errors import VerificationError
from .ir import (
    Aggregate, ExistsSubplan, Expr, Project, Projection, ResultObservation, SnapshotError, _plan_descendants,
)
from .methods import Method, ReportMethod


def _visible_group_input(validated):
    """Expose the bag consumed by a final group, aligned by result positions."""
    from .integral_average import integral_average_input
    from .types import INTEGER_TYPES

    snapshot = validated.snapshot
    plan = snapshot.plan
    nodes = plan.node_map()
    if any(not isinstance(s, ExistsSubplan) or s.bound_body for s in plan.subplans):
        return None
    fields = plan.output
    group = nodes[plan.root]
    while isinstance(group, Project):
        if group.logical_window or any(c.expression.kind != "column" or c.error_on_null or c.require_total
                                       or c.require_at_most_one is not None for c in group.columns):
            return None
        columns = {c.output: c.expression.column for c in group.columns}
        fields = tuple(columns[name] for name in fields)
        group = nodes[group.input]
        if not set(fields) <= validated.schemas[group.id].keys():
            return None
    if (not isinstance(group, Aggregate) or group.phase != "undefined" or not group.keys or group.distinct_all
            or not any(integral_average_input(t) for t in group.aggregates)
            or set(fields) != set(validated.schemas[group.id])):
        return None

    # Every grouping key is visible. Repeating an output just repeats its
    # argument, so sharing two identical counts cannot change the comparison.
    traits = {t.output: t for t in group.aggregates}
    layout, arguments = [], []
    for output, name in zip(plan.output, fields):
        trait = traits.get(name)
        argument = trait.input if trait else name
        kind = validated.schemas[group.input][argument].type
        if trait is not None:
            average = integral_average_input(trait) and argument in group.keys
            exact = trait.state is None and (
                trait.function == "count" or trait.function in {"sum", "min", "max"} and kind in INTEGER_TYPES)
            if trait.unwrap or trait.distinct or not (average or exact):
                return None
        layout.append((kind, replace(trait, input="", output="") if trait else None))
        if kind != "Void":
            arguments.append(Projection(output, Expr("column", column=argument)))
    # COUNT(*) depends on multiplicity alone. Remove its private Void
    # literals, which cannot flow through a result projection.
    source = nodes[group.input]
    if isinstance(source, Project):
        nodes[source.id] = replace(source, columns=tuple(c for c in source.columns if c.expression.kind != "void"))
    nodes[group.id] = Project(group.id, group.input, tuple(arguments), False)
    keep = set(_plan_descendants(nodes, group.id))
    for sub in plan.subplans:
        if not set(sub.consumers) <= keep:
            return None
        keep.update(_plan_descendants(nodes, sub.root))
    prefix = replace(plan, nodes=tuple(n for k, n in nodes.items() if k in keep),
                     root=group.id, output=tuple(c.output for c in arguments))
    try:
        return layout, ValidatedPlan(replace(snapshot, plan=prefix, semantic_mode=None, unordered_result=True))
    except SnapshotError:
        return None


def _same_visible_group_inputs(left, right, row_bound):
    """Compare the complete input bags before assuming stability of the visible averages."""
    from .logical_congruence import proven_observation
    from .subquery_congruence import correlated_bag_observation

    lhs, rhs = _visible_group_input(left), _visible_group_input(right)
    if lhs is None or rhs is None or lhs[0] != rhs[0]:
        return False
    a, b = lhs[1], rhs[1]
    return (proven_observation(a.snapshot, b.snapshot, before_evaluation=True, row_bound=row_bound,
                               schemas=(a.schemas, b.schemas), preserve_scan_order=False) is not None
            or correlated_bag_observation(a, b, row_bound) is not None)


def _validated_logical_pair(before, after, observation, row_bound):
    if before.stage_graph is not None or after.stage_graph is not None:
        raise VerificationError("input conditions on a transformation pair require logical plans")
    if isinstance(observation, ResultObservation):
        left, right = admit_pair(before, after, row_bound, observation)
        ordered = observation.ordered
    else:
        left, right, anchor = validate_transformation(before, after, observation, row_bound)
        ordered = analyze_validated(anchor).logical_result_ordered()
    return left, right, ordered


def verify_logical_concat_inputs(before, after, observation, row_bound):
    """Check a full logical result subject to byte bounds on eligible before rows."""
    from .logical_congruence import proven_observation
    from .physical_congruence import logical_concat_observation

    left, right, ordered = _validated_logical_pair(before, after, observation, row_bound)
    kind = "sequence" if ordered else "bag"
    mode = left.snapshot.semantic_mode
    direct = proven_observation(left.snapshot, right.snapshot, before_evaluation=True, row_bound=row_bound,
                                schemas=(left.schemas, right.schemas), preserve_scan_order=False)
    if direct == "sequence" or direct == "bag" and not ordered:
        return True, [], kind, mode
    proof = logical_concat_observation(left, right, row_bound, allow_condition=True)
    if proof is not None and (proof[0] == "sequence" or not ordered):
        return True, proof[1], kind, mode
    return False, [], kind, mode


def concat_limits(terms, bound):
    """Propose source byte limits for a fresh proof of the complete comparison."""
    from .types import MAX_STORED_TEXT_BYTES

    limits = as_table_bounds(bound)
    caps = dict(limits.text_byte_limits)
    for term in terms:
        source = term.get("source_utf8_row")
        if not source or not source["columns"]:
            return None
        # Split the budget by occurrence, including repeated arguments. Assign
        # the remaining bytes in argument order so a one-byte excess only
        # restricts one field. The recheck also accounts for NULL fallbacks.
        width, extra = divmod(term["max_bytes"] - term["literal_bytes"], len(source["columns"]))
        if width < 0:
            return None
        for i, column in enumerate(source["columns"]):
            field = source["table"], column
            proposed = width + (i < extra)
            if proposed < min(MAX_STORED_TEXT_BYTES, caps.get(field, MAX_STORED_TEXT_BYTES)):
                caps[field] = proposed
    return replace(limits, text_byte_limits=caps) if caps != limits.text_byte_limits else None


def concat_limit_diagnostic(before, after, observation, row_bound):
    """Return a conditional result only when the original pair proves under a named byte premise."""
    from .bounds import bound_json
    from .stages import TASKS

    if before.stage_graph is not None or after.stage_graph is not None:
        return None
    if not any(c.expression.kind == "text_call" and c.expression.fingerprint == "Concat"
               for n in before.plan.nodes if isinstance(n, Project) for c in n.columns):
        return None
    try:
        proved, inputs, kind, mode = verify_logical_concat_inputs(before, after, observation, row_bound)
    except ValueError:
        return None
    if not proved or not inputs:
        return None
    return {
        "status": "UNKNOWN", **bound_json(row_bound), "task_bound": TASKS, "observation_kind": kind,
        **({"semantic_mode": mode} if mode is not None else {}),
        "reason": "cannot prove every Concat input fits the byte limit or is evaluated before rows are discarded",
        "conditional_proof": {
            "status": "VERIFIED_BOUNDED_CONDITIONAL", "proof_method": Method.CHECKED_CONCAT.code,
            "input_condition": "concat_row_bytes_v1", "before_concat_inputs": inputs,
        },
    }


def logical_aggregate_pair(before, after, observation, row_bound, *, stable_avg_union):
    left, right, ordered = _validated_logical_pair(before, after, observation, row_bound)
    a, b, order = _aggregate_bags(left, right, stable_avg_union=stable_avg_union)
    return left.snapshot, a, b, ordered, order


def _aggregate_bags(left, right, *, stable_avg_union):
    from .terminal_order import logical_terminal

    # Equal bags admit the same tie-respecting sequences. Slice each
    # matched sequence at the same two positions, even within a tie.
    a, b = (logical_terminal(side, stable_avg_union=stable_avg_union, allow_offset=True)
            for side in (left, right))
    if a and b and (a.order, a.start, a.limit) == (b.order, b.start, b.limit):
        return a.bag, b.bag, a.order
    return left, right, ()


def _projection_report(left, right, ordered, order, row_bound, *, method=Method.REDUCTION_PROJECTION.code):
    from .reduction_projection import independent_projection, leading_key_projection

    indices = None
    if order or not ordered:
        indices = independent_projection((left, right), row_bound, order, require_all=False)
    if not indices and not order:
        indices = leading_key_projection((left, right), row_bound, require_all=False)
    if not indices:
        return None
    fields = left.snapshot.plan.output
    return {"positions": indices, "columns": [fields[i] for i in indices],
            "observation_kind": "sequence" if ordered else "bag", "proof_method": method}


def endpoint_reduction_projection(pairs, row_bound):
    """Reprove one projected result on the original domain, including physical routing."""
    from .physical_congruence import _logical_endpoint
    from .reduction_projection import has_reduction
    from .some_reduction import staged_some

    # A different result can turn the whole buffered query into an error.
    if len(pairs) != 1:
        return None
    (before, after), = admit_bundle(pairs, row_bound).roots
    if staged_some(after.snapshot) or not has_reduction((before, after)):
        return None
    # Only use the direct stage fold. It checks placement, partial/final
    # pairs and local prefixes. It does not establish arithmetic stability.
    candidate = _logical_endpoint(after.snapshot, after.schemas, row_bound=row_bound)
    if candidate is None:
        return None
    folded = ValidatedPlan(candidate)
    if folded.output_schema != after.output_schema:
        return None
    ordered = analyze_validated(before).logical_result_ordered()
    analyze_validated(after)
    if analyze_validated(folded).logical_result_ordered() != ordered:
        return None
    # Prove the surviving tuple without matching scan or merge schedules.
    left, right, order = _aggregate_bags(before, folded, stable_avg_union=False)
    return _projection_report(left, right, ordered, order, row_bound, method=ReportMethod.PHYSICAL_PROJECTION.code)


def logical_reduction_projection(before, after, observation, row_bound):
    """Prove a joint projection at the requested bound, without a schedule premise."""
    _, left, right, ordered, order = logical_aggregate_pair(
        before, after, observation, row_bound, stable_avg_union=False)
    return _projection_report(left, right, ordered, order, row_bound)


def verify_logical_reduction_schedules(before, after, observation, row_bound):
    """Compare possible logical results under a common domain of joint schedules."""
    _, left, right, ordered, order = logical_aggregate_pair(
        before, after, observation, row_bound, stable_avg_union=True)
    projection = _projection_report(left, right, ordered, order, row_bound)
    sites = _matched_reductions(left, right, ordered, order, row_bound)
    return sites, "sequence" if ordered else "bag", left.snapshot.semantic_mode, projection


def _matched_reductions(left, right, ordered, order, row_bound):
    from .double_reductions import match_double_groups
    from .logical_congruence import joint_reduction_observation

    if (order or not ordered) and (groups := match_double_groups(left, right, row_bound)) is not None:
        a, b = (matched.group for matched in groups)
        traits = [{"before": t.output, "after": u.output, "function": t.function, "distinct": t.distinct}
                  for t, u in zip(a.aggregates, b.aggregates, strict=True)]
        return [{"before": a.id, "after": b.id, "uses": 1, "double_group_traits": traits}]
    proof = joint_reduction_observation(left, right, row_bound)
    if proof is not None and (proof[0] == "sequence" or order or not ordered):
        return proof[1]
    # A final, fully visible group can instead expose all its arguments
    # together as one projected relation. This also covers EXISTS rewrites.
    if left.snapshot.semantic_mode is not None and (order or not ordered):
        sites = []
        for side in (left, right):
            inputs = moment_requirements(side.snapshot, True)
            ids = {i["node"] for i in inputs}
            if len(ids) != 1 or any(i["argument"] not in i["keys"] for i in inputs):
                return []
            sites.append(ids.pop())
        if _same_visible_group_inputs(left, right, row_bound):
            return [{"before": sites[0], "after": sites[1], "uses": 1}]
    return []


def reduction_schedule_condition(sites=()):
    """Keep the premise identical in the standalone and nested reports."""
    scope = "logical_pair_with_matching_reduction_schedules"
    if sites and "double_group_traits" in sites[0]:
        return {
            "scope": scope, "schedule_condition": "joint_double_reduction_schedules_v1",
            "assumption": "For each input the plans admit the same nonempty set of joint choices "
                          "across all groups and traits. Match DISTINCT representatives, ordered "
                          "reduction trees over contributing values after expanding partial states, "
                          "operand order, Welford updates and merges, and winners of tied extrema. "
                          "Preserve correlations between choices and all uses of each result.",
            "claim": "Equality of possible results under this assumption. Independent runs can differ.",
        }
    return {
        "scope": scope, "schedule_condition": "joint_reduction_schedules_v1",
        "assumption": "Both plans allow the same joint visits, flushes and merges on matched input tuples. "
                      "All traits share each visit and use deterministic state transitions. "
                      "All consumers share a site's result.",
        "claim": "Equality of possible results. Independent runs can round or overflow differently.",
    }


def explain_logical_reductions(report, before, after, observation, row_bound):
    """Save independent fields first, even if the optional schedule check times out."""
    from .reduction_projection import has_reduction
    from .shared_subtrees import shared_input_inclusion

    left, right, ordered = _validated_logical_pair(before, after, observation, row_bound)
    if not has_reduction((left, right)):
        return
    if inclusion := shared_input_inclusion(left, right, ordered, row_bound):
        report["outcome_inclusion"] = inclusion
    left, right, order = _aggregate_bags(left, right, stable_avg_union=False)
    if projection := _projection_report(left, right, ordered, order, row_bound):
        report["schedule_independent_projection"] = projection
    if "conditional_proof" in report:
        return
    # A matched schedule fixes the means used to order a UNION ALL.
    # The independent projection above cannot assume matching means.
    if not order and left.snapshot.semantic_mode is not None:
        left, right, order = _aggregate_bags(left, right, stable_avg_union=True)
    if sites := _matched_reductions(left, right, ordered, order, row_bound):
        proof = {
            **reduction_schedule_condition(sites), "matched_reductions": sites,
            "status": "VERIFIED_BOUNDED_CONDITIONAL", "proof_method": ReportMethod.REDUCTION_SCHEDULES.code,
            "observation_kind": "sequence" if ordered else "bag",
        }
        if left.snapshot.semantic_mode is not None:
            proof["input_semantic_mode"] = left.snapshot.semantic_mode
        report["conditional_proof"] = proof


def verify_logical_aggregate_inputs(before, after, observation, row_bound, *, group_limit=None, include_deviation=False):
    """Check a logical pair under premises on the before plan, independent of the observation anchor."""
    from .logical_congruence import proven_observation
    from .split_aggregate import split_aggregate_observation

    if group_limit is not None:
        validate_group_limit(group_limit)
    before, left, right, ordered, order = logical_aggregate_pair(
        before, after, observation, row_bound, stable_avg_union=group_limit is None)

    def sufficient(kind):
        return kind == "sequence" or kind == "bag" and (bool(order) or not ordered)

    def prove(**conditions):
        return sufficient(proven_observation(
            left.snapshot, right.snapshot, before_evaluation=True, row_bound=row_bound,
            schemas=(left.schemas, right.schemas), match_scalar_errors=True, **conditions))

    if group_limit is not None:
        inputs = aggregate_groups(before)
        proved = prove(initial_group_limit=group_limit)
    else:
        inputs = []
        proved = prove()
        split = any(isinstance(n, Aggregate) and n.phase == "final"
                    for side in (left, right) for n in side.snapshot.plan.nodes)
        if not proved and split:
            proved = sufficient(split_aggregate_observation(left, right, row_bound))
        if not proved and before.semantic_mode is not None:
            inputs = moment_requirements(before, include_deviation)
            proved = bool(inputs) and prove(exact_avg_inputs=not include_deviation, exact_moment_inputs=include_deviation)
            if (not proved and (order or not ordered) and inputs
                    and all(t["argument"] in t["keys"] for t in inputs)):
                proved = _same_visible_group_inputs(left, right, row_bound)
            if not proved and split:
                # Name the original inputs, not the synthetic merged node.
                # Check all leaves with the same keys together, across partials.
                inputs = moment_requirements(before, include_deviation, include_partial=True)
                proved = bool(inputs) and sufficient(split_aggregate_observation(
                    left, right, row_bound, exact_avg_inputs=True))
    return proved, inputs, "sequence" if ordered else "bag", before.semantic_mode
