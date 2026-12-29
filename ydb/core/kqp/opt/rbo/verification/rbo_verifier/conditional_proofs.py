"""Prove a logical comparison under explicit premises or project independent columns.

The observation fixes bag or sequence semantics. Input assumptions refer
to the before plan. Schedule assumptions relate both plans. A projection
proves only the reported tuple of positions. A physical result also has to
justify its stage fold before it can use the projection check.
"""

from __future__ import annotations

from dataclasses import dataclass, replace
from functools import cached_property
from typing import NamedTuple

from .admission import admit_bundle, admit_pair, validate_transformation
from .aggregate_inputs import aggregate_groups, moment_requirements
from .analysis import ValidatedPlan, analyze_validated
from .bounds import RowBound, as_table_bounds
from .conditions import DOUBLE_SCHEDULES, REDUCTION_SCHEDULES, Condition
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


@dataclass(frozen=True, slots=True)
class LogicalInputs:
    """The rule that matched, its before-plan inputs and the original observation."""

    condition: Condition
    method: Method | ReportMethod | None
    inputs: list[dict]
    observation: str
    semantic_mode: str | None

    @property
    def proved(self) -> bool:
        return self.method is not None

    def initial_slot(self) -> dict:
        # The CSV checker consumes the left plan. The observation anchor
        # supplies neither the group keys nor the argument histogram.
        return {"result_ordinal": 0, "proved": self.proved, self.condition.initial_field: self.inputs}


def verify_logical_inputs(
    before, after, observation, row_bound: RowBound, condition: Condition, *, group_limit: int | None = None,
) -> LogicalInputs:
    """Check a full logical result subject to conditions on the before plan."""
    if not isinstance(condition, Condition) or not condition.accepts_pair or condition is Condition.SCHEDULE:
        raise VerificationError("expected an input condition on a logical pair")
    condition.validate_limit(group_limit)
    left, right, ordered = _validated_logical_pair(before, after, observation, row_bound)
    if condition is Condition.CONCAT:
        method, inputs = _concat_inputs(left, right, ordered, row_bound)
    else:
        method, inputs = _aggregate_inputs(left, right, ordered, row_bound, condition, group_limit)
    return LogicalInputs(condition, method, inputs, "sequence" if ordered else "bag", left.snapshot.semantic_mode)


def _concat_inputs(left, right, ordered, row_bound):
    from .logical_congruence import proven_observation
    from .physical_congruence import logical_concat_observation

    direct = proven_observation(left.snapshot, right.snapshot, before_evaluation=True, row_bound=row_bound,
                                schemas=(left.schemas, right.schemas), preserve_scan_order=False)
    if direct == "sequence" or direct == "bag" and not ordered:
        return Method.BAG, []
    proof = logical_concat_observation(left, right, row_bound, allow_condition=True)
    if proof is not None and (proof[0] == "sequence" or proof[0] == "bag" and not ordered):
        return Method.CHECKED_CONCAT, proof[1]
    return None, []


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
        check = verify_logical_inputs(before, after, observation, row_bound, Condition.CONCAT)
    except ValueError:
        return None
    if check.method is None or not check.inputs:
        return None
    return {
        "status": "UNKNOWN", **bound_json(row_bound), "task_bound": TASKS, "observation_kind": check.observation,
        **({"semantic_mode": check.semantic_mode} if check.semantic_mode is not None else {}),
        "reason": "cannot prove every Concat input fits the byte limit or is evaluated before rows are discarded",
        "conditional_proof": {
            "status": "VERIFIED_BOUNDED_CONDITIONAL", "proof_method": check.method.code,
            "assumptions": check.condition.assumptions(pair=True),
            **check.condition.input_metadata(), check.condition.pair_field: check.inputs,
        },
    }


class _Bags(NamedTuple):
    left: ValidatedPlan
    right: ValidatedPlan
    order: tuple[tuple[int, bool, bool], ...]


@dataclass(frozen=True)
class ReductionCheck:
    """Compare reductions without letting a schedule premise justify a projection."""

    left: ValidatedPlan
    right: ValidatedPlan
    ordered: bool
    row_bound: RowBound

    @cached_property
    def bags(self) -> _Bags:
        # Keep sorts on rounded means. Only exact sort keys may be removed.
        return _aggregate_bags(self.left, self.right, stable_avg_union=False)

    @property
    def observation(self) -> str:
        return "sequence" if self.ordered else "bag"

    def prove_projection(self) -> dict | None:
        """Compare only positions jointly independent of reduction choices."""
        left, right, order = self.bags
        return _projection_report(left, right, self.ordered, order, self.row_bound)

    def schedule_proof(self) -> dict | None:
        """Return a conditional result only if every joint choice can be matched."""
        left, right, order = self.bags
        mode = left.snapshot.semantic_mode
        if not order and mode is not None:
            # Matching choices fixes the means used to order a UNION ALL.
            # Only the conditional obligation may rely on that fact.
            left, right, order = _aggregate_bags(left, right, stable_avg_union=True)
        sites = _matched_reductions(left, right, self.ordered, order, self.row_bound)
        if not sites:
            return None
        proof = {
            **reduction_schedule_condition(sites), "matched_reductions": sites,
            "status": "VERIFIED_BOUNDED_CONDITIONAL", "proof_method": ReportMethod.REDUCTION_SCHEDULES.code,
            "observation_kind": self.observation,
        }
        proof["assumptions"] = Condition.SCHEDULE.assumptions(pair=True, schedule=proof["schedule_condition"])
        if mode is not None:
            proof["input_semantic_mode"] = mode
        return proof


def logical_reductions(before, after, observation, row_bound) -> ReductionCheck:
    left, right, ordered = _validated_logical_pair(before, after, observation, row_bound)
    return ReductionCheck(left, right, ordered, row_bound)


def _aggregate_bags(left, right, *, stable_avg_union: bool) -> _Bags:
    from .terminal_order import logical_terminal

    # Equal bags admit the same tie-respecting sequences. Slice each
    # matched sequence at the same two positions, even within a tie.
    a, b = (logical_terminal(side, stable_avg_union=stable_avg_union, allow_offset=True)
            for side in (left, right))
    if a and b and (a.order, a.start, a.limit) == (b.order, b.start, b.limit):
        return _Bags(a.bag, b.bag, a.order)
    return _Bags(left, right, ())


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
    from .some_selection import staged_some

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
    return logical_reductions(before, after, observation, row_bound).prove_projection()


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
            "scope": scope, "schedule_condition": DOUBLE_SCHEDULES,
            "assumption": "For each input the plans admit the same nonempty set of joint choices "
                          "across all groups and traits. Match DISTINCT representatives, ordered "
                          "reduction trees over contributing values after expanding partial states, "
                          "operand order, Welford updates and merges, and winners of tied extrema. "
                          "Preserve correlations between choices and all uses of each result.",
            "claim": "Equality of possible results under this assumption. Independent runs can differ.",
        }
    return {
        "scope": scope, "schedule_condition": REDUCTION_SCHEDULES,
        "assumption": "Both plans allow the same joint visits, flushes and merges on matched input tuples. "
                      "All traits share each visit and use deterministic state transitions. "
                      "All consumers share a site's result.",
        "claim": "Equality of possible results. Independent runs can round or overflow differently.",
    }


def _aggregate_inputs(left, right, ordered, row_bound, condition, group_limit):
    from .logical_congruence import proven_observation
    from .split_aggregate import split_aggregate_observation

    before = left.snapshot
    left, right, order = _aggregate_bags(left, right, stable_avg_union=condition.moments)

    def sufficient(kind):
        return kind == "sequence" or kind == "bag" and (bool(order) or not ordered)

    def prove(**conditions):
        return sufficient(proven_observation(
            left.snapshot, right.snapshot, before_evaluation=True, row_bound=row_bound,
            schemas=(left.schemas, right.schemas), match_scalar_errors=True, **conditions))

    if condition is Condition.GROUP:
        method = Method.BAG if prove(initial_group_limit=group_limit) else None
        return method, aggregate_groups(before)
    if not condition.moments:
        raise VerificationError("expected a group limit or a moment input condition")

    if prove():
        return Method.BAG, []
    split = any(isinstance(n, Aggregate) and n.phase == "final"
                for side in (left, right) for n in side.snapshot.plan.nodes)
    if split and sufficient(split_aggregate_observation(left, right, row_bound)):
        return Method.SPLIT_AGGREGATE, []
    if before.semantic_mode is None:
        return None, []

    deviation = condition is Condition.MOMENT
    inputs = moment_requirements(before, deviation)
    if inputs and prove(exact_avg_inputs=not deviation, exact_moment_inputs=deviation):
        return Method.BAG, inputs
    if ((order or not ordered) and inputs and all(t["argument"] in t["keys"] for t in inputs)
            and _same_visible_group_inputs(left, right, row_bound)):
        return ReportMethod.GROUP_INPUTS, inputs
    if split:
        # Name the original inputs, not the synthetic merged node.
        # Check all leaves with the same keys together, across partials.
        inputs = moment_requirements(before, deviation, include_partial=True)
        if inputs and sufficient(split_aggregate_observation(left, right, row_bound, exact_avg_inputs=True)):
            return Method.SPLIT_AGGREGATE, inputs
    return None, inputs
