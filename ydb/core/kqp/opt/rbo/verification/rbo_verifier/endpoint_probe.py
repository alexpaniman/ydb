"""Explain why structural verification of a large native endpoint stopped.

Every proposal is checked on the original endpoints, including every slot of
a buffered query. Neither a smaller domain nor a conditional proof discharges
the caller's unrestricted obligation. Never build another explicit database.
"""

from dataclasses import replace

from . import bundle, decimal_probe
from .aggregate_inputs import moment_requirements
from .bounds import TableRowBounds
from .integral_average import AVG_INPUT_CONDITION
from .integral_variance import DEVIATION_INPUT_CONDITION
from .ir import Project, ScalarSubplan
from .scalar_lookup import propose_dependencies
from .types import integer_bounds
from .verify import Result


def _mean_limit(inputs):
    """Suggest a scan size for exact proper partial sums, subject to rechecking joins."""
    largest = 0
    for term in inputs:
        if term["function"] != "avg":
            return None
        low, end = integer_bounds(term["type"])
        largest = max(largest, -low, end - 1)
    return 1 + (1 << 53) // largest if largest else None


def _text_limits(slots, limits):
    """Share the available bytes among the source fields, including repeated uses."""
    caps = dict(limits.text_byte_limits)
    for slot in slots:
        for term in slot["initial_concat_inputs"]:
            source = term.get("source_utf8_row")
            if not source or not source["columns"]:
                return None
            width = (term["max_bytes"] - term["literal_bytes"]) // len(source["columns"])
            if width <= 0:
                return None
            for column in source["columns"]:
                field = source["table"], column
                caps[field] = min(width, caps.get(field, width))
    return replace(limits, text_byte_limits=caps)


def explain(pairs, bound):
    """Return only checked restrictions. Leave the original failure alone if none work."""
    limits = TableRowBounds(bound, {}) if isinstance(bound, int) else bound
    mode = next((p.semantic_mode for pair in pairs for p in pair if p.semantic_mode), None)

    def unknown(reason):
        return Result("UNKNOWN", bound, reason=reason, semantic_mode=mode).to_json()

    def prove(candidate):
        if candidate is None or candidate == limits:
            return None
        slots = bundle.verify_endpoint_congruence(pairs, candidate)
        if all(slot["proved"] for slot in slots):
            proof = Result("VERIFIED_BOUNDED", candidate, input_semantic_mode=mode).to_json()
            return {**proof, "proof_method": "physical_plan_congruence", "results": slots}
        return None

    def conditional(reason, slots, premise, command, **conditions):
        # A slot with no new premises must itself have proved unconditionally.
        if not all(s["proved"] for s in slots) or not any(s[premise] for s in slots):
            return None
        return {
            **unknown(reason),
            "conditional_proof": {
                **Result("VERIFIED_BOUNDED_CONDITIONAL", bound, input_semantic_mode=mode).to_json(),
                "proof_method": "physical_plan_congruence", "command": command,
                "results": slots, **conditions,
            },
        }

    initial = [left for left, _ in pairs]
    moments = [m for snapshot in initial for m in moment_requirements(snapshot, include_deviation=True)]
    if moments:
        deviation = any(m["function"] == "stddev_samp" for m in moments)
        slots = bundle.verify_average_inputs(pairs, bound, include_deviation=deviation)
        if deviation:
            report = conditional(
                "cannot rule out rounding changes in integral aggregate reductions",
                slots, "initial_moment_inputs", "verify-moment-inputs",
                input_conditions={"avg": AVG_INPUT_CONDITION, "stddev_samp": DEVIATION_INPUT_CONDITION})
        else:
            report = conditional(
                "cannot rule out order-dependent rounding of integral AVG",
                slots, "initial_average_inputs", "verify-avg-inputs", input_condition=AVG_INPUT_CONDITION)
        if report:
            size = _mean_limit(moments)
            if size and 2 < size < limits.default:
                smaller = prove(replace(limits, default=size))
                if smaller:
                    report["restricted_proofs"] = {"uniform_rows": smaller}
            return report

    if any(isinstance(sub, ScalarSubplan) for snapshot in initial for sub in snapshot.plan.subplans):
        domain = limits
        for snapshot in initial:
            domain = propose_dependencies(snapshot, domain)
        if proof := prove(domain):
            return {
                **unknown("cannot bound scalar lookup cardinality without an additional functional dependency"),
                "restricted_proofs": {"functional_dependencies": proof},
            }
        report = conditional(
            "cannot rule out a scalar lookup returning multiple rows",
            bundle.verify_scalar_lookup_bound(pairs, bound), "initial_scalar_lookups",
            "verify-scalar-lookups", max_initial_scalar_rows=1)
        if report:
            return report

    if any(c.expression.kind == "text_call" and c.expression.fingerprint == "Concat"
           for snapshot in initial for node in snapshot.plan.nodes if isinstance(node, Project) for c in node.columns):
        slots = bundle.verify_concat_inputs(pairs, bound)
        report = conditional(
            "cannot rule out a Concat result exceeding the byte limit",
            slots, "initial_concat_inputs", "verify-concat-inputs", input_condition="concat_row_bytes_v1")
        if report:
            if proof := prove(_text_limits(slots, limits)):
                report["restricted_proofs"] = {"max_text_bytes": proof}
            return report

    for snapshot in initial:
        report = decimal_probe.restricted_sums(snapshot, bound, prove)
        if report:
            return report
    return None
