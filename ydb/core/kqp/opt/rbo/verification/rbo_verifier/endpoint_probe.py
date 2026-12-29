"""Explain why structural verification of a large native endpoint stopped.

Every proposal is checked on the original endpoints, including every slot of
a buffered query. Neither a smaller domain nor a conditional proof discharges
the caller's unrestricted obligation. Never build another explicit database.
"""

from dataclasses import replace

from .admission import union_catalog
from .methods import Method
from . import average_limits, bundle, conditional_proofs, decimal_probe
from .aggregate_inputs import moment_requirements
from .bounds import KeyRowBound, as_table_bounds, at_most_rows
from .conditions import Condition, slot_status
from .distinct_unwrap import stored_unwraps
from .ir import Filter, Project, ScalarSubplan, Scan
from .moment_examples import compact_scan_example, initial_rounding_example
from .restricted_proof import with_replay_bounds
from .scalar_lookup import propose_dependencies, propose_guard_limits
from .types import INTEGER_TYPES, STORED_TEXT_BYTES, STRING_TYPES, integer_bounds
from .verify import Result


def _moment_limit(snapshot, term, limits):
    """Propose a group size and trace grouping keys to a stored table.

    A two-member deviation has the same rounded squared difference for
    either order. For AVG, each proper subtotal has at most n-1 terms.
    The endpoint proof rechecks every proposal on the original plans.
    """
    low, end = integer_bounds(term["type"])
    magnitude = max(-low, end - 1)
    keys, value = set(term["keys"]), term["argument"]
    measured = False
    nodes = snapshot.plan.node_map()
    node = nodes[term["input"]]
    while isinstance(node, (Project, Filter)):
        if isinstance(node, Project):
            aliases = {c.output: c.expression for c in node.columns}
            keys = {aliases[k].column for k in keys & aliases.keys() if aliases[k].kind == "column"}
            if value in aliases:
                expr = aliases[value]
                if expr.kind == "text_call" and expr.fingerprint == "Size":
                    measured = True
                    expr = expr.args[0]
                value = expr.column if expr.kind == "column" else None
            else:
                value = None
        node = nodes[node.input]
    if not isinstance(node, Scan) or snapshot.table_map()[node.table].derived_from:
        return
    table = snapshot.table_map()[node.table]
    fields = {c.output: c.source for c in node.columns}
    if value in fields:
        field = table.name, fields[value]
        if measured:
            magnitude = min(magnitude, STORED_TEXT_BYTES.get(node.storage, magnitude),
                            limits.text_byte_limits.get(field, magnitude))
        elif field in limits.integer_ranges:
            lo, hi = limits.integer_ranges[field]
            magnitude = min(magnitude, max(abs(lo), abs(hi)))
    if term["function"] == "stddev_samp":
        size = 2
    elif magnitude:
        size = max(2, 1 + (1 << 53) // magnitude)
    else:
        size = limits.default
    names = tuple(sorted({fields[k] for k in keys & fields.keys()}))
    return table, names, size


def _moment_candidates(snapshot, terms, limits):
    """Choose one cap covering all AVG and deviation lanes of the same group."""
    if len({term["node"] for term in terms}) != 1:
        return
    proposals = [_moment_limit(snapshot, term, limits) for term in terms]
    if any(proposal is None for proposal in proposals):
        return
    table, names, _ = proposals[0]
    size = min(n for _, _, n in proposals)
    if size >= limits.caps.get(table.name, limits.default):
        return
    yield "uniform_rows", at_most_rows(limits, size)
    declared = table.column_map()
    if names and all(declared[k].type in INTEGER_TYPES | STRING_TYPES for k in names):
        bounds = {(k.table, k.columns): k.maximum for k in limits.key_row_bounds}
        key = table.name, names
        if size < bounds.get(key, limits.default):
            bounds[key] = size
            caps = tuple(sorted(KeyRowBound(t, cols, n) for (t, cols), n in bounds.items()))
            yield "key_rows", replace(limits, key_row_bounds=caps)


def _folded_scalar_lookups(pairs, limits):
    """Trace physical count guards back to their stored lookup keys.

    Only the proposal uses folded groups. The caller must prove every
    original routed result together under the same restriction.
    """
    from .analysis import ValidatedPlan
    from .physical_congruence import _logical_endpoint

    for before, after in pairs:
        if not any(isinstance(sub, ScalarSubplan) for sub in before.plan.subplans):
            continue
        folded = _logical_endpoint(after, ValidatedPlan(after).schemas, row_bound=limits)
        if folded is not None:
            yield folded


def _prove_restriction(pairs, limits, candidate):
    if candidate is None or candidate == limits:
        return None
    slots = bundle.verify_endpoint_congruence(pairs, candidate)
    if slot_status(slots, len(pairs)) != "VERIFIED_BOUNDED":
        return None
    mode = next((p.semantic_mode for pair in pairs for p in pair if p.semantic_mode), None)
    proof = Result("VERIFIED_BOUNDED", candidate, input_semantic_mode=mode).to_json()
    verdict = {**proof, "proof_method": Method.PHYSICAL.code, "results": slots}
    return with_replay_bounds(verdict, candidate, union_catalog(pairs))


def restricted_lookup_proof(pairs, bound):
    """Recheck the whole endpoint under the proposed scalar cardinality limits."""
    limits = as_table_bounds(bound)
    for candidate in propose_guard_limits(_folded_scalar_lookups(pairs, limits), limits):
        if proof := _prove_restriction(pairs, limits, candidate):
            return proof
    return None


def restricted_unwrap_proof(pairs, bound):
    """Offer stored-column premises only when they prove the entire endpoint."""
    columns = {field for pair in pairs for snapshot in pair for field in stored_unwraps(snapshot).values()}
    if not columns:
        return None
    limits = as_table_bounds(bound)
    return _prove_restriction(pairs, limits, replace(limits, not_null_columns=limits.not_null_columns | columns))


def explain(pairs, bound):
    """Keep the original verdict even when some output columns agree unconditionally."""
    report = _restrictions(pairs, bound)
    if report is not None:
        try:
            if projection := conditional_proofs.endpoint_reduction_projection(pairs, bound):
                report["schedule_independent_projection"] = projection
        except ValueError:
            pass  # An inapplicable fold must not discard a checked restriction.
    return report


def _restrictions(pairs, bound):
    """Return only checked restrictions. Leave the original failure alone if none work."""
    limits = as_table_bounds(bound)
    mode = next((p.semantic_mode for pair in pairs for p in pair if p.semantic_mode), None)

    def unknown(reason):
        return Result("UNKNOWN", bound, reason=reason, semantic_mode=mode).to_json()

    def prove(candidate):
        return _prove_restriction(pairs, limits, candidate)

    def conditional(reason, slots, check: Condition):
        # A slot with no new premises must itself have proved unconditionally.
        if slot_status(slots, len(pairs), check) != "VERIFIED_BOUNDED_CONDITIONAL":
            return None
        return {
            **unknown(reason),
            "conditional_proof": {
                **Result("VERIFIED_BOUNDED_CONDITIONAL", bound, input_semantic_mode=mode).to_json(),
                "proof_method": Method.PHYSICAL.code, "command": check.command,
                "assumptions": check.assumptions(pair=False),
                "results": slots, **check.input_metadata(),
            },
        }

    initial = [left for left, _ in pairs]
    from .some_selection import selection, staged_some
    caps = dict(limits.caps)
    for _, after in pairs:
        if staged_some(after) and (result := selection(after)) and result.needs_schedule(limits):
            caps[result.table.name] = 2
    if caps != limits.caps and (proof := prove(replace(limits, caps=caps))):
        return {
            **unknown("split SOME with nullable arguments can depend on the shared partial reduction order"),
            "restricted_proofs": {"some_input_rows": proof},
        }
    moments = [m for snapshot in initial for m in moment_requirements(snapshot, include_deviation=True)]
    if moments:
        deviation = any(m["function"] == "stddev_samp" for m in moments)
        check = Condition.MOMENT if deviation else Condition.AVERAGE
        slots = bundle.verify_inputs(pairs, bound, check)
        reason = ("cannot rule out rounding changes in integral aggregate reductions" if deviation else
                  "cannot rule out order-dependent rounding of integral AVG")
        report = conditional(reason, slots, check)
        if report:
            if len(initial) == 1:
                for label, candidate in _moment_candidates(initial[0], moments, limits):
                    if proof := prove(candidate):
                        report.setdefault("restricted_proofs", {})[label] = proof
                if example := initial_rounding_example(initial[0], moments, limits):
                    report["initial_rounding_example"] = example
                elif not deviation and len(moments) == 1:
                    if example := compact_scan_example(initial[0], bound):
                        report["compact_rounding_example"] = example
            if "restricted_proofs" not in report:
                # The final stages may expose join keys hidden in the initial
                # query. A candidate from one result must work for all slots.
                snapshots = (s for pair in pairs for s in pair)
                try:
                    if proofs := average_limits.first_proof(snapshots, limits, prove):
                        report["restricted_proofs"] = proofs
                except ValueError:
                    pass  # Keep the checked arithmetic premise.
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
            bundle.verify_inputs(pairs, bound, Condition.SCALAR), Condition.SCALAR)
        if report:
            return report
        if proof := restricted_lookup_proof(pairs, limits):
            return {
                **unknown("cannot rule out a scalar lookup returning multiple rows"),
                "restricted_proofs": {"scalar_lookups": proof},
            }

    if any(c.expression.kind == "text_call" and c.expression.fingerprint == "Concat"
           for snapshot in initial for node in snapshot.plan.nodes if isinstance(node, Project) for c in node.columns):
        slots = bundle.verify_inputs(pairs, bound, Condition.CONCAT)
        report = conditional(
            "cannot rule out a Concat result exceeding the byte limit",
            slots, Condition.CONCAT)
        if report:
            terms = (term for slot in slots for term in slot[Condition.CONCAT.initial_field])
            if proof := prove(conditional_proofs.concat_limits(terms, limits)):
                report["restricted_proofs"] = {"max_text_bytes": proof}
            return report

    if proof := restricted_unwrap_proof(pairs, limits):
        return {
            **unknown("a required Unwrap may receive NULL before rows are discarded"),
            "restricted_proofs": {"not_null_columns": proof},
        }

    for snapshot in initial:
        report = decimal_probe.restricted_sums(snapshot, bound, prove)
        if report:
            return report
    return None
