"""Common evidence requirements for typed and native historical experiments."""

from dataclasses import replace

from rbo_verifier import bundle, verify
from rbo_verifier.bounds import TableRowBounds, bound_json, default_rows
from rbo_verifier.deadline import ConstructionTimeout, construction_deadline
from rbo_verifier.dq_hash import RoutingEvidence

from ..mutations import _outcome, check


# These faults depend on a DQ split. Source placement alone or an
# arbitrary interpretation of the hash cannot reproduce the regression.
HASH_SPLITS = frozenset({
    "full-null-group", "exclusion-null-group", "reversed-shuffle", "different-scales",
    "late-key-cast", "late-explicit-cast", "wrong-inherited-key", "split-window",
})


def _larger_bounds(rows):
    return [n for n in (3, 10**18) if n > default_rows(rows)]


def _structural_check(before, after, rows, timeout_ms):
    """A refuted comparison cannot have a certificate on a superset of its inputs."""
    record = bound_json(rows)
    try:
        with construction_deadline(timeout_ms):
            if after.stage_graph is None:
                proof = verify.build_transformation_pair_problem(
                    before, after, rows, timeout_ms, observation_snapshot=before, structural_only=True)
            else:
                proof = verify.build_problem(before, after, rows, timeout_ms,
                                             use_physical_congruence=True, structural_only=True)
                slot, = bundle.verify_endpoint_congruence(((before, after),), rows)
                record["bundle_proved"] = slot["proved"]
            if proof is not None:
                record["proof_method"] = proof.proof_method
            conflict = proof is not None or record.get("bundle_proved", False)
            record["status"] = "CONFLICT" if conflict else "DECLINED"
    except (ConstructionTimeout, ValueError) as error:
        record.update(status="INCONCLUSIVE", reason=str(error) or type(error).__name__)
    return record


def check_history(before, mutation, rows, solver, timeout_ms, fixed_input=None):
    result = check(before, mutation, before, rows, solver, timeout_ms,
                   endpoint=mutation.after.stage_graph is not None, fixed_input=fixed_input)
    if _outcome(result) == "DETECTED":
        # Preserve numeric and value restrictions. Enlarging the default
        # while retaining explicit table caps includes the replayed input.
        result["structural_checks"] = [
            _structural_check(before, mutation.after,
                              replace(rows, default=n) if isinstance(rows, TableRowBounds) else n, timeout_ms)
            for n in _larger_bounds(rows)
        ]
    return result


def comparison_outcome(result, error_side):
    """A detected fault needs two verdicts, a decoded witness and two fresh replays."""
    primary, raw = result["verdict"], result["explicit"]
    if primary["status"] == raw["status"] == "SCHEMA_MISMATCH":
        return "SCHEMA_MISMATCH"
    # The Top/UNWRAP regression is a known gap. A timeout, a proof or a
    # veto on a different operation must fail that regression.
    unwrap = "a model-domain exclusion is reachable within the bound (a required unwrap may receive NULL)"
    if all(r["status"] == "UNKNOWN" and r.get("reason") == unwrap and r.get("in_domain_proof_method")
           for r in (primary, raw)):
        return "DOMAIN_EXCLUSION"
    outcome = _outcome(result)
    if outcome != "DETECTED":
        return outcome
    checks = result.get("structural_checks", ())
    if any(c["status"] == "CONFLICT" for c in checks):
        return "CONFLICT"
    if ([c["row_bound"] for c in checks] != _larger_bounds(primary["row_bound"])
            or any(c["status"] != "DECLINED" for c in checks)):
        return "UNCONFIRMED"
    fixed = result.get("fixed_replay", {})
    if (result.get("replay_source") != "verdict" or raw["status"] != "COUNTEREXAMPLE"
            or fixed.get("status") != "COUNTEREXAMPLE"):
        return "UNCONFIRMED"
    if error_side and any(r.get("witness_error_side") != error_side for r in (primary, raw, fixed)):
        return "WRONG_ERROR_SIDE"
    required = RoutingEvidence.HASH_V2 if result.get("kind") in HASH_SPLITS else None
    if result.get("kind") == "storage-shuffle":
        required = RoutingEvidence.COLUMN_SHARD
    if required and (
        result.get("replay_routing") != required.value
        or any(r.get("witness_routing") != required.value for r in (primary, raw, fixed))
    ):
        return "UNCONFIRMED"
    return "DETECTED"


def with_control(outcome, control):
    """A failed baseline cannot establish sensitivity to the injected change."""
    if control is not None and _outcome(control) != "EQUIVALENT":
        return "CONTROL_FAILED"
    return outcome
