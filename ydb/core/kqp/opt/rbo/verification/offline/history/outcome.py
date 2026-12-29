"""Common evidence requirements for typed and native historical experiments."""

from ..mutations import _outcome


def comparison_outcome(result, error_side):
    """A detected fault needs two verdicts, a decoded witness and two fresh replays."""
    primary, raw = result["verdict"], result["explicit"]
    if primary["status"] == raw["status"] == "SCHEMA_MISMATCH":
        return "SCHEMA_MISMATCH"
    outcome = _outcome(result)
    if outcome != "DETECTED":
        return outcome
    fixed = result.get("fixed_replay", {})
    if (result.get("replay_source") != "verdict" or raw["status"] != "COUNTEREXAMPLE"
            or fixed.get("status") != "COUNTEREXAMPLE"):
        return "UNCONFIRMED"
    if error_side and any(r.get("witness_error_side") != error_side for r in (primary, raw, fixed)):
        return "WRONG_ERROR_SIDE"
    return "DETECTED"


def with_control(outcome, control):
    """A failed baseline cannot establish sensitivity to the injected change."""
    if control is not None and _outcome(control) != "EQUIVALENT":
        return "CONTROL_FAILED"
    return outcome
