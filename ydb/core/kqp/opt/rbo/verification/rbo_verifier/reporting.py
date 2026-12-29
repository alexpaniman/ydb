"""Publish the scope of a comparison without strengthening the solver's claim."""

from __future__ import annotations

from types import MappingProxyType


# These statuses carry the same evidence requirements as their unrestricted
# counterparts. Only the premise changes. In particular UNKNOWN stays UNKNOWN.
CONDITIONAL_STATUS = MappingProxyType({
    "VERIFIED_BOUNDED": "VERIFIED_BOUNDED_CONDITIONAL",
    "COUNTEREXAMPLE": "COUNTEREXAMPLE_CONDITIONAL",
})


def reported_verdict(verdict: dict, metadata: dict) -> dict:
    """Apply request-wide assumptions once, after all internal composition.

    The user opts in to the entire contract file. Even archive identity
    checks and smaller implied bounds in that run retain the same contract.
    Keep the old field for clients that pin its digest.
    """
    result = {**verdict, **metadata}
    if "assumed_total_udfs" in metadata:
        contract = metadata["assumed_total_udfs"]
        result["assumptions"] = [{"kind": "total_deterministic_udfs", **contract}]
        result["status"] = CONDITIONAL_STATUS.get(result["status"], result["status"])
    return result
