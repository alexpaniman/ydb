"""What a check at one row bound can establish at another.

Smaller databases are included in a larger input domain. A proof moves
downward. A decoded witness moves upward. Neither inference applies to
a solver timeout, an exclusion, or a proposed input without a mismatch.
"""

from __future__ import annotations

from typing import TYPE_CHECKING, Mapping

from .bounds import RowBound, bound_json
from .errors import VerificationError
from .evidence import Origin
from .input_options import COLUMN_RESTRICTIONS

if TYPE_CHECKING:
    from .problem import Result


def implied_proof(proof: dict, rows: int) -> dict:
    """Restrict one established claim, retaining any extra premises."""
    if (proof["status"] not in {"VERIFIED_BOUNDED", "VERIFIED_BOUNDED_CONDITIONAL"}
            or type(rows) is not int or not 0 <= rows <= proof["row_bound"]):
        raise VerificationError("a proof can only imply a smaller row bound")
    if proof["row_bound"] == rows:
        return proof
    report = {**proof, "row_bound": rows, "implied_by_row_bound": proof.get("implied_by_row_bound", proof["row_bound"])}
    if "proof_origin" in proof:
        # Keep the actual evidence at its checked bound. The only new step
        # is inclusion of the smaller set of admissible input databases.
        report["proof_origin"] = Origin.INHERITED.code
        report["inherited_origin"] = proof.get("inherited_origin", proof["proof_origin"])
    if "table_row_bounds" in proof:
        report["table_row_bounds"] = {name: min(rows, cap) for name, cap in proof["table_row_bounds"].items()}
    return report


def _witness_at(candidate: dict, target: dict) -> dict | None:
    """Recheck the domain of a concrete example for an already matched comparison."""
    if candidate["status"] != "COUNTEREXAMPLE" or not isinstance(candidate.get("witness"), Mapping):
        return None
    if candidate["row_bound"] > target["row_bound"]:
        return None
    if any(candidate.get(key) != target.get(key) for key in COLUMN_RESTRICTIONS):
        return None
    rows = target["row_bound"]
    caps = target.get("table_row_bounds", {})
    if any(not isinstance(table, list) or len(table) > caps.get(name, rows) for name, table in candidate["witness"].items()):
        return None

    # Only the target's caps describe the new claim. Preserve the size
    # of the search and any sparse caps as separate witness metadata.
    report = {**candidate, "row_bound": rows,
              "witness_row_bound": candidate.get("witness_row_bound", candidate["row_bound"])}
    report.pop("table_row_bounds", None)
    if "table_row_bounds" in target:
        report["table_row_bounds"] = caps
    return report


def sampled_witness(result: Result, bound: RowBound, *, sparse: bool = False) -> dict | None:
    """A smaller check of the same complete plans is useful only for a refutation."""
    candidate = result.to_json()
    if sparse and result.witness is not None:
        caps = candidate.get("table_row_bounds", {})
        candidate["witness_table_row_bounds"] = {
            name: caps.get(name, candidate["row_bound"]) for name in result.witness
        }
    return _witness_at(candidate, bound_json(bound))


def sweep_witness(candidate: dict, target: dict, requested: frozenset[str]) -> dict | None:
    """Both attempts must have admitted the same archives, including the observation."""
    if target["status"] not in {"UNKNOWN", "UNSUPPORTED"} or not requested <= target.keys():
        return None
    if not target.get("native_structure_sha256"):
        return None
    for field in ("native_structure_sha256", "native_capture_sha256", "comparison_scope"):
        if target.get(field) != candidate.get(field):
            return None
    for field in ("task_bound", "observation_kind"):
        if field in target and target[field] != candidate.get(field):
            return None
    return _witness_at(candidate, target)
