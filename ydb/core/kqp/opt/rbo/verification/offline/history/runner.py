"""Run historical mutations and their controls through the public comparison APIs."""

from collections import Counter
from pathlib import Path

from ..corpus import OfflineError, atomic_json, digest
from ..mutations import Mutation, check, _outcome
from ..runner import source_identity
from . import joins, legacy_cases, relational, stages
from .examples import Case
from .inputs import INPUTS


def cases():
    yield from joins.reorderings()
    yield from joins.outer_keys()
    yield from joins.type_closure()
    yield from relational.scalars()
    yield from relational.ordering()
    yield from relational.grouping()
    yield from stages.distribution()
    yield from stages.decimals()
    yield from stages.limits()
    yield from stages.inheritance()
    yield from stages.windows()
    yield from legacy_cases.ranges()
    yield from legacy_cases.metadata()
    yield from legacy_cases.bindings()
    yield from legacy_cases.sort_and_filters()


def classify(case: Case, result: dict) -> str:
    """A detected fault needs two verdicts, a decoded witness and two fresh replays."""
    primary, raw = result["verdict"], result["explicit"]
    if primary["status"] == raw["status"] == "SCHEMA_MISMATCH":
        return "SCHEMA_MISMATCH"
    if primary["status"] == raw["status"] == "UNSUPPORTED" and case.rejection:
        if all(case.rejection in r.get("reason", "") for r in (primary, raw)):
            # An anticipated admission refusal is useful only for an invalid
            # plan. A valid plan outside the semantics remains a coverage gap.
            return "REJECTED" if case.expected == "REJECTED" else "OUTSIDE"
    outcome = _outcome(result)
    if outcome != "DETECTED":
        return outcome
    fixed = result.get("fixed_replay", {})
    if (result.get("replay_source") != "verdict" or raw["status"] != "COUNTEREXAMPLE"
            or fixed.get("status") != "COUNTEREXAMPLE"):
        return "UNCONFIRMED"
    if case.error_side and any(r.get("witness_error_side") != case.error_side for r in (primary, raw, fixed)):
        return "WRONG_ERROR_SIDE"
    return "DETECTED"


def run_case(case: Case, solver: Path, timeout_ms: int):
    def compare(after, change, fixed_input=None):
        mutation = Mutation(case.name, after.plan.root, change, after)
        return check(case.before, mutation, case.before, case.rows, solver, timeout_ms,
                     endpoint=after.stage_graph is not None, fixed_input=fixed_input)

    # A repaired alternative is preferable. If none is provided, compare
    # the unmodified snapshot with itself, including explicit evaluation.
    control = compare(case.control or case.before, "control")
    result = compare(case.after, case.change, INPUTS.get(case.name))
    outcome = classify(case, result)
    ok = outcome == case.expected and _outcome(control) == "EQUIVALENT"
    return dict(result, source=case.source, endpoint=case.after.stage_graph is not None,
                expected=case.expected, outcome=outcome, ok=ok, fixed_input=INPUTS.get(case.name),
                control_kind="repaired" if case.control else "identity", control=control)


def run_history(output, solver, *, selected=None, timeout_ms=10000):
    if timeout_ms <= 0 or output.exists():
        raise OfflineError("use a positive timeout and a new historical report file")
    tests = tuple(cases())
    names = {c.name for c in tests}
    if not tests or len(names) != len(tests) or INPUTS.keys() != {c.name for c in tests if c.expected == "DETECTED"}:
        raise OfflineError("inconsistent historical case names or replay inputs")
    if selected and (missing := set(selected) - names):
        raise OfflineError("unknown historical case " + ", ".join(sorted(missing)))
    root = Path(__file__).resolve().parents[2]
    source, binary = source_identity(root)["sha256"], digest(solver)
    results = [run_case(c, solver, timeout_ms) for c in tests if not selected or c.name in selected]
    if source_identity(root)["sha256"] != source or digest(solver) != binary:
        raise OfflineError("verifier or solver changed during historical mutation testing")
    counts = Counter(r["outcome"] for r in results)
    failures = [r["kind"] for r in results if not r["ok"]]
    report = {"format": "ydb-rbo-historical-mutations-v1", "timeout_ms": timeout_ms,
              "verifier_sha256": source, "solver_sha256": binary, "results": results, "counts": counts,
              "passed": not failures, "failed_cases": failures}
    atomic_json(output, report)
    return {"passed": not failures, "counts": counts, "failed_cases": failures, "report": str(output)}
