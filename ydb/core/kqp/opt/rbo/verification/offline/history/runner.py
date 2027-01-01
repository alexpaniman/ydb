"""Run historical mutations and their controls through the public comparison APIs."""

from collections import Counter
from pathlib import Path

from ..corpus import OfflineError, atomic_json, digest
from ..mutations import Mutation
from ..runner import source_identity
from . import joins, legacy_cases, relational, stages
from .examples import Case
from .inputs import INPUTS
from .outcome import check_history, comparison_outcome, with_control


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
    primary, raw = result["verdict"], result["explicit"]
    if primary["status"] == raw["status"] == "UNSUPPORTED" and case.rejection:
        if all(case.rejection in r.get("reason", "") for r in (primary, raw)):
            # An anticipated admission refusal is useful only for an invalid
            # plan. A valid plan outside the semantics remains a coverage gap.
            return "REJECTED" if case.expected == "REJECTED" else "OUTSIDE"
    outcome = comparison_outcome(result, case.error_side)
    if outcome == "DOMAIN_EXCLUSION" and case.expected == "TIMING_HAZARD":
        example = result.get("unwrap_timing_example") or {}
        if (example.get("scope") == "logical_unwrap_timing" and example.get("witness")
                and example.get("eager_failure_sides") == [case.error_side]
                and example.get("returned_failure_sides") == []):
            return "TIMING_HAZARD"
    return outcome


def run_case(case: Case, solver: Path, timeout_ms: int):
    def compare(after, change, fixed_input=None):
        mutation = Mutation(case.name, after.plan.root, change, after)
        return check_history(case.before, mutation, case.rows, solver, timeout_ms, fixed_input)

    # A repaired alternative is preferable. If none is provided, compare
    # the unmodified snapshot with itself, including explicit evaluation.
    control = compare(case.control or case.before, "control")
    result = compare(case.after, case.change, INPUTS.get(case.name))
    if case.expected == "TIMING_HAZARD":
        from rbo_verifier.unwrap_timing import timing_example
        result["unwrap_timing_example"] = timing_example(case.before, case.after, case.rows, solver, timeout_ms)
    outcome = with_control(classify(case, result), control)
    ok = outcome == case.expected
    return dict(result, source=case.source, endpoint=case.after.stage_graph is not None,
                expected=case.expected, outcome=outcome, ok=ok, fixed_input=INPUTS.get(case.name),
                control_kind="repaired" if case.control else "identity", control=control)


def _typed_runs(solver, selected, timeout_ms):
    tests = tuple(cases())
    names = {c.name for c in tests}
    if not tests or len(names) != len(tests) or INPUTS.keys() != {c.name for c in tests if c.expected == "DETECTED"}:
        raise OfflineError("inconsistent historical case names or replay inputs")
    if selected and (missing := set(selected) - names):
        raise OfflineError("unknown historical case " + ", ".join(sorted(missing)))
    return [run_case(c, solver, timeout_ms) for c in tests if not selected or c.name in selected]


def run_history(output, solver, *, selected=None, timeout_ms=10000, native_captures=None):
    if timeout_ms <= 0 or output.exists():
        raise OfflineError("use a positive timeout and a new historical report file")
    root = Path(__file__).resolve().parents[2]
    source, binary = source_identity(root)["sha256"], digest(solver)
    if native_captures is None:
        results = _typed_runs(solver, selected, timeout_ms)
        name = "ydb-rbo-historical-mutations-v1"
    else:
        from .native import native_runs
        results = native_runs(native_captures, solver, selected, timeout_ms)
        name = "ydb-rbo-native-historical-mutations-v1"
    if source_identity(root)["sha256"] != source or digest(solver) != binary:
        raise OfflineError("verifier or solver changed during historical mutation testing")
    counts = Counter(r["outcome"] for r in results)
    failures = [r.get("id", r["kind"]) for r in results if not r["ok"]]
    summary = {"counts": counts, "passed": not failures, "failed_cases": failures}
    if native_captures is not None:
        for kind in ("injected", "unmodified"):
            summary[kind] = Counter(r["outcome"] for r in results if r["origin"] == kind)
    report = {"format": name, "timeout_ms": timeout_ms, **summary,
              "verifier_sha256": source, "solver_sha256": binary, "results": results}
    atomic_json(output, report)
    return {**summary, "report": str(output)}
