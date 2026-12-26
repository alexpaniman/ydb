#!/usr/bin/env python3
"""Compare completed offline runs with the frozen two-row RBO stage corpus."""

import argparse
from collections import Counter
import csv
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from offline.corpus import OfflineError, digest, load_corpus, relative_file
from offline.runner import _load_run, source_identity
from offline.witness import bind_witness as _bind_witness


MANIFEST_SHA256 = "308903992ee08cd87f7563c42d415daec40e3bfd19be18e6c5a34f9ad29a8c5a"
REFERENCE_SHA256 = "28d81c6d594c7d23d4e1ee549452575b639927f0df245134008f5a1830b898e7"

# These v1 gaps now have proofs. Keep the release reference immutable and
# require every additional proof when checking the current verifier.
ADDITIONAL_PROOFS = frozenset({
    "tpcds-q6-r0-s0-logical-rewrites-i",
    "tpcds-q14-r1-s1-inline-in-exists-subplans",
    "tpcds-q17-r0-s0-push-filters-before-inlining",
    "tpcds-q54-r0-s0-logical-rewrites-i",
    "tpcds-q58-r0-s0-inline-in-exists-subplans",
    "tpcds-q58-r0-s0-inline-scalar-subplans",
    "tpcds-q58-r0-s0-logical-rewrites-i",
})


def expected_outcomes(reference, baseline):
    """Keep the original release rows intact when checking later proofs."""
    if baseline == "v1":
        return reference
    if baseline != "current":
        raise OfflineError(f"unknown stage baseline: {baseline}")
    expected = reference.copy()
    for case_id in ADDITIONAL_PROOFS:
        original = reference.get(case_id)
        if original is None or original["status"] != "UNKNOWN":
            raise OfflineError(f"expected a v1 gap for {case_id}")
        expected[case_id] = dict(original, status="VERIFIED_BOUNDED")
    return expected


def check_verdict(case, reference, receipt):
    verdict = receipt["verdict"]
    expected = reference["status"]
    if receipt["case_sha256"] != case["sha256"] or receipt["scope"] != "native-pair":
        return "case identity changed"
    if verdict["status"] != expected:
        return f"expected {expected}, got {verdict['status']}"
    hashes = {role: reference[role + "_sha256"] for role in ("before", "after", "observation")}
    if verdict.get("native_structure_sha256") != hashes:
        return "plan or observation changed"
    if verdict.get("row_bound") != int(reference["bound"]) or verdict.get("task_bound") != 2:
        return "bound changed"
    if expected == "VERIFIED_BOUNDED":
        method = verdict.get("proof_method")
        if not isinstance(method, str) or not method.strip():
            return "missing proof method"
    elif expected == "COUNTEREXAMPLE":
        witness = verdict.get("witness")
        if not isinstance(witness, dict) or not witness or not any(witness.values()):
            return "missing counterexample rows"
        if any(not isinstance(rows, list) or len(rows) > 2 for rows in witness.values()):
            return "invalid two-row witness"
    elif verdict.get("reason") != reference["reason"]:
        return "inconclusive for a different reason"
    return None


def replay_error(corpus, case, verdict, solver):
    """Check all four status possibilities on the original roots without the proof shortcuts."""
    from native_adapter.cli import load_for_verification

    snapshots = {}
    for role in ("before", "after", "observation"):
        source = case["inputs"][role]
        snapshot, sha = load_for_verification(relative_file(corpus, source["path"]))
        if sha != source["sha256"] or sha != verdict["native_structure_sha256"][role]:
            raise OfflineError("witness replay input changed")
        snapshots[role] = snapshot
    return _replay_statuses(snapshots["before"], snapshots["after"], snapshots["observation"],
                            verdict["witness"], solver)


def _replay_statuses(before, after, observation, witness, solver):
    from rbo_verifier import smt, verify
    from rbo_verifier.relation import MismatchBranch

    families = {}
    problem = verify.build_transformation_pair_problem(
        before, after, 2, 60_000, observation_snapshot=observation, boundary_observer=families.__setitem__)
    if problem.proof_method or problem.requires_replay or problem.parameters or problem.list_parameters:
        raise OfflineError("error replay needs an exact parameter-free row model")
    _bind_witness(problem, witness)
    branches = []
    if problem.soundness_exclusion is not None:
        branches.append(problem.soundness_exclusion)
    for side in ("before", "after"):
        for status in ("error", "success"):
            possible = smt.or_(*(smt.exists(tuple(c.term for c in outcome.choices), smt.and_(
                outcome.enabled, outcome.error if status == "error" else smt.not_(outcome.error)))
                for outcome in families[side].outcomes))
            branches.append(MismatchBranch(f"{side}_{status}", possible))
    try:
        queries = verify.query_diagnostic_obligations(problem, branches, solver, 60_000)
        return {branch.name: result.status for branch, result in zip(branches, queries, strict=True)}
    except verify.SolverError as error:
        raise OfflineError(f"error replay solver failed: {error}") from error


def check_release(corpus, runs, *, baseline="v1", replay_solver=None):
    reference = corpus / "reference.tsv"
    if digest(corpus / "corpus.json") != MANIFEST_SHA256 or digest(reference) != REFERENCE_SHA256:
        raise OfflineError("expected the frozen logical stage manifest and reference")
    cases = {case["id"]: case for case in load_corpus(corpus)["cases"]}
    with reference.open(encoding="utf-8", newline="") as stream:
        expected = {row["id"]: row for row in csv.DictReader(stream, delimiter="\t")}
    if cases.keys() != expected.keys():
        raise OfflineError("reference and corpus cases differ")
    expected = expected_outcomes(expected, baseline)

    receipts = {}
    identity = None
    for path in runs:
        config, batch = _load_run(path)
        settings = {k: v for k, v in config["comparison"].items() if k != "cases"}
        current = {"verifier_sha256": config["verifier"]["sha256"], "solver_sha256": config["solver"]["sha256"],
                   "python": config["python"], "settings": settings}
        if identity is not None and current != identity:
            raise OfflineError("runs use different sources, solver, Python or comparison settings")
        identity = current
        if receipts.keys() & batch.keys():
            raise OfflineError("overlapping case selections")
        receipts.update(batch)
    if receipts.keys() != cases.keys():
        raise OfflineError(f"expected all {len(cases)} cases, missing {len(cases.keys() - receipts.keys())}, "
                           f"unexpected {len(receipts.keys() - cases.keys())}")

    replay = {}
    if replay_solver is not None:
        replay_solver = replay_solver.resolve(strict=True)
        if digest(replay_solver) != identity["solver_sha256"]:
            raise OfflineError("replay solver differs from the solver in the receipts")
        replay = {"replay_verifier_sha256": source_identity(Path(__file__).resolve().parents[1])["sha256"],
                  "error_replays": {}}

    differences = {}
    counts = Counter()
    methods = Counter()
    for case_id, case in cases.items():
        receipt = receipts[case_id]
        verdict = receipt["verdict"]
        counts[verdict["status"]] += 1
        error = check_verdict(case, expected[case_id], receipt)
        if not error and verdict["status"] == "COUNTEREXAMPLE":
            if baseline == "current" and verdict.get("witness_error_side") != "before":
                error = "expected an error before filter pushdown and success afterward"
            if replay_solver is not None:
                checks = replay_error(corpus, case, verdict, replay_solver)
                replay["error_replays"][case_id] = checks
                expected_status = {"before_error": "sat", "before_success": "unsat",
                                   "after_error": "unsat", "after_success": "sat"}
                if any(checks.get(name) != status for name, status in expected_status.items()) or any(
                        status != "unsat" for name, status in checks.items() if name not in expected_status):
                    error = "saved rows did not establish the expected success-versus-error witness"
        if (not error and baseline == "current" and verdict["status"] == "UNKNOWN"
                and "scalar subquery cardinality guard" in verdict["reason"]
                and verdict.get("in_domain_proof_method") not in ("logical_guarded_congruence", "smt")):
            error = "missing proof for inputs outside the scalar exclusions"
        if error:
            differences[case_id] = error
        elif verdict["status"] == "VERIFIED_BOUNDED":
            methods[verdict["proof_method"]] += 1
    return {"baseline": baseline, "cases": len(cases), "counts": counts, "proof_methods": methods, "differences": differences,
            **identity, **replay}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", choices=("v1", "current"), default="v1",
                        help="compare against the frozen release or also require subsequent proofs")
    parser.add_argument("--replay-errors-with", type=Path, metavar="Z3",
                        help="check the saved rows against both root outcomes using the same solver executable")
    parser.add_argument("corpus", type=Path)
    parser.add_argument("runs", type=Path, nargs="+", help="complete offline run or disjoint runs covering all cases")
    args = parser.parse_args()
    try:
        report = check_release(args.corpus, args.runs, baseline=args.baseline, replay_solver=args.replay_errors_with)
    except (OfflineError, OSError, ValueError, TypeError, KeyError) as error:
        parser.error(str(error))
    print(json.dumps(report, indent=2, sort_keys=True))
    return 1 if report["differences"] else 0


if __name__ == "__main__":
    raise SystemExit(main())
