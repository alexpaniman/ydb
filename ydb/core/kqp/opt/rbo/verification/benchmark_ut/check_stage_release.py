#!/usr/bin/env python3
"""Compare completed offline runs with the frozen two-row RBO stage corpus."""

import argparse
from collections import Counter
import csv
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from offline.corpus import OfflineError, digest, load_corpus
from offline.runner import _load_run


MANIFEST_SHA256 = "308903992ee08cd87f7563c42d415daec40e3bfd19be18e6c5a34f9ad29a8c5a"
REFERENCE_SHA256 = "28d81c6d594c7d23d4e1ee549452575b639927f0df245134008f5a1830b898e7"

# These v1 gaps now have proofs. Keep the release reference immutable and
# require every additional proof when checking the current verifier.
ADDITIONAL_PROOFS = frozenset({
    "tpcds-q58-r0-s0-inline-in-exists-subplans",
    "tpcds-q58-r0-s0-inline-scalar-subplans",
    "tpcds-q58-r0-s0-logical-rewrites-i",
})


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


def check_release(corpus, runs, *, baseline="v1"):
    reference = corpus / "reference.tsv"
    if digest(corpus / "corpus.json") != MANIFEST_SHA256 or digest(reference) != REFERENCE_SHA256:
        raise OfflineError("expected the frozen logical stage manifest and reference")
    cases = {case["id"]: case for case in load_corpus(corpus)["cases"]}
    with reference.open(encoding="utf-8", newline="") as stream:
        expected = {row["id"]: row for row in csv.DictReader(stream, delimiter="\t")}
    if cases.keys() != expected.keys():
        raise OfflineError("reference and corpus cases differ")
    if baseline == "current":
        for case_id in ADDITIONAL_PROOFS:
            if expected.get(case_id, {}).get("status") != "UNKNOWN":
                raise OfflineError(f"expected a v1 gap for {case_id}")
            expected[case_id]["status"] = "VERIFIED_BOUNDED"
    elif baseline != "v1":
        raise OfflineError(f"unknown stage baseline: {baseline}")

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

    differences = {}
    counts = Counter()
    methods = Counter()
    for case_id, case in cases.items():
        receipt = receipts[case_id]
        verdict = receipt["verdict"]
        counts[verdict["status"]] += 1
        error = check_verdict(case, expected[case_id], receipt)
        if error:
            differences[case_id] = error
        elif verdict["status"] == "VERIFIED_BOUNDED":
            methods[verdict["proof_method"]] += 1
    return {"baseline": baseline, "cases": len(cases), "counts": counts, "proof_methods": methods, "differences": differences,
            **identity}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", choices=("v1", "current"), default="v1",
                        help="compare against the frozen release or also require subsequent proofs")
    parser.add_argument("corpus", type=Path)
    parser.add_argument("runs", type=Path, nargs="+", help="complete offline run or disjoint runs covering all cases")
    args = parser.parse_args()
    try:
        report = check_release(args.corpus, args.runs, baseline=args.baseline)
    except (OfflineError, OSError, ValueError, TypeError, KeyError) as error:
        parser.error(str(error))
    print(json.dumps(report, indent=2, sort_keys=True))
    return 1 if report["differences"] else 0


if __name__ == "__main__":
    raise SystemExit(main())
