"""Mutation checks on lowered logical plans. A mutant verdict is never a finding against YDB."""

from collections import Counter
from concurrent.futures import ProcessPoolExecutor, as_completed
from dataclasses import dataclass, replace
from functools import partial
from pathlib import Path

from rbo_verifier.deadline import ConstructionTimeout, construction_deadline
from rbo_verifier.ir import (
    Aggregate, AggregateTrait, BINARY64_SEMANTIC_MODE, Column, Expr, Filter, Join, JoinKey, Limit, Plan, Scan,
    ScanColumn, Snapshot, Table,
)

from .corpus import OfflineError, atomic_json, digest, load_corpus
from .join_checks import null_key_check
from .mutation_checks import Trial, check, outcome as _outcome
from .mutation_inputs import Mutation, load_seed, mutations, schema as _schema
from .outcome_checks import abstract_outcome_check
from .runner import source_identity


def controls():
    """Known inequivalences on at most two rows and an equivalent integer rewrite."""
    for dtype in ("Int32", "Uint64"):
        for optional in (False, True):
            table = Table("items", (Column("k", dtype, optional),), ())
            scan = Scan("s", table.name, (ScanColumn("k", "k"),), None, None)
            key = Expr("column", column="k")
            one = Expr("literal", result_type=dtype, nullable=False, value=1)
            pred = Expr("gt", (key, one))
            where = Filter("f", scan.id, pred)
            label = dtype + ("?" if optional else "")

            def example(*nodes, output="k"):
                return Snapshot((table,), Plan((scan, *nodes), nodes[-1].id, (output,), ()))

            base = example(where)
            equivalent = replace(where, predicate=Expr("gte", (key, replace(one, value=2))))
            yield label, base, Mutation("equivalent", where.id, "x > 1 to x >= 2", example(equivalent))
            distinct = Aggregate("d", scan.id, ("k",), (), "undefined", False)
            count = AggregateTrait("k", "count", "n", "Uint64", False, False, False)
            grouped = replace(distinct, aggregates=(count,))
            bound = Expr("literal", result_type="Uint64", nullable=False, value=2)
            limit = Limit("check", scan.id, bound, None, "undefined", True)
            right = Scan("r", table.name, (ScanColumn("k", "other"),), None, None)
            join = Join("j", scan.id, right.id, "left_semi", (JoinKey("k", "other", optional),),
                        Expr("literal", result_type="Bool", nullable=False, value=True))
            for seed in (base, example(distinct), example(grouped, output="n"), example(right, join),
                         example(limit, replace(where, input=limit.id))):
                for mutant in mutations(seed):
                    if seed.plan.root == "f" and len(seed.plan.nodes) == 3 and mutant.kind != "error_timing":
                        continue
                    yield label, seed, mutant


def control_difference(kind, keys):
    """Evaluate the two control queries on actual values, without verifier code."""
    filtered = [k for k in keys if k is not None and k > 1]
    if kind == "remove_filter":
        return filtered != keys
    if kind == "comparison":
        return filtered != [k for k in keys if k is not None and k >= 1]
    if kind == "distinct":
        return len(set(keys)) != len(keys)
    if kind == "group_key":
        # COUNT(k) ignores NULL. Global aggregation returns a row even on empty input.
        counts = [n if k is not None else 0 for k, n in Counter(keys).items()]
        return counts != [sum(k is not None for k in keys)]
    if kind == "join_kind":
        # Each row of the self-semi join matches itself, including NULL
        # in the nullable control. The corresponding anti join is empty.
        return bool(keys)
    if kind == "null_equality":
        return keys != [k for k in keys if k is not None]
    if kind == "error_timing":
        return len(keys) > 1 >= len(filtered)
    raise ValueError(f"unknown control {kind}")


def _record(case, result, *, proof=False):
    files = case["inputs"]
    outcome = _outcome(result)
    if proof and outcome == "EQUIVALENT":
        outcome = "AGREES_AT_BOUND"
    return {"case": case["id"], "case_sha256": case["sha256"],
            "input_sha256": files["after"]["sha256"], "observation_sha256": files["observation"]["sha256"],
            "outcome": outcome, **result}


def _seed(root, case, timeout_ms, skipped):
    try:
        seed = load_seed(root, case, timeout_ms)
    except (ValueError, ConstructionTimeout):
        skipped["seed unavailable"] += 1
        return None
    if seed is None:
        skipped["staged"] += 1
    return seed


def _applicable(mutant, schema, timeout_ms, skipped):
    try:
        with construction_deadline(timeout_ms):
            if _schema(mutant.after) == schema:
                return True
            skipped["mutant changes result type"] += 1
    except (ValueError, KeyError):
        skipped["invalid mutant"] += 1
    except ConstructionTimeout:
        skipped["validation timeout"] += 1
    return False


def _captured(root, cases, per_kind, solver, rows, timeout_ms):
    sampled = Counter()
    skipped = Counter()
    seen = set()
    covered = set()
    results = []
    for case in cases:
        files = case["inputs"]
        query = case["provenance"].get("query", case["id"])
        key = tuple(files[k]["sha256"] for k in ("after", "observation"))
        if key in seen:
            skipped["same input and observation"] += 1
            continue
        seen.add(key)
        seed = _seed(root, case, timeout_ms, skipped)
        if seed is None:
            continue
        base, observation, schema = seed
        for mutant in mutations(base):
            if sampled[mutant.kind] >= per_kind or (query, mutant.kind) in covered:
                continue
            if not _applicable(mutant, schema, timeout_ms, skipped):
                continue
            sampled[mutant.kind] += 1
            covered.add((query, mutant.kind))
            result = check(base, mutant, observation, rows, solver, timeout_ms)
            results.append(_record(case, result))
    if not results:
        raise OfflineError("no applicable logical mutations for the selected corpus or rule")
    return {"counts": Counter(r["outcome"] for r in results), "sampled": sampled, "skipped": skipped,
            "per_kind": per_kind, "results": results}


# Pick before solving, so neither the verdict nor the solver budget can bias
# the per-case sample towards edits that are easy to detect.
_PRIORITY = ("remove_filter", "drop_key", "distinct", "order", "extremum", "empty_scan")


def _prioritized(base):
    # Keep one changed plan at a time, including on very wide joins.
    for kind in (*_PRIORITY, None):
        for edit in mutations(base, extended=True):
            if edit.kind == kind or kind is None and edit.kind not in _PRIORITY:
                yield edit


@dataclass(frozen=True)
class _Audit:
    """Select the edits before looking at their verdicts."""

    proof_bound: int | None
    # None selects the default strategy. The empty set selects every kind.
    all_edits: frozenset[str] | None

    @property
    def mode(self):
        if self.proof_bound is not None:
            return "structural_proofs"
        return "all_edits" if self.all_edits is not None else "per_case"

    def candidates(self, base):
        if self.mode == "per_case":
            yield from _prioritized(base)
            return
        for edit in mutations(base, extended=True):
            if not self.all_edits or edit.kind in self.all_edits:
                yield edit

    def check(self, case, trial, rows, skipped):
        mutant = trial.mutant
        if self.proof_bound is None:
            record = _record(case, trial.sample(rows))
        else:
            proof = trial.evaluate(self.proof_bound, structural=True)
            if proof is None:
                skipped["no structural proof"] += 1
                return None
            if proof["status"] != "VERIFIED_BOUNDED" or not proof.get("proof_method"):
                skipped["structural check failed"] += 1
                return _record(case, {"kind": mutant.kind, "node": mutant.node, "change": mutant.detail,
                                      "verdict": proof, "explicit": {"status": "NOT_RUN"}}, proof=True)
            record = _record(case, trial.compare(rows, primary=proof), proof=True)
        if (record["outcome"] == "INCONCLUSIVE"
                and record["verdict"].get("proof_obligation") == "outcome_language_equality"
                and record["explicit"]["status"] == "UNKNOWN"
                and record["explicit"].get("semantic_mode") == BINARY64_SEMANTIC_MODE):
            record["abstract_outcome_check"] = abstract_outcome_check(trial, rows)
        if record["outcome"] == "INCONCLUSIVE" and mutant.kind in ("allow_null", "null_equality"):
            # A local result can explain a key change. It cannot settle
            # surrounding guards, rounding, visits or output multiplicity.
            before, after = trial.before, mutant.after
            if mutant.kind == "null_equality":
                before, after = after, before
            local = null_key_check(before, after, mutant.node, rows, trial.solver, trial.timeout_ms)
            if local is not None:
                record["join_key_check"] = local
        return record


def _audit_case(case, *, root, solver, rows, audit, timeout_ms):
    skipped, sampled, results = Counter(), Counter(), []
    seed = _seed(root, case, timeout_ms, skipped)
    if seed is None:
        return skipped, sampled, results
    base, observation, schema = seed
    for mutant in audit.candidates(base):
        if not _applicable(mutant, schema, timeout_ms, skipped):
            continue
        sampled[mutant.kind] += 1
        trial = Trial(base, mutant, observation, solver, timeout_ms)
        record = audit.check(case, trial, rows, skipped)
        if record is not None:
            results.append(record)
        if audit.mode == "per_case":
            break
    return skipped, sampled, results


def _audit(root, cases, solver, rows, timeout_ms, workers, audit, progress):
    job = partial(_audit_case, root=root, solver=solver, rows=rows, timeout_ms=timeout_ms, audit=audit)
    responses = {}

    def finished(index, response):
        responses[index] = response
        if progress is not None:
            _, kinds, records = response
            progress({"completed": len(responses), "total": len(cases), "case": cases[index]["id"],
                      "edits": sum(kinds.values()), "outcomes": Counter(r["outcome"] for r in records)})

    if workers == 1:
        for index, case in enumerate(cases):
            finished(index, job(case))
    else:
        with ProcessPoolExecutor(max_workers=min(len(cases), workers)) as pool:
            pending = {pool.submit(job, case): i for i, case in enumerate(cases)}
            for future in as_completed(pending):
                finished(pending[future], future.result())

    # Report in corpus order even when work completes out of order.
    skipped, sampled, results, uncovered = Counter(), Counter(), [], []
    for index, case in enumerate(cases):
        rejected, kinds, records = responses[index]
        skipped.update(rejected)
        sampled.update(kinds)
        if not kinds:
            uncovered.append(case["id"])
        results.extend(records)
    return {"mode": audit.mode, "requested_kinds": sorted(audit.all_edits or ()),
            "cases": len(cases), "without_candidate": uncovered, "proof_bound": audit.proof_bound,
            "counts": Counter(r["outcome"] for r in results), "sampled": sampled, "skipped": skipped,
            "results": results}


def run_mutations(output, solver, *, root=None, rule=None, rows=2, per_kind=4, timeout_ms=10000,
                  per_case=False, proof_bound=None, all_edits=None, workers=1, selected=None, progress=None):
    if rows < 2 or timeout_ms <= 0 or per_kind <= 0 or workers < 1:
        raise OfflineError("require at least two rows and positive mutation, worker and time budgets")
    if sum((per_case, proof_bound is not None, all_edits is not None)) > 1:
        raise OfflineError("select only one mutation audit mode")
    bulk = per_case or proof_bound is not None or all_edits is not None
    audit = _Audit(proof_bound, None if all_edits is None else frozenset(all_edits))
    if (bulk or rule or selected) and not root:
        raise OfflineError("selecting a rule, cases or an audit mode requires a corpus")
    if proof_bound is not None and proof_bound < rows:
        raise OfflineError("a proof audit requires a bound at least as large as --rows")
    if workers > 1 and not bulk:
        raise OfflineError("parallel workers require a mutation audit mode")
    if progress is not None and not bulk:
        raise OfflineError("progress requires a mutation audit mode")
    if output.exists():
        raise OfflineError("use a new mutation report file")
    verifier_root = Path(__file__).resolve().parents[1]
    source = source_identity(verifier_root)["sha256"]
    solver_hash = digest(solver)
    results = []
    for label, base, mutant in controls():
        result = check(base, mutant, base, rows, solver, timeout_ms)
        expected = "EQUIVALENT" if mutant.kind == "equivalent" else "DETECTED"
        ok = _outcome(result) == expected
        if ok and expected == "DETECTED":
            replayed = result[result["replay_source"]]
            keys = [row["k"] for row in replayed["witness"]["items"]]
            result["concrete_difference"] = control_difference(mutant.kind, keys)
            ok &= result["concrete_difference"]
            if mutant.kind == "error_timing":
                ok &= replayed.get("witness_error_side") == "before"
        results.append({"input": label, "outcome": _outcome(result), "expected": expected, "ok": ok, **result})
    report = {"format": "ydb-rbo-mutations-v1", "row_bound": rows, "timeout_ms": timeout_ms,
              "verifier_sha256": source, "solver_sha256": solver_hash,
              "controls": {"counts": Counter(r["outcome"] for r in results), "results": results}}
    if root is not None:
        manifest = root / "corpus.json"
        report["corpus_sha256"] = digest(manifest)
        cases = [case for case in load_corpus(root, workers=workers)["cases"]
                 if case["scope"] == "native-pair" and (not selected or case["id"] in selected)
                 and (not rule or case["provenance"].get("event", {}).get("name") == rule)]
        if not cases or selected and set(selected) != {case["id"] for case in cases}:
            raise OfflineError("select native pair cases present in the requested corpus and rule")
        report["captured"] = (_audit(root, cases, solver, rows, timeout_ms, workers, audit, progress) if bulk
                              else _captured(root, cases, per_kind, solver, rows, timeout_ms))
        if digest(manifest) != report["corpus_sha256"]:
            raise OfflineError("corpus changed during mutation testing")
    if source_identity(verifier_root)["sha256"] != source or digest(solver) != solver_hash:
        raise OfflineError("verifier or solver changed during mutation testing")
    counts = report.get("captured", {}).get("counts", {})
    report["passed"] = (all(r["ok"] for r in results)
                        and not any(counts.get(k) for k in ("CONFLICT", "MISSED", "UNCONFIRMED")))
    if bulk:
        captured = report["captured"]
        skipped = captured["skipped"]
        report["passed"] &= bool(counts) and not (counts.get("INCONCLUSIVE") or skipped["validation timeout"])
        if all_edits is None:
            report["passed"] &= not captured["without_candidate"]
        else:
            # A join-only audit can legitimately cover no edits on a scan.
            # Missing inputs and requested kinds absent everywhere still fail.
            missing = sorted(set(all_edits) - captured["sampled"].keys())
            captured["missing_kinds"] = missing
            report["passed"] &= not (missing or skipped["seed unavailable"] or skipped["staged"])
    atomic_json(output, report)
    summary = {"passed": report["passed"], "controls": report["controls"]["counts"],
               "captured": counts, "report": str(output)}
    if bulk:
        summary.update(cases=captured["cases"], candidates=sum(captured["sampled"].values()),
                       without_candidate=len(captured["without_candidate"]), row_bound=rows, proof_bound=proof_bound)
    if all_edits is not None:
        summary["missing_kinds"] = captured["missing_kinds"]
    return summary
