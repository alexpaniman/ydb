"""Generate and cross-check logical joins on nullable, mixed-type keys."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from dataclasses import replace
from hashlib import sha256
import json
from pathlib import Path
import shutil

from native_adapter.cli import load_for_verification
from offline.corpus import OfflineError, atomic_json, digest, read_json
from offline.runner import source_identity
from rbo_verifier import verify
from rbo_verifier.deadline import ConstructionTimeout, construction_deadline
from rbo_verifier.ir import Expr, Filter, Join, Project
from tools import capture_stage, stage_record


TYPES = {
    "i": "Int32", "u": "Uint32", "b": "Bool", "l": "Int64", "ul": "Uint64", "s": "String", "t": "Utf8",
    "f": "Float", "d": "Double", "p": "Decimal(10,0)", "p1": "Decimal(12,1)", "p2": "Decimal(22,2)",
    "p3": "Decimal(6,2)", "dt": "Date", "ts": "Timestamp", "tm": "Datetime", "iv": "Interval",
    "dt2": "Date32", "ts2": "Timestamp64", "tm2": "Datetime64", "iv2": "Interval64",
}
PAIRS = (
    "i-l l-i i-u i-ul u-l l-ul ul-l b-b s-t t-s s-s f-f f-d d-f i-f f-i l-d d-l "
    "p-p1 p1-p p1-p2 p2-p3 l-p2 p2-l i-p3 p3-i ts-dt dt-ts tm-ts dt-dt2 dt2-ts ts-ts2 iv-iv2 tm2-ts2 ts2-dt2"
).split()
SHAPES = ("inner", "left", "full", "right", "exists", "anti")
BOUNDS = (2, 10**18)
FALSE = Expr("literal", result_type="Bool", nullable=False, value=False)


def schema():
    columns = ", ".join(f"k_{name} {dtype}" for name, dtype in TYPES.items())
    return "".join(f"CREATE TABLE `/Root/{table}` (id Int32 NOT NULL, {columns}, PRIMARY KEY (id)) "
                   "PARTITION BY HASH(id) WITH (STORE=COLUMN, PARTITION_COUNT=2);\n" for table in ("LS", "RS"))


def queries():
    """Each SQL comparison has a companion differing only in NULL semantics."""
    for slots in PAIRS:
        left, right = slots.split("-")
        for shape in SHAPES:
            block = "true" if shape in {"right", "exists", "anti"} else "false"
            prefix = ("PRAGMA YqlSelect='force';\n"
                      "PRAGMA ydb.CostBasedOptimizationLevel='4';\n"
                      f"PRAGMA ydb.UseBlockHashJoin='{block}';\n"
                      "PRAGMA ydb.OptShuffleElimination='false';\n"
                      "PRAGMA ydb.OptimizerHints='JoinType(x y Shuffle) JoinOrder(x y)';\n")
            for tag, op, other in (("sql", "=", "safe"), ("safe", "IS NOT DISTINCT FROM", "sql")):
                on = f"x.k_{left} {op} y.k_{right}"
                if shape in {"exists", "anti"}:
                    negation = "NOT " if shape == "anti" else ""
                    query = (f"SELECT x.id AS a FROM `/Root/LS` AS x WHERE {negation}EXISTS "
                             f"(SELECT 1 FROM `/Root/RS` AS y WHERE {on})")
                else:
                    query = (f"SELECT x.id AS a,y.id AS b FROM `/Root/LS` AS x "
                             f"{shape.upper()} JOIN `/Root/RS` AS y ON {on}")
                yield f"{shape}-{tag}-{slots}.sql", f"{shape}-{other}-{slots}.sql", prefix + query + ";\n"


def generate(destination):
    directory = destination / "queries"
    directory.mkdir(parents=True)
    (destination / "schema.sql").write_bytes(schema().encode())
    for name, _, sql in queries():
        (directory / name).write_bytes(sql.encode())


def expected_inputs():
    def sha(text):
        return sha256(text.encode()).hexdigest()

    return dict(schema_sha256=sha(schema()), query_sha256={n: sha(sql) for n, _, sql in queries()})


def reject_matches(snapshot):
    """Force the first match test to false, retaining the original row shape.

    Use the match producer inside a FULL JOIN expansion or an EXISTS
    domain. Changing the outer identity lookup instead would exercise
    a different proof boundary.
    """
    plan = snapshot.plan
    nodes = plan.node_map()
    target = nodes[plan.root]
    while isinstance(target, Project):
        target = nodes[target.input]
    if not isinstance(target, Join):
        raise OfflineError("no join under the result projection")
    a, b = nodes[target.left], nodes[target.right]
    if target.kind == "full" and isinstance(a, Join) and a.kind == "left":
        target = nodes[a.right]
    elif target.kind in {"left_semi", "left_anti"} and isinstance(b, Join):
        target = b
    if not isinstance(target, (Join, Filter)) or getattr(target, "kind", None) == "cross" or target.predicate == FALSE:
        raise OfflineError("no mutable matching predicate")
    changed = replace(target, predicate=FALSE)
    updated = replace(plan, nodes=tuple(changed if n.id == target.id else n for n in plan.nodes))
    return replace(snapshot, plan=updated)


def compare(left, right, observation, solver, timeout_ms):
    """Check at the large cap, solve independently at two and replay any witness."""
    def build(bound, explicit):
        with construction_deadline(timeout_ms):
            return verify.build_transformation_pair_problem(
                left, right, bound, timeout_ms, observation_snapshot=observation, explicit_rows=explicit)

    small, large = BOUNDS
    primary = build(large, False)
    answer = verify.solve(primary, solver, large, timeout_ms)
    reference = build(small, True)
    if reference.method is not None or reference.solver_row_bound is not None:
        raise OfflineError("reference comparison unexpectedly used a proof reduction")
    direct = verify.solve(reference, solver, small, timeout_ms)
    result = dict(status=answer.status, method=primary.proof_method, solver_row_bound=primary.solver_row_bound,
                  explicit=direct.status)
    if answer.status == direct.status == "COUNTEREXAMPLE" and answer.witness is not None:
        replay = verify.replay_input(build(small, True), solver, answer.witness, timeout_ms=timeout_ms)
        result.update(replay=replay.status, witness=answer.witness)
    for name, response in (("primary", answer), ("reference", direct)):
        if response.reason:
            result[name + "_reason"] = response.reason
    return result


def confirmed(result):
    return result["status"] == result["explicit"] == result.get("replay") == "COUNTEREXAMPLE"


def _run(task):
    name, peer, root, companion, solver, timeout_ms = task

    def load(path, sha):
        return load_for_verification(path, expected_hashes={path: sha})[0]

    try:
        initial = load(root["initial"], root["identity"][0])
        final = load(root["final"], root["sha"])
        opposite = load(companion["final"], companion["sha"])

        def check(a, b):
            return compare(a, b, initial, solver, timeout_ms)

        # Compare mutations to the unchanged optimized plan. An existing
        # optimizer error must never get credit for detecting a mutation.
        return dict(query=name, companion=peer, initial_sha256=root["identity"][0], final_sha256=root["sha"],
                    original=check(initial, final), changed_nulls=check(final, opposite),
                    rejected_matches=check(final, reject_matches(final)))
    except (ValueError, OfflineError, ConstructionTimeout, verify.SolverError) as error:
        return dict(query=name, error=str(error))


def _identity(solver):
    root = Path(__file__).resolve().parents[1]
    return dict(solver=digest(solver), verifier=source_identity(root)["sha256"],
                checker=digest(Path(__file__)), validation=digest(Path(stage_record.__file__)))


def summarize(results):
    counts, differences, failed = Counter(), [], []
    for case in results:
        if "error" in case:
            failed.append(case["query"])
            continue
        original = case["original"]
        if confirmed(original):
            differences.append(case["query"])
        elif original["status"] == original["explicit"] == "VERIFIED_BOUNDED":
            counts["proved"] += 1
        else:
            failed.append(case["query"])
        for kind in ("changed_nulls", "rejected_matches"):
            if confirmed(case[kind]):
                counts[kind] += 1
            else:
                failed.append(case["query"])
    return dict(queries=len(results), counts=dict(counts), original_counterexamples=differences,
                incomplete_or_missed=sorted(set(failed)))


def run(folder, output, solver, workers, timeout_ms):
    if workers < 1 or timeout_ms < 1 or output.exists():
        raise OfflineError("use positive worker and timeout settings and a new output file")
    identity = _identity(solver)
    path = folder / "campaign.json"
    sha = digest(path)
    campaign = read_json(path)
    if any(campaign.get(k) != v for k, v in expected_inputs().items()):
        raise OfflineError("schema or SQL differs from the generated matrix")
    if campaign.get("stage") != capture_stage.DEFAULT_STAGE or campaign.get("query_mode") != "generic":
        raise OfflineError("expected the generic logical stage capture")
    roots = {}
    for name, _, _ in queries():
        records = stage_record.roots(folder, campaign, name)
        if len(records) != 1:
            raise OfflineError(f"expected a single result for {name}")
        roots[name], = records
    tasks = [(n, peer, roots[n], roots[peer], solver, timeout_ms) for n, peer, _ in queries()]
    with ProcessPoolExecutor(max_workers=workers) as pool:
        results = list(pool.map(_run, tasks))
    if digest(path) != sha or _identity(solver) != identity:
        raise OfflineError("campaign, verifier or solver changed during replay")
    summary = summarize(results)
    atomic_json(output, dict(bounds=dict(explicit=BOUNDS[0], ordinary=BOUNDS[1]), summary=summary, results=results,
                             capture=stage_record.source(campaign), campaign_sha256=sha, identity_sha256=identity))
    return summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="action", required=True)
    make = commands.add_parser("generate", help="write a schema and SQL for a named-stage capture")
    make.add_argument("directory", type=Path)
    check = commands.add_parser("check", help="check the original pairs, then inject two faults per plan offline")
    check.add_argument("campaign", type=Path)
    check.add_argument("--solver", required=True)
    check.add_argument("--output", type=Path, required=True)
    check.add_argument("--workers", type=int, default=1)
    check.add_argument("--timeout-ms", type=int, default=30000)
    args = parser.parse_args()
    if args.action == "generate":
        generate(args.directory)
        return 0
    solver = shutil.which(args.solver)
    if not solver:
        parser.error("pass --solver pointing to an existing Z3 executable")
    try:
        summary = run(args.campaign, args.output, Path(solver).resolve(), args.workers, args.timeout_ms)
    except (OfflineError, OSError, KeyError, ValueError, TypeError) as error:
        parser.error(str(error))
    print(json.dumps(summary, indent=2))
    if summary["incomplete_or_missed"]:
        return 2
    return int(bool(summary["original_counterexamples"]))


if __name__ == "__main__":
    raise SystemExit(main())
