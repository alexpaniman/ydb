"""Mutation checks on lowered logical plans. A mutant verdict is never a finding against YDB."""

from collections import Counter
from dataclasses import dataclass, replace
from pathlib import Path

from native_adapter.cli import load_for_verification
from rbo_verifier import verify
from rbo_verifier.analysis import ValidatedPlan
from rbo_verifier.deadline import ConstructionTimeout, construction_deadline
from rbo_verifier.errors import SchemaMismatch
from rbo_verifier.ir import (
    Aggregate, AggregateTrait, Column, Expr, Filter, Join, JoinKey, Limit, Plan, Project, Projection,
    Scan, ScanColumn, Snapshot, Table,
)
from .corpus import OfflineError, atomic_json, digest, load_corpus, relative_file
from .runner import source_identity


@dataclass(frozen=True)
class Mutation:
    kind: str
    node: str
    detail: str
    after: Snapshot


def mutations(snapshot):
    """Make one typed change at a time, retaining all other node identities."""
    plan = snapshot.plan
    nodes = plan.node_map()

    def change(kind, detail, replacement, *extra):
        edits = {n.id: n for n in (replacement, *extra)}
        updated = replace(plan, nodes=tuple(edits.get(n.id, n) for n in plan.nodes))
        return Mutation(kind, replacement.id, detail, replace(snapshot, plan=updated))

    toggle = {"lt": "lte", "lte": "lt", "gt": "gte", "gte": "gt"}
    joins = {"left": "inner", "right": "inner", "inner": "left", "left_semi": "left_anti",
             "left_anti": "left_semi", "right_semi": "right_anti", "right_anti": "right_semi"}
    for node in plan.nodes:
        if isinstance(node, (Filter, Scan)) and node.predicate is not None:
            predicate = node.predicate
            if predicate.kind != "literal":
                truth = Expr("literal", result_type="Bool", nullable=False, value=True)
                yield change("remove_filter", "always true", replace(node, predicate=truth))
            if predicate.kind in toggle:
                new = toggle[predicate.kind]
                yield change("comparison", f"{predicate.kind} to {new}",
                             replace(node, predicate=replace(predicate, kind=new)))
            if isinstance(node, Filter):
                prior = nodes[node.input]
                if isinstance(prior, Limit) and prior.ensure_at_most_one:
                    # Filtering first may hide the scalar cardinality error.
                    yield change("error_timing", "filter before scalar check",
                                 replace(prior, id=node.id, input=prior.id),
                                 replace(node, id=prior.id, input=prior.input))
        elif isinstance(node, Join):
            if node.kind in joins:
                yield change("join_kind", f"{node.kind} to {joins[node.kind]}", replace(node, kind=joins[node.kind]))
            for i, key in enumerate(node.keys):
                if key.equal_nulls:
                    keys = (*node.keys[:i], replace(key, equal_nulls=False), *node.keys[i + 1:])
                    yield change("null_equality", f"ordinary equality on key {i}", replace(node, keys=keys))
        elif isinstance(node, Aggregate) and node.phase == "undefined":
            if node.keys and not node.aggregates:
                aliases = tuple(Projection(k, Expr("column", column=k)) for k in node.keys)
                yield change("distinct", "retain duplicates", Project(node.id, node.input, aliases, False))
            for i, trait in enumerate(node.aggregates):
                if trait.distinct:
                    traits = (*node.aggregates[:i], replace(trait, distinct=False), *node.aggregates[i + 1:])
                    yield change("distinct", f"remove DISTINCT from {trait.output}", replace(node, aggregates=traits))
            if node.keys and node.aggregates and not node.distinct_all:
                yield change("group_key", f"drop {node.keys[-1]}", replace(node, keys=node.keys[:-1]))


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


def check(before, mutant, observation, rows, solver, timeout_ms, *, endpoint=False, fixed_input=None):
    """Check normally, then compare against a fresh explicit row model."""
    def build(explicit):
        with construction_deadline(timeout_ms):
            if endpoint:
                return verify.build_problem(before, mutant.after, rows, timeout_ms,
                                            use_physical_congruence=True, explicit_rows=explicit)
            return verify.build_transformation_pair_problem(
                before, mutant.after, rows, timeout_ms, observation_snapshot=observation,
                explicit_rows=explicit)

    def evaluate(explicit, candidate=None):
        try:
            problem = build(explicit)
            if explicit and problem.proof_method:
                return {"status": "UNSUPPORTED", "reason": "explicit row model unavailable"}
            if candidate is not None:
                if problem.list_parameters:
                    return {"status": "UNKNOWN", "reason": "list parameter replay unavailable"}
                return verify.replay_input(problem, solver, candidate["witness"], candidate.get("parameters"),
                                           timeout_ms=timeout_ms).to_json()
            result = verify.solve(problem, solver, rows, timeout_ms).to_json()
            if problem.proof_method:
                result["proof_method"] = problem.proof_method
            return result
        except ConstructionTimeout:
            return {"status": "UNKNOWN", "reason": "construction timeout"}
        except SchemaMismatch as error:
            return {"status": "SCHEMA_MISMATCH", "reason": str(error)}
        except (ValueError, OfflineError) as error:
            return {"status": "UNSUPPORTED", "reason": str(error)}

    primary = evaluate(False)
    raw = evaluate(True)
    response = {"kind": mutant.kind, "node": mutant.node, "change": mutant.detail,
                "verdict": primary, "explicit": raw}
    # SAT may arrive before the deadline but the model may arrive too late.
    # Replay the first available model. Never replace a failed replay with another.
    for source in ("verdict", "explicit"):
        candidate = response[source]
        if candidate["status"] != "COUNTEREXAMPLE" or candidate.get("witness") is None:
            continue
        response["replay_source"] = source
        replay = evaluate(True, candidate)
        response["replay"] = replay["status"]
        if "witness_routing" in replay:
            response["replay_routing"] = replay["witness_routing"]
        break
    if fixed_input is not None:
        response["fixed_replay"] = evaluate(True, {"witness": fixed_input})
    return response


def _outcome(row):
    fast, explicit = row["verdict"]["status"], row["explicit"]["status"]
    if {fast, explicit} == {"VERIFIED_BOUNDED", "COUNTEREXAMPLE"}:
        return "CONFLICT"
    if "COUNTEREXAMPLE" in (fast, explicit):
        if row.get("replay") != "COUNTEREXAMPLE":
            return "UNCONFIRMED"
        return "DETECTED" if fast == "COUNTEREXAMPLE" else "MISSED"
    if fast == explicit == "VERIFIED_BOUNDED":
        return "EQUIVALENT"
    return "INCONCLUSIVE"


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


def _schema(snapshot):
    schema = ValidatedPlan(snapshot).schemas[snapshot.plan.root]
    return tuple(schema[k] for k in snapshot.plan.output)


def _captured(root, rule, per_kind, solver, rows, timeout_ms):
    sampled = Counter()
    skipped = Counter()
    seen = set()
    covered = set()
    results = []
    for case in load_corpus(root)["cases"]:
        if case["scope"] != "native-pair" or rule and case["provenance"].get("event", {}).get("name") != rule:
            continue
        files = case["inputs"]
        query = case["provenance"].get("query", case["id"])
        key = tuple(files[k]["sha256"] for k in ("after", "observation"))
        if key in seen:
            skipped["same input and observation"] += 1
            continue
        seen.add(key)
        try:
            def load(role):
                plan, sha = load_for_verification(relative_file(root, files[role]["path"]),
                                                  observation=role == "observation")
                if sha != files[role]["sha256"]:
                    raise OfflineError("native archive changed during mutation run")
                return plan
            with construction_deadline(timeout_ms):
                base = load("after")
                if base.stage_graph is not None:
                    skipped["staged"] += 1
                    continue
                observation = load("observation")
                schema = _schema(base)
        except (ValueError, ConstructionTimeout):
            skipped["seed unavailable"] += 1
            continue
        for mutant in mutations(base):
            if sampled[mutant.kind] >= per_kind or (query, mutant.kind) in covered:
                continue
            try:
                if _schema(mutant.after) != schema:
                    skipped["mutant changes result type"] += 1
                    continue
            except (ValueError, KeyError):
                skipped["invalid mutant"] += 1
                continue
            sampled[mutant.kind] += 1
            covered.add((query, mutant.kind))
            result = check(base, mutant, observation, rows, solver, timeout_ms)
            results.append({"case": case["id"], "case_sha256": case["sha256"],
                            "input_sha256": key[0], "observation_sha256": key[1],
                            "outcome": _outcome(result), **result})
    if not results:
        raise OfflineError("no applicable logical mutations for the selected corpus or rule")
    return {"counts": Counter(r["outcome"] for r in results), "sampled": sampled, "skipped": skipped,
            "per_kind": per_kind, "results": results}


def run_mutations(output, solver, *, root=None, rule=None, rows=2, per_kind=4, timeout_ms=10000):
    if rows < 2 or timeout_ms <= 0 or per_kind <= 0:
        raise OfflineError("require at least two rows and positive mutation and time budgets")
    if rule and not root:
        raise OfflineError("selecting a rule requires a corpus")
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
        report["captured"] = _captured(root, rule, per_kind, solver, rows, timeout_ms)
    if source_identity(verifier_root)["sha256"] != source or digest(solver) != solver_hash:
        raise OfflineError("verifier or solver changed during mutation testing")
    counts = report.get("captured", {}).get("counts", {})
    report["passed"] = (all(r["ok"] for r in results)
                        and not any(counts.get(k) for k in ("CONFLICT", "MISSED", "UNCONFIRMED")))
    atomic_json(output, report)
    return {"passed": report["passed"], "controls": report["controls"]["counts"],
            "captured": counts, "report": str(output)}
