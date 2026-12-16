"""Replay nullable scalar captures and check that suppressing a required error is observable."""

import argparse
import json
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from dataclasses import replace
from pathlib import Path

from native_adapter.cli import load_for_verification
from offline.witness import bind_witness
from rbo_verifier import decimal, guard_probe, verify
from rbo_verifier.ir import Aggregate, Expr, Filter, Join, Project, decode_table_identity
from tools.regression_inputs import SCALAR_SUITES


BOUND = 10**18
TIMEOUT = 10000


def empty_lookup(snapshot):
    """Drop the input to COUNT/MIN without changing any shared probe scan."""
    plan = snapshot.plan
    nodes = plan.node_map()
    groups = {n.input for n in plan.nodes if isinstance(n, Project) and any(c.require_at_most_one for c in n.columns)}
    if not groups:
        raise AssertionError("expected at least one scalar check")
    for i, key in enumerate(sorted(groups)):
        group = nodes[key]
        if not isinstance(group, Aggregate):
            raise AssertionError("expected a grouped scalar check")
        empty = Filter(f"empty_lookup_{i}", group.input, Expr("literal", result_type="Bool", nullable=False, value=False))
        nodes[empty.id] = empty
        nodes[key] = replace(group, input=empty.id)
    return replace(snapshot, plan=replace(plan, nodes=tuple(nodes.values())))


def duplicate_input(snapshot, suite, case):
    """Make two matches and leave a potentially masking operand NULL."""
    tables = {decode_table_identity(t.name)["path"]: t.name for t in snapshot.tables}
    required = case.required
    if suite == "global-gates":
        return {tables["/Root/rhs"]: [dict(id=i, x=case.sample_value) for i in (1, 2)]}
    if suite in ("keyed-gates", "scalar-branches", "scalar-choices"):
        return {tables["/Root/t1"]: [dict(a=i, b=1, c=0, d=0, e=case.sample_value) for i in (1, 2)]}
    if suite == "scalar-booleans":
        return {tables["/Root/t1"]: [dict(a=i, b=1, c=case.sample_value, d=False) for i in (3, 4)]}
    if suite == "scalar-integers":
        return {tables["/Root/t1"]: [dict(a=i, b=1, c=0, d=0, e=None) for i in (3, 4)]}
    if suite == "returned-scalars":
        keys = (-3, -4) if required else (3, 4)
        return {tables["/Root/t1"]: [dict(a=i, b=1, x=None, y=0) for i in keys]}
    if suite == "scalar-cast-reads":
        return {tables["/Root/t1"]: [dict(a=i, b=1, d=None, d_req=0, f=None, f_req="",
                                         j=None, j_req=0, x=None, x_req=0) for i in (3, 4)]}
    if suite == "global-pages":
        # A filter may discard key 3. Use distinct payloads when the
        # lookup itself removes duplicates, otherwise mask nullable reads.
        pair = [dict(id=i, x=i if "DISTINCT x" in case.sql else None) for i in (1, 3)]
        return {name: pair if path == "/Root/rhs" else [] for path, name in tables.items()}
    if suite == "nullable-scalars":
        # Two distinct payloads also fail after GROUP BY.
        return {
            tables["/Root/t1"]: [dict(a=0, b=5, c=0, e=5 if required else None)],
            tables["/Root/t2"]: [dict(a=i, b=5, c=i, e=None) for i in (1, 2)],
        }
    fields = {}
    if suite == "scalar-types":
        for field, value in dict(f="key", g=True, h=10, j=500).items():
            fields[field] = value if required else None
            fields["required_" + field] = value
    pair = [dict(a=i, b=5, c=1, e=None, **fields) for i in (1, 2)]
    if "/Root/t2" not in tables:
        return {tables["/Root/t1"]: pair}
    return {tables["/Root/t1"]: pair[:1], tables["/Root/t2"]: pair}


def lost_matches(snapshot, key, rows):
    """Keep the original lookup, but use ordinary equality to reattach it."""
    plan = snapshot.plan
    join, = [n for n in plan.nodes if isinstance(n, Join) and n.kind == "left"]
    link, = join.keys
    field = snapshot.tables[0].column_map()[key]
    samples = [None] if field.nullable else []
    if decimal.is_type(field.type):
        samples.append(decimal.NAN)
    if samples and not link.equal_nulls:
        raise AssertionError(f"capture lost identity matching on {key}")
    changed = replace(join, keys=(replace(link, equal_nulls=False),))
    nodes = tuple(changed if n is join else n for n in plan.nodes)
    lost = replace(snapshot, plan=replace(plan, nodes=nodes))
    for value in samples:
        # A single matching row must return 7. Missing it produces NULL.
        yield lost, {name: [{**data[0], key: value, "e": 7}] for name, data in rows.items()}


def check(path, case, solver, suite):
    before, after = (load_for_verification(path / f"native-structure-{i}.json", explicit_rows=True)[0]
                     for i in (0, 1))

    def problem(left, right, *, explicit=False):
        return verify.build_transformation_pair_problem(
            left, right, 2 if explicit else BOUND, TIMEOUT, observation_snapshot=before,
            structural_only=not explicit, explicit_rows=explicit)

    outcomes = Counter()
    if case.required_after_decorrelation is not None:
        stage = json.loads((path / "attempt.json").read_text())["requested_stage"]
        if stage == "Inline duplicated definitions":
            case = replace(case, required=case.required_after_decorrelation)
        elif stage != "Inline scalar subplans":
            raise AssertionError((path, "no scalar demand expectation for this stage", stage))
    required = case.required
    rows = duplicate_input(before, suite, case)
    for reverse in (False, True):
        a, b = (after, before) if reverse else (before, after)
        proof = problem(a, b)
        result = verify.solve(problem(a, b, explicit=True), solver, 2, TIMEOUT)
        expected = "VERIFIED_BOUNDED" if required else "UNKNOWN"
        if suite in ("global-pages", "global-gates", "keyed-gates", "scalar-branches", "scalar-choices",
                     "scalar-booleans", "scalar-integers", "scalar-cast-reads", "returned-scalars"):
            # A returned page or a filter can require a reduced guard proof with SMT.
            large = verify.build_transformation_pair_problem(a, b, BOUND, TIMEOUT, observation_snapshot=before)
            actual = verify.solve(large, solver, BOUND, TIMEOUT).status
            if actual != expected:
                raise AssertionError((path, reverse, expected, actual))
        elif (proof is not None) != required:
            raise AssertionError((path, reverse, expected, proof and proof.proof_method))
        if result.status != expected:
            raise AssertionError((path, reverse, expected, proof and proof.proof_method, result.status))
        outcomes[expected] += 1
        if not required:
            probe = guard_probe.prepare(a, b, before, BOUND, TIMEOUT)
            report = guard_probe.check(probe, solver, BOUND, TIMEOUT) if probe else None
            if not report or report.get("status") != "UNKNOWN" or not report.get("guard_example"):
                raise AssertionError((path, reverse, report))

        # Use the checked form itself to test demand. An unconditional
        # error at the original call could otherwise hide a missed read.
        original = before if required and suite == "nullable-scalars" else after
        changed = empty_lookup(after)
        x, y = (changed, original) if reverse else (original, changed)
        if problem(x, y) is not None:
            raise AssertionError((path, reverse, "proved a lost cardinality check"))
        replay = problem(x, y, explicit=True)
        bind_witness(replay, rows)
        result = verify.solve(replay, solver, 2, TIMEOUT)
        if not required:
            if result.status != "UNKNOWN":
                raise AssertionError((path, reverse, "potentially masked error", result.status))
            outcomes["mutation_unknown"] += 1
            continue
        if result.status != "COUNTEREXAMPLE" or result.witness_error_side != ("after" if reverse else "before"):
            raise AssertionError((path, reverse, result.status, result.witness_error_side))
        outcomes["mutation_counterexample"] += 1
        if case.null_safe_key:
            for lost, inputs in lost_matches(after, case.null_safe_key, rows):
                x, y = (lost, before) if reverse else (before, lost)
                if problem(x, y) is not None:
                    raise AssertionError((path, reverse, "proved a lost parameter match"))
                replay = problem(x, y, explicit=True)
                bind_witness(replay, inputs)
                result = verify.solve(replay, solver, 2, TIMEOUT)
                if result.status != "COUNTEREXAMPLE" or result.witness_error_side is not None:
                    raise AssertionError((path, reverse, result.status, result.witness_error_side))
                outcomes["lost_match_counterexample"] += 1
    return outcomes


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("captures", type=Path)
    parser.add_argument("--solver", required=True)
    parser.add_argument("--workers", type=int, default=12)
    parser.add_argument("--suite", choices=SCALAR_SUITES, default="nullable-scalars")
    args = parser.parse_args()
    family, cases = SCALAR_SUITES[args.suite]
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        jobs = [pool.submit(check, args.captures / f"{family}-{i:02}.sql", case, args.solver, args.suite)
                for i, case in enumerate(cases(), 1)]
        print(sum((job.result() for job in jobs), Counter()))
