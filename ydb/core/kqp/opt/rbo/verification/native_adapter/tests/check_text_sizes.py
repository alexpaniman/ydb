"""Compare text-sizes captures with exact modular arithmetic on one candidate join pair."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from contextlib import closing
from dataclasses import replace
from pathlib import Path
import re
import sqlite3
import subprocess

from native_adapter.cli import load_for_verification
from offline.witness import bind_witness
from rbo_verifier import smt, verify
from rbo_verifier.ir import Expr, Filter, Join, Project, Scan, decode_table_identity
from rbo_verifier.outcomes import MismatchBranch
from tools.regression_inputs import text_size_cases


def eligible(snapshot):
    """Translate this suite's WHERE and join keys independently of the proof rules.

    Each nullable string has a presence flag and a byte count, zero when
    absent. Only positive comparisons use nullable arithmetic. NOT occurs
    on a required integer key, so testing for TRUE suffices at every gate.
    """
    names = {}
    gates = []
    outputs = []

    def empty_default(e):
        if e.kind == "if_present":
            source, bound, default = e.args
            if bound == Expr("bound", depth=0) and default.kind == "literal" and default.value == "":
                return names[source.column]
        raise AssertionError(e)

    def required(e):
        # A bare Size on NULL makes the entire comparison UNKNOWN.
        if e.kind == "column":
            yield f"has_{names[e.column]}"
        elif e.kind != "if_present":
            for child in e.args:
                yield from required(child)

    def key_operand(e):
        return (e.kind == "literal" and type(e.value) is int
                or e.kind == "column" and names[e.column] in ("a", "b"))

    def translate(e):
        if e.kind == "column":
            return names[e.column]
        if e.kind == "literal" and type(e.value) is int:
            return str(e.value)
        if e.kind == "text_call" and e.fingerprint == "Size":
            value, = e.args
            return translate(value) if value.kind == "column" else empty_default(value)
        args = [translate(a) for a in e.args]
        if e.kind == "widen_integral" and e.result_type == "Uint64":
            return args[0]
        if e.kind == "add":
            modulus = {"Uint32": 2**32, "Uint64": 2**64}[e.result_type]
            return f"(mod (+ {args[0]} {args[1]}) {modulus})"
        if e.kind == "not" and e.args[0].kind != "eq":
            raise AssertionError(e)
        if e.kind == "eq" and (e.null_safe or not all(map(key_operand, e.args))):
            raise AssertionError(e)
        op = {"lte": "<=", "lt": "<", "gt": ">", "eq": "=", "and": "and", "or": "or", "not": "not"}[e.kind]
        test = f"({op} {' '.join(args)})"
        if e.kind in ("lte", "lt", "gt"):
            for flag in sorted(set(required(e))):
                test = f"(and {flag} {test})"
        return test

    for node in snapshot.plan.nodes:
        if isinstance(node, Scan):
            if node.storage != "column" or node.predicate is not None or node.pushed_limit is not None:
                raise AssertionError(node)
            key = {"/Root/names": "a", "/Root/keys": "b"}[decode_table_identity(node.table)["path"]]
            names.update((c.output, key if c.source == "id" else c.source) for c in node.columns)
        if isinstance(node, Join):
            if node.kind not in ("cross", "inner") or node.predicate.value is not True:
                raise AssertionError(node)
            gates.extend(f"(= {names[k.left]} {names[k.right]})" for k in node.keys)
        if isinstance(node, Filter):
            gates.append(translate(node.predicate))
        if isinstance(node, Project):
            outputs.extend(c.expression for c in node.columns if c.expression.fingerprint == "Concat")
    output, = outputs
    prefix, y = output.args
    x, sep = prefix.args
    if (prefix.fingerprint != "Concat" or sep.kind != "literal"
            or (empty_default(x), sep.value, empty_default(y)) != ("x", ", ", "y")):
        raise AssertionError(output)
    return f"(and {' '.join(gates)})"


def can_overflow(before, after, solver):
    script = ["(set-logic QF_LIA)"]
    for field in ("x", "y", "z"):
        script.extend([f"(declare-const {field} Int)", f"(declare-const has_{field} Bool)",
                       f"(assert (and (<= 0 {field}) (< {field} 2147483648)))",
                       f"(assert (=> (not has_{field}) (= {field} 0)))"])
    for key in ("a", "b"):
        script.extend([f"(declare-const {key} Int)",
                       f"(assert (and (<= (- {2**63}) {key}) (< {key} {2**63})))"])
    # Both plans must select the same pairs. One row on each side with
    # empty strings and key 1 must expose a changed separator.
    left, right = eligible(before), eligible(after)
    for condition in (f"(distinct {left} {right})",
                      f"(and {left} (= a 1) (= b 1) has_x has_y has_z (= x 0) (= y 0) (= z 0))",
                      f"(and {left} (> (+ x y 2) 4294967295))"):
        script.extend(["(push)", f"(assert {condition})", "(check-sat)", "(pop)"])
    answer = subprocess.run([solver, "-in", "-smt2"], input="\n".join(script) + "\n", text=True,
                            capture_output=True, check=True, timeout=10).stdout.split()
    if answer[:2] != ["unsat", "sat"] or len(answer) != 3 or answer[2] not in ("sat", "unsat"):
        raise AssertionError(answer)
    return answer[2] == "sat"


def change_separator(snapshot):
    def edit(expr):
        if expr.kind == "literal" and expr.value == ", ":
            return replace(expr, value="; ")
        return replace(expr, args=tuple(map(edit, expr.args)))

    def project(node):
        if not isinstance(node, Project):
            return node
        return replace(node, columns=tuple(replace(c, expression=edit(c.expression)) for c in node.columns))

    changed = replace(snapshot.plan, nodes=tuple(map(project, snapshot.plan.nodes)))
    if changed == snapshot.plan:
        raise AssertionError("missing separator")
    return replace(snapshot, plan=changed)


def check_concrete_output(sql, witness):
    """Execute the generated SQL on just the reported rows, independently of the encoder."""
    tables = {decode_table_identity(t)["path"]: rows for t, rows in witness.items()}
    # These queries use only nonnegative length sums and signed id tests.
    # On small witnesses no addition can wrap, so integer suffixes can go.
    query = re.sub(r"(?<=\d)(?:ul|u|l)\b", "", sql.split("\n", 1)[1])

    def byte_length(value):
        return None if value is None else len(value.encode("utf-8"))

    with closing(sqlite3.connect(":memory:")) as db:
        db.create_function("LENGTH", 1, byte_length)
        db.execute("CREATE TABLE `/Root/keys` (id INTEGER PRIMARY KEY)")
        db.execute("CREATE TABLE `/Root/names` (id INTEGER PRIMARY KEY, x TEXT, y TEXT, z TEXT)")
        db.executemany("INSERT INTO `/Root/keys` VALUES (:id)", tables["/Root/keys"])
        for row in tables["/Root/names"]:
            if any((byte_length(row[c]) or 0) > 1024 for c in "xyz"):
                raise AssertionError("witness outside the small-string replay domain")
            db.execute("INSERT INTO `/Root/names` VALUES (:id, :x, :y, :z)", row)
        original = db.execute(query).fetchall()
        changed = db.execute(query.replace("', '", "'; '")).fetchall()
        if not original or original == changed:
            raise AssertionError((original, changed, tables))


def check_witness(left, right, before, bound, sql, solver):
    problem = verify.build_transformation_pair_problem(left, right, bound, 5000, observation_snapshot=before)
    result = verify.solve(problem, solver, bound, 5000)
    if (result.status, result.witness_method) != ("COUNTEREXAMPLE", "function_independent"):
        raise AssertionError((bound, result.status, result.reason))
    check_concrete_output(sql, result.witness)
    # Rebuild with every source row explicit. Check feasibility separately
    # so inconsistent pins cannot pass either of the two UNSAT checks.
    full = verify.build_transformation_pair_problem(
        left, right, bound, 5000, explicit_rows=True, observation_snapshot=before)
    bind_witness(full, result.witness)
    checks = [MismatchBranch("feasible", smt.TRUE),
              MismatchBranch("agreement", smt.not_(full.semantic_mismatch.predicate)),
              full.soundness_exclusion]
    answers = [q.status for q in verify.query_diagnostic_obligations(full, checks, solver, 5000)]
    if answers != ["sat", "unsat", "unsat"]:
        raise AssertionError((bound, answers, result.witness))


def check(directory, solver, sql):
    before, after = (load_for_verification(directory / f"native-structure-{i}.json", explicit_rows=True)[0]
                     for i in (0, 1))
    overflow = can_overflow(before, after, solver)
    changed = change_separator(after)
    for other, bound, expected in ((after, 2, True), (after, 10**18, not overflow), (changed, 2, False)):
        for left, right in ((before, other), (other, before)):
            proof = verify.build_transformation_pair_problem(
                left, right, bound, 5000, structural_only=True, observation_snapshot=before)
            if (proof is not None) != expected:
                raise AssertionError((directory, bound, left is before, expected, proof and proof.proof_method))
    for left, right in ((before, changed), (changed, before)):
        for bound in (1, 2):
            check_witness(left, right, before, bound, sql, solver)
    return "possible overflow" if overflow else "always fits"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("captures", type=Path)
    parser.add_argument("--solver", required=True)
    args = parser.parse_args()
    with ProcessPoolExecutor(max_workers=12) as pool:
        checks = [pool.submit(check, args.captures / f"GeneratedBytes-{i:02}.sql", args.solver, sql)
                  for i, sql in enumerate(text_size_cases(), 1)]
        print(Counter(task.result() for task in checks))
        print(f"Confirmed {4 * len(checks)} separator counterexamples in explicit SMT and concrete SQL")
