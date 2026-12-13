"""Compare text-sizes captures with exact modular arithmetic on one candidate join pair."""

import argparse
from collections import Counter
from dataclasses import replace
from pathlib import Path
import subprocess

from native_adapter.cli import load_for_verification
from rbo_verifier import verify
from rbo_verifier.ir import Expr, Filter, Join, Project, Scan, decode_table_identity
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


def check(directory, solver):
    before, after = (load_for_verification(directory / f"native-structure-{i}.json", explicit_rows=True)[0]
                     for i in (0, 1))
    overflow = can_overflow(before, after, solver)
    for other, bound, expected in ((after, 2, True), (after, 10**18, not overflow),
                                   (change_separator(after), 2, False)):
        for left, right in ((before, other), (other, before)):
            proof = verify.build_transformation_pair_problem(
                left, right, bound, 5000, structural_only=True, observation_snapshot=before)
            if (proof is not None) != expected:
                raise AssertionError((directory, bound, left is before, expected, proof and proof.proof_method))
    return "possible overflow" if overflow else "always fits"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("captures", type=Path)
    parser.add_argument("--solver", required=True)
    args = parser.parse_args()
    print(Counter(check(args.captures / f"GeneratedBytes-{i:02}.sql", args.solver)
                  for i, _ in enumerate(text_size_cases(), 1)))
