"""Replay measured JSON_VALUE results on the json-reads captures without a database.

This is a test of a particular storage hypothesis. It cannot certify which
accessor handled a query. Keep every assumption out of the ordinary verifier.
"""

import argparse
from functools import lru_cache
from pathlib import Path
import subprocess
from unittest.mock import patch

from native_adapter.cli import load_for_verification
from native_adapter.contracts import JSON_SCALAR, JSON_STORAGE
from rbo_verifier import smt, verify
from rbo_verifier.ir import NATIVE_UDF_FINGERPRINT_PREFIX
from rbo_verifier.scalar import Encoder


@lru_cache(maxsize=None)
def measure(replay, path):
    output = subprocess.check_output([replay, "--cast-example", path], text=True, timeout=30)
    _, numeric, bits, _ = output.splitlines()
    value, scalar, binary, native = numeric.split("\t")
    label, a, b, c = bits.split("\t")
    if value != "10000000001" or binary != native or binary == scalar or label != "Double bits" or b != c or a == b:
        raise AssertionError(output)
    return (scalar, int(a)), (binary, int(b))


def build(directory, physical, strings):
    before, after = (load_for_verification(directory / f"native-structure-{i}.json",
                                            endpoint=physical, explicit_rows=True)[0] for i in (0, 1))
    # Keep handles to the original UF applications. Register the observed
    # strings before the encoder closes the ordered string domain.
    encoders = []

    def record(script, **kwargs):
        encoders.append(Encoder(script, **kwargs))
        for value in strings:
            script.string_atom(value)
        return encoders[-1]

    from rbo_verifier import evaluation
    with patch.object(evaluation, "ScalarEncoder", record):
        if physical:
            problem = verify.build_problem(before, after, 2, 10000, explicit_rows=True)
        else:
            problem = verify.build_transformation_pair_problem(
                before, after, 2, 10000, explicit_rows=True, observation_snapshot=before)
    if problem.proof_method or problem.compared_terminal_inputs or problem.soundness_exclusions:
        raise AssertionError(f"expected the full comparison for {directory}")
    encoder, = encoders
    return problem, encoder


def pin_row(problem, column):
    # One row passes both b > 10 and the timestamp equality. Give the
    # selected document an opaque identity and leave the other one NULL.
    rows, = problem.witness.values()
    row, unused = rows
    script = problem.script
    script.assert_global(row.present)
    script.assert_global(smt.not_(unused.present))
    values = {"a": 1, "b": 11, "timestamp": 3000001, column: 7}
    for name, cell in row.cells.items():
        if name in values:
            script.assert_global(smt.not_(cell.is_null))
            script.assert_global(smt.eq(cell.value, smt.int_value(values[name])))
        else:
            script.assert_global(cell.is_null)
    return row.cells[column].value


def check(directory, physical, column, path, options):
    measured = measure(options.replay, path)
    (scalar, _), (storage, _) = measured
    problem, encoder = build(directory, physical, (scalar, storage))
    script = problem.script
    document = pin_row(problem, column)

    def bind(name, result, types, inputs, value):
        key = (NATIVE_UDF_FINGERPRINT_PREFIX + name, result, True, types)
        functions = encoder._opaque[key]
        args = [term for arg in inputs for term in (smt.FALSE, arg)]
        return smt.and_(smt.not_(functions.is_null(*args)), smt.eq(functions.value(*args), value))

    def extraction(name, text):
        return bind(name, "Utf8", ("JsonDocument", "Utf8"), (document, script.string_atom(path)),
                    script.string_atom(text))

    script.assert_global(extraction(JSON_SCALAR, scalar))
    if column == "jsonDoc1":
        for text, bits in measured:
            script.assert_global(bind("builtin:SafeCast.Utf8ToDouble", "Double", ("Utf8",),
                                      (script.string_atom(text),), smt.int_value(bits)))

    def solve(label, text, mismatch):
        branch = smt.and_(extraction(JSON_STORAGE, text), mismatch)
        formula = script.render_branch(branch)
        if options.emit_directory:
            root = options.emit_directory / ("physical" if physical else "logical") / directory.stem
            root.mkdir(parents=True, exist_ok=True)
            (root / f"{label}.smt2").write_text(formula)
        return subprocess.check_output([options.solver, "-in"], input=formula, text=True, timeout=20).strip()

    # Leave unrelated extractions unconstrained. With the measured values
    # the mismatch must be unavoidable. With one shared value, agreement
    # must be possible.
    different = problem.semantic_mismatch.predicate
    same = smt.not_(different)
    answers = (solve("subcolumn-difference", storage, different), solve("subcolumn-agreement", storage, same),
               solve("shared-value-agreement", scalar, same))
    if answers != ("sat", "unsat", "sat"):
        raise AssertionError((directory, answers))


def check_live(directory, physical, solver):
    # Returning the original document prevents this projection pushdown.
    problem, encoder = build(directory, physical, ())
    names = {key[0] for key in encoder._opaque}
    if names != {NATIVE_UDF_FINGERPRINT_PREFIX + JSON_SCALAR}:
        raise AssertionError((directory, names))
    result = verify.solve(problem, solver, 2, 10000)
    if result.status != "VERIFIED_BOUNDED":
        raise AssertionError((directory, result.to_json()))


def cases():
    for n in range(1, 7):
        if n in (4, 6):
            yield f"Reads-{n:02}.sql", "jsonDoc1", '$."a"'
        else:
            yield f"Reads-{n:02}.sql", "jsonDoc", '$."a.b.c"'
    for n in range(1, 4):
        yield f"GeneratedJson-{n:02}.sql", "jsonDoc", "$.k"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("push", type=Path, help="Physical rewrites I prefix captures")
    parser.add_argument("final", type=Path, help="Final endpoint captures")
    parser.add_argument("--solver", required=True)
    parser.add_argument("--replay", required=True)
    parser.add_argument("--emit-directory", type=Path, help="save the three conditional SMT checks per plan pair")
    args = parser.parse_args()
    check_live(args.push / "Live-01.sql", False, args.solver)
    check_live(args.final / "Live-01.sql", True, args.solver)
    print("Live-01.sql verified with scalar extraction throughout")
    for name, column, path in cases():
        check(args.push / name, False, column, path, args)
        check(args.final / name, True, column, path, args)
        print(f"{name} conditional difference in logical and physical outputs ({column}, {path})")
