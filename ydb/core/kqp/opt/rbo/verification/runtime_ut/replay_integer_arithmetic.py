"""Compare all 64 fixed-width integer overloads per operator with one native query."""

import argparse
from itertools import product
import json
from pathlib import Path
import random
import subprocess

from replay_scalar_demand import config
from replay_tpcds_shuffle import KQPRUN

from native_adapter.scalars import DEFAULT_SCALAR_HANDLERS, Scalar
from rbo_verifier import smt
from rbo_verifier.expression_types import infer_expression
from rbo_verifier.snapshot_reader import parse_expression
from rbo_verifier.ir import Column
from rbo_verifier.scalar import Encoder, Value


# Ydb.Type.PrimitiveTypeId from ydb/public/api/protos/ydb_value.proto.
TYPES = {7: "Int8", 5: "Uint8", 8: "Int16", 9: "Uint16", 1: "Int32", 2: "Uint32", 3: "Int64", 4: "Uint64"}
FIELDS = {f"{side}{i}": t for side in ("l", "r") for i, t in enumerate(TYPES.values())}
EXPRESSIONS = [(op, f"l{i}", f"r{j}") for op, i, j in product("%/+-*", range(8), range(8))]


def samples(dtype, rng):
    signed = dtype.startswith("Int")
    bits = int(dtype[3:] if signed else dtype[4:])
    low = -(1 << (bits - 1)) if signed else 0
    high = (1 << (bits - int(signed))) - 1
    return [None, 0, 1, 2, -1 if signed else high, -2 if signed else high - 1,
            low, high, low + 1, 7, 3, -7 if signed else 179, 1 << (bits - 2), rng.randint(low, high)]


def prepare(work):
    rng = random.Random(1377)
    rows = []
    for left, right in product(range(14), repeat=2):
        rows.append([samples(t, rng)[index] for index in (left, right) for t in TYPES.values()])
    columns = ", ".join(f"{k} {t}" for k, t in FIELDS.items())
    schema = f"CREATE TABLE `/Root/rem` (id Int64 NOT NULL, {columns}, PRIMARY KEY(id)) WITH (STORE=COLUMN);"
    values = []
    for i, row in enumerate(rows):
        literals = ["NULL" if v is None else f'CAST("{v}" AS {t})' for v, t in zip(row, FIELDS.values(), strict=True)]
        values.append(f"({i}l, {', '.join(literals)})")
    seed = f"UPSERT INTO `/Root/rem` (id, {', '.join(FIELDS)}) VALUES " + ",\n".join(values) + ";"
    outputs = [f"{x} {op} {y} AS v{i}" for i, (op, x, y) in enumerate(EXPRESSIONS)]
    query = ("PRAGMA YqlSelect='force';\nSELECT id, " + ", ".join([*FIELDS, *outputs])
             + " FROM `/Root/rem` ORDER BY id;")
    for name, text in (("schema.yql", schema), ("seed.yql", seed), ("query.yql", query),
                       ("config.conf", config(True, False))):
        (work / name).write_text(text)
    return rows


def run_kqprun_to_file(work, *, udfs=(), binary=None, parameters=()):
    with (work / "run.log").open("w") as log:
        subprocess.run([
            binary or KQPRUN / "kqprun", "--app-config", "config.conf", "--scheme-query", "schema.yql",
            *(arg for udf in udfs for arg in ("--udf", udf)),
            *(arg for param in parameters for arg in ("--param", param)),
            "--script-query", "seed.yql", "--script-query", "query.yql", "-C", "query", "-C", "query",
            "--node-count", "1", "--stats-mode", "none", "--stats-mode", "profile", "--plan-format", "json",
            "--script-plan-file", "/dev/null", "--script-plan-file", "plan.json",
            "--script-ast-file", "/dev/null", "--script-ast-file", "program.yql",
            "--result-file", "rows.json", "--result-format", "full-json",
        ], cwd=work, stdout=log, stderr=subprocess.STDOUT, timeout=180, check=True)
    return work / "rows.json"


def run_kqprun(work, *, udfs=(), binary=None, parameters=()):
    return run_kqprun_to_file(work, udfs=udfs, binary=binary, parameters=parameters).read_text()


def execute(work):
    return json.loads(run_kqprun(work))


def check(rows, result):
    columns = {k: Column(k, t, True) for k, t in FIELDS.items()}
    start = len(columns) + 1
    expressions = []
    for i, (op, left, right) in enumerate(EXPRESSIONS):
        args = [Scalar({"kind": "column", "column": k}, FIELDS[k], True) for k in (left, right)]
        expr = parse_expression(DEFAULT_SCALAR_HANDLERS[op](op, args).expression, "expr")
        inferred = infer_expression(expr, columns, "expr")
        output = result["columns"][start + i]
        native = TYPES[output["type"]["optional_type"]["item"]["type_id"]]
        if output["name"] != f"v{i}" or inferred.name != native or not inferred.nullable:
            raise ValueError(f"{op} on {left}, {right} has type {inferred}, expected optional {native}")
        expressions.append(expr)

    for index, (row, observed) in enumerate(zip(rows, result["rows"], strict=True)):
        cells = [None if "null_flag_value" in c else int(next(iter(c.values()))) for c in observed["items"]]
        if cells[:start] != [index, *row]:
            raise ValueError(f"Native input differs at row {index}")
        env = {k: Value(t, smt.bool_value(v is None), smt.int_value(v or 0))
               for (k, t), v in zip(FIELDS.items(), row, strict=True)}
        encoder = Encoder(smt.Script())
        for i, (expr, expected) in enumerate(zip(expressions, cells[start:], strict=True)):
            actual = encoder.evaluate(expr, env)
            if actual.is_null != smt.bool_value(expected is None) or (
                    expected is not None and actual.value != smt.int_value(expected)):
                raise ValueError(f"Row {index}, {EXPRESSIONS[i]} gave {actual}, native result {expected}")
    return len(rows) * len(expressions)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new directory for inputs, logs and outputs")
    work = parser.parse_args().work
    work.mkdir(parents=True)
    inputs = prepare(work)
    print(f"{check(inputs, execute(work))} integer results matched YDB")
