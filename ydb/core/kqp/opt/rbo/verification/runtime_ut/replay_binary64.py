"""Check the exact calls used for Double witness replay against one YDB query."""

import argparse
from itertools import product
import json
import math
import os
from pathlib import Path
import subprocess

from replay_integer_arithmetic import TYPES, run_kqprun
from replay_scalar_demand import config
from replay_tpcds_shuffle import ROOT
from rbo_verifier import floating, smt


INPUTS = tuple(product((0, 1, 2, 4), repeat=2))


def prepare(work):
    table = "`/Root/numbers`"
    columns = {f"a{i}": name for i, name in enumerate(TYPES.values())}
    fields = ", ".join(f"{key} {name}" for key, name in columns.items())
    schema = (f"CREATE TABLE {table} (id Int64 NOT NULL, x Double, y Double, {fields}, "
              "PRIMARY KEY(id)) WITH (STORE=COLUMN);")
    values = []
    for i, (x, y) in enumerate(INPUTS):
        integers = ", ".join(f"CAST({x} AS {name})" for name in columns.values())
        values.append(f"({i}l, {x}.0, {y}.0, {integers})")
    seed = f"UPSERT INTO {table} (id, x, y, {', '.join(columns)}) VALUES " + ",\n".join(values) + ";"
    outputs = [f"x {op} y AS v{i}" for i, op in enumerate("+-*/%")]
    outputs.append("Math::Sqrt(x) AS s")
    outputs.append("Math::Sqrt(x / y) AS root_ratio")
    outputs.extend(f"CAST({key} AS Double) AS c{i}" for i, key in enumerate(columns))
    query = f"PRAGMA YqlSelect='force';\nSELECT id, x, y, {', '.join(outputs)} FROM {table} ORDER BY id;"
    for name, text in (("schema.yql", schema), ("seed.yql", seed), ("query.yql", query),
                       ("config.conf", config(True, False))):
        (work / name).write_text(text)


def check(work, solver):
    output = run_kqprun(work, udfs=[ROOT / "yql/essentials/udfs/common/math/libmath_udf.so"])
    # kqprun full-json writes unquoted special floating values.
    for name in ("nan", "-nan", "inf", "-inf"):
        output = output.replace('"double_value":' + name + '}', '"double_value":"' + name + '"}')
    script = smt.Script()
    kernel = floating.Kernel(script)
    observed = []
    for index, ((x, y), row) in enumerate(zip(INPUTS, json.loads(output)["rows"], strict=True)):
        key, left, right, *values = row["items"]
        if (key["int64_value"], left["double_value"], right["double_value"]) != (index, x, y):
            raise ValueError(f"Native input differs at row {index}")
        a = floating.Binary64(floating.exact_bits(x))
        b = floating.Binary64(floating.exact_bits(y))
        calls = [op(a, b) for op in (kernel.add, kernel.sub, kernel.mul, kernel.div, kernel.rem)]
        calls.append(kernel.sqrt(a) if x != 2 else None)
        calls.append(kernel.sqrt(kernel.div(a, b)) if x == y == 0 else None)
        calls.extend(kernel.from_integer(smt.int_value(x), name) for name in TYPES.values())
        for cell, call in zip(values, calls, strict=True):
            if call is None:
                continue
            value = float(cell["double_value"])
            observed.append(floating.is_nan(call) if math.isnan(value)
                            else smt.eq(call.bits, floating.exact_bits(value)))

    facts = floating.replay_facts(kernel.primitives)
    script.assert_obligation(smt.TRUE)
    # First rule out inconsistent facts, then require every sampled
    # interpretation to match every native result (modulo NaN payloads).
    for query, answer in ((facts, "sat"), (smt.and_(facts, smt.not_(smt.and_(*observed))), "unsat")):
        formula = script.render_branch(query, timeout_ms=10000)
        (work / f"expect-{answer}.smt2").write_text(formula)
        result = subprocess.run([solver, "-in", "-smt2"], input=formula, text=True,
                                capture_output=True, check=True, timeout=15)
        if result.stdout.strip() != answer:
            raise ValueError(f"Expected {answer}, got {result.stdout}")
    print(f"{len(observed)} native results agreed with {len(set(observed))} distinct binary64 facts")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new directory for inputs, logs and outputs")
    parser.add_argument("--solver", default=os.environ.get("RBO_Z3", "z3"))
    args = parser.parse_args()
    args.work.mkdir(parents=True)
    prepare(args.work)
    check(args.work, args.solver)
