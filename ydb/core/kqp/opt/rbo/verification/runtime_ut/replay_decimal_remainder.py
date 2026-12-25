"""Check DecimalMod against MiniKQL for special values and integer cutoffs."""

import argparse
from decimal import Decimal
from itertools import product
from pathlib import Path

from replay_integer_arithmetic import execute
from replay_scalar_demand import config

from native_adapter.scalars import DEFAULT_SCALAR_HANDLERS, Scalar
from rbo_verifier import smt
from rbo_verifier.expression_types import infer_expression
from rbo_verifier.snapshot_reader import parse_expression
from rbo_verifier.ir import Column
from rbo_verifier.scalar import Encoder, Value


TYPE = "Decimal(7,2)"
FIELDS = {"x": TYPE, "y": TYPE, "d": "Int64", "u": "Uint64"}
DIVISORS = ("y", "d", "u", 0, 100000)
INF = 10**35
SPECIAL = {"inf": INF, "-inf": -INF, "nan": INF + 1}


def prepare(work):
    decimals = ["-99999.99", "-7.25", "-3.00", "-0.01", "0", "0.01", "2.1", "3.00", "7.25",
                "99999.99", "inf", "-inf", "nan", None]
    signed = [-2**63, -100001, -100000, -99999, -2, -1, 0, 1, 3, 99999, 100000, 100001, 2**63 - 1, None]
    unsigned = [0, 1, 2, 7, 99999, 100000, 100001, 2**32 - 1, 2**63 - 1, 2**63, 2**64 - 2, 2**64 - 1, 3, None]
    rows = [(x, *rhs) for x, rhs in product(decimals, zip(decimals, signed, unsigned, strict=True))]
    columns = ", ".join(f"{k} {t}" for k, t in FIELDS.items())
    schema = f"CREATE TABLE `/Root/rem` (id Int64 NOT NULL, {columns}, PRIMARY KEY(id)) WITH (STORE=COLUMN);"
    values = []
    for i, row in enumerate(rows):
        literals = ["NULL" if v is None else f'CAST("{v}" AS {t})' for v, t in zip(row, FIELDS.values(), strict=True)]
        values.append(f"({i}l, {', '.join(literals)})")
    seed = "UPSERT INTO `/Root/rem` (id,x,y,d,u) VALUES " + ",\n".join(values) + ";"
    outputs = ", ".join(f"x % {r} AS v{i}" for i, r in enumerate(DIVISORS))
    query = f"PRAGMA YqlSelect='force';\nSELECT id,x,y,d,u,{outputs} FROM `/Root/rem` ORDER BY id;"
    for name, text in (("schema.yql", schema), ("seed.yql", seed), ("query.yql", query),
                       ("config.conf", config(True, False))):
        (work / name).write_text(text)
    return rows


def coefficient(value):
    if not isinstance(value, str):
        return value
    return SPECIAL[value] if value in SPECIAL else int(Decimal(value) * 100)


def decode(cell):
    if "null_flag_value" in cell:
        return None
    if "low_128" in cell:
        bits = cell["low_128"] | (cell.get("high_128", 0) << 64)
        return bits - 2**128 if bits >= 2**127 else bits
    return int(next(iter(cell.values())))


def check(rows, result):
    fields = {k: Scalar({"kind": "column", "column": k}, t, True) for k, t in FIELDS.items()}
    schema = {k: Column(k, t, True) for k, t in FIELDS.items()}
    start = len(fields) + 1
    expressions = []
    for i, divisor in enumerate(DIVISORS):
        right = (fields[divisor] if isinstance(divisor, str) else
                 Scalar({"kind": "literal", "type": "Int32", "value": divisor}, "Int32", False))
        scalar = DEFAULT_SCALAR_HANDLERS["DecimalMod"]("DecimalMod", [fields["x"], right])
        expr = parse_expression(scalar.expression, "expr")
        inferred = infer_expression(expr, schema, "expr")
        output = result["columns"][start + i]
        native = output["type"]["optional_type"]["item"]["decimal_type"]
        if native != {"precision": 7, "scale": 2} or inferred.name != TYPE or not inferred.nullable:
            raise ValueError(f"Unexpected types for x % {divisor}: {inferred}, {output}")
        expressions.append(expr)

    for index, (row, observed) in enumerate(zip(rows, result["rows"], strict=True)):
        cells = list(map(decode, observed["items"]))
        if cells[:start] != [index, *map(coefficient, row)]:
            raise ValueError(f"Native input differs at row {index}")
        env = {k: Value(t, smt.bool_value(v is None), smt.int_value(v or 0))
               for (k, t), v in zip(FIELDS.items(), cells[1:start], strict=True)}
        encoder = Encoder(smt.Script())
        for i, (expr, expected) in enumerate(zip(expressions, cells[start:], strict=True)):
            actual = encoder.evaluate(expr, env)
            if (actual.is_null != smt.bool_value(expected is None)
                    or (expected is not None and actual.value != smt.int_value(expected))):
                raise ValueError(f"Row {index}, x % {DIVISORS[i]} gave {actual}, native result {expected}")
            if expected is not None and abs(expected) < INF and abs(expected) > actual.decimal_finite_abs_bound:
                raise ValueError(f"Row {index}, x % {DIVISORS[i]} exceeded the finite coefficient bound")
    return len(rows) * len(expressions)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new directory for inputs, logs and outputs")
    work = parser.parse_args().work
    work.mkdir(parents=True)
    inputs = prepare(work)
    print(f"{check(inputs, execute(work))} Decimal remainders matched YDB")
