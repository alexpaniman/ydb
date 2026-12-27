"""Replay Decimal key examples in legacy and new RBO using an existing kqprun."""

import argparse
import json
from pathlib import Path

from replay_integer_arithmetic import run_kqprun
from replay_scalar_demand import config
from replay_tpcds_shuffle import BENCHMARK


Q2 = """UPSERT INTO region (r_regionkey, r_name) VALUES (1, 'EUROPE'u);
UPSERT INTO nation (n_nationkey, n_regionkey, n_name) VALUES (1, 1, 'A'u);
UPSERT INTO supplier (s_suppkey, s_nationkey, s_name) VALUES (1l, 1, 'S'u);
UPSERT INTO part (p_partkey, p_size, p_type) VALUES (1l, 15, 'BRASS'u);
UPSERT INTO partsupp (ps_partkey, ps_suppkey, ps_supplycost) VALUES (1l, 1l, {cost});"""

Q15 = """UPSERT INTO supplier (s_suppkey, s_name) VALUES (1l, 'S'u);
UPSERT INTO lineitem (l_orderkey, l_linenumber, l_shipdate, l_suppkey, l_extendedprice, l_discount)
VALUES (1l, 1, Date('1996-01-01'), 1l, {price}, {discount});"""

TABLES = """CREATE TABLE L (id Int32 NOT NULL, x Decimal(10,0), a Int32, PRIMARY KEY (id)) WITH (STORE=COLUMN);
CREATE TABLE R (id Int32 NOT NULL, x Decimal(10,0), a Int32, PRIMARY KEY (id)) WITH (STORE=COLUMN);"""
SEED = """UPSERT INTO L (id, x, a) VALUES (1, Decimal("nan",10,0), 1);
UPSERT INTO R (id, x, a) VALUES (2, Decimal("nan",10,0), 1);"""
SELECT = "PRAGMA YqlSelect = 'force';\n"


def cases():
    schema = (BENCHMARK / "schema/tpch.sql").read_text().replace(");", ") WITH (STORE=COLUMN);")
    q2 = (BENCHMARK / "yql-tpch/q2.yql").read_text()
    q15 = (BENCHMARK / "yql-tpch/q15.yql").read_text()

    def literal(value):
        return "NULL" if value is None else f'Decimal("{value}",12,2)'

    # Each input has one eligible supplier. A NULL or NaN aggregate
    # cannot satisfy the ordinary scalar equality in the WHERE clause.
    for label, amount, matches in (("nan", "nan", False), ("null", None, False),
                                   ("finite", "5", True), ("infinity", "inf", True)):
        yield "q2-" + label, schema, Q2.format(cost=literal(amount)), q2, [1] if matches else []
        seed = Q15.format(price=literal(amount), discount=literal("0"))
        yield "q15-" + label, schema, seed, q15, [1] if matches else []

    # The subtraction overflows Decimal(12,2) to positive infinity.
    # Zero times infinity is NaN, even though both stored values are finite.
    seed = Q15.format(price=literal("0"), discount=literal("-9999999999"))
    yield "q15-overflow", schema, seed, q15, []
    yield "scalar", TABLES, SEED, SELECT + "SELECT x = x AS same FROM L;", [False]
    yield "join", TABLES, SEED, SELECT + "SELECT l.id FROM L AS l JOIN R AS r ON l.x = r.x;", []
    mark = "SELECT l.x IN (SELECT r.x FROM R AS r WHERE l.a = r.a) AS hit FROM L AS l;"
    yield "mark", TABLES, SEED, SELECT + mark, [False]


def replay(work, binary, new, case, schema, seed, query):
    work.mkdir(parents=True, exist_ok=False)
    for name, text in (("config.conf", config(new, False)), ("schema.yql", schema),
                       ("seed.yql", seed), ("query.yql", query)):
        (work / name).write_text(text)
    rows = json.loads(run_kqprun(work, binary=binary)).get("rows", ())
    # Report the selected part or supplier ID. The complete result,
    # including the signed 128-bit revenue, stays in rows.json.
    index = 3 if case.startswith("q2-") else 0
    field = "int64_value" if case.startswith("q") else "int32_value" if case == "join" else "bool_value"
    return [row["items"][index][field] for row in rows]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--kqprun", type=Path, help="override the local kqprun executable")
    args = parser.parse_args()
    binary = args.kqprun.resolve() if args.kqprun else None
    for case, schema, seed, query, expected in cases():
        result = {"case": case, "expected": expected}
        for mode in ("legacy", "new"):
            result[mode] = replay(args.work / f"{case}-{mode}", binary, mode == "new", case, schema, seed, query)
        print(json.dumps(result), flush=True)


if __name__ == "__main__":
    main()
