"""Recheck the relational witnesses of a full native history report in SQLite.

The two queries express the original SQL and the effect of a specific rewrite.
They run without the verifier's scalar encoding, lowering or proof rules.
Edits that change task placement have no single-node SQL equivalent.
"""

import argparse
from collections import Counter
from contextlib import closing
import hashlib
import json
from pathlib import Path
import re
import sqlite3

from replay_history import EXPECTED, finite_double

from offline.history.native_cases import EXPERIMENTS, STAGES
from tools.regression_inputs import FIXTURES, saved_inputs


# Each replacement applies exactly once to the checked-in query. No SQL or
# identifiers from the report are executed. Only data values are bound.
OMIT_RANGE = (" AND a.id>b.id", "")
CHANGES = {
    "pull-up-map": ("x.computed AS computed", "IIF(x.p IS NULL,7,NULL) AS computed"),
    "lost-residual": (" AND b.c=c.b", ""),
    "drop-xz": ("x.c=z.id AND ", ""),
    "drop-yz": (" AND y.c=z.b", ""),
    "null-rejecting": ("LEFT JOIN", "INNER JOIN"),
    "wrong-pair": ("x.c=y.c AND x.b=y.b", "x.c=y.b AND x.b=y.c"),
    "opposite-top": ("ASC LIMIT", "DESC LIMIT"),
    "distinct-group-expression": ("SELECT DISTINCT", "SELECT"),
    "existence": ("WHERE EXISTS", "WHERE NOT EXISTS"),
    "left-residual": OMIT_RANGE,
    "semi-residual": OMIT_RANGE,
    "anti-negated-filter": (" AND a.id>b.id", " AND a.id<=b.id"),
    "grouped-equality": (" AND b.c=c.id", ""),
    "lossy-closure": (" ORDER BY a, c", " AND a.k=c.id ORDER BY a, c"),
    "implicit-closure": (" AND c.id=b.id", " AND c.id=b.id AND a.k=c.k"),
    "full-using-coalesce": ("COALESCE(a.b,b.b)", "a.b"),
}
ROUTING = {"full-null-group", "reversed-shuffle", "late-key-cast", "late-explicit-cast", "different-scales",
           "lookup-hash", "lookup-chain"}
COLUMNS = {"A": "id b c s", "B": "id b c", "C": "id b", "Nums": "k", "Decs": "id k",
           "LeftNums": "id k", "DoubleKeys": "pk id k", "RightNums": "id k"}


def statements(kind, query):
    sql = "\n".join(line for line in query.splitlines() if not line.startswith("PRAGMA"))
    if kind == "pull-up-map":
        sql = sql.replace("IF(", "IIF(")
    if kind == "lossy-closure":
        # Make both implicit YQL promotions to binary64 explicit. Comparing
        # the original integer directly with a REAL can retain more precision.
        for key in ("a.k", "c.id"):
            sql = sql.replace(f"{key}=CAST(b.k AS Double)", f"CAST({key} AS REAL)=CAST(b.k AS REAL)")
    if kind == "implicit-closure":
        for key in ("a.k", "c.k"):
            sql = sql.replace(f"{key}=b.k", f"CAST({key} AS REAL)=b.k")
    old, new = CHANGES[kind]
    if sql.count(old) != 1:
        raise ValueError(f"{kind}: expected a single occurrence of {old!r}")
    return sql, sql.replace(old, new)


def execute(pair, data):
    with closing(sqlite3.connect(":memory:")) as db:
        for path, rows in data.items():
            match = re.search(r";path:\d+:/Root/(\w+);", path)
            if not match or match[1] not in COLUMNS:
                raise ValueError(f"unexpected input table {path}")
            table = match[1]
            columns = COLUMNS[table].split()
            # The first column is the primary key in every selected table.
            db.execute(f"CREATE TABLE `/Root/{table}` ({', '.join(columns)}, PRIMARY KEY ({columns[0]})) WITHOUT ROWID")
            for row in rows:
                if row.keys() != set(columns):
                    raise ValueError(f"{table}: unexpected input columns {row.keys()}")
                # The unused Decimal coefficient in FloatClosure can exceed
                # SQLite's integer range. Preserve its digits as text.
                values = [str(row[k]) if (table, k) == ("Decs", "k") else row[k] for k in columns]
                if table == "DoubleKeys":
                    values[columns.index("k")] = finite_double(row["k"])
                db.execute(f"INSERT INTO `/Root/{table}` VALUES ({','.join('?' * len(columns))})", values)
        return [db.execute(sql).fetchall() for sql in pair]


def fixture_hash(text):
    return hashlib.sha256((text + "\n").encode()).hexdigest()


def check(report):
    if report["format"] != "ydb-rbo-native-historical-mutations-v1" or not report["passed"]:
        raise ValueError("expected a passing native history report")
    schema, queries = saved_inputs(FIXTURES / "optimizer-history.sql")
    expected = {f"{t.name}/{stage}": (t, STAGES[stage]) for t in EXPERIMENTS if t.edit for stage in t.stages}
    if {t.name for t, _ in expected.values()} != CHANGES.keys() | ROUTING:
        raise ValueError("classify each native edit as a SQL change or a routing change")
    comparisons = []
    for result in report["results"]:
        if result["origin"] != "injected":
            continue
        name = result["id"]
        test, stage = expected.pop(name, (None, None))
        if (test is None or test.name != result["kind"] or test.query != result["query"]
                or stage != result["stage"] or result["outcome"] != "DETECTED"):
            raise ValueError(f"{name}: unexpected or repeated native case")
        if test.name in ROUTING:
            continue
        query = queries[test.query + ".sql"]
        hashes = result["sha256"]
        if hashes["query"] != fixture_hash(query) or hashes["schema"] != fixture_hash(schema):
            raise ValueError(f"{name}: the SQL fixture has changed")
        pair = statements(test.name, query)
        inputs = {"normal": result["verdict"]["witness"], "explicit": result["explicit"]["witness"],
                  "fixed": result["fixed_input"]}
        for source, data in inputs.items():
            original, changed = execute(pair, data)
            if source == "fixed" and [list(row) for row in original] != EXPECTED[test.query]:
                raise ValueError(f"{name}: original SQL returned {original} on the fixed input")
            if Counter(original) == Counter(changed):
                raise ValueError(f"{name}: {source} input did not distinguish the SQL queries")
            comparisons.append(dict(case=name, source=source, original=original, changed=changed))
    if expected:
        raise ValueError(f"missing native edits {sorted(expected)}")
    return comparisons


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path)
    parser.add_argument("--details", action="store_true", help="include the two result sets for each input")
    args = parser.parse_args()
    checks = check(json.loads(args.report.read_bytes()))
    print(json.dumps({"sqlite": sqlite3.sqlite_version, "edits": len({r["case"] for r in checks}),
                      "differences": len(checks), "routing_excluded": sorted(ROUTING),
                      **({"results": checks} if args.details else {})}))
