"""Check Boolean and UTC SafeCast assumptions against a native new-RBO query."""

import argparse
from datetime import datetime, timedelta
from pathlib import Path

from replay_integer_arithmetic import config, execute


UTC_LIMITS = {"Date": 49_673, "Datetime": 4_291_747_200, "Timestamp": 4_291_747_200_000_000}
FIELDS = {"signed_value": "Int32", "unsigned_value": "Uint64", "flag": "Bool",
          "d": "Date", "dt": "Datetime", "ts": "Timestamp"}
TARGETS = {
    "Int32": ("Bool", *UTC_LIMITS), "Uint64": ("Bool", *UTC_LIMITS),
    "Bool": ("Int32", "Uint64", "Double", "String", "Utf8", "Int8", "Int64"),
    **{source: ("Double", "Utf8") for source in UTC_LIMITS},
}
CASTS = [(field, dst) for field, src in FIELDS.items() for dst in TARGETS[src]]


def samples():
    edges = [None, 0, 1, -1, 2, -2, 127, 254, 65535, 65536, 2**31 - 1, -(2**31), 2**32 - 1, 2**63, 2**64 - 1]
    for limit in UTC_LIMITS.values():
        edges.extend([limit - 1, limit])
    for i, x in enumerate(edges):
        if x is None:
            yield dict.fromkeys(FIELDS)
        else:
            yield {"signed_value": x if -(2**31) <= x < 2**31 else None,
                   "unsigned_value": x if x >= 0 else None, "flag": i % 2 == 0,
                   **{k: x if 0 <= x < UTC_LIMITS[t] else None for k, t in FIELDS.items() if t in UTC_LIMITS}}


def literal(value, src):
    if value is None:
        return "NULL"
    if src == "Bool":
        return str(value).lower()
    if src in UTC_LIMITS:
        return f"CAST({value}ul AS {src})"
    return f'CAST("{value}" AS {src})'


def expected(value, src, dst):
    if value is None:
        return None
    if dst in UTC_LIMITS:
        return value if 0 <= value < UTC_LIMITS[dst] else None
    if dst == "Bool":
        return value != 0
    if src == "Bool":
        return str(value).lower() if dst in ("String", "Utf8") else int(value)
    if dst == "Double":
        return value  # The entire UTC domain fits in 53 bits.
    unit = {"Date": "days", "Datetime": "seconds", "Timestamp": "microseconds"}[src]
    instant = datetime(1970, 1, 1) + timedelta(**{unit: value})
    return instant.date().isoformat() if src == "Date" else instant.isoformat() + "Z"


def check(work):
    rows = list(samples())
    columns = ", ".join(f"{k} {t}" for k, t in FIELDS.items())
    schema = f"CREATE TABLE `/Root/t` (id Int64 NOT NULL, {columns}, PRIMARY KEY(id)) WITH (STORE=COLUMN);"
    values = []
    for i, row in enumerate(rows):
        cells = [literal(row[k], t) for k, t in FIELDS.items()]
        values.append(f"({i}l, {', '.join(cells)})")
    seed = f"UPSERT INTO `/Root/t` (id, {', '.join(FIELDS)}) VALUES " + ",\n".join(values) + ";"
    outputs = []
    for i, (k, dst) in enumerate(CASTS):
        expr = f"CAST({k} AS {dst})"
        # KQP full-json rounds large Doubles to 15 digits. Read back the
        # integral payload before serialization to retain each microsecond.
        if FIELDS[k] == "Timestamp" and dst == "Double":
            expr = f"CAST({expr} AS Uint64)"
        outputs.append(f"{expr} AS v{i}")
    query = "PRAGMA YqlSelect='force';\nSELECT id, " + ", ".join(outputs) + " FROM `/Root/t` ORDER BY id;"
    for name, text in (("schema.yql", schema), ("seed.yql", seed), ("query.yql", query),
                       ("config.conf", config(True, False))):
        (work / name).write_text(text)
    for i, (row, result) in enumerate(zip(rows, execute(work)["rows"], strict=True)):
        key, *cells = result["items"]
        if int(key["int64_value"]) != i:
            raise ValueError(f"Expected row {i}, got {key}")
        for (k, dst), cell in zip(CASTS, cells, strict=True):
            (kind, actual), = cell.items()
            if kind == "null_flag_value":
                actual = None
            elif kind in ("int64_value", "uint64_value"):
                actual = int(actual)
            want = expected(row[k], FIELDS[k], dst)
            if actual != want:
                raise ValueError(f"Row {i}, {FIELDS[k]}({row[k]}) to {dst} gave {actual}, expected {want}")
    return len(rows) * len(CASTS)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new directory for inputs, logs and outputs")
    work = parser.parse_args().work
    work.mkdir(parents=True)
    print(f"{check(work)} scalar cast results matched YDB")
