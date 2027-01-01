"""Check the finite text facts against both optimizer modes on a fresh table."""

import argparse
import json
from pathlib import Path

from replay_integer_arithmetic import run_kqprun_to_file
from replay_scalar_demand import config
from rbo_verifier.text_facts import replace_all, transform


SCHEMA = "CREATE TABLE `/Root/M` (id Int32 NOT NULL, v Utf8, PRIMARY KEY (id)) WITH (STORE=COLUMN);"
VALUES = [c + "aB aA" + c for c in map(chr, range(128))] + ["", "Aa aaA", "AaD ZcÉé😀ﬁ", "🍔é☀😀", None]
MAPPINGS = ("ToUpper", "ToLower", "ToTitle", "Strip")
PAIRS = (("a", "X"), ("aa", "y"), ("", "z"), ("é", "y"))


def literal(value):
    if value is None:
        return "NULL"
    return '"' + "".join(f"\\x{byte:02x}" for byte in value.encode()) + '"u'


def query():
    expressions = [
        *(f"Unicode::{name}(v)" for name in MAPPINGS),
        *(f"Unicode::ReplaceAll(v, {literal(pattern)}, {literal(new)})" for pattern, new in PAIRS),
        "Unicode::Substring(v, 1ul, 2ul)",
        "Substring(CAST(v AS String), 1u, 2u)",
        "Substring(CAST(v AS String), 2u, 4294967295u)",
    ]
    outputs = ",\n".join(f"{e} AS c{i}" for i, e in enumerate(expressions))
    return f"PRAGMA YqlSelect='force';\nSELECT id, v,\n{outputs}\nFROM `/Root/M` ORDER BY id;\n"


def cell(item):
    if "bytes_value" in item:
        # Full JSON may contain raw bytes from the middle of a UTF-8 character.
        return item["bytes_value"].encode("utf-8", errors="surrogateescape")
    if "text_value" in item:
        return item["text_value"]
    if "int32_value" in item:
        return item["int32_value"]
    if "null_flag_value" in item:
        return None
    raise ValueError(f"unrecognized field {item!r}")


def expected(value):
    if value is None:
        return [None] * (len(MAPPINGS) + len(PAIRS) + 3)
    data = value.encode()
    # Ellipsis explicitly excludes mappings outside the model.
    mappings = [transform("Unicode." + name, data) for name in MAPPINGS]
    return [
        *(m.decode() if m is not None else ... for m in mappings),
        *(replace_all(value, pattern, new) for pattern, new in PAIRS),
        value[1:3], data[1:3], data[2:],
    ]


def check(path):
    rows = json.loads(path.read_text(encoding="utf-8", errors="surrogateescape"))["rows"]
    checked = 0
    for i, (row, value) in enumerate(zip(rows, VALUES, strict=True)):
        key, stored, *outputs = map(cell, row["items"])
        if (key, stored) != (i, value):
            raise ValueError(f"unexpected input at row {i} in {path}")
        for j, (actual, wanted) in enumerate(zip(outputs, expected(value), strict=True)):
            if wanted is ...:
                continue
            if wanted != actual:
                raise ValueError(f"{path} row {i}, c{j} returned {actual!r}, expected {wanted!r}")
            checked += 1
    return checked


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kqprun", required=True, type=Path)
    parser.add_argument("--unicode-udf", required=True, type=Path)
    parser.add_argument("--work", required=True, type=Path)
    args = parser.parse_args()
    seed = ",\n".join(f"({i}, {literal(t)})" for i, t in enumerate(VALUES))
    for mode in ("legacy", "new"):
        work = args.work / mode
        work.mkdir(parents=True)
        (work / "config.conf").write_text(config(mode == "new", False))
        (work / "schema.yql").write_text(SCHEMA)
        (work / "seed.yql").write_text(f"UPSERT INTO `/Root/M` (id, v) VALUES {seed};")
        (work / "query.yql").write_text(query())
        path = run_kqprun_to_file(work, udfs=(args.unicode_udf.resolve(),), binary=args.kqprun.resolve())
        print(f"{mode} matched {check(path)} fields in {len(VALUES)} rows")


if __name__ == "__main__":
    main()
