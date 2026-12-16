"""Reproducible, read-only SQL cases for logical optimizer differential testing."""

import argparse
from hashlib import sha256
from itertools import product
import json
from pathlib import Path


SCHEMA = "".join(
    f"CREATE TABLE `/Root/{table}` (id Int64 NOT NULL, k Int64, v Int64, PRIMARY KEY (id)) "
    "WITH (STORE=COLUMN);\n" for table in ("lhs", "rhs")
)

LEFT = "`/Root/lhs` AS l"
RIGHT = "`/Root/rhs` AS r"
LINKS = ("l.id = r.k", "l.k = r.id", "l.k = r.k", "l.v = r.k")
OUTER = ("l.v IS NOT NULL", "l.v IS NULL", "l.id < 3", "COALESCE(l.v, 0) > -1")
INNER = ("r.v IS NOT NULL", "r.v IS NULL", "r.id > 0", "COALESCE(r.k, 1) < 3")


def examples(link, outer, inner):
    """Vary the position of guards independently of uniqueness and nullability."""
    for kind in ("LEFT", "RIGHT", "FULL"):
        yield "outer_join", f"SELECT l.id AS a, r.id AS b FROM {LEFT} {kind} JOIN {RIGHT} ON {link} AND {inner} WHERE {outer}"
        yield "outer_join", f"SELECT l.id AS a, r.id AS b FROM {LEFT} {kind} JOIN {RIGHT} ON {link} AND {outer} WHERE {inner}"

    rhs = f"FROM {RIGHT} WHERE {link} AND {inner}"
    for predicate in (f"EXISTS (SELECT 1 {rhs})", f"NOT EXISTS (SELECT 1 {rhs})", f"l.v IN (SELECT r.v {rhs})"):
        for connective in ("AND", "OR"):
            yield "membership", f"SELECT l.id FROM {LEFT} WHERE {outer} {connective} {predicate}"

    for suffix in ("", " ORDER BY r.id LIMIT 1", " ORDER BY r.id DESC LIMIT 1 OFFSET 1"):
        subquery = f"(SELECT r.v {rhs}{suffix})"
        yield "scalar", f"SELECT l.id FROM {LEFT} WHERE {outer} AND l.v > {subquery}"
        yield "scalar", f"SELECT l.id, {subquery} AS x FROM {LEFT} WHERE {outer}"

    for value in ("COUNT(r.v)", "COUNT(DISTINCT r.k)", "SUM(r.v)", "SUM(DISTINCT r.v)", "MIN(r.id)", "MAX(r.v)"):
        yield "grouped", (f"SELECT l.k, {value} AS x FROM {LEFT} LEFT JOIN {RIGHT} ON {link} AND {inner} "
                          f"WHERE {outer} GROUP BY l.k")

    for value in ("MAX(r.v)", "COUNT(r.v)", "MIN(r.k)"):
        subquery = f"(SELECT {value} {rhs})"
        yield "correlated", f"SELECT l.id, {subquery} AS x FROM {LEFT} WHERE {outer}"
        yield "correlated", f"SELECT l.id FROM {LEFT} WHERE {outer} OR l.v < {subquery}"

    for kind in ("INNER", "LEFT", "RIGHT"):
        source = f"FROM {LEFT} {kind} JOIN {RIGHT} ON {link} AND {inner} WHERE {outer}"
        for suffix in ("ORDER BY l.id LIMIT 1", "ORDER BY l.id DESC LIMIT 2 OFFSET 1"):
            yield "top", f"SELECT l.id {source} {suffix}"


def _cases(index, link, outer, inner, scalar_limits):
    if not scalar_limits:
        for j, (family, text) in enumerate(examples(link, outer, inner)):
            yield f"{index:02d}-{family}-{j:02d}.sql", family, text
        return

    # All four correlations, plus a NULL inner payload and a rejected
    # outer row on the first link. Keep the original scalar case IDs.
    predicates = {(OUTER[0], INNER[0])}
    if link == LINKS[0]:
        predicates.update(((OUTER[0], INNER[1]), (OUTER[1], INNER[0])))
    if (outer, inner) not in predicates:
        return
    suffixes = {
        "sort": "ORDER BY l.id", "top": "ORDER BY l.id LIMIT 1",
        "skip": "ORDER BY l.id DESC LIMIT 1 OFFSET 1", "other": "ORDER BY l.v, l.id LIMIT 2",
        "take": "LIMIT 1", "offset": "LIMIT 1 OFFSET 1",
        "zero": "LIMIT 0", "sort0": "ORDER BY l.id LIMIT 0",
    }
    for j, (family, query) in enumerate(examples(link, outer, inner)):
        if family != "scalar" or " LIMIT " in query:
            continue
        for tag, suffix in suffixes.items():
            yield f"{tag}-{index:02d}-{j}.sql", "scalar_limits", f"{query} {suffix}"
        if " AS x " in query:
            yield f"output-{index:02d}-{j}.sql", "scalar_limits", f"{query} ORDER BY x LIMIT 1"


def generate(directory, *, scalar_limits=False):
    queries = directory / "queries"
    queries.mkdir(parents=True)
    (directory / "schema.sql").write_text(SCHEMA)
    manifest = {}
    seen = set()
    for i, (link, outer, inner) in enumerate(product(LINKS, OUTER, INNER)):
        for name, family, text in _cases(i, link, outer, inner, scalar_limits):
            data = (text + ";\n").encode()
            digest = sha256(data).hexdigest()
            if digest in seen:
                raise ValueError(f"duplicate SQL case {name}")
            seen.add(digest)
            (queries / name).write_bytes(data)
            manifest[name] = dict(sha256=digest, family=family, link=link, outer=outer, inner=inner)
    (directory / "inputs.json").write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n")
    return manifest


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--scalar-limits", action="store_true", help="generate the separate result-slice suite")
    args = parser.parse_args()
    print(len(generate(args.directory, scalar_limits=args.scalar_limits)), "generated SQL queries")
