"""Replay joined-scalars captures and check the guard inputs independently in SQLite."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from contextlib import closing
from itertools import combinations, product
from pathlib import Path
import re
import sqlite3

from native_adapter.cli import load_for_verification
from native_adapter.tests.check_global_results import remove_distinct
from rbo_verifier import verify
from rbo_verifier.ir import decode_table_identity
from tools.regression_inputs import joined_scalar_examples


def queries(sql):
    """Run the exact lookup and the rows forcing a read as two independent queries."""
    statement = re.sub(r"(\d)l\b", r"\1", sql.splitlines()[1])
    start = statement.index("(SELECT ")
    end = statement.index(")", start)
    if statement[:start].endswith(" WHERE x = "):
        # A nullable probe may skip the comparison. ORDER BY and TopSort
        # both require testing the complete input.
        probe = statement[:start].removesuffix(" = ") + " IS NOT NULL"
    else:
        probe = statement[:start] + "NULL" + statement[end + 1:]
    return statement[start + 1:end], probe


def populate(db, table, rows):
    name = f"`/Root/{table}`"
    db.execute(f"DELETE FROM {name}")
    db.executemany(f"INSERT INTO {name} VALUES (?, ?)", rows)


def first_unread(db, lookup, probe):
    """Search representative databases independently of the captured IR and solver."""
    for size in range(1, 5):
        for lhs in ((), ((7, None),), ((7, None), (8, None))):
            if len(lhs) > size:
                continue
            populate(db, "lhs", lhs)
            # At least one of the tables reaches this bound. A UNION
            # can fill the lookup even when the probe table is empty.
            counts = range(size + 1) if len(lhs) == size else (size,)
            for count in counts:
                for keys in combinations((-7, -1, 1, 7, 8), count):
                    for values in product((None, 1, 7, 8), repeat=count):
                        populate(db, "rhs", zip(keys, values))
                        if db.execute(probe).fetchone() is None and len(db.execute(lookup).fetchmany(2)) == 2:
                            return size
    return None


def replay(db, witness, lookup, probe, *, mutation=False):
    for table in ("lhs", "rhs"):
        populate(db, table, ())
    for identity, rows in witness.items():
        name = decode_table_identity(identity)["path"].removeprefix("/Root/")
        if name not in ("lhs", "rhs"):
            raise AssertionError(identity)
        populate(db, name, ((r["id"], r["x"]) for r in rows))
    count = len(db.execute(lookup).fetchall())
    reads = db.execute(probe).fetchone() is not None
    if mutation:
        copies = db.execute(lookup.replace("SELECT DISTINCT ", "SELECT ")).fetchall()
        if count != 1 or len(copies) < 2 or not reads:
            raise AssertionError((witness, lookup, probe))
    elif count < 2 or reads:
        raise AssertionError((witness, lookup, probe))


def check(case):
    directory, sql, solver = case
    raw, checked = (load_for_verification(directory / f"native-structure-{i}.json", explicit_rows=True)[0]
                    for i in (0, 1))
    lookup, probe = queries(sql)
    with closing(sqlite3.connect(":memory:")) as db:
        for table in ("lhs", "rhs"):
            db.execute(f"CREATE TABLE `/Root/{table}` (id INTEGER PRIMARY KEY, x INTEGER)")
        first = first_unread(db, lookup, probe)
        for left, right in ((raw, checked), (checked, raw)):
            for bound in (1, 2, 3, 4, 10**18):
                problem = verify.build_transformation_pair_problem(
                    left, right, bound, 10000, observation_snapshot=raw, explicit_rows=bound <= 4)
                result = verify.solve(problem, solver, bound, 10000)
                expected = "UNKNOWN" if first is not None and first <= bound else "VERIFIED_BOUNDED"
                if result.status != expected:
                    raise AssertionError((directory, left is raw, bound, first, result.to_json()))
                if bound == 10**18:
                    if problem.solver_row_bound != (4 if lookup.count("`/Root/rhs` AS") == 2 else 2):
                        raise AssertionError((directory, problem.solver_row_bound))
                    if first is not None:
                        query, = verify.query_diagnostic_obligations(
                            problem, [problem.soundness_exclusion], solver, 10000, include_inputs=True)
                        if query.status != "sat":
                            raise AssertionError((directory, query.status))
                        replay(db, verify.decode_model_inputs(problem, query.values)["witness"], lookup, probe)
        mutation = lookup.startswith("SELECT DISTINCT ")
        if mutation:
            wrong = remove_distinct(checked)
            for left, right, side in ((raw, wrong, "after"), (wrong, raw, "before")):
                for explicit in (False, True):
                    problem = verify.build_transformation_pair_problem(
                        left, right, 4, 10000, observation_snapshot=raw, explicit_rows=explicit)
                    result = verify.solve(problem, solver, 4, 10000)
                    if result.status != "COUNTEREXAMPLE" or result.witness_error_side != side:
                        raise AssertionError((directory, explicit, side, result.to_json()))
                    replay(db, result.witness, lookup, probe, mutation=True)
    return first, mutation


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("captures", nargs="+", type=Path)
    parser.add_argument("--solver", required=True)
    args = parser.parse_args()
    cases = ((path / f"GeneratedJoined-{i:02}.sql", sql, args.solver)
             for path in args.captures for i, sql in enumerate(joined_scalar_examples(), 1))
    with ProcessPoolExecutor(12) as pool:
        outcomes = list(pool.map(check, cases))
    print(Counter(first for first, _ in outcomes))
    print(sum(changed for _, changed in outcomes), "mutations distinguished in both directions and modes")
