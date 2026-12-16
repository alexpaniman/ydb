"""Deliberately discard duplicate rows before scalarization on generated captures.

Run on the imported stage corpus from tools.generate_rules. The reference
checks the generated SQL predicates directly on each decoded database.
"""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass, replace
from hashlib import sha256
from itertools import product
from pathlib import Path

from native_adapter.cli import load_for_verification
from offline.corpus import load_corpus, relative_file, validate_case_artifacts
from rbo_verifier import cli, verify
from rbo_verifier.bounds import base_table_resolver
from rbo_verifier.ir import (
    Aggregate, Expr, Limit, NATIVE_UDF_FINGERPRINT_PREFIX, Project, Projection, Sort, SortOrder,
)
from tools.generate_rules import INNER, LINKS, OUTER, SCHEMA, examples


@dataclass(frozen=True)
class Case:
    probe: str
    key: str
    outer: str
    inner: str
    returned: bool

    def expected(self):
        if self.key == "id":
            return "VERIFIED_BOUNDED"  # The lookup key is unique.
        if self.outer == "l.v IS NULL" and (self.probe == "v" or not self.returned):
            # Either no equality match is possible, or the comparison
            # could skip the scalar. Only an eager check would have to fail.
            return "UNKNOWN"
        return "COUNTEREXAMPLE"

    def required(self, row):
        passes = {
            "l.v IS NOT NULL": row["v"] is not None,
            "l.v IS NULL": row["v"] is None,
            "l.id < 3": row["id"] < 3,
            "COALESCE(l.v, 0) > -1": (row["v"] if row["v"] is not None else 0) > -1,
        }
        return passes[self.outer] and (self.returned or row["v"] is not None)

    def eligible(self, row):
        passes = {
            "r.v IS NOT NULL": row["v"] is not None,
            "r.v IS NULL": row["v"] is None,
            "r.id > 0": row["id"] > 0,
            "COALESCE(r.k, 1) < 3": (row["k"] if row["k"] is not None else 1) < 3,
        }
        return passes[self.inner]

    def separates(self, left, right, page=None):
        # Two distinct stored rows must supply the same matching key and
        # payload. The changed lookup then has exactly one row for that key.
        if len(right) != 2 or right[0]["id"] == right[1]["id"] or not all(map(self.eligible, right)):
            return False
        key = right[0][self.key]
        if key is None or key != right[1][self.key] or right[0]["v"] != right[1]["v"]:
            return False
        probes = [row for row in left if self.required(row)]
        if page is None:
            return any(row[self.probe] == key for row in probes)
        if page == "any":
            return bool(probes) and all(row[self.probe] == key for row in probes)
        probes.sort(key=lambda row: row["id"], reverse=page == "second")
        index = 1 if page == "second" else 0
        return index < len(probes) and probes[index][self.probe] == key


def cases(root):
    remaining = {}
    for link, outer, inner in product(LINKS, OUTER, INNER):
        probe, key = link.split(" = ")
        for family, sql in examples(link, outer, inner):
            if family == "scalar" and "ORDER BY" not in sql:
                digest = sha256((sql + ";\n").encode()).hexdigest()
                remaining[digest] = Case(probe[2:], key[2:], outer, inner, " AS x " in sql)
    if len(remaining) != 128:
        raise ValueError("review the changed SQL generator")
    for entry in load_corpus(root)["cases"]:
        files = entry["attachments"]
        case = remaining.pop(files["query.sql"]["sha256"], None)
        if case is None:
            continue
        validate_case_artifacts(root, entry)
        if files["schema.sql"]["sha256"] != sha256(SCHEMA.encode()).hexdigest():
            raise ValueError(f"{entry['id']} changed the generated table declarations")
        inputs = entry["inputs"]
        initial = (relative_file(root, inputs["before"]["path"])
                   if inputs["before"]["sha256"] == inputs["observation"]["sha256"] else None)
        yield initial, relative_file(root, inputs["after"]["path"]), case
    if remaining:
        raise ValueError(f"missing {len(remaining)} scalar queries")


def with_projection(snapshot, kind):
    """Keep the original outputs and add a total expression on both sides."""
    plan = snapshot.plan
    root = plan.node_map()[plan.root]
    if not isinstance(root, Project) or root.columns[0].output != "result[0]:id":
        raise ValueError("expected a direct projection of the probe id")
    if kind == "opaque":
        expression = Expr("opaque", (root.columns[0].expression,), result_type="Uint64", nullable=False,
                          fingerprint=NATIVE_UDF_FINGERPRINT_PREFIX + "test")
    elif kind == "suffix":
        text = Expr("parameter", parameter="$s", result_type="String", nullable=False)
        suffix = Expr("literal", result_type="String", nullable=False, value="b")
        expression = Expr("text_call", (text, suffix), result_type="Bool", nullable=False, fingerprint="EndsWith")
    else:
        raise ValueError(kind)
    extra = Projection("extra", expression)
    projected = replace(root, columns=(*root.columns, extra))
    nodes = tuple(projected if n.id == root.id else n for n in plan.nodes)
    return replace(snapshot, plan=replace(plan, nodes=nodes, output=(*plan.output, extra.output)))


def with_page(snapshot, page):
    """Slice the returned lookup without using the checked value as a sort key."""
    plan = snapshot.plan
    one = Expr("literal", result_type="Uint64", nullable=False, value=1)
    if page == "any":
        suffix = (Limit("page", plan.root, one, None, "undefined"),)
    else:
        if plan.output[0] != "result[0]:id":
            raise ValueError("expected the probe id in the first position")
        first = page == "first"
        order = (SortOrder(plan.output[0], first, first),)
        sort = Sort("sorted", plan.root, order, one if first else None, "undefined")
        suffix = (sort,) if first else (sort, Limit("page", sort.id, one, one, "undefined"))
    return replace(snapshot, unordered_result=page == "any",
                   plan=replace(plan, nodes=(*plan.nodes, *suffix), root=suffix[-1].id))


def compare_pages(inputs):
    """Keep the original lookup and compare two pages against the sliced Initial."""
    before, path, case, solver = inputs
    if before is None:
        raise ValueError(f"{path} requires a separate Initial observation")
    bounds = (2, 3, 10**18)
    reports = []
    for page in ("first", "second"):
        def load(source):
            snapshot, digest = load_for_verification(source, allow_native_context=True)
            return with_page(snapshot, page), sha256((digest + page).encode()).hexdigest()

        def run(*args):
            return cli.run([str(before), str(path), "--diagnostic-transformation-pair", "--observation",
                            str(before), "--solver", solver, *args], native_loader=load)[1]

        sweep = run("--row-bounds", *map(str, bounds))
        for bound, result in zip(bounds, sweep["results"], strict=True):
            expected = "VERIFIED_BOUNDED" if case.key == "id" else "UNKNOWN"
            if result["status"] != expected or result["row_bound"] != bound:
                raise AssertionError((path, page, bound, result))
            if expected == "UNKNOWN":
                proof = result["restricted_proofs"]["scalar_lookups"]
                if proof["replay_bounds"] != [f"--rows={bound}", "--max-key-rows=/Root/rhs:k=1"]:
                    raise AssertionError((path, page, bound, proof))
                replay = run(*proof["replay_bounds"])
                if replay["status"] != "VERIFIED_BOUNDED" or replay["row_bound"] != bound:
                    raise AssertionError((path, page, bound, replay))
            reports.append(expected)
    return reports


def check(inputs):
    path, case, solver, projection, page = inputs
    original, _ = load_for_verification(path, allow_native_context=True)
    if projection != "original":
        original = with_projection(original, projection)
    if page:
        original = with_page(original, page)
    plan = original.plan
    group, = (n for n in plan.nodes if isinstance(n, Aggregate))
    count, minimum = group.aggregates
    if (count.function, minimum.function) != ("count", "min"):
        raise ValueError(f"unexpected scalar implementation in {path}")
    keys = (*group.keys, count.input, minimum.input)
    dedup = Aggregate("dedup", group.input, keys, (), "undefined", False)
    nodes = tuple(replace(n, input=dedup.id) if n == group else n for n in plan.nodes)
    changed = replace(original, plan=replace(plan, nodes=(*nodes, dedup)))
    table = base_table_resolver(original.tables)
    for explicit in (False, True):
        problem = verify.build_transformation_pair_problem(
            original, changed, 2, 10000, observation_snapshot=original, explicit_rows=explicit)
        result = verify.solve(problem, solver, 2, 10000)
        if result.status != case.expected():
            raise AssertionError((path, case, explicit, result.to_json()))
        if result.status == "COUNTEREXAMPLE":
            left, right = (result.witness[table("/Root/" + name, "witness").name] for name in ("lhs", "rhs"))
            if projection == "original":
                confirmed = result.witness_error_side == "before"
            else:
                # The solver leaves the direction open during universal
                # replay. The SQL reference checks that direction below.
                confirmed = result.to_json().get("witness_method") == "function_independent"
            if not confirmed or not case.separates(left, right, page):
                raise AssertionError((path, case, explicit, result.to_json()))
    return case.expected()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("corpus", type=Path)
    parser.add_argument("--solver", required=True)
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--projection", choices=("original", "opaque", "suffix"), default="original")
    parser.add_argument("--page", choices=("first", "second", "any"),
                        help="slice the 64 returned scalars by ascending ID, descending ID with OFFSET 1, or no order")
    parser.add_argument("--compare-pages", action="store_true",
                        help="check the original rewrite on both ordered pages and replay each lookup restriction")
    args = parser.parse_args()
    if args.compare_pages and (args.page or args.projection != "original"):
        parser.error("--compare-pages checks both ordered pages on the original projections")
    with ProcessPoolExecutor(args.workers) as pool:
        if args.compare_pages:
            inputs = ((before, path, case, args.solver)
                      for before, path, case in cases(args.corpus) if case.returned)
            results = Counter(status for reports in pool.map(compare_pages, inputs) for status in reports)
            print(f"{results.total()} page comparisons, {dict(results)}, replayed every unknown under its restriction")
        else:
            inputs = ((path, case, args.solver, args.projection, args.page)
                      for _, path, case in cases(args.corpus) if not args.page or case.returned)
            results = Counter(pool.map(check, inputs))
            print(f"{results.total()} pairs checked both ways, {dict(results)}")
