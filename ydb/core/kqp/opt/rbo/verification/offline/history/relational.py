"""Cardinality, row demand, grouping, shared consumers and subquery faults."""

from dataclasses import replace

from rbo_verifier.ir import (
    Aggregate, AggregateTrait, Expr, Filter, Limit, Project, Projection, ScalarSubplan, Sort, SubplanOutput,
    UnionAll, UnionInput, UniqueKey,
)

from .examples import Case, ascending, col, count, distinct, join, plan, project, scan, table, value


ONE = value(1, "Uint64")
TWO = value(2, "Uint64")


def scalars():
    a = table("outer_rows", ("id", "Int32", False))
    b = table("inner_rows", ("v", "Int32", False))
    outer, inner = scan(a), scan(b)
    unique = distinct(inner, "v")
    select = project("result", outer, id=col("id"), x=col("scalar"))
    binding = ScalarSubplan("scalar", unique.id, SubplanOutput("v", "Int32", False), (select.id,))

    def consumer(*nodes, root=unique.id):
        return plan((a, b), ("id", "x"), outer, inner, unique, *nodes, select,
                    subplans=(replace(binding, root=root),))

    base = consumer()
    first = Limit("first", unique.id, ONE, None, "undefined")
    yield Case("silent-first", "ledger/H2", "Replace a checked scalar subquery by its first row",
               base, consumer(first, root=first.id), error_side="before")
    checked = Limit("checked", unique.id, TWO, None, "undefined", ensure_at_most_one=True)
    eager = consumer(checked, root=checked.id)
    yield Case("empty-consumer", "issue/62957/2", "Check DISTINCT scalar cardinality before reading outer rows",
               base, eager, error_side="after")

    # Erasing an inherited failure can turn an error into success.
    filtered = Filter("empty", checked.id, value(False, "Bool"))
    before = plan((b,), ("v",), inner, unique, checked, filtered)
    after = plan((b,), ("v",), inner, unique, replace(filtered, input=unique.id))
    yield Case("masked-scalar-error", "ledger/H7", "Drop an inherited scalar check below an empty filter",
               before, after, error_side="before")

    # A global COUNT returns exactly one required Uint64. As a scalar
    # subquery its public type is still Optional<Uint64>, even on empty input.
    total = count(inner, (), "v")
    scalar = replace(binding, root=total.id, output=SubplanOutput("n", "Uint64", False))
    before = plan((a, b), ("id", "x"), outer, inner, total, select, subplans=(scalar,))
    product = join("single", outer, total, "cross")
    optional = Expr("if", (value(True, "Bool"), col("n"), replace(value(0, "Uint64"), nullable=True)),
                    result_type="Uint64", nullable=True)

    def inlined(expr):
        return plan((a, b), ("id", "x"), outer, inner, total, product,
                    project("result", product, id=col("id"), x=expr))

    yield Case("required-scalar-count", "pr/64094", "Skip Just when inlining a global count",
               before, inlined(col("n")), expected="SCHEMA_MISMATCH", control=inlined(optional))


def ordering():
    t = table("items", ("id", "Int32", False), ("s", "String", True))
    t = replace(t, unique_keys=(UniqueKey(("id",), False),))
    source = scan(t)
    sort = Sort("sorted", source.id, (ascending("id"),), ONE, "undefined")
    unwrap = Project("result", sort.id, (Projection("v", col("s"), error_on_null=True),), True)
    # Outside the result root the adapter requires a proof of totality.
    # The diagnostic tests early evaluation without assuming it mandatory.
    early = replace(unwrap, input=source.id, columns=(replace(unwrap.columns[0], require_total=True),
                                                     Projection("id", col("id"))))
    yield Case("discarded-unwrap", "issue/62957/6", "Move Unwrap before the ordered limit",
               plan((t,), ("v",), source, sort, unwrap),
               plan((t,), ("v",), source, early, replace(sort, input=early.id)),
               expected="TIMING_HAZARD", error_side="after")

    keep = Filter("keep", source.id, Expr("exists", (col("s"),)))
    yield Case("filtered-unwrap", "ledger/H11", "Compute Unwrap before a NULL-rejecting filter",
               plan((t,), ("v",), source, keep, replace(unwrap, input=keep.id, ordered=False)),
               plan((t,), ("v",), source,
                    replace(early, ordered=False, columns=(*early.columns, Projection("s", col("s")))),
                    replace(keep, input=early.id)), rows=1, expected="TIMING_HAZARD", error_side="after")

    # The two consumers share the scan but need opposite orderings.
    low = replace(sort, id="low")
    high = replace(sort, id="high", order=(replace(ascending("id"), ascending=False, nulls_first=False),))
    branches = UnionAll("both", (UnionInput(low.id, ("id",)), UnionInput(high.id, ("id",))), ("id",), False)
    order = replace(sort, input=branches.id, limit=None)
    before = plan((t,), ("id",), source, low, high, branches, order)
    same = plan((t,), ("id",), source, replace(low, order=high.order), high, branches, order)
    yield Case("opposite-top", "issue/58678", "Reuse the descending Top for the ascending branch", before, same)

    one = Limit("limit", source.id, ONE, None, "undefined")
    arms = replace(branches, inputs=(UnionInput(one.id, ("id",)), UnionInput(source.id, ("id",))))
    bad = replace(arms, inputs=(arms.inputs[0],) * 2)
    yield Case("shared-limit", "ledger/H16", "Push one consumer's limit into the shared stream",
               plan((t,), ("id",), source, one, arms), plan((t,), ("id",), source, one, bad))


def grouping():
    t = table("t", ("b", "Int64", False), ("c", "Int64", False))
    u = table("u", ("k", "Int64", False))
    left, right = scan(t), scan(u)
    filtered = join("exists", left, right, "left_semi", ("b", "k"))
    total = AggregateTrait("c", "sum", "s", "Int64", False, False, False)
    group = Aggregate("by_b", filtered.id, ("b",), (total,), "undefined", False)
    x = Expr("add", (col("b"), col("s")), result_type="Int64", nullable=False)
    compute = project("compute", group, x=x)
    keys = distinct(compute, "x")
    match = Filter("one", keys.id, Expr("eq", (col("x"), value(1, "Int64"))))
    prefix = (left, right, filtered, group, compute)
    before = plan((t, u), ("n",), *prefix, keys, match, count(match, (), "x"))
    after = plan((t, u), ("n",), *prefix, replace(match, input=compute.id), count(match, (), "x"))
    yield Case("distinct-group-expression", "issue/63176", "Drop DISTINCT on b + SUM(c) after EXISTS and GROUP BY",
               before, after)

    # #63065. SELECT DISTINCT AsStruct(k AS v), b + SUM(c) GROUP BY k, b.
    # The unselected b is needed to compute x but cannot distinguish outputs.
    src = table("t", ("k", "Int64", False), ("b", "Int64", False), ("c", "Int64", False))
    rows = scan(src)
    grouped = replace(group, input=rows.id, keys=("k", "b"))
    record = Expr("product", (col("k"),), result_type="Struct<'v':Int64>", nullable=False)
    result = project("compute", grouped, record=record, x=x, b=col("b"))

    def distinct_result(*fields):
        dedup = distinct(result, *fields)
        return plan((src,), ("n",), rows, grouped, result, dedup, match, count(match, (), "x"))

    yield Case("distinct-hidden-key", "pr/63065", "Keep a hidden group key in DISTINCT on a struct and a sum",
               distinct_result("record", "x"), distinct_result("record", "x", "b"),
               control=distinct_result("x", "record"))

    # Grand total arm of ROLLUP. With two different b and the same c, a
    # single value can be counted once per b. Detail arms are unchanged.
    by_pair = distinct(left, "b", "c")
    yield Case("rollup-grand-total", "issue/62957/3", "Use per-group uniqueness for the global distinct count",
               plan((t,), ("n",), left, count(left, (), "c", distinct=True)),
               plan((t,), ("n",), left, by_pair, count(by_pair, (), "c")))

    # A group that did not match has no scalar row. Its outer-join NULL
    # needs the empty-group identity or the inner COALESCE default.
    for function, source in (("sum", "issue/62957/12"), ("count", "ledger/H8")):
        if function == "count":
            inner = count(left, ("b",), "c", output="s")
            dtype = "Uint64"
        else:
            inner = replace(group, input=left.id)
            dtype = "Int64"
        pairs = join("pairs", right, inner, "left", ("k", "b"))
        exists = Expr("exists", (col("s"),))
        zero = replace(value(0, dtype), nullable=True)
        default = Expr("if", (exists, col("s"), zero), result_type=dtype, nullable=True)
        prefix = (right, left, inner, pairs)
        yield Case("empty-" + function, source, "Lose the zero default after decorrelating " + function.upper(),
                   plan((t, u), ("k", "v"), *prefix, project("out", pairs, k=col("k"), v=default)),
                   plan((t, u), ("k", "v"), *prefix, project("out", pairs, k=col("k"), v=col("s"))), rows=1)
