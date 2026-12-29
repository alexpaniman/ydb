"""Further reductions linked to the branch's historical FIX_INVENTORY.csv.

Ledger numbers name repairs and sometimes cover multiple symptoms. A metadata
error is tested through a possible bad consumer of the metadata. That alone
does not show that the original optimizer emitted that consumer.
"""

from dataclasses import replace

from rbo_verifier import decimal
from rbo_verifier.ir import (
    ExistsSubplan, Expr, Filter, Sort, UniqueKey, UnionAll, UnionInput,
)

from .examples import Case, ascending, col, distinct, join, plan, project, scan, table, value


def ranges():
    t = table("t", ("k", "Int32", False))
    source = scan(t)
    lo = Expr("gte", (col("k"), value(1)))
    hi = Expr("lt", (col("k"), value(1)))
    exact = Expr("eq", (col("k"), value(1)))
    yield Case("exclusive-point", "ledger/R8", "Replace [1,1) by a point read",
               plan((t,), ("k",), source, Filter("f", source.id, Expr("and", (lo, hi)))),
               plan((t,), ("k",), source, Filter("f", source.id, exact)), rows=1)

    dtype = "Decimal(10,0)"
    t = table("t", ("k", dtype, False))
    source = scan(t)

    def query(predicate):
        return plan((t,), ("k",), source, Filter("f", source.id, predicate))

    zero = value(decimal.Literal(decimal.FINITE, 0), dtype)
    yield Case("nan-range", "ledger/R1", "Replace SQL greater-than by the stored Decimal ordering",
               query(Expr("gt", (col("k"), zero))), query(Expr("decimal_row_lt", (zero, col("k")))), rows=1)
    yield Case("nan-presence", "ledger/R20", "Implement presence as reflexive Decimal equality",
               query(Expr("exists", (col("k"),))), query(Expr("eq", (col("k"), col("k")))), rows=1)

    u = table("u", ("v", dtype, False))
    other = scan(u)
    equal = Expr("eq", (col("k"), col("v")))
    original = join("matches", source, other, "left_semi", ("k", "v", False, True), predicate=equal)
    yield Case("nan-decorrelation", "ledger/R4", "Remove the SQL equality residual from a packed semi join",
               plan((t, u), ("k",), source, other, original),
               plan((t, u), ("k",), source, other,
                    join("matches", source, other, "left_semi", ("k", "v", False, True))), rows=1)


def metadata():
    a = table("a", ("l", "Int32", False))
    b = table("b", ("r", "Int32", False), ("other", "Int32", False))
    b = replace(b, unique_keys=(UniqueKey(("r", "other"), False),))
    left, right = scan(a), scan(b)
    pairs = join("pairs", left, right, "left", ("l", "r"))
    yield Case("unique-prefix", "ledger/R16", "Eliminate LEFT using only the prefix of a composite key",
               plan((a, b), ("l",), left, right, pairs), plan((a, b), ("l",), left))

    # When a is empty, both distinct keys in b can produce a NULL for l.
    unique = replace(a, unique_keys=(UniqueKey(("l",), False),))
    outer = replace(pairs, kind="right")
    yield Case("unique-after-extension", "ledger/R13", "Eliminate DISTINCT on a null-extended unique key",
               plan((unique, b), ("l",), left, right, outer, distinct(outer, "l")),
               plan((unique, b), ("l",), left, right, outer))

    label = project("label", left, first=col("l"), second=col("l"))
    collision = replace(label, columns=(label.columns[0],) * 2)
    yield Case("repeated-alias", "ledger/R6", "Emit the first output name twice in a DISTINCT input map",
               plan((a,), ("first", "second"), left, label, distinct(label, "first", "second")),
               plan((a,), ("first", "second"), left, collision, distinct(label, "first", "second")),
               rows=1, expected="REJECTED", rejection="duplicate")

    # Null extension and positional shape are checked separately from
    # value equivalence. Here the output names and types remain unchanged.
    first = scan(b, alias="left")
    second = scan(b, alias="right")
    branches = (UnionInput(first.id, ("r", "other")), UnionInput(second.id, ("r", "other")))
    union = UnionAll("both", branches, ("one", "two"), False)
    swapped = replace(union, inputs=(branches[0], UnionInput(second.id, ("other", "r"))))
    yield Case("union-by-name", "ledger/R14", "Match an arm of a by-name union by position",
               plan((b,), union.output, first, second, union), plan((b,), union.output, first, second, swapped), rows=1)


def bindings():
    a = table("a", ("x", "Int32", False))
    b = table("b", ("y", "Int32", False))
    left, right = scan(a), scan(b)
    test = Expr("eq", (col("x"), col("y")))
    binding = ExistsSubplan("hit", right.id, test, ("x",), ("where",))
    unrelated = Expr("not", (Expr("eq", (col("x"), value(0))),))

    def consumer(predicate, *, subplan=binding):
        node = Filter("where", left.id, Expr("and", (unrelated, predicate)))
        return plan((a, b), ("x",), left, right, node, subplans=(subplan,))

    original = consumer(col("hit"))
    yield Case("leaking-negation", "ledger/H1", "Carry an unrelated NOT into a later EXISTS",
               original, consumer(Expr("not", (col("hit"),))), rows=1)
    stale = replace(binding, predicate=Expr("eq", (col("old_x"), col("y"))), dependencies=("old_x",))
    yield Case("stale-correlated-name", "issue/45700", "Retain the old binding after renaming an outer column",
               original, consumer(col("hit"), subplan=stale), rows=1, expected="REJECTED", rejection="old_x")
    # Pruning the inner column y leaves the correlation without its input.
    inner = project("pruned", right, other=value(1))
    after = plan((a, b), ("x",), left, right, inner, original.plan.nodes[-1],
                 subplans=(replace(binding, root=inner.id),))
    yield Case("pruned-correlation", "issue/31462", "Prune a field read only by a subplan predicate",
               original, after, rows=1, expected="REJECTED", rejection="'y'")


def sort_and_filters():
    t = table("t", ("x", "Int32", False), ("y", "Int32", True))
    read = scan(t)
    order = Sort("sort", read.id, (ascending("x"), ascending("y")), None, "undefined")
    yield Case("sort-ordinal", "issue/54814", "Resolve ORDER BY ordinals to the opposite fields",
               plan((t,), ("x", "y"), read, order),
               plan((t,), ("x", "y"), read, replace(order, order=order.order[::-1])))

    # Estimate errors and surplus work are outside the equivalence theorem.
    # Observe the actual verdict on these changes instead of treating them as bugs.
    p = Expr("gt", (col("x"), value(0)))
    q = Expr("lt", (col("y"), value(4)))
    first = Filter("first", read.id, p)
    duplicate = Filter("second", first.id, p)
    original = plan((t,), ("x",), read, first)
    yield Case("duplicate-filter", "issue/45932", "Apply the same pure filter twice", original,
               plan((t,), ("x",), read, first, duplicate), expected="EQUIVALENT")
    yield Case("fused-estimate", "issue/55470", "Fuse pure filters whose row estimates differ",
               plan((t,), ("x",), read, first, replace(duplicate, predicate=q)),
               plan((t,), ("x",), read, replace(first, predicate=Expr("and", (p, q)))), expected="EQUIVALENT")
    yield Case("redundant-required-check", "ledger/H17", "Test the presence of a required key",
               original, plan((t,), ("x",), read, first, replace(duplicate, predicate=Expr("exists", (col("x"),)))),
               expected="EQUIVALENT")
