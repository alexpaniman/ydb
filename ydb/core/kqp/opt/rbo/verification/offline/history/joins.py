"""Join legality, forgotten keys and predicates, semi/anti joins and null extension."""

from dataclasses import replace

from rbo_verifier.ir import BINARY64_SEMANTIC_MODE, Expr, Filter

from .examples import Case, col, distinct, join, plan, project, scan, table, value


def reorderings():
    a = table("a", ("ab", "Int32", False), ("ac", "Int32", False))
    b = table("b", ("ba", "Int32", False), ("bc", "Int32", False))
    c = table("c", ("ca", "Int32", False), ("cb", "Int32", True))
    left, middle, right = scan(a), scan(b), scan(c)

    def tree(*nodes):
        return plan((a, b, c), ("ab", "ac"), left, middle, right, *nodes)

    ab = join("ab", left, middle, "left", ("ab", "ba"))
    ac = join("ac", left, right, "inner", ("ac", "ca"))
    original = tree(ab, join("abc", ab, right, "inner", ("ac", "ca"), ("bc", "cb")))
    reordered = join("acb", ac, middle, "left", ("ab", "ba"))
    comparison = Expr("eq", (col("bc"), col("cb")))
    yield Case("missing-hyperedge", "issue/60166", "Join A to C first and omit B.c = C.b above LEFT",
               original, tree(ac, reordered), rows=1,
               control=tree(ac, reordered, Filter("residual", reordered.id, comparison)))

    # IS NOT DISTINCT FROM can match a NULL introduced by the outer join.
    # This is the null-safe variant of the regression in PR 59855.
    null_safe = tree(ab, join("abc", ab, right, "inner", ("ac", "ca"), ("bc", "cb", True)))
    wrong = join("acb", ac, middle, "inner", ("ab", "ba"), ("cb", "bc", True))
    yield Case("null-safe-outer-reorder", "issue/60176", "Treat a null-safe condition above LEFT as null rejecting",
               null_safe, tree(ac, wrong), rows=1,
               control=tree(ac, reordered, Filter("residual", reordered.id, replace(comparison, null_safe=True))))

    # Reordering inner joins is legal when both residual tests stay attached.
    original = tree(replace(ab, kind="inner"), join("abc", ab, right, "inner", ("ac", "ca"), ("bc", "cb")))
    reordered = tree(ac, join("acb", ac, middle, "inner", ("ab", "ba"), ("cb", "bc")))
    yield Case("wrong-key-pair", "issue/26611", "Attach the second equality to the wrong column after reordering",
               original, tree(ac, join("acb", ac, middle, "inner", ("ab", "ba"), ("ca", "bc"))),
               rows=1, control=reordered)
    stale = tree(ac, join("acb", ac, middle, "inner", ("ab", "ba"), ("cb", "missing")))
    yield Case("missing-join-key", "issue/26611", "Leave one side of a join key unresolved",
               original, stale, rows=1, expected="REJECTED", rejection="not available from the right input")

    # The outer join operator may lose its unmatched rows if a predicate
    # depending on B is moved from ON to WHERE.
    predicate = Expr("gt", (col("bc"), value(0)))
    base = plan((a, b), ("ab", "ba"), left, middle, replace(ab, predicate=predicate))
    moved = plan((a, b), ("ab", "ba"), left, middle, ab, Filter("f", ab.id, predicate))
    yield Case("outer-on-to-where", "issue/29638", "Move a right-side ON predicate above LEFT", base, moved,
               rows=1)
    inner = plan((a, b), ("ab", "ba"), left, middle, replace(ab, kind="inner"), Filter("f", ab.id, predicate))
    yield Case("required-right-output", "issue/62957/7", "Turn LEFT into INNER without restoring Optional",
               moved, inner, rows=1, expected="SCHEMA_MISMATCH")

    anti = replace(ab, kind="left_anti", predicate=predicate)
    before = plan((a, b), ("ab",), left, middle, anti)
    flipped = replace(anti, predicate=Expr("not", (predicate,)))
    yield Case("anti-negated-filter", "pr/38462", "Negate the residual filter inside an anti join",
               before, plan((a, b), ("ab",), left, middle, flipped), rows=1)

    # Semi join is a set test even when the input contains duplicate keys.
    candidates = distinct(middle, "ba")
    joined = join("match", left, candidates, "inner", ("ab", "ba"))
    yield Case("lost-any", "issue/7072", "Remove ANY on the key-only build input",
               plan((a, b), ("ab",), left, middle, candidates, joined),
               plan((a, b), ("ab",), left, middle, replace(joined, right=middle.id)))

    # Dropping the RHS payload does not remove extra copies of the LHS.
    semi = replace(ab, kind="left_semi")
    yield Case("semi-duplicates", "ledger/H9", "Replace a semi join with an unguarded inner join",
               plan((a, b), ("ab",), left, middle, semi),
               plan((a, b), ("ab",), left, middle, replace(semi, kind="inner")))

    # LeftOnly used to share LeftJoin's associativity entry. If b has
    # a match in c, removing it inside LEFT can resurrect an unmatched a.
    lhs = tree(ab, join("anti", ab, right, "left_anti", ("bc", "cb")))
    bc = join("bc", middle, right, "left_anti", ("bc", "cb"))
    rhs = tree(bc, join("abc", left, bc, "left", ("ab", "ba")))
    yield Case("anti-associativity", "pr/9974", "Associate LEFT with a right anti join", lhs, rhs, rows=1)


def outer_keys():
    a = table("a", ("l", "Int32", True))
    b = table("b", ("r", "Int32", True))
    left, right = scan(a), scan(b)
    full = join("full", left, right, "full", ("l", "r"))
    merged = Expr("if", (Expr("exists", (col("l"),)), col("l"), col("r")),
                  result_type="Int32", nullable=True)
    before = plan((a, b), ("k",), left, right, full, project("out", full, k=merged))
    after = plan((a, b), ("k",), left, right, full, project("out", full, k=col("l")))
    yield Case("full-using-coalesce", "pr/62267", "Read only the left copy of a coalesced FULL key",
               before, after, rows=1)

    equal = join("matched", left, right, "inner", ("l", "r", True))
    ordinary = join("matched", left, right, "inner", ("l", "r"))
    yield Case("lost-equal-nulls", "issue/55758", "Drop EqualNulls on a nullable key after layout conversion",
               plan((a, b), ("l",), left, right, equal), plan((a, b), ("l",), left, right, ordinary), rows=1)

    a = table("a", ("k", "Int32", False))
    b = table("b", ("id", "Int32", False))
    left, right = scan(a), scan(b)
    # A keyless LEFT ON TRUE still null-extends when b is empty.
    outer = join("pairs", left, right, "left")
    cross = replace(outer, kind="cross")
    yield Case("keyless-left", "pr/63251", "Emit CROSS instead of LEFT ON TRUE",
               plan((a, b), ("k",), left, right, outer), plan((a, b), ("k",), left, right, cross), rows=1)


def type_closure():
    # #65348. Compare keys in a common domain. Casting to the retained
    # side can manufacture a NULL that matches a real NULL.
    a = table("a", ("x", "Int32", True))
    b = table("b", ("y", "Int64", True))
    left, right = scan(a), scan(b)
    original = join("pairs", left, right, "left", ("x", "y", True))
    wide = project("widen", left, x=Expr("widen_integral", (col("x"),), result_type="Int64", nullable=True))
    narrow = project("narrow", right, y=col("y"),
                     key=Expr("cast_integral", (col("y"),), result_type="Int32", nullable=True))
    yield Case("narrow-null-key", "pr/65348", "Narrow a NULL-safe key before matching and keep the original payload",
               plan((a, b), ("y",), left, right, original),
               plan((a, b), ("y",), left, right, narrow, join("pairs", left, narrow, "left", ("x", "key", True))),
               rows=1, control=plan((a, b), ("y",), left, right, wide,
                                    join("pairs", wide, right, "left", ("x", "y", True))))

    # Int64 -> Double is not injective. The original comparisons use the
    # converted values, while a transitive A.k = C.k uses the exact integers.
    a = table("a", ("ak", "Int64", False))
    b = table("b", ("bk", "Double", False))
    c = table("c", ("ck", "Int64", False))
    left, middle, right = scan(a), scan(b), scan(c)

    def compare(key):
        cast = Expr("cast_double", (col(key),), source_type="Int64", result_type="Double", nullable=False)
        return Expr("eq", (cast, col("bk")))

    ab = join("ab", left, middle, "cross")
    abc = join("abc", ab, right, "cross")
    terms = (compare("ak"), compare("ck"))

    def query(*extra):
        test = Filter("equal", abc.id, Expr("and", terms + extra))
        return plan((a, b, c), ("ak", "ck"), left, middle, right, ab, abc, test,
                    semantic_mode=BINARY64_SEMANTIC_MODE)

    yield Case("lossy-closure", "pr/62928", "Infer exact Int64 equality through Double comparisons",
               query(), query(Expr("eq", (col("ak"), col("ck")))), rows=1)
