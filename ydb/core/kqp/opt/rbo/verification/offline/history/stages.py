"""On two tasks an omitted or mismatched exchange can change a result bag."""

from dataclasses import replace

from rbo_verifier.bounds import TableRowBounds
from rbo_verifier.ir import (
    Aggregate, AggregateTrait, Expr, Limit, ModuloShards, Sort, Stage, StageEdge, StageGraph, StageOutput, UniqueKey,
    WINDOW_RANK_FRAME, prepare_snapshot,
)

from .examples import Case, ascending, col, count, join, plan, project, scan, table, value


def stage(name, *nodes, inputs=()):
    return Stage(name, tuple(n.id for n in nodes), tuple(n.id for n in inputs),
                 (StageOutput(0, nodes[-1].id),), None if inputs else "column")


def shuffle(source, target, port, *keys, function="HashV2"):
    return StageEdge(f"{target}.{port}", source, target, 0, 0, port, "hash_shuffle",
                     keys=keys, hash_function=function, use_spilling=False)


def connect(source, target, port, kind):
    return StageEdge(f"{target}.{port}", source, target, 0, 0, port, kind,
                     parallel=False if kind == "union_all" else None)


def routed(logical, left_keys, right_keys, *, above_join=()):
    """Partition both scans on the sending side and join on two tasks."""
    left, right, pairs = logical.plan.nodes[:3]
    stages = (stage("left", left), stage("right", right), stage("join", pairs, *above_join, inputs=(left, right)))
    edges = (shuffle("left", "join", 0, *left_keys), shuffle("right", "join", 1, *right_keys))
    graph = StageGraph("join", stages, edges)
    return replace(logical, stage_graph=graph)


def distribution():
    a = table("a", ("l", "Int32", False), ("x", "Int32", False))
    b = table("b", ("r", "Int32", False), ("y", "Int32", False))
    left, right = scan(a), scan(b)
    pairs = join("matches", left, right, "full", ("l", "r"))
    group = count(pairs, ("l",), "r")
    full = plan((a, b), ("l", "n"), left, right, pairs, group)
    bad = routed(full, ("l",), ("r",), above_join=(group,))
    # The right-only rows all have l = NULL but can be on different tasks.
    before_group = routed(full, ("l",), ("r",))
    graph = before_group.stage_graph
    stages = (*graph.stages, stage("group", group, inputs=(pairs,)))
    edges = (*graph.edges, shuffle("join", "group", 0, "l"))
    good = replace(full, stage_graph=StageGraph("group", stages, edges))
    yield Case("full-null-group", "issue/62957/4", "Eliminate the regrouping shuffle after FULL", full, bad,
               control=good)
    excluded = replace(pairs, kind="exclusion")
    other = plan((a, b), ("l", "n"), left, right, excluded, group)
    yield Case("exclusion-null-group", "pr/63583", "Eliminate the regrouping shuffle after EXCLUSION",
               other, replace(bad, plan=other.plan), control=replace(good, plan=other.plan))

    both = join("matches", left, right, "inner", ("l", "r"), ("x", "y"))
    matched = plan((a, b), ("l", "x"), left, right, both)
    good = routed(matched, ("l", "x"), ("r", "y"))
    yield Case("reversed-shuffle", "pr/35609", "Treat ordered composite shuffle keys as an unordered set",
               matched, routed(matched, ("l", "x"), ("y", "r")), rows=1, control=good)

    # l has exactly one consumer, the stage connection itself.
    output = project("output", left, x=col("x"))
    reference = plan((a,), ("x",), left, output)
    graph = StageGraph("out", (stage("source", left), stage("out", output, inputs=(left,))),
                       (shuffle("source", "out", 0, "l"),))
    dropped = plan((a,), ("x",), scan(a, "x"), output, stage_graph=graph)
    yield Case("dead-shuffle-key", "issue/46623", "Drop a field that is still needed for an outgoing edge",
               reference, dropped, rows=1, expected="REJECTED", rejection="column 'l' is not produced",
               control=replace(reference, stage_graph=graph))

    a = replace(a, primary_key=("l",), unique_keys=(UniqueKey(("l",), False),),
                modulo_column_shards=ModuloShards(("l",), 2))
    plain = plan((a, b), ("l",), left, right, replace(pairs, kind="inner"))
    both = routed(plain, ("l",), ("r",))
    kept = replace(both.stage_graph, edges=(connect("left", "join", 0, "map"),
                                           shuffle("right", "join", 1, "r", function="ColumnShardHashV1")))
    yield Case("storage-shuffle", "issue/64058", "Assume MODULO_N shards agree with ColumnShardHashV1",
               plain, replace(plain, stage_graph=kept), rows=2, control=both)


def decimals():
    for right_type, kind, name, source in (
        ("Decimal(12,1)", "left_semi", "different-scales", "issue/62957/5"),
        ("Decimal(10,0)", "left", "nan-packed", "issue/62957/11"),
    ):
        a = table("decimal_left", ("l", "Decimal(10,0)", False))
        b = table("decimal_right", ("r", right_type, False))
        left, right = scan(a), scan(b)
        pairs = join("matches", left, right, kind, ("l", "r"))
        output = ("l", "r") if kind == "left" else ("l",)
        original = plan((a, b), output, left, right, pairs)
        # Admission resolves the physical packed comparison in the same way
        # as native lowering, including NaN behavior of an exact cast.
        staged, _ = prepare_snapshot(routed(original, ("l",), ("r",)))
        change = ("Use stored equality for Decimal NaN" if kind == "left"
                  else "Shuffle equivalent Decimal values at different scales before coercion")
        if kind == "left":
            yield Case(name, source, change, original, staged, rows=1)
        else:
            # Keep the error specific to unequal finite encodings. An
            # infinity, NaN or unrelated lossy cast would be a different bug.
            bounds = TableRowBounds(1, {}, decimal_abs_sums={("decimal_left", "l"): 3, ("decimal_right", "r"): 30})
            graph = replace(staged.stage_graph, edges=(connect("left", "join", 0, "map"),
                                                       connect("right", "join", 1, "broadcast")))
            yield Case(name, source, change, original, staged, rows=bounds, control=replace(staged, stage_graph=graph))

    a = table("ints", ("id", "Int64", False))
    b = table("decimals", ("k", "Decimal(22,2)", False))
    left, right = scan(a), scan(b)
    cast = Expr("cast_decimal", (col("id"),), result_type="Decimal(22,2)", source_type="Int64", nullable=False)
    convert = project("convert", left, id=col("id"), normalized=cast)
    pairs = join("pairs", convert, right, "inner", ("normalized", "k"))
    original = plan((a, b), ("id",), left, right, convert, pairs)

    def convert_and_route(early):
        # A map connection preserves task assignment. Late conversion
        # therefore compares aligned values only when the old hashes agree.
        if early:
            producers = (stage("a", left, convert),)
            routes = (shuffle("a", "both", 0, "normalized"),)
        else:
            producers = (stage("a", left), stage("cast", convert, inputs=(left,)))
            routes = (shuffle("a", "cast", 0, "id"), connect("cast", "both", 0, "map"))
        stages = (*producers, stage("b", right), stage("both", pairs, inputs=(convert, right)))
        graph = StageGraph("both", stages, (*routes, shuffle("b", "both", 1, "k")))
        return prepare_snapshot(replace(original, stage_graph=graph))[0]

    yield Case("late-key-cast", "issue/63075", "Convert Int64 to Decimal in the receiver of the shuffle",
               original, convert_and_route(False),
               rows=TableRowBounds(1, {}, integer_ranges={("ints", "id"): (1, 16)},
                                   decimal_abs_sums={("decimals", "k"): 1600}),
               control=convert_and_route(True))


def limits():
    t = table("items", ("id", "Int32", False))
    read = replace(scan(t), storage="column")
    n = value(2**32 + 1, "Uint64")
    order = Sort("sorted", read.id, (ascending("id"),), None, "undefined")
    limit = Limit("take", order.id, n, None, "undefined")
    before = plan((t,), ("id",), read, order, limit)
    graph = StageGraph("result", (stage("source", read), stage("result", order, limit, inputs=(read,))),
                       (connect("source", "result", 0, "union_all"),))
    # Before #63627 the constructor truncated the request to its low
    # word. Model that historical reader explicitly in the mutant.
    broken = replace(read, pushed_limit=replace(n, value=n.value % (1 << 32)))
    after = plan((t,), ("id",), broken, order, limit, stage_graph=graph)
    control = plan((t,), ("id",), replace(read, pushed_limit=n), order, limit, stage_graph=graph)
    yield Case("column-limit-width", "issue/62957/13", "Truncate the pushed storage cap to one",
               before, after, control=control)


def inheritance():
    # A and B have equivalent join keys but a map join runs where A was
    # read, independently of the distribution B had before its broadcast.
    a = table("a", ("ak", "Int32", False), ("other", "Int32", False))
    b = table("b", ("bk", "Int32", False))
    c = table("c", ("ck", "Int32", False))
    left, middle, right = scan(a), scan(b), scan(c)
    ab = join("ab", left, middle, "inner", ("ak", "bk"))
    abc = join("abc", ab, right, "inner", ("bk", "ck"))
    logical = plan((a, b, c), ("ak",), left, middle, right, ab, abc)
    stages = (stage("a", left), stage("b", middle), stage("c", right),
              stage("ab", ab, inputs=(left, middle)), stage("abc", abc, inputs=(ab, right)))

    def endpoint(logical, first, second, *, reuse):
        key = logical.plan.nodes[-1].keys[0].left
        inherited = connect("ab", "abc", 0, "map") if reuse else shuffle("ab", "abc", 0, key)
        edges = (first, second, inherited, shuffle("c", "abc", 1, "ck"))
        return replace(logical, stage_graph=StageGraph("abc", stages, edges))

    broadcast = (connect("a", "ab", 0, "map"), connect("b", "ab", 1, "broadcast"))
    yield Case("map-join-inheritance", "pr/16662", "Inherit the broadcast side's distribution after a map join",
               logical, endpoint(logical, *broadcast, reuse=True), rows=1,
               control=endpoint(logical, *broadcast, reuse=False))

    # Reversing the chosen build side must update the propagated attribute
    # set. A join on ak = bk cannot establish a partition on a.other.
    abc = join("abc", ab, right, "inner", ("other", "ck"))
    logical = plan((a, b, c), ("ak",), left, middle, right, ab, abc)
    hashed = (shuffle("a", "ab", 0, "ak"), shuffle("b", "ab", 1, "bk"))
    yield Case("wrong-inherited-key", "pr/35857", "Eliminate the next exchange using a reversed join's stale key",
               logical, endpoint(logical, *hashed, reuse=True), rows=1,
               control=endpoint(logical, *hashed, reuse=False))


def windows():
    t = table("sales", ("item", "Int64", False), ("class", "String", True),
              ("amount", "Decimal(15,2)", True))
    read = scan(t)
    total = AggregateTrait("amount", "sum", "subtotal", "Decimal(35,2)", True, False, False)
    group = Aggregate("group", read.id, ("class", "item"), (total,), "undefined", False)
    window = Expr("window_sum", window_input="subtotal", partition_by=("class",),
                  result_type="Decimal(35,2)", nullable=True)
    emit = project("emit", group, item=col("item"), total=window)
    plan_sum = plan((t,), ("item", "total"), read, group, emit)
    stages = (stage("read", read), stage("compute", group, emit, inputs=(read,)))

    def partition(*keys):
        graph = StageGraph("compute", stages, (shuffle("read", "compute", 0, *keys),))
        return replace(plan_sum, stage_graph=graph)

    yield Case("split-window", "ledger/H12", "Partition a class window by class and item as for GROUP BY",
               plan_sum, partition("class", "item"), control=partition("class"),
               rows=TableRowBounds(2, {}, decimal_abs_sums={("sales", "amount"): 100}))

    scores = table("scores", ("id", "Int64", False), ("score", "Decimal(15,4)", False))
    read = scan(scores)
    rank = Expr("window_rank", window_name="w", execution_order=0, partition_by=(),
                order_by=(ascending("score"),), window_frame=WINDOW_RANK_FRAME,
                result_type="Uint64", nullable=False)
    emit = project("emit", read, id=col("id"), r=rank)
    plan_rank = plan((scores,), ("id", "r"), read, emit)
    stages = (stage("read", read), stage("rank", emit, inputs=(read,)))

    def rank_stage(connection):
        graph = StageGraph("rank", stages, (connect("read", "rank", 0, connection),))
        return replace(plan_rank, stage_graph=graph)

    yield Case("local-rank", "ledger/H13", "Compute global RANK independently in each task",
               plan_rank, rank_stage("map"), control=rank_stage("union_all"))
