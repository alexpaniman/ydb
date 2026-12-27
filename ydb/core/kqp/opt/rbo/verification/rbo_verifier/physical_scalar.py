"""Prove which routed scalar checks a buffered physical result must evaluate."""

from dataclasses import replace

from .bounds import RowBound, TableRowBounds, as_table_bounds, at_most_rows, default_rows
from .ir import (
    Aggregate, Filter, Join, Limit, PlanNode, Project, Scan, Snapshot, Sort, Stage, _plan_descendants, stage_input_slots,
)


def witness_bound(pairs, bound: RowBound) -> RowBound | None:
    """Suggest a small input for a full endpoint comparison after a row limit."""
    if default_rows(bound) <= 2:
        return None
    for _, after in pairs:
        nodes = after.plan.node_map()
        if broadcast_guard(after, nodes) is not None or returned_join_guards(after, nodes):
            return at_most_rows(bound, 2)
    # A partial Interval SUM can overflow to NULL on row two and restart
    # on row three. The wide logical accumulator still holds the full sum.
    # This is a witness search only. A matching sample proves nothing here.
    if default_rows(bound) > 3 and any(
        isinstance(node, Aggregate) and node.phase == "intermediate"
        and any(trait.interval_sum for trait in node.aggregates)
        for _, after in pairs for node in after.plan.nodes
    ):
        return at_most_rows(bound, 3)
    return None


def lookup_source_bound(pairs, bound: RowBound) -> TableRowBounds | None:
    """Try rows only in the sources of a compulsory joined scalar check."""
    limits = as_table_bounds(bound)
    if limits.default < 2 or not all(isinstance(s, Snapshot) for pair in pairs for s in pair):
        return None
    for _, after in pairs:
        nodes = after.plan.node_map()
        guards = drained_join_guards(after, nodes)
        # A broadcast build can expose the failure without constructing
        # the sort permutations or row choices of a result slice.
        if not guards and any(isinstance(n, (Limit, Sort)) for n in nodes.values()):
            if (guard := broadcast_guard(after, nodes)) is not None:
                guards = frozenset((guard,))
        if guards:
            # Keep the lookup sources. An empty probe avoids constructing
            # large products and can already expose an eager physical check.
            sources = {nodes[k].table for guard in guards for k in _plan_descendants(nodes, guard)
                       if isinstance(nodes[k], Scan)}
            tables = {t.name for pair in pairs for side in pair for t in side.tables if not t.derived_from}
            caps = {name: 0 for name in tables - sources}
            if not (tables & sources) or not any(limits.caps.get(name, limits.default) for name in caps):
                continue
            sample = replace(at_most_rows(limits, 2), caps={**limits.caps, **caps})
            if sample != limits:
                return sample
    return None


def _comparison_columns(predicate):
    if (predicate.kind in {"eq", "gt", "gte", "lt", "lte"}
            and all(arg.kind == "column" for arg in predicate.args)):
        return {arg.column for arg in predicate.args}
    return None


def _checked_output(node):
    """A single Ensure on a transported column, with no other projection errors."""
    if (not isinstance(node, Project) or node.logical_window or any(
            c.expression.kind != "column" or c.error_on_null or c.require_total for c in node.columns)):
        return None
    guards = [c.output for c in node.columns if c.require_at_most_one is not None]
    return guards[0] if len(guards) == 1 else None


def _positive_prefix(take: Limit) -> int | None:
    """Rows needed before Skip. Do not rely on wrapped or dynamic counts."""
    if take.phase != "final" or take.ensure_at_most_one:
        return None
    for expr in (take.count, take.offset):
        if expr is not None and (expr.kind != "literal" or expr.result_type != "Uint64"
                                 or type(expr.value) is not int or not 0 <= expr.value < 2**64):
            return None
    count = take.count.value
    prefix = count + (take.offset.value if take.offset is not None else 0)
    return prefix if count > 0 and prefix < 2**64 else None


def _result_source(snapshot, nodes) -> tuple[Stage, PlanNode, set[str]] | None:
    """Follow direct copies to the producer that must supply a row or end.

    A positive final Take can stop early, but cannot skip the first fetch.
    Match its local prefix exactly. Only Merge of sorted streams guarantees
    demand on *every* producer. UnionAll can request just one of them.
    """
    graph = snapshot.stage_graph
    stages = graph.stage_map()
    root = stages[graph.root_stage]
    live = set(snapshot.plan.output)

    def copies(node):
        nonlocal live
        while isinstance(node, Project) and node.id in root.nodes and not node.logical_window and all(
                c.expression.kind == "column" and not c.error_on_null and not c.require_total
                and c.require_at_most_one is None for c in node.columns):
            live = {c.expression.column for c in node.columns if c.output in live}
            node = nodes[node.input]
        return node

    node = copies(nodes[snapshot.plan.root])
    if not isinstance(node, (Limit, Sort)):
        return root, node, live

    prefix = None
    if isinstance(node, Limit):
        if node.id not in root.nodes or (prefix := _positive_prefix(node)) is None:
            return None
        node = copies(nodes[node.input])
        # A sorted OFFSET may retain the global Take(K+S) below Skip(S).
        if isinstance(node, Limit) and node.id in root.nodes:
            if node.offset is not None or _positive_prefix(node) != prefix:
                return None
            node = copies(nodes[node.input])

    incoming = [edge for edge in graph.edges if edge.consumer == root.id]
    if len(incoming) != 1 or root.inputs != (node.id,) or not isinstance(node, (Sort, Limit)):
        return None
    edge = incoming[0]
    producer = stages[edge.producer]
    if (node.phase != "intermediate" or node.input not in producer.nodes
            or len(producer.outputs) != 1 or producer.outputs[0].node != node.id):
        return None
    if isinstance(node, Sort):
        if edge.kind != "merge" or not node.order or node.order != edge.order:
            return None
        local = node.limit
    else:
        if edge.kind != "union_all" or edge.parallel is not False or node.offset is not None or node.ensure_at_most_one:
            return None
        local = node.count
    if local is None:
        if prefix is not None:
            return None
    elif (local.kind != "literal" or local.result_type != "Uint64"
          or type(local.value) is not int or local.value != prefix):
        return None
    return producer, node, live


def returned_join_guards(snapshot: Snapshot, nodes) -> frozenset[str]:
    """Directly returned checks in a fully consumed chain of block joins.

    On success a buffered result needs every row or end of stream from
    every root task. Each block join finishes both its build and its probe,
    even with no matches. Map, Broadcast and HashShuffle cover all producer
    rows. Follow only joins that preserve the input column names all the
    way out. Matching the two partitions is a separate bag obligation.
    """
    graph = snapshot.stage_graph
    if graph is None or not graph.native_block_joins or snapshot.plan.subplans:
        return frozenset()
    source = _result_source(snapshot, nodes)
    if source is None or not isinstance(source[1], Join):
        return frozenset()
    stage, root, live = source
    stages = graph.stage_map()
    edges = {(e.consumer, e.consumer_input): e for e in graph.edges}
    pending = [(stage, root)]
    found = set()
    seen = set()
    while pending:
        stage, join = pending.pop()
        if join.id in seen:
            continue
        seen.add(join.id)
        if (len(stage.outputs) != 1 or join.id not in graph.native_block_joins
                or join.kind not in {"left", "cross"} or join.predicate.kind != "literal"
                or join.predicate.value is not True
                or join.id not in stage.nodes or stage.inputs != (join.left, join.right)):
            continue
        left, right = edges[stage.id, 0], edges[stage.id, 1]
        broadcast = left.kind == "map" and right.kind == "broadcast"
        shuffled = join.kind == "left" and left.kind == "hash_shuffle" and right.kind == "map"
        if not (broadcast or shuffled):
            continue
        for edge, key in ((left, join.left), (right, join.right)):
            producer = stages[edge.producer]
            if len(producer.outputs) != 1 or producer.outputs[0].node != key:
                continue
            child = nodes[key]
            if isinstance(child, Join):
                pending.append((producer, child))
            elif _checked_output(child) in live:
                found.add(key)
    return frozenset(found)


def drained_join_guards(snapshot: Snapshot, nodes) -> frozenset[str]:
    """Find live checked columns on inputs that must be consumed to completion.

    A positive TopSort cannot emit its first row before its input finishes.
    Follow this demand only along operators that drain their inputs. In
    particular the native block join enters Probing even on an empty build.
    Either side can supply the checked column, regardless of build direction.
    """
    graph = snapshot.stage_graph
    if (graph is None or not graph.native_block_joins or snapshot.plan.subplans
            or not any(isinstance(n, Project) and any(c.require_at_most_one for c in n.columns) for n in nodes.values())):
        return frozenset()
    source = _result_source(snapshot, nodes)
    if source is None:
        return frozenset()
    _, top, _ = source
    if not isinstance(top, Sort) or top.limit is None:
        return frozenset()
    owners = {key: stage for stage in graph.stages for key in stage.nodes}
    edges = {(e.consumer, e.consumer_input): e for e in graph.edges}
    found = set()
    pending = [top.input]
    visited = set()
    while pending:
        key = pending.pop()
        if key in visited:
            continue
        visited.add(key)
        node = nodes[key]
        stage = owners[key]
        if len(stage.outputs) != 1:
            continue
        if isinstance(node, Filter):
            # A constant false filter can disappear together with its input.
            if (node.predicate.kind not in {"eq", "lt", "lte", "gt", "gte"}
                    or not any(a.kind == "column" for a in node.predicate.args)):
                continue
        if isinstance(node, (Aggregate, Filter)) or (isinstance(node, Project) and not node.logical_window):
            if node.input not in stage.nodes:
                if (stage.inputs != (node.input,) or edges[stage.id, 0].kind not in {"map", "hash_shuffle", "union_all"}):
                    continue
            pending.append(node.input)
            continue
        if (not isinstance(node, Join) or node.id not in graph.native_block_joins
                or node.kind not in {"inner", "left", "left_semi", "left_anti", "cross"}
                or stage.inputs != (node.left, node.right)):
            continue
        for port, source in enumerate(stage.inputs):
            edge = edges[stage.id, port]
            if edge.kind not in {"map", "broadcast", "hash_shuffle"}:
                continue
            pending.append(source)
            producer = owners[source]
            if len(producer.outputs) != 1 or producer.outputs[0].node != source or producer.id != edge.producer:
                continue
            live = {k.left if port == 0 else k.right for k in node.keys}
            live.update(_comparison_columns(node.predicate) or ())
            if _checked_output(nodes[source]) in live:
                found.add(source)
    return frozenset(found)


def broadcast_guard(snapshot: Snapshot, nodes) -> str | None:
    """Return the sole checked projection if the join must read its entire output.

    Stage assignment gives a keyed MapJoin or a block Cross join a
    Map/Broadcast pair and a right build. Both modes of THybridHashJoin
    finish reading that stream before probing. Even an empty probe
    therefore cannot hide a failing group.
    """
    graph = snapshot.stage_graph
    if graph is None or not graph.native_block_joins or snapshot.plan.subplans:
        return None

    # One join task is enough. Broadcast sends every checked row to that
    # task, and its first fetch must finish the build before it can return.
    stages = graph.stage_map()
    source = _result_source(snapshot, nodes)
    if source is None:
        return None
    stage, join, live = source
    if isinstance(join, (Sort, Limit)):
        join = nodes[join.input]
    if len(stage.outputs) != 1:
        return None
    if isinstance(join, Filter):
        compared = _comparison_columns(join.predicate)
        if compared is None:
            return None
        live.update(compared)
        join = nodes[join.input]
    if not isinstance(join, Join) or join.id not in graph.native_block_joins:
        return None
    cross_columns = None
    if join.kind == "inner" and not join.keys:
        # A native Cross with a residual comparison lowers to a keyless
        # inner join. The checked column is live in the join filter itself.
        cross_columns = _comparison_columns(join.predicate)
        if cross_columns is None or len(cross_columns) != 2:
            return None
        live.update(cross_columns)
    elif (join.kind != "left" or not join.keys
          or join.predicate.kind != "literal" or join.predicate.value is not True):
        return None
    if stage_input_slots(snapshot.plan, stage) != ((join.id, 0, join.left), (join.id, 1, join.right)):
        return None
    inputs = {edge.consumer_input: edge for edge in graph.edges if edge.consumer == stage.id}
    if inputs[0].kind != "map" or inputs[1].kind != "broadcast":
        return None
    producer = stages[inputs[1].producer]
    if len(producer.outputs) != 1 or producer.outputs[0].node != join.right:
        return None

    # Every transported occurrence must evaluate this live Ensure, whose
    # condition the IR validator has checked against a required Uint64.
    checked = nodes[join.right]
    output = _checked_output(checked)
    if output is None or output not in live:
        return None
    if cross_columns and cross_columns.intersection(c.output for c in checked.columns) != {output}:
        # Require a comparison between the probe and the checked value.
        return None
    return checked.id
