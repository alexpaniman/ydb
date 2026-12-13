"""Prove which routed scalar checks a buffered physical result must evaluate."""

from dataclasses import replace

from .bounds import RowBound, TableRowBounds
from .ir import Aggregate, Filter, Join, Limit, Project, Scan, Snapshot, Sort, _plan_descendants, stage_input_slots


def witness_bound(pairs, bound: RowBound) -> RowBound | None:
    """Two rows can violate a count guard. Keep all stricter input restrictions."""
    if (bound if isinstance(bound, int) else bound.default) <= 2:
        return None
    for _, after in pairs:
        if broadcast_guard(after, after.plan.node_map()) is not None:
            # TableRowBounds clips every table cap to the new default.
            return 2 if isinstance(bound, int) else replace(bound, default=2)
    return None


def lookup_source_bound(pairs, bound: RowBound) -> TableRowBounds | None:
    """Try rows only in the sources of a compulsory joined scalar check."""
    limits = TableRowBounds(bound, {}) if isinstance(bound, int) else bound
    if limits.default < 2 or not all(isinstance(s, Snapshot) for pair in pairs for s in pair):
        return None
    for _, after in pairs:
        nodes = after.plan.node_map()
        if guards := drained_join_guards(after, nodes):
            # Keep the lookup sources. An empty probe avoids constructing
            # large products and can already expose an eager physical check.
            sources = {nodes[k].table for guard in guards for k in _plan_descendants(nodes, guard)
                       if isinstance(nodes[k], Scan)}
            tables = {t.name for pair in pairs for side in pair for t in side.tables if not t.derived_from}
            caps = {name: 0 for name in tables - sources}
            if not (tables & sources) or not any(limits.caps.get(name, limits.default) for name in caps):
                continue
            sample = replace(limits, default=2, caps={**limits.caps, **caps})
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


def _merged_top_sort(snapshot, nodes):
    """A positive final take needs a head or end from every merged TopSort."""
    graph = snapshot.stage_graph
    stages = graph.stage_map()
    root = stages[graph.root_stage]
    incoming = [edge for edge in graph.edges if edge.consumer == root.id]
    if len(incoming) != 1 or incoming[0].kind != "merge" or len(root.inputs) != 1:
        return None

    def copies(node):
        while isinstance(node, Project) and node.id in root.nodes and not node.logical_window and all(
                c.expression.kind == "column" and not c.error_on_null and not c.require_total
                and c.require_at_most_one is None for c in node.columns):
            node = nodes[node.input]
        return node

    take = copies(nodes[snapshot.plan.root])
    if (not isinstance(take, Limit) or take.phase != "final" or take.ensure_at_most_one or take.offset is not None
            or take.count.kind != "literal" or type(take.count.value) is not int or not 0 < take.count.value < 2**64):
        return None
    top = copies(nodes[take.input])
    if (not isinstance(top, Sort) or top.id != root.inputs[0] or top.phase != "intermediate"
            or top.limit != take.count or not top.order or top.order != incoming[0].order):
        return None
    producer = stages[incoming[0].producer]
    if len(producer.outputs) != 1 or producer.outputs[0].node != top.id or top.input not in producer.nodes:
        return None
    return top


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
    top = _merged_top_sort(snapshot, nodes)
    if top is None:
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

    # A buffered root of copies and one optional comparison must pull the
    # join to completion. A LIMIT or an unused output needs separate proof.
    stages = graph.stage_map()
    stage = stages[graph.root_stage]
    join = nodes[snapshot.plan.root]
    live = set(snapshot.plan.output)
    while isinstance(join, Project):
        if join.logical_window or any(
                c.expression.kind != "column" or c.error_on_null or c.require_total or c.require_at_most_one is not None
                for c in join.columns):
            return None
        live = {c.expression.column for c in join.columns if c.output in live}
        join = nodes[join.input]
    if isinstance(join, Sort):
        # A buffered Merge drains all sorted streams. A TopSort or a
        # result LIMIT could allow the reader to stop early.
        incoming = [edge for edge in graph.edges if edge.consumer == stage.id]
        if (join.limit is not None or len(incoming) != 1 or incoming[0].kind != "merge"
                or stage.inputs != (join.id,)):
            return None
        stage = stages[incoming[0].producer]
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
