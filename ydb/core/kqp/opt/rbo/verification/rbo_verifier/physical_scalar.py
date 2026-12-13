"""Recognize a compulsory scalar check at a physical broadcast boundary."""

from dataclasses import replace

from .bounds import RowBound
from .ir import Filter, Join, Project, Snapshot, Sort, stage_input_slots


def witness_bound(pairs, bound: RowBound) -> RowBound | None:
    """Two rows can violate a count guard. Keep all stricter input restrictions."""
    if (bound if isinstance(bound, int) else bound.default) <= 2:
        return None
    for _, after in pairs:
        if broadcast_guard(after, after.plan.node_map()) is not None:
            # TableRowBounds clips every table cap to the new default.
            return 2 if isinstance(bound, int) else replace(bound, default=2)
    return None


def _comparison_columns(predicate):
    if (predicate.kind in {"eq", "gt", "gte", "lt", "lte"}
            and all(arg.kind == "column" for arg in predicate.args)):
        return {arg.column for arg in predicate.args}
    return None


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
    if (not isinstance(checked, Project) or checked.logical_window or any(
            c.expression.kind != "column" or c.error_on_null or c.require_total for c in checked.columns)):
        return None
    guards = [c for c in checked.columns if c.require_at_most_one is not None]
    if len(guards) != 1 or guards[0].output not in live:
        return None
    if cross_columns and cross_columns.intersection(c.output for c in checked.columns) != {guards[0].output}:
        # Require a comparison between the probe and the checked value.
        return None
    return checked.id
