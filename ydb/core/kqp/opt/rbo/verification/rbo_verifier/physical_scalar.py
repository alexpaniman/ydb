"""Recognize a compulsory scalar check at a physical broadcast boundary."""

from .ir import Filter, Join, Project, Snapshot, stage_input_slots


def broadcast_guard(snapshot: Snapshot, nodes) -> str | None:
    """Return the sole checked projection if the join must read its entire output.

    AssignStage builds a Map/Broadcast pair for a keyed MapJoin. With the
    native BlockHashJoin selection this is a right build, never a reverse
    join. The implementation finishes reading the build stream before
    probing. Even an empty probe therefore cannot hide a failing group.
    """
    graph = snapshot.stage_graph
    if graph is None or not graph.native_block_joins or snapshot.plan.subplans:
        return None

    # A buffered root of copies and one optional comparison must pull the
    # join to completion. A LIMIT or an unused output needs separate proof.
    result = nodes[snapshot.plan.root]
    if (not isinstance(result, Project) or result.logical_window or any(
            c.expression.kind != "column" or c.error_on_null or c.require_total or c.require_at_most_one is not None
            for c in result.columns)):
        return None
    live = {c.expression.column for c in result.columns if c.output in snapshot.plan.output}
    join = nodes[result.input]
    if isinstance(join, Filter):
        predicate = join.predicate
        if (predicate.kind not in {"eq", "gt", "gte", "lt", "lte"}
                or any(arg.kind != "column" for arg in predicate.args)):
            return None
        live.update(arg.column for arg in predicate.args)
        join = nodes[join.input]
    if (not isinstance(join, Join) or join.id not in graph.native_block_joins
            or join.kind != "left" or not join.keys
            or join.predicate.kind != "literal" or join.predicate.value is not True):
        return None
    stages = graph.stage_map()
    root = stages[graph.root_stage]
    if stage_input_slots(snapshot.plan, root) != ((join.id, 0, join.left), (join.id, 1, join.right)):
        return None
    inputs = {edge.consumer_input: edge for edge in graph.edges if edge.consumer == root.id}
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
    return checked.id
