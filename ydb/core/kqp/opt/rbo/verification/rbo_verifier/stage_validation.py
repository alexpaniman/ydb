"""Validate StageGraph ports, edge semantics, storage routing and task counts.

Stage tasks can only be inferred after checking every stream occurrence.
A physical comparison consumes the same task bounds as this pass.
"""

from __future__ import annotations

from collections import Counter
from dataclasses import replace
import re
from typing import TYPE_CHECKING, Mapping

from . import decimal
from .types import BOOL, FLOAT_TYPES, INTEGER_TYPES, VOID
from .expression_types import validate_order_column
from .model import (
    Aggregate, BINARY64_SEMANTIC_MODE, Column, Expr, Filter, HASH_FUNCTIONS, Join, MarkJoin, Plan, PointLookup,
    Project, STAGE_CONNECTION_FIELDS,
    Scan, SnapshotError, SortOrder, Stage, StageEdge, StageGraph, StageOutput, UnionAll, _bool, _fail, _index, _string,
    _unique, column_shard_routes, plan_node_inputs, stage_input_slots,
)

if TYPE_CHECKING:
    from .snapshot import Snapshot


def _names(names: tuple[str, ...], path: str) -> None:
    if not isinstance(names, tuple):
        _fail(path, "expected an immutable tuple of names")
    for index, name in enumerate(names):
        _string(name, f"{path}[{index}]")


def split_fused_inputs(plan: Plan, graph: StageGraph, markers: Mapping[int, str]) -> StageGraph:
    """Undo exactly TryFuseColumnRead for the execution model.

    The reader fixes its consumer's parallelism. A private source connected
    by a Map has identical per-task streams, including empty tasks. Restore
    the logical child order and let ordinary graph validation audit every
    resulting edge, output, task count and shard route.
    """
    nodes = plan.node_map()
    stages, edges = list(graph.stages), list(graph.edges)
    for index, scan_id in markers.items():
        path = f"snapshot.stage_graph.stages[{index}].fused_read"
        stage, scan = stages[index], nodes.get(scan_id)
        _string(stage.id, path)
        _names(stage.nodes, path)
        if (stage.source_storage != "column" or not isinstance(scan, Scan) or scan.storage != "column"
                or stage.nodes.count(scan_id) != 1):
            _fail(path, "expected the stage's single column-store scan")
        uses = [(node, side) for node in plan.nodes
                for side, child in enumerate(plan_node_inputs(node)) if child == scan_id]
        if len(uses) != 1 or not isinstance(uses[0][0], (Join, MarkJoin)) or uses[0][0].id not in stage.nodes:
            _fail(path, "the fused scan must feed exactly one local join")
        join, side = uses[0]
        children = (join.left, join.right)
        incoming = [i for i, edge in enumerate(graph.edges) if edge.consumer == stage.id]
        if len(incoming) != 1 or stage.inputs != (children[1 - side],) or children[1 - side] in stage.nodes:
            _fail(path, "expected only the other join input")
        sibling = edges[incoming[0]]
        if sibling.kind not in {"broadcast", "hash_shuffle"} or _index(sibling.consumer_input, path) != 0:
            _fail(path, "expected one Broadcast or HashShuffle in slot zero")
        source = f"{stage.id}/scan"
        stages.append(Stage(source, (scan_id,), (), (StageOutput(0, scan_id),), "column"))
        stages[index] = replace(stage, nodes=tuple(n for n in stage.nodes if n != scan_id),
                                inputs=children, source_storage=None)
        edges[incoming[0]] = replace(sibling, consumer_input=1 - side)
        edges.append(StageEdge(f"{stage.id}/map", source, stage.id, 0, 0, side, "map"))
    return replace(graph, stages=tuple(stages), edges=tuple(edges))


def local_hash_routes(graph: StageGraph, schemas) -> frozenset[str]:
    """HashV1 routes whose optional encoding cannot be shared across edges.

    TPhysicalQueryBuilder disables block propagation when a stage has
    multiple HashV1 inputs. With one such input the capture leaves the
    choice open. TBlockHashV1 hashes OriginalType, so a present Optional
    carries a tag. THashV1 and both HashV2 paths use the unwrapped type.
    """
    routes = [e for e in graph.edges if e.hash_function == "HashV1"]
    receivers = Counter(e.consumer for e in routes)
    stages = graph.stage_map()
    local = set()
    for edge in routes:
        if receivers[edge.consumer] != 1:
            continue
        source = stages[edge.consumer].inputs[edge.consumer_input]
        if any(schemas[source][key].nullable for key in edge.keys):
            local.add(edge.id)
    return frozenset(local)


def validate_edge(edge: StageEdge, path: str) -> None:
    """Check the closed connection variant before indexing any ports."""
    if not isinstance(edge, StageEdge):
        _fail(path, "expected a StageEdge")
    _string(edge.id, f"{path}.id")
    _string(edge.producer, f"{path}.producer")
    _string(edge.consumer, f"{path}.consumer")
    _index(edge.occurrence, f"{path}.occurrence")
    _index(edge.producer_output, f"{path}.producer_output")
    _index(edge.consumer_input, f"{path}.consumer_input")
    kind = _string(edge.kind, f"{path}.kind")
    if kind not in STAGE_CONNECTION_FIELDS:
        _fail(f"{path}.kind", f"unsupported connection kind {kind!r}")
    _names(edge.keys, f"{path}.keys")
    if not isinstance(edge.order, tuple) or not all(isinstance(item, SortOrder) for item in edge.order):
        _fail(f"{path}.order", "expected an immutable tuple of sort keys")

    if kind == "hash_shuffle":
        if not edge.keys:
            _fail(f"{path}.keys", "must not be empty")
        if _string(edge.hash_function, f"{path}.hash_function") not in HASH_FUNCTIONS:
            _fail(f"{path}.hash_function", f"unsupported hash function {edge.hash_function!r}")
        _bool(edge.use_spilling, f"{path}.use_spilling")
    elif edge.keys or edge.hash_function is not None or edge.use_spilling is not None:
        _fail(path, f"{kind} cannot carry hash settings")

    if kind == "union_all":
        _bool(edge.parallel, f"{path}.parallel")
    elif edge.parallel is not None:
        _fail(path, f"{kind} cannot specify parallel union")
    if (kind == "merge") != bool(edge.order):
        _fail(f"{path}.order", "only merge connections require a nonempty order")


def validate_stage_declarations(graph: StageGraph, plan: Plan) -> None:
    """Validate metadata on the wire and in directly constructed Python plans.

    The topology pass runs later because it needs inferred column types.
    Native block join evidence is only supplied by the adapter.
    """
    path = "snapshot.stage_graph"
    if not isinstance(graph, StageGraph) or not isinstance(graph.stages, tuple) or not isinstance(graph.edges, tuple):
        _fail(path, "expected a StageGraph with immutable stages and edges")
    _string(graph.root_stage, f"{path}.root_stage")
    if not isinstance(graph.native_block_joins, frozenset) or (
        graph.native_block_joins and not graph.native_block_joins <= {n.id for n in plan.nodes if isinstance(n, (Join, MarkJoin))}
    ):
        _fail(f"{path}.native_block_joins", "expected a frozen set of join IDs")
    for index, stage in enumerate(graph.stages):
        where = f"{path}.stages[{index}]"
        if not isinstance(stage, Stage):
            _fail(where, "expected a Stage")
        _string(stage.id, f"{where}.id")
        _names(stage.nodes, f"{where}.nodes")
        _names(stage.inputs, f"{where}.inputs")
        if not stage.nodes:
            _fail(f"{where}.nodes", "must not be empty")
        if stage.source_storage not in (None, "row", "column"):
            _fail(f"{where}.source_storage", "expected null, 'row', or 'column'")
        if not isinstance(stage.outputs, tuple) or not stage.outputs:
            _fail(f"{where}.outputs", "must not be empty")
        for slot, output in enumerate(stage.outputs):
            key = f"{where}.outputs[{slot}]"
            if not isinstance(output, StageOutput):
                _fail(key, "expected a StageOutput")
            _index(output.index, f"{key}.index")
            _string(output.node, f"{key}.node")
    for index, edge in enumerate(graph.edges):
        validate_edge(edge, f"{path}.edges[{index}]")
    _unique([stage.id for stage in graph.stages], f"{path}.stages")
    _unique([edge.id for edge in graph.edges], f"{path}.edges")


def _validate_row_read_range_predicate(snapshot: Snapshot, scan: Scan, path: str) -> None:
    """Validate the storage predicate after physical range interpretation."""
    table = snapshot.table_map()[scan.table]
    if table.derived_from is not None:
        if not table.primary_key or len(table.primary_key) < 2:
            _fail(path, "index prefix needs one composite physical key")
        key_name = table.primary_key[0]
        key = table.column_map()[key_name]
        bindings = [mapping.output for mapping in scan.columns + scan.predicate_columns
                    if mapping.source == key_name]
        predicate = scan.predicate
        exact_equality = (
            len(bindings) == 1 and predicate is not None
            and predicate.kind == "eq" and not predicate.null_safe and len(predicate.args) == 2
            and predicate.args[0].kind == "column" and predicate.args[0].column == bindings[0]
        )
        if key.type == BOOL:
            if (not exact_equality or predicate.args[1].kind != "literal"
                    or predicate.args[1].result_type != BOOL
                    or type(predicate.args[1].value) is not bool):
                _fail(path, "derived index range requires an exact non-NULL Bool literal prefix")
            return
        # Native export admits this equality only after auditing the complete
        # RangeFor/RangeMultiply/full-suffix expression and LiteralRange
        # precedence. This semantic IR does not claim to encode a raw storage
        # Decimal interval: SQL equality excludes NaN, unlike storage equality.
        keys = [table.column_map()[name] for name in table.primary_key]
        if (not decimal.is_type(key.type) or key.nullable or len(keys) > 4
                or any(column.nullable or column.type not in {"String", "Utf8"}
                       for column in keys[1:]) or not exact_equality):
            _fail(path, "derived Decimal index range needs an exact required equality prefix and String/Utf8 suffix")
        bound = predicate.args[1]
        if (bound.result_type != key.type
                or (bound.kind == "literal" and not isinstance(bound.value, decimal.Literal))
                or (bound.kind == "parameter" and bound.nullable is not False)
                or bound.kind not in {"literal", "parameter"}):
            _fail(path, "derived Decimal index range bound must be an exact required literal or parameter")
        return
    if not table.primary_key:
        _fail(path, "row read range requires a physical primary key")
    catalog = table.column_map()
    keys = [catalog[name] for name in table.primary_key]
    predicate = scan.predicate
    assert predicate is not None

    def check(comparison: Expr, key: Column, operators: set[str], *, reversed_args: bool = False) -> None:
        if comparison.kind not in operators or comparison.null_safe or len(comparison.args) != 2:
            _fail(path, "unexpected row range comparison")
        bindings = [c.output for c in scan.columns + scan.predicate_columns if c.source == key.name]
        source, bound = reversed(comparison.args) if reversed_args else comparison.args
        if len(bindings) != 1 or source.kind != "column" or source.column != bindings[0]:
            _fail(path, "row read range comparison must use its physical primary key")
        literal = decimal.Literal if decimal.is_type(key.type) else int
        if (bound.kind not in {"literal", "parameter"} or bound.result_type != key.type
                or (bound.kind == "literal" and type(bound.value) is not literal)
                or (bound.kind == "parameter" and bound.nullable is not False)):
            _fail(path, "row read range bound must be an exact required key literal or parameter")

    if len(keys) == 1 and decimal.is_type(keys[0].type) and not keys[0].nullable:
        # Keep the declared predicate of a semantic snapshot. Native row
        # boundaries use signed key order and can include a NaN endpoint.
        if predicate.kind == "not" and predicate.args[0].kind == "eq":
            check(predicate.args[0], keys[0], {"eq"})
            return
        if predicate.kind in {"eq", "gt", "gte", "lt", "lte"}:
            check(predicate, keys[0], {predicate.kind})
            return
        terms = predicate.args if predicate.kind == "and" else (predicate,)
        if not 1 <= len(terms) <= 2:
            _fail(path, "expected one Decimal interval")
        for index, term in enumerate(terms):
            negated = term.kind == "not"
            order = term.args[0] if negated else term
            reversed_args = bool(order.args) and order.args[0].kind != "column"
            check(order, keys[0], {"decimal_row_lt"}, reversed_args=reversed_args)
            # lower < key and NOT (key < lower) are the two lower bounds.
            lower = reversed_args != negated
            if len(terms) == 2 and lower != (index == 0):
                _fail(path, "expected Decimal lower then upper bound")
        return

    if (len(keys) == 1 and keys[0].type in INTEGER_TYPES and not keys[0].nullable
            and predicate.kind == "literal" and predicate.result_type == BOOL and type(predicate.value) is bool):
        if sum(c.source == keys[0].name for c in scan.columns + scan.predicate_columns) != 1:
            _fail(path, "row read range key requires one exact scan binding")
        return
    if any(key.type not in {"Int32", "Int64"} or key.nullable for key in keys):
        _fail(path, "row read interval requires non-null Int32 or Int64 keys")
    if len(keys) == 1 and predicate.kind != "and":
        check(predicate, keys[0], {"eq", "gt", "gte", "lt", "lte"})
        return
    # A two-sided interval may follow exact equalities on the leading keys.
    terms = predicate.args
    if predicate.kind != "and" or not 2 <= len(terms) <= len(keys) + 1:
        _fail(path, "row read range requires one interval with ordered lower/upper bounds")
    for key, term in zip(keys, terms[:-2]):
        check(term, key, {"eq"})
    last = keys[len(terms) - 2]
    check(terms[-2], last, {"gt", "gte"})
    check(terms[-1], last, {"lt", "lte"})


def replicate_input(nodes, sinks, members, schemas):
    """Return the common producer of complete, passive Replicate ports.

    A filter or partial aggregate may consume a port in the same task.
    Those operations remain in the plan and must be proved separately.
    """
    if not sinks or schemas is None:
        return None
    ports = []
    for sink in sinks:
        node = nodes[sink]
        if (isinstance(node, Filter) or isinstance(node, Aggregate) and node.phase == "intermediate") and node.input in members:
            node = nodes[node.input]
        if not isinstance(node, Project) or not node.ordered or not node.columns:
            return None
        ports.append(node)
    candidate = ports[0].input
    if candidate not in members or len({p.id for p in ports}) != len(ports):
        return None
    source = set(schemas[candidate])
    for port in ports:
        if (port.input != candidate or len(port.columns) != len(source)
                or any(c.expression.kind != "column" or c.error_on_null or c.require_total
                       or c.require_at_most_one is not None for c in port.columns)
                or {c.expression.column for c in port.columns} != source):
            return None
    return candidate


def interval_sum_source(nodes, partial):
    """Trace each contribution to at most one occurrence of one base row."""
    node = nodes[partial.input]
    argument = partial.aggregates[0].input
    literal = None
    while isinstance(node, (Project, Filter)):
        if isinstance(node, Project):
            if node.logical_window:
                return None, None
            if argument is not None:
                expr = next(c.expression for c in node.columns if c.output == argument)
                if expr.kind == "literal" and expr.result_type == "Interval":
                    literal = expr.value
                argument = expr.column if expr.kind == "column" else None
        node = nodes[node.input]
    return (node, literal) if isinstance(node, Scan) else (None, None)


def _validate_interval_sums(graph, nodes, owner):
    """Only a matching final SUM may observe a partial. Flushing is private."""
    groups = {n.id: n for n in nodes.values() if isinstance(n, Aggregate) and any(t.interval_sum for t in n.aggregates)}
    if not groups:
        return
    path = "snapshot.stage_graph"
    stages = graph.stage_map()
    matched = set()
    for final in groups.values():
        if final.phase != "final":
            continue
        partial = groups.get(final.input)
        if (partial is None or partial.phase != "intermediate" or final.keys != partial.keys
                or len(final.aggregates) != 1 or len(partial.aggregates) != 1
                or final.aggregates[0].input != partial.aggregates[0].output):
            _fail(path, "Interval SUM requires matching partial and final groups")
        scan, _ = interval_sum_source(nodes, partial)
        source = stages[owner[partial.id]]
        dest = stages[owner[final.id]]
        edges = [edge for edge in graph.edges if edge.producer == source.id]
        if (scan is None or owner[scan.id] != source.id or source.inputs or len(source.outputs) != 1
                or source.outputs[0].node != partial.id or dest.inputs != (partial.id,)
                or len(edges) != 1 or edges[0].consumer != dest.id):
            _fail(path, "Interval SUM needs a private reduction over one scan")
        edge = edges[0]
        if not (edge.kind == "union_all" and not edge.parallel
                or edge.kind == "hash_shuffle" and edge.keys and set(edge.keys) <= set(final.keys)):
            _fail(path, "Interval SUM requires a serial gather or shuffle on the grouping key")
        matched.update((partial.id, final.id))
    if groups.keys() != matched:
        _fail(path, "Interval SUM partials cannot be exposed")


def validate_stage_graph(
    snapshot: Snapshot,
    schemas: Mapping[str, Mapping[str, Column]],
    average_state_carriers: frozenset[tuple[str, str]],
) -> None:
    graph = snapshot.stage_graph
    if graph is None:
        if any(
            isinstance(node, Scan)
            and node.pushed_limit is not None
            for node in snapshot.plan.nodes
        ):
            _fail(
                "snapshot.stage_graph",
                "a pushed scan limit requires a physical source stage",
            )
        # A reviewed row-local predicate has the same bag semantics before
        # stage assignment. Pushed limits still need task-local selection.
        return
    path = "snapshot.stage_graph"
    if not graph.stages:
        _fail(f"{path}.stages", "must not be empty")
    stages = graph.stage_map()
    if graph.root_stage not in stages:
        _fail(f"{path}.root_stage", f"unknown stage {graph.root_stage!r}")

    plan_nodes = snapshot.plan.node_map()
    owner: dict[str, str] = {}
    outputs: dict[tuple[str, int], str] = {}
    for stage_index, stage in enumerate(graph.stages):
        stage_path = f"{path}.stages[{stage_index}]"
        _unique(stage.nodes, f"{stage_path}.nodes")
        members = set(stage.nodes)
        seen: set[str] = set()
        same_stage_parents = {node_id: 0 for node_id in stage.nodes}
        for node_id in stage.nodes:
            if node_id not in plan_nodes:
                _fail(f"{stage_path}.nodes", f"unknown plan node {node_id!r}")
            if node_id in owner:
                _fail(f"{stage_path}.nodes", f"plan node {node_id!r} is also in stage {owner[node_id]!r}")
            local_inputs = [item for item in plan_node_inputs(plan_nodes[node_id]) if item in members]
            if isinstance(plan_nodes[node_id], (Join, MarkJoin, UnionAll, PointLookup)) and local_inputs:
                _fail(
                    f"{stage_path}.nodes",
                    "Join/UnionAll inputs must cross stage boundaries",
                )
            if any(item not in seen for item in local_inputs):
                _fail(f"{stage_path}.nodes", "must be in local topological order")
            for item in local_inputs:
                same_stage_parents[item] += 1
            seen.add(node_id)
            owner[node_id] = stage.id

        sinks = [node_id for node_id, parents in same_stage_parents.items() if parents == 0]
        port_input = replicate_input(plan_nodes, sinks, members, schemas)
        if len(sinks) != 1 and port_input is None:
            _fail(stage_path, "must have exactly one local output sink or passive ports of one shared producer")
        if port_input is not None and len(sinks) > 1:
            if len(stage.outputs) != len(sinks) or {output.node for output in stage.outputs} != set(sinks):
                _fail(f"{stage_path}.outputs", "every passive port must have exactly one output")

        expected_inputs = tuple(slot[2] for slot in stage_input_slots(snapshot.plan, stage))
        if stage.inputs != expected_inputs:
            _fail(
                f"{stage_path}.inputs",
                f"expected cross-stage child occurrences {expected_inputs!r}",
            )
        indices = [output.index for output in stage.outputs]
        if sorted(indices) != list(range(len(indices))):
            _fail(f"{stage_path}.outputs", "indices must be contiguous from zero")
        for output in stage.outputs:
            if output.node not in seen:
                _fail(f"{stage_path}.outputs", f"node {output.node!r} is not a stage member")
            if output.node not in sinks:
                _fail(f"{stage_path}.outputs", "every output must map a local stage sink")
            outputs[(stage.id, output.index)] = output.node

        scans = [plan_nodes[node_id] for node_id in stage.nodes if isinstance(plan_nodes[node_id], Scan)]
        # The adapter reserves this synthetic relation for a declared
        # List<Struct> on an external EmptySource. DQ iterates the entire
        # parameter once in a compute task, without storage partitioning.
        parameter_scans = [s for s in scans if re.fullmatch(r"AS_TABLE\(\$[A-Za-z_][A-Za-z_0-9]*\)", s.table)]
        if parameter_scans:
            scan = parameter_scans[0]
            table = snapshot.table_map()[scan.table]
            if (len(scans) != 1 or stage.inputs or stage.source_storage is not None or scan.storage is not None
                    or scan.pushed_limit is not None or scan.predicate is not None or scan.can_fail
                    or scan.predicate_columns or table.unique_keys or table.primary_key is not None
                    or table.derived_from is not None or table.uniform_column_shard_keys or table.modulo_column_shards):
                _fail(stage_path, "AS_TABLE requires one unpartitioned parameter source")
        elif stage.source_storage is None and scans:
            _fail(f"{stage_path}.source_storage", "a scan stage must declare source storage")
        if stage.source_storage is not None:
            if len(scans) != 1 or stage.inputs:
                _fail(stage_path, "a source stage must contain one scan and have no inputs")
            if scans[0].storage is not None and scans[0].storage != stage.source_storage:
                _fail(f"{stage_path}.source_storage", "source storage disagrees with the scan")
        if scans and scans[0].pushed_limit is not None and stage.source_storage != "column":
            if scans[0].storage != "row" or not scans[0].pushed_limit.value:
                _fail(f"{stage_path}.source_storage", "a pushed row limit requires explicit row storage and a positive count")
        if scans and scans[0].predicate is not None and stage.source_storage == "row":
            _validate_row_read_range_predicate(
                snapshot, scans[0], f"{stage_path}.source_storage")

    missing = plan_nodes.keys() - owner.keys()
    if missing:
        _fail(f"{path}.stages", f"plan nodes have no stage: {', '.join(sorted(missing))}")
    root = stages[graph.root_stage]
    if len(root.outputs) != 1:
        _fail(f"{path}.root_stage", "must have exactly the synthetic output zero")
    if outputs.get((root.id, 0)) != snapshot.plan.root:
        _fail(f"{path}.root_stage", "output zero must be the plan root")

    edge_by_consumer_input: dict[tuple[str, int], StageEdge] = {}
    edge_by_producer_output: dict[tuple[str, int], StageEdge] = {}
    occurrences: dict[tuple[str, str], list[tuple[int, int]]] = {}
    adjacency: dict[str, set[str]] = {stage.id: set() for stage in graph.stages}
    for edge_index, edge in enumerate(graph.edges):
        edge_path = f"{path}.edges[{edge_index}]"
        producer = stages.get(edge.producer)
        consumer = stages.get(edge.consumer)
        if producer is None or consumer is None:
            _fail(edge_path, "references an unknown producer or consumer stage")
        if edge.producer == edge.consumer:
            _fail(edge_path, "self-edges are not allowed")
        produced_node = outputs.get((edge.producer, edge.producer_output))
        if produced_node is None:
            _fail(f"{edge_path}.producer_output", "unknown producer output")
        producer_output = (edge.producer, edge.producer_output)
        if producer_output in edge_by_producer_output:
            _fail(f"{edge_path}.producer_output", "is already consumed")
        edge_by_producer_output[producer_output] = edge
        if edge.consumer_input >= len(consumer.inputs):
            _fail(f"{edge_path}.consumer_input", "is outside the consumer input list")
        if consumer.inputs[edge.consumer_input] != produced_node:
            _fail(edge_path, "producer output does not match the consumer input occurrence")
        ordinal = (edge.consumer, edge.consumer_input)
        if ordinal in edge_by_consumer_input:
            _fail(f"{edge_path}.consumer_input", "is already connected")
        edge_by_consumer_input[ordinal] = edge
        occurrences.setdefault((edge.producer, edge.consumer), []).append(
            (edge.consumer_input, edge.occurrence)
        )
        adjacency[edge.producer].add(edge.consumer)

        consumer_node = plan_nodes[stage_input_slots(snapshot.plan, consumer)[edge.consumer_input][0]]
        if (edge.kind == "stream_lookup") != isinstance(consumer_node, PointLookup):
            _fail(edge_path, "stream_lookup must connect exactly the PointLookup input")
        if edge.kind == "stream_lookup" and len(consumer.inputs) != 1:
            _fail(edge_path, "point lookup stage must have exactly one input")

        columns = schemas[produced_node]
        for column in edge.keys:
            if column not in columns:
                _fail(f"{edge_path}.keys", f"column {column!r} is not produced")
            if (produced_node, column) in average_state_carriers:
                _fail(
                    edge_path,
                    "intermediate avg state may only be transported as payload",
                )
            if columns[column].type in FLOAT_TYPES and (snapshot.semantic_mode != BINARY64_SEMANTIC_MODE
                                                        or edge.hash_function != "HashV2"):
                _fail(f"{edge_path}.keys", f"hash routing may not consume {columns[column].type} without binary64 HashV2")
            if columns[column].type == VOID:
                _fail(
                    f"{edge_path}.keys",
                    "void may only flow transparently to a canonical count aggregate",
                )
        for item in edge.order:
            if item.column not in columns:
                _fail(f"{edge_path}.order", f"column {item.column!r} is not produced")
            if (produced_node, item.column) in average_state_carriers:
                _fail(
                    edge_path,
                    "intermediate avg state may only be transported as payload",
                )
            validate_order_column(
                columns[item.column],
                item,
                f"{edge_path}.order",
            )

    for stage in graph.stages:
        declared_outputs = {(stage.id, output.index) for output in stage.outputs}
        consumed_outputs = {
            producer_output
            for producer_output in edge_by_producer_output
            if producer_output[0] == stage.id
        }
        if stage.id == graph.root_stage:
            if consumed_outputs:
                _fail(f"stage {stage.id!r}.outputs", "root output must not feed another stage")
        elif consumed_outputs != declared_outputs:
            _fail(
                f"stage {stage.id!r}.outputs",
                "every declared output must feed exactly one edge occurrence",
            )

        stage_edges = sorted(
            (edge for edge in graph.edges if edge.consumer == stage.id),
            key=lambda edge: edge.consumer_input,
        )
        connected = [edge.consumer_input for edge in stage_edges]
        if connected != list(range(len(stage.inputs))):
            _fail(f"stage {stage.id!r}.inputs", "every input must have exactly one connection")
        closed: set[str] = set()
        previous: str | None = None
        for edge in stage_edges:
            if edge.producer != previous:
                if edge.producer in closed:
                    _fail(f"stage {stage.id!r}.inputs", "connections from one producer must be grouped")
                if previous is not None:
                    closed.add(previous)
                previous = edge.producer
    for pair, values in occurrences.items():
        ordered = [occurrence for _, occurrence in sorted(values)]
        if ordered != list(range(len(values))):
            _fail(
                f"{path}.edges",
                f"occurrences for {pair!r} must follow effective consumer input order",
            )

    visiting: set[str] = set()
    reached: set[str] = set()
    reverse: dict[str, set[str]] = {stage.id: set() for stage in graph.stages}
    for producer, consumers in adjacency.items():
        for consumer in consumers:
            reverse[consumer].add(producer)

    def visit(stage_id: str) -> None:
        if stage_id in visiting:
            _fail(f"{path}.edges", f"cycle through stage {stage_id!r}")
        if stage_id in reached:
            return
        visiting.add(stage_id)
        for producer in reverse[stage_id]:
            visit(producer)
        visiting.remove(stage_id)
        reached.add(stage_id)

    visit(graph.root_stage)
    if reached != stages.keys():
        _fail(f"{path}.stages", "every stage must reach root_stage")

    infer_stage_task_counts(graph, path)
    column_shard_routes(snapshot, schemas)
    _validate_interval_sums(graph, plan_nodes, owner)


def infer_stage_task_counts(graph: StageGraph, path: str) -> dict[str, int]:
    """Mirror CountComputeTasks in the bounded one/two-task model."""

    stages = graph.stage_map()
    incoming = {
        stage.id: tuple(sorted(
            (edge for edge in graph.edges if edge.consumer == stage.id),
            key=lambda edge: edge.consumer_input,
        ))
        for stage in graph.stages
    }
    counts: dict[str, int] = {}
    visiting: set[str] = set()

    def task_count(stage_id: str) -> int:
        if stage_id in counts:
            return counts[stage_id]
        if stage_id in visiting:
            _fail(f"{path}.edges", f"cycle through stage {stage_id!r}")
        visiting.add(stage_id)
        stage = stages[stage_id]
        edges = incoming[stage_id]
        if stage.source_storage is not None:
            result = 2
        elif not edges:
            result = 1
        else:
            # CountComputeTasks starts with one task. Map copies its producer's
            # count at its physical input position, while ParallelUnionAll
            # takes the running maximum. HashShuffle selects the bounded two
            # tasks only when no Map connection forces the count.
            result = 1
            has_hash = False
            force_map_tasks = False
            map_count = 0
            for edge in edges:
                producer_tasks = task_count(edge.producer)
                if edge.preserves_task_index:
                    result = producer_tasks
                    force_map_tasks = True
                    map_count += 1
                elif edge.kind == "hash_shuffle":
                    has_hash = True
                elif edge.kind == "union_all" and edge.parallel:
                    result = max(result, producer_tasks)

            if map_count > 1:
                _fail(
                    f"stage {stage_id!r}.inputs",
                    "only one Map connection is physically allowed",
                )
            if has_hash and not force_map_tasks:
                result = 2

            # Channel builders impose these constraints after task counting.
            for edge in edges:
                producer_tasks = task_count(edge.producer)
                if edge.preserves_task_index and producer_tasks != result:
                    _fail(
                        f"stage {stage_id!r}.inputs",
                        "Map producer and consumer task counts must match",
                    )
                if edge.kind == "union_all" and not edge.parallel and result != 1:
                    _fail(
                        f"stage {stage_id!r}.inputs",
                        "serial UnionAll requires exactly one consumer task",
                    )
                if edge.kind == "merge" and result != 1:
                    _fail(
                        f"stage {stage_id!r}.inputs",
                        "Merge requires exactly one consumer task",
                    )

        if result not in {1, 2}:
            _fail(f"stage {stage_id!r}.inputs", "task count exceeds the version-one bound")
        visiting.remove(stage_id)
        counts[stage_id] = result
        return result

    task_count(graph.root_stage)
    return counts


def stage_task_counts(snapshot: Snapshot) -> dict[str, int]:
    """Return validated bounded task counts for a snapshot StageGraph."""

    if snapshot.stage_graph is None:
        raise SnapshotError("snapshot.stage_graph: expected a StageGraph")
    return infer_stage_task_counts(snapshot.stage_graph, "snapshot.stage_graph")
