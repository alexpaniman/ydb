"""Sufficient conditions for interpreting a physical endpoint as one logical bag or sequence."""

from collections import Counter
from dataclasses import dataclass, replace
from functools import cache

from .aggregate_inputs import fold_argument_deduplication
from .analysis import ValidatedPlan, _order_insensitive_limits, project_effects, analyze_validated
from .bounds import TableRowBounds, table_rows
from .subquery_congruence import subquery_observation
from .subquery_rules import is_key_only_group, simplify_probe_inputs
from .distinct_unwrap import common_success, stored_unwraps
from .ir import (
    RESTRICTED_CONCAT_FINGERPRINT_PREFIX, Aggregate, AggregateTrait, EmptySource, Expr, Filter, InSubplan, Join, Limit, Project, Projection,
    MarkJoin, ScalarSubplan, Scan, SnapshotError, Sort, Stage, StageEdge, StageGraph, StageOutput, UnionAll,
    _closed_probe_input, _conjuncts, _plan_descendants, _total_probe_expression, column_shard_routes, plan_node_inputs,
    snapshot_expressions, stage_input_slots, stage_task_counts, WHOLE_PARTITION_DECIMAL_SUM_TYPE,
)
from .join import Payload, shape
from .logical_congruence import input_cardinality_bound, proven_observation
from .output_contract import padded_column
from .stage_validation import replicate_input
from .types import DOUBLE, INTEGER_TYPES, STRING_TYPES, is_decimal_type, is_exact_group_type, shuffle_key_type


def _combined_group(partial, final):
    # Floating sums depend on the reduction tree. Extrema can preserve
    # different bits inside a peer class. Leave both phases to the
    # schedule-aware SMT evaluator, even for one surviving partial.
    # Interval AggrAdd may overflow before the final conversion.
    if any(t.binary64_reduction or t.interval_sum for t in (*partial.aggregates, *final.aggregates)):
        return None
    # Every partial is consumed once. Grouped partials cover disjoint input
    # subbags. The final groups must merge precisely the same grouping keys.
    by_output = {trait.output: trait for trait in partial.aggregates}
    if partial.distinct_all and final.distinct_all:
        # DISTINCT retains every key tuple at least once. A second DISTINCT
        # on any subset of its aliases is a single DISTINCT on those fields.
        if any(t.function != "distinct" or t.unwrap or t.distinct or t.state is not None
               for t in (*partial.aggregates, *final.aggregates)):
            return None
        keys = tuple(dict.fromkeys(by_output[key].input for key in final.keys))
        traits = tuple(replace(t, input=by_output[t.input].input) for t in final.aggregates)
        return replace(final, input=partial.input, keys=keys, aggregates=traits, phase="undefined")
    if partial.keys != final.keys or partial.distinct_all or final.distinct_all:
        return None
    traits = []
    for end in final.aggregates:
        start = by_output.get(end.input)
        if (start is None or start.distinct or end.distinct or start.unwrap or end.unwrap
                or start.state != end.state or start.output_type != end.output_type
                or start.function not in {"min", "max", "sum", "count", "avg", "stddev_samp"}):
            return None
        if start.function == "avg":
            if start.state is None or start.state.kind not in {"integral_double_v1", "decimal"}:
                return None
        elif start.function == "stddev_samp":
            if start.state is None or start.state.kind != "binary64_variance_v1" or start.state.source_type not in INTEGER_TYPES:
                return None
        elif start.state is not None:
            return None
        if end.function != ("sum" if start.function == "count" else start.function):
            return None
        if start.function == "count" and end.output_nullable:
            return None
        traits.append(replace(start, output=end.output, output_nullable=end.output_nullable))
    if {t.input for t in final.aggregates} != by_output.keys():
        return None
    return replace(final, input=partial.input, aggregates=tuple(traits), phase="undefined")


def _counted_prefixes(nodes, schemas, uses, routes, locations, tasks, total_projection):
    """Preserve the size of a serial counted prefix or one scalar choice.

    A COUNT of required values observes only the size. For a global cap
    K, retaining at least min(K, shard size) occurrences per task suffices.
    A COUNT/MIN scalar under LIMIT 1 also observes the selected value.
    Require an unordered read and serial gather. Any eligible occurrence
    can be kept locally and selected globally, including a NULL payload.
    """
    admitted = set()
    if schemas is None:
        return admitted
    for group in nodes.values():
        if (not isinstance(group, Aggregate) or group.phase not in {"intermediate", "final"}
                or group.keys or group.distinct_all or not group.aggregates
                or any(t.distinct or t.unwrap or t.state for t in group.aggregates)):
            continue
        prefix = nodes[group.input]
        if (not isinstance(prefix, Project) or prefix.logical_window
                or any(c.require_total or c.error_on_null or c.require_at_most_one is not None
                       or not _total_probe_expression(c.expression) for c in prefix.columns)):
            continue
        limit = nodes[prefix.input]
        if (not isinstance(limit, Limit) or limit.phase != "final" or limit.offset is not None
                or limit.ensure_at_most_one or limit.count.kind != "literal" or limit.count.value <= 0):
            continue
        counts = all(t.function == "count" and not schemas[group.input][t.input].nullable for t in group.aggregates)
        picked = (group.phase == "intermediate" and limit.count.value == 1
                  and len(group.aggregates) == 2 and {t.function for t in group.aggregates} == {"count", "min"})
        if not counts and not picked:
            continue
        # A local LIMIT or a per-task COUNT can multiply the cap. Require
        # one gather before LIMIT and one copy all the way to COUNT.
        if (any(uses[n.id] != 1 for n in (limit, prefix))
                or any(tasks[locations[n.id]] != 1 for n in (limit, prefix, group))):
            continue
        consumer = limit
        source = nodes[limit.input]
        while total_projection(source) and locations[source.id] == locations[limit.id] and uses[source.id] == 1:
            consumer, source = source, nodes[source.input]
        edge = routes.get((consumer.id, 0))
        if edge is None or uses[source.id] != 1:
            continue
        if isinstance(source, Scan) and edge.kind == "union_all" and not edge.parallel:
            local = source.task_items_limit
        elif counts and isinstance(source, Sort) and edge.kind == "merge":
            # The edge pass already checked the complete order. A local
            # top K also retains min(K, shard size) occurrences.
            local = source.limit
        else:
            continue
        if local is not None and local.value < limit.count.value:
            continue
        admitted.update((source.id, limit.id))
        # Intermediate counts still need a matching final reduction.
        if group.phase == "final":
            admitted.add(group.id)
    return admitted


def _logical_endpoint(snapshot, schemas=None, group_cut=None, *, row_bound=None):
    graph = snapshot.stage_graph
    if graph is None or snapshot.plan.subplans:
        return None
    tasks = stage_task_counts(snapshot)
    nodes = snapshot.plan.node_map()
    inert_limits = _order_insensitive_limits(snapshot, nodes, row_bound) if any(isinstance(n, Limit) for n in nodes.values()) else ()
    parents = {child: node for node in nodes.values() for child in plan_node_inputs(node)}
    uses = Counter(child for node in nodes.values() for child in plan_node_inputs(node))
    if set(uses) != nodes.keys() - {snapshot.plan.root}:
        return None
    hubs = {}
    for stage in graph.stages:
        if len(stage.outputs) == 1:
            continue
        producer = replicate_input(nodes, [out.node for out in stage.outputs], set(stage.nodes), schemas)
        if producer is None:
            return None
        hubs[producer] = len(stage.outputs)
    if any(count != hubs.get(child, 1) for child, count in uses.items()):
        return None
    # Independent visits of a shared bag must keep every correlated choice.
    # A sort can choose a tie order and a limit can select a different subset.
    pending = list(hubs)
    visited = set()
    while pending:
        current = pending.pop()
        if current not in visited:
            visited.add(current)
            shared = nodes[current]
            if isinstance(shared, (Limit, Sort)) or (isinstance(shared, Project) and shared.logical_window):
                return None
            pending.extend(plan_node_inputs(nodes[current]))

    safe_unwraps = set()
    if isinstance(row_bound, TableRowBounds) and row_bound.not_null_columns:
        safe_unwraps = {site for site, field in stored_unwraps(snapshot).items() if field in row_bound.not_null_columns}

    def total_projection(node):
        # A local limit changes how many rows evaluate these expressions.
        # A reviewed pure UDF can move with the selected row. Its arguments
        # must also be total, and the merge keys still need direct aliases.
        return (isinstance(node, Project) and node.ordered and not node.logical_window
                and all((not c.error_on_null and not c.require_total or (node.id, c.output) in safe_unwraps)
                        and c.require_at_most_one is None and _total_probe_expression(c.expression, native_udfs=True)
                        for c in node.columns))

    merged_sources = {}
    routes = {}
    locations = {n: stage.id for stage in graph.stages for n in stage.nodes}
    inputs = {stage.id: stage_input_slots(snapshot.plan, stage) for stage in graph.stages}
    # A serial gather with one producer task transports that task's sequence
    # unchanged. Client limits and result projections can occupy a separate
    # final stage after the global merge and SQL LIMIT/OFFSET.
    by_id = graph.stage_map()
    incoming_edges = {(e.consumer, e.consumer_input): e for e in graph.edges}
    outgoing_count = Counter(e.producer for e in graph.edges)
    terminal_stages = {graph.root_stage}
    stage = by_id[graph.root_stage]
    while (len(stage.inputs) == 1 and tasks[stage.id] == 1
           and all(isinstance(nodes[n], (Project, Limit)) for n in stage.nodes)):
        edge = incoming_edges[stage.id, 0]
        if (edge.kind != "union_all" or edge.parallel or tasks[edge.producer] != 1
                or outgoing_count[edge.producer] != 1):
            break
        terminal_stages.add(edge.producer)
        stage = by_id[edge.producer]
    for edge in graph.edges:
        parent, index, producer = inputs[edge.consumer][edge.consumer_input]
        if edge.kind == "broadcast":
            # With multiple consumers only a join may use the replicated side.
            if tasks[edge.consumer] != 1 and not isinstance(nodes[parent], (Join, MarkJoin)):
                return None
        elif edge.kind == "merge":
            source = nodes[producer]
            order = edge.order
            while total_projection(source) and locations[source.id] == edge.producer:
                aliases = {c.output: c.expression.column for c in source.columns if c.expression.kind == "column"}
                if any(k.column not in aliases for k in order):
                    return None
                order = tuple(replace(k, column=aliases[k.column]) for k in order)
                source = nodes[source.input]
            if not isinstance(source, Sort) or source.order != order or locations[source.id] != edge.producer:
                return None
            if (source.id, edge.consumer) in merged_sources:
                return None
            merged_sources[source.id, edge.consumer] = (nodes[parent], source.id != producer)
        elif edge.kind not in {"map", "hash_shuffle", "union_all"}:
            return None
        routes[parent, index] = edge

    shard_routes = column_shard_routes(snapshot, schemas) if schemas is not None else {}

    def real_inputs(node):
        # A NULL-padded tuple can occur on multiple tasks. Only a side
        # that contributes a real row on every output carries its route.
        if isinstance(node, MarkJoin):
            return (0,)
        if isinstance(node, Join):
            return tuple(i for i, payload in enumerate(shape(node.kind).payloads) if payload is Payload.PRESENT)
        return ()

    @cache
    def forwarded_hash(key, storage=None):
        """Recover the ordered hash vector of rows forwarded by a Map.

        A preceding shuffle can be reused by several probes. Walk only
        local or one-to-one edges. Broadcast, merge and union lose ownership.
        For a storage shuffle we need that particular scan and the keys
        that were hashed there, even if an intermediate Map renamed them.
        """
        node = nodes[key]
        if isinstance(node, Scan) and storage is not None:
            origin, keys = shard_routes[storage.id]
            return replace(storage, keys=keys) if locations[node.id] == origin else None
        if isinstance(node, (Project, Filter, Aggregate)):
            ports = (0,)
        else:
            ports = real_inputs(node)
        for index in ports:
            route = routes.get((key, index))
            if route is None or route.kind == "map":
                route = forwarded_hash(plan_node_inputs(node)[index], storage)
            elif storage is not None or route.hash_function == "ColumnShardHashV1":
                # Crossing a second shuffle loses the original layout.
                continue
            if not route or route.kind != "hash_shuffle":
                continue
            if isinstance(node, Project):
                copies = {c.expression.column: c.output for c in node.columns
                          if c.expression.kind == "column" and not c.error_on_null and not c.require_total
                          and c.require_at_most_one is None}
                if node.logical_window or not all(k in copies for k in route.keys):
                    continue
                route = replace(route, keys=tuple(copies[k] for k in route.keys))
            if isinstance(node, Aggregate) and (node.distinct_all or not set(route.keys).issubset(node.keys)):
                continue
            return route
        return None

    def hash_partition(edge, child, other):
        if edge is None or edge.kind == "hash_shuffle":
            return edge
        if edge.kind != "map":
            return None
        storage = other if other is not None and other.id in shard_routes else None
        return forwarded_hash(child.id, storage)

    def distributed_join(node):
        edges = [routes.get((node.id, i)) for i in (0, 1)]
        broadcast = [i for i, edge in enumerate(edges) if edge and edge.kind == "broadcast"]
        if len(broadcast) == 1:
            # Every pair appears on the task owning its nonbroadcast row.
            replicated = broadcast[0]
            if isinstance(node, MarkJoin):
                return replicated == 1
            kept = "left" if replicated == 1 else "right"
            return node.kind in {"inner", "cross", kept, kept + "_semi", kept + "_anti"}
        left = hash_partition(edges[0], nodes[node.left], edges[1])
        right = hash_partition(edges[1], nodes[node.right], edges[0])
        if schemas is None or left is None or right is None:
            return False
        if left.hash_function != right.hash_function or len(left.keys) != len(right.keys) or not left.keys:
            return False
        # Matching rows hash to one task when the complete routing vectors
        # consist of join equalities on the same hash representation.
        matches = {(k.left, k.right) for k in node.keys}
        for lkey, rkey in zip(left.keys, right.keys):
            ltype, rtype = schemas[node.left][lkey].type, schemas[node.right][rkey].type
            decimal_key = left.hash_function == "HashV2" and is_decimal_type(ltype)
            if ((lkey, rkey) not in matches or not (ltype in INTEGER_TYPES | STRING_TYPES or decimal_key)
                    or shuffle_key_type(left.hash_function, ltype) != shuffle_key_type(right.hash_function, rtype)):
                return False
        return True

    def rowwise_project(node):
        if not isinstance(node, Project) or node.logical_window:
            return False
        return not project_effects(node).has_windows

    def merged_sort(node, stage, expected_limit=None):
        match = merged_sources.get((node.id, stage))
        if match is None:
            return False
        consumer, projected_source = match
        if node.limit is None:
            return True
        # A local top K suffices for the global top K, including ties. Between
        # merge and the matching limit, only total row-wise maps are admitted.
        while (rowwise_project(consumer) and locations[consumer.id] == stage
               and (not projected_source or total_projection(consumer))):
            consumer = parents.get(consumer.id)
        return (isinstance(consumer, Limit) and consumer.count == node.limit
                and consumer.offset is None and not consumer.ensure_at_most_one
                and locations[consumer.id] == stage and tasks[stage] == 1
                and (expected_limit is None or consumer.id == expected_limit))

    def union_prefixes(top, union):
        # A global top K needs at most K rows from each UNION ALL arm.
        # Restricting a global tie order to each arm realizes any legal prefix.
        # Check the ordering columns through the arm's positional mapping.
        redundant = set()
        for arm in union.inputs:
            limit = nodes[arm.node]
            if not isinstance(limit, Limit) or limit.count != top.limit or limit.offset is not None or limit.ensure_at_most_one:
                continue
            stage = locations[limit.id]
            names = [arm.columns[union.output.index(k.column)] for k in top.order]
            branch = nodes[limit.input]
            while rowwise_project(branch) and locations[branch.id] == stage:
                aliases = {c.output: c.expression.column for c in branch.columns if c.expression.kind == "column"}
                names = [aliases.get(k) for k in names]
                branch = nodes[branch.input]
            order = tuple(replace(k, column=name) for k, name in zip(top.order, names))
            if (isinstance(branch, Sort) and branch.order == order and branch.limit == limit.count
                    and merged_sort(branch, stage, limit.id)):
                redundant.update((branch.id, limit.id))
        return redundant

    def identity_projection(node):
        outputs = tuple(Projection(name, Expr("column", column=name)) for name in schemas[node.input])
        return Project(node.id, node.input, outputs, True)

    def unordered_input(limit):
        # A local cap on a bag can choose any occurrences in that task.
        # Row-wise operators below it keep the same qualifying occurrences
        # on both sides. A Window or Sort could expose a specific prefix.
        source = nodes[limit.input]
        while True:
            if isinstance(source, Limit) and source.offset is None and not source.ensure_at_most_one:
                source = nodes[source.input]
            elif isinstance(source, Filter) and _total_probe_expression(source.predicate):
                source = nodes[source.input]
            elif total_projection(source):
                source = nodes[source.input]
            else:
                return (isinstance(source, (Scan, Aggregate, Join, MarkJoin))
                        or (isinstance(source, UnionAll) and not source.ordered))

    def unordered_local_limit(node, count):
        # To produce an unordered global Take(K) after Skip(S), each task
        # only needs K+S occurrences. Any permitted global subset can be
        # retained locally and filled to the cap with other occurrences.
        available = count.value
        while (outer := parents.get(node.id)) is not None:
            edge = routes.get((outer.id, 0))
            if edge is not None and (edge.kind != "union_all" or edge.parallel or tasks[edge.consumer] != 1):
                return False
            if isinstance(outer, Limit) and not outer.ensure_at_most_one:
                if locations[outer.id] == graph.root_stage:
                    return edge is not None and (outer.count.value == 0 or
                                                 available >= outer.count.value + (outer.offset.value if outer.offset else 0))
                if outer.offset is not None:
                    return False
                available = min(available, outer.count.value)
            elif not total_projection(outer) or edge is not None:
                return False
            node = outer
        return False

    def colocated_input(node, index, keys):
        """Rows equal on these fields must arrive at the same task."""
        if not keys:
            return False
        edge = routes.get((node.id, index))
        if edge is not None:
            if edge.kind == "hash_shuffle":
                return bool(edge.keys) and set(edge.keys).issubset(keys)
            if edge.kind != "map":
                return False
        child = nodes[plan_node_inputs(node)[index]]
        if isinstance(child, Scan):
            table = snapshot.table_map()[child.table]
            columns = table.column_map()
            fields = {c.source for c in child.columns if c.output in keys}
            return any(set(key.columns).issubset(fields) and all(
                columns[k].type in INTEGER_TYPES | STRING_TYPES and (not key.nulls_distinct or not columns[k].nullable)
                for k in key.columns) for key in table.unique_keys)
        if isinstance(child, Filter):
            return colocated_input(child, 0, keys)
        if isinstance(child, Project):
            return colocated_input(child, 0, {c.expression.column for c in child.columns
                                              if c.output in keys and c.expression.kind == "column"})
        if isinstance(child, Aggregate) and child.keys:
            fields = ({t.input for t in child.aggregates if t.output in keys} if child.distinct_all else keys)
            return colocated_input(child, 0, fields.intersection(child.keys))
        if schemas is not None:
            for side in real_inputs(child):
                source = plan_node_inputs(child)[side]
                if colocated_input(child, side, keys.intersection(schemas[source])):
                    return True
        return False

    terminal_sorts = {source for source, stage in merged_sources if stage in terminal_stages
                      and merged_sort(nodes[source], stage)}
    redundant = set()
    if schemas is not None:
        for top in snapshot.plan.nodes:
            if isinstance(top, Sort) and top.limit is not None and isinstance(union := nodes[top.input], UnionAll):
                if not union.ordered and merged_sort(top, graph.root_stage):
                    redundant.update(union_prefixes(top, union))
    result = []
    numbered = []
    counted = _counted_prefixes(nodes, schemas, uses, routes, locations, tasks, total_projection)
    skipped = _plan_descendants(nodes, group_cut[0]) if group_cut else set()
    for node in snapshot.plan.nodes:
        if node.id in skipped:
            if node.id == group_cut[0]:
                result.extend(group_cut[1])
            continue
        count = tasks[locations[node.id]]
        if node.id in counted:
            if isinstance(node, Scan):
                node = replace(node, pushed_limit=None)
            elif isinstance(node, Sort):
                node = replace(node, phase="undefined", limit=None)
            else:
                node = replace(node, phase="undefined")
        elif node.id in redundant:
            node = identity_projection(node)
        elif isinstance(node, Aggregate):
            if node.phase == "intermediate":
                consumer = parents.get(node.id)
                if not isinstance(consumer, Aggregate) or consumer.phase != "final":
                    return None
                continue
            if node.phase != "final":
                return None
            partial = nodes[node.input]
            if not isinstance(partial, Aggregate) or partial.phase != "intermediate":
                return None
            if count > 1 and not colocated_input(node, 0, set(node.keys)):
                return None
            node = _combined_group(partial, node)
            if node is None:
                return None
        elif isinstance(node, Scan):
            if node.pushed_limit is not None:
                effective = node.task_items_limit
                if effective is not None:
                    # Every shard reads a subset of this same bounded table.
                    table = snapshot.table_map()[node.table]
                    if row_bound is None or table_rows(row_bound, table) > effective.value:
                        if not unordered_local_limit(node, effective):
                            return None
                node = replace(node, pushed_limit=None)
        elif isinstance(node, EmptySource):
            if count != 1:
                return None
        elif isinstance(node, UnionAll):
            if node.ordered:
                return None
        elif isinstance(node, Project):
            effects = project_effects(node)
            numbers = [rank for rank in effects.ranks if rank.kind == "window_row_number"]
            if bool(effects.row_windows or numbers) != node.logical_window:
                return None
            if numbers:
                # All functions in this Window share one validated partition.
                numbered.append((node.input, numbers[0].partition_by))
            # ANSI rank and whole-partition aggregates see the full partition
            # after a gather or when every peer of its partition key is local.
            if count > 1 and any(not colocated_input(node, 0, set(w.partition_by or ()))
                                 for w in (*effects.ranks, *effects.partition_windows, *effects.row_windows)):
                return None
            if effects.ranks and node.id in hubs:
                node = replace(node, logical_window=True)
        elif isinstance(node, (Join, MarkJoin)):
            if count > 1 and not distributed_join(node):
                return None
        elif isinstance(node, Sort):
            if count > 1 or locations[node.id] not in terminal_stages:
                if node.id not in terminal_sorts:
                    return None
                node = replace(node, limit=None)
            node = replace(node, phase="undefined")
        elif isinstance(node, Limit):
            if node.ensure_at_most_one:
                return None
            if count != 1 or locations[node.id] not in terminal_stages:
                # Zero is order-insensitive but still removes every row.
                local_prefix = (node.offset is None and unordered_input(node)
                                and unordered_local_limit(node, node.count))
                if schemas is None or not ((node.count.value != 0 and node.id in inert_limits) or local_prefix):
                    return None
                node = identity_projection(node)
            else:
                outer = parents.get(node.id)
                # A global prefix can be discarded when the next slice only
                # reads rows inside it, including every skipped occurrence.
                if (schemas is not None and node.offset is None and isinstance(outer, Limit)
                        and not outer.ensure_at_most_one and locations[outer.id] == locations[node.id]
                        and node.count.value >= outer.count.value + (outer.offset.value if outer.offset else 0)):
                    node = identity_projection(node)
                else:
                    node = replace(node, phase="undefined")
        elif not isinstance(node, Filter):
            return None
        result.append(node)
    folded = replace(snapshot, plan=replace(snapshot.plan, nodes=tuple(result)), stage_graph=None)
    for source, partition in numbered:
        if schemas is None or row_bound is None:
            return None
        maximum = input_cardinality_bound(folded, source, row_bound, schemas, group_columns=partition)
        if maximum is None or maximum >= 1 << 64:
            return None
    return folded


def single_row_endpoint(before, after, row_bound):
    """Return the reduction and a checked logical counterpart for a row-local endpoint.

    Check placement, duplicate removal and pushed limits at the requested
    bound. A singleton alone cannot distinguish a bad shuffle or local cap.
    The caller still evaluates the original staged endpoint with SMT.
    """
    from .row_lifting import single_row_shape
    shape = single_row_shape(before.snapshot)
    if shape is None:
        return None
    folded = _logical_endpoint(after.snapshot, after.schemas, row_bound=row_bound)
    if folded is None:
        return None
    try:
        ValidatedPlan(folded)
    except SnapshotError:
        return None
    return (shape.method, folded) if single_row_shape(folded) == shape else None


def _subtree(snapshot, nodes, root, output):
    keep = _plan_descendants(nodes, root)
    return replace(snapshot, plan=replace(snapshot.plan, nodes=tuple(n for n in snapshot.plan.nodes if n.id in keep),
                                          root=root, output=tuple(output)))


def _window_join(snapshot, schemas, join, nodes, row_bound):
    # A null-safe inner join with one summary per complete partition produces
    # precisely one row per detail row. Check that the summary read the same
    # multiset of (partition, argument) tuples as those detail rows.
    if join.kind != "inner" or not join.keys or not all(k.equal_nulls for k in join.keys):
        return None
    if join.predicate != Expr("literal", result_type="Bool", nullable=False, value=True):
        return None
    group = nodes[join.right]
    if (not isinstance(group, Aggregate) or group.phase != "undefined" or group.distinct_all
            or len(group.aggregates) != 1 or len(join.keys) != len(group.keys)
            or {k.right for k in join.keys} != set(group.keys)):
        return None
    trait, = group.aggregates
    if (trait.function not in {"sum", "avg"} or trait.distinct or trait.unwrap or not trait.output_nullable
            or trait.output_type != WHOLE_PARTITION_DECIMAL_SUM_TYPE):
        return None
    if trait.function == "avg":
        if (trait.state is None or trait.state.kind != "decimal" or trait.state.sum_type != trait.output_type
                or trait.state.count_type != "Uint64"):
            return None
    elif trait.state is not None:
        return None
    left_keys = tuple(k.left for k in join.keys)
    right_keys = tuple(k.right for k in join.keys)
    detail = schemas[join.left]
    inputs = schemas[group.input]
    if any(detail[lhs].value_type != inputs[rhs].value_type for lhs, rhs in zip(left_keys, right_keys)):
        return None
    right = _subtree(snapshot, nodes, group.input, (*right_keys, trait.input))
    left = _subtree(snapshot, nodes, join.left, left_keys)
    if any(isinstance(n, (Limit, Sort)) for source in (left, right) for n in source.plan.nodes):
        return None
    # Candidate aliases may be pruned or renamed. Limit independent comparisons
    # on very wide schemas and use the ordinary verifier if the search is costly.
    values = [name for name, column in detail.items() if column.value_type == inputs[trait.input].value_type]
    if len(values) > 32:
        return None
    for value in values:
        left = replace(left, plan=replace(left.plan, output=(*left_keys, value)))
        if proven_observation(left, right, before_evaluation=True, row_bound=row_bound,
                              schemas=(schemas, schemas), preserve_scan_order=False) != "bag":
            continue
        window = Expr("window_" + trait.function, result_type=trait.output_type, nullable=True,
                      window_input=value, partition_by=left_keys)
        outputs = [Projection(name, Expr("column", column=name)) for name in detail]
        outputs.extend(Projection(rhs, Expr("column", column=lhs)) for lhs, rhs in zip(left_keys, right_keys))
        outputs.append(Projection(trait.output, window))
        return Project(join.id, join.left, tuple(outputs), False)
    return None


def _window_endpoint(snapshot, schemas, row_bound):
    nodes = snapshot.plan.node_map()
    for join in snapshot.plan.nodes:
        if isinstance(join, Join):
            projected = _window_join(snapshot, schemas, join, nodes, row_bound)
            if projected is not None:
                nodes[join.id] = projected
                keep = _plan_descendants(nodes, snapshot.plan.root)
                return replace(snapshot, plan=replace(snapshot.plan, nodes=tuple(
                    nodes[n.id] for n in snapshot.plan.nodes if n.id in keep)))
    return None


def _scalar_input(nodes, node, output, stop=None):
    """Trace output aliases through operators that preserve a singleton result."""
    while node.id != stop and isinstance(node, (Project, Sort, Limit)):
        if isinstance(node, Project):
            if node.logical_window or any(c.expression.kind != "column" or c.error_on_null or c.require_total
                                          or c.require_at_most_one is not None for c in node.columns):
                return None, ()
            aliases = {c.output: c.expression.column for c in node.columns}
            output = tuple(aliases[name] for name in output)
        elif isinstance(node, Limit):
            if node.ensure_at_most_one or node.offset is not None or not node.count.value:
                return None, ()
        elif node.limit is not None and not node.limit.value:
            return None, ()
        node = nodes[node.input]
    return node, output


def _counted_scalar(nodes, checked, value, schemas, *, allow_group_keys=False):
    """Recognize MIN(value) and a count that includes every input row, even NULL."""
    group = nodes[checked.input]
    if (not isinstance(group, Aggregate) or (group.keys and not allow_group_keys) or group.distinct_all or group.phase != "undefined"
            or len(group.aggregates) != 2 or any(t.unwrap or t.distinct or t.state for t in group.aggregates)):
        return None
    traits = {t.output: t for t in group.aggregates}
    count, sole = traits.get(value.require_at_most_one), traits.get(value.expression.column)
    if (count is None or count.function != "count" or count.output_type != "Uint64" or count.output_nullable
            or schemas[group.input][count.input].nullable
            or sole is None or sole.function != "min" or (not group.keys and not sole.output_nullable)
            or not is_exact_group_type(sole.output_type)):
        return None
    return group, sole


def bounded_scalar_guards(snapshot, guards, row_bound):
    """Can every named physical COUNT/MIN guard receive at most one lookup row?"""
    validated = ValidatedPlan(snapshot)
    folded = _logical_endpoint(snapshot, validated.schemas, row_bound=row_bound)
    if folded is None:
        return False
    schemas = ValidatedPlan(folded).schemas
    nodes = folded.plan.node_map()
    for project, column in guards:
        if nodes.get(project.id) != project:
            return False
        counted = _counted_scalar(nodes, project, column, schemas, allow_group_keys=True)
        if counted is None:
            return False
        group, _ = counted
        # The guard tests each group's COUNT independently.
        source = group.input
        # The folded lookup may filter, project and deduplicate its base rows.
        # Other aggregates can change filter values with task visitation order.
        for node_id in _plan_descendants(nodes, source):
            node = nodes[node_id]
            if is_key_only_group(node) or (isinstance(node, Aggregate) and node.distinct_all):
                continue
            if not isinstance(node, (EmptySource, Scan, Filter, Project)):
                return False
        maximum = input_cardinality_bound(folded, source, row_bound, schemas, group_columns=group.keys)
        if maximum is None or maximum > 1:
            return False
    analyze_validated(validated)
    return True


def _closed_lookup(snapshot, nodes, root, column=None, *, allow_branches=False):
    """Extract a deterministic, total lookup. Omit the column for a row-count comparison."""
    ids = _plan_descendants(nodes, root)
    if any(ids.intersection(s.consumers) for s in snapshot.plan.subplans):
        return None
    for key in ids:
        node = nodes[key]
        if isinstance(node, Project):
            if node.logical_window or any(c.require_total or c.error_on_null or c.require_at_most_one is not None
                                          for c in node.columns):
                return None
        elif isinstance(node, Aggregate):
            if not (node.distinct_all or node.keys and not node.aggregates):
                return None
        elif isinstance(node, Scan):
            if node.pushed_limit is not None:
                return None
        elif allow_branches and isinstance(node, Join):
            if node.kind not in {"inner", "cross"}:
                return None
        elif allow_branches and isinstance(node, UnionAll):
            continue
        elif not isinstance(node, (EmptySource, Filter)):
            return None
    output = () if column is None else (column,)
    fragment = _subtree(replace(snapshot, plan=replace(snapshot.plan, subplans=())), nodes, root, output)
    for expr in snapshot_expressions(fragment):
        if expr.kind in {"add", "sub", "mul"} and expr.result_type in INTEGER_TYPES:
            continue
        if expr.kind not in {"column", "literal", "null", "bound", "parameter", "if", "if_present", "exists",
                             "and", "or", "not", "eq", "lt", "lte", "gt", "gte", "in"}:
            return None
    return fragment


def guarded_logical_bags(before, after, row_bound, checked=frozenset(), *, allow_branches=False):
    """Use statically bounded lookups or count exclusions retained by the row evaluator."""
    lookups = []
    removable = set()
    for side, validated in (("before", before), ("after", after)):
        snapshot = validated.snapshot
        if snapshot.stage_graph is not None:
            return False
        nodes = snapshot.plan.node_map()
        for n in snapshot.plan.nodes:
            if not isinstance(n, Project):
                continue
            for c in n.columns:
                if c.require_at_most_one is None:
                    continue
                site = side, n.id, c.output
                if (side, n.id) in checked:
                    removable.add(site)
                counted = _counted_scalar(nodes, n, c, validated.schemas)
                if counted is None:
                    continue
                group, sole = counted
                lookup = _closed_lookup(snapshot, nodes, group.input, sole.input, allow_branches=allow_branches)
                if lookup is None:
                    continue
                maximum = input_cardinality_bound(lookup, group.input, row_bound, validated.schemas)
                # A closed lookup with at most one row can never fail its
                # count check, even if the consumer never demands the scalar.
                # This says nothing about other checks in the same project.
                if maximum is not None and maximum <= 1:
                    removable.add(site)
                if site in removable and maximum is not None and maximum < 1 << 64:
                    lookups.append((lookup, sole.output_type, validated.schemas))

    if not removable:
        return False

    def normalize(side, validated):
        snapshot = validated.snapshot
        original = snapshot.plan.node_map()
        nodes = dict(original)
        for node in snapshot.plan.nodes:
            if isinstance(node, Project):
                columns = tuple(replace(c, require_at_most_one=None) if (side, node.id, c.output) in removable else c
                                for c in node.columns)
                nodes[node.id] = replace(node, columns=columns)
        descriptors = []
        for sub in snapshot.plan.subplans:
            if isinstance(sub, ScalarSubplan) and not sub.dependencies:
                # The independent COUNT covers NULL rows and the entire
                # closed lookup. Its global group exists even on empty input.
                # On this domain MIN is NULL or the scalar's only value.
                value = sub.output.column
                source = _closed_lookup(snapshot, original, sub.root, value, allow_branches=allow_branches)
                if source is not None and any(
                    sub.output.type == kind and proven_observation(
                        source, target, before_evaluation=True, row_bound=row_bound,
                        schemas=(validated.schemas, schemas), preserve_scan_order=False) == "bag"
                    for target, kind, schemas in lookups
                ):
                    name = "$lookup_min." + sub.binding
                    if name in nodes:
                        return None
                    trait = AggregateTrait(value, "min", value, sub.output.type, True, False, False)
                    nodes[name] = Aggregate(name, sub.root, (), (trait,), "undefined", False)
                    sub = replace(sub, root=name, output=replace(sub.output, nullable=True))
            descriptors.append(sub)
        return ValidatedPlan(replace(snapshot, plan=replace(snapshot.plan, nodes=tuple(nodes.values()),
                                                            subplans=tuple(descriptors))))

    try:
        lhs, rhs = normalize("before", before), normalize("after", after)
    except SnapshotError:
        return False
    if lhs is None or rhs is None:
        return False
    # Inlining can move one use of a shared table in front of other
    # occurrences of that table. The bag proof can re-pair them, but
    # still checks every normalized lookup and the complete consumer.
    if proven_observation(lhs.snapshot, rhs.snapshot, before_evaluation=True, row_bound=row_bound,
                          schemas=(lhs.schemas, rhs.schemas), preserve_scan_order=False) is not None:
        return True
    from .global_scalar import matching_scalar_visits
    from .subquery_congruence import correlated_bag_observation
    if rhs.snapshot.plan.subplans and not lhs.snapshot.plan.subplans:
        lhs, rhs = rhs, lhs
    return (matching_scalar_visits(lhs, rhs, row_bound)
            or correlated_bag_observation(lhs, rhs, row_bound) is not None)


def prove_scalar_lookup_bound(before, after, row_bound):
    """Return the Initial scalar lookups required to have at most one row, or None if unproved."""
    if proves_endpoint(before, after, row_bound):
        return []
    left, right = before.snapshot, after.snapshot
    candidate = _logical_endpoint(right, after.schemas, row_bound=row_bound)
    if candidate is None:
        return None
    inputs = []
    original = left.plan.node_map()
    for sub in left.plan.subplans:
        if isinstance(sub, ScalarSubplan) and not sub.dependencies:
            lookup = _closed_lookup(left, original, sub.root, sub.output.column)
            if lookup is not None:
                inputs.append((sub, lookup))
    if not inputs:
        return None

    nodes = candidate.plan.node_map()
    physical = right.plan.node_map()
    schemas = ValidatedPlan(candidate).schemas
    matches = {}
    for node in nodes.values():
        if not isinstance(node, Project) or physical.get(node.id) != node:
            continue
        for column in node.columns:
            if column.require_at_most_one is None:
                continue
            counted = _counted_scalar(nodes, node, column, schemas)
            if counted is None:
                continue
            group, sole = counted
            target = _closed_lookup(candidate, nodes, group.input, sole.input)
            if target is None:
                continue
            for sub, lookup in inputs:
                if sole.output_type == sub.output.type and proven_observation(
                    lookup, target, before_evaluation=True, row_bound=row_bound,
                    schemas=(before.schemas, schemas), preserve_scan_order=False,
                ) == "bag":
                    matches[node.id, column.output] = sub
                    break
    if not matches:
        return None

    # On a zero-or-one bag, MIN yields exactly the scalar value (including
    # NULL for no rows) and COUNT cannot fail the matched physical Ensure.
    # Leave unrelated lookups and guards intact for the full endpoint proof.
    aggregates = []
    descriptors = []
    premises = []
    for sub in left.plan.subplans:
        if sub in matches.values():
            premises.append({"binding": sub.binding, "root": sub.root, "column": sub.output.column})
            name = "$lookup_min." + sub.binding
            if name in original:
                return None
            value = sub.output.column
            trait = AggregateTrait(value, "min", value, sub.output.type, True, False, False)
            aggregates.append(Aggregate(name, sub.root, (), (trait,), "undefined", False))
            sub = replace(sub, root=name, output=replace(sub.output, nullable=True))
        descriptors.append(sub)
    checked = tuple(replace(n, columns=tuple(
        replace(c, require_at_most_one=None) if (n.id, c.output) in matches else c for c in n.columns
    )) if isinstance(n, Project) else n for n in right.plan.nodes)
    try:
        lhs = ValidatedPlan(replace(left, plan=replace(left.plan, nodes=left.plan.nodes + tuple(aggregates),
                                                       subplans=tuple(descriptors))))
        rhs = ValidatedPlan(replace(right, plan=replace(right.plan, nodes=checked)))
    except SnapshotError:
        return None
    if not proves_endpoint(lhs, rhs, row_bound):
        return None
    analyze_validated(before)
    analyze_validated(after)
    return premises


def _returned_binding(left):
    if len(left.plan.subplans) != 1 or len(left.plan.output) != 1:
        return None
    sub, = left.plan.subplans
    if not isinstance(sub, ScalarSubplan) or sub.dependencies or len(sub.consumers) != 1:
        return None
    # A scalar returned by SELECT without FROM is always demanded. Requiring
    # EmptySource here matters: an empty outer table can mask the logical error.
    initial = left.plan.node_map()
    consumer, names = _scalar_input(initial, initial[left.plan.root], left.plan.output, sub.consumers[0])
    if (not isinstance(consumer, Project) or consumer.id != sub.consumers[0] or consumer.logical_window
            or not isinstance(initial[consumer.input], EmptySource)
            or any(c.expression.kind != "column" or c.error_on_null or c.require_total
                   or c.require_at_most_one is not None for c in consumer.columns)
            or not any(c.output == names[0] and c.expression.column == sub.binding for c in consumer.columns)):
        return None
    return sub


def returned_scalar_table(snapshot):
    """A successful, always-demanded scalar over a whole base table has at most one row."""
    sub = _returned_binding(snapshot)
    if sub is None:
        return None
    nodes = snapshot.plan.node_map()
    node = nodes[sub.root]
    while isinstance(node, Project) and not node.logical_window and all(
            c.expression.kind == "column" and not c.error_on_null and not c.require_total
            and c.require_at_most_one is None for c in node.columns):
        node = nodes[node.input]
    if (isinstance(node, Scan) and node.predicate is None and node.pushed_limit is None
            and snapshot.table_map()[node.table].derived_from is None):
        return node.table
    return None


def _returned_scalar(before, candidate, schemas, row_bound):
    """Compare the full bag whose cardinality and sole value the client observes."""
    left = before.snapshot
    sub = _returned_binding(left)
    if sub is None or len(candidate.plan.output) != 1:
        return False
    initial = left.plan.node_map()
    nodes = candidate.plan.node_map()
    guards = [(n, c) for n in nodes.values() if isinstance(n, Project)
              for c in n.columns if c.require_at_most_one is not None]
    if len(guards) != 1:
        return False
    checked, value = guards[0]
    node, names = _scalar_input(nodes, nodes[candidate.plan.root], candidate.plan.output, checked.id)
    if (isinstance(node, Join) and node.kind == "cross" and not node.keys
            and node.predicate == Expr("literal", result_type="Bool", nullable=False, value=True)):
        sides = (nodes[node.left], nodes[node.right])
        for side, unit in (sides, sides[::-1]):
            if isinstance(unit, EmptySource):
                node, names = _scalar_input(nodes, side, names, checked.id)
                break
    if (node != checked or names != (value.output,) or checked.logical_window or
            any(c.expression.kind != "column" or c.error_on_null or c.require_total for c in checked.columns)):
        return False
    counted = _counted_scalar(nodes, checked, value, schemas)
    if counted is None:
        return False
    group, sole = counted
    if sole.output_type != sub.output.type:
        return False

    # COUNT of a required value counts NULL scalar rows too. Below Uint64
    # wraparound it distinguishes 0/1/many. MIN returns NULL on zero rows and
    # the sole value on one row. On many rows the projected Ensure must fail.
    lhs = _subtree(replace(left, plan=replace(left.plan, subplans=())), initial, sub.root, (sub.output.column,))
    rhs = _subtree(candidate, nodes, group.input, (sole.input,))
    maximum = input_cardinality_bound(rhs, group.input, row_bound, schemas)
    return (maximum is not None and maximum < 1 << 64 and
            proven_observation(lhs, rhs, before_evaluation=True, row_bound=row_bound,
                               schemas=(before.schemas, schemas), preserve_scan_order=False) is not None)


def _through_projects(nodes, node):
    while isinstance(node, Project):
        node = nodes[node.input]
    return node


def _has_only_blocking_limits(snapshot, *, filter_offset=None):
    # A positive TopSort reads its input to completion. A streaming Take, or
    # a zero Take even after a sort, can avoid opening an input altogether.
    nodes = snapshot.plan.node_map()
    single = nodes.keys()
    if snapshot.stage_graph is not None:
        tasks = stage_task_counts(snapshot)
        single = {n for s in snapshot.stage_graph.stages if tasks[s.id] == 1 for n in s.nodes}
    for node in snapshot.plan.nodes:
        if isinstance(node, Limit):
            source = nodes[node.input]
            chain = [node.id]
            while isinstance(source, Project):
                chain.append(source.id)
                source = nodes[source.input]
            # A positive client Take over a positive single-stream Take
            # still requests the first row from the underlying blocking sort.
            serial_limit = isinstance(source, Limit) and source.id in single and all(n in single for n in chain)
            if not (isinstance(source, Sort) or serial_limit):
                return False
            # Only the logical filter proof can name a Skip/Take which
            # must open a full sort or a TopSort covering that offset.
            if node.offset is not None:
                from .logical_scalar import bounded_page
                if node.id != filter_offset or not isinstance(source, Sort) or not bounded_page(node, source.limit):
                    return False
            count = node.count
        elif isinstance(node, Sort) and node.limit is not None:
            count = node.limit
        else:
            continue
        if count.kind != "literal" or type(count.value) is not int or count.value <= 0:
            return False
    return True


def _lookup_survives_probe(lookup, probe, conditions, schemas, row_bound):
    """Prove that a nonempty scalar input implies an eligible row of the probe scan."""
    nodes = lookup.plan.node_map()
    base = nodes[lookup.plan.root]
    while isinstance(base, (Project, Filter)):
        base = nodes[base.input]
    if not isinstance(base, Scan) or base.table != probe.table or probe.pushed_limit is not None:
        return False
    predicates = ([probe.predicate] if probe.predicate is not None else []) + list(conditions)
    if not predicates:
        return True
    bindings = {c.source: c.output for c in (*base.columns, *base.predicate_columns)}
    aliases = {c.output: bindings[c.source] for c in (*probe.columns, *probe.predicate_columns) if c.source in bindings}

    def rename(expr):
        if expr.kind == "column":
            return replace(expr, column=aliases[expr.column])
        return replace(expr, args=tuple(rename(a) for a in expr.args))

    try:
        terms = tuple(rename(p) for p in predicates)
    except KeyError:
        return False
    if base.predicate is not None:
        terms += (base.predicate,)
    narrowed = replace(base, predicate=terms[0] if len(terms) == 1 else Expr("and", terms))
    restricted = replace(lookup, plan=replace(lookup.plan, nodes=tuple(
        narrowed if n.id == base.id else n for n in lookup.plan.nodes)))
    if _closed_lookup(restricted, restricted.plan.node_map(), restricted.plan.root, restricted.plan.output[0]) is None:
        return False
    try:
        restricted_schemas = ValidatedPlan(restricted).schemas
    except SnapshotError:
        return False
    # The same lookup bag survives the probe predicate, so one of those
    # actual base rows must demand the scalar if the lookup has many rows.
    return proven_observation(lookup, restricted, before_evaluation=True, row_bound=row_bound,
                              schemas=(schemas, restricted_schemas), preserve_scan_order=False) == "bag"


def _membership_filters(plan, nodes, members):
    """Roots of closed IN sets whose bindings are required by the main filter."""
    main = _plan_descendants(nodes, plan.root)
    return {_through_projects(nodes, nodes[m.root]).id for m in members
            if all(c in main and isinstance(nodes[c], Filter) and
                   Expr("column", column=m.binding) in _conjuncts(nodes[c].predicate) for c in m.consumers)}


def _membership_scalar_inputs(before, row_bound):
    """Record each demanded scalar input and replace the call by MIN on successful executions."""
    left = before.snapshot
    nodes = left.plan.node_map()
    scalars = [s for s in left.plan.subplans if isinstance(s, ScalarSubplan)]
    members = [s for s in left.plan.subplans if isinstance(s, InSubplan)]
    if not members or any(m.dependencies for m in members) or not scalars or len(scalars) > 16 or len(scalars) + len(members) != len(left.plan.subplans):
        return None

    # A conditional expression or an empty filtered probe can suppress a
    # cardinality failure. A contributing lookup row must pass every other
    # conjunct before its comparison with the scalar is needed.
    filters = _membership_filters(left.plan, nodes, members)
    bound_at = {c for s in left.plan.subplans for c in s.consumers}
    pending = []
    left_nodes = list(left.plan.nodes)
    descriptors = list(members)
    for sub in scalars:
        if sub.dependencies or len(sub.consumers) != 1 or sub.consumers[0] not in filters:
            return None
        consumer = nodes[sub.consumers[0]]
        if not isinstance(consumer, Filter):
            return None
        probe = nodes[consumer.input]
        if not isinstance(probe, Scan):
            return None
        terms = _conjuncts(consumer.predicate)
        comparisons = [t for t in terms if t.kind == "eq" and not t.null_safe and len(t.args) == 2
                       and all(a.kind == "column" for a in t.args) and Expr("column", column=sub.binding) in t.args
                       and any(a.column in before.schemas[probe.id] for a in t.args)]
        if len(comparisons) != 1 or not bound_at.isdisjoint(_plan_descendants(nodes, sub.root)):
            return None
        # More than one scalar row implies this table is nonempty. The IN
        # producer therefore invokes the scalar and propagates its failure
        # even when the main lookup has no rows. On success MIN has the same
        # value for both the empty relation and the singleton (including NULL).
        inner = _subtree(replace(left, plan=replace(left.plan, subplans=())), nodes, sub.root, (sub.output.column,))
        if not _lookup_survives_probe(inner, probe, [t for t in terms if t != comparisons[0]], before.schemas, row_bound):
            return None
        pending.append((probe.table, inner))
        name = "$scalar_min." + sub.binding
        if name in nodes:
            return None
        value = sub.output.column
        minimum = AggregateTrait(value, "min", value, sub.output.type, True, False, False)
        left_nodes.append(Aggregate(name, sub.root, (), (minimum,), "undefined", False))
        descriptors.append(replace(sub, root=name, output=replace(sub.output, nullable=True)))

    return replace(left, plan=replace(left.plan, nodes=tuple(left_nodes), subplans=tuple(descriptors))), pending


def _guard_probe(checked, value, nodes, schemas, parent, sets):
    """Follow a checked field through copies to an equality building the membership set."""
    names = {value.output}
    source = checked
    join = parent(source)
    while isinstance(join, Project):
        if join.logical_window or any(c.expression.kind != "column" or c.error_on_null
                                      or c.require_total or c.require_at_most_one is not None for c in join.columns):
            return None
        names = {c.output for c in join.columns if c.expression.column in names}
        source, join = join, parent(join)
    if not isinstance(join, Join) or join.predicate != Expr("literal", result_type="Bool", nullable=False, value=True):
        return None
    on_left = join.left == source.id
    probe = nodes[join.right if on_left else join.left]
    if not isinstance(probe, Scan) or names.intersection(schemas[probe.id]):
        return None
    if join.kind == "inner" and len(join.keys) == 1 and join.id in sets:
        key, = join.keys
        if key.sql_equality and (key.left if on_left else key.right) in names:
            return probe
    if join.kind == "cross" and not join.keys:
        # Prior to join extraction this is a scalar cross product and a
        # direct equality. An earlier conjunct could suppress the lookup.
        use = parent(join)
        if isinstance(use, Filter) and use.id in sets:
            term = use.predicate
            if (term.kind == "eq" and not term.null_safe and len(term.args) == 2
                    and all(a.kind == "column" for a in term.args)
                    and any(a.column in names for a in term.args)
                    and any(a.column in schemas[probe.id] for a in term.args)):
                return probe
    return None


def _checked_membership_inputs(validated, guards, row_bound):
    """Prove that a multirow lookup forces the use of its checked join key."""
    snapshot = validated.snapshot
    plan = snapshot.plan
    if len(guards) > 16 or any(not isinstance(s, InSubplan) or s.dependencies for s in plan.subplans):
        return None
    nodes = plan.node_map()
    sets = _membership_filters(plan, nodes, plan.subplans)
    main = _plan_descendants(nodes, plan.root)
    for node in plan.nodes:
        if (node.id in main and isinstance(node, Join) and node.kind == "left_semi" and node.keys
                and node.predicate == Expr("literal", result_type="Bool", nullable=False, value=True)):
            sets.add(_through_projects(nodes, nodes[node.right]).id)
    if not sets:
        return None
    uses = Counter(child for n in plan.nodes for child in plan_node_inputs(n))
    parents = {child: n for n in plan.nodes for child in plan_node_inputs(n)}
    bindings = {c for s in plan.subplans for c in s.consumers}

    def parent(node):
        return parents[node.id] if uses[node.id] == 1 else None

    pending = []
    updated = dict(nodes)
    bare = replace(snapshot, plan=replace(plan, subplans=()))
    for checked, value in guards:
        counted = _counted_scalar(nodes, checked, value, validated.schemas)
        probe = _guard_probe(checked, value, nodes, validated.schemas, parent, sets)
        if counted is None or probe is None:
            return None
        group, sole = counted
        if not _closed_probe_input(group.input, nodes, bindings):
            return None
        inner = _subtree(bare, nodes, group.input, (sole.input,))
        maximum = input_cardinality_bound(inner, group.input, row_bound, validated.schemas)
        if (maximum is None or maximum >= 1 << 64
                or not _lookup_survives_probe(inner, probe, (), validated.schemas, row_bound)):
            return None
        pending.append((probe.table, inner))
        updated[checked.id] = replace(checked, columns=tuple(
            replace(c, require_at_most_one=None) if c == value else c for c in updated[checked.id].columns))
    return replace(snapshot, plan=replace(plan, nodes=tuple(updated.values()))), pending


def logical_membership_observation(before, after, row_bound, originals):
    """Match scalar failure domains, then prove all successful logical outcomes."""
    sides = before, after
    guards = [[(n, c) for n in side.snapshot.plan.nodes if isinstance(n, Project)
               for c in n.columns if c.require_at_most_one is not None] for side in sides]
    if not any(guards) or any(s.stage_graph is not None or not _has_only_blocking_limits(s) for s in originals):
        return None
    results = []
    for side, checks in zip(sides, guards):
        extracted = (_checked_membership_inputs(side, checks, row_bound) if checks
                     else _membership_scalar_inputs(side, row_bound))
        if extracted is None:
            return None
        if not checks and any(not _closed_probe_input(source.plan.root, source.plan.node_map(), {})
                              for _, source in extracted[1]):
            return None
        results.append(extracted)
    (left, pending), (right, targets) = results
    if len(pending) != len(targets):
        return None
    for table, target in targets:
        match = next((i for i, (name, source) in enumerate(pending) if name == table and
                      proven_observation(source, target, before_evaluation=True, row_bound=row_bound,
                                         schemas=(before.schemas, after.schemas), preserve_scan_order=False) == "bag"), None)
        if match is None:
            return None
        pending.pop(match)
    try:
        schemas = ValidatedPlan(left).schemas, ValidatedPlan(right).schemas
    except SnapshotError:
        return None
    return proven_observation(left, right, before_evaluation=True, row_bound=row_bound, schemas=schemas)


def _membership_scalars(before, after, candidate, schemas, row_bound):
    """Compare errors of a scalar evaluated while building a closed IN relation."""
    if not _has_only_blocking_limits(before.snapshot) or not _has_only_blocking_limits(after.snapshot):
        return False
    extracted = _membership_scalar_inputs(before, row_bound)
    if extracted is None:
        return False
    lhs, pending = extracted
    right = candidate.plan.node_map()
    guards = [(n, c) for n in right.values() if isinstance(n, Project)
              for c in n.columns if c.require_at_most_one is not None]
    if len(guards) != len(pending):
        return False
    physical = after.snapshot.stage_graph
    outputs = {stage.outputs[0].node for stage in physical.stages if len(stage.outputs) == 1}
    physical_nodes = after.snapshot.plan.node_map()
    uses = Counter(child for n in right.values() for child in plan_node_inputs(n))
    parents = {child: n for n in right.values() for child in plan_node_inputs(n)}
    for checked, value in guards:
        counted = _counted_scalar(right, checked, value, schemas)
        parent = parents.get(checked.id)
        if (counted is None or value.expression.kind != "column" or checked.id not in outputs
                or physical_nodes.get(checked.id) != checked or uses[checked.id] != 1
                or not isinstance(parent, Join) or physical_nodes.get(parent.id) != parent
                or parent.kind != "inner" or len(parent.keys) != 1
                or not parent.keys[0].sql_equality or parent.predicate != Expr("literal", result_type="Bool", nullable=False, value=True)):
            return False
        key, = parent.keys
        other, field = (parent.right, key.left) if parent.left == checked.id else (parent.left, key.right)
        probe = right[other]
        if field != value.output or not isinstance(probe, Scan) or probe.pushed_limit is not None:
            return False
        group, sole = counted
        inner = _subtree(candidate, right, group.input, (sole.input,))
        maximum = input_cardinality_bound(inner, group.input, row_bound, schemas)
        if (maximum is None or maximum >= 1 << 64
                or probe.predicate is not None and not _lookup_survives_probe(inner, probe, (), schemas, row_bound)):
            return False
        match = next((i for i, (table, source) in enumerate(pending) if table == probe.table and
                      proven_observation(source, inner, before_evaluation=True, row_bound=row_bound,
                                         schemas=(before.schemas, schemas), preserve_scan_order=False) == "bag"), None)
        if match is None:
            return False
        pending.pop(match)
        right[checked.id] = replace(checked, columns=tuple(
            replace(c, require_at_most_one=None) if c == value else c for c in checked.columns))

    # The failure domains match. Prove the complete successful result using
    # the usual relational and numeric checks, with each scalar totalized.
    rhs = replace(candidate, plan=replace(candidate.plan, nodes=tuple(right.values())))
    try:
        valid = ValidatedPlan(lhs)
    except SnapshotError:
        return False
    return proven_observation(lhs, rhs, before_evaluation=True, row_bound=row_bound,
                              schemas=(valid.schemas, schemas), preserve_scan_order=False) is not None


def scalar_guards_match_demanded_errors(before, after, guards, row_bound):
    """A failing Final guard also prevents Initial success on the same input."""
    candidate = _logical_endpoint(after.snapshot, after.schemas, row_bound=row_bound)
    if candidate is None:
        return False
    nodes = candidate.plan.node_map()
    if any(nodes.get(project.id) != project for project, _ in guards):
        return False
    schemas = ValidatedPlan(candidate).schemas
    # These two proofs require every guard to count the same bag as a scalar
    # that Initial must evaluate. Generic endpoint equality alone cannot
    # exclude a reachable guard whose producer the physical plan might skip.
    if not (_returned_scalar(before, candidate, schemas, row_bound)
            or _membership_scalars(before, after, candidate, schemas, row_bound)):
        return False
    analyze_validated(before)
    analyze_validated(after)
    return True


def _scalar_factors(plan, schemas):
    nodes = plan.node_map()
    result = {}
    seen = set()
    pending = [(nodes[plan.root], tuple(enumerate(plan.output)))]
    while pending:
        root, columns = pending.pop()
        if not columns:
            return {}
        positions, names = zip(*columns)
        node, names = _scalar_input(nodes, root, names)
        if node is None or node.id in seen:
            return {}
        seen.add(node.id)
        if isinstance(node, Aggregate) and not node.keys and not node.distinct_all:
            result[positions] = node, names
        elif (isinstance(node, Join) and node.kind == "cross" and not node.keys
              and node.predicate == Expr("literal", result_type="Bool", nullable=False, value=True)):
            for child in (node.left, node.right):
                pending.append((nodes[child], [(i, n) for i, n in zip(positions, names) if n in schemas[child]]))
        else:
            return {}
    return result


def _prove_gathered_arm(initial, gathered, row_bound, **conditions):
    """Prove one arm, including group presence, after validating its actual routing."""
    try:
        candidate = _logical_endpoint(gathered, ValidatedPlan(gathered).schemas, row_bound=row_bound)
        if candidate is None:
            return False
        plan = candidate.plan
        nodes = plan.node_map()
        group = nodes[plan.root]
        # An arm can deduplicate (keys, argument) before reducing. Fold only
        # the private input of this aggregate. Validation rejects dangling
        # consumers, and the bag proof below rechecks rounding and overflow.
        folded = fold_argument_deduplication(group, nodes, recheck_average=True)
        if folded is not group:
            kept = tuple(folded if n.id == group.id else n for n in plan.nodes if n.id != group.input)
            candidate = replace(candidate, plan=replace(plan, nodes=kept))
        schemas = (ValidatedPlan(initial).schemas, ValidatedPlan(candidate).schemas)
        if len(initial.plan.output) != len(plan.output) or any(
                schemas[0][initial.plan.root][a].value_type != schemas[1][plan.root][b].value_type
                for a, b in zip(initial.plan.output, plan.output)):
            return False
        return proven_observation(initial, candidate, before_evaluation=True, row_bound=row_bound,
                                  preserve_scan_order=False, schemas=schemas, **conditions) == "bag"
    except SnapshotError:
        return False


def _split_scalar_group(left, right, left_factor, right_factor, row_bound, **conditions):
    """Compare the lanes of a single-row aggregate split across UNION ALL arms."""
    graph = right.stage_graph
    initial, left_output = left_factor
    final, right_output = right_factor
    if initial.phase != "undefined" or final.phase != "final":
        return False
    nodes = right.plan.node_map()
    union = nodes[final.input]
    if not isinstance(union, UnionAll) or union.ordered:
        return False
    aliases = dict(zip(right_output, left_output))
    initial_traits = {t.output: t for t in initial.aggregates}
    if (len(right_output) != len(left_output) or any(aliases[rhs] != lhs for lhs, rhs in zip(left_output, right_output))
            or set(aliases) != {t.output for t in final.aggregates} or set(aliases.values()) != set(initial_traits)
            or len(aliases) != len(initial_traits)):
        return False
    # Each partial has one consumer. All routes after the cuts gather or
    # transport each partial exactly once to a serial final aggregate.
    uses = Counter(child for n in nodes.values() for child in plan_node_inputs(n))
    if any(n != 1 for n in uses.values()) or any(len(s.outputs) != 1 for s in graph.stages):
        return False
    locations = {n: stage for stage in graph.stages for n in stage.nodes}
    sink = locations[final.id]
    tasks = stage_task_counts(right)
    left_nodes = left.plan.node_map()
    left_keep = set(_plan_descendants(left_nodes, initial.id))
    for sub in left.plan.subplans:
        left_keep.update(_plan_descendants(left_nodes, sub.root))
    if any(set(sub.consumers) - left_keep for sub in left.plan.subplans):
        return False
    proved = set()
    producer_stages = set()
    for arm in union.inputs:
        project = nodes[arm.node]
        if not isinstance(project, Project) or project.logical_window:
            return False
        partial = nodes[project.input]
        if not isinstance(partial, Aggregate) or partial.phase != "intermediate" or partial.keys or partial.distinct_all:
            return False
        values = {c.output: padded_column(c.expression) for c in project.columns}
        if (any(v is None for v in values.values()) or any(c.error_on_null or c.require_total or c.require_at_most_one is not None
                                                           for c in project.columns)):
            return False
        columns = dict(zip(union.output, arm.columns))
        partials = {t.output: t for t in partial.aggregates}
        ends, starts = [], []
        for end in final.aggregates:
            expr = values[columns[end.input]]
            if expr.kind == "null":
                continue
            start = partials.get(expr.column)
            if (start is None or end.output in proved or end.distinct or start.distinct or start.unwrap
                    or end.output_type != start.output_type):
                return False
            if start.function == "avg":
                # Absent states contribute neither a sum nor a count.
                if (end.function != "avg" or not start.state or start.state.kind not in {"decimal", "integral_double_v1"}
                        or end.state != start.state):
                    return False
            elif (start.function not in {"count", "sum", "min", "max"} or start.state or end.state
                  or end.function != ("sum" if start.function == "count" else start.function)):
                return False
            if start.function == "count":
                # SUM of padded partial counts, with zero restored on empty input.
                if not end.unwrap or end.output_type != "Uint64" or start.output_nullable:
                    return False
            elif end.unwrap or not end.output_nullable:
                return False
            # Empty tasks produce no intermediate row. The global aggregate
            # retains its empty-input NULL for MIN, MAX, SUM and AVG.
            proved.add(end.output)
            ends.append(replace(end, input=start.output, unwrap=False, output_nullable=start.function != "count"))
            starts.append(initial_traits[aliases[end.output]])
        if not ends or {t.input for t in ends} != set(partials):
            return False

        keep = _plan_descendants(nodes, partial.id)
        active = {locations[n].id for n in keep}
        stages = tuple(s for s in graph.stages if s.id in active)
        producer = locations[partial.id]
        if (any(set(s.nodes) - keep for s in stages) or producer.outputs[0].node != partial.id
                or producer_stages & active or sink.id in active):
            return False
        producer_stages.update(active)
        # Reuse the ordinary routed aggregate proof on this branch with a
        # direct gather. NULL padding cannot contribute to its SUM lanes.
        merged = replace(final, input=partial.id, aggregates=tuple(ends))
        end_stage = Stage(sink.id, (merged.id,), (partial.id,), (StageOutput(0, merged.id),), None)
        edges = tuple(e for e in graph.edges if e.consumer in active)
        edge_id = next((e.id for e in graph.edges if e.producer == producer.id and e.consumer not in active), None)
        if edge_id is None:
            return False
        gather = StageEdge(edge_id, producer.id, sink.id, 0, 0, 0, "union_all", parallel=False)
        arm_plan = replace(right.plan, nodes=tuple(n for n in right.plan.nodes if n.id in keep) + (merged,),
                           root=merged.id, output=tuple(t.output for t in ends))
        arm_snapshot = replace(right, plan=arm_plan, stage_graph=StageGraph(sink.id, stages + (end_stage,), edges + (gather,)))
        scalar = replace(initial, aggregates=tuple(starts))
        initial_plan = replace(left.plan, nodes=tuple(scalar if n.id == scalar.id else n for n in left.plan.nodes if n.id in left_keep),
                               root=scalar.id, output=tuple(t.output for t in starts))
        initial_snapshot = replace(left, plan=initial_plan)
        if not _prove_gathered_arm(initial_snapshot, arm_snapshot, row_bound, **conditions):
            return False

    # These are deterministic scalar aggregates over a shared database. The
    # bag proof checks arithmetic headroom on every contributing branch.
    if proved != set(aliases) or any(tasks[s.id] != 1 for s in graph.stages if s.id not in producer_stages):
        return False
    stage_map = graph.stage_map()
    for edge in graph.edges:
        if edge.consumer in producer_stages or edge.kind in {"map", "union_all"}:
            continue
        if edge.kind != "merge" or edge.producer in producer_stages:
            return False
        source = nodes[stage_map[edge.producer].outputs[0].node]
        if not isinstance(source, Sort) or source.order != edge.order:
            return False
    return True


def _split_scalar_groups(before, after, row_bound, **conditions):
    left, right = before.snapshot, after.snapshot
    graph = right.stage_graph
    if graph is None or left.stage_graph or left.semantic_mode != right.semantic_mode or right.plan.subplans:
        return False
    initial = _scalar_factors(left.plan, before.schemas)
    if not initial:
        return False
    final = _scalar_factors(right.plan, after.schemas)
    if initial.keys() != final.keys():
        return False
    if len(initial) == 1:
        positions, = initial
        return _split_scalar_group(left, right, initial[positions], final[positions], row_bound, **conditions)

    # Each cross input must be a whole, disjoint staged subtree ending in
    # one deterministic row. Compare its outputs at their original ordinals.
    if left.plan.subplans or any(len(s.outputs) != 1 for s in graph.stages):
        return False
    locations = {n: s for s in graph.stages for n in s.nodes}
    left_nodes, right_nodes = left.plan.node_map(), right.plan.node_map()
    consumed = set()
    for positions, (root, output) in final.items():
        keep = _plan_descendants(right_nodes, root.id)
        stages = {locations[n].id for n in keep}
        sink = locations[root.id]
        if consumed & stages or sink.outputs[0].node != root.id:
            return False
        consumed.update(stages)
        subgraph = StageGraph(sink.id, tuple(s for s in graph.stages if s.id in stages),
                              tuple(e for e in graph.edges if e.consumer in stages))
        if any(set(s.nodes) - keep for s in subgraph.stages):
            return False
        right_plan = replace(right.plan, root=root.id, output=output, nodes=tuple(n for n in right.plan.nodes if n.id in keep))
        group, columns = initial[positions]
        keep = _plan_descendants(left_nodes, group.id)
        left_plan = replace(left.plan, root=group.id, output=columns, nodes=tuple(n for n in left.plan.nodes if n.id in keep))
        if not _split_scalar_group(replace(left, plan=left_plan), replace(right, plan=right_plan, stage_graph=subgraph),
                                   (group, columns), (root, output), row_bound, **conditions):
            return False
    tasks = stage_task_counts(right)
    return (all(tasks[s.id] == 1 for s in graph.stages if s.id not in consumed)
            and all(e.kind in {"broadcast", "map", "union_all"} for e in graph.edges if e.consumer not in consumed))


def _grouped_union_replacement(before, after, row_bound, initial_group_limit=None, exact_avg_inputs=False, exact_moment_inputs=False):
    """Prove each padded lane as a keyed relation, including which groups exist."""
    left, right = before.snapshot, after.snapshot
    if left.plan.subplans or right.plan.subplans:
        return None
    groups = [n for n in left.plan.nodes if isinstance(n, Aggregate)]
    if len(groups) != 1:
        return None
    original, = groups
    if original.phase != "undefined" or original.distinct_all or len(original.keys) != 1:
        return None
    nodes = right.plan.node_map()
    checked_groups = [
        n for n in nodes.values() if isinstance(n, Project) and any(c.require_total for c in n.columns)
        and isinstance(nodes[n.input], Aggregate) and isinstance(nodes[nodes[n.input].input], UnionAll)
    ]
    if len(checked_groups) != 1:
        return None
    checked, = checked_groups
    final = nodes[checked.input]
    union = nodes[final.input]
    if final.phase != "final" or final.distinct_all or len(final.keys) != 1 or union.ordered:
        return None
    ends = {t.output: t for t in final.aggregates}
    originals = {t.output: t for t in original.aggregates}
    if not ends or ends.keys() != originals.keys() or set(union.output) != {*final.keys, *(t.input for t in ends.values())}:
        return None
    if {c.output for c in checked.columns} != {*final.keys, *ends} or checked.logical_window:
        return None
    # Padding makes every lane nullable. Only required results can safely
    # discard NULL after the gather. A live lane can itself be all NULL.
    required = {name for name, trait in originals.items() if not trait.output_nullable}
    if any(c.expression != Expr("column", column=c.output) or c.require_at_most_one is not None
           or c.require_total != (c.output in required) or c.error_on_null != c.require_total for c in checked.columns):
        return None
    graph = right.stage_graph
    stages = {n: s for s in graph.stages for n in s.nodes}
    if any(len(s.outputs) != 1 for s in graph.stages):
        return None
    uses = Counter(c for n in nodes.values() for c in plan_node_inputs(n))
    if any(m != 1 for m in uses.values()) or stages[checked.id] != stages[final.id]:
        return None
    slots = {s.id: stage_input_slots(right.plan, s) for s in graph.stages}
    incoming = {}
    for edge in graph.edges:
        parent, index, _ = slots[edge.consumer][edge.consumer_input]
        incoming[parent, index] = edge
    combined = incoming.get((final.id, 0))
    if (stage_task_counts(right)[stages[final.id].id] != 1 and
            (combined is None or combined.kind != "hash_shuffle" or combined.keys != final.keys)):
        return None
    proved = set()
    left_fragment = _subtree(left, left.plan.node_map(), original.id, original.keys)
    if any(not isinstance(n, (Scan, Filter, Project, Aggregate)) for n in left_fragment.plan.nodes):
        return None
    for index, arm in enumerate(union.inputs):
        project = nodes[arm.node]
        if not isinstance(project, Project) or project.logical_window:
            return None
        partial = nodes[project.input]
        if not isinstance(partial, Aggregate) or partial.phase != "intermediate" or partial.distinct_all or len(partial.keys) != 1:
            return None
        if any(c.require_total or c.error_on_null or c.require_at_most_one is not None for c in project.columns):
            return None
        transports = (incoming.get((project.id, 0)), incoming.get((union.id, index)), combined)
        if any(e and e.kind not in {"hash_shuffle", "union_all", "map"} for e in transports):
            return None
        values = {c.output: padded_column(c.expression) for c in project.columns}
        if any(v is None for v in values.values()):
            return None
        lanes = dict(zip(union.output, (values[c] for c in arm.columns)))
        if lanes[final.keys[0]] != Expr("column", column=partial.keys[0]):
            return None
        starts = {t.output: t for t in partial.aggregates}
        active = []
        for end in ends.values():
            value = lanes[end.input]
            if value.kind == "null":
                continue
            start = starts.get(value.column)
            if (start is None or end.output in proved or start.output_nullable != originals[end.output].output_nullable
                    or end.unwrap or not end.output_nullable
                    or start.function not in {"avg", "count", "min", "max", "sum"}):
                return None
            active.append(replace(end, input=start.output, output_nullable=start.output_nullable))
            proved.add(end.output)
        if not active or {t.input for t in active} != starts.keys():
            return None
        # The partial result bags partition the source. Compare their direct
        # gather with the original on both the group key and every live lane.
        # This equality guarantees that all arms emit identical group domains.
        keep = _plan_descendants(nodes, partial.id)
        producer = stages[partial.id]
        kept_stages = {stages[n].id for n in keep}
        if stages[final.id].id in kept_stages or any(set(s.nodes)-keep for s in graph.stages
                                                     if s.id in kept_stages and s.id != producer.id):
            return None
        sub_stages = tuple(
            replace(s, nodes=tuple(n for n in s.nodes if n in keep), outputs=(StageOutput(0, partial.id),))
            if s.id == producer.id else s for s in graph.stages if s.id in kept_stages
        )
        merged = replace(final, input=partial.id, keys=partial.keys, aggregates=tuple(active))
        sink = Stage(stages[final.id].id, (final.id,), (partial.id,), (StageOutput(0, final.id),), None)
        edges = tuple(e for e in graph.edges if e.consumer in kept_stages)
        gather = StageEdge("group_gather", producer.id, sink.id, 0, 0, 0, "union_all", parallel=False)
        arm_plan = replace(right.plan, nodes=tuple(n for n in right.plan.nodes if n.id in keep) + (merged,),
                           root=final.id, output=(*partial.keys, *(t.output for t in active)))
        arm_graph = StageGraph(sink.id, sub_stages + (sink,), edges + (gather,))
        arm_snapshot = replace(right, plan=arm_plan, stage_graph=arm_graph)
        expected = replace(original, aggregates=tuple(originals[t.output] for t in active))
        expected_plan = replace(left_fragment.plan, nodes=tuple(
            expected if n.id == original.id else n for n in left_fragment.plan.nodes),
            output=(*original.keys, *(t.output for t in active)))
        initial = replace(left, plan=expected_plan)
        if not _prove_gathered_arm(initial, arm_snapshot, row_bound, initial_group_limit=initial_group_limit,
                                   exact_avg_inputs=exact_avg_inputs, exact_moment_inputs=exact_moment_inputs):
            return None
    if proved != ends.keys():
        return None
    # Substitute the proved relation and retain every operator above the cut.
    # Fresh node IDs avoid accidental links into the surviving physical plan.
    renamed = {n.id: "keyed_" + n.id for n in left_fragment.plan.nodes}
    if set(renamed.values()) & nodes.keys():
        return None
    replacement = [replace(n, id=renamed[n.id], **({"input": renamed[n.input]} if hasattr(n, "input") else {}))
                   for n in left_fragment.plan.nodes]
    columns = tuple(Projection(c.output, Expr("column", column=original.keys[0] if c.output == final.keys[0] else c.output))
                    for c in checked.columns)
    replacement.append(Project(checked.id, renamed[original.id], columns, True))
    return _logical_endpoint(right, after.schemas, group_cut=(checked.id, replacement))


@dataclass
class _CheckedText:
    fingerprint: str
    plan: ValidatedPlan
    length_condition: dict


def _concat_utf8_source(plan, input_id, columns):
    """Find one stored row supplying the entire tuple, preserving argument order."""
    nodes = plan.snapshot.plan.node_map()
    while True:
        node = nodes[input_id]
        if isinstance(node, Scan):
            table = plan.snapshot.table_map()[node.table]
            fields = {c.output: c.source for c in node.columns}
            if not all(c in fields for c in columns):
                return None
            names = [fields[c] for c in columns]
            types = table.column_map()
            if all(types[name].type == "Utf8" for name in names):
                return {"table": table.derived_from or table.name, "columns": names}
            return None
        if isinstance(node, Project):
            aliases = {c.output: c.expression.column for c in node.columns if c.expression.kind == "column"}
            if not all(c in aliases for c in columns):
                return None
            columns = [aliases[c] for c in columns]
        elif isinstance(node, Join) and node.kind in {"cross", "inner"}:
            # Follow one occurrence. Two sides of a self-join can carry
            # values from different rows even when they read the same table.
            children = [child for child in (node.left, node.right) if all(c in plan.schemas[child] for c in columns)]
            if len(children) != 1:
                return None
            input_id, = children
            continue
        elif not isinstance(node, (Filter, Sort, Limit)):
            return None
        input_id = node.input


def _checked_text_endpoint(plan):
    """Expose one row-local concatenation's result and possible failure together."""
    candidates = [(node, col) for node in plan.snapshot.plan.nodes if isinstance(node, Project)
                  for col in node.columns if col.expression.kind == "text_call" and col.expression.fingerprint == "Concat"
                  and col.expression.nullable is False]
    if len(candidates) != 1:
        return None
    node, col = candidates[0]
    inputs = []
    length_terms = []
    literal_bytes = 0
    schema = plan.schemas[node.input]

    def column_shape(expr, null_bytes):
        source = schema[expr.column]
        if source.type not in STRING_TYPES:
            return None
        if expr.column not in inputs:
            inputs.append(expr.column)
        length_terms.append({"column": expr.column, "if_null_bytes": null_bytes})
        return ("column", inputs.index(expr.column), source.type, source.nullable)

    def shape(expr):
        nonlocal literal_bytes
        if expr.kind == "column":
            return column_shape(expr, 0)
        if expr.kind == "literal" and expr.result_type in STRING_TYPES:
            literal_bytes += len(expr.value.encode("utf-8"))
            return ("literal", expr.result_type, expr.value)
        if (expr.kind == "if_present" and expr.args[0].kind == "column" and expr.args[1] == Expr("bound", depth=0)
                and expr.args[2].kind == "literal" and expr.args[2].result_type in STRING_TYPES):
            optional, _, fallback = expr.args
            source = column_shape(optional, len(fallback.value.encode("utf-8")))
            return ("coalesce", source, ("literal", fallback.result_type, fallback.value)) if source is not None else None
        if expr.kind == "text_call" and expr.fingerprint == "Concat":
            args = tuple(shape(arg) for arg in expr.args)
            if None not in args:
                return ("concat", expr.result_type, expr.nullable, args)
        return None

    signature = shape(col.expression)
    if signature is None or len(inputs) != 2:
        return None
    # The canonical tree keeps operand order, literal bytes, input types and NULL
    # defaults. Actual column names belong to the arguments of the shared function.
    fingerprint = RESTRICTED_CONCAT_FINGERPRINT_PREFIX + "typed-ir-v1:" + repr(signature)
    expr = Expr("checked_concat", args=tuple(Expr("column", column=c) for c in inputs), fingerprint=fingerprint,
                result_type=col.expression.result_type, nullable=False)
    producer = replace(node, columns=tuple(replace(c, expression=expr) if c == col else c for c in node.columns))
    nodes = tuple(producer if n.id == node.id else n for n in plan.snapshot.plan.nodes)
    snapshot = replace(plan.snapshot, plan=replace(plan.snapshot.plan, nodes=nodes))
    try:
        # This checks the complete rootward dataflow on the actual staged side,
        # including eager projections, Merge and TopSort demand.
        # All lengths are nonnegative, so their sum bounds each intermediate
        # concatenation even when the parent could return NULL.
        condition = {"node": node.id, "input": node.input, "output": col.output, "literal_bytes": literal_bytes,
                     "columns": length_terms, "max_bytes": (1 << 32) - 1}
        return _CheckedText(fingerprint, ValidatedPlan(snapshot), condition)
    except SnapshotError:
        return None


def proves_endpoint(before, after, row_bound, *, initial_group_limit=None, exact_avg_inputs=False, exact_moment_inputs=False):
    """Both inputs are validated. Row-locality, totality and headroom are checked again on the folded plan."""
    from .some_reduction import equivalent
    from .some_selection import staged_some
    if before.snapshot.has_scan_error or after.snapshot.has_scan_error:
        return False  # Evaluate failures on the shared input, including every buffered result.
    # A regrouping can change both rounding and which signed zero or NaN
    # payload survives. Keep both stages in the schedule-aware evaluator.
    for node in after.snapshot.plan.nodes:
        if isinstance(node, Aggregate) and (
            any(t.binary64_reduction or t.interval_sum for t in node.aggregates)
            or any(after.schemas[node.input][k].type == DOUBLE for k in node.keys)
        ):
            return False
    if staged_some(after.snapshot):
        return equivalent(before.snapshot, after.snapshot, row_bound)
    candidate = _logical_endpoint(after.snapshot, after.schemas, row_bound=row_bound)
    if candidate is None:
        candidate = _grouped_union_replacement(before, after, row_bound, initial_group_limit, exact_avg_inputs, exact_moment_inputs)
    if candidate is None:
        if not _split_scalar_groups(before, after, row_bound, initial_group_limit=initial_group_limit,
                                    exact_avg_inputs=exact_avg_inputs, exact_moment_inputs=exact_moment_inputs):
            return False
        analyze_validated(before)
        analyze_validated(after)
        return True
    try:
        schemas = after.schemas if candidate.plan == after.snapshot.plan else ValidatedPlan(candidate).schemas
    except SnapshotError:
        return False
    proved = proven_observation(before.snapshot, candidate, before_evaluation=True, row_bound=row_bound,
                                schemas=(before.schemas, schemas), preserve_scan_order=False,
                                initial_group_limit=initial_group_limit, exact_avg_inputs=exact_avg_inputs, exact_moment_inputs=exact_moment_inputs)
    if proved is None and _returned_scalar(before, candidate, schemas, row_bound):
        proved = "bag"
    if proved is None and len(before.snapshot.plan.subplans) >= 2:
        from .returned_scalars import returned_endpoint
        if returned_endpoint(before, after, candidate, row_bound):
            proved = "bag"
    if proved is None and (success := common_success(before.snapshot, after.snapshot, candidate)):
        try:
            success_schemas = tuple(ValidatedPlan(s).schemas for s in success)
        except SnapshotError:
            return False
        proved = proven_observation(*success, before_evaluation=True, row_bound=row_bound,
                                    schemas=success_schemas, preserve_scan_order=False)
    if proved is None and before.snapshot.plan.subplans and _membership_scalars(before, after, candidate, schemas, row_bound):
        proved = "bag"
    if proved is None and before.snapshot.plan.subplans:
        proved = subquery_observation(before, candidate, schemas, row_bound)
    if proved is None:
        reduced = simplify_probe_inputs(candidate, schemas)
        if reduced is not None:
            try:
                reduced_schemas = ValidatedPlan(reduced).schemas
            except SnapshotError:
                return False
            proved = proven_observation(before.snapshot, reduced, before_evaluation=True, row_bound=row_bound,
                                        schemas=(before.schemas, reduced_schemas), preserve_scan_order=False)
            if proved is None and before.snapshot.plan.subplans:
                proved = subquery_observation(before, reduced, reduced_schemas, row_bound)
    if proved is None and any(project_effects(n).partition_windows for n in before.snapshot.plan.nodes
                              if isinstance(n, Project)):
        window = _window_endpoint(candidate, schemas, row_bound)
        if window is not None:
            try:
                window_schemas = ValidatedPlan(window).schemas
            except SnapshotError:
                return False
            proved = proven_observation(before.snapshot, window, before_evaluation=True, row_bound=row_bound,
                                        schemas=(before.schemas, window_schemas), preserve_scan_order=False)
    if proved is None:
        left = _checked_text_endpoint(before)
        if left is not None:
            right = _checked_text_endpoint(after)
            if right is not None and left.fingerprint == right.fingerprint:
                return proves_endpoint(left.plan, right.plan, row_bound)
        return False
    analyze_validated(before)
    analyze_validated(after)
    return True


def _concat_condition(before, checked):
    condition = checked.length_condition
    source = _concat_utf8_source(before, condition["input"], [term["column"] for term in condition["columns"]])
    return {**condition, "source_utf8_row": source} if source is not None else condition


def logical_concat_observation(before, after, row_bound, *, allow_condition=False):
    """Compare original logical roots, keeping every selector on the checked result."""
    from .product_reduction import checked_product_observation

    if before.snapshot.stage_graph is not None or after.snapshot.stage_graph is not None:
        return None
    left = _checked_text_endpoint(before)
    if left is None:
        return None
    right = _checked_text_endpoint(after)
    if right is None or left.fingerprint != right.fingerprint:
        return None
    # Never peel the terminal sort or LIMIT. A bag proof needs every
    # argument tuple to survive at least once or a totality premise.
    for conditional in ((False, True) if allow_condition else (False,)):
        kind = proven_observation(left.plan.snapshot, right.plan.snapshot, before_evaluation=True,
                                  row_bound=row_bound, schemas=(left.plan.schemas, right.plan.schemas),
                                  preserve_scan_order=False, bounded_concat_inputs=conditional)
        if kind is not None:
            analyze_validated(left.plan)
            analyze_validated(right.plan)
            return kind, [_concat_condition(before, left)] if conditional else []
        if not conditional:
            # An unchanged computation on the same visits needs neither
            # premise. Check this before proposing additional byte limits.
            if kind := checked_product_observation(left.plan, right.plan, row_bound):
                return kind, []
    return None


def prove_concat_inputs(before, after, row_bound):
    """Prove the result when every reported Initial input row fits the native string width."""
    if proves_endpoint(before, after, row_bound):
        return []
    left = _checked_text_endpoint(before)
    if left is None:
        return None
    right = _checked_text_endpoint(after)
    if right is None or left.fingerprint != right.fingerprint:
        return None
    initial, final = left.plan, right.plan
    folded = _logical_endpoint(final.snapshot, final.schemas, row_bound=row_bound)
    if folded is None:
        return None
    try:
        schemas = ValidatedPlan(folded).schemas
    except SnapshotError:
        return None
    if proven_observation(initial.snapshot, folded, before_evaluation=True, row_bound=row_bound,
                          schemas=(initial.schemas, schemas), preserve_scan_order=False, bounded_concat_inputs=True) is None:
        return None
    analyze_validated(initial)
    analyze_validated(final)
    return [_concat_condition(before, left)]
