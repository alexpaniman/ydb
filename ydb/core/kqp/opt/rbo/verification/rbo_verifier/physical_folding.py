"""Check placement and local operators before comparing a staged endpoint logically.

The input has already passed stage validation. A fold establishes candidate
semantics only. The caller must validate that candidate and still prove
equality of its observable results with the original logical plan.
"""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass, replace

from .analysis import _order_insensitive_limits, project_effects
from .bounds import TableRowBounds, table_rows
from .distinct_unwrap import stored_unwraps
from .evidence import Step, step
from .ir import (
    Aggregate, EmptySource, Expr, Filter, Join, Limit, Project, Projection, MarkJoin, Scan, Snapshot, Sort, UnionAll,
    _conjuncts, _plan_descendants, _total_probe_expression, column_shard_routes, plan_node_inputs, stage_input_slots,
    stage_task_counts,
)
from .join import Payload, shape
from .logical_congruence import input_cardinality_bound
from .stage_validation import local_hash_routes, replicate_input
from .types import INTEGER_TYPES, STRING_TYPES, shuffle_key_type


def _necessary_equalities(node, lhs, rhs):
    """Every successful match implies every top-level equality conjunct.

    The adapter can keep e.g. floating comparisons in ON instead of the
    key vector. Only consider unambiguous columns, with no cast between
    the routed payload and the comparison. The caller still checks each
    hash implementation, position and value representation.
    """
    pairs = {(k.left, k.right) for k in node.keys}
    if isinstance(node, Join) and lhs.keys().isdisjoint(rhs):
        for test in _conjuncts(node.predicate):
            if test.kind == "eq" and all(arg.kind == "column" for arg in test.args):
                a, b = (arg.column for arg in test.args)
                if a in lhs and b in rhs:
                    pairs.add((a, b))
                elif b in lhs and a in rhs:
                    pairs.add((b, a))
    return pairs


def _combined_group(partial, final, *, selection=False):
    # Only the peer selection proof checks the full set of possible
    # winning payloads. Keep each such lane private across the merge.
    # Floating sums depend on the reduction tree. Interval AggrAdd may
    # overflow before the final conversion.
    for trait in (*partial.aggregates, *final.aggregates):
        if trait.interval_sum:
            return None
        if trait.floating_reduction and (not selection or trait.function not in {"min", "max"}):
            return None
    if selection and len(partial.aggregates) != len(final.aggregates):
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


@dataclass(frozen=True, slots=True)
class Fold:
    candidate: Snapshot
    check: Step


def _safe_replication(snapshot, nodes, schemas, uses):
    """No additional consumers or replicated nondeterministic choices."""
    graph = snapshot.stage_graph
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
    return hubs


def _terminal_stages(graph, tasks, nodes):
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
    return terminal_stages


def _real_inputs(node):
    # A NULL-padded tuple can occur on multiple tasks. Only a side
    # that contributes a real row on every output carries its route.
    if isinstance(node, MarkJoin):
        return (0,)
    if isinstance(node, Join):
        return tuple(i for i, payload in enumerate(shape(node.kind).payloads) if payload is Payload.PRESENT)
    return ()


def _rowwise_project(node):
    if not isinstance(node, Project) or node.logical_window:
        return False
    return not project_effects(node).has_windows


class _Placement:
    """One validated graph. All route and ownership facts are local to it."""

    def __init__(self, snapshot, schemas, row_bound):
        self.snapshot = snapshot
        self.schemas = schemas
        self.graph = snapshot.stage_graph
        self.nodes = snapshot.plan.node_map()
        self.parents = {child: node for node in self.nodes.values() for child in plan_node_inputs(node)}
        self.uses = Counter(child for node in self.nodes.values() for child in plan_node_inputs(node))
        self.tasks = stage_task_counts(snapshot)
        self.locations = {n: stage.id for stage in self.graph.stages for n in stage.nodes}
        self.safe_unwraps = set()
        if isinstance(row_bound, TableRowBounds) and row_bound.not_null_columns:
            self.safe_unwraps = {site for site, field in stored_unwraps(snapshot).items()
                                 if field in row_bound.not_null_columns}
        self.merged_sources = {}
        self.routes = {}
        # A MODULO_N scan inherits a task map, but the DQ shuffle
        # selects a range of the hash. Only uniform layouts coincide.
        storage = column_shard_routes(snapshot, schemas) if schemas is not None else {}
        self.shard_routes = {edge: (route.source, route.keys) for edge, route in storage.items() if not route.modulo}
        self.local_routes = local_hash_routes(self.graph, schemas) if schemas is not None else frozenset()
        self.forwarded = {}

    def total_projection(self, node):
        # A local limit changes how many rows evaluate these expressions.
        # A reviewed pure UDF can move with the selected row. Its arguments
        # must also be total, and the merge keys still need direct aliases.
        return (isinstance(node, Project) and node.ordered and not node.logical_window
                and all((not c.error_on_null and not c.require_total or (node.id, c.output) in self.safe_unwraps)
                        and c.require_at_most_one is None and _total_probe_expression(c.expression, native_udfs=True)
                        for c in node.columns))

    def collect_routes(self) -> bool:
        """Check each edge once, including the full sort order before a merge."""
        inputs = {stage.id: stage_input_slots(self.snapshot.plan, stage) for stage in self.graph.stages}
        for edge in self.graph.edges:
            parent, index, producer = inputs[edge.consumer][edge.consumer_input]
            if edge.kind == "broadcast":
                # With multiple consumers only a join may use the replicated side.
                if self.tasks[edge.consumer] != 1 and not isinstance(self.nodes[parent], (Join, MarkJoin)):
                    return False
            elif edge.kind == "merge":
                source = self.nodes[producer]
                order = edge.order
                while self.total_projection(source) and self.locations[source.id] == edge.producer:
                    aliases = {c.output: c.expression.column for c in source.columns if c.expression.kind == "column"}
                    if any(k.column not in aliases for k in order):
                        return False
                    order = tuple(replace(k, column=aliases[k.column]) for k in order)
                    source = self.nodes[source.input]
                if not isinstance(source, Sort) or source.order != order or self.locations[source.id] != edge.producer:
                    return False
                if (source.id, edge.consumer) in self.merged_sources:
                    return False
                self.merged_sources[source.id, edge.consumer] = (self.nodes[parent], source.id != producer)
            elif edge.kind not in {"map", "hash_shuffle", "union_all"}:
                return False
            self.routes[parent, index] = edge
        return True

    def forwarded_hash(self, key, storage=None):
        if (key, storage) not in self.forwarded:
            self.forwarded[key, storage] = self._find_hash(key, storage)
        return self.forwarded[key, storage]

    def _find_hash(self, key, storage=None):
        """Recover the ordered hash vector of rows forwarded by a Map.

        A preceding shuffle can be reused by several probes. Walk only
        local or one-to-one edges. Broadcast, merge and union lose ownership.
        For a storage shuffle we need that particular scan and the keys
        that were hashed there, even if an intermediate Map renamed them.
        """
        node = self.nodes[key]
        if isinstance(node, Scan) and storage is not None:
            origin, keys = self.shard_routes[storage.id]
            return replace(storage, keys=keys) if self.locations[node.id] == origin else None
        if isinstance(node, (Project, Filter, Aggregate)):
            ports = (0,)
        else:
            ports = _real_inputs(node)
        for index in ports:
            route = self.routes.get((key, index))
            if route is None or route.kind == "map":
                route = self.forwarded_hash(plan_node_inputs(node)[index], storage)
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

    def hash_partition(self, edge, child, other):
        if edge is None or edge.kind == "hash_shuffle":
            return edge
        if edge.kind != "map":
            return None
        storage = other if other is not None and other.id in self.shard_routes else None
        return self.forwarded_hash(child.id, storage)

    def distributed_join(self, node: Join | MarkJoin, count: int) -> Step | None:
        """Explain which task owns each result, or decline the fold."""
        edges = [self.routes.get((node.id, i)) for i in (0, 1)]
        kind = "mark" if isinstance(node, MarkJoin) else node.kind
        broadcast = [i for i, edge in enumerate(edges) if edge and edge.kind == "broadcast"]
        if len(broadcast) == 1:
            # Every pair appears on the task owning its nonbroadcast row.
            replicated = broadcast[0]
            kept = "left" if replicated == 1 else "right"
            if isinstance(node, MarkJoin):
                if replicated != 1:
                    return None
            elif kind not in {"inner", "cross", kept, kept + "_semi", kept + "_anti"}:
                return None
            return step("distributed_join_ownership", node=node.id, tasks=count, kind=kind,
                        strategy="broadcast", owner=kept, broadcast_input="right" if replicated == 1 else "left")
        left = self.hash_partition(edges[0], self.nodes[node.left], edges[1])
        right = self.hash_partition(edges[1], self.nodes[node.right], edges[0])
        if self.schemas is None or left is None or right is None:
            return None
        if left.id in self.local_routes or right.id in self.local_routes:
            return None
        if left.hash_function != right.hash_function or len(left.keys) != len(right.keys) or not left.keys:
            return None
        # Matching rows hash to one task when the complete routing vectors
        # consist of join equalities on the same hash representation.
        matches = _necessary_equalities(node, self.schemas[node.left], self.schemas[node.right])
        key_types = []
        for lkey, rkey in zip(left.keys, right.keys):
            ltype, rtype = self.schemas[node.left][lkey].type, self.schemas[node.right][rkey].type
            if (lkey, rkey) not in matches:
                return None
            key_type = shuffle_key_type(left.hash_function, ltype)
            if key_type is None or key_type != shuffle_key_type(right.hash_function, rtype):
                return None
            key_types.append(key_type)

        # A Map can carry a previous shuffle or the storage layout. Only
        # column_shard_routes certifies the latter from the scan catalog.
        storage = {}
        for edge in edges:
            if edge.id in self.shard_routes:
                source, keys = self.shard_routes[edge.id]
                storage = {"uniform_shard_stage": source, "uniform_shard_keys": keys}
        return step("distributed_join_ownership", node=node.id, tasks=count, kind=kind,
                    strategy="hash", hash_function=left.hash_function, key_types=tuple(key_types),
                    left_input=edges[0].kind, left_keys=left.keys, right_input=edges[1].kind, right_keys=right.keys,
                    **storage)

    def colocated_input(self, node, index, keys):
        """Rows equal on these fields must arrive at the same task."""
        if not keys:
            return False
        edge = self.routes.get((node.id, index))
        if edge is not None:
            if edge.kind == "hash_shuffle":
                return bool(edge.keys) and set(edge.keys).issubset(keys)
            if edge.kind != "map":
                return False
        child = self.nodes[plan_node_inputs(node)[index]]
        if isinstance(child, Scan):
            table = self.snapshot.table_map()[child.table]
            columns = table.column_map()
            fields = {c.source for c in child.columns if c.output in keys}
            return any(set(key.columns).issubset(fields) and all(
                columns[k].type in INTEGER_TYPES | STRING_TYPES and (not key.nulls_distinct or not columns[k].nullable)
                for k in key.columns) for key in table.unique_keys)
        if isinstance(child, Filter):
            return self.colocated_input(child, 0, keys)
        if isinstance(child, Project):
            sources = {c.expression.column for c in child.columns if c.output in keys and c.expression.kind == "column"}
            return self.colocated_input(child, 0, sources)
        if isinstance(child, Aggregate) and child.keys:
            fields = ({t.input for t in child.aggregates if t.output in keys} if child.distinct_all else keys)
            return self.colocated_input(child, 0, fields.intersection(child.keys))
        if self.schemas is not None:
            for side in _real_inputs(child):
                source = plan_node_inputs(child)[side]
                if self.colocated_input(child, side, keys.intersection(self.schemas[source])):
                    return True
        return False

    def merged_sort(self, node, stage, expected_limit=None):
        match = self.merged_sources.get((node.id, stage))
        if match is None:
            return False
        consumer, projected_source = match
        if node.limit is None:
            return True
        # A local top K suffices for the global top K, including ties. Between
        # merge and the matching limit, only total row-wise maps are admitted.
        while (_rowwise_project(consumer) and self.locations[consumer.id] == stage
               and (not projected_source or self.total_projection(consumer))):
            consumer = self.parents.get(consumer.id)
        return (isinstance(consumer, Limit) and consumer.count == node.limit
                and consumer.offset is None and not consumer.ensure_at_most_one
                and self.locations[consumer.id] == stage and self.tasks[stage] == 1
                and (expected_limit is None or consumer.id == expected_limit))

    def union_prefixes(self, top, union):
        # A global top K needs at most K rows from each UNION ALL arm.
        # Restricting a global tie order to each arm realizes any legal prefix.
        # Check the ordering columns through the arm's positional mapping.
        redundant = set()
        for arm in union.inputs:
            limit = self.nodes[arm.node]
            if not isinstance(limit, Limit) or limit.count != top.limit or limit.offset is not None or limit.ensure_at_most_one:
                continue
            stage = self.locations[limit.id]
            names = [arm.columns[union.output.index(k.column)] for k in top.order]
            branch = self.nodes[limit.input]
            while _rowwise_project(branch) and self.locations[branch.id] == stage:
                aliases = {c.output: c.expression.column for c in branch.columns if c.expression.kind == "column"}
                names = [aliases.get(k) for k in names]
                branch = self.nodes[branch.input]
            order = tuple(replace(k, column=name) for k, name in zip(top.order, names))
            if (isinstance(branch, Sort) and branch.order == order and branch.limit == limit.count
                    and self.merged_sort(branch, stage, limit.id)):
                redundant.update((branch.id, limit.id))
        return redundant

    def identity_projection(self, node):
        outputs = tuple(Projection(name, Expr("column", column=name)) for name in self.schemas[node.input])
        return Project(node.id, node.input, outputs, True)

    def unordered_input(self, limit):
        # A local cap on a bag can choose any occurrences in that task.
        # Row-wise operators below it keep the same qualifying occurrences
        # on both sides. A Window or Sort could expose a specific prefix.
        source = self.nodes[limit.input]
        while True:
            if isinstance(source, Limit) and source.offset is None and not source.ensure_at_most_one:
                source = self.nodes[source.input]
            elif isinstance(source, Filter) and _total_probe_expression(source.predicate):
                source = self.nodes[source.input]
            elif self.total_projection(source):
                source = self.nodes[source.input]
            else:
                return (isinstance(source, (Scan, Aggregate, Join, MarkJoin))
                        or (isinstance(source, UnionAll) and not source.ordered))

    def unordered_local_limit(self, node, count):
        # To produce an unordered global Take(K) after Skip(S), each task
        # only needs K+S occurrences. Any permitted global subset can be
        # retained locally and filled to the cap with other occurrences.
        available = count.value
        while (outer := self.parents.get(node.id)) is not None:
            edge = self.routes.get((outer.id, 0))
            if edge is not None and (edge.kind != "union_all" or edge.parallel or self.tasks[edge.consumer] != 1):
                return False
            if isinstance(outer, Limit) and not outer.ensure_at_most_one:
                if self.locations[outer.id] == self.graph.root_stage:
                    return edge is not None and (outer.count.value == 0 or
                                                 available >= outer.count.value + (outer.offset.value if outer.offset else 0))
                if outer.offset is not None:
                    return False
                available = min(available, outer.count.value)
            elif not self.total_projection(outer) or edge is not None:
                return False
            node = outer
        return False


class _Fold:
    """Build a candidate and its checks together. Discard both on any failure."""

    def __init__(self, layout: _Placement, hubs, row_bound, *, selection=False):
        self.layout = layout
        self.selection = selection
        self.hubs = hubs
        self.row_bound = row_bound
        self.terminal = _terminal_stages(layout.graph, layout.tasks, layout.nodes)
        self.terminal_sorts = {source for source, stage in layout.merged_sources if stage in self.terminal
                               and layout.merged_sort(layout.nodes[source], stage)}
        self.inert_limits = (_order_insensitive_limits(layout.snapshot, layout.nodes, row_bound)
                             if any(isinstance(n, Limit) for n in layout.nodes.values()) else ())
        self.counted = _counted_prefixes(layout.nodes, layout.schemas, layout.uses, layout.routes,
                                         layout.locations, layout.tasks, layout.total_projection)
        self.redundant = self._union_prefixes()
        self.numbered = []
        self.checks = []

    def _union_prefixes(self):
        layout = self.layout
        redundant = set()
        if layout.schemas is not None:
            for top in layout.snapshot.plan.nodes:
                if isinstance(top, Sort) and top.limit is not None and isinstance(union := layout.nodes[top.input], UnionAll):
                    if not union.ordered and layout.merged_sort(top, layout.graph.root_stage):
                        redundant.update(layout.union_prefixes(top, union))
        return redundant

    def _group(self, node, count):
        """Check ownership, grouping, aggregate states and the matching final merge."""
        if node.phase != "final":
            return None
        partial = self.layout.nodes[node.input]
        if not isinstance(partial, Aggregate) or partial.phase != "intermediate":
            return None
        if count > 1 and not self.layout.colocated_input(node, 0, set(node.keys)):
            return None
        combined = _combined_group(partial, node, selection=self.selection)
        if combined is None:
            return None
        self.checks.append(step(
            "combine_partial_and_final_aggregate", partial=partial.id, final=node.id,
            partial_tasks=self.layout.tasks[self.layout.locations[partial.id]], final_tasks=count,
            ownership="single_task" if count == 1 else "colocated_keys",
            partial_keys=partial.keys, final_keys=node.keys, logical_keys=combined.keys,
            partial_functions=tuple(t.function for t in partial.aggregates),
            state_types=tuple(t.state.kind if t.state is not None else t.output_type for t in partial.aggregates),
            merge_functions=tuple(t.function for t in node.aggregates),
        ))
        return combined

    def _scan(self, node):
        if node.pushed_limit is None:
            return node
        effective = node.task_items_limit
        if effective is not None:
            # Every shard reads a subset of this same bounded table.
            table = self.layout.snapshot.table_map()[node.table]
            if self.row_bound is None or table_rows(self.row_bound, table) > effective.value:
                if not self.layout.unordered_local_limit(node, effective):
                    return None
        self.checks.append(step("redundant_scan_limit", node=node.id))
        return replace(node, pushed_limit=None)

    def _project(self, node, count):
        effects = project_effects(node)
        # A logical Window emits a bag. Admission checked that no consumer
        # can read its task-local sort. A transported ANSI Rank may instead
        # be a plain Project. It never uses an occurrence's tie position.
        numbers = [call for call in effects.ranks if call.uses_peer_order]
        if (node.logical_window and not (effects.row_windows or effects.ranks)
                or not node.logical_window and (effects.row_windows or numbers)):
            return None
        if numbers:
            # All functions in this Window share one validated partition.
            self.numbered.append((node.input, numbers[0].partition_by))
        # ANSI rank and whole-partition aggregates see the full partition
        # after a gather or when every peer of its partition key is local.
        if count > 1 and any(not self.layout.colocated_input(node, 0, set(w.partition_by or ()))
                             for w in (*effects.ranks, *effects.partition_windows, *effects.row_windows)):
            return None
        if effects.ranks and node.id in self.hubs:
            node = replace(node, logical_window=True)
        return node

    def _limit(self, node, count):
        if node.ensure_at_most_one:
            return None
        if count != 1 or self.layout.locations[node.id] not in self.terminal:
            # Zero is order-insensitive but still removes every row.
            local_prefix = (node.offset is None and self.layout.unordered_input(node)
                            and self.layout.unordered_local_limit(node, node.count))
            if self.layout.schemas is None or not ((node.count.value != 0 and node.id in self.inert_limits) or local_prefix):
                return None
            node = self.layout.identity_projection(node)
        else:
            outer = self.layout.parents.get(node.id)
            # A global prefix can be discarded when the next slice only
            # reads rows inside it, including every skipped occurrence.
            if (self.layout.schemas is not None and node.offset is None and isinstance(outer, Limit)
                    and not outer.ensure_at_most_one and self.layout.locations[outer.id] == self.layout.locations[node.id]
                    and node.count.value >= outer.count.value + (outer.offset.value if outer.offset else 0)):
                node = self.layout.identity_projection(node)
            else:
                node = replace(node, phase="undefined")
        return node

    def _operator(self, node):
        count = self.layout.tasks[self.layout.locations[node.id]]
        if node.id in self.counted:
            self.checks.append(step("counted_prefix", node=node.id))
            if isinstance(node, Scan):
                return replace(node, pushed_limit=None)
            if isinstance(node, Sort):
                return replace(node, phase="undefined", limit=None)
            return replace(node, phase="undefined")
        if node.id in self.redundant:
            self.checks.append(step("union_arm_prefix", node=node.id))
            return self.layout.identity_projection(node)
        if isinstance(node, Aggregate):
            return self._group(node, count)
        if isinstance(node, Scan):
            return self._scan(node)
        if isinstance(node, EmptySource):
            return node if count == 1 else None
        if isinstance(node, UnionAll):
            return node if not node.ordered else None
        if isinstance(node, Project):
            return self._project(node, count)
        if isinstance(node, (Join, MarkJoin)):
            if count > 1:
                ownership = self.layout.distributed_join(node, count)
                if ownership is None:
                    return None
                self.checks.append(ownership)
            return node
        if isinstance(node, Sort):
            if count > 1 or self.layout.locations[node.id] not in self.terminal:
                if node.id not in self.terminal_sorts:
                    return None
                self.checks.append(step("merge_order", node=node.id, tasks=count,
                                        order=tuple(k.column for k in node.order),
                                        directions=tuple("ASC" if k.ascending else "DESC" for k in node.order),
                                        nulls=tuple("FIRST" if k.nulls_first else "LAST" for k in node.order)))
                node = replace(node, limit=None)
            return replace(node, phase="undefined")
        if isinstance(node, Limit):
            return self._limit(node, count)
        return node if isinstance(node, Filter) else None

    def run(self, group_cut) -> Fold | None:
        layout = self.layout
        snapshot = layout.snapshot
        skipped = _plan_descendants(layout.nodes, group_cut[0]) if group_cut else set()
        result = []
        for node in snapshot.plan.nodes:
            if node.id in skipped:
                if node.id == group_cut[0]:
                    result.extend(group_cut[1])
                continue
            if (isinstance(node, Aggregate) and node.phase == "intermediate"
                    and node.id not in self.counted and node.id not in self.redundant):
                consumer = layout.parents.get(node.id)
                if not isinstance(consumer, Aggregate) or consumer.phase != "final":
                    return None
                continue  # The final aggregate checks its partial and all state uses.
            candidate = self._operator(node)
            if candidate is None:
                return None
            result.append(candidate)
        folded = replace(snapshot, plan=replace(snapshot.plan, nodes=tuple(result)), stage_graph=None)
        for source, partition in self.numbered:
            if layout.schemas is None or self.row_bound is None:
                return None
            maximum = input_cardinality_bound(folded, source, self.row_bound, layout.schemas, group_columns=partition)
            if maximum is None or maximum >= 1 << 64:
                return None
            self.checks.append(step("row_number_capacity", source=source, maximum=maximum))
        return Fold(folded, step("stage_placement", tuple(self.checks), stages=len(layout.graph.stages),
                                 edges=len(layout.graph.edges), replicated_producers=tuple(sorted(self.hubs))))


def fold_endpoint(snapshot, schemas=None, group_cut=None, *, row_bound=None, selection=False) -> Fold | None:
    if snapshot.stage_graph is None or snapshot.plan.subplans:
        return None
    layout = _Placement(snapshot, schemas, row_bound)
    hubs = _safe_replication(snapshot, layout.nodes, schemas, layout.uses)
    if hubs is None or not layout.collect_routes():
        return None
    return _Fold(layout, hubs, row_bound, selection=selection).run(group_cut)


def logical_endpoint(snapshot, schemas=None, group_cut=None, *, row_bound=None):
    """Candidate-only interface for local matching and admission checks."""
    folded = fold_endpoint(snapshot, schemas, group_cut, row_bound=row_bound)
    return folded.candidate if folded is not None else None
