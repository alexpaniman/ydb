"""Two-task execution semantics for the strict version-one StageGraph."""

from __future__ import annotations

from dataclasses import dataclass, replace
from typing import Callable, TypeAlias

from . import aggregate, column_shard, decimal, dq_hash, smt
from . import keys as key_facts
from .analysis import AnalysisError, AnalyzedPlan, analyze_snapshot
from .ir import (
    BINARY64_ORDER_COMPARISON,
    Column,
    INTEGRAL_AVG_RANK_COMPARISON,
    Scan,
    Snapshot,
    Stage,
    StageEdge,
    column_shard_routes,
    stage_input_slots,
    stage_task_counts,
    storage_scan_keys,
)
from .database import Database
from .limit import limit_family
from .relation import Evaluator as RelationEvaluator
from .rows import (
    NodeObserver, Occurrence, PartitionFact, Relation, RelationFamily, Row, combine_families, map_family, single,
)
from .sorting import merge_family
from .scalar import Encoder as ScalarEncoder
from .stage_validation import local_hash_routes
from .types import DOUBLE, shuffle_payload_type
from .value_transport import ValueTransportError, merge_exclusive_values


TASKS = 2
MAX_EXPLICIT_TASK_COPY_ROWS = 8
MAX_EXPLICIT_HASH_SHUFFLE_COPY_CELLS = 8


class StageError(ValueError):
    """A valid snapshot uses StageGraph semantics not modeled by this evaluator."""


@dataclass(frozen=True, slots=True)
class Partitions:
    relations: tuple[RelationFamily, ...]


EdgeObserver: TypeAlias = Callable[[StageEdge, int, RelationFamily], None]


class Router:
    """Shared, deterministic symbolic partition choices for both snapshots."""

    def __init__(self, script: smt.Script) -> None:
        self.script = script
        self._sources: dict[tuple[str, int], smt.Term] = {}
        self._hashes: dict[tuple[str, tuple[str, ...]], smt.Function] = {}
        self._two_shard_scans: list[Router] = []

    def shard_router(self, *, two_modulo_shards: bool) -> Router:
        private = Router(self.script)
        if two_modulo_shards:
            self._two_shard_scans.append(private)
        return private

    def routes(self) -> dq_hash.Routes:
        return dq_hash.Routes(
            hash_v2=tuple((slots, f) for (name, slots), f in self._hashes.items() if name == "HashV2"),
            shards=tuple(
                column_shard.Routes(slots, storage, exchange)
                for scan in self._two_shard_scans
                for (name, slots), storage in scan._hashes.items()
                if name == "MODULO_N" and (exchange := scan._hashes.get(("ColumnShardHashV1", slots))) is not None
            ),
        )

    def source_task(self, table: str, slot: int) -> smt.Term:
        key = (table, slot)
        if key not in self._sources:
            self._sources[key] = self.script.fresh_constant(
                f"source_task:{table}:{slot}", smt.BOOL
            )
        return self._sources[key]

    def hash_task(self, edge: StageEdge, row: Row) -> smt.Term:
        assert edge.hash_function is not None
        return self.key_task(edge.hash_function, edge.keys, row)

    def key_task(self, hash_function: str, keys: tuple[str, ...], row: Row) -> smt.Term:
        values = tuple(row.values[key] for key in keys)
        key_types = tuple(shuffle_payload_type(hash_function, value.type) for value in values)
        key = (hash_function, key_types)
        function = self._hashes.get(key)
        arguments = tuple(
            term
            for value in values
            for term in dq_hash.arguments(hash_function, value.type, value.is_null, value.value)
        )
        if function is None:
            function = self.script.fresh_function(
                f"{hash_function}:task",
                tuple(term.sort for term in arguments),
                smt.BOOL,
            )
            self._hashes[key] = function
        return function(*arguments)


class Evaluator:
    def __init__(
        self,
        snapshot: Snapshot,
        database: Database,
        scalar: ScalarEncoder,
        router: Router,
        node_observer: NodeObserver | None = None,
        edge_observer: EdgeObserver | None = None,
        *,
        choice_scope: str = "",
        _context: AnalyzedPlan | None = None,
        project_input_observer: NodeObserver | None = None,
    ) -> None:
        if snapshot.stage_graph is None:
            raise StageError("snapshot has no StageGraph")
        self.graph = snapshot.stage_graph
        self.database = database
        self.scalar = scalar
        self.router = router
        self.choice_scope = f"{choice_scope}:" if choice_scope else ""
        self.node_observer = node_observer
        self.project_input_observer = project_input_observer
        self.edge_observer = edge_observer
        if _context is None:
            try:
                _context = analyze_snapshot(snapshot)
            except AnalysisError as error:
                raise StageError(str(error)) from error
        elif _context.snapshot is not snapshot:
            raise StageError("an evaluator context may only be shared by one snapshot")
        self.snapshot = _context.snapshot
        self._context = _context
        self.schemas = _context.schemas
        routes = column_shard_routes(self.snapshot, self.schemas)
        # Each scan has its own shard-to-task placement. Only the matching
        # shuffle inherits its mapping through the driving input.
        self.shard_routers = {
            source: router.shard_router(two_modulo_shards=layout is not None and layout.count == TASKS)
            for source, layout in {route.source: route.modulo for route in routes.values()}.items()
        }
        self.shuffle_routers = {edge: self.shard_routers[route.source] for edge, route in routes.items()}
        # A local route is still deterministic for every key on this
        # edge. Its unknown block encoding supplies no cross-edge facts.
        for edge in local_hash_routes(self.graph, self.schemas):
            self.shuffle_routers[edge] = Router(router.script)
        self.task_counts = stage_task_counts(self.snapshot)
        self.stages = self.graph.stage_map()
        self.nodes = _context.nodes
        self.incoming = {
            stage.id: tuple(sorted(
                (edge for edge in self.graph.edges if edge.consumer == stage.id),
                key=lambda edge: edge.consumer_input,
            ))
            for stage in self.graph.stages
        }
        self.outputs: dict[tuple[str, int], Partitions] = {}
        self.complete: set[str] = set()

    def root(self) -> RelationFamily:
        self._evaluate_stage(self.graph.root_stage)
        family = _gather(self.outputs[(self.graph.root_stage, 0)].relations)
        columns = {column.name: column for column in family.columns}
        output = self.snapshot.plan.output
        return map_family(
            family,
            lambda relation: Relation(
                tuple(columns[name] for name in output),
                tuple(
                    Row(
                        row.present,
                        {name: row.values[name] for name in output},
                        row.occurrence,
                        row.partition_facts,
                    )
                    for row in relation.rows
                ),
                sequence=relation.sequence,
                order=(
                    relation.order
                    if relation.order is not None
                    and all(item.column in output for item in relation.order)
                    else None
                ),
                ordinals=relation.ordinals,
                present_prefix=relation.present_prefix,
                null_safe_unique_key=key_facts.retained_key(
                    relation.null_safe_unique_key,
                    output,
                ),
                task_partition_key=key_facts.retained_key(
                    relation.task_partition_key,
                    output,
                ),
            ),
        )

    def _evaluate_stage(self, stage_id: str) -> None:
        if stage_id in self.complete:
            return
        stage = self.stages[stage_id]
        edges = self.incoming[stage_id]
        for edge in edges:
            self._evaluate_stage(edge.producer)

        if not edges:
            evaluated = self._source(stage)
        else:
            task_count = self.task_counts[stage_id]
            inputs: list[Partitions] = []
            parallel_offset = 0
            for edge in edges:
                source = self.outputs[(edge.producer, edge.producer_output)]
                connected = self._connect(edge, source, task_count, parallel_offset)
                inputs.append(connected)
                if self.edge_observer is not None:
                    for task, relation_family in enumerate(connected.relations):
                        self.edge_observer(edge, task, relation_family)
                if edge.kind == "union_all" and edge.parallel:
                    parallel_offset = (parallel_offset + len(source.relations)) % task_count
            slots = stage_input_slots(self.snapshot.plan, stage)
            evaluators = [
                RelationEvaluator(
                    self.snapshot,
                    self.database,
                    self.scalar,
                    {
                        (parent, child): inputs[ordinal].relations[task]
                        for ordinal, (parent, child, _) in enumerate(slots)
                    },
                    choice_scope=f"{self.choice_scope}stage:{stage.id}:task:{task}",
                    node_observer=self.node_observer,
                    project_input_observer=self.project_input_observer,
                    _context=self._context,
                )
                for task in range(task_count)
            ]
            evaluated = {
                output.index: Partitions(tuple(evaluator.node(output.node) for evaluator in evaluators))
                for output in stage.outputs
            }

        for index, partitions in evaluated.items():
            self.outputs[(stage.id, index)] = partitions
        self.complete.add(stage_id)

    def _source(self, stage: Stage) -> dict[int, Partitions]:
        evaluator = RelationEvaluator(
            self.snapshot,
            self.database,
            self.scalar,
            choice_scope=f"{self.choice_scope}stage:{stage.id}:task:0",
            defer_pushed_limits=True,
            node_observer=self.node_observer if stage.source_storage is None else None,
            project_input_observer=self.project_input_observer,
            _context=self._context,
        )
        if stage.source_storage is None:
            return {
                output.index: Partitions((evaluator.node(output.node),))
                for output in stage.outputs
            }

        scans = [self.nodes[node_id] for node_id in stage.nodes if isinstance(self.nodes[node_id], Scan)]
        if len(scans) != 1:
            raise StageError(f"source stage {stage.id!r} does not contain exactly one scan")
        scan = scans[0]
        raw_scan = evaluator.node(scan.id)
        # A stored key identifies one occurrence. Splitting the scan
        # preserves uniqueness locally and sends that key to only one
        # task. Later joins may preserve just the latter property.
        table = self.snapshot.table_map()[scan.table]
        stored_key = key_facts.scan_unique_key(scan, table) if table.derived_from is None else None
        # Equal storage keys within this scan stay together even when the
        # opposite shuffle uses an unrelated hash function.
        keys = storage_scan_keys(scan, table) if stage.source_storage == "column" else ()
        storage_hash = "MODULO_N" if table.modulo_column_shards else "ColumnShardHashV1"
        if keys and stage.id not in self.shard_routers:
            self.shard_routers[stage.id] = Router(self.router.script)

        def source_partition(relation: Relation, task_index: int) -> Relation:
            rows = []
            for slot, row in enumerate(relation.rows):
                if keys:
                    task = self.shard_routers[stage.id].key_task(storage_hash, keys, row)
                else:
                    task = self.router.source_task(scan.table, slot)
                belongs = smt.not_(task) if task_index == 0 else task
                rows.append(
                    Row(
                        smt.and_(row.present, belongs),
                        row.values,
                        row.occurrence,
                        row.partition_facts
                        | frozenset((PartitionFact(task, task_index == 1),)),
                    )
                )
            return Relation(
                relation.columns,
                tuple(rows),
                sequence=relation.sequence,
                order=relation.order,
                ordinals=relation.ordinals,
                null_safe_unique_key=stored_key or relation.null_safe_unique_key,
                task_partition_key=stored_key,
            )

        scan_partitions = tuple(
            map_family(
                raw_scan,
                lambda relation, task=task: source_partition(relation, task),
            )
            for task in range(TASKS)
        )
        items_limit = scan.task_items_limit
        if items_limit is not None:
            scan_partitions = tuple(
                limit_family(
                    partition,
                    items_limit,
                    None,
                    self.scalar.script,
                    f"{self.choice_scope}stage:{stage.id}:task:{task}:scan:{scan.id}:pushed_limit",
                )
                for task, partition in enumerate(scan_partitions)
            )
        evaluators = tuple(
            RelationEvaluator(
                self.snapshot,
                self.database,
                self.scalar,
                node_overrides={scan.id: partition},
                choice_scope=f"{self.choice_scope}stage:{stage.id}:task:{task}",
                defer_pushed_limits=True,
                node_observer=self.node_observer,
                project_input_observer=self.project_input_observer,
                _context=self._context,
            )
            for task, partition in enumerate(scan_partitions)
        )
        return {
            output.index: Partitions(
                tuple(task_evaluator.node(output.node) for task_evaluator in evaluators)
            )
            for output in stage.outputs
        }

    def _connect(
        self,
        edge: StageEdge,
        source: Partitions,
        tasks: int,
        parallel_offset: int,
    ) -> Partitions:
        if edge.preserves_task_index:
            if len(source.relations) != tasks:
                raise StageError("map connection cannot change task count")
            return source
        if edge.kind == "broadcast":
            family = _gather(
                source.relations,
                compact_exclusive_task_copies=True,
            )
            return Partitions(tuple(family for _ in range(tasks)))
        if edge.kind == "hash_shuffle":
            family = _gather(
                source.relations,
                compact_exclusive_task_copy_cell_limit=(
                    MAX_EXPLICIT_HASH_SHUFFLE_COPY_CELLS
                ),
            )
            if tasks == 1:
                return Partitions((family,))
            if tasks != TASKS:
                raise StageError("hash shuffle exceeds the two-task bound")
            router = self.shuffle_routers.get(edge.id, self.router)

            def hash_partition(relation: Relation, task_index: int) -> Relation:
                rows = []
                for row in relation.rows:
                    task = router.hash_task(edge, row)
                    belongs = smt.not_(task) if task_index == 0 else task
                    rows.append(
                        Row(
                            smt.and_(row.present, belongs),
                            row.values,
                            row.occurrence,
                            row.partition_facts
                            | frozenset((PartitionFact(task, task_index == 1),)),
                        )
                    )
                return Relation(
                    relation.columns,
                    tuple(rows),
                    sequence=relation.sequence,
                    order=relation.order,
                    ordinals=relation.ordinals,
                    null_safe_unique_key=relation.null_safe_unique_key,
                    task_partition_key=frozenset(edge.keys),
                )

            return Partitions(
                tuple(
                    map_family(
                        family,
                        lambda relation, task=task: hash_partition(relation, task),
                    )
                    for task in range(tasks)
                )
            )
        if edge.kind == "union_all" and not edge.parallel:
            if tasks != 1:
                raise StageError("serial union-all requires one consumer task")
            return Partitions((_gather(source.relations),))
        if edge.kind == "union_all" and edge.parallel:
            if tasks not in {1, TASKS}:
                raise StageError("parallel union-all exceeds the two-task bound")
            columns = source.relations[0].columns
            partitions: list[RelationFamily | None] = [None] * tasks
            for producer_task, family in enumerate(source.relations):
                if family.columns != columns:
                    raise StageError("connection input schemas differ")
                target = (parallel_offset + producer_task) % tasks
                current = partitions[target]
                partitions[target] = (
                    family if current is None else _gather((current, family))
                )
            return Partitions(tuple(
                family if family is not None else single(Relation(columns, ()))
                for family in partitions
            ))
        if edge.kind == "merge":
            if tasks != 1:
                raise StageError("merge connection requires one consumer task")
            families = tuple(_pad_merge_alternatives(family, self.scalar) for family in source.relations)
            columns = families[0].columns

            def merge_inputs(relations: tuple[Relation, ...]) -> Relation:
                for relation in relations:
                    _require_merge_order(relation, edge)
                return Relation(
                    columns,
                    tuple(row for relation in relations for row in relation.rows),
                    ordinals=tuple(
                        ordinal
                        for relation in relations
                        for ordinal in _sequence_ordinals(relation)
                    ),
                    null_safe_unique_key=_gathered_unique_key(relations),
                )

            groups = []
            next_index = 0
            for family in families:
                size = len(family.outcomes[0].relation.rows)
                groups.append(tuple(range(next_index, next_index + size)))
                next_index += size
            gathered = combine_families(families, merge_inputs)
            return Partitions((
                merge_family(
                    gathered,
                    edge.order,
                    tuple(groups),
                    self.scalar.script,
                    f"{self.choice_scope}merge:{edge.id}",
                ),
            ))
        raise AssertionError(f"unknown connection kind {edge.kind!r}")


def _pad_merge_alternatives(family: RelationFamily, scalar: ScalarEncoder) -> RelationFamily:
    """Give each producer a fixed slot interval without inventing a row.

    Alternatives can have different physical tuple lengths after exact local
    compaction. Absent tail slots make producer ownership independent of that
    choice; every present row keeps its original ordinal, payload and errors.
    Fixed-shape families are returned unchanged.
    """
    size = max(len(outcome.relation.rows) for outcome in family.outcomes)
    if all(len(outcome.relation.rows) == size for outcome in family.outcomes):
        return family
    absent = Row(smt.FALSE, {column.name: scalar.null(column.type) for column in family.columns})

    def pad(relation: Relation) -> Relation:
        count = size - len(relation.rows)
        return replace(
            relation,
            rows=relation.rows + (absent,) * count,
            ordinals=None if relation.ordinals is None else relation.ordinals + (smt.ZERO,) * count,
        )

    return map_family(family, pad)


def _gathered_unique_key(
    relations: tuple[Relation, ...],
) -> frozenset[str] | None:
    """Promote a local key only when task routing makes it globally unique."""

    if not relations:
        return None
    key = relations[0].null_safe_unique_key
    if key is None or any(
        relation.null_safe_unique_key != key
        for relation in relations[1:]
    ):
        return None
    if len(relations) == 1:
        return key
    partition = relations[0].task_partition_key
    if partition is None or any(
        relation.task_partition_key != partition
        for relation in relations[1:]
    ):
        return None
    return key if partition <= key else None


def _gather(
    families: tuple[RelationFamily, ...],
    *,
    compact_exclusive_task_copies: bool = False,
    compact_exclusive_task_copy_cell_limit: int | None = None,
) -> RelationFamily:
    """Gather task bags with an exact task-copy representation choice.

    Broadcast compacts every exclusive occurrence before fan-out.  HashShuffle
    compacts only when the explicit transported payload exceeds its audited
    cell limit.  Other gathers keep small differing states explicit because
    that is usually the simpler SMT shape.  All choices denote the same bag.
    """

    if not families:
        raise StageError("connection has no producer tasks")
    columns = families[0].columns
    if any(family.columns != columns for family in families[1:]):
        raise StageError("connection input schemas differ")

    def gather(relations: tuple[Relation, ...]) -> Relation:
        if len(relations) == 1:
            relation = relations[0]
            return Relation(
                columns,
                relation.rows,
                sequence=relation.sequence,
                order=relation.order,
                ordinals=relation.ordinals,
                present_prefix=relation.present_prefix,
                null_safe_unique_key=_gathered_unique_key(relations),
            )
        rows = tuple(row for relation in relations for row in relation.rows)
        return Relation(
            columns,
            _compact_exclusive_rows(
                rows,
                columns,
                merge_conditional_values=(
                    compact_exclusive_task_copies
                    or len(rows) > MAX_EXPLICIT_TASK_COPY_ROWS
                    or (
                        compact_exclusive_task_copy_cell_limit is not None
                        and len(rows) * len(columns)
                        > compact_exclusive_task_copy_cell_limit
                    )
                    or _copies_may_exhaust_decimal_headroom(rows, columns)
                ),
            ),
            null_safe_unique_key=_gathered_unique_key(relations),
        )

    return combine_families(families, gather)


def _copies_may_exhaust_decimal_headroom(rows: tuple[Row, ...], columns: tuple[Column, ...]) -> bool:
    """Prefer fewer slots when counting both task copies could block a SUM.

    This only selects a representation. Compaction still has to establish
    pairwise exclusivity for every occurrence it merges.
    """
    return any(
        sum(aggregate.decimal_finite_abs_bound(row.values[column.name]) for row in rows) >= decimal.INF
        for column in columns if decimal.is_type(column.type)
    )


def _compact_exclusive_rows(
    rows: tuple[Row, ...],
    columns: tuple[Column, ...],
    *,
    merge_conditional_values: bool = True,
) -> tuple[Row, ...]:
    """Coalesce task copies only when routing proves pairwise exclusivity.

    Broadcast copies have no contradictory partition fact and therefore retain
    their SQL bag multiplicity.  Source and hash partitions carry opposite facts,
    so gathering them can recover one logical occurrence without duplicating a
    guarded slot for every task.  Equal values always compact.  Small differing
    task-local states may remain explicit because their simpler aggregate terms
    are substantially easier for the quantifier-free solver; both shapes denote
    the same exact bag.
    """

    groups: list[list[Row]] = []
    by_occurrence: dict[Occurrence, list[list[Row]]] = {}
    for row in rows:
        if row.occurrence is None:
            groups.append([row])
            continue
        candidates = by_occurrence.setdefault(row.occurrence, [])
        for group in candidates:
            if all(_partition_exclusive(row, other) for other in group) and (
                merge_conditional_values
                or all(_same_values(row, other, columns) for other in group)
            ):
                group.append(row)
                break
        else:
            group = [row]
            candidates.append(group)
            groups.append(group)

    return tuple(_merge_exclusive_rows(group, columns) for group in groups)


def _partition_exclusive(left: Row, right: Row) -> bool:
    return any(
        left_fact.term == right_fact.term
        and left_fact.value != right_fact.value
        for left_fact in left.partition_facts
        for right_fact in right.partition_facts
    )


def _same_values(
    left: Row,
    right: Row,
    columns: tuple[Column, ...],
) -> bool:
    return all(
        left.values[column.name].type == right.values[column.name].type
        and left.values[column.name].is_null == right.values[column.name].is_null
        and left.values[column.name].value == right.values[column.name].value
        and left.values[column.name].average_metadata
        == right.values[column.name].average_metadata
        and left.values[column.name].decimal_sum_state
        == right.values[column.name].decimal_sum_state
        and left.values[column.name].binary64_state
        == right.values[column.name].binary64_state
        for column in columns
    )


def _merge_exclusive_rows(rows: list[Row], columns: tuple[Column, ...]) -> Row:
    if len(rows) == 1:
        return rows[0]
    occurrence = rows[0].occurrence
    if occurrence is None or any(row.occurrence != occurrence for row in rows):
        raise StageError("exclusive row compaction mixed logical occurrences")
    if any(
        not _partition_exclusive(left, right)
        for index, left in enumerate(rows)
        for right in rows[index + 1 :]
    ):
        raise StageError("exclusive row compaction received overlapping task copies")

    try:
        values = {
            column.name: merge_exclusive_values(
                tuple(row.present for row in rows),
                tuple(row.values[column.name] for row in rows),
                nullable=column.nullable,
            )
            for column in columns
        }
    except ValueTransportError as error:
        raise StageError(str(error)) from error

    common_facts = set(rows[0].partition_facts)
    for row in rows[1:]:
        common_facts.intersection_update(row.partition_facts)
    return Row(
        smt.or_(*(row.present for row in rows)),
        values,
        occurrence,
        frozenset(common_facts),
    )


def _sequence_ordinals(relation: Relation) -> tuple[smt.Term, ...]:
    if not relation.sequence:
        raise StageError("merge producer is not a sequence")
    if relation.ordinals is not None:
        return relation.ordinals
    return tuple(smt.int_value(index) for index in range(len(relation.rows)))


def _require_merge_order(relation: Relation, edge: StageEdge) -> None:
    if not relation.sequence or relation.order is None:
        raise StageError(f"merge edge {edge.id!r} input is not ordered")
    # A lexicographic producer order also sorts every leading prefix.
    # Preserve the producer ordinals within each stream. Only the Merge
    # keys compare rows from different streams.
    if len(relation.order) < len(edge.order):
        raise StageError(f"merge edge {edge.id!r} input order arity differs")
    columns = {column.name: column for column in relation.columns}
    for item in relation.order + edge.order:
        column = columns.get(item.column)
        if column is None:
            raise StageError(f"merge edge {edge.id!r} input order columns differ")
        if column.type == DOUBLE:
            if (
                item.comparison != BINARY64_ORDER_COMPARISON
                and (
                    item.comparison != INTEGRAL_AVG_RANK_COMPARISON
                    or not column.integral_avg_rank
                )
            ):
                raise StageError(
                    f"merge edge {edge.id!r} Double order requires a "
                    "binary64 comparison or certified integral AVG comparison"
                )
        elif item.comparison is not None:
            raise StageError(
                f"merge edge {edge.id!r} comparison tag requires Double"
            )
    for actual, expected in zip(relation.order, edge.order):
        if (
            actual.ascending != expected.ascending
            or actual.nulls_first != expected.nulls_first
            or actual.comparison != expected.comparison
        ):
            raise StageError(f"merge edge {edge.id!r} input order differs")
        if actual.column == expected.column:
            continue
        if any(
            actual.column not in row.values or expected.column not in row.values
            for row in relation.rows
        ):
            raise StageError(f"merge edge {edge.id!r} input order columns differ")
        if any(
            row.values[actual.column] != row.values[expected.column]
            for row in relation.rows
        ):
            raise StageError(f"merge edge {edge.id!r} input order columns differ")
