"""Immutable semantic IR and public admission entry points.

JSON and native captures use parse_snapshot_with_schemas. Direct typed
plans enter through validate_snapshot. Every path checks the same facts
before any proof can consume them.
"""

from __future__ import annotations

from dataclasses import dataclass, replace
from pathlib import Path
from types import MappingProxyType
from typing import Any, Iterator, Mapping, Sequence, TypeAlias

from . import decimal, join
from .json_input import JsonInputError, decode_json
from .list_parameters import LIST_TYPES
from .types import (
    BOOL, DATE, DATE_TIME_BOUNDS, DOUBLE, INTEGER_TYPES, OPAQUE_INPUT_TYPES, STRING_TYPES, TEXT_CONVERSIONS,
    TOTAL_TEXT_PREDICATES, UNICODE_TEXT, UTC_TYPES, integer_bounds, is_scalar_type, key_matches_itself, partition_reduction_type,
    scalar_kind, supports_parameter,
)
from .floating import SEMANTIC_MODE as BINARY64_SEMANTIC_MODE


FORMAT = "ydb-rbo-semantic-snapshot"
VERSION = 1
MAX_STATIC_IN_ITEMS = 512
MAX_BOUND_DEPTH = 64
MAX_EXPR_NODES = 1024
MAX_EXPR_DEPTH = 128
NATIVE_UDF_FINGERPRINT_PREFIX = "native-pure-udf-v1:"
# This namespace never denotes a total UDF. Admission must pair the two
# complete filter contexts before using a function for successful calls.
RE2_FILTER_PREFIX = "native-re2-filter-v1:"
OPAQUE_FINGERPRINT_PREFIX = "format:13:yql-opaque-v1;"
RESTRICTED_CONCAT_FINGERPRINT_PREFIX = (
    f"{OPAQUE_FINGERPRINT_PREFIX}node:8:callable;content:6:Concat;"
)
OPAQUE_DOUBLE_FINGERPRINT_PREFIX = "format:21:yql-passive-double-v1;"
JOIN_KINDS = frozenset(join.SHAPES)
STAGE_CONNECTION_FIELDS = MappingProxyType({
    "map": frozenset(),
    "stream_lookup": frozenset(),
    "broadcast": frozenset(),
    "hash_shuffle": frozenset({"keys", "hash_function", "use_spilling"}),
    "union_all": frozenset({"parallel"}),
    "merge": frozenset({"order"}),
})
STAGE_CONNECTION_KINDS = frozenset(STAGE_CONNECTION_FIELDS)
HASH_FUNCTIONS = frozenset({"HashV1", "HashV2", "ColumnShardHashV1"})
OPERATOR_PHASES = frozenset({"undefined", "intermediate", "final"})
INTEGRAL_AVG_RANK_COMPARISON = "integral_avg_rank_v1"
DECIMAL_KEY_ORDERS = frozenset({"decimal_row_lt", "decimal_column_lt"})
DOUBLE_TESTS = frozenset({"is_nan_double", "is_inf_double", "is_finite_double"})
DOUBLE_UNARY = DOUBLE_TESTS | {
    "negate_double", "abs_double", "sqrt_double", "floor_double", "ceil_double", "trunc_double",
}
BINARY64_ORDER_COMPARISON = "binary64_total_v1"
WHOLE_PARTITION_DECIMAL_SUM_TYPE = "Decimal(35,2)"
WINDOW_RANK_ORDER_TYPE = "Decimal(15,4)"
WINDOW_RANK_RESULT_TYPE = "Uint64"
WINDOW_RANK_FRAME = "rows_unbounded_preceding_current_row"
MAX_WINDOW_RANKS_PER_PROJECT = 2
MAX_WINDOW_RANKS_PER_SNAPSHOT = 6
MAX_WHOLE_PARTITION_WINDOWS_PER_SNAPSHOT = 3
WINDOW_RANKING_KINDS = frozenset({"window_rank", "window_dense_rank", "window_row_number"})
WINDOW_FRAME_KINDS = frozenset("window_frame_" + name for name in ("count", "min", "max", "sum", "avg"))
WINDOW_ORDERED_KINDS = WINDOW_RANKING_KINDS | WINDOW_FRAME_KINDS
WINDOW_ROWS_KINDS = frozenset({"window_rows_sum", "window_rows_max"})
WINDOW_PARTITION_KINDS = frozenset({"window_sum", "window_avg", "window_count", "window_min", "window_max"})
WINDOW_KINDS = WINDOW_ORDERED_KINDS | WINDOW_ROWS_KINDS | WINDOW_PARTITION_KINDS
WINDOW_PEER_ORDER_KINDS = WINDOW_ROWS_KINDS | {"window_row_number"}
WINDOW_ROWS_PARTITION_TYPE = "Int64"
WINDOW_ROWS_ORDER_TYPE = DATE
Q51_PRICE_TYPE = "Decimal(7,2)"
MAX_WINDOW_ROWS_PER_PROJECT = 2
MAX_WINDOW_ROWS_PROJECTS_PER_SNAPSHOT = 3
MAX_WINDOW_ROWS_PER_SNAPSHOT = 4
Q51_WINDOW_NAMES = tuple(
    f"_yql_anonymous_window{index}"
    for index in range(MAX_WINDOW_ROWS_PER_SNAPSHOT)
)


class SnapshotError(ValueError):
    """The snapshot is malformed or uses unsupported version-one semantics."""


def decode_table_identity(identity: str) -> dict[str, str]:
    """Read the byte-length-prefixed fields written by the native catalog."""
    try:
        data = identity.encode("utf-8", errors="strict")
    except UnicodeError as error:
        raise ValueError("table identity is not valid UTF-8") from error
    offset = 0
    values: dict[str, str] = {}
    for field in ("cluster", "path", "path_id", "sys_view", "version"):
        prefix = field.encode("ascii") + b":"
        if not data.startswith(prefix, offset):
            raise ValueError(f"malformed table identity: expected field {field!r}")
        offset += len(prefix)
        delimiter = data.find(b":", offset)
        if delimiter < 0:
            raise ValueError("malformed table identity length")
        raw_length = data[offset:delimiter]
        if not raw_length.isdigit() or (
            len(raw_length) > 1 and raw_length.startswith(b"0")
        ):
            raise ValueError("table identity has a non-canonical byte length")
        length = int(raw_length)
        offset = delimiter + 1
        end = offset + length
        if end > len(data) or data[end : end + 1] != b";":
            raise ValueError(f"malformed table identity value for {field!r}")
        try:
            values[field] = data[offset:end].decode("utf-8", errors="strict")
        except UnicodeError as error:
            raise ValueError(f"table identity field {field!r} is not UTF-8") from error
        offset = end + 1
    if offset != len(data):
        raise ValueError("table identity has trailing bytes")
    return values


@dataclass(frozen=True, slots=True)
class ValueType:
    name: str
    nullable: bool


@dataclass(frozen=True, slots=True)
class Column:
    name: str
    type: str
    nullable: bool
    integral_avg_rank: bool = False

    @property
    def value_type(self) -> ValueType:
        return ValueType(self.type, self.nullable)


@dataclass(frozen=True, slots=True)
class Table:
    name: str
    columns: tuple[Column, ...]
    unique_keys: tuple[UniqueKey, ...]
    # Ordinary synchronous index: exact same-name projection of base rows.
    derived_from: str | None = None
    # Absent in legacy snapshots: no physical key identity may be inferred.
    primary_key: tuple[str, ...] | None = None
    uniform_column_shard_keys: tuple[str, ...] = ()

    def column_map(self) -> dict[str, Column]:
        return {column.name: column for column in self.columns}


@dataclass(frozen=True, slots=True)
class UniqueKey:
    columns: tuple[str, ...]
    nulls_distinct: bool


@dataclass(frozen=True, slots=True)
class WindowFrame:
    """Inclusive offsets in ORDER BY direction. Negative means preceding."""

    unit: str
    start: int | None
    end: int | None

    def valid(self) -> bool:
        # The physical builder emits Int32 distances for finite RANGE
        # bounds and unsigned row counts for ROWS.
        limit = 1 << (31 if self.unit == "range" else 63)
        return (self.unit in ("rows", "range")
                and all(n is None or type(n) is int and abs(n) < limit for n in (self.start, self.end))
                and (self.start is None or self.end is None or self.start <= self.end))

    @property
    def uses_key_distance(self) -> bool:
        return self.unit == "range" and (self.start not in (0, None) or self.end not in (0, None))

    def result_type(self, function: str, dtype: str, nullable: bool) -> tuple[str, bool] | None:
        # A frame excluding its center can be empty even on required inputs.
        empty = (self.start or 0) > 0 or (self.end or 0) < 0
        result = partition_reduction_type(function, dtype, nullable, explicit_frame=True)
        if result is None or function == "count":
            return result
        return result[0], result[1] or empty


@dataclass(frozen=True, slots=True)
class Expr:
    kind: str
    args: tuple[Expr, ...] = ()
    column: str | None = None
    depth: int | None = None
    value: bool | int | str | decimal.Literal | None = None
    result_type: str | None = None
    nullable: bool | None = None
    fingerprint: str | None = None
    null_safe: bool = False
    source_type: str | None = None
    window_input: str | None = None
    # An empty tuple denotes a whole-relation partition.
    partition_by: tuple[str, ...] | None = None
    # Ordered Rank is deliberately separate from the aggregate-window subset.
    # The source name and local definition order prevent two transported calls
    # from being mistaken for independent copies of one definition.
    window_name: str | None = None
    execution_order: int | None = None
    order_by: tuple[SortOrder, ...] | None = None
    window_frame: str | WindowFrame | None = None
    parameter: str | None = None
    parameter_type: str | None = None
    ansi: bool | None = None


def column_scan_limit(requested: int) -> int | None:
    """ColumnShard narrows ItemsLimit to Uint32 and interprets zero as no limit."""
    # TEvKqpScan -> TScannerConstructorContext -> TReadMetadataBase::SetRequestedLimit.
    return (requested % (1 << 32)) or None


@dataclass(frozen=True, slots=True)
class ScanColumn:
    source: str
    output: str


@dataclass(frozen=True, slots=True)
class Scan:
    id: str
    table: str
    columns: tuple[ScanColumn, ...]
    predicate: Expr | None
    pushed_limit: Expr | None
    # Physical inputs available only while evaluating the pushed predicate.
    predicate_columns: tuple[ScanColumn, ...] = ()
    storage: str | None = None
    # Evaluated once, independently of the table contents and row predicate.
    open_error: Expr | None = None
    # A failing filter initializer runs only when a full read delivers data.
    error_on_nonempty: bool = False

    @property
    def can_fail(self) -> bool:
        return self.open_error is not None or self.error_on_nonempty

    @property
    def can_summarize_as_bag(self) -> bool:
        """A scan signature describes fields and a predicate only.

        A cutoff selects particular occurrences. Opening the scan or
        receiving its first batch can fail even if no rows pass a filter.
        Both observations need the row evaluator.
        """
        return self.pushed_limit is None and not self.can_fail

    @property
    def task_items_limit(self) -> Expr | None:
        # The row source passes the full Uint64 limit and sets SequentialInFlight
        # to one, so the task consumes one prefix across its assigned shards.
        if self.storage == "row":
            return self.pushed_limit
        if self.pushed_limit is None:
            return None
        count = column_scan_limit(self.pushed_limit.value)
        return replace(self.pushed_limit, value=count) if count is not None else None


@dataclass(frozen=True, slots=True)
class LookupKey:
    input: str
    source: str


@dataclass(frozen=True, slots=True)
class PointLookup:
    """LookupRows with the complete physical key; NULL matches physical NULL."""
    id: str
    input: str
    table: str
    keys: tuple[LookupKey, ...]
    columns: tuple[ScanColumn, ...]


@dataclass(frozen=True, slots=True)
class EmptySource:
    id: str


@dataclass(frozen=True, slots=True)
class Projection:
    output: str
    expression: Expr
    error_on_null: bool = False
    # A mandatory bounded-totality obligation, never an assumed non-NULL fact.
    require_total: bool = False
    # A physical Uint64 count that must be proved <= 1 on every reachable input
    # before an exact native Ensure(value, count <= 1, literal-message) is erased.
    require_at_most_one: str | None = None


@dataclass(frozen=True, slots=True)
class Project:
    id: str
    input: str
    columns: tuple[Projection, ...]
    ordered: bool
    logical_window: bool = False


@dataclass(frozen=True, slots=True)
class Filter:
    id: str
    input: str
    predicate: Expr


@dataclass(frozen=True, slots=True)
class OuterBind:
    """One typed outer value injected into a correlated subplan invocation."""

    id: str
    input: str
    dependency: str
    type: str
    nullable: bool
    output: str | None = None

    @property
    def local_column(self) -> str:
        return self.dependency if self.output is None else self.output


@dataclass(frozen=True, slots=True)
class LateralApply:
    """Evaluate the right relation once per present left row."""
    id: str
    left: str
    right: str
    # (OuterBind node ID, domain column supplying its value)
    bindings: tuple[tuple[str, str], ...]


@dataclass(frozen=True, slots=True)
class Limit:
    id: str
    input: str
    count: Expr
    offset: Expr | None
    phase: str
    ensure_at_most_one: bool = False


@dataclass(frozen=True, slots=True)
class SortOrder:
    column: str
    ascending: bool
    nulls_first: bool
    comparison: str | None = None


@dataclass(frozen=True, slots=True)
class Sort:
    id: str
    input: str
    order: tuple[SortOrder, ...]
    limit: Expr | None
    phase: str


@dataclass(frozen=True, slots=True)
class AverageStateType:
    """Physical AVG accumulator hidden by the logical RBO IU type."""

    sum_type: str
    count_type: str
    nullable: bool
    kind: str = "decimal"
    source_type: str | None = None
    exact_when_count_at_most: int | None = None


INTEGRAL_DOUBLE_AVERAGE_STATE = AverageStateType(
    sum_type=DOUBLE,
    count_type="Uint64",
    nullable=True,
    kind="integral_double_v1",
    source_type="Int64",
    exact_when_count_at_most=2,
)


def binary64_average_state(nullable: bool) -> AverageStateType:
    """A Double input has no integer range or two-value exactness guarantee."""
    return AverageStateType(DOUBLE, "Uint64", nullable, "binary64_average_v1", DOUBLE)


@dataclass(frozen=True, slots=True)
class VarianceStateType:
    """Literal Welford physical tuple; its count is Double, not Uint64."""

    source_type: str
    nullable: bool
    kind: str = "binary64_variance_v1"
    mean_type: str = DOUBLE
    count_type: str = DOUBLE
    m2_type: str = DOUBLE


# A state descriptor is mandatory for these reductions and forbidden
# for every other function, in both semantic snapshots and typed plans.
AGGREGATE_STATES = MappingProxyType({"avg": AverageStateType, "stddev_samp": VarianceStateType})
AGGREGATE_FUNCTIONS = frozenset({"count", "distinct", "max", "min", "some", "sum", *AGGREGATE_STATES})


@dataclass(frozen=True, slots=True)
class AggregateTrait:
    input: str
    function: str
    output: str
    output_type: str
    output_nullable: bool
    distinct: bool
    unwrap: bool
    state: AverageStateType | VarianceStateType | None = None

    @property
    def integral_average(self) -> bool:
        return (self.function == "avg" and isinstance(self.state, AverageStateType)
                and self.state.kind == INTEGRAL_DOUBLE_AVERAGE_STATE.kind)

    @property
    def binary64_average(self) -> bool:
        return (self.function == "avg" and isinstance(self.state, AverageStateType)
                and self.state.kind == "binary64_average_v1")

    @property
    def binary64_reduction(self) -> bool:
        """A reduction of raw Double payloads, excluding Welford states."""
        return self.binary64_average or (self.function in {"sum", "min", "max"} and self.output_type == DOUBLE)

    @property
    def interval_sum(self) -> bool:
        return self.function == "sum" and self.output_type == "Interval"

    @property
    def uses_floating_schedule(self) -> bool:
        return self.binary64_reduction or self.function == "stddev_samp"


@dataclass(frozen=True, slots=True)
class Aggregate:
    id: str
    input: str
    keys: tuple[str, ...]
    aggregates: tuple[AggregateTrait, ...]
    phase: str
    distinct_all: bool

    @property
    def uses_floating_schedule(self) -> bool:
        return any(t.uses_floating_schedule for t in self.aggregates)

    @property
    def may_flush(self) -> bool:
        """One partial per nonempty (key, epoch), even with no visible keys."""
        return self.phase == "intermediate" and self.uses_floating_schedule

    @property
    def at_most_one_row_per_task(self) -> bool:
        return not self.keys and not self.distinct_all and not self.may_flush


@dataclass(frozen=True, slots=True)
class JoinKey:
    left: str
    right: str
    equal_nulls: bool = False
    # Derived from the staged join and the checked input types. Keep it
    # when a proof erases routing or reverses the two inputs. The wire
    # format cannot assert that a logical equality matches Decimal NaN.
    equal_nan: bool = False

    @property
    def sql_equality(self) -> bool:
        return not self.equal_nulls and not self.equal_nan

    def matches_copy(self, column: Column, *, present: bool = False) -> bool:
        """Can this comparison reattach a value to an exact copy of itself?"""
        nullable = column.nullable and not present
        if self.equal_nan:
            return not nullable and decimal.is_type(column.type)
        return key_matches_itself(column.type, nullable, equal_nulls=self.equal_nulls)


@dataclass(frozen=True, slots=True)
class Join:
    id: str
    left: str
    right: str
    kind: str
    keys: tuple[JoinKey, ...]
    predicate: Expr


@dataclass(frozen=True, slots=True)
class MarkJoin:
    """One occurrence per left row, with the SQL result of IN or EXISTS.

    Group keys restrict the right rows considered for a left row. Mark
    keys compare the candidate tuple. An empty tuple tests existence.
    """

    id: str
    left: str
    right: str
    keys: tuple[JoinKey, ...]
    mark_keys: tuple[JoinKey, ...]
    output: str


@dataclass(frozen=True, slots=True)
class UnionInput:
    node: str
    columns: tuple[str, ...]


@dataclass(frozen=True, slots=True)
class UnionAll:
    id: str
    inputs: tuple[UnionInput, ...]
    output: tuple[str, ...]
    ordered: bool


PlanNode: TypeAlias = (
    EmptySource
    | Scan
    | PointLookup
    | Project
    | Filter
    | OuterBind
    | LateralApply
    | Limit
    | Sort
    | Aggregate
    | Join
    | MarkJoin
    | UnionAll
)


@dataclass(frozen=True, slots=True)
class SubplanOutput:
    column: str
    type: str
    nullable: bool


@dataclass(frozen=True, slots=True)
class ScalarSubplan:
    """One exact scalar binding captured outside ordinary relational edges."""

    binding: str
    root: str
    output: SubplanOutput
    consumers: tuple[str, ...]
    dependencies: tuple[str, ...] = ()


@dataclass(frozen=True, slots=True)
class ExistsSubplan:
    """Existence in a closed input, lifted predicate, or parameterized body."""

    binding: str
    root: str
    predicate: Expr | None
    dependencies: tuple[str, ...]
    consumers: tuple[str, ...]
    bound_body: bool = False


@dataclass(frozen=True, slots=True)
class InSubplan:
    """SQL membership over the inner rows selected for each consumer row."""

    binding: str
    root: str
    lookup: SubplanOutput
    output: SubplanOutput
    consumers: tuple[str, ...]
    nullable: bool = False
    dependencies: tuple[str, ...] = ()
    predicate: Expr | None = None
    element: Expr | None = None
    bound_body: bool = False


Subplan: TypeAlias = ScalarSubplan | ExistsSubplan | InSubplan


def has_bound_body(subplan: Subplan) -> bool:
    """Whether the relational root itself needs the current outer row."""
    return bool(subplan.dependencies) if isinstance(subplan, ScalarSubplan) else subplan.bound_body


@dataclass(frozen=True, slots=True)
class Plan:
    nodes: tuple[PlanNode, ...]
    root: str
    output: tuple[str, ...]
    subplans: tuple[Subplan, ...]

    def node_map(self) -> dict[str, PlanNode]:
        return {node.id: node for node in self.nodes}


@dataclass(frozen=True, slots=True)
class StageOutput:
    index: int
    node: str


@dataclass(frozen=True, slots=True)
class Stage:
    id: str
    nodes: tuple[str, ...]
    inputs: tuple[str, ...]
    outputs: tuple[StageOutput, ...]
    source_storage: str | None


@dataclass(frozen=True, slots=True)
class StageEdge:
    id: str
    producer: str
    consumer: str
    occurrence: int
    producer_output: int
    consumer_input: int
    kind: str
    keys: tuple[str, ...] = ()
    hash_function: str | None = None
    use_spilling: bool | None = None
    parallel: bool | None = None
    order: tuple[SortOrder, ...] = ()


@dataclass(frozen=True, slots=True)
class StageGraph:
    root_stage: str
    stages: tuple[Stage, ...]
    edges: tuple[StageEdge, ...]
    # Native implementation selection is absent from semantic v1 JSON.
    # Only the native adapter can supply evidence for block join demand.
    native_block_joins: frozenset[str] = frozenset()

    def stage_map(self) -> dict[str, Stage]:
        return {stage.id: stage for stage in self.stages}


@dataclass(frozen=True, slots=True)
class ResultObservation:
    """Original logical result interface when no full anchor plan is available.

    Check this interface independently. Equality with a valid snapshot is
    insufficient because Python equates integer flags with Booleans.
    """

    tables: tuple[Table, ...]
    output: tuple[Column, ...]
    ordered: bool
    parameters: Mapping[str, ValueType]
    semantic_mode: str | None

    def __post_init__(self) -> None:
        _bool(self.ordered, "observation.ordered")
        validate_catalog(self.tables, binary64_mode=uses_binary64(self.semantic_mode))
        if not isinstance(self.output, tuple) or not self.output:
            _fail("observation.output", "expected a nonempty tuple of columns")
        for column in self.output:
            if not isinstance(column, Column):
                _fail("observation.output", "expected a result column")
            _string(column.name, "observation.output.name")
            if not isinstance(column.type, str) or not is_scalar_type(column.type):
                _fail("observation.output", f"unsupported result type {column.type!r}")
            _bool(column.nullable, "observation.output.nullable")
            _bool(column.integral_avg_rank, "observation.output.integral_avg_rank")
        _unique([column.name for column in self.output], "observation.output")
        if not isinstance(self.parameters, Mapping):
            _fail("observation.parameters", "expected a parameter map")
        parameters = dict(self.parameters)
        for name, value_type in parameters.items():
            _validate_parameter(name, value_type)
        object.__setattr__(self, "parameters", MappingProxyType(parameters))


@dataclass(frozen=True, slots=True)
class NativePartitionStep:
    """A whole-frame reduction or its one-match grouped join."""

    partition: tuple
    calls: tuple
    # Keep the original frame and order together. None denotes a join.
    window: tuple | None
    # Scalar products replaced by the one-row, no-column relation in
    # this reduction's input. A change can affect reduction visitation.
    pruned: tuple[int, ...] = ()


@dataclass(frozen=True, slots=True)
class NativeWindowProgram:
    """Proof-only logical pipeline. Never parsed from a semantic snapshot."""

    observation: ResultObservation
    steps: tuple[tuple | NativePartitionStep, ...]
    assigned_count_join: bool = False

    @property
    def tables(self) -> tuple[Table, ...]:
        return self.observation.tables


@dataclass(frozen=True, slots=True)
class Snapshot:
    tables: tuple[Table, ...]
    plan: Plan
    stage_graph: StageGraph | None = None
    semantic_mode: str | None = None
    unordered_result: bool = False

    def table_map(self) -> dict[str, Table]:
        return {table.name: table for table in self.tables}

    @property
    def has_scan_error(self) -> bool:
        return any(isinstance(n, Scan) and n.can_fail for n in self.plan.nodes)

    @property
    def has_packed_decimal_key(self) -> bool:
        for node in self.plan.nodes:
            if isinstance(node, (Join, MarkJoin)) and any(k.equal_nan for k in node.keys):
                return True
            if isinstance(node, MarkJoin) and any(k.equal_nan for k in node.mark_keys):
                return True
        return False

    def output_schema(self) -> tuple[Column, ...]:
        schemas = validate_snapshot(self)
        root_schema = schemas[self.plan.root]
        return tuple(root_schema[name] for name in self.plan.output)


@dataclass(frozen=True, slots=True)
class RequiredGroupBound:
    """Upper bound needed on input occurrences per null-safe key."""

    input: str
    keys: tuple[str, ...]
    maximum: int
    reason: str
    # Only a COUNT guard can be studied under alternative evaluation
    # timings. A sort tie or an arithmetic capacity check cannot.
    guard_project: str | None = None
    # Only an arithmetic obligation on this exact producer can be
    # discharged by replaying the producer before a changed join.
    reduction: str | None = None


@dataclass(frozen=True, slots=True)
class NativeContextBoundary:
    """Require a contextual proof unless all specified group bounds are proved.

    An empty tuple means the boundary always requires native context.
    These obligations come only from the adapter, never from serialized IR.
    """

    snapshot: Snapshot
    reason: str
    group_bounds: tuple[RequiredGroupBound, ...] = ()

    @property
    def only_scalar_guards(self) -> bool:
        return bool(self.group_bounds) and all(
            limit.guard_project is not None and limit.maximum == 1 for limit in self.group_bounds)


@dataclass(frozen=True, slots=True)
class CheckedConcatCorridor:
    """One eager checked-Concat producer and its rootward row selectors."""

    producer: Project
    output: str
    selectors: tuple[Limit | Sort, ...]


def _fail(path: str, message: str) -> None:
    raise SnapshotError(f"{path}: {message}")


def _string(value: Any, path: str) -> str:
    if not isinstance(value, str) or not value:
        _fail(path, "expected a non-empty string")
    if not value.isascii():
        # A JSON escape can represent an unpaired surrogate even in a
        # well-formed UTF-8 file. Names must round-trip through the exporter.
        try:
            value.encode("utf-8")
        except UnicodeEncodeError:
            _fail(path, "expected valid Unicode")
    return value


def _bool(value: Any, path: str) -> bool:
    if not isinstance(value, bool):
        _fail(path, "expected a Boolean")
    return value


def _index(value: Any, path: str) -> int:
    if type(value) is not int or value < 0:
        _fail(path, "expected a non-negative integer")
    return value


def _unique(values: Sequence[str], path: str) -> None:
    seen: set[str] = set()
    for value in values:
        if value in seen:
            _fail(path, f"duplicate name {value!r}")
        seen.add(value)


def _validate_literal(value: Any, scalar_type: str, path: str) -> None:
    """Check decoded values too. Dataclass constructors can bypass the JSON reader."""
    if scalar_type == DOUBLE:
        if type(value) is not int or not 0 <= value < 1 << 64:
            _fail(path, "Double literal requires an unsigned 64-bit payload")
        return
    if decimal.is_type(scalar_type):
        if not isinstance(value, decimal.Literal):
            _fail(path, f"expected a decoded {scalar_type} literal")
        try:
            decimal.literal_code(value, scalar_type)
        except ValueError as error:
            _fail(path, str(error))
        return
    if scalar_type in INTEGER_TYPES:
        if not isinstance(value, int) or isinstance(value, bool):
            _fail(path, f"value does not have type {scalar_type!r}")
        bounds = integer_bounds(scalar_type)
        assert bounds is not None
        if bounds[0] <= value < bounds[1]:
            return
        _fail(
            path,
            f"{scalar_type} literal is outside "
            f"[{bounds[0]}, {bounds[1] - 1}]",
        )
    valid = (
        (scalar_type == BOOL and isinstance(value, bool))
        or (
            scalar_type in DATE_TIME_BOUNDS
            and type(value) is int
            and DATE_TIME_BOUNDS[scalar_type][0] <= value < DATE_TIME_BOUNDS[scalar_type][1]
        )
        or (scalar_type in STRING_TYPES and isinstance(value, str))
    )
    if not valid:
        _fail(path, f"value does not have type {scalar_type!r}")
    if scalar_type in STRING_TYPES:
        assert isinstance(value, str)
        try:
            value.encode("utf-8", errors="strict")
        except UnicodeEncodeError:
            _fail(path, f"{scalar_type} literal is not valid Unicode")


def _validate_limit_literal(expression: Expr, path: str) -> None:
    if (expression.kind != "literal" or expression.result_type != "Uint64"
            or expression.nullable is not False or expression.args):
        _fail(path, "expected a non-null Uint64 literal")
    _validate_literal(expression.value, "Uint64", path)


def parse_snapshot(value: Any) -> Snapshot:
    snapshot, _ = parse_snapshot_with_schemas(value)
    return snapshot


def parse_catalog(value: Any) -> tuple[Table, ...]:
    """Decode catalog syntax. Use validate_catalog to check storage facts in the selected mode."""
    from .snapshot_reader import read_catalog

    return read_catalog(value)


def parse_snapshot_with_schemas(value: Any) -> tuple[Snapshot, dict[str, dict[str, Column]]]:
    """The native adapter must compare its annotations with these very schemas."""
    from .snapshot_reader import _decode_snapshot

    return prepare_snapshot(_decode_snapshot(value))


def prepare_snapshot(snapshot: Snapshot) -> tuple[Snapshot, dict[str, dict[str, Column]]]:
    """Resolve physical key comparisons once their input types are known."""
    from .plan_schema import resolve_physical_keys

    schemas = validate_snapshot(snapshot)
    if snapshot.stage_graph is not None:
        snapshot = resolve_physical_keys(snapshot, schemas)
    return snapshot, schemas


def parse_snapshot_bytes(source: bytes, origin: str | Path = "snapshot") -> Snapshot:
    """Validate the exact bytes used for hashing, inspection or verification."""
    try:
        return parse_snapshot(decode_json(source))
    except JsonInputError as error:
        raise SnapshotError(f"{origin}: invalid JSON: {error}") from error
    except RecursionError as error:
        raise SnapshotError(f"{origin}: snapshot nesting exceeds the validation limit") from error


def load_snapshot(path: str | Path) -> Snapshot:
    return parse_snapshot_bytes(Path(path).read_bytes(), path)


def plan_node_inputs(node: PlanNode) -> tuple[str, ...]:
    if isinstance(node, (EmptySource, Scan)):
        return ()
    if isinstance(node, (Project, Filter, OuterBind, Limit, Sort, Aggregate, PointLookup)):
        return (node.input,)
    if isinstance(node, (Join, MarkJoin, LateralApply)):
        return (node.left, node.right)
    if isinstance(node, UnionAll):
        return tuple(item.node for item in node.inputs)
    raise AssertionError(f"unknown node class {type(node).__name__}")


def _plan_descendants(
    nodes: Mapping[str, PlanNode],
    root: str,
) -> frozenset[str]:
    reached: set[str] = set()
    pending = [root]
    while pending:
        node_id = pending.pop()
        if node_id in reached:
            continue
        reached.add(node_id)
        pending.extend(plan_node_inputs(nodes[node_id]))
    return frozenset(reached)


def _expression_kind_count(expression: Expr, kind: str) -> int:
    return int(expression.kind == kind) + sum(
        _expression_kind_count(argument, kind)
        for argument in expression.args
    )


def _checked_concat_count(expression: Expr) -> int:
    return _expression_kind_count(expression, "checked_concat")


def _node_expressions(node: PlanNode) -> tuple[Expr, ...]:
    if isinstance(node, Scan):
        return tuple(
            expression
            for expression in (node.predicate, node.pushed_limit, node.open_error)
            if expression is not None
        )
    if isinstance(node, Project):
        return tuple(column.expression for column in node.columns)
    if isinstance(node, Filter):
        return (node.predicate,)
    if isinstance(node, Limit):
        return tuple(
            expression
            for expression in (node.count, node.offset)
            if expression is not None
        )
    if isinstance(node, Sort):
        return () if node.limit is None else (node.limit,)
    if isinstance(node, Join):
        return (node.predicate,)
    return ()


def snapshot_expressions(snapshot: Snapshot) -> Iterator[Expr]:
    pending = [expression for node in snapshot.plan.nodes for expression in _node_expressions(node)]
    pending.extend(
        subplan.predicate for subplan in snapshot.plan.subplans
        if isinstance(subplan, (ExistsSubplan, InSubplan)) and subplan.predicate is not None
    )
    pending.extend(sub.element for sub in snapshot.plan.subplans if isinstance(sub, InSubplan) and sub.element is not None)
    while pending:
        expression = pending.pop()
        pending.extend(expression.args)
        yield expression


def _validate_parameter(name: str, declaration: ValueType) -> None:
    if not isinstance(name, str) or len(name) < 2 or not name.startswith("$"):
        _fail("snapshot.parameters", "only external SQL parameter names beginning with '$' are modeled")
    if not isinstance(declaration, ValueType) or not isinstance(declaration.name, str):
        _fail("snapshot.parameters", "expected a parameter type")
    _bool(declaration.nullable, "snapshot.parameters.nullable")
    if declaration.name in LIST_TYPES:
        if declaration.nullable:
            _fail("snapshot.parameters", "the list itself cannot be nullable")
    elif not supports_parameter(declaration.name):
        _fail("snapshot.parameters", f"unsupported query parameter type {declaration.name!r}")


def query_parameters(snapshot: Snapshot) -> dict[str, ValueType]:
    """All used query inputs, including parameters in pruned/unreachable nodes.

    Omission on one side is allowed: optimization can remove an unused input.
    A surviving name must always retain exactly the same declared scalar type.
    """
    result: dict[str, ValueType] = {}
    for expression in snapshot_expressions(snapshot):
        if expression.kind not in {"parameter", "in_parameter"}:
            continue
        name = expression.parameter
        scalar_type = expression.result_type
        if expression.kind == "in_parameter":
            if (not isinstance(expression.parameter_type, str) or expression.parameter_type not in LIST_TYPES
                    or len(expression.args) != 1 or type(expression.ansi) is not bool
                    or expression.result_type != BOOL or type(expression.nullable) is not bool):
                _fail("snapshot.parameters", "malformed IN parameter declaration")
            value_type = ValueType(expression.parameter_type, False)
        else:
            if not isinstance(scalar_type, str) or scalar_type in LIST_TYPES:
                _fail("snapshot.parameters", f"unsupported query parameter type {scalar_type!r}")
            if type(expression.nullable) is not bool or expression.args:
                _fail("snapshot.parameters", "parameter must be a typed leaf with exact nullability")
            value_type = ValueType(scalar_type, expression.nullable)
        _validate_parameter(name, value_type)
        previous = result.setdefault(name, value_type)
        if previous != value_type:
            _fail("snapshot.parameters", f"parameter {name!r} has inconsistent declared types")
    return result


def checked_concat_corridor(snapshot: Snapshot) -> CheckedConcatCorridor | None:
    """Validate and return the deliberately narrow eager checked-Concat path."""

    nodes = snapshot.plan.node_map()
    producers: list[tuple[Project, Projection]] = []
    for index, subplan in enumerate(snapshot.plan.subplans):
        if (
            isinstance(subplan, ExistsSubplan)
            and subplan.predicate is not None
            and _checked_concat_count(subplan.predicate)
        ):
            _fail(
                f"snapshot.plan.subplans[{index}].predicate",
                "checked_concat may appear only as a top-level Project expression",
            )
    for node in snapshot.plan.nodes:
        if isinstance(node, Project):
            for index, projection in enumerate(node.columns):
                count = _checked_concat_count(projection.expression)
                if not count:
                    continue
                if count != 1 or projection.expression.kind != "checked_concat":
                    _fail(
                        f"node {node.id!r}.columns[{index}].expression",
                        "checked_concat must be one complete top-level Project expression",
                    )
                producers.append((node, projection))
            continue
        if any(
            _checked_concat_count(expression)
            for expression in _node_expressions(node)
        ):
            _fail(
                f"node {node.id!r}",
                "checked_concat may appear only as a top-level Project expression",
            )

    if not producers:
        return None
    if len(producers) != 1:
        _fail(
            "snapshot.plan.nodes",
            "exactly one checked_concat Project expression is modeled",
        )
    producer, projection = producers[0]

    main_nodes = _plan_descendants(nodes, snapshot.plan.root)
    subplan_nodes = frozenset().union(
        *(
            _plan_descendants(nodes, subplan.root)
            for subplan in snapshot.plan.subplans
        )
    )
    if producer.id not in main_nodes or producer.id in subplan_nodes:
        _fail(
            f"node {producer.id!r}",
            "checked_concat must belong only to the main result plan",
        )

    consumers: dict[str, list[PlanNode]] = {
        node.id: [] for node in snapshot.plan.nodes
    }
    for consumer in snapshot.plan.nodes:
        for child in plan_node_inputs(consumer):
            consumers[child].append(consumer)

    final_stage_nodes = None
    merged_sort = None
    graph = snapshot.stage_graph
    if graph is not None:
        final_stage = graph.stage_map().get(graph.root_stage)
        if final_stage is None:
            _fail("snapshot.stage_graph", "unknown root stage")
        final_stage_nodes = frozenset(final_stage.nodes)
        if producer.id not in final_stage_nodes:
            direct = consumers[producer.id]
            if len(direct) == 1 and isinstance(direct[0], Sort) and direct[0].phase == "intermediate":
                sort = direct[0]
                sources = [s for s in graph.stages if producer.id in s.nodes and s.outputs == (StageOutput(0, sort.id),) and sort.id in s.nodes]
                if len(sources) == 1:
                    edges = [e for e in graph.edges if e.producer == sources[0].id]
                    if (len(edges) == 1 and edges[0].kind == "merge" and edges[0].order == sort.order and
                            edges[0].consumer == graph.root_stage and final_stage.inputs == (sort.id,)):
                        merged_sort = sort
            if merged_sort is None:
                _fail(f"node {producer.id!r}", "a staged checked_concat Project must belong to the final stage or feed a merged sort")

    current = producer
    current_outputs = {projection.output}
    selectors: list[Limit | Sort] = []
    while current.id != snapshot.plan.root:
        parents = consumers[current.id]
        if len(parents) != 1:
            _fail(
                f"node {current.id!r}",
                "checked_concat rootward dataflow must have exactly one consumer",
            )
        parent = parents[0]
        if final_stage_nodes is not None and parent is not merged_sort and (
            parent.id not in final_stage_nodes
            or not (isinstance(parent, Project) or (merged_sort is not None and isinstance(parent, Limit)))
            or isinstance(parent, Project) and any(
                column.expression.kind != "column"
                or column.error_on_null
                or column.require_total
                or column.require_at_most_one is not None
                for column in parent.columns
            )
        ):
            _fail(
                f"node {parent.id!r}",
                "staged checked_concat may cross only pure column Projects in the final stage",
            )
        if isinstance(parent, Project):
            transports = tuple(
                column
                for column in parent.columns
                if current_outputs.intersection(expression_columns(column.expression))
            )
            if (
                not transports
                or any(column.expression.kind != "column"
                       or column.expression.column not in current_outputs
                       for column in transports)
                or sum(column.output != column.expression.column for column in transports) > 1
            ):
                _fail(
                    f"node {parent.id!r}.columns",
                    "checked_concat may cross a Project only as one direct column transport "
                    "plus retained identity columns",
                )
            # Native Maps append a copy while retaining their input columns.
            # Audit every alias on later consumers, including retained originals.
            current_outputs = {column.output for column in transports}
        elif isinstance(parent, Sort):
            if any(item.column in current_outputs for item in parent.order):
                _fail(
                    f"node {parent.id!r}.order",
                    "checked_concat may not be consumed as a Sort key",
                )
            if parent.limit is not None:
                selectors.append(parent)
        elif isinstance(parent, Limit):
            if parent.offset is not None:
                _fail(
                    f"node {parent.id!r}.offset",
                    "checked_concat does not cross a rootward Limit with an offset",
                )
            if parent.ensure_at_most_one:
                _fail(
                    f"node {parent.id!r}",
                    "checked_concat does not cross an error-bearing Limit",
                )
            selectors.append(parent)
        else:
            _fail(
                f"node {parent.id!r}",
                "checked_concat rootward dataflow supports only direct Projects, "
                "Sort, and offset-free Limit",
            )
        current = parent

    if not current_outputs.intersection(snapshot.plan.output):
        _fail(
            "snapshot.plan.output",
            "the checked_concat output must be returned by the result root",
        )
    return CheckedConcatCorridor(
        producer,
        projection.output,
        tuple(selectors),
    )


def stage_input_slots(plan: Plan, stage: Stage) -> tuple[tuple[str, int, str], ...]:
    """Return (consumer node, child ordinal, producer node) for stage arguments."""

    members = set(stage.nodes)
    nodes = plan.node_map()
    return tuple(
        (node_id, child_index, child_id)
        for node_id in stage.nodes
        for child_index, child_id in enumerate(plan_node_inputs(nodes[node_id]))
        if child_id not in members
    )


def _shard_origin(stages, nodes, map_inputs, stage_id, path):
    """Trace executor task indices, without making claims about row values.

    A compute stage inherits TaskIndexByHash from its unique Map input.
    Fused scans have already been separated from their local consumer.
    The hash shortcut must independently check the lineage of every key.
    """
    for _ in range(len(stages)):
        stage = stages[stage_id]
        if stage.source_storage == "column":
            scans = [nodes[n] for n in stage.nodes if isinstance(nodes[n], Scan)]
            if len(scans) == 1 and scans[0].pushed_limit is None:
                return stage, scans[0]
            break
        if stage_id not in map_inputs:
            break
        stage_id = map_inputs[stage_id]
    _fail(path, "ColumnShardHashV1 requires a task-preserving Map path from a column-store scan")


def column_shard_routes(snapshot, schemas):
    """Map each storage shuffle to the particular scan assigning its destination tasks."""
    graph = snapshot.stage_graph
    if graph is None or not any(e.hash_function == "ColumnShardHashV1" for e in graph.edges):
        return {}
    stages, nodes, tables = graph.stage_map(), snapshot.plan.node_map(), snapshot.table_map()
    # Task-count validation has ruled out competing Map inputs.
    map_inputs = {e.consumer: e.producer for e in graph.edges if e.kind == "map"}
    routes = {}
    for edge in graph.edges:
        if edge.hash_function != "ColumnShardHashV1":
            continue
        path = f"edge {edge.id!r}"
        siblings = [e for e in graph.edges if e.consumer == edge.consumer and e.id != edge.id]
        if len(siblings) != 1 or siblings[0].kind != "map":
            _fail(path, "unsupported hash function ColumnShardHashV1 without a sibling scan Map")
        mapped = siblings[0]
        slots = stage_input_slots(snapshot.plan, stages[edge.consumer])
        join, ordinal, producer = slots[edge.consumer_input]
        other_join, other_ordinal, _ = slots[mapped.consumer_input]
        if other_join != join or not isinstance(nodes[join], (Join, MarkJoin)) or other_ordinal == ordinal:
            _fail(path, "ColumnShardHashV1 requires a sibling Map into the same join")
        source, scan = _shard_origin(stages, nodes, map_inputs, mapped.producer, path)
        table = tables[scan.table]
        names = {field.source: field.output for field in scan.columns}
        if not table.uniform_column_shard_keys or not all(k in names for k in table.uniform_column_shard_keys):
            _fail(path, "ColumnShardHashV1 requires the catalog's uniform shard keys in the scan output")
        keys = tuple(names[k] for k in table.uniform_column_shard_keys)
        if tuple(schemas[producer][k].type for k in edge.keys) != tuple(schemas[scan.id][k].type for k in keys):
            _fail(path, "ColumnShardHashV1 key types must match the ordered storage keys")
        routes[edge.id] = (source.id, keys)
    return routes


def stage_task_counts(snapshot: Snapshot) -> dict[str, int]:
    """Return validated bounded task counts for a snapshot StageGraph."""

    if snapshot.stage_graph is None:
        raise SnapshotError("snapshot.stage_graph: expected a StageGraph")
    from .stage_validation import infer_stage_task_counts

    return infer_stage_task_counts(snapshot.stage_graph, "snapshot.stage_graph")


def expression_columns(expression: Expr) -> frozenset[str]:
    """Return every direct column reference in an accepted scalar tree."""

    columns = frozenset(
        column
        for column in (
            expression.column if expression.kind == "column" else None,
            (
                expression.window_input
                if expression.kind
                in WINDOW_PARTITION_KINDS | WINDOW_ROWS_KINDS | WINDOW_FRAME_KINDS
                else None
            ),
        )
        if column is not None
    )
    if expression.kind in WINDOW_PARTITION_KINDS:
        columns |= frozenset(expression.partition_by or ())
    if expression.kind in WINDOW_ORDERED_KINDS or expression.kind in WINDOW_ROWS_KINDS:
        columns |= frozenset(expression.partition_by or ())
        columns |= frozenset(
            item.column for item in expression.order_by or ()
        )
    for argument in expression.args:
        columns |= expression_columns(argument)
    return columns


def _conjuncts(expression: Expr) -> tuple[Expr, ...]:
    if expression.kind != "and":
        return (expression,)
    return tuple(
        conjunct
        for argument in expression.args
        for conjunct in _conjuncts(argument)
    )


def _disjuncts(expression: Expr) -> tuple[Expr, ...]:
    if expression.kind != "or":
        return (expression,)
    return tuple(
        disjunct
        for argument in expression.args
        for disjunct in _disjuncts(argument)
    )


def _closed_probe_input(root, nodes, virtual_columns, *, allow_full_sort=False):
    """Every invocation of these operators produces the same bag for the same database."""
    pending, seen = [root], set()
    while pending:
        key = pending.pop()
        if key in seen:
            continue
        seen.add(key)
        if key in virtual_columns:
            return False
        source = nodes[key]
        if isinstance(source, Scan):
            if source.pushed_limit is not None or (source.predicate and not _total_probe_expression(source.predicate)):
                return False
        elif isinstance(source, Project) and all(
            _total_probe_expression(c.expression) and not c.error_on_null and not c.require_total
            and c.require_at_most_one is None for c in source.columns
        ):
            pending.append(source.input)
        elif isinstance(source, Filter) and _total_probe_expression(source.predicate):
            pending.append(source.input)
        elif allow_full_sort and isinstance(source, Sort) and source.phase == "undefined" and source.limit is None:
            pending.append(source.input)
        elif isinstance(source, Join) and source.kind in {"inner", "cross"} and _total_probe_expression(source.predicate):
            pending.extend((source.left, source.right))
        elif isinstance(source, UnionAll):
            pending.extend(item.node for item in source.inputs)
        elif not isinstance(source, EmptySource):
            return False
    return True


def _total_probe_expression(expression, *, decimal_arithmetic=False, native_udfs=False):
    pending = [expression]
    while pending:
        term = pending.pop()
        if term.kind not in {"column", "literal", "null", "void", "parameter", "eq", "lt", "lte", "gt", "gte", "in",
                             "and", "or", "not", "exists", "if", "if_present", "bound", *DECIMAL_KEY_ORDERS} and not (
            # A validated weak Decimal cast propagates NULL and saturates
            # overflow to signed infinity, including on an integral input.
            term.kind == "cast_decimal"
        ) and not (
            # Integral / and % return NULL on a bad divisor. They cannot raise.
            term.kind in {"add", "sub", "mul", "div", "rem", "cast_integral", "widen_integral", "wrap_integral",
                          "temporal_to_int", "decimal_to_int"}
            and term.result_type in INTEGER_TYPES
        ) and not (
            term.kind == "int_to_utc" and term.result_type in UTC_TYPES
        ) and not (
            term.kind == "text_call" and term.fingerprint in {
                "StartsWith", "EndsWith", "StringContains", "ParseDate", "ParseTimestamp",
                *TOTAL_TEXT_PREDICATES, *TEXT_CONVERSIONS, *UNICODE_TEXT}
        ) and not (
            decimal_arithmetic and term.kind in {"add", "sub", "mul", "div", "rem"} and decimal.is_type(term.result_type)
        ) and not (
            native_udfs and term.kind == "opaque" and term.fingerprint.startswith(NATIVE_UDF_FINGERPRINT_PREFIX)
        ):
            return False
        pending.extend(term.args)
    return True


def _validate_stored_column(table: str, column: Column, binary64_mode: bool) -> None:
    """Direct Python callers can supply a typed catalog without a JSON round trip."""
    path = f"table {table!r} column {column.name!r}"
    _string(column.name, path)
    if not isinstance(column.type, str) or not is_scalar_type(column.type):
        _fail(path, f"unsupported scalar type {column.type!r}")
    if type(column.nullable) is not bool:
        _fail(path, "stored column nullability must be Boolean")
    if column.integral_avg_rank is not False:
        _fail(path, "only an inferred aggregate result can carry an integral AVG rank")
    if not scalar_kind(column.type).stored:
        _fail(path, "stored TzTimestamp has no verified timezone")
    if column.type == DOUBLE and not binary64_mode:
        _fail(path, "base-table Double needs explicit binary64 semantics; the default mode admits only a derived passive carrier")


def validate_catalog(catalog: tuple[Table, ...], *, binary64_mode: bool) -> dict[str, Table]:
    """Check identities and constraints before using catalog facts in a proof."""
    _unique([table.name for table in catalog], "snapshot.schema.tables")
    for table in catalog:
        _string(table.name, "snapshot.schema.tables.name")
        _unique([column.name for column in table.columns], f"table {table.name!r}")
        for column in table.columns:
            _validate_stored_column(table.name, column, binary64_mode)
        table_columns = table.column_map()
        for key in table.unique_keys:
            if (not isinstance(key, UniqueKey) or not isinstance(key.columns, tuple)
                    or not key.columns or any(not isinstance(name, str) for name in key.columns)
                    or type(key.nulls_distinct) is not bool):
                _fail(f"table {table.name!r}", "unique key needs nonempty columns and an exact NULL policy")
            _unique(key.columns, f"table {table.name!r} unique key")
            for column in key.columns:
                if column not in table_columns:
                    _fail(f"table {table.name!r}", f"unique key references unknown column {column!r}")
                key_type = table_columns[column].type
                if key_type == DOUBLE or key_type in OPAQUE_INPUT_TYPES:
                    _fail(f"table {table.name!r}", f"storage uniqueness over {key_type} keys is not modeled")
        if table.primary_key is not None:
            if not isinstance(table.primary_key, tuple) or not table.primary_key:
                _fail(f"table {table.name!r}", "physical primary key must be a nonempty tuple")
            if any(not isinstance(name, str) or name not in table_columns for name in table.primary_key):
                _fail(f"table {table.name!r}", "physical primary key references an unknown column")
            _unique(table.primary_key, f"table {table.name!r} physical primary key")
            if UniqueKey(table.primary_key, False) not in table.unique_keys:
                _fail(f"table {table.name!r}", "physical primary key lacks its exact NULL-safe unique constraint")
        if not isinstance(table.uniform_column_shard_keys, tuple) or any(
                not isinstance(name, str) for name in table.uniform_column_shard_keys):
            _fail(f"table {table.name!r}", "uniform shard keys must be an immutable tuple of column names")
        if table.uniform_column_shard_keys:
            keys = table.uniform_column_shard_keys
            if (not table.primary_key or table.derived_from is not None or not set(keys) <= set(table.primary_key)
                    or any(table_columns[k].type not in INTEGER_TYPES for k in keys)):
                _fail(f"table {table.name!r}", "uniform shard keys must be physical integer primary-key columns")
            _unique(keys, f"table {table.name!r} uniform shard keys")
    tables = {table.name: table for table in catalog}
    for table in catalog:
        if table.derived_from is None:
            continue
        base = tables.get(table.derived_from)
        if base is None or base.derived_from is not None or base is table:
            _fail(f"table {table.name!r}", "derived index requires one independent base table")
        if (not base.primary_key or not table.primary_key
                or table.unique_keys != (UniqueKey(table.primary_key, False),)
                or not set(base.primary_key).issubset(table.primary_key)):
            _fail(f"table {table.name!r}", "derived index key must contain the complete physical base key")
        base_columns = base.column_map()
        if any(base_columns.get(column.name) != column for column in table.columns):
            _fail(f"table {table.name!r}", "derived index columns must exactly match base types and nullability")
    return tables


def uses_binary64(mode: str | None) -> bool:
    """Reject unknown scalar semantics before any common-mode promotion."""
    if mode is None:
        return False
    if mode != BINARY64_SEMANTIC_MODE:
        _fail("snapshot.semantic_mode", "unsupported semantic mode")
    return True


def validate_snapshot(snapshot: Snapshot) -> dict[str, dict[str, Column]]:
    """Validate references and types, returning every node's output schema."""

    # Validators consume the immutable types above. Defer these imports
    # until the model is fully defined. Each pass checks one set of premises.
    from .dataflow import validate_average_state_dataflow, validate_error_projection_dataflow, validate_void_dataflow
    from .plan_schema import infer_plan_schemas, validate_node_options
    from .stage_validation import validate_stage_declarations, validate_stage_graph
    from .subplan_validation import subplan_columns, validate_subplans
    from .window_admission import validate_window_dataflow

    binary64_mode = uses_binary64(snapshot.semantic_mode)
    if type(snapshot.unordered_result) is not bool:
        _fail("snapshot.unordered_result", "expected a Boolean")
    if snapshot.stage_graph is not None:
        validate_stage_declarations(snapshot.stage_graph, snapshot.plan)
    for index, node in enumerate(snapshot.plan.nodes):
        validate_node_options(node, f"snapshot.plan.nodes[{index}]")
    query_parameters(snapshot)
    orders = [item for node in snapshot.plan.nodes if isinstance(node, Sort) for item in node.order]
    if snapshot.stage_graph is not None:
        orders.extend(item for edge in snapshot.stage_graph.edges for item in edge.order)
    if not binary64_mode and any(item.comparison == BINARY64_ORDER_COMPARISON for item in orders):
        _fail("snapshot.semantic_mode", "binary64 ordering requires explicit binary64 semantics")

    tables = validate_catalog(snapshot.tables, binary64_mode=binary64_mode)
    if not snapshot.plan.nodes:
        _fail("snapshot.plan.nodes", "must not be empty")
    _unique([node.id for node in snapshot.plan.nodes], "snapshot.plan.nodes")
    nodes = snapshot.plan.node_map()
    if snapshot.plan.root not in nodes:
        _fail("snapshot.plan.root", f"unknown node {snapshot.plan.root!r}")
    if not snapshot.plan.output:
        _fail("snapshot.plan.output", "must not be empty")
    _unique(snapshot.plan.output, "snapshot.plan.output")

    # Resolve recursive schemas before checking the ownership of
    # correlated bindings. Unreachable nodes must fail this pass too.
    virtual_columns = subplan_columns(snapshot, nodes)
    schemas = infer_plan_schemas(snapshot, nodes, tables, virtual_columns)
    validate_subplans(snapshot, nodes, schemas, virtual_columns)

    # Typing says which values can cross an edge. Whole-plan checks
    # establish where hidden state, failures and choices are allowed.
    average_state_carriers = validate_average_state_dataflow(snapshot, schemas)
    validate_error_projection_dataflow(snapshot)
    checked_concat_corridor(snapshot)
    validate_window_dataflow(snapshot, schemas)
    validate_void_dataflow(snapshot, schemas)
    validate_stage_graph(snapshot, schemas, average_state_carriers)
    if snapshot.stage_graph is not None:
        from .some_reduction import selection, staged_some
        if staged_some(snapshot) and selection(snapshot) is None:
            _fail("snapshot.stage_graph", "staged SOME requires matching local and final groups over a single routed scan")
    return schemas
