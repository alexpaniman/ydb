"""Immutable semantic IR and public admission entry points.

JSON and native captures use parse_snapshot_with_schemas. Direct typed
plans enter through validate_snapshot. Every path checks the same facts
before any proof can consume them.
"""

from __future__ import annotations

import json
from dataclasses import dataclass, replace
from pathlib import Path
from typing import Any, Iterator, Mapping, Sequence, TypeAlias

from . import decimal
from .list_parameters import LIST_TYPES
from .types import (
    BOOL, DATE, DATE_TIME_BOUNDS, DOUBLE, INTEGER_TYPES, OPAQUE_INPUT_TYPES, STRING_TYPES, TEXT_CONVERSIONS,
    TOTAL_TEXT_PREDICATES, UNICODE_TEXT, UTC_TYPES, VOID, equality_comparison_compatible, integer_bounds,
    is_exact_group_type, is_scalar_type, partition_reduction_type, scalar_kind, sum_result_type,
    supports_null_equal_join, supports_parameter,
)
from .floating import SEMANTIC_MODE as BINARY64_SEMANTIC_MODE


FORMAT = "ydb-rbo-semantic-snapshot"
VERSION = 1
MAX_STATIC_IN_ITEMS = 512
MAX_BOUND_DEPTH = 64
MAX_EXPR_NODES = 1024
MAX_EXPR_DEPTH = 128
NATIVE_UDF_FINGERPRINT_PREFIX = "native-pure-udf-v1:"
OPAQUE_FINGERPRINT_PREFIX = "format:13:yql-opaque-v1;"
RESTRICTED_CONCAT_FINGERPRINT_PREFIX = (
    f"{OPAQUE_FINGERPRINT_PREFIX}node:8:callable;content:6:Concat;"
)
OPAQUE_DOUBLE_FINGERPRINT_PREFIX = "format:21:yql-passive-double-v1;"
JOIN_KINDS = frozenset(
    {
        "cross",
        "inner",
        "left",
        "right",
        "full",
        "left_semi",
        "right_semi",
        "left_anti",
        "right_anti",
        "exclusion",
    }
)
STAGE_CONNECTION_KINDS = frozenset({"map", "stream_lookup", "broadcast", "hash_shuffle", "union_all", "merge"})
HASH_FUNCTIONS = frozenset({"HashV1", "HashV2", "ColumnShardHashV1"})
OPERATOR_PHASES = frozenset({"undefined", "intermediate", "final"})
INTEGRAL_AVG_RANK_COMPARISON = "integral_avg_rank_v1"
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

    @property
    def column_items_limit(self) -> Expr | None:
        # TEvKqpScan carries ui64, but ColumnShard's TScannerConstructorContext
        # takes ui32. TReadMetadataBase::SetRequestedLimit treats zero as absent.
        if self.pushed_limit is None:
            return None
        count = self.pushed_limit.value % (1 << 32)
        return replace(self.pushed_limit, value=count) if count else None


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
    def binary64_average(self) -> bool:
        return (self.function == "avg" and isinstance(self.state, AverageStateType)
                and self.state.kind == "binary64_average_v1")

    @property
    def binary64_reduction(self) -> bool:
        """A logical reduction of raw Double payloads, excluding Welford states."""
        return self.binary64_average or (self.function in {"sum", "min", "max"} and self.output_type == DOUBLE)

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


@dataclass(frozen=True, slots=True)
class Join:
    id: str
    left: str
    right: str
    kind: str
    keys: tuple[JoinKey, ...]
    predicate: Expr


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
    """Original logical result interface for a diagnostic transformation pair."""

    tables: tuple[Table, ...]
    output: tuple[Column, ...]
    ordered: bool
    parameters: dict[str, ValueType]
    semantic_mode: str | None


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
    return value


def _bool(value: Any, path: str) -> bool:
    if not isinstance(value, bool):
        _fail(path, "expected a Boolean")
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

    snapshot = _decode_snapshot(value)
    return snapshot, validate_snapshot(snapshot)


def load_snapshot(path: str | Path) -> Snapshot:
    try:
        with Path(path).open("r", encoding="utf-8") as stream:
            value = json.load(stream)
    except json.JSONDecodeError as error:
        raise SnapshotError(f"{path}: invalid JSON: {error}") from error
    except RecursionError as error:
        raise SnapshotError(f"{path}: JSON nesting exceeds the decoder limit") from error
    return parse_snapshot(value)


def _nullable_columns(columns: Mapping[str, Column]) -> dict[str, Column]:
    return {name: replace(column, nullable=True) for name, column in columns.items()}


def _is_final_count_sum(node: Aggregate, nodes: Mapping[str, PlanNode], input_name: str) -> bool:
    child = nodes.get(node.input)
    return (
        node.phase == "final"
        and isinstance(child, Aggregate)
        and any(
            trait.output == input_name and trait.function == "count"
            for trait in child.aggregates
        )
    )


def _is_exact_scalar_uint64_unwrap(
    node: Aggregate,
    trait: AggregateTrait,
    input_column: Column,
) -> bool:
    """Recognize the scalar physical Coalesce(..., Uint64(0)) contract.

    TPhysicalAggregationBuilder lowers a scalar trait with Unwrap set through
    NeedToWrapWithCoalesce.  Keep the admitted prephysical shape deliberately
    narrower than that implementation hook: this is the reviewed scalar
    count-to-sum coalesce shape, and every other Unwrap remains closed.
    """

    return (
        not node.keys
        and node.phase == "final"
        and not node.distinct_all
        and trait.function == "sum"
        and not trait.distinct
        and trait.unwrap
        and input_column.type == "Uint64"
        and input_column.nullable
        and trait.output_type == "Uint64"
        and trait.output_nullable
    )


def _is_exact_count_distinct(
    node: Aggregate,
    trait: AggregateTrait,
    input_column: Column,
) -> bool:
    """Recognize the reviewed direct COUNT(DISTINCT) input boundary.

    The admitted forms are required or nullable bytes, fixed-width integers and
    nullable canonical Decimal values.  Decimal de-duplication uses MiniKQL's
    raw aggregate equality in the relational model.
    """

    exact_input = (
        input_column.type in INTEGER_TYPES or input_column.type in {"Utf8", "String"}
    ) or (
        decimal.is_type(input_column.type)
        and input_column.nullable
    )

    return (
        node.phase == "undefined"
        and not node.distinct_all
        and trait.function == "count"
        and trait.distinct
        and not trait.unwrap
        and exact_input
        and trait.output_type == "Uint64"
        and not trait.output_nullable
    )


def _is_integral_double_average(trait: AggregateTrait) -> bool:
    return (
        trait.function == "avg"
        and trait.state is not None
        and trait.state.kind == INTEGRAL_DOUBLE_AVERAGE_STATE.kind
    )


def _validate_integral_double_average(
    node: Aggregate,
    trait: AggregateTrait,
    input_column: Column,
    path: str,
) -> None:
    state = trait.state
    if (
        not isinstance(state, AverageStateType)
        or state.source_type not in INTEGER_TYPES
        or type(state.nullable) is not bool
        or state != replace(INTEGRAL_DOUBLE_AVERAGE_STATE,
                            source_type=state.source_type, nullable=state.nullable)
    ):
        _fail(f"{path}.state", "integral avg requires an exact integer source, "
              "Double sum, Uint64 count, Boolean nullability and count-at-most-two contract")
    expected_input_type = DOUBLE if node.phase == "final" else state.source_type
    # A null pad is not a nullable source. The lineage check below still
    # requires the exact same state metadata at the unique producer.
    padded = node.phase == "final" and input_column.nullable
    if input_column.type != expected_input_type or (input_column.nullable != state.nullable and not padded):
        expected = f"Optional<{expected_input_type}>" if state.nullable else expected_input_type
        _fail(path, f"integral avg {node.phase} input must be {expected}")
    expected_nullable = input_column.nullable or (not node.keys and node.phase != "intermediate")
    if trait.output_type != DOUBLE or trait.output_nullable != expected_nullable:
        expected = "Optional<Double>" if expected_nullable else "Double"
        _fail(path, f"integral avg output must be {expected}, following source/phase/key nullability")


def plan_node_inputs(node: PlanNode) -> tuple[str, ...]:
    if isinstance(node, (EmptySource, Scan)):
        return ()
    if isinstance(node, (Project, Filter, OuterBind, Limit, Sort, Aggregate, PointLookup)):
        return (node.input,)
    if isinstance(node, (Join, LateralApply)):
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


def _void_columns(columns: Mapping[str, Column]) -> set[str]:
    return {name for name, column in columns.items() if column.type == VOID}


def _validate_average_state_dataflow(
    snapshot: Snapshot,
    schemas: Mapping[str, Mapping[str, Column]],
) -> frozenset[tuple[str, str]]:
    """Validate direct and union-carried aggregate states.

    Binary64 variance uses one direct intermediate-to-final edge. Decimal,
    integral and binary64 AVG also admit padded branches with a projection of the intermediate state,
    logical-null Project pads for every other branch, and an unordered,
    explicitly mapped UnionAll tree.  Every node/column that still carries the
    hidden tuple is returned for the StageGraph routing audit.
    """

    nodes = snapshot.plan.node_map()
    consumers: dict[str, list[PlanNode]] = {
        node.id: [] for node in snapshot.plan.nodes
    }
    for consumer in snapshot.plan.nodes:
        for producer in plan_node_inputs(consumer):
            consumers[producer].append(consumer)

    exposed_roots = {
        snapshot.plan.root,
        *(subplan.root for subplan in snapshot.plan.subplans),
    }
    carriers: set[tuple[str, str]] = set()
    claimed_sources: set[tuple[str, str]] = set()

    def require_only_consumer(
        producer_id: str,
        consumer_id: str,
        path: str,
    ) -> None:
        if tuple(item.id for item in consumers[producer_id]) != (consumer_id,):
            _fail(
                path,
                "an intermediate avg carrier must have one exact consumer "
                "and no fanout",
            )

    def track(node_id: str, column: str, path: str) -> None:
        if node_id in exposed_roots:
            _fail(
                path,
                "an intermediate avg carrier may not be a plan or subplan root",
            )
        carriers.add((node_id, column))

    def exact_carrier_column(
        node_id: str,
        column: str,
        final_trait: AggregateTrait,
        path: str,
    ) -> None:
        candidate = schemas[node_id].get(column)
        if (
            candidate is None
            or candidate.type != final_trait.output_type
            or candidate.nullable != final_trait.output_nullable
        ):
            _fail(
                path,
                "Decimal avg carrier type and nullability must exactly match "
                "the final avg",
            )

    def claim_source(
        source: Aggregate,
        source_trait: AggregateTrait,
        final_trait: AggregateTrait,
        path: str,
    ) -> None:
        key = (source.id, source_trait.output)
        if key in claimed_sources:
            _fail(
                path,
                "an intermediate avg state may feed only one final avg",
            )
        if (
            source_trait.function != final_trait.function
            or source_trait.distinct
            or source_trait.unwrap
            or source_trait.output_type != final_trait.output_type
            or source_trait.state != final_trait.state
        ):
            _fail(
                path,
                "final avg must consume the matching intermediate avg state "
                "with identical type and state metadata",
            )
        claimed_sources.add(key)
        track(source.id, source_trait.output, path)

    def validate_direct(
        final: Aggregate,
        child: Aggregate,
        final_traits: tuple[AggregateTrait, ...],
    ) -> None:
        path = f"node {final.id!r}.aggregates"
        if child.phase != "intermediate" or child.keys != final.keys:
            _fail(
                path,
                "final avg must directly consume an intermediate aggregate "
                "with the same ordered keys",
            )
        require_only_consumer(child.id, final.id, path)
        child_traits = {trait.output: trait for trait in child.aggregates}
        for final_trait in final_traits:
            source_trait = child_traits.get(final_trait.input)
            if source_trait is None:
                _fail(
                    path,
                    "final avg must consume the matching intermediate avg "
                    "state with identical metadata",
                )
            uses = tuple(
                candidate
                for candidate in final.aggregates
                if candidate.input == source_trait.output
            )
            if (
                source_trait.output in final.keys
                or len(uses) != 1
                or uses[0] != final_trait
            ):
                _fail(
                    f"node {child.id!r}.aggregates",
                    "each intermediate avg state must be used only by one "
                    "matching final avg trait",
                )
            claim_source(
                child,
                source_trait,
                final_trait,
                path,
            )

    def validate_union_carrier(
        final: Aggregate,
        final_trait: AggregateTrait,
    ) -> None:
        path = f"node {final.id!r}.aggregates"
        double_sum = _is_integral_double_average(final_trait) or final_trait.binary64_average
        plain_decimal = (not final.keys and decimal.is_type(final_trait.output_type)
                         and final_trait.state is not None and final_trait.state.kind == "decimal")
        if not (double_sum or plain_decimal) or final.distinct_all or final_trait.distinct or final_trait.unwrap:
            _fail(
                path,
                "an indirect avg carrier is modeled only for one plain "
                "keyless Decimal final avg",
            )
        uses = tuple(
            candidate
            for candidate in final.aggregates
            if candidate.input == final_trait.input
        )
        if len(uses) != 1 or uses[0] != final_trait:
            _fail(
                path,
                "a Decimal avg carrier may be consumed only by its matching "
                "final avg trait",
            )

        def visit(node_id: str, column: str, consumer_id: str) -> int:
            node = nodes[node_id]
            node_path = f"node {node.id!r}"
            require_only_consumer(node.id, consumer_id, node_path)
            exact_carrier_column(
                node.id,
                column,
                final_trait,
                node_path,
            )
            track(node.id, column, node_path)

            if isinstance(node, UnionAll):
                if (
                    node.ordered
                    or column not in node.output
                ):
                    _fail(
                        node_path,
                        "Decimal avg state requires an unordered UnionAll carrier",
                    )
                index = node.output.index(column)
                for item in node.inputs:
                    if item.columns.count(item.columns[index]) != 1:
                        _fail(node_path, "a Decimal avg UnionAll input may not fan out its state")
                return sum(
                    visit(item.node, item.columns[index], node.id)
                    for item in node.inputs
                )

            if not isinstance(node, Project):
                _fail(
                    node_path,
                    "every Decimal avg UnionAll leaf must be one exact Project",
                )
            projection = tuple(
                item
                for item in node.columns
                if item.output == column
            )
            if len(projection) != 1 or projection[0].error_on_null:
                _fail(
                    node_path,
                    "a Decimal avg carrier Project must define its state "
                    "column exactly once without error_on_null",
                )
            state_projection = projection[0]
            other_uses = any(
                item is not state_projection
                and column in expression_columns(item.expression)
                for item in node.columns
            )
            if other_uses:
                _fail(
                    node_path,
                    "a Decimal avg carrier column may not have another scalar use",
                )

            source = nodes[node.input]
            if (
                not isinstance(source, Aggregate)
                or source.phase != "intermediate"
                or bool(source.keys) != bool(final.keys)
                or source.distinct_all
            ):
                _fail(
                    node_path,
                    "a Decimal avg carrier Project must directly consume one "
                    "keyless intermediate aggregate",
                )
            require_only_consumer(source.id, node.id, node_path)

            expression = state_projection.expression
            lifted = expression.kind == "if"
            if lifted:
                cond, member, pad = expression.args
                if (cond.kind != "literal" or cond.result_type != BOOL or cond.value is not True
                        or member.kind != "column" or pad.kind != "null" or pad.result_type != final_trait.output_type):
                    _fail(node_path, "an avg state may only be wrapped in Just")
                expression = member
            if expression.kind == "column":
                if double_sum or lifted:
                    source_column = expression.column
                    trait = next((t for t in source.aggregates if t.output == source_column), None)
                    if trait is None:
                        _fail(node_path, "missing avg producer")
                    # An RBO Map also forwards its inputs. An unused passthrough
                    # may coexist with the optional copy consumed by UnionAll.
                    used = {c for branch in nodes[consumer_id].inputs if branch.node == node.id for c in branch.columns}
                    for item in node.columns:
                        if item is state_projection or source_column not in expression_columns(item.expression):
                            continue
                        if item.expression.kind != "column" or item.output in used:
                            _fail(node_path, "avg state has another consumer")
                        track(node.id, item.output, node_path)
                    claim_source(source, trait, final_trait, node_path)
                    return 1
                source_trait = next(
                    (trait for trait in source.aggregates if trait.output == column),
                    None,
                )
                if (
                    expression.column != column
                    or source_trait is None
                ):
                    _fail(
                        node_path,
                        "the Decimal avg state must use direct same-name "
                        "Project transport",
                    )
                exact_carrier_column(
                    source.id,
                    column,
                    final_trait,
                    node_path,
                )
                claim_source(
                    source,
                    source_trait,
                    final_trait,
                    node_path,
                )
                return 1

            if (
                expression.kind != "null"
                or expression.result_type != final_trait.output_type
                or expression.nullable is not True
                or column in schemas[source.id]
            ):
                _fail(
                    node_path,
                    "every non-producing Decimal avg branch must be an exact "
                    "logical null pad over one keyless intermediate aggregate",
                )
            return 0

        child = nodes[final.input]
        if not isinstance(child, UnionAll):
            _fail(
                path,
                "final avg must directly consume an intermediate aggregate "
                "with the same ordered keys",
            )
        if visit(child.id, final_trait.input, final.id) != 1:
            _fail(
                path,
                "a Decimal avg carrier must contain exactly one matching "
                "intermediate avg producer",
            )

    for node in snapshot.plan.nodes:
        if not isinstance(node, Aggregate) or node.phase != "final":
            continue
        final_traits = tuple(
            trait for trait in node.aggregates if trait.function in {"avg", "stddev_samp"}
        )
        if not final_traits:
            continue
        child = nodes[node.input]
        if isinstance(child, Aggregate):
            validate_direct(node, child, final_traits)
        elif isinstance(child, UnionAll):
            for trait in final_traits:
                validate_union_carrier(node, trait)
        else:
            _fail(
                f"node {node.id!r}.aggregates",
                "final avg must directly consume an intermediate aggregate "
                "with the same ordered keys",
            )

    for node in snapshot.plan.nodes:
        if not isinstance(node, Aggregate) or node.phase != "intermediate":
            continue
        for trait in node.aggregates:
            if (
                trait.function in {"avg", "stddev_samp"}
                and (node.id, trait.output) not in claimed_sources
            ):
                _fail(
                    f"node {node.id!r}.aggregates",
                    "intermediate avg state must have one direct final "
                    "aggregate consumer or one exact Decimal carrier",
                )

    return frozenset(carriers)


def _validate_error_projection_dataflow(snapshot: Snapshot) -> None:
    """Require a demand-safe boundary or a separate bounded-totality proof."""

    nodes = snapshot.plan.node_map()
    subplan_nodes: set[str] = set()
    pending = [
        subplan.root
        for subplan in snapshot.plan.subplans
    ]
    while pending:
        node_id = pending.pop()
        if node_id in subplan_nodes:
            continue
        subplan_nodes.add(node_id)
        pending.extend(plan_node_inputs(nodes[node_id]))

    consumers: dict[str, list[PlanNode]] = {
        node.id: [] for node in snapshot.plan.nodes
    }
    for consumer in snapshot.plan.nodes:
        for producer in plan_node_inputs(consumer):
            consumers[producer].append(consumer)

    for node in snapshot.plan.nodes:
        if not isinstance(node, Project):
            continue
        if (snapshot.stage_graph is not None and node.id in subplan_nodes
                and any(column.require_at_most_one is not None for column in node.columns)):
            _fail(f"node {node.id!r}", "required cardinality guards inside staged subplans are not modeled")
        marked = tuple(
            column.output
            for column in node.columns
            if column.error_on_null and not (
                column.require_total and node.id not in subplan_nodes
            )
        )
        if not marked:
            continue

        if (
            node.id not in subplan_nodes
            and node.id == snapshot.plan.root
            and set(marked).issubset(snapshot.plan.output)
        ):
            continue

        node_consumers = consumers[node.id]
        if node.id not in subplan_nodes and len(node_consumers) == 1:
            consumer = node_consumers[0]
            if (
                isinstance(consumer, Join)
                and consumer.kind == "left_semi"
                and consumer.right == node.id
                and set(marked).issubset(
                    key.right for key in consumer.keys
                )
            ):
                continue

        _fail(
            f"node {node.id!r}.columns",
            "error_on_null Project must be the result root with every "
            "marked output observed, or the private direct right input "
            "of one keyed left_semi Join with every marked output used "
            "as an exact right key",
        )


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
            for expression in (node.predicate, node.pushed_limit)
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
        if not isinstance(name, str) or len(name) < 2 or not name.startswith("$"):
            _fail("snapshot.parameters", "only external SQL parameter names beginning with '$' are modeled")
        if expression.kind == "in_parameter":
            if (expression.parameter_type not in LIST_TYPES
                    or len(expression.args) != 1 or type(expression.ansi) is not bool
                    or expression.result_type != BOOL or type(expression.nullable) is not bool):
                _fail("snapshot.parameters", "malformed IN parameter declaration")
            value_type = ValueType(expression.parameter_type, False)
        else:
            if not isinstance(scalar_type, str) or not supports_parameter(scalar_type):
                _fail("snapshot.parameters", f"unsupported query parameter type {scalar_type!r}")
            if type(expression.nullable) is not bool or expression.args:
                _fail("snapshot.parameters", "parameter must be a typed leaf with exact nullability")
            value_type = ValueType(scalar_type, expression.nullable)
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


def _validate_void_dataflow(
    snapshot: Snapshot,
    schemas: Mapping[str, Mapping[str, Column]],
) -> None:
    """Allow a unit carrier to be copied, projected away or counted."""

    message = "void may only flow transparently to a canonical count aggregate"
    root_voids = _void_columns(schemas[snapshot.plan.root])
    if root_voids:
        _fail("snapshot.plan.root", message)

    for node in snapshot.plan.nodes:
        if isinstance(node, (EmptySource, Scan, PointLookup)):
            continue

        # Project typing rejects any scalar use of Void. The detail side of
        # a replicated COUNT(*) may still carry an unused copy to a projection.
        if isinstance(node, (Project, Filter, OuterBind, Limit, Sort, LateralApply)):
            continue

        if isinstance(node, Aggregate):
            input_voids = _void_columns(schemas[node.input])
            for input_name in input_voids:
                traits = tuple(
                    trait for trait in node.aggregates if trait.input == input_name
                )
                if (
                    node.distinct_all
                    or input_name in node.keys
                    or any(
                        trait.function != "count" or trait.distinct or trait.unwrap
                        for trait in traits
                    )
                ):
                    _fail(f"node {node.id!r}", message)
            continue

        if isinstance(node, Join):
            left_voids = _void_columns(schemas[node.left])
            right_voids = _void_columns(schemas[node.right])
            if any(
                key.left in left_voids or key.right in right_voids
                for key in node.keys
            ):
                _fail(f"node {node.id!r}", message)

            dropped = set()
            retained = set()
            if node.kind in {"left_semi", "left_anti"}:
                dropped = right_voids
                retained = left_voids
            elif node.kind in {"right_semi", "right_anti"}:
                dropped = left_voids
                retained = right_voids
            if not dropped.issubset(retained):
                _fail(f"node {node.id!r}", message)
            continue

        if isinstance(node, UnionAll):
            for item in node.inputs:
                input_voids = _void_columns(schemas[item.node])
                if not input_voids.issubset(item.columns):
                    _fail(f"node {node.id!r}", message)
            continue

        raise AssertionError(f"unknown node class {type(node).__name__}")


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


def column_shard_routes(snapshot, schemas):
    """Map each storage shuffle to the particular scan assigning its destination tasks."""
    graph = snapshot.stage_graph
    if graph is None or not any(e.hash_function == "ColumnShardHashV1" for e in graph.edges):
        return {}
    stages, nodes, tables = graph.stage_map(), snapshot.plan.node_map(), snapshot.table_map()
    routes = {}
    for edge in graph.edges:
        if edge.hash_function != "ColumnShardHashV1":
            continue
        path = f"edge {edge.id!r}"
        siblings = [e for e in graph.edges if e.consumer == edge.consumer and e.id != edge.id]
        if len(siblings) != 1 or siblings[0].kind != "map":
            _fail(path, "unsupported hash function ColumnShardHashV1 without a sibling scan Map")
        mapped = siblings[0]
        source = stages[mapped.producer]
        slots = stage_input_slots(snapshot.plan, stages[edge.consumer])
        join, ordinal, producer = slots[edge.consumer_input]
        other_join, other_ordinal, scan_id = slots[mapped.consumer_input]
        scan = nodes[scan_id]
        if (other_join != join or not isinstance(nodes[join], Join) or other_ordinal == ordinal
                or source.source_storage != "column" or source.nodes != (scan_id,) or len(source.outputs) != 1
                or not isinstance(scan, Scan) or scan.predicate is not None or scan.pushed_limit is not None):
            _fail(path, "ColumnShardHashV1 requires a direct column-store scan Map into the same join")
        table = tables[scan.table]
        names = {field.source: field.output for field in scan.columns}
        if not table.uniform_column_shard_keys or not all(k in names for k in table.uniform_column_shard_keys):
            _fail(path, "ColumnShardHashV1 requires the catalog's uniform shard keys in the scan output")
        keys = tuple(names[k] for k in table.uniform_column_shard_keys)
        if tuple(schemas[producer][k].type for k in edge.keys) != tuple(schemas[scan_id][k].type for k in keys):
            _fail(path, "ColumnShardHashV1 key types must match the ordered storage keys")
        routes[edge.id] = (source.id, keys)
    return routes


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

    def check(comparison: Expr, key: Column, operators: set[str]) -> None:
        if comparison.kind not in operators or comparison.null_safe or len(comparison.args) != 2:
            _fail(path, "unexpected row range comparison")
        bindings = [c.output for c in scan.columns + scan.predicate_columns if c.source == key.name]
        source, bound = comparison.args
        if len(bindings) != 1 or source.kind != "column" or source.column != bindings[0]:
            _fail(path, "row read range comparison must use its physical primary key")
        literal = decimal.Literal if decimal.is_type(key.type) else int
        if (bound.kind not in {"literal", "parameter"} or bound.result_type != key.type
                or (bound.kind == "literal" and type(bound.value) is not literal)
                or (bound.kind == "parameter" and bound.nullable is not False)):
            _fail(path, "row read range bound must be an exact required key literal or parameter")

    # This is the membership predicate computed by ExpandRangeFor. A raw
    # Decimal storage point would have different behavior for NaN.
    if len(keys) == 1 and decimal.is_type(keys[0].type) and not keys[0].nullable:
        if predicate.kind == "not":
            check(predicate.args[0], keys[0], {"eq"})
        else:
            check(predicate, keys[0], {"eq", "gt", "gte", "lt", "lte"})
        return

    if any(key.type not in {"Int32", "Int64"} or key.nullable for key in keys):
        _fail(path, "row read interval requires non-null Int32 or Int64 keys")
    if len(keys) == 1 and predicate.kind == "literal" and predicate.result_type == BOOL and predicate.value is True:
        if sum(c.source == keys[0].name for c in scan.columns + scan.predicate_columns) != 1:
            _fail(path, "row read range key requires one exact scan binding")
        return
    if len(keys) == 1 and predicate.kind != "and":
        check(predicate, keys[0], {"gt", "gte", "lt", "lte"})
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


def _validate_stage_graph(
    snapshot: Snapshot,
    schemas: Mapping[str, Mapping[str, Column]],
    average_state_carriers: frozenset[tuple[str, str]],
) -> None:
    from .expression_types import validate_order_column

    graph = snapshot.stage_graph
    if graph is None:
        if any(
            isinstance(node, Scan)
            and node.pushed_limit is not None
            for node in snapshot.plan.nodes
        ):
            _fail(
                "snapshot.stage_graph",
                "a pushed scan limit requires a column-storage source stage",
            )
        # A reviewed row-local predicate has the same bag semantics before
        # stage assignment. Pushed limits still need task-local selection.
        return
    path = "snapshot.stage_graph"
    if not graph.stages:
        _fail(f"{path}.stages", "must not be empty")
    _unique([stage.id for stage in graph.stages], f"{path}.stages")
    _unique([edge.id for edge in graph.edges], f"{path}.edges")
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
            if isinstance(plan_nodes[node_id], (Join, UnionAll, PointLookup)) and local_inputs:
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
        # A native Replicate copies one shared producer through passive rename
        # ports. A partial aggregate may consume its port in this same task.
        port_input = None
        if sinks:
            ports = [plan_nodes[node_id] for node_id in sinks]
            ports = [plan_nodes[n.input] if isinstance(n, Aggregate) and n.phase == "intermediate" and n.input in members
                     else n for n in ports]
            if (len({p.id for p in ports}) == len(ports)
                    and all(isinstance(port, Project) and port.ordered and port.columns for port in ports)):
                candidate = ports[0].input
                source_columns = set(schemas[candidate])
                if candidate in members and all(
                    port.input == candidate
                    and len(port.columns) == len(source_columns)
                    and {column.expression.column for column in port.columns
                         if column.expression.kind == "column"} == source_columns
                    and all(column.expression.kind == "column"
                            and not column.error_on_null and not column.require_total
                            and column.require_at_most_one is None for column in port.columns)
                    for port in ports
                ):
                    port_input = candidate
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
        if stage.source_storage is None and scans:
            _fail(f"{stage_path}.source_storage", "a scan stage must declare source storage")
        if stage.source_storage is not None:
            if len(scans) != 1 or stage.inputs:
                _fail(stage_path, "a source stage must contain one scan and have no inputs")
            if scans[0].storage is not None and scans[0].storage != stage.source_storage:
                _fail(f"{stage_path}.source_storage", "source storage disagrees with the scan")
        if scans and scans[0].pushed_limit is not None and stage.source_storage != "column":
            _fail(f"{stage_path}.source_storage", "a pushed scan limit requires column storage")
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
            if columns[column].type == DOUBLE:
                _fail(f"{edge_path}.keys", "hash routing may not consume Double")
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

    _infer_stage_task_counts(graph, path)
    column_shard_routes(snapshot, schemas)


def _infer_stage_task_counts(graph: StageGraph, path: str) -> dict[str, int]:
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
                if edge.kind in {"map", "stream_lookup"}:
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
                if edge.kind in {"map", "stream_lookup"} and producer_tasks != result:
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
    return _infer_stage_task_counts(snapshot.stage_graph, "snapshot.stage_graph")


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


def _validate_positive_nullable_in_binding(
    expression: Expr,
    binding: str,
    path: str,
) -> None:
    """Require a nullable-column IN result to be one positive Filter conjunct."""

    found = False
    for conjunct in _conjuncts(expression):
        if binding not in expression_columns(conjunct):
            continue
        if conjunct.kind != "column" or conjunct.column != binding:
            _fail(
                path,
                "a nullable-column IN binding must be a direct positive "
                "Filter conjunct",
            )
        found = True
    if not found:
        _fail(
            path,
            "a nullable-column IN binding is absent from its positive "
            "Filter conjuncts",
        )


def _closed_probe_input(root, nodes, virtual_columns):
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
        if term.kind not in {"column", "literal", "null", "parameter", "eq", "lt", "lte", "gt", "gte", "in",
                             "and", "or", "not", "exists", "if", "if_present", "bound"} and not (
            # Integral / and % return NULL on a bad divisor. They cannot raise.
            term.kind in {"add", "sub", "mul", "div", "rem", "cast_integral", "widen_integral", "wrap_integral",
                          "temporal_to_int", "decimal_to_int"}
            and term.result_type in INTEGER_TYPES
        ) and not (
            term.kind == "int_to_utc" and term.result_type in UTC_TYPES
        ) and not (
            term.kind == "text_call" and term.fingerprint in {
                "ParseDate", "ParseTimestamp", *TOTAL_TEXT_PREDICATES, *TEXT_CONVERSIONS, *UNICODE_TEXT}
        ) and not (
            decimal_arithmetic and term.kind in {"add", "sub", "mul", "div", "rem"} and decimal.is_type(term.result_type)
        ) and not (
            native_udfs and term.kind == "opaque" and term.fingerprint.startswith(NATIVE_UDF_FINGERPRINT_PREFIX)
        ):
            return False
        pending.extend(term.args)
    return True


def _direct_correlation(
    predicate: Expr,
    dependency: str,
    inner_schema: Mapping[str, Column],
    path: str,
    label: str,
    inner_source: str,
    *,
    allow_inequality: bool = False,
) -> tuple[str, str]:
    """Return the direct comparison kind and inner column for one dependency."""

    dependent_conjuncts = tuple(
        conjunct
        for conjunct in _conjuncts(predicate)
        if dependency in expression_columns(conjunct)
    )
    if len(dependent_conjuncts) != 1:
        _fail(
            path,
            f"{label} requires exactly one dependency-bearing conjunct",
        )
    correlation = dependent_conjuncts[0]
    comparison = correlation
    comparison_kind = "eq"
    if (
        allow_inequality
        and correlation.kind == "not"
        and len(correlation.args) == 1
    ):
        comparison = correlation.args[0]
        comparison_kind = "ne"
    if (
        comparison.kind != "eq"
        or comparison.null_safe
        or len(comparison.args) != 2
        or any(argument.kind != "column" for argument in comparison.args)
    ):
        requirement = (
            "one direct non-null-safe column equality or inequality"
            if allow_inequality
            else "one non-null-safe column equality"
        )
        _fail(
            path,
            f"{label} requires {requirement}",
        )
    predicate_columns = tuple(
        argument.column for argument in comparison.args
    )
    if predicate_columns.count(dependency) != 1:
        _fail(
            path,
            f"{label} comparison must reference its outer dependency once",
        )
    inner_column = next(
        column for column in predicate_columns if column != dependency
    )
    if inner_column not in inner_schema:
        _fail(
            path,
            f"inner column {inner_column!r} is not produced by {inner_source}",
        )
    return comparison_kind, inner_column


def _node_expression_columns(node: PlanNode) -> frozenset[str]:
    result = frozenset()
    for expression in _node_expressions(node):
        result |= expression_columns(expression)
    if isinstance(node, Project):
        result |= frozenset(column.require_at_most_one for column in node.columns
                            if column.require_at_most_one is not None)
    return result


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


def _validate_node_options(node: PlanNode, path: str) -> None:
    """Fields that control semantics independently of the input schemas."""
    _string(node.id, f"{path}.id")
    if isinstance(node, (Limit, Sort, Aggregate)) and node.phase not in OPERATOR_PHASES:
        _fail(f"{path}.phase", f"unsupported {type(node).__name__.lower()} phase {node.phase!r}")
    if isinstance(node, Limit):
        _validate_limit_literal(node.count, f"{path}.count")
        if node.offset is not None:
            _validate_limit_literal(node.offset, f"{path}.offset")
        _bool(node.ensure_at_most_one, f"{path}.ensure_at_most_one")
    elif isinstance(node, Sort):
        if not node.order:
            _fail(f"{path}.order", "must not be empty")
        if node.limit is not None:
            _validate_limit_literal(node.limit, f"{path}.limit")
    elif isinstance(node, Scan):
        if node.storage not in (None, "row", "column"):
            _fail(path, "scan storage must be row or column")
        if node.pushed_limit is not None:
            _validate_limit_literal(node.pushed_limit, f"{path}.pushed_limit")
    elif isinstance(node, Join):
        if node.kind not in JOIN_KINDS:
            _fail(f"{path}.kind", f"unsupported join kind {node.kind!r}")
    elif isinstance(node, Project):
        _bool(node.ordered, f"{path}.ordered")
        _bool(node.logical_window, f"{path}.logical_window")
    elif isinstance(node, Aggregate):
        _bool(node.distinct_all, f"{path}.distinct_all")
        for trait in node.aggregates:
            _bool(trait.distinct, f"{path}.distinct")
            _bool(trait.unwrap, f"{path}.unwrap")
            _bool(trait.output_nullable, f"{path}.output_nullable")
    elif isinstance(node, UnionAll):
        _bool(node.ordered, f"{path}.ordered")
        if len(node.inputs) < 2:
            _fail(f"{path}.inputs", "requires at least two inputs")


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


def validate_snapshot(snapshot: Snapshot) -> dict[str, dict[str, Column]]:
    """Validate references and types, returning every node's output schema."""

    from .expression_types import infer_expression, validate_order_column

    if snapshot.semantic_mode not in {None, BINARY64_SEMANTIC_MODE}:
        _fail("snapshot.semantic_mode", "unsupported semantic mode")
    if type(snapshot.unordered_result) is not bool:
        _fail("snapshot.unordered_result", "expected a Boolean")
    for index, node in enumerate(snapshot.plan.nodes):
        _validate_node_options(node, f"snapshot.plan.nodes[{index}]")
    query_parameters(snapshot)
    binary64_mode = snapshot.semantic_mode == BINARY64_SEMANTIC_MODE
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

    if snapshot.plan.subplans and snapshot.stage_graph is not None:
        _fail(
            "snapshot.plan.subplans",
            "subplans must be fully eliminated before StageGraph capture",
        )
    _unique(
        [subplan.binding for subplan in snapshot.plan.subplans],
        "snapshot.plan.subplans",
    )
    virtual_columns: dict[str, dict[str, Column]] = {}
    for index, subplan in enumerate(snapshot.plan.subplans):
        path = f"snapshot.plan.subplans[{index}]"
        if isinstance(subplan, ScalarSubplan) and subplan.output.type == DOUBLE:
            _fail(path, "subplans may not transport Double")
        if isinstance(subplan, InSubplan) and (
            subplan.lookup.type == DOUBLE or subplan.output.type == DOUBLE
        ):
            _fail(path, "subplans may not transport Double")
        if subplan.root not in nodes:
            _fail(f"{path}.root", f"unknown node {subplan.root!r}")
        if not subplan.consumers:
            _fail(f"{path}.consumers", "subplan binding is unused")
        _unique(subplan.consumers, f"{path}.consumers")

        if isinstance(subplan, (ExistsSubplan, InSubplan)) and type(subplan.bound_body) is not bool:
            _fail(f"{path}.bound_body", "expected a Boolean")
        if isinstance(subplan, (ExistsSubplan, InSubplan)) and subplan.bound_body:
            if not subplan.dependencies or subplan.predicate is not None or (
                isinstance(subplan, InSubplan) and subplan.element is not None
            ):
                _fail(path, "a bound Boolean body requires dependencies and owns its predicate and output")
        if isinstance(subplan, ExistsSubplan):
            _unique(subplan.dependencies, f"{path}.dependencies")
            if bool(subplan.dependencies) != (subplan.bound_body or subplan.predicate is not None):
                _fail(
                    f"{path}.predicate",
                    "must be present exactly when EXISTS is correlated",
                )
            if len(subplan.consumers) != 1:
                _fail(
                    f"{path}.consumers",
                    "an EXISTS binding must have exactly one consumer",
                )
        elif isinstance(subplan, ScalarSubplan):
            _unique(subplan.dependencies, f"{path}.dependencies")
            if subplan.dependencies and len(subplan.consumers) != 1:
                _fail(
                    f"{path}.consumers",
                    "a correlated scalar binding must have exactly one consumer",
                )
        elif isinstance(subplan, InSubplan):
            _unique(subplan.dependencies, f"{path}.dependencies")
            if bool(subplan.dependencies) != (subplan.bound_body or subplan.predicate is not None) or (
                subplan.element is not None and subplan.predicate is None
            ):
                _fail(f"{path}.predicate", "correlated IN requires its outer dependencies and predicate together")
            if len(subplan.consumers) != 1:
                _fail(
                    f"{path}.consumers",
                    "an IN binding must have exactly one consumer",
                )
        else:
            raise AssertionError(f"unknown subplan class {type(subplan).__name__}")

        for consumer_id in subplan.consumers:
            consumer = nodes.get(consumer_id)
            if consumer is None:
                _fail(
                    f"{path}.consumers",
                    f"references unknown node {consumer_id!r}",
                )
            if not isinstance(consumer, (Project, Filter)):
                _fail(f"{path}.consumers", "subplan consumers must be Project or Filter nodes")
            if subplan.binding not in _node_expression_columns(consumer):
                _fail(
                    f"{path}.consumers",
                    f"node {consumer_id!r} does not reference binding "
                    f"{subplan.binding!r}",
                )
            if (
                isinstance(subplan, InSubplan)
                and not subplan.nullable
                and (subplan.lookup.nullable or subplan.output.nullable)
            ):
                if not isinstance(consumer, Filter):
                    _fail(f"{path}.consumers", "projecting nullable IN inputs requires a nullable Boolean binding")
                _validate_positive_nullable_in_binding(
                    consumer.predicate,
                    subplan.binding,
                    f"{path}.consumers",
                )
            value_type = (
                ValueType(subplan.output.type, True)
                if isinstance(subplan, ScalarSubplan)
                else ValueType(BOOL, isinstance(subplan, InSubplan) and subplan.nullable)
            )
            virtual_columns.setdefault(consumer_id, {})[subplan.binding] = Column(
                subplan.binding,
                value_type.name,
                value_type.nullable,
            )

    schemas: dict[str, dict[str, Column]] = {}
    visiting: set[str] = set()

    def schema_for(node_id: str) -> dict[str, Column]:
        if node_id in schemas:
            return schemas[node_id]
        if node_id in visiting:
            _fail("snapshot.plan.nodes", f"cycle through node {node_id!r}")
        node = nodes.get(node_id)
        if node is None:
            _fail("snapshot.plan.nodes", f"reference to unknown node {node_id!r}")
        visiting.add(node_id)

        if isinstance(node, EmptySource):
            result = {}

        elif isinstance(node, Scan):
            table = tables.get(node.table)
            if table is None:
                _fail(f"node {node.id!r}", f"unknown table {node.table!r}")
            table_columns = table.column_map()
            if node.predicate_columns and node.predicate is None:
                _fail(f"node {node.id!r}", "private scan inputs require a pushed predicate")
            mappings = node.columns + node.predicate_columns
            _unique([column.source for column in mappings], f"node {node.id!r} scan sources")
            _unique([column.output for column in mappings], f"node {node.id!r} scan bindings")
            result = {}
            for column in node.columns:
                source = table_columns.get(column.source)
                if source is None:
                    _fail(f"node {node.id!r}", f"unknown source column {column.source!r}")
                result[column.output] = Column(column.output, source.type, source.nullable)
            predicate_schema = dict(result)
            for column in node.predicate_columns:
                source = table_columns.get(column.source)
                if source is None:
                    _fail(f"node {node.id!r}", f"unknown predicate source column {column.source!r}")
                predicate_schema[column.output] = Column(column.output, source.type, source.nullable)
            if node.predicate is not None:
                predicate_type = infer_expression(
                    node.predicate,
                    predicate_schema,
                    f"node {node.id!r}.predicate",
                    binary64_mode=binary64_mode,
                )
                if predicate_type.name != BOOL:
                    _fail(
                        f"node {node.id!r}.predicate",
                        "scan predicate must be Boolean",
                    )

        elif isinstance(node, PointLookup):
            input_schema = schema_for(node.input)
            table = tables.get(node.table)
            if table is None or table.derived_from is not None:
                _fail(f"node {node.id!r}", "point lookup requires an independent base-table target")
            if snapshot.plan.subplans:
                _fail(f"node {node.id!r}", "correlated point lookup is not yet admitted")
            if (not table.primary_key or not node.keys
                    or tuple(key.source for key in node.keys) != table.primary_key):
                _fail(f"node {node.id!r}", "point lookup must bind the complete ordered physical primary key")
            table_columns = table.column_map()
            _unique([key.input for key in node.keys], f"node {node.id!r} key inputs")
            for key in node.keys:
                source = input_schema.get(key.input)
                if source is None or source.type != table_columns[key.source].type:
                    _fail(f"node {node.id!r}", "point lookup key requires the exact physical scalar type")
            if any(column.type == VOID for column in input_schema.values()):
                _fail(f"node {node.id!r}", "point lookup cannot discard an intermediate void carrier")
            _unique([column.source for column in node.columns], f"node {node.id!r} lookup sources")
            _unique([column.output for column in node.columns], f"node {node.id!r} lookup outputs")
            result = {}
            for column in node.columns:
                source = table_columns.get(column.source)
                if source is None:
                    _fail(f"node {node.id!r}", "unknown fetched storage column")
                result[column.output] = Column(column.output, source.type, source.nullable)

        elif isinstance(node, Project):
            input_schema = schema_for(node.input)
            # A packed join can return one empty struct per match. Its
            # ordered identity projection must keep every row occurrence.
            if not node.columns and (input_schema or not node.ordered or node.logical_window):
                _fail(f"node {node.id!r}", "empty projection requires an ordered identity on empty structs")
            expression_schema = dict(input_schema)
            for binding, column in virtual_columns.get(node.id, {}).items():
                if binding in input_schema:
                    _fail(
                        f"node {node.id!r}",
                        f"subplan binding {binding!r} collides with an "
                        "input column",
                    )
                expression_schema[binding] = column
            _unique([column.output for column in node.columns], f"node {node.id!r} output")
            result = {}
            for index, column in enumerate(node.columns):
                expression_path = f"node {node.id!r}.columns[{index}]"
                _bool(column.error_on_null, f"{expression_path}.error_on_null")
                if type(column.require_total) is not bool:
                    _fail(expression_path, "require_total must be a Boolean")
                if column.require_total and not column.error_on_null:
                    _fail(expression_path, "require_total requires error_on_null")
                if column.require_at_most_one is not None:
                    guard_name = _string(column.require_at_most_one, expression_path + ".require_at_most_one")
                    guard = input_schema.get(guard_name)
                    if guard is None or guard.type != "Uint64" or guard.nullable:
                        _fail(expression_path, "require_at_most_one needs one physical non-null Uint64 input column")
                    if (column.expression.kind != "column" or column.expression.column not in input_schema
                            or column.error_on_null or column.require_total):
                        _fail(expression_path, "require_at_most_one needs a direct physical value column and no other error marker")
                if column.expression.kind == "checked_concat":
                    for argument_index, argument in enumerate(
                        column.expression.args
                    ):
                        if (
                            argument.kind == "column"
                            and argument.column is not None
                            and argument.column not in input_schema
                        ):
                            _fail(
                                f"{expression_path}.args[{argument_index}]",
                                "checked_concat arguments must be physical "
                                "Project input columns",
                            )
                if column.error_on_null:
                    source = (
                        input_schema.get(column.expression.column)
                        if (
                            column.expression.kind == "column"
                            and column.expression.column is not None
                        )
                        else None
                    )
                    if (
                        source is None
                        or (source.type != "String" and not (column.require_total and
                            (source.type == "Utf8" or source.type in INTEGER_TYPES
                             or decimal.is_type(source.type) or source.integral_avg_rank
                             or binary64_mode and source.type == DOUBLE)))
                        or not source.nullable
                    ):
                        _fail(
                            expression_path,
                            "error_on_null requires one direct nullable "
                            "String input column or a total Utf8, integer, Double or Decimal unwrap",
                        )
                if column.expression.kind == "void":
                    value_type = ValueType(VOID, False)
                elif (
                    column.expression.kind == "column"
                    and column.expression.column in expression_schema
                    and expression_schema[column.expression.column].type == VOID
                ):
                    value_type = expression_schema[column.expression.column].value_type
                else:
                    value_type = infer_expression(
                        column.expression,
                        expression_schema,
                        expression_path,
                        binary64_mode=binary64_mode,
                    )
                if column.error_on_null:
                    value_type = ValueType(value_type.name, False)
                direct_input = (
                    expression_schema.get(column.expression.column)
                    if (
                        column.expression.kind == "column"
                        and column.expression.column is not None
                    )
                    else None
                )
                result[column.output] = Column(
                    column.output,
                    value_type.name,
                    value_type.nullable,
                    integral_avg_rank=(
                        direct_input.integral_avg_rank
                        if direct_input is not None
                        else False
                    ),
                )

        elif isinstance(node, Filter):
            result = dict(schema_for(node.input))
            expression_schema = dict(result)
            for binding, column in virtual_columns.get(node.id, {}).items():
                if binding in result:
                    _fail(
                        f"node {node.id!r}",
                        f"subplan binding {binding!r} collides with an "
                        "input column",
                    )
                expression_schema[binding] = column
            predicate_type = infer_expression(
                node.predicate,
                expression_schema,
                f"node {node.id!r}.predicate",
                binary64_mode=binary64_mode,
            )
            if predicate_type.name != BOOL:
                _fail(f"node {node.id!r}.predicate", "filter predicate must be Boolean")

        elif isinstance(node, LateralApply):
            if snapshot.stage_graph is not None:
                _fail(f"node {node.id!r}", "lateral_apply requires a logical plan")
            domain, body = schema_for(node.left), schema_for(node.right)
            for bind_id, domain_column in node.bindings:
                bind = nodes.get(bind_id)
                value = domain.get(domain_column)
                if (not isinstance(bind, OuterBind) or value is None
                        or value.value_type != ValueType(bind.type, bind.nullable) or value.integral_avg_rank):
                    _fail(f"node {node.id!r}", "lateral binding must match a domain column's type and nullability")
            if any(body[name].type == VOID or domain[name].type == VOID for name in domain.keys() & body.keys()):
                _fail(f"node {node.id!r}", "lateral merge cannot shadow a Void marker")
            result = dict(domain)
            result.update((name, value) for name, value in body.items() if name not in domain)

        elif isinstance(node, OuterBind):
            if node.type == DOUBLE:
                _fail(f"node {node.id!r}", "outer_bind may not transport Double")
            result = dict(schema_for(node.input))
            if node.local_column in result:
                _fail(
                    f"node {node.id!r}.dependency",
                    f"outer dependency {node.local_column!r} collides with an inner column",
                )
            result[node.local_column] = Column(
                node.local_column,
                node.type,
                node.nullable,
            )

        elif isinstance(node, Limit):
            result = dict(schema_for(node.input))

        elif isinstance(node, Sort):
            result = dict(schema_for(node.input))
            for index, item in enumerate(node.order):
                if item.column not in result:
                    _fail(
                        f"node {node.id!r}.order[{index}]",
                        f"column {item.column!r} is not available",
                    )
                validate_order_column(
                    result[item.column],
                    item,
                    f"node {node.id!r}.order[{index}]",
                )

        elif isinstance(node, Aggregate):
            input_schema = schema_for(node.input)
            _unique(node.keys, f"node {node.id!r}.keys")
            logical_double = binary64_mode and snapshot.stage_graph is None and node.phase == "undefined"
            for key in node.keys:
                if key not in input_schema:
                    _fail(f"node {node.id!r}.keys", f"column {key!r} is not available")
                key_type = input_schema[key].type
                if key_type in OPAQUE_INPUT_TYPES or key_type == DOUBLE and not logical_double:
                    _fail(f"node {node.id!r}.keys", f"aggregate keys may not consume {key_type}")
            if not node.aggregates:
                if node.distinct_all:
                    _fail(f"node {node.id!r}.aggregates", "empty traits require distinct_all:false")
                # GROUPING SETS can expand () to a single zero-column row.
                # Only the logical case has this unconditional cardinality.
                if not node.keys and (node.phase != "undefined" or snapshot.stage_graph is not None):
                    _fail(f"node {node.id!r}.aggregates", "resultless scalar aggregate must be logical and unstaged")
            if node.distinct_all and (
                not node.keys or {trait.input for trait in node.aggregates} != set(node.keys)
            ):
                _fail(
                    f"node {node.id!r}",
                    "DistinctAll requires aliases covering exactly its nonempty grouping keys",
                )
            if sum(trait.distinct for trait in node.aggregates) > 2:
                _fail(
                    f"node {node.id!r}.aggregates",
                    "at most two direct distinct aggregate traits are modeled",
                )

            if any(t.function == "some" for t in node.aggregates):
                # All SOME arguments share one visit order. These companions
                # give the same result under every such order. Keep the staged
                # path restricted to its separately checked serial gather.
                for t in node.aggregates:
                    if t.function == "some":
                        continue
                    stable = (t.function == "count"
                              or t.function in {"min", "max"} and is_exact_group_type(t.output_type)
                              or t.function == "sum" and t.output_type in INTEGER_TYPES)
                    if snapshot.stage_graph is not None or t.distinct or t.unwrap or not stable:
                        _fail(f"node {node.id!r}.aggregates", "unsupported reduction alongside some")

            output_names = (() if node.distinct_all else node.keys) + tuple(
                trait.output for trait in node.aggregates
            )
            _unique(output_names, f"node {node.id!r} output")
            result = (
                {}
                if node.distinct_all
                else {key: input_schema[key] for key in node.keys}
            )
            for index, trait in enumerate(node.aggregates):
                trait_path = f"node {node.id!r}.aggregates[{index}]"
                input_column = input_schema.get(trait.input)
                if input_column is None:
                    _fail(trait_path, f"input column {trait.input!r} is not available")
                integral_average = _is_integral_double_average(trait)
                double_reduction = trait.binary64_reduction
                if double_reduction and (not binary64_mode or snapshot.stage_graph is not None
                                         or trait.unwrap or node.distinct_all):
                    _fail(trait_path, f"Double {trait.function} requires logical aggregation in binary64 mode")
                variance = trait.function == "stddev_samp"
                if variance and not binary64_mode:
                    _fail(trait_path, "stddev_samp requires explicit binary64 semantics")
                double_count = (binary64_mode and trait.function == "count"
                                and not trait.unwrap and trait.state is None and node.phase != "final")
                # SOME copies the chosen bits, even for NaNs and signed zeros.
                # It uses the group's shared visit order without any arithmetic.
                double_some = logical_double and trait.function == "some" and input_column.type == DOUBLE
                if input_column.type == DOUBLE and not (
                    (integral_average and node.phase == "final") or double_reduction or variance or double_count
                    or double_some or node.distinct_all and trait.function == "distinct"
                ):
                    _fail(trait_path, "aggregate inputs may not consume Double")
                if trait.output_type == DOUBLE and not (
                        integral_average or double_reduction or variance or double_some or node.distinct_all):
                    _fail(trait_path, "aggregates may not produce Double")
                if input_column.type == VOID and (
                    node.distinct_all
                    or trait.input in node.keys
                    or trait.function != "count"
                    or trait.distinct
                    or trait.unwrap
                ):
                    _fail(
                        trait_path,
                        "void may only flow transparently to a canonical count aggregate",
                    )
                exact_scalar_uint64_unwrap = _is_exact_scalar_uint64_unwrap(
                    node,
                    trait,
                    input_column,
                )
                if trait.unwrap and not exact_scalar_uint64_unwrap:
                    _fail(
                        trait_path,
                        "unwrap is modeled only for a keyless final "
                        "sum(Optional<Uint64>) with a raw Optional<Uint64> output",
                    )
                # The row evaluator masks repeated non-NULL (group, value)
                # occurrences per argument. This is exact for integer values.
                # A partial reduction would need a cross-task set union.
                integer_distinct = (
                    node.phase == "undefined" and input_column.type in INTEGER_TYPES
                    and trait.function in {"sum", "min", "max"} and not trait.unwrap
                    and trait.state is None
                )
                distinct_average = (
                    trait.function == "avg" and node.phase == "undefined" and not trait.unwrap
                    and (input_column.type in INTEGER_TYPES or decimal.is_type(input_column.type))
                )
                # Deduplicate the original integers before Welford conversion.
                # A mixed reduction would need independent visitation choices.
                distinct_deviation = (
                    variance and input_column.type in INTEGER_TYPES and not trait.unwrap
                    and node.phase == "undefined" and snapshot.stage_graph is None
                    and len(node.aggregates) == 1
                )
                # The representatives of a floating equivalence class can
                # differ in bits. COUNT ignores this choice. Other direct
                # reductions need their own visit of the surviving values.
                double_distinct = (
                    input_column.type == DOUBLE and logical_double and not trait.unwrap
                    and (double_count or double_reduction or len(node.aggregates) == 1 and variance)
                )
                if (
                    trait.distinct
                    and not node.distinct_all
                    and not double_distinct
                    and not integer_distinct
                    and not distinct_average
                    and not distinct_deviation
                    and not _is_exact_count_distinct(node, trait, input_column)
                ):
                    _fail(
                        trait_path,
                        "direct distinct is modeled only for a "
                        "phase-undefined count of a fixed-width "
                        "integer, String/Utf8 or nullable canonical Decimal with non-null "
                        "Uint64 output, or a phase-undefined sum, min or max of fixed-width integers "
                        "or avg of integers or Decimal, a single logical stddev_samp of integers, "
                        "or a logical count, sum, min, max, avg or single stddev_samp of Double",
                    )

                if node.distinct_all:
                    if trait.function != "distinct":
                        _fail(trait_path, "DistinctAll traits must use distinct")
                    if (
                        trait.input not in node.keys
                        or trait.distinct
                        or trait.unwrap
                    ):
                        _fail(
                            trait_path,
                            "DistinctAll traits must be plain distinct aliases "
                            "of grouping keys",
                        )
                    if (
                        trait.output_type != input_column.type
                        or trait.output_nullable != input_column.nullable
                    ):
                        _fail(
                            trait_path,
                            "DistinctAll output type and nullability must "
                            "match its input key",
                        )
                elif trait.function == "distinct":
                    _fail(trait_path, "distinct aggregate requires DistinctAll")
                elif trait.function == "count":
                    if trait.output_type != "Uint64" or trait.output_nullable:
                        _fail(trait_path, "count output must be non-nullable Uint64")
                elif double_reduction:
                    if input_column.type != DOUBLE or trait.output_type != DOUBLE:
                        _fail(trait_path, f"Double {trait.function} requires Double input and output")
                    if trait.output_nullable != (input_column.nullable or not node.keys and node.phase != "intermediate"):
                        _fail(trait_path, f"Double {trait.function} output must match its input and group nullability")
                    if trait.binary64_average:
                        # Padding in a UNION ALL may make the final argument
                        # optional even for a required source. Dataflow below
                        # still checks the exact state at its unique producer.
                        padded = node.phase == "final" and input_column.nullable
                        if (type(trait.state.nullable) is not bool
                                or trait.state != binary64_average_state(trait.state.nullable)
                                or not padded and trait.state.nullable != input_column.nullable):
                            _fail(trait_path, "Double avg state must match its Double input and nullability")
                    elif trait.state is not None:
                        _fail(trait_path, f"Double {trait.function} cannot consume aggregate state")
                elif trait.function == "sum" and input_column.type == "Interval":
                    if (node.phase != "undefined" or snapshot.stage_graph is not None or trait.distinct
                            or trait.unwrap or trait.state is not None or trait.output_type != "Interval"
                            or not trait.output_nullable):
                        _fail(trait_path, "Interval SUM must be a complete logical Optional<Interval> reduction")
                elif trait.function == "sum":
                    expected_type = sum_result_type(input_column.type)
                    if expected_type is None:
                        _fail(trait_path, f"sum does not support {input_column.type!r}")
                    if trait.output_type != expected_type:
                        _fail(
                            trait_path,
                            f"sum output type must be {expected_type!r}, got {trait.output_type!r}",
                        )
                    expected_nullable = input_column.nullable
                    if (
                        not node.keys
                        and node.phase != "intermediate"
                        and not _is_final_count_sum(node, nodes, trait.input)
                    ):
                        expected_nullable = True
                    if trait.output_nullable != expected_nullable:
                        _fail(
                            trait_path,
                            "sum output nullability does not match its input, phase, and keys",
                        )
                elif trait.function in {"max", "min", "some"}:
                    function = trait.function
                    if function == "some" and node.phase != "undefined" and snapshot.stage_graph is None:
                        _fail(trait_path, "partial some requires a validated stage graph")
                    if not double_some and not is_exact_group_type(input_column.type):
                        _fail(
                            trait_path,
                            f"{function} does not support {input_column.type!r}; "
                            "only modeled ordered scalar types are supported",
                        )
                    if trait.output_type != input_column.type:
                        _fail(
                            trait_path,
                            f"{function} output type must exactly match its input "
                            f"{input_column.type!r}, got {trait.output_type!r}",
                        )
                    expected_nullable = input_column.nullable
                    if not node.keys and node.phase != "intermediate":
                        expected_nullable = True
                    if trait.output_nullable != expected_nullable:
                        _fail(
                            trait_path,
                            f"{function} output nullability does not match its "
                            "input, phase, and keys",
                        )
                elif variance:
                    state = trait.state
                    if not isinstance(state, VarianceStateType) or state != VarianceStateType(state.source_type, state.nullable):
                        _fail(trait_path, "stddev_samp requires the exact binary64 Welford state descriptor")
                    if state.source_type != DOUBLE and integer_bounds(state.source_type) is None:
                        _fail(trait_path, "stddev_samp source must be an integer or Double")
                    expected_input = DOUBLE if node.phase == "final" else state.source_type
                    if input_column.type != expected_input or input_column.nullable != state.nullable:
                        _fail(trait_path, "stddev_samp input must match its physical state source and nullability")
                    expected_nullable = state.nullable or (not node.keys and node.phase != "intermediate")
                    if trait.output_type != DOUBLE or trait.output_nullable != expected_nullable:
                        _fail(trait_path, "stddev_samp output must be Double with exact input/phase nullability")
                elif trait.function == "avg":
                    if integral_average:
                        _validate_integral_double_average(
                            node,
                            trait,
                            input_column,
                            trait_path,
                        )
                    else:
                        if not decimal.is_type(input_column.type):
                            _fail(
                                trait_path,
                                f"avg does not support {input_column.type!r}; "
                                "only Decimal is modeled",
                            )
                        if trait.output_type != input_column.type:
                            _fail(
                                trait_path,
                                "avg output type must exactly match its Decimal input "
                                f"{input_column.type!r}, got {trait.output_type!r}",
                            )
                        # A padded UnionAll can widen the carrier to Optional
                        # without changing the producer's state descriptor.
                        padded = (node.phase == "final" and input_column.nullable
                                  and isinstance(nodes[node.input], UnionAll))
                        expected_state = AverageStateType(
                            sum_type=decimal.sum_type(input_column.type) or "",
                            count_type="Uint64",
                            nullable=trait.state.nullable if padded else input_column.nullable,
                        )
                        if trait.state != expected_state:
                            _fail(
                                f"{trait_path}.state",
                                "avg state must be the exact "
                                f"({expected_state.sum_type}, Uint64) accumulator "
                                f"with nullable={str(expected_state.nullable).lower()}",
                            )
                        expected_nullable = input_column.nullable
                        if not node.keys and node.phase != "intermediate":
                            expected_nullable = True
                        if trait.output_nullable != expected_nullable:
                            _fail(
                                trait_path,
                                "avg output nullability does not match its input, phase, and keys",
                            )

                result[trait.output] = Column(
                    trait.output,
                    trait.output_type,
                    False
                    if exact_scalar_uint64_unwrap
                    else trait.output_nullable,
                    integral_avg_rank=(
                        integral_average and node.phase != "intermediate"
                    ),
                )

        elif isinstance(node, Join):
            left = schema_for(node.left)
            right = schema_for(node.right)
            overlap = left.keys() & right.keys()
            if overlap and node.kind not in {
                "left_semi",
                "left_anti",
                "right_semi",
                "right_anti",
            }:
                _fail(
                    f"node {node.id!r}",
                    "join inputs share columns outside a one-sided join: "
                    f"{', '.join(sorted(overlap))}",
                )
            if overlap and not (
                node.predicate.kind == "literal"
                and node.predicate.result_type == BOOL
                and node.predicate.nullable is False
                and node.predicate.value is True
            ):
                _fail(
                    f"node {node.id!r}.predicate",
                    "a one-sided join with shared input columns requires "
                    "a literal true residual predicate",
                )
            for index, key in enumerate(node.keys):
                key_path = f"node {node.id!r}.keys[{index}]"
                left_column = left.get(key.left)
                if left_column is None:
                    _fail(
                        f"{key_path}.left",
                        f"column {key.left!r} is not available from the left input",
                    )
                right_column = right.get(key.right)
                if right_column is None:
                    _fail(
                        f"{key_path}.right",
                        f"column {key.right!r} is not available from the right input",
                    )
                if type(key.equal_nulls) is not bool:
                    _fail(key_path, "equal_nulls must be Boolean")
                if key.equal_nulls and (
                    left_column.type != right_column.type
                    or not supports_null_equal_join(left_column.type)
                ):
                    _fail(key_path, "null-equal join keys require identical reviewed scalar types")
                if left_column.type == DOUBLE or right_column.type == DOUBLE:
                    _fail(key_path, "join keys may not consume Double")
                if not equality_comparison_compatible(
                    left_column.type,
                    right_column.type,
                ):
                    _fail(
                        key_path,
                        "join key equality type mismatch: "
                        f"{left_column.type!r} and {right_column.type!r}",
                    )
            predicate_type = infer_expression(
                node.predicate,
                left | right,
                f"node {node.id!r}.predicate",
                binary64_mode=binary64_mode,
            )
            if predicate_type.name != BOOL:
                _fail(f"node {node.id!r}.predicate", "join predicate must be Boolean")

            if node.kind in {"left_semi", "left_anti"}:
                result = dict(left)
            elif node.kind in {"right_semi", "right_anti"}:
                result = dict(right)
            elif node.kind == "left":
                result = left | _nullable_columns(right)
            elif node.kind == "right":
                result = _nullable_columns(left) | right
            elif node.kind in {"full", "exclusion"}:
                result = _nullable_columns(left) | _nullable_columns(right)
            else:
                result = left | right

        elif isinstance(node, UnionAll):
            _unique(node.output, f"node {node.id!r} output")
            if any(len(item.columns) != len(node.output) for item in node.inputs):
                _fail(f"node {node.id!r}", "every union input must match the output arity")
            input_schemas = [schema_for(item.node) for item in node.inputs]
            result = {}
            for position, output_name in enumerate(node.output):
                inputs: list[Column] = []
                for item, input_schema in zip(node.inputs, input_schemas):
                    input_name = item.columns[position]
                    if input_name not in input_schema:
                        _fail(f"node {node.id!r}", f"union column {input_name!r} is not available")
                    inputs.append(input_schema[input_name])
                if len({column.type for column in inputs}) != 1:
                    _fail(f"node {node.id!r}", f"union output {output_name!r} has mismatched types")
                result[output_name] = Column(
                    output_name,
                    inputs[0].type,
                    any(column.nullable for column in inputs),
                    integral_avg_rank=all(
                        column.integral_avg_rank for column in inputs
                    ),
                )

        else:
            raise AssertionError(f"unknown node class {type(node).__name__}")

        visiting.remove(node_id)
        schemas[node_id] = result
        return result

    root_schema = schema_for(snapshot.plan.root)
    subplan_schemas = {
        subplan.binding: schema_for(subplan.root)
        for subplan in snapshot.plan.subplans
    }
    unreachable = nodes.keys() - schemas.keys()
    if unreachable:
        _fail(
            "snapshot.plan.nodes",
            f"nodes are not reachable from the root: {', '.join(sorted(unreachable))}",
        )
    for column in snapshot.plan.output:
        if column not in root_schema:
            _fail("snapshot.plan.output", f"column {column!r} is not produced by the root")

    main_nodes = _plan_descendants(nodes, snapshot.plan.root)
    subplan_nodes = {
        subplan.binding: _plan_descendants(nodes, subplan.root)
        for subplan in snapshot.plan.subplans
    }
    subplans_by_binding = {
        subplan.binding: subplan
        for subplan in snapshot.plan.subplans
    }
    subplan_roots = {subplan.root for subplan in snapshot.plan.subplans}
    all_bindings = frozenset(
        subplan.binding for subplan in snapshot.plan.subplans
    )
    nested_bindings_by_owner = {
        owner_binding: frozenset(
            nested_binding
            for node_id in owner_nodes
            for nested_binding in _node_expression_columns(nodes[node_id])
            if nested_binding in all_bindings
        )
        for owner_binding, owner_nodes in subplan_nodes.items()
    }

    def exact_nested_binding(owner, nested):
        if isinstance(owner, InSubplan):
            return isinstance(nested, (InSubplan, ScalarSubplan))
        # A scalar invoked by the main plan may test a fixed inner bag.
        # The lookup and predicate bind the immediate consumer's columns.
        # No choice, error, capture or third invocation may enter via that bag.
        return (isinstance(owner, ScalarSubplan) and all(c in main_nodes for c in owner.consumers)
                and isinstance(nested, (InSubplan, ExistsSubplan)) and not nested.bound_body
                and not nested_bindings_by_owner[nested.binding]
                and (nested.predicate is None or _total_probe_expression(nested.predicate))
                and _closed_probe_input(nested.root, nodes, virtual_columns))

    nested_error = ("unsupported nested binding: IN accepts a leaf scalar or one-level IN, "
                    "and a top-level scalar accepts a deterministic leaf IN or EXISTS")
    lateral_owned = set()
    free = {}
    if any(isinstance(node, (OuterBind, LateralApply)) for node in snapshot.plan.nodes):
        # schema_for inserts nodes after their inputs. Track free captures through
        # shared DAGs so a bound subtree cannot escape to a sibling or main root.
        for node_id in schemas:
            node = nodes[node_id]
            if isinstance(node, LateralApply):
                declared = {bind for bind, _ in node.bindings}
                if free[node.right] != declared or not declared.isdisjoint(lateral_owned):
                    _fail(f"node {node.id!r}", "lateral bindings must own exactly the free captures of the right input")
                lateral_owned.update(declared)
                free[node_id] = free[node.left]
            else:
                children = plan_node_inputs(node)
                captures = free[children[0]] if len(children) == 1 else frozenset().union(*(free[i] for i in children))
                free[node_id] = captures | {node.id} if isinstance(node, OuterBind) else captures
        for root in (snapshot.plan.root, *subplan_roots):
            if free[root] & lateral_owned:
                _fail(f"node {root!r}", "lateral capture escapes its owning right input")
    outer_bind_owners: dict[str, list[str]] = {
        node.id: []
        for node in snapshot.plan.nodes
        if isinstance(node, OuterBind) and node.id not in lateral_owned
    }

    def has_observable_error(node_ids: frozenset[str]) -> bool:
        return any(
            (
                isinstance(nodes[node_id], Limit)
                and nodes[node_id].ensure_at_most_one
            )
            or (
                isinstance(nodes[node_id], Project)
                and any(
                    column.error_on_null
                    for column in nodes[node_id].columns
                )
            )
            for node_id in node_ids
        )

    for node in snapshot.plan.nodes:
        leaked_bindings = all_bindings & schemas[node.id].keys()
        if leaked_bindings:
            _fail(
                f"node {node.id!r}",
                "subplan bindings must remain virtual and may not appear "
                "in relational output: "
                + ", ".join(sorted(leaked_bindings)),
            )
    for index, subplan in enumerate(snapshot.plan.subplans):
        path = f"snapshot.plan.subplans[{index}]"
        schema = subplan_schemas[subplan.binding]
        if has_bound_body(subplan):
            binds = [nodes[i] for i in free.get(subplan.root, ())]
            label = "scalar" if isinstance(subplan, ScalarSubplan) else "Boolean"
            if {b.dependency for b in binds} != set(subplan.dependencies):
                _fail(f"{path}.dependencies", f"correlated {label} dependency disagrees with outer_bind")
            consumer = nodes[subplan.consumers[0]]
            outer_schema = schemas[consumer.input]
            for bind in binds:
                assert isinstance(bind, OuterBind)
                outer_bind_owners[bind.id].append(subplan.binding)
                if bind.id in main_nodes:
                    _fail(f"node {bind.id!r}", "outer_bind may not be reachable from the main plan")
                if bind.dependency not in outer_schema:
                    _fail(f"{path}.dependencies", f"outer column {bind.dependency!r} is not available to the consumer")
                if outer_schema[bind.dependency] != Column(bind.dependency, bind.type, bind.nullable):
                    _fail(f"{path}.dependencies", "outer_bind type or nullability disagrees with its consumer input")
            if any(free[i] and isinstance(nodes[i], (Aggregate, Limit, Sort)) and nodes[i].phase != "undefined"
                   for i in subplan_nodes[subplan.binding]):
                _fail(f"{path}.root", f"correlated {label} operators require undefined logical phases")
        elif isinstance(subplan, ScalarSubplan) and free.get(subplan.root):
            _fail(f"{path}.root", "an uncorrelated scalar root may not contain outer_bind")
        elif isinstance(subplan, ExistsSubplan) and free.get(subplan.root):
            _fail(f"{path}.root", "scalar outer_bind escapes into an EXISTS subplan")
        if (
            isinstance(subplan, ExistsSubplan)
            and has_observable_error(subplan_nodes[subplan.binding])
        ):
            _fail(
                f"{path}.root",
                "EXISTS roots with observable error outcomes are not modeled",
            )
        if (
            isinstance(subplan, InSubplan)
            and has_observable_error(subplan_nodes[subplan.binding])
        ):
            _fail(
                f"{path}.root",
                "IN roots with observable error outcomes are not modeled",
            )
        if (
            isinstance(subplan, ExistsSubplan)
            and subplan.predicate is not None
            and any(
                isinstance(nodes[node_id], Limit)
                or (
                    isinstance(nodes[node_id], Sort)
                    and nodes[node_id].limit is not None
                )
                or (
                    isinstance(nodes[node_id], Scan)
                    and nodes[node_id].pushed_limit is not None
                )
                for node_id in subplan_nodes[subplan.binding]
            )
        ):
            _fail(
                f"{path}.root",
                "correlated EXISTS roots with per-invocation row selection are not modeled",
            )
        if isinstance(subplan, ScalarSubplan):
            actual = schema.get(subplan.output.column)
            if actual is None:
                _fail(
                    f"{path}.output",
                    "declared scalar output column is not produced by its root",
                )
            expected = Column(
                subplan.output.column,
                subplan.output.type,
                subplan.output.nullable,
            )
            if actual != expected:
                _fail(
                    f"{path}.output",
                    "declared scalar output schema does not match its root",
                )
        elif isinstance(subplan, ExistsSubplan):
            if subplan.predicate is not None:
                assert subplan.dependencies
                consumer = nodes[subplan.consumers[0]]
                assert isinstance(consumer, (Project, Filter))
                outer_schema = schemas[consumer.input]
                predicate = subplan.predicate
                predicate_schema = dict(schema)
                total_probe = _closed_probe_input(subplan.root, nodes, virtual_columns) and _total_probe_expression(predicate)
                if not total_probe and len(subplan.dependencies) > 2:
                    _fail(f"{path}.dependencies", "EXISTS over this input supports at most two outer dependencies")
                correlations: list[tuple[str, str]] = []
                two_dependencies = len(subplan.dependencies) == 2
                if two_dependencies and not total_probe:
                    for conjunct in _conjuncts(predicate):
                        columns = expression_columns(conjunct)
                        if sum(
                            dependency in columns
                            for dependency in subplan.dependencies
                        ) > 1:
                            _fail(
                                f"{path}.predicate",
                                "two-dependency EXISTS requires each outer "
                                "dependency in a separate conjunct",
                            )
                for dependency in subplan.dependencies:
                    outer_column = outer_schema.get(dependency)
                    if outer_column is None:
                        _fail(
                            f"{path}.dependencies",
                            f"outer column {dependency!r} is not available to the consumer",
                        )
                    if dependency in schema:
                        _fail(
                            f"{path}.dependencies",
                            f"outer column {dependency!r} collides with an inner column",
                        )
                    predicate_schema[dependency] = outer_column
                    if total_probe:
                        continue
                    comparison_kind, inner_column = _direct_correlation(
                        predicate,
                        dependency,
                        schema,
                        f"{path}.predicate",
                        "correlated EXISTS",
                        "the subplan root",
                        allow_inequality=two_dependencies,
                    )
                    inner_column_type = schema[inner_column]
                    if outer_column.type != inner_column_type.type:
                        _fail(
                            f"{path}.predicate",
                            "EXISTS correlation column types must match exactly",
                        )
                    correlations.append((comparison_kind, inner_column))
                if two_dependencies and not total_probe:
                    if {kind for kind, _inner in correlations} != {"eq", "ne"}:
                        _fail(
                            f"{path}.predicate",
                            "two-dependency EXISTS requires exactly one direct "
                            "equality and one direct inequality",
                        )
                    if len({inner for _kind, inner in correlations}) != 2:
                        _fail(
                            f"{path}.predicate",
                            "two-dependency EXISTS correlations must reference "
                            "distinct inner columns",
                        )
                predicate_type = infer_expression(
                    predicate,
                    predicate_schema,
                    f"{path}.predicate",
                    binary64_mode=binary64_mode,
                )
                if predicate_type.name != BOOL:
                    _fail(f"{path}.predicate", "EXISTS predicate must be Boolean")
        else:
            assert isinstance(subplan, InSubplan)
            actual_output = schema.get(subplan.output.column)
            expected_output = Column(
                subplan.output.column,
                subplan.output.type,
                subplan.output.nullable,
            )
            if subplan.element is None and actual_output is None:
                _fail(
                    f"{path}.output",
                    "declared IN output column is not produced by its root",
                )
            if subplan.element is None and actual_output != expected_output:
                _fail(
                    f"{path}.output",
                    "declared IN output schema does not match its root",
                )
            if not subplan.bound_body and free.get(subplan.root):
                _fail(
                    f"{path}.root",
                    "an uncorrelated IN root may not contain outer_bind",
                )

            consumer = nodes[subplan.consumers[0]]
            assert isinstance(consumer, (Project, Filter))
            outer_schema = schemas[consumer.input]
            if subplan.predicate is not None:
                # A closed deterministic bag is the same input for each probe.
                # A limit, a throwing projection or a nested binding could require a
                # fresh outcome for each consumer row and may not be shared this way.
                if not _closed_probe_input(subplan.root, nodes, virtual_columns):
                    _fail(f"{path}.root", "correlated IN requires a closed deterministic input")
                deps = set(subplan.dependencies)
                if not deps <= outer_schema.keys() or not deps.isdisjoint(schema):
                    _fail(f"{path}.dependencies", "missing or shadowed outer IN dependency")
                scope = {k: outer_schema[k] for k in deps} | schema
                expressions = [subplan.predicate]
                if subplan.element is not None:
                    element = infer_expression(subplan.element, scope, f"{path}.element", binary64_mode=binary64_mode)
                    if element != expected_output.value_type:
                        _fail(f"{path}.element", "correlated IN element disagrees with the declared output")
                    expressions.append(subplan.element)
                if not all(_total_probe_expression(term) for term in expressions):
                    _fail(f"{path}.predicate", "correlated IN requires a total scalar predicate")
                if infer_expression(subplan.predicate, scope, f"{path}.predicate", binary64_mode=binary64_mode).name != BOOL:
                    _fail(f"{path}.predicate", "correlated IN predicate must be Boolean")
            actual_lookup = outer_schema.get(subplan.lookup.column)
            expected_lookup = Column(
                subplan.lookup.column,
                subplan.lookup.type,
                subplan.lookup.nullable,
            )
            if actual_lookup is None:
                _fail(
                    f"{path}.lookup",
                    "declared IN lookup column is not available to the consumer",
                )
            if actual_lookup != expected_lookup:
                _fail(
                    f"{path}.lookup",
                    "declared IN lookup schema does not match the consumer input",
                )
        if subplan.root in main_nodes:
            _fail(
                f"{path}.root",
                "subplan root is nested in the main relational plan",
            )
        nested_roots = (
            subplan_nodes[subplan.binding] & subplan_roots
        ) - {subplan.root}
        if nested_roots:
            _fail(
                f"{path}.root",
                "nested subplans are not modeled",
            )
        for nested_binding in sorted(
            nested_bindings_by_owner[subplan.binding]
        ):
            nested = subplans_by_binding[nested_binding]
            if not exact_nested_binding(subplan, nested):
                _fail(f"{path}.root", nested_error)
            if (
                isinstance(nested, InSubplan)
                and nested_bindings_by_owner[nested.binding]
            ):
                _fail(
                    f"{path}.root",
                    "a nested IN binding must be closed and may not consume "
                    "another subplan binding",
                )
        if (
            isinstance(subplan, ExistsSubplan)
            and subplan.predicate is not None
            and expression_columns(subplan.predicate) & all_bindings
        ):
            _fail(
                f"{path}.predicate",
                "EXISTS predicate may not reference subplan bindings",
            )
        for consumer_id in subplan.consumers:
            owner_bindings = tuple(
                owner_binding
                for owner_binding, owner_nodes in subplan_nodes.items()
                if consumer_id in owner_nodes
            )
            context_count = (
                int(consumer_id in main_nodes) + len(owner_bindings)
            )
            if context_count != 1:
                _fail(
                    f"{path}.consumers",
                    "a subplan consumer must belong to exactly one plan root",
                )
            if owner_bindings:
                owner = subplans_by_binding[owner_bindings[0]]
                if not exact_nested_binding(owner, subplan):
                    _fail(f"{path}.consumers", nested_error)
    for node_id, owners in outer_bind_owners.items():
        if len(owners) != 1:
            _fail(
                f"node {node_id!r}",
                "outer_bind must belong to exactly one correlated subplan root",
            )
    average_state_carriers = _validate_average_state_dataflow(
        snapshot,
        schemas,
    )
    _validate_error_projection_dataflow(snapshot)
    checked_concat_corridor(snapshot)
    # Admission is stronger than expression typing: supported windows have
    # whole-plan premises. Import here to keep the IR definitions independent
    # of their capability checks during module initialization.
    from .window_admission import validate_window_dataflow
    validate_window_dataflow(snapshot, schemas)
    _validate_void_dataflow(snapshot, schemas)
    _validate_stage_graph(snapshot, schemas, average_state_carriers)
    if snapshot.stage_graph is not None:
        from .some_reduction import selection, staged_some
        if staged_some(snapshot) and selection(snapshot) is None:
            _fail("snapshot.stage_graph", "staged SOME requires a global reduction over a scan with one serial gather")
    return schemas
