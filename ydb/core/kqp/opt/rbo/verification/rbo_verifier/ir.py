"""Public semantic IR. Keep the same API for the adapter, tests and offline clients.

Use model for operator definitions, snapshot for whole-plan checks and
snapshot_reader for syntax. Decoding always goes through prepare_snapshot.
"""

from __future__ import annotations

from pathlib import Path
from typing import Any

from .effects import closed_probe_input as _closed_probe_input
from .effects import total_probe_expression as _total_probe_expression
from .json_input import JsonInputError, decode_json
from .list_parameters import LIST_TYPES as LIST_TYPES
from .model import (  # noqa: F401
    AGGREGATE_FUNCTIONS, AGGREGATE_STATES, Aggregate, AggregateTrait, AverageStateType,
    BINARY32_ORDER_COMPARISON, BINARY64_ORDER_COMPARISON, BINARY64_SEMANTIC_MODE, CheckedConcatCorridor, Column,
    DECIMAL_KEY_ORDERS, FLOAT_ORDER_COMPARISON, FLOAT_ORDER_TAGS,
    DECIMAL_PEER_COMPARISON, DOUBLE_TESTS, DOUBLE_UNARY, EmptySource, ExistsSubplan, Expr, FORMAT, Filter, HASH_FUNCTIONS,
    INTEGRAL_AVG_RANK_COMPARISON, INTEGRAL_DOUBLE_AVERAGE_STATE, InSubplan, JOIN_KINDS, Join, JoinKey,
    LateralApply, Limit, LookupKey, MAX_BOUND_DEPTH, MAX_EXPR_DEPTH, MAX_EXPR_NODES, MAX_STATIC_IN_ITEMS,
    MAX_WHOLE_PARTITION_WINDOWS_PER_SNAPSHOT, MAX_WINDOW_RANKS_PER_PROJECT, MAX_WINDOW_RANKS_PER_SNAPSHOT,
    MAX_WINDOW_ROWS_PER_PROJECT, MAX_WINDOW_ROWS_PER_SNAPSHOT, MAX_WINDOW_ROWS_PROJECTS_PER_SNAPSHOT, MarkJoin,
    ModuloShards, NATIVE_UDF_FINGERPRINT_PREFIX, NativeContextBoundary, NativePartitionStep, NativeWindowProgram,
    OPAQUE_DOUBLE_FINGERPRINT_PREFIX, OPAQUE_FINGERPRINT_PREFIX, OPERATOR_PHASES, OuterBind, Plan, PlanNode,
    PointLookup, Project, Projection, Q51_PRICE_TYPE, Q51_WINDOW_NAMES, RE2_FILTER_PREFIX,
    RESTRICTED_CONCAT_FINGERPRINT_PREFIX, RequiredGroupBound, ResultObservation, STAGE_CONNECTION_FIELDS,
    STAGE_CONNECTION_KINDS, ScalarSubplan, Scan, ScanColumn, SnapshotError, Sort, SortOrder, Stage, StageEdge,
    StageGraph, StageOutput, Subplan, SubplanOutput, Table, UnionAll, UnionInput, UniqueKey, VERSION, ValueType,
    VarianceStateType, WHOLE_PARTITION_DECIMAL_SUM_TYPE, WINDOW_FRAME_KINDS, WINDOW_KINDS, WINDOW_ORDERED_KINDS,
    WINDOW_PARTITION_KINDS, WINDOW_PEER_ORDER_KINDS, WINDOW_RANKING_KINDS, WINDOW_RANK_FRAME,
    WINDOW_RANK_ORDER_TYPE, WINDOW_RANK_RESULT_TYPE, WINDOW_ROWS_KINDS, WINDOW_ROWS_ORDER_TYPE,
    WINDOW_ROWS_PARTITION_TYPE, WindowFrame, _bool, _checked_concat_count, _conjuncts,
    _disjuncts, _expression_kind_count, _fail, _index, _node_expressions, _plan_descendants, _shard_origin,
    _string, _unique, _validate_limit_literal, _validate_literal, _validate_parameter,
    _validate_stored_column, binary64_average_state, checked_concat_corridor, column_scan_limit,
    column_shard_routes, decode_table_identity, expression_columns, has_bound_body, plan_node_inputs,
    query_parameters, snapshot_expressions, stage_input_slots, storage_scan_keys, uses_binary64, validate_catalog,
)
from .plan_schema import resolve_physical_keys
from .snapshot import Snapshot, validate_snapshot
from .snapshot_reader import _decode_snapshot, read_catalog
from .stage_validation import stage_task_counts as stage_task_counts
from .types import (  # noqa: F401  Public scalar types also used by the inspector.
    BOOL, DATE, DATE_TIME_BOUNDS, DOUBLE, INTEGER_TYPES, OPAQUE_INPUT_TYPES, STRING_TYPES,
    TEXT_CONVERSIONS, TOTAL_TEXT_PREDICATES, UNICODE_TEXT, UTC_TYPES, integer_bounds, is_scalar_type,
    key_matches_itself, partition_reduction_type, scalar_kind, supports_parameter,
)


def parse_snapshot(value: Any) -> Snapshot:
    snapshot, _ = parse_snapshot_with_schemas(value)
    return snapshot


def parse_catalog(value: Any) -> tuple[Table, ...]:
    """Decode catalog syntax. Use validate_catalog to check storage facts in the selected mode."""
    return read_catalog(value)


def parse_snapshot_with_schemas(value: Any) -> tuple[Snapshot, dict[str, dict[str, Column]]]:
    """The native adapter must compare its annotations with these very schemas."""
    return prepare_snapshot(_decode_snapshot(value))


def prepare_snapshot(snapshot: Snapshot) -> tuple[Snapshot, dict[str, dict[str, Column]]]:
    """Resolve physical key comparisons once their input types are known."""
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
