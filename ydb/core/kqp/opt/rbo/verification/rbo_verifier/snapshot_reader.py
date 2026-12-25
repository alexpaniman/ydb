"""Strict JSON decoding for version-one semantic snapshots.

This module checks field names, wire types and construction limits. All
public snapshot loaders in ir.py also validate names, types and dataflow.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Mapping, Sequence

from . import decimal
from .list_parameters import LIST_TYPES
from .types import (
    BIT_BINARY, BOOL, DATE, DOUBLE, SCALAR_EXTREMA, TEMPORAL_UNARY, TEXT_CONVERSIONS, TOTAL_TEXT_PREDICATES,
    UNICODE_CASE, UNICODE_TEXT, VOID, integer_bounds, is_scalar_type, supports_parameter, supports_stable_pickle,
)
from .ir import (
    AGGREGATE_STATES,
    Aggregate, AggregateTrait, AverageStateType, BINARY64_ORDER_COMPARISON, BINARY64_SEMANTIC_MODE, Column,
    DOUBLE_UNARY, EmptySource, ExistsSubplan, Expr, FORMAT, Filter, HASH_FUNCTIONS, INTEGRAL_AVG_RANK_COMPARISON,
    INTEGRAL_DOUBLE_AVERAGE_STATE, InSubplan, Join, JoinKey, LateralApply, Limit, LookupKey, MAX_BOUND_DEPTH,
    MAX_EXPR_DEPTH, MAX_EXPR_NODES, MAX_STATIC_IN_ITEMS, OPAQUE_DOUBLE_FINGERPRINT_PREFIX, OuterBind, Plan,
    PlanNode, PointLookup, Project, Projection, RESTRICTED_CONCAT_FINGERPRINT_PREFIX, STAGE_CONNECTION_KINDS,
    ScalarSubplan, Scan, ScanColumn, Snapshot, Sort, SortOrder, Stage, StageEdge, StageGraph, StageOutput,
    Subplan, SubplanOutput, Table, UnionAll, UnionInput, UniqueKey, VERSION, VarianceStateType,
    WHOLE_PARTITION_DECIMAL_SUM_TYPE, WINDOW_FRAME_KINDS, WINDOW_ORDERED_KINDS, WINDOW_PARTITION_KINDS,
    WINDOW_RANK_FRAME, WINDOW_RANK_RESULT_TYPE, WINDOW_ROWS_KINDS, WindowFrame, _bool, _fail, _string, _unique,
    _validate_literal, binary64_average_state,
)


@dataclass(slots=True)
class _ExprBudget:
    """One expanded-node and structural-depth budget for a complete expression."""

    nodes: int = 0

    def charge(self, path: str, depth: int) -> None:
        if depth > MAX_EXPR_DEPTH:
            _fail(
                path,
                f"expression structural depth exceeds the audit limit of {MAX_EXPR_DEPTH}",
            )
        self.nodes += 1
        if self.nodes > MAX_EXPR_NODES:
            _fail(
                path,
                f"expanded expression node count exceeds the audit limit of {MAX_EXPR_NODES}",
            )


def _object(value: Any, path: str) -> Mapping[str, Any]:
    if not isinstance(value, Mapping):
        _fail(path, "expected an object")
    return value


def _array(value: Any, path: str) -> Sequence[Any]:
    if not isinstance(value, list):
        _fail(path, "expected an array")
    return value


def _index(value: Any, path: str) -> int:
    if type(value) is not int or value < 0:
        _fail(path, "expected a non-negative integer")
    return value


def _keys(
    value: Mapping[str, Any],
    required: set[str],
    path: str,
    optional: set[str] | None = None,
) -> None:
    optional = optional or set()
    missing = required - value.keys()
    unknown = value.keys() - required - optional
    if missing:
        _fail(path, f"missing fields: {', '.join(sorted(missing))}")
    if unknown:
        _fail(path, f"unknown fields: {', '.join(sorted(unknown))}")


def _scalar_type(value: Any, path: str) -> str:
    result = _string(value, path)
    if not is_scalar_type(result):
        _fail(path, f"unsupported scalar type {result!r}")
    return result


def _parse_average_state(value: Any, path: str) -> AverageStateType:
    state = _object(value, path)
    if state.get("kind") == "binary64_average_v1":
        _keys(state, {"kind", "source_type", "sum_type", "count_type", "nullable"}, path)
        expected = binary64_average_state(_bool(state["nullable"], f"{path}.nullable"))
        if any(state[key] != getattr(expected, key) for key in state):
            _fail(path, "Double avg requires Double input and sum with a Uint64 count")
        return expected
    if "kind" not in state:
        _keys(state, {"sum_type", "count_type", "nullable"}, path)
        return AverageStateType(
            sum_type=_scalar_type(state["sum_type"], f"{path}.sum_type"),
            count_type=_scalar_type(state["count_type"], f"{path}.count_type"),
            nullable=_bool(state["nullable"], f"{path}.nullable"),
        )

    _keys(
        state,
        {
            "kind",
            "source_type",
            "sum_type",
            "count_type",
            "nullable",
            "exact_when_count_at_most",
        },
        path,
    )
    kind = _string(state["kind"], f"{path}.kind")
    if kind != INTEGRAL_DOUBLE_AVERAGE_STATE.kind:
        _fail(f"{path}.kind", f"unsupported avg state kind {kind!r}")
    return AverageStateType(
        sum_type=_scalar_type(state["sum_type"], f"{path}.sum_type"),
        count_type=_scalar_type(state["count_type"], f"{path}.count_type"),
        nullable=_bool(state["nullable"], f"{path}.nullable"),
        kind=kind,
        source_type=_scalar_type(
            state["source_type"],
            f"{path}.source_type",
        ),
        exact_when_count_at_most=_index(
            state["exact_when_count_at_most"],
            f"{path}.exact_when_count_at_most",
        ),
    )


def _parse_variance_state(value: Any, path: str) -> VarianceStateType:
    state = _object(value, path)
    _keys(state, {"kind", "source_type", "nullable", "mean_type", "count_type", "m2_type"}, path)
    source_type = _scalar_type(state["source_type"], f"{path}.source_type")
    expected = VarianceStateType(source_type, _bool(state["nullable"], f"{path}.nullable"))
    if any(state[field] != getattr(expected, field) for field in ("kind", "mean_type", "count_type", "m2_type")):
        _fail(path, "stddev_samp requires the exact binary64 Welford state descriptor")
    if source_type != DOUBLE and integer_bounds(source_type) is None:
        _fail(path, "stddev_samp source must be an integer or Double")
    return expected


def binary64_literal_bits(value: Any, path: str) -> int:
    """Read the exact payload format shared by plan literals and replay inputs."""
    obj = _object(value, path)
    _keys(obj, {"bits"}, path)
    bits = _string(obj["bits"], f"{path}.bits")
    if len(bits) != 16 or any(char not in "0123456789abcdef" for char in bits):
        _fail(path, "Double literal requires exactly 16 lowercase hexadecimal bit digits")
    return int(bits, 16)


def _literal(value: Any, scalar_type: str, path: str) -> bool | int | str | decimal.Literal:
    if scalar_type == DOUBLE:
        return binary64_literal_bits(value, path)
    if decimal.is_type(scalar_type):
        return _decimal_literal(value, scalar_type, path)
    _validate_literal(value, scalar_type, path)
    return value


def _decimal_literal(value: Any, scalar_type: str, path: str) -> decimal.Literal:
    obj = _object(value, path)
    kind = _string(obj.get("kind"), f"{path}.kind")
    if kind == decimal.FINITE:
        _keys(obj, {"kind", "scaled"}, path)
        scaled = _string(obj["scaled"], f"{path}.scaled")
        try:
            result = decimal.Literal(kind, decimal.parse_scaled_integer(scaled))
            decimal.literal_code(result, scalar_type)
        except ValueError as error:
            _fail(path, str(error))
        return result
    if kind in {decimal.POS_INF, decimal.NEG_INF, decimal.NAN_KIND}:
        _keys(obj, {"kind"}, path)
        return decimal.Literal(kind)
    _fail(f"{path}.kind", f"unsupported Decimal literal kind {kind!r}")


def parse_expression(
    value: Any,
    path: str,
    bound_depth: int = 0,
    *,
    budget: _ExprBudget | None = None,
    structural_depth: int = 1,
) -> Expr:
    active_budget = _ExprBudget() if budget is None else budget
    active_budget.charge(path, structural_depth)

    def parse_child(
        child: Any,
        child_path: str,
        child_bound_depth: int = bound_depth,
    ) -> Expr:
        return parse_expression(
            child,
            child_path,
            child_bound_depth,
            budget=active_budget,
            structural_depth=structural_depth + 1,
        )

    obj = _object(value, path)
    kind = _string(obj.get("kind"), f"{path}.kind")

    if kind == "column":
        _keys(obj, {"kind", "column"}, path)
        return Expr(kind=kind, column=_string(obj["column"], f"{path}.column"))

    if kind == "parameter":
        _keys(obj, {"kind", "name", "type", "nullable"}, path)
        name = _string(obj["name"], f"{path}.name")
        if len(name) < 2 or not name.startswith("$"):
            _fail(f"{path}.name", "only external SQL parameter names beginning with '$' are modeled")
        result_type = _scalar_type(obj["type"], f"{path}.type")
        if not supports_parameter(result_type):
            _fail(f"{path}.type", f"{result_type} query parameters require a separate input-domain audit")
        return Expr(
            kind=kind, parameter=name, result_type=result_type,
            nullable=_bool(obj["nullable"], f"{path}.nullable"),
        )

    if kind == "in_parameter":
        _keys(obj, {"kind", "name", "parameter_type", "lookup", "ansi", "type", "nullable"}, path)
        name = _string(obj["name"], f"{path}.name")
        if len(name) < 2 or not name.startswith("$"):
            _fail(f"{path}.name", "only external SQL parameter names beginning with '$' are modeled")
        parameter_type = _string(obj["parameter_type"], f"{path}.parameter_type")
        if parameter_type not in LIST_TYPES:
            _fail(f"{path}.parameter_type", "IN parameter requires List<String> or List<Optional<String>>")
        if obj["type"] != BOOL:
            _fail(f"{path}.type", "IN parameter result must be Bool")
        return Expr(kind=kind, parameter=name, parameter_type=parameter_type,
                    args=(parse_child(obj["lookup"], f"{path}.lookup"),), result_type=BOOL,
                    ansi=_bool(obj["ansi"], f"{path}.ansi"),
                    nullable=_bool(obj["nullable"], f"{path}.nullable"))

    if kind == "bound":
        _keys(obj, {"kind", "depth"}, path)
        depth = _index(obj["depth"], f"{path}.depth")
        if depth >= bound_depth:
            _fail(f"{path}.depth", "does not refer to an enclosing IfPresent handler")
        return Expr(kind=kind, depth=depth)

    if kind == "void":
        _keys(obj, {"kind"}, path)
        return Expr(kind=kind, result_type=VOID, nullable=False)

    if kind == "literal":
        _keys(obj, {"kind", "type", "value"}, path)
        result_type = _scalar_type(obj["type"], f"{path}.type")
        return Expr(
            kind=kind,
            result_type=result_type,
            nullable=False,
            value=_literal(obj["value"], result_type, f"{path}.value"),
        )

    if kind == "null":
        _keys(obj, {"kind", "type"}, path)
        return Expr(
            kind=kind,
            result_type=_scalar_type(obj["type"], f"{path}.type"),
            nullable=True,
        )

    if kind in WINDOW_PARTITION_KINDS:
        _keys(obj, {"kind", "input", "partition_by", "type", "nullable"}, path)
        result_type = _scalar_type(obj["type"], f"{path}.type")
        nullable = _bool(obj["nullable"], f"{path}.nullable")
        raw_partition = obj["partition_by"]
        # Earlier SUM captures spell a single partition field as a string.
        if kind == "window_sum" and isinstance(raw_partition, str):
            raw_partition = [raw_partition]
        partition = tuple(_string(column, f"{path}.partition_by[{index}]")
                          for index, column in enumerate(_array(raw_partition, f"{path}.partition_by")))
        _unique(partition, f"{path}.partition_by")
        return Expr(kind=kind, result_type=result_type, nullable=nullable,
                    window_input=_string(obj["input"], f"{path}.input"), partition_by=partition)

    if kind in WINDOW_ROWS_KINDS:
        _keys(
            obj,
            {
                "kind",
                "input",
                "partition_by",
                "order_by",
                "frame",
                "window_name",
                "execution_order",
                "type",
                "nullable",
            },
            path,
        )
        window_name = _string(obj["window_name"], f"{path}.window_name")
        if not window_name:
            _fail(f"{path}.window_name", "must not be empty")
        raw_partition = _array(obj["partition_by"], f"{path}.partition_by")
        if len(raw_partition) != 1:
            _fail(
                f"{path}.partition_by",
                f"{kind} requires exactly one partition key",
            )
        partition_by = (
            _string(raw_partition[0], f"{path}.partition_by[0]"),
        )
        order_by = _parse_sort_order(obj["order_by"], f"{path}.order_by")
        if (
            len(order_by) != 1
            or not order_by[0].ascending
            or not order_by[0].nulls_first
            or order_by[0].comparison is not None
        ):
            _fail(
                f"{path}.order_by",
                f"{kind} requires one ascending nulls-first direct order key",
            )
        frame = _string(obj["frame"], f"{path}.frame")
        if frame != WINDOW_RANK_FRAME:
            _fail(
                f"{path}.frame",
                f"{kind} frame must be {WINDOW_RANK_FRAME!r}",
            )
        result_type = _scalar_type(obj["type"], f"{path}.type")
        nullable = _bool(obj["nullable"], f"{path}.nullable")
        if result_type != WHOLE_PARTITION_DECIMAL_SUM_TYPE or not nullable:
            _fail(path, f"{kind} result must be Optional<Decimal(35,2)>")
        return Expr(
            kind=kind,
            result_type=result_type,
            nullable=nullable,
            window_input=_string(obj["input"], f"{path}.input"),
            partition_by=partition_by,
            window_name=window_name,
            execution_order=_index(
                obj["execution_order"],
                f"{path}.execution_order",
            ),
            order_by=order_by,
            window_frame=frame,
        )

    legacy_count = kind in {"window_rows_count", "window_range_count"}
    if kind in WINDOW_ORDERED_KINDS or legacy_count:
        framed = kind in WINDOW_FRAME_KINDS or legacy_count
        _keys(
            obj,
            {
                "kind",
                "window_name",
                "execution_order",
                "partition_by",
                "order_by",
                "frame",
                "type",
                "nullable",
            } | ({"input"} if framed else set()),
            path,
        )
        window_name = _string(obj["window_name"], f"{path}.window_name")
        if not window_name:
            _fail(f"{path}.window_name", "must not be empty")
        raw_partition = _array(obj["partition_by"], f"{path}.partition_by")
        if len(raw_partition) > 4:
            _fail(f"{path}.partition_by", f"{kind} admits at most four partition columns")
        partition_by = tuple(
            _string(column, f"{path}.partition_by[{index}]")
            for index, column in enumerate(raw_partition)
        )
        _unique(partition_by, f"{path}.partition_by")
        order_by = () if obj["order_by"] == [] else _parse_sort_order(obj["order_by"], f"{path}.order_by")
        if (
            len(order_by) > 2
            or any(item.comparison is not None for item in order_by) and not framed
        ):
            _fail(
                f"{path}.order_by",
                f"{kind} requires at most two untagged direct order keys",
            )
        if legacy_count:
            extent = _object(obj["frame"], f"{path}.frame")
            _keys(extent, {"preceding", "following"}, f"{path}.frame")
            for name, distance in extent.items():
                if distance is not None:
                    _index(distance, f"{path}.frame.{name}")
            start = extent["preceding"]
            frame = WindowFrame("rows" if kind == "window_rows_count" else "range",
                                None if start is None else -start, extent["following"])
            kind = "window_frame_count"
        elif framed:
            extent = _object(obj["frame"], f"{path}.frame")
            _keys(extent, {"unit", "start", "end"}, f"{path}.frame")
            frame = WindowFrame(extent["unit"], extent["start"], extent["end"])
            if not frame.valid():
                _fail(path, "expected an ordered frame with ROWS offsets below 2^63 or RANGE offsets below 2^31")
        else:
            frame = _string(obj["frame"], f"{path}.frame")
            if frame != WINDOW_RANK_FRAME:
                _fail(f"{path}.frame", f"{kind} frame must be {WINDOW_RANK_FRAME!r}")
        result_type = _scalar_type(obj["type"], f"{path}.type")
        nullable = _bool(obj["nullable"], f"{path}.nullable")
        if not framed and (result_type != WINDOW_RANK_RESULT_TYPE or nullable):
            _fail(path, f"{kind} result must be non-null Uint64")
        return Expr(
            kind=kind,
            result_type=result_type,
            nullable=nullable,
            window_input=_string(obj["input"], f"{path}.input") if framed else None,
            partition_by=partition_by,
            window_name=window_name,
            execution_order=_index(
                obj["execution_order"],
                f"{path}.execution_order",
            ),
            order_by=order_by,
            window_frame=frame,
        )

    if kind in {"and", "or"}:
        _keys(obj, {"kind", "args"}, path)
        raw_args = _array(obj["args"], f"{path}.args")
        if not raw_args:
            _fail(f"{path}.args", "must not be empty")
        return Expr(
            kind=kind,
            args=tuple(
                parse_child(arg, f"{path}.args[{index}]")
                for index, arg in enumerate(raw_args)
            ),
        )

    if kind == "not":
        _keys(obj, {"kind", "arg"}, path)
        return Expr(
            kind=kind,
            args=(parse_child(obj["arg"], f"{path}.arg"),),
        )

    if kind == "exists":
        _keys(obj, {"kind", "arg"}, path)
        return Expr(
            kind=kind,
            args=(parse_child(obj["arg"], f"{path}.arg"),),
        )

    if kind == "in":
        _keys(obj, {"kind", "lookup", "items"}, path)
        raw_items = _array(obj["items"], f"{path}.items")
        if not 1 <= len(raw_items) <= MAX_STATIC_IN_ITEMS:
            _fail(
                f"{path}.items",
                f"must contain between 1 and {MAX_STATIC_IN_ITEMS} expressions",
            )
        return Expr(
            kind=kind,
            args=(
                parse_child(obj["lookup"], f"{path}.lookup"),
                *(
                    parse_child(item, f"{path}.items[{index}]")
                    for index, item in enumerate(raw_items)
                ),
            ),
        )

    if kind in {"eq", "lt", "lte", "gt", "gte"}:
        _keys(obj, {"kind", "left", "right"}, path, {"null_safe"})
        if kind != "eq" and "null_safe" in obj:
            _fail(f"{path}.null_safe", "is valid only for equality")
        return Expr(
            kind=kind,
            args=(
                parse_child(obj["left"], f"{path}.left"),
                parse_child(obj["right"], f"{path}.right"),
            ),
            null_safe=_bool(obj.get("null_safe", False), f"{path}.null_safe"),
        )

    if kind in BIT_BINARY or kind in SCALAR_EXTREMA or kind in {"add", "sub", "mul", "div", "rem", "round_double"}:
        _keys(obj, {"kind", "left", "right", "type", "nullable"}, path)
        return Expr(
            kind=kind,
            args=(
                parse_child(obj["left"], f"{path}.left"),
                parse_child(obj["right"], f"{path}.right"),
            ),
            result_type=_scalar_type(obj["type"], f"{path}.type"),
            nullable=_bool(obj["nullable"], f"{path}.nullable"),
        )

    if kind in {"integer_abs", "decimal_abs", "bit_not"}:
        _keys(obj, {"kind", "arg", "type", "nullable"}, path)
        return Expr(kind=kind, args=(parse_child(obj["arg"], f"{path}.arg"),),
                    result_type=_scalar_type(obj["type"], f"{path}.type"),
                    nullable=_bool(obj["nullable"], f"{path}.nullable"))

    if kind == "stable_pickle":
        _keys(obj, {"kind", "arg", "source_type", "type", "nullable"}, path)
        source_type = _scalar_type(obj["source_type"], f"{path}.source_type")
        if not supports_stable_pickle(source_type):
            _fail(path, "StablePickle requires a reviewed scalar")
        if obj["type"] != "String" or _bool(obj["nullable"], f"{path}.nullable"):
            _fail(path, "StablePickle result must be non-null String")
        return Expr(
            kind=kind, args=(parse_child(obj["arg"], f"{path}.arg"),),
            source_type=source_type, result_type="String", nullable=False,
        )

    if kind in {"cast_decimal", "cast_double"}:
        _keys(obj, {"kind", "arg", "source_type", "type", "nullable"}, path)
        return Expr(
            kind=kind,
            args=(parse_child(obj["arg"], f"{path}.arg"),),
            source_type=_scalar_type(
                obj["source_type"],
                f"{path}.source_type",
            ),
            result_type=_scalar_type(obj["type"], f"{path}.type"),
            nullable=_bool(obj["nullable"], f"{path}.nullable"),
        )

    if kind in DOUBLE_UNARY or kind in TEMPORAL_UNARY or kind == "utf8_bytes":
        _keys(obj, {"kind", "arg", "type", "nullable"}, path)
        return Expr(
            kind=kind,
            args=(parse_child(obj["arg"], f"{path}.arg"),),
            result_type=_scalar_type(obj["type"], f"{path}.type"),
            nullable=_bool(obj["nullable"], f"{path}.nullable"),
        )

    if kind in {"cast_integral", "widen_integral", "wrap_integral", "decimal_to_int", "double_to_int"}:
        _keys(obj, {"kind", "arg", "type", "nullable"}, path)
        return Expr(
            kind=kind,
            args=(parse_child(obj["arg"], f"{path}.arg"),),
            result_type=_scalar_type(obj["type"], f"{path}.type"),
            nullable=_bool(obj["nullable"], f"{path}.nullable"),
        )

    if kind == "if":
        _keys(
            obj,
            {"kind", "condition", "then", "else", "type", "nullable"},
            path,
        )
        return Expr(
            kind=kind,
            args=(
                parse_child(obj["condition"], f"{path}.condition"),
                parse_child(obj["then"], f"{path}.then"),
                parse_child(obj["else"], f"{path}.else"),
            ),
            result_type=_scalar_type(obj["type"], f"{path}.type"),
            nullable=_bool(obj["nullable"], f"{path}.nullable"),
        )

    if kind == "if_present":
        _keys(
            obj,
            {"kind", "optional", "present", "missing", "type", "nullable"},
            path,
        )
        if bound_depth >= MAX_BOUND_DEPTH:
            _fail(path, "IfPresent binding depth exceeds the audit limit")
        return Expr(
            kind=kind,
            args=(
                parse_child(obj["optional"], f"{path}.optional"),
                parse_child(obj["present"], f"{path}.present", bound_depth + 1),
                parse_child(obj["missing"], f"{path}.missing"),
            ),
            result_type=_scalar_type(obj["type"], f"{path}.type"),
            nullable=_bool(obj["nullable"], f"{path}.nullable"),
        )

    if kind == "text_call":
        _keys(obj, {"kind", "name", "type", "nullable", "args"}, path)
        name = _string(obj["name"], f"{path}.name")
        arities = {"Size": 1, "ValidateUtf8": 1, "Concat": 2, "Substring": 3,
                   "EndsWith": 2, "StartsWith": 2, "StringContains": 2, "ParseDate": 1, "ParseTimestamp": 1,
                   **dict.fromkeys(TOTAL_TEXT_PREDICATES, 2),
                   **dict.fromkeys(TEXT_CONVERSIONS, 1), **dict.fromkeys(UNICODE_CASE, 1), **UNICODE_TEXT}
        if name not in arities:
            _fail(path, "unknown text operation")
        args = _array(obj["args"], f"{path}.args")
        if len(args) != arities[name]:
            _fail(path, "wrong text operation arity")
        return Expr(kind=kind, fingerprint=name, args=tuple(parse_child(a, f"{path}.args[{i}]") for i, a in enumerate(args)),
                    result_type=_scalar_type(obj["type"], f"{path}.type"), nullable=_bool(obj["nullable"], f"{path}.nullable"))

    if kind in {"opaque", "opaque_double", "checked_concat"}:
        _keys(obj, {"kind", "fingerprint", "type", "nullable", "args"}, path)
        raw_args = _array(obj["args"], f"{path}.args")
        result_type = _scalar_type(obj["type"], f"{path}.type")
        nullable = _bool(obj["nullable"], f"{path}.nullable")
        fingerprint = _string(obj["fingerprint"], f"{path}.fingerprint")
        if kind == "opaque_double":
            if result_type != DOUBLE or nullable is not True:
                _fail(path, "opaque_double result must be Optional<Double>")
            if len(raw_args) != 3:
                _fail(f"{path}.args", "opaque_double requires exactly three arguments")
            if not (
                fingerprint.startswith(OPAQUE_DOUBLE_FINGERPRINT_PREFIX)
                and len(fingerprint) > len(OPAQUE_DOUBLE_FINGERPRINT_PREFIX)
            ):
                _fail(
                    f"{path}.fingerprint",
                    "opaque_double requires the audited passive-Double fingerprint prefix "
                    "and a non-empty identity suffix",
                )
        elif kind == "checked_concat":
            if result_type not in {"String", "Utf8"} or nullable:
                _fail(path, "checked_concat result must be non-null String or Utf8")
            if not 1 <= len(raw_args) <= 2:
                _fail(
                    f"{path}.args",
                    "checked_concat requires one or two stored-text arguments",
                )
            if not (
                fingerprint.startswith(RESTRICTED_CONCAT_FINGERPRINT_PREFIX)
                and len(fingerprint) > len(RESTRICTED_CONCAT_FINGERPRINT_PREFIX)
            ):
                _fail(
                    f"{path}.fingerprint",
                    "checked_concat requires the audited root-Concat fingerprint prefix "
                    "and a non-empty identity suffix",
                )
        return Expr(
            kind=kind,
            args=tuple(
                parse_child(arg, f"{path}.args[{index}]")
                for index, arg in enumerate(raw_args)
            ),
            result_type=result_type,
            nullable=nullable,
            fingerprint=fingerprint,
        )

    _fail(f"{path}.kind", f"unsupported expression kind {kind!r}")


def _parse_sort_order(value: Any, path: str) -> tuple[SortOrder, ...]:
    order: list[SortOrder] = []
    for index, raw_item in enumerate(_array(value, path)):
        item_path = f"{path}[{index}]"
        item = _object(raw_item, item_path)
        _keys(
            item,
            {"column", "ascending", "nulls_first"},
            item_path,
            optional={"comparison"},
        )
        comparison = (
            None
            if "comparison" not in item
            else _string(item["comparison"], f"{item_path}.comparison")
        )
        if (
            comparison is not None
            and comparison not in {INTEGRAL_AVG_RANK_COMPARISON, BINARY64_ORDER_COMPARISON}
        ):
            _fail(
                f"{item_path}.comparison",
                f"unsupported ordering comparison {comparison!r}",
            )
        order.append(
            SortOrder(
                _string(item["column"], f"{item_path}.column"),
                _bool(item["ascending"], f"{item_path}.ascending"),
                _bool(item["nulls_first"], f"{item_path}.nulls_first"),
                comparison,
            )
        )
    if not order:
        _fail(path, "must not be empty")
    return tuple(order)


def _parse_table(value: Any, path: str) -> Table:
    obj = _object(value, path)
    _keys(obj, {"name", "columns", "unique_keys"}, path, {"derived_from", "primary_key", "uniform_column_shard_keys"})
    raw_columns = _array(obj["columns"], f"{path}.columns")
    if not raw_columns:
        _fail(f"{path}.columns", "must not be empty")
    columns: list[Column] = []
    for index, raw_column in enumerate(raw_columns):
        column_path = f"{path}.columns[{index}]"
        column = _object(raw_column, column_path)
        _keys(column, {"name", "type", "nullable"}, column_path)
        scalar_type = _scalar_type(column["type"], f"{column_path}.type")
        columns.append(
            Column(
                name=_string(column["name"], f"{column_path}.name"),
                type=scalar_type,
                nullable=_bool(column["nullable"], f"{column_path}.nullable"),
            )
        )
    unique_keys: list[UniqueKey] = []
    for index, raw_key in enumerate(_array(obj["unique_keys"], f"{path}.unique_keys")):
        key_path = f"{path}.unique_keys[{index}]"
        key = _object(raw_key, key_path)
        _keys(key, {"columns", "nulls_distinct"}, key_path)
        key_columns = tuple(
            _string(column, f"{key_path}.columns[{column_index}]")
            for column_index, column in enumerate(_array(key["columns"], f"{key_path}.columns"))
        )
        if not key_columns:
            _fail(f"{key_path}.columns", "must not be empty")
        _unique(key_columns, f"{key_path}.columns")
        unique_keys.append(UniqueKey(key_columns, _bool(key["nulls_distinct"], f"{key_path}.nulls_distinct")))
    return Table(
        name=_string(obj["name"], f"{path}.name"),
        columns=tuple(columns),
        unique_keys=tuple(unique_keys),
        uniform_column_shard_keys=tuple(_string(item, f"{path}.uniform_column_shard_keys")
                                        for item in _array(obj.get("uniform_column_shard_keys", []),
                                                           f"{path}.uniform_column_shard_keys")),
        primary_key=(tuple(_string(item, f"{path}.primary_key[{index}]")
                           for index, item in enumerate(_array(obj["primary_key"], f"{path}.primary_key")))
                     if "primary_key" in obj else None),
        derived_from=(_string(obj["derived_from"], f"{path}.derived_from")
                      if "derived_from" in obj else None),
    )


def _parse_node(value: Any, path: str) -> PlanNode:
    obj = _object(value, path)
    node_id = _string(obj.get("id"), f"{path}.id")
    operation = _string(obj.get("op"), f"{path}.op")

    if operation == "empty_source":
        _keys(obj, {"id", "op"}, path)
        return EmptySource(node_id)

    if operation == "scan":
        _keys(
            obj,
            {"id", "op", "table", "columns"},
            path,
            {"predicate", "pushed_limit", "predicate_columns", "storage"},
        )
        columns: list[ScanColumn] = []
        for index, raw_column in enumerate(_array(obj["columns"], f"{path}.columns")):
            column_path = f"{path}.columns[{index}]"
            column = _object(raw_column, column_path)
            _keys(column, {"source", "output"}, column_path)
            columns.append(
                ScanColumn(
                    source=_string(column["source"], f"{column_path}.source"),
                    output=_string(column["output"], f"{column_path}.output"),
                )
            )
        predicate_columns: list[ScanColumn] = []
        for index, raw_column in enumerate(_array(obj.get("predicate_columns", []), f"{path}.predicate_columns")):
            column_path = f"{path}.predicate_columns[{index}]"
            column = _object(raw_column, column_path)
            _keys(column, {"source", "output"}, column_path)
            predicate_columns.append(ScanColumn(
                source=_string(column["source"], f"{column_path}.source"),
                output=_string(column["output"], f"{column_path}.output"),
            ))
        storage = obj.get("storage")
        if "storage" in obj and storage not in ("row", "column"):
            _fail(path, "scan storage must be row or column")
        # A payload-free scan preserves table multiplicity for COUNT(*).
        return Scan(
            id=node_id,
            table=_string(obj["table"], f"{path}.table"),
            columns=tuple(columns),
            predicate_columns=tuple(predicate_columns),
            storage=storage,
            predicate=(
                None
                if obj.get("predicate") is None
                else parse_expression(obj["predicate"], f"{path}.predicate")
            ),
            pushed_limit=(
                None
                if obj.get("pushed_limit") is None
                else parse_expression(obj["pushed_limit"], f"{path}.pushed_limit")
            ),
        )

    if operation == "point_lookup":
        _keys(obj, {"id", "op", "input", "table", "keys", "columns"}, path)
        keys = []
        for index, raw in enumerate(_array(obj["keys"], f"{path}.keys")):
            item_path = f"{path}.keys[{index}]"
            item = _object(raw, item_path)
            _keys(item, {"input", "source"}, item_path)
            keys.append(LookupKey(_string(item["input"], item_path + ".input"),
                                  _string(item["source"], item_path + ".source")))
        columns = []
        for index, raw in enumerate(_array(obj["columns"], f"{path}.columns")):
            item_path = f"{path}.columns[{index}]"
            item = _object(raw, item_path)
            _keys(item, {"source", "output"}, item_path)
            columns.append(ScanColumn(_string(item["source"], item_path + ".source"),
                                      _string(item["output"], item_path + ".output")))
        return PointLookup(node_id, _string(obj["input"], path + ".input"),
                           _string(obj["table"], path + ".table"), tuple(keys), tuple(columns))

    if operation in {"project", "logical_window"}:
        _keys(obj, {"id", "op", "input", "columns", "ordered"}, path)
        columns: list[Projection] = []
        for index, raw_column in enumerate(_array(obj["columns"], f"{path}.columns")):
            column_path = f"{path}.columns[{index}]"
            column = _object(raw_column, column_path)
            _keys(
                column,
                {"output", "expression"},
                column_path,
                {"error_on_null", "require_total", "require_at_most_one"},
            )
            columns.append(
                Projection(
                    output=_string(column["output"], f"{column_path}.output"),
                    expression=parse_expression(column["expression"], f"{column_path}.expression"),
                    error_on_null=_bool(
                        column.get("error_on_null", False),
                        f"{column_path}.error_on_null",
                    ),
                    require_total=_bool(
                        column.get("require_total", False),
                        f"{column_path}.require_total",
                    ),
                    require_at_most_one=(
                        _string(column["require_at_most_one"], f"{column_path}.require_at_most_one")
                        if "require_at_most_one" in column else None
                    ),
                )
            )
        return Project(
            id=node_id,
            input=_string(obj["input"], f"{path}.input"),
            columns=tuple(columns),
            ordered=_bool(obj["ordered"], f"{path}.ordered"),
            logical_window=operation == "logical_window",
        )

    if operation == "filter":
        _keys(obj, {"id", "op", "input", "predicate"}, path)
        return Filter(
            node_id,
            _string(obj["input"], f"{path}.input"),
            parse_expression(obj["predicate"], f"{path}.predicate"),
        )

    if operation == "lateral_apply":
        _keys(obj, {"id", "op", "left", "right", "bindings"}, path)
        bindings = []
        for i, binding in enumerate(_array(obj["bindings"], f"{path}.bindings")):
            item_path = f"{path}.bindings[{i}]"
            item = _object(binding, item_path)
            _keys(item, {"bind", "domain"}, item_path)
            bindings.append((_string(item["bind"], item_path), _string(item["domain"], item_path)))
        _unique([bind for bind, _ in bindings], f"{path}.bindings")
        return LateralApply(node_id, _string(obj["left"], path), _string(obj["right"], path), tuple(bindings))

    if operation == "outer_bind":
        _keys(
            obj,
            {"id", "op", "input", "dependency", "type", "nullable"},
            path,
            {"output"},
        )
        scalar_type = _scalar_type(obj["type"], f"{path}.type")
        if scalar_type == DOUBLE:
            _fail(f"{path}.type", "outer_bind may not transport Double")
        return OuterBind(
            id=node_id,
            input=_string(obj["input"], f"{path}.input"),
            dependency=_string(obj["dependency"], f"{path}.dependency"),
            output=_string(obj["output"], f"{path}.output") if "output" in obj else None,
            type=scalar_type,
            nullable=_bool(obj["nullable"], f"{path}.nullable"),
        )

    if operation == "limit":
        _keys(
            obj,
            {"id", "op", "input", "count", "offset", "phase"},
            path,
            {"ensure_at_most_one"},
        )
        phase = _string(obj["phase"], f"{path}.phase")
        return Limit(
            id=node_id,
            input=_string(obj["input"], f"{path}.input"),
            count=parse_expression(obj["count"], f"{path}.count"),
            offset=(
                None
                if obj["offset"] is None
                else parse_expression(obj["offset"], f"{path}.offset")
            ),
            phase=phase,
            ensure_at_most_one=_bool(
                obj.get("ensure_at_most_one", False),
                f"{path}.ensure_at_most_one",
            ),
        )

    if operation == "sort":
        _keys(obj, {"id", "op", "input", "order", "limit", "phase"}, path)
        phase = _string(obj["phase"], f"{path}.phase")
        return Sort(
            id=node_id,
            input=_string(obj["input"], f"{path}.input"),
            order=_parse_sort_order(obj["order"], f"{path}.order"),
            limit=(
                None
                if obj["limit"] is None
                else parse_expression(obj["limit"], f"{path}.limit")
            ),
            phase=phase,
        )

    if operation == "aggregate":
        _keys(
            obj,
            {"id", "op", "input", "keys", "aggregates", "phase", "distinct_all"},
            path,
        )
        keys = tuple(
            _string(key, f"{path}.keys[{index}]")
            for index, key in enumerate(_array(obj["keys"], f"{path}.keys"))
        )
        aggregates: list[AggregateTrait] = []
        for index, raw_trait in enumerate(_array(obj["aggregates"], f"{path}.aggregates")):
            trait_path = f"{path}.aggregates[{index}]"
            trait = _object(raw_trait, trait_path)
            fields = {
                "input", "function", "output", "type", "nullable", "distinct", "unwrap"
            }
            if trait.get("function") in AGGREGATE_STATES:
                fields.add("state")
            _keys(
                trait,
                fields,
                trait_path,
            )
            function = _string(trait["function"], f"{trait_path}.function")
            state = None
            if function == "avg":
                state = _parse_average_state(
                    trait["state"],
                    f"{trait_path}.state",
                )
            elif function == "stddev_samp":
                state = _parse_variance_state(trait["state"], f"{trait_path}.state")
            aggregates.append(
                AggregateTrait(
                    input=_string(trait["input"], f"{trait_path}.input"),
                    function=function,
                    output=_string(trait["output"], f"{trait_path}.output"),
                    output_type=_scalar_type(trait["type"], f"{trait_path}.type"),
                    output_nullable=_bool(trait["nullable"], f"{trait_path}.nullable"),
                    distinct=_bool(trait["distinct"], f"{trait_path}.distinct"),
                    unwrap=_bool(trait["unwrap"], f"{trait_path}.unwrap"),
                    state=state,
                )
            )
        phase = _string(obj["phase"], f"{path}.phase")
        return Aggregate(
            id=node_id,
            input=_string(obj["input"], f"{path}.input"),
            keys=keys,
            aggregates=tuple(aggregates),
            phase=phase,
            distinct_all=_bool(obj["distinct_all"], f"{path}.distinct_all"),
        )

    if operation == "join":
        _keys(
            obj,
            {"id", "op", "left", "right", "kind", "predicate"},
            path,
            {"keys"},
        )
        kind = _string(obj["kind"], f"{path}.kind")
        keys: list[JoinKey] = []
        budget = _ExprBudget()
        for index, raw_key in enumerate(
            _array(obj.get("keys", []), f"{path}.keys")
        ):
            key_path = f"{path}.keys[{index}]"
            key = _object(raw_key, key_path)
            _keys(key, {"left", "right"}, key_path, {"equal_nulls"})
            # Preserve the old complete-predicate audit bound: one equality
            # and its two column leaves became this side-explicit descriptor.
            for _ in range(3):
                budget.charge(key_path, 1)
            keys.append(
                JoinKey(
                    _string(key["left"], f"{key_path}.left"),
                    _string(key["right"], f"{key_path}.right"),
                    _bool(key.get("equal_nulls", False), f"{key_path}.equal_nulls"),
                )
            )
        predicate_depth = 1
        if keys:
            # Matching is the conjunction of every side-explicit key and the
            # residual predicate, even though that outer AND is not serialized
            # as an ordinary scalar expression.
            budget.charge(path, 1)
            predicate_depth = 2
        return Join(
            node_id,
            _string(obj["left"], f"{path}.left"),
            _string(obj["right"], f"{path}.right"),
            kind,
            tuple(keys),
            parse_expression(
                obj["predicate"],
                f"{path}.predicate",
                budget=budget,
                structural_depth=predicate_depth,
            ),
        )

    if operation == "union_all":
        _keys(obj, {"id", "op", "inputs", "output", "ordered"}, path)
        inputs: list[UnionInput] = []
        for index, raw_input in enumerate(_array(obj["inputs"], f"{path}.inputs")):
            input_path = f"{path}.inputs[{index}]"
            union_input = _object(raw_input, input_path)
            _keys(union_input, {"node", "columns"}, input_path)
            inputs.append(
                UnionInput(
                    node=_string(union_input["node"], f"{input_path}.node"),
                    columns=tuple(
                        _string(column, f"{input_path}.columns[{column_index}]")
                        for column_index, column in enumerate(
                            _array(union_input["columns"], f"{input_path}.columns")
                        )
                    ),
                )
            )
        output = tuple(
            _string(column, f"{path}.output[{index}]")
            for index, column in enumerate(_array(obj["output"], f"{path}.output"))
        )
        return UnionAll(
            node_id,
            tuple(inputs),
            output,
            _bool(obj["ordered"], f"{path}.ordered"),
        )

    _fail(f"{path}.op", f"unsupported operator {operation!r}")


def _parse_stage(value: Any, path: str) -> Stage:
    obj = _object(value, path)
    _keys(obj, {"id", "nodes", "inputs", "outputs", "source_storage"}, path)
    nodes = tuple(
        _string(item, f"{path}.nodes[{index}]")
        for index, item in enumerate(_array(obj["nodes"], f"{path}.nodes"))
    )
    if not nodes:
        _fail(f"{path}.nodes", "must not be empty")
    inputs = tuple(
        _string(item, f"{path}.inputs[{index}]")
        for index, item in enumerate(_array(obj["inputs"], f"{path}.inputs"))
    )
    outputs: list[StageOutput] = []
    for index, raw_output in enumerate(_array(obj["outputs"], f"{path}.outputs")):
        output_path = f"{path}.outputs[{index}]"
        output = _object(raw_output, output_path)
        _keys(output, {"index", "node"}, output_path)
        outputs.append(
            StageOutput(
                _index(output["index"], f"{output_path}.index"),
                _string(output["node"], f"{output_path}.node"),
            )
        )
    if not outputs:
        _fail(f"{path}.outputs", "must not be empty")
    storage = obj["source_storage"]
    if storage is not None and storage not in {"row", "column"}:
        _fail(f"{path}.source_storage", "expected null, 'row', or 'column'")
    return Stage(
        _string(obj["id"], f"{path}.id"),
        nodes,
        inputs,
        tuple(outputs),
        storage,
    )


def _parse_stage_edge(value: Any, path: str) -> StageEdge:
    obj = _object(value, path)
    common = {
        "id", "producer", "consumer", "occurrence", "producer_output", "consumer_input", "kind"
    }
    kind = _string(obj.get("kind"), f"{path}.kind")
    if kind not in STAGE_CONNECTION_KINDS:
        _fail(f"{path}.kind", f"unsupported connection kind {kind!r}")
    extra = {
        "hash_shuffle": {"keys", "hash_function", "use_spilling"},
        "union_all": {"parallel"},
        "merge": {"order"},
    }.get(kind, set())
    _keys(obj, common | extra, path)
    fields = dict(
        id=_string(obj["id"], f"{path}.id"),
        producer=_string(obj["producer"], f"{path}.producer"),
        consumer=_string(obj["consumer"], f"{path}.consumer"),
        occurrence=_index(obj["occurrence"], f"{path}.occurrence"),
        producer_output=_index(obj["producer_output"], f"{path}.producer_output"),
        consumer_input=_index(obj["consumer_input"], f"{path}.consumer_input"),
        kind=kind,
    )
    if kind == "hash_shuffle":
        keys = tuple(
            _string(item, f"{path}.keys[{index}]")
            for index, item in enumerate(_array(obj["keys"], f"{path}.keys"))
        )
        if not keys:
            _fail(f"{path}.keys", "must not be empty")
        hash_function = _string(obj["hash_function"], f"{path}.hash_function")
        if hash_function not in HASH_FUNCTIONS:
            _fail(f"{path}.hash_function", f"unsupported hash function {hash_function!r}")
        return StageEdge(
            **fields,
            keys=keys,
            hash_function=hash_function,
            use_spilling=_bool(obj["use_spilling"], f"{path}.use_spilling"),
        )
    if kind == "union_all":
        return StageEdge(**fields, parallel=_bool(obj["parallel"], f"{path}.parallel"))
    if kind == "merge":
        return StageEdge(
            **fields,
            order=_parse_sort_order(obj["order"], f"{path}.order"),
        )
    return StageEdge(**fields)


def _parse_stage_graph(value: Any, path: str) -> StageGraph:
    obj = _object(value, path)
    _keys(obj, {"root_stage", "stages", "edges", "assumptions"}, path)
    assumptions = _array(obj["assumptions"], f"{path}.assumptions")
    if assumptions:
        _fail(f"{path}.assumptions", "version one does not model distribution assumptions")
    return StageGraph(
        root_stage=_string(obj["root_stage"], f"{path}.root_stage"),
        stages=tuple(
            _parse_stage(stage, f"{path}.stages[{index}]")
            for index, stage in enumerate(_array(obj["stages"], f"{path}.stages"))
        ),
        edges=tuple(
            _parse_stage_edge(edge, f"{path}.edges[{index}]")
            for index, edge in enumerate(_array(obj["edges"], f"{path}.edges"))
        ),
    )


def _parse_subplan_output(value: Any, path: str) -> SubplanOutput:
    obj = _object(value, path)
    _keys(obj, {"column", "type", "nullable"}, path)
    scalar_type = _scalar_type(obj["type"], f"{path}.type")
    if scalar_type == DOUBLE:
        _fail(f"{path}.type", "subplans may not transport Double")
    return SubplanOutput(
        column=_string(obj["column"], f"{path}.column"),
        type=scalar_type,
        nullable=_bool(obj["nullable"], f"{path}.nullable"),
    )


def _parse_subplan(value: Any, path: str) -> Subplan:
    obj = _object(value, path)
    kind = _string(obj.get("kind"), f"{path}.kind")
    common_keys = {
        "binding",
        "kind",
        "root",
        "type",
        "nullable",
        "dependencies",
        "consumers",
    }
    if kind not in {"scalar", "exists", "in"}:
        _fail(f"{path}.kind", f"unsupported subplan kind {kind!r}")
    variant_keys = {
        "scalar": {"output"},
        "exists": {"predicate"},
        "in": {"lookup", "output"},
    }[kind]
    if kind == "in":
        variant_keys.update(obj.keys() & {"predicate", "element"})
    if kind != "scalar":
        variant_keys.update(obj.keys() & {"bound_body"})
    _keys(obj, common_keys | variant_keys, path)
    bound_body = _bool(obj.get("bound_body", False), f"{path}.bound_body")
    binding = _string(obj["binding"], f"{path}.binding")
    root = _string(obj["root"], f"{path}.root")
    scalar_type = _scalar_type(obj["type"], f"{path}.type")
    if scalar_type == DOUBLE:
        _fail(f"{path}.type", "subplans may not transport Double")
    nullable = _bool(obj["nullable"], f"{path}.nullable")
    dependencies = tuple(
        _string(item, f"{path}.dependencies[{index}]")
        for index, item in enumerate(
            _array(obj["dependencies"], f"{path}.dependencies")
        )
    )
    consumers = tuple(
        _string(item, f"{path}.consumers[{index}]")
        for index, item in enumerate(
            _array(obj["consumers"], f"{path}.consumers")
        )
    )
    if kind == "scalar":
        output = _parse_subplan_output(obj["output"], f"{path}.output")
        if scalar_type != output.type:
            _fail(
                f"{path}.type",
                "must exactly match the scalar subplan output type",
            )
        if not nullable:
            _fail(
                f"{path}.nullable",
                "a scalar subplan binding must be nullable because zero rows yield NULL",
            )
        return ScalarSubplan(
            binding=binding,
            root=root,
            output=output,
            dependencies=dependencies,
            consumers=consumers,
        )
    if kind == "in":
        if scalar_type != BOOL:
            _fail(f"{path}.type", "an IN binding must have type 'Bool'")
        predicate = obj.get("predicate")
        if "element" in obj and predicate is None:
            _fail(f"{path}.element", "an explicit IN element requires a correlated predicate")
        if dependencies and predicate is None and not bound_body:
            _fail(f"{path}.dependencies", "IN binding must be uncorrelated without a correlation predicate")
        if predicate is not None and not dependencies:
            _fail(f"{path}.dependencies", "correlated IN predicate requires outer dependencies")

        lookup = _parse_subplan_output(obj["lookup"], f"{path}.lookup")
        output = _parse_subplan_output(obj["output"], f"{path}.output")
        if nullable and not (lookup.nullable or output.nullable):
            _fail(f"{path}.nullable", "this IN binding must be non-nullable for required operands")
        if lookup.type != output.type:
            _fail(
                path,
                "IN lookup and output types must match exactly",
            )
        if (
            integer_bounds(lookup.type) is None
            and lookup.type not in {DATE, "String", "Utf8"}
        ):
            _fail(
                path,
                "this IN slice supports only fixed-width integral, "
                "Date, or String/Utf8 columns",
            )
        return InSubplan(
            binding=binding,
            root=root,
            lookup=lookup,
            bound_body=bound_body,
            dependencies=dependencies,
            predicate=parse_expression(predicate, f"{path}.predicate") if predicate is not None else None,
            element=parse_expression(obj["element"], f"{path}.element") if "element" in obj else None,
            output=output,
            nullable=nullable,
            consumers=consumers,
        )
    if scalar_type != BOOL:
        _fail(f"{path}.type", "an EXISTS binding must have type 'Bool'")
    if nullable:
        _fail(f"{path}.nullable", "an EXISTS binding must be non-nullable")
    predicate = (
        None
        if obj["predicate"] is None
        else parse_expression(obj["predicate"], f"{path}.predicate")
    )
    if bool(dependencies) != (bound_body or predicate is not None):
        _fail(
            f"{path}.predicate",
            "must be present exactly when EXISTS is correlated",
        )
    return ExistsSubplan(
        bound_body=bound_body,
        binding=binding,
        root=root,
        predicate=predicate,
        dependencies=dependencies,
        consumers=consumers,
    )


def read_catalog(value: Any) -> tuple[Table, ...]:
    schema = _object(value, "snapshot.schema")
    _keys(schema, {"tables"}, "snapshot.schema")
    return tuple(
        _parse_table(table, f"snapshot.schema.tables[{index}]")
        for index, table in enumerate(_array(schema["tables"], "snapshot.schema.tables"))
    )


def _decode_snapshot(value: Any) -> Snapshot:
    """Decode syntax only. The public ir.parse_snapshot entry point always validates the result."""
    obj = _object(value, "snapshot")
    _keys(obj, {"format", "version", "schema", "plan", "stage_graph"}, "snapshot", {"semantic_mode", "unordered_result"})
    semantic_mode = obj.get("semantic_mode")
    if "semantic_mode" in obj and semantic_mode != BINARY64_SEMANTIC_MODE:
        _fail("snapshot.semantic_mode", "unsupported semantic mode")
    if obj["format"] != FORMAT:
        _fail("snapshot.format", f"expected {FORMAT!r}")
    if type(obj["version"]) is not int or obj["version"] != VERSION:
        _fail("snapshot.version", f"expected version {VERSION}")
    tables = read_catalog(obj["schema"])
    raw_plan = _object(obj["plan"], "snapshot.plan")
    _keys(
        raw_plan,
        {"nodes", "root", "output"},
        "snapshot.plan",
        {"subplans"},
    )
    nodes = tuple(
        _parse_node(node, f"snapshot.plan.nodes[{index}]")
        for index, node in enumerate(_array(raw_plan["nodes"], "snapshot.plan.nodes"))
    )
    output = tuple(
        _string(column, f"snapshot.plan.output[{index}]")
        for index, column in enumerate(_array(raw_plan["output"], "snapshot.plan.output"))
    )
    subplans = tuple(
        _parse_subplan(subplan, f"snapshot.plan.subplans[{index}]")
        for index, subplan in enumerate(
            _array(raw_plan.get("subplans", []), "snapshot.plan.subplans")
        )
    )
    snapshot = Snapshot(
        unordered_result=_bool(obj.get("unordered_result", False), "snapshot.unordered_result"),
        semantic_mode=semantic_mode,
        tables=tables,
        plan=Plan(
            nodes=nodes,
            root=_string(raw_plan["root"], "snapshot.plan.root"),
            output=output,
            subplans=subplans,
        ),
        stage_graph=(
            None
            if obj["stage_graph"] is None
            else _parse_stage_graph(obj["stage_graph"], "snapshot.stage_graph")
        ),
    )
    return snapshot
