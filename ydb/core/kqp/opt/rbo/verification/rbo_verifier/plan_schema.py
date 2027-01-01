"""Validate operator options and infer typed outputs of a relational DAG.

The recursive walk owns references and cycles. Each operator sees only
the schemas of its own inputs and its visible subplan bindings.
"""

from __future__ import annotations

from dataclasses import replace
from typing import TYPE_CHECKING, Mapping, Sequence

from .effects import total_probe_expression
from . import decimal, products
from .types import (
    BOOL, DOUBLE, FLOAT_TYPES, INTEGER_TYPES, VOID, equality_comparison_compatible, integer_cast_is_complete,
    integer_comparison_compatible, membership_comparison_compatible, ordinary_integer_comparison_compatible,
    supports_null_equal_join, temporal_peers,
)
from .expression_types import infer_expression, validate_order_column
from .operations import check_shape
from .join import Payload, shape
from .model import (
    Aggregate, BINARY64_SEMANTIC_MODE, Column, EmptySource, Filter, JOIN_KINDS, Join, JoinKey, LateralApply, Limit, MarkJoin,
    OPERATOR_PHASES, OuterBind, PlanNode, PointLookup, Project, Scan, Sort, Table, UnionAll, ValueType,
    _bool, _fail, _string, _unique, _validate_limit_literal,
)
from .aggregate_types import infer_aggregate_schema, validate_aggregate_options

if TYPE_CHECKING:
    from .snapshot import Snapshot


def validate_node_options(node: PlanNode, path: str) -> None:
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
        _bool(node.error_on_nonempty, f"{path}.error_on_nonempty")
        if node.storage not in (None, "row", "column"):
            _fail(path, "scan storage must be row or column")
        if node.pushed_limit is not None:
            _validate_limit_literal(node.pushed_limit, f"{path}.pushed_limit")
    elif isinstance(node, MarkJoin):
        _string(node.output, f"{path}.output")
        # TOpJoin requires a key and the DQ matcher tracks up to 32
        # nullable mark columns in one mask. Group keys use a separate set.
        if not (node.keys or node.mark_keys) or len(node.mark_keys) > 32:
            _fail(path, "mark join needs a key and supports at most 32 mark keys")
        if any(key.equal_nulls for key in node.mark_keys):
            _fail(f"{path}.mark_keys", "mark comparisons require ordinary SQL equality")
    elif isinstance(node, Join):
        if node.kind not in JOIN_KINDS:
            _fail(f"{path}.kind", f"unsupported join kind {node.kind!r}")
    elif isinstance(node, Project):
        _bool(node.ordered, f"{path}.ordered")
        _bool(node.logical_window, f"{path}.logical_window")
    elif isinstance(node, Aggregate):
        validate_aggregate_options(node, path)
    elif isinstance(node, UnionAll):
        _bool(node.ordered, f"{path}.ordered")
        if len(node.inputs) < 2:
            _fail(f"{path}.inputs", "requires at least two inputs")


def infer_plan_schemas(
    snapshot: Snapshot,
    nodes: Mapping[str, PlanNode],
    tables: Mapping[str, Table],
    virtual_columns: Mapping[str, Mapping[str, Column]],
) -> dict[str, dict[str, Column]]:
    """Infer a schema exactly once per reachable node, including every subplan root."""
    if snapshot.has_scan_error:
        # A scan may not be opened under a skipped subplan or an early
        # limit. Only the unconditional single-source contract is covered.
        def consumes_input(node):
            return isinstance(node, (Scan, Filter, Project)) or isinstance(node, Sort) and node.limit is None

        if (snapshot.plan.subplans or not all(map(consumes_input, nodes.values()))
                or sum(isinstance(node, Scan) for node in nodes.values()) != 1):
            _fail("snapshot.plan", "scan errors require a single unconditional read with filters, maps or full sorts")
    binary64_mode = snapshot.semantic_mode == BINARY64_SEMANTIC_MODE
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
            result = _scan(node, tables, binary64_mode)
        elif isinstance(node, PointLookup):
            result = _lookup(node, schema_for(node.input), tables, snapshot)
        elif isinstance(node, Project):
            source = schema_for(node.input)
            if not node.columns:
                # Packed joins can forward empty structs through an identity.
                # A pruned grouping set can discard all fields after computing
                # the groups. Both projections keep every occurrence.
                producer = nodes[node.input]
                identity = node.ordered and not source
                groups = (not node.ordered and snapshot.stage_graph is None
                          and isinstance(producer, Aggregate) and producer.phase == "undefined")
                if node.logical_window or not (identity or groups):
                    _fail(f"node {node.id!r}", "empty projection requires an empty identity or logical groups")
            result = _project(node, source, virtual_columns, binary64_mode)
        elif isinstance(node, Filter):
            result = dict(schema_for(node.input))
            scope = _binding_scope(node, result, virtual_columns)
            predicate = infer_expression(node.predicate, scope, f"node {node.id!r}.predicate", binary64_mode=binary64_mode)
            if predicate.name != BOOL:
                _fail(f"node {node.id!r}.predicate", "filter predicate must be Boolean")
        elif isinstance(node, LateralApply):
            if snapshot.stage_graph is not None:
                _fail(f"node {node.id!r}", "lateral_apply requires a logical plan")
            result = _lateral_apply(node, schema_for(node.left), schema_for(node.right), nodes)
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
            result = infer_aggregate_schema(node, schema_for(node.input), nodes, snapshot)
        elif isinstance(node, MarkJoin):
            left, right = schema_for(node.left), schema_for(node.right)
            if node.output in left or node.output in right:
                _fail(f"node {node.id!r}.output", "mark join requires a fresh output column")
            _validate_join_keys(node.keys, left, right, f"node {node.id!r}.keys")
            _validate_join_keys(node.mark_keys, left, right, f"node {node.id!r}.mark_keys",
                                mark=True, binary64_mode=binary64_mode)
            result = left | {node.output: Column(node.output, BOOL, True)}
        elif isinstance(node, Join):
            result = _join(node, schema_for(node.left), schema_for(node.right), binary64_mode)
        elif isinstance(node, UnionAll):
            result = _union(node, [schema_for(item.node) for item in node.inputs])
        else:
            _fail("snapshot.plan.nodes", f"unknown node class {type(node).__name__}")

        visiting.remove(node_id)
        schemas[node_id] = result
        return result

    root_schema = schema_for(snapshot.plan.root)
    for subplan in snapshot.plan.subplans:
        schema_for(subplan.root)
    unreachable = nodes.keys() - schemas.keys()
    if unreachable:
        _fail(
            "snapshot.plan.nodes",
            f"nodes are not reachable from the root: {', '.join(sorted(unreachable))}",
        )
    for column in snapshot.plan.output:
        if column not in root_schema:
            _fail("snapshot.plan.output", f"column {column!r} is not produced by the root")
    return schemas


def _scan(node: Scan, tables: Mapping[str, Table], binary64_mode: bool) -> dict[str, Column]:
    table = tables.get(node.table)
    if table is None:
        _fail(f"node {node.id!r}", f"unknown table {node.table!r}")
    table_columns = table.column_map()
    if node.error_on_nonempty and (
            node.storage != "column" or node.pushed_limit is not None or table.derived_from is not None
            or node.predicate is not None or node.open_error is not None):
        _fail(f"node {node.id!r}.error_on_nonempty", "filter initialization requires a full column read")
    if node.open_error is not None:
        path = f"node {node.id!r}.open_error"
        if node.storage != "column" or node.pushed_limit is not None or table.derived_from is not None:
            _fail(path, "scan opening error requires an uncapped column table read")
        # No row bindings are in scope. This test must have a definite
        # value on every input, including a database with no rows.
        result_type = infer_expression(node.open_error, {}, path, binary64_mode=binary64_mode)
        if result_type != ValueType(BOOL, False) or not total_probe_expression(node.open_error):
            _fail(path, "scan opening error must be a total required Boolean")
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
    return result


def _lookup(
    node: PointLookup,
    input_schema: Mapping[str, Column],
    tables: Mapping[str, Table],
    snapshot: Snapshot,
) -> dict[str, Column]:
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
    return result


def _binding_scope(
    node: Project | Filter,
    input_schema: Mapping[str, Column],
    virtual_columns: Mapping[str, Mapping[str, Column]],
) -> dict[str, Column]:
    result = dict(input_schema)
    for binding, column in virtual_columns.get(node.id, {}).items():
        if binding in input_schema:
            _fail(
                f"node {node.id!r}",
                f"subplan binding {binding!r} collides with an "
                "input column",
            )
        result[binding] = column
    return result


def _project(
    node: Project,
    input_schema: Mapping[str, Column],
    virtual_columns: Mapping[str, Mapping[str, Column]],
    binary64_mode: bool,
) -> dict[str, Column]:
    expression_schema = _binding_scope(node, input_schema, virtual_columns)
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
            check_shape(column.expression, expression_path)
            value_type = ValueType(VOID, False)
        elif (
            column.expression.kind == "column"
            and column.expression.column in expression_schema
            and expression_schema[column.expression.column].type == VOID
        ):
            check_shape(column.expression, expression_path)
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
    return result


def _lateral_apply(
    node: LateralApply,
    domain: Mapping[str, Column],
    body: Mapping[str, Column],
    nodes: Mapping[str, PlanNode],
) -> dict[str, Column]:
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
    return result


def _nullable_columns(columns: Mapping[str, Column]) -> dict[str, Column]:
    return {name: replace(column, nullable=True) for name, column in columns.items()}


def _validate_join_keys(
    keys: tuple[JoinKey, ...],
    left: Mapping[str, Column],
    right: Mapping[str, Column],
    path: str,
    *,
    mark: bool = False,
    binary64_mode: bool = False,
) -> None:
    for index, key in enumerate(keys):
        key_path = f"{path}[{index}]"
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
        _bool(key.equal_nulls, f"{key_path}.equal_nulls")
        _bool(key.equal_nan, f"{key_path}.equal_nan")
        if key.equal_nan and (key.equal_nulls or not decimal.is_type(left_column.type)
                              or not decimal.is_type(right_column.type)):
            _fail(key_path, "stored Decimal equality requires two Decimal keys and rejects NULLs")
        if key.equal_nulls and not (
            left_column.type == right_column.type and supports_null_equal_join(left_column.type)
            or ordinary_integer_comparison_compatible(left_column.type, right_column.type)
        ):
            _fail(key_path, "null-equal join keys require identical reviewed scalar types or two integers")
        if mark:
            a, b = left_column.type, right_column.type
            if (not membership_comparison_compatible(a, b)
                    or not binary64_mode and FLOAT_TYPES.intersection((a, b))):
                _fail(key_path, f"unsupported mark comparison between {a} and {b}")
            continue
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


def _integer_join_cast_is_complete(lhs, rhs, kind):
    """GetJoinKeyTypes may coerce to the retained side before matching."""
    if kind.startswith("left"):
        return integer_cast_is_complete(rhs, lhs)
    if kind.startswith("right"):
        return integer_cast_is_complete(lhs, rhs)
    return integer_comparison_compatible(lhs, rhs)


def _packed_key(key, left, right, kind, *, mark=False):
    """Model GetJoinKeyTypes and StrictCast before physical hash comparison.

    A packed Decimal compares stored coefficients, including the NaN code.
    Null-equal keys already do this. On an oriented join the other side is
    cast to the retained side's type. A lossy StrictCast checks ordinary
    equality, so it drops NaNs and all inexact candidates before matching.
    """
    lhs, rhs = left[key.left].type, right[key.right].type
    if products.parse_type(lhs) or products.parse_type(rhs):
        # A tuple with a NULL field can be present as a whole. Neither
        # its packed equality nor its hash follows from scalar SQL '='.
        _fail("join key", "physical product key packing is not modeled")
    if mark and lhs != rhs:
        # The mark join retains the left slot. Admit only complete
        # conversions preserving presence and all comparison outcomes.
        if FLOAT_TYPES.intersection((lhs, rhs)) and (lhs, rhs) != ("Double", "Float"):
            _fail("mark key", "lossy floating mark comparison needs an explicit conversion")
        if temporal_peers(lhs, rhs) and not (lhs in {"Timestamp64", "Interval64"}
                                             or lhs == "Timestamp" and rhs in {"Date", "Datetime"}):
            _fail("mark key", "lossy temporal mark comparison needs an explicit conversion")
    if ordinary_integer_comparison_compatible(lhs, rhs):
        # A failed StrictCast cannot create an ordinary match. It CAN
        # match a NULL group key or change a FALSE mark to UNKNOWN.
        # Across optimizer versions the implicit target differs. Require
        # the materialized key expression when that distinction matters.
        if (key.equal_nulls or mark) and not _integer_join_cast_is_complete(lhs, rhs, kind):
            _fail("join key", "lossy NULL-sensitive integer join needs an explicit conversion")
        return key
    a = decimal.parse_type(lhs)
    b = decimal.parse_type(rhs)
    if key.equal_nulls or a is None or b is None:
        return key
    if max(a.integral_digits, b.integral_digits) + max(a.scale, b.scale) > decimal.MAX_PRECISION:
        _fail("join key", "physical Decimal alignment would exceed maximum precision")
    # Inner, full and exclusion joins widen both inputs to a common type.
    lossless = True
    if kind.startswith(("left", "right")):
        source, target = (b, a) if kind.startswith("left") else (a, b)
        lossless = source.scale <= target.scale and source.integral_digits <= target.integral_digits
    if mark and not lossless:
        # A failed conversion contributes UNKNOWN to IN, unlike an
        # ordinary key where a failed conversion just prevents a match.
        _fail("mark key", "lossy Decimal mark comparison needs a nullable conversion")
    return key if key.equal_nan == lossless else replace(key, equal_nan=lossless)


def resolve_physical_keys(snapshot, schemas):
    """Only matching behavior changes. Column types and routing stay intact."""
    changed = {}
    for node in snapshot.plan.nodes:
        if not isinstance(node, (Join, MarkJoin)):
            continue
        left, right = schemas[node.left], schemas[node.right]
        kind = "left" if isinstance(node, MarkJoin) else node.kind
        keys = tuple(_packed_key(k, left, right, kind) for k in node.keys)
        if isinstance(node, MarkJoin):
            marks = tuple(_packed_key(k, left, right, kind, mark=True) for k in node.mark_keys)
            if keys != node.keys or marks != node.mark_keys:
                changed[node.id] = replace(node, keys=keys, mark_keys=marks)
        elif keys != node.keys:
            changed[node.id] = replace(node, keys=keys)
    if not changed:
        return snapshot
    nodes = tuple(changed.get(node.id, node) for node in snapshot.plan.nodes)
    return replace(snapshot, plan=replace(snapshot.plan, nodes=nodes))


def _join(
    node: Join,
    left: dict[str, Column],
    right: dict[str, Column],
    binary64_mode: bool,
) -> dict[str, Column]:
    left_payload, right_payload = shape(node.kind).payloads
    overlap = left.keys() & right.keys()
    if overlap and Payload.ABSENT not in (left_payload, right_payload):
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
    _validate_join_keys(node.keys, left, right, f"node {node.id!r}.keys")
    predicate_type = infer_expression(
        node.predicate,
        left | right,
        f"node {node.id!r}.predicate",
        binary64_mode=binary64_mode,
    )
    if predicate_type.name != BOOL:
        _fail(f"node {node.id!r}.predicate", "join predicate must be Boolean")

    if right_payload is Payload.ABSENT:
        return dict(left)
    if left_payload is Payload.ABSENT:
        return dict(right)
    if left_payload is Payload.NULL_EXTENDED:
        left = _nullable_columns(left)
    if right_payload is Payload.NULL_EXTENDED:
        right = _nullable_columns(right)
    return left | right


def _union(node: UnionAll, input_schemas: Sequence[Mapping[str, Column]]) -> dict[str, Column]:
    _unique(node.output, f"node {node.id!r} output")
    if any(len(item.columns) != len(node.output) for item in node.inputs):
        _fail(f"node {node.id!r}", "every union input must match the output arity")
    result = {}
    for position, output_name in enumerate(node.output):
        inputs: list[Column] = []
        for item, input_schema in zip(node.inputs, input_schemas, strict=True):
            input_name = item.columns[position]
            if input_name not in input_schema:
                _fail(f"node {node.id!r}", f"union column {input_name!r} is not available")
            inputs.append(input_schema[input_name])
        # A union mapping only renames columns. Integer promotion, for
        # example, must already be represented by an explicit input cast.
        for index, column in enumerate(inputs[1:], 2):
            if column.type != inputs[0].type:
                _fail(f"node {node.id!r}", f"union output {output_name!r} has mismatched types "
                      f"(input 1 is {inputs[0].type}, input {index} is {column.type})")
        result[output_name] = Column(
            output_name,
            inputs[0].type,
            any(column.nullable for column in inputs),
            integral_avg_rank=all(
                column.integral_avg_rank for column in inputs
            ),
        )
    return result
