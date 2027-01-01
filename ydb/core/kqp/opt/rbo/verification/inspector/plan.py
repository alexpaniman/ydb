"""Small, deterministic text rendering for a semantic snapshot.

The renderer has no optimizer or solver behavior.  It prints every modeled
field and deliberately fails closed when the strict version-one IR grows a new
expression, operator, or StageGraph connection.
"""

from __future__ import annotations

import hashlib
import json
from collections.abc import Callable, Iterable
from typing import TypeVar

from ..rbo_verifier import decimal, ir, operations
from ..rbo_verifier.list_parameters import LIST_TYPES
from ..rbo_verifier.stage_validation import validate_edge
from ..rbo_verifier.types import FLOAT_WIDTHS


T = TypeVar("T")


class InspectionError(ValueError):
    """The in-memory snapshot contains a variant this renderer cannot show."""


def snapshot_digest(snapshot: ir.Snapshot) -> str:
    """Digest this renderer revision's normalized text, not the source JSON.

    Historical digests must be checked with their producer's renderer revision.
    """

    return hashlib.sha256(render_snapshot(snapshot).encode("utf-8")).hexdigest()


def _quote(value: str) -> str:
    return json.dumps(value, ensure_ascii=True, separators=(",", ":"))


def _boolean(value: bool) -> str:
    if type(value) is not bool:
        raise InspectionError("expected a Boolean")
    return "true" if value else "false"


def _optional(value: T | None, render: Callable[[T], str] = str) -> str:
    return "none" if value is None else render(value)


def _list(values: Iterable[T], render: Callable[[T], str] = str) -> str:
    return "[" + ", ".join(render(value) for value in values) + "]"


def _required(value: T | None, field: str) -> T:
    if value is None:
        raise InspectionError(f"expression field {field!r} is missing")
    return value


def _result_type(expr: ir.Expr) -> str:
    name = _required(expr.result_type, "type")
    nullable = _required(expr.nullable, "nullable")
    return f"type={_quote(name)}, nullable={_boolean(nullable)}"


def _render_window(expr: ir.Expr) -> str:
    """The shared expression grammar has already checked the frame."""
    columns = expr.partition_by
    fields = []
    if expr.kind not in ir.WINDOW_RANKING_KINDS:
        fields.append(f"input={_quote(expr.window_input)}")
    if expr.kind not in ir.WINDOW_PARTITION_KINDS:
        fields.extend((f"name={_quote(expr.window_name)}", f"execution_order={expr.execution_order}"))
    # Earlier SUM captures spell a single partition field as a string.
    if expr.kind == "window_sum" and len(columns) == 1:
        fields.append(f"partition_by={_quote(columns[0])}")
    else:
        fields.append(f"partition_by={_list(columns, _quote)}")
    if expr.kind not in ir.WINDOW_PARTITION_KINDS:
        frame = expr.window_frame
        if isinstance(frame, ir.WindowFrame):
            extent = (f"{{unit={_quote(frame.unit)}, start={_optional(frame.start)}, "
                      f"end={_optional(frame.end)}}}")
        else:
            extent = _quote(frame)
        fields.extend((f"order_by={_list(expr.order_by, _order)}", f"frame={extent}"))
    fields.append(_result_type(expr))
    return f"{expr.kind}({', '.join(fields)})"


def render_expression(expression: ir.Expr) -> str:
    """Render one strict-IR expression as an unambiguous single line."""

    try:
        operations.check_shape(expression, "expression")
    except ir.SnapshotError as error:
        raise InspectionError(str(error)) from error
    kind = expression.kind
    if kind == "column":
        return f"column({_quote(str(_required(expression.column, 'column')))})"
    if kind == "parameter":
        name = _required(expression.parameter, "name")
        scalar_type = _required(expression.result_type, "type")
        nullable = _required(expression.nullable, "nullable")
        if (not isinstance(name, str) or len(name) < 2 or not name.startswith("$")
                or type(nullable) is not bool or expression.args):
            raise InspectionError("malformed scalar parameter expression")
        return (f"parameter(name={_quote(name)}, type={_quote(scalar_type)}, "
                f"nullable={_boolean(nullable)})")
    if kind == "bound":
        depth = _required(expression.depth, "depth")
        if type(depth) is not int or depth < 0:
            raise InspectionError("expression field 'depth' is not a non-negative integer")
        return f"bound(depth={depth})"
    if kind == "void":
        return "void()"
    if kind == "literal":
        scalar_type = str(_required(expression.result_type, "type"))
        value = _required(expression.value, "value")
        if isinstance(value, decimal.Literal):
            value = decimal.literal_json(value)
        elif scalar_type in FLOAT_WIDTHS:
            width = FLOAT_WIDTHS[scalar_type]
            if type(value) is not int or not 0 <= value < 1 << width:
                raise InspectionError(f"{scalar_type} literal must contain {width}-bit IEEE bits")
            value = {"bits": f"{value:0{width // 4}x}"}
        optional = ", nullable=true" if expression.nullable else ""
        return f"literal(type={_quote(scalar_type)}, value={json.dumps(value, ensure_ascii=True)}{optional})"
    if kind == "null":
        scalar_type = str(_required(expression.result_type, "type"))
        return f"null(type={_quote(scalar_type)})"
    if kind in ir.WINDOW_KINDS:
        return _render_window(expression)
    if kind in {"and", "or"}:
        return f"{kind}(args={_list(expression.args, render_expression)})"
    if kind in {"not", "exists"}:
        return f"{kind}(arg={render_expression(expression.args[0])})"
    if kind == "in_parameter":
        if (expression.parameter_type not in LIST_TYPES or type(expression.ansi) is not bool
                or not isinstance(expression.parameter, str) or len(expression.parameter) < 2
                or not expression.parameter.startswith("$")):
            raise InspectionError("malformed IN parameter expression")
        return (f"in_parameter(name={_quote(expression.parameter)}, "
                f"parameter_type={_quote(expression.parameter_type)}, ansi={_boolean(expression.ansi)}, "
                f"lookup={render_expression(expression.args[0])}, nullable={_boolean(expression.nullable)})")
    if kind == "in":
        return (
            f"in(lookup={render_expression(expression.args[0])}, "
            f"items={_list(expression.args[1:], render_expression)})"
        )
    if kind in operations.COMPARISONS or kind in operations.DECIMAL_KEY_ORDERS:
        fields = (
            f"left={render_expression(expression.args[0])}, "
            f"right={render_expression(expression.args[1])}"
        )
        if kind == "eq":
            fields += f", null_safe={_boolean(expression.null_safe)}"
        return f"{kind}({fields})"
    if kind in operations.TYPED_BINARY:
        left, right = map(render_expression, expression.args)
        return f"{kind}(left={left}, right={right}, {_result_type(expression)})"
    if kind in operations.TYPED_UNARY:
        argument = f"arg={render_expression(expression.args[0])}"
        if kind in operations.SOURCE_TYPED:
            source_type = _required(expression.source_type, "source_type")
            argument += f", source_type={_quote(source_type)}"
        return f"{kind}({argument}, {_result_type(expression)})"
    if kind in {"if", "if_present"}:
        names = ("condition", "then", "else") if kind == "if" else ("optional", "present", "missing")
        fields = [f"{name}={render_expression(arg)}" for name, arg in zip(names, expression.args, strict=True)]
        return f"{kind}({', '.join(fields)}, {_result_type(expression)})"
    if kind == "product":
        return f"product({_result_type(expression)}, args={_list(expression.args, render_expression)})"
    if kind == "text_call":
        name = _required(expression.fingerprint, "name")
        return (f"text_call(name={_quote(name)}, {_result_type(expression)}, "
                f"args={_list(expression.args, render_expression)})")
    if kind in operations.OPAQUE_CALLS:
        fingerprint = _required(expression.fingerprint, "fingerprint")
        return (f"{kind}(fingerprint={_quote(fingerprint)}, {_result_type(expression)}, "
                f"args={_list(expression.args, render_expression)})")
    raise InspectionError(f"unknown expression kind {kind!r}")


def _order(item: ir.SortOrder) -> str:
    direction = "asc" if item.ascending else "desc"
    nulls = "first" if item.nulls_first else "last"
    comparison = (
        ""
        if item.comparison is None
        else f", comparison={_quote(item.comparison)}"
    )
    return (
        f"{{column={_quote(item.column)}, direction={direction}, "
        f"nulls={nulls}{comparison}}}"
    )


def _aggregate_state(state: ir.AverageStateType | ir.VarianceStateType | None) -> str:
    def render(item: ir.AverageStateType | ir.VarianceStateType) -> str:
        if isinstance(item, ir.VarianceStateType):
            if item.kind != "binary64_variance_v1":
                raise InspectionError(f"unknown variance state kind {item.kind!r}")
            return (
                f"{{kind={_quote(item.kind)}, source_type={_quote(item.source_type)}, "
                f"nullable={_boolean(item.nullable)}, mean_type={_quote(item.mean_type)}, "
                f"count_type={_quote(item.count_type)}, m2_type={_quote(item.m2_type)}}}"
            )
        if not isinstance(item, ir.AverageStateType):
            raise InspectionError(f"unknown aggregate state class {type(item).__name__!r}")
        if item.kind == "decimal":
            return (
                f"{{sum_type={_quote(item.sum_type)}, "
                f"count_type={_quote(item.count_type)}, "
                f"nullable={_boolean(item.nullable)}}}"
            )
        if item.kind == ir.INTEGRAL_DOUBLE_AVERAGE_STATE.kind:
            if item.source_type is None or item.exact_when_count_at_most is None:
                raise InspectionError("integral avg state is missing its source type or exact-count bound")
            exact = f", exact_when_count_at_most={item.exact_when_count_at_most}"
        elif item == ir.binary64_average_state(item.nullable):
            exact = ""
        else:
            raise InspectionError(f"unknown avg state kind {item.kind!r}")
        return (
            f"{{kind={_quote(item.kind)}, source_type={_quote(item.source_type)}, "
            f"sum_type={_quote(item.sum_type)}, count_type={_quote(item.count_type)}, "
            f"nullable={_boolean(item.nullable)}{exact}}}"
        )

    return _optional(state, render)


def _join_key(key: ir.JoinKey) -> str:
    policy = ", equal_nulls=true" if key.equal_nulls else ""
    return f"{{left={_quote(key.left)}, right={_quote(key.right)}{policy}}}"


def _scan_column(column: ir.ScanColumn) -> str:
    return f"{{source={_quote(column.source)}, output={_quote(column.output)}}}"


def render_node(node: ir.PlanNode) -> str:
    """Render one plan operator, including all fields specific to its variant."""

    prefix = f"node {_quote(node.id)} "
    if isinstance(node, ir.EmptySource):
        return prefix + "empty_source"
    if isinstance(node, ir.PointLookup):
        return (f"point_lookup {_quote(node.id)} input={_quote(node.input)} table={_quote(node.table)} "
                f"keys={_list(node.keys, lambda key: _quote(key.input) + '->' + _quote(key.source))} "
                f"columns={_list(node.columns, lambda col: _quote(col.source) + '->' + _quote(col.output))}")
    if isinstance(node, ir.Scan):
        return (
            prefix + f"scan table={_quote(node.table)} columns={_list(node.columns, _scan_column)} "
            f"predicate={_optional(node.predicate, render_expression)} "
            f"pushed_limit={_optional(node.pushed_limit, render_expression)}"
            + (f" predicate_columns={_list(node.predicate_columns, _scan_column)}" if node.predicate_columns else "")
            + (f" storage={_quote(node.storage)}" if node.storage is not None else "")
            + (f" open_error={render_expression(node.open_error)}" if node.open_error is not None else "")
        )
    if isinstance(node, ir.Project):
        columns = _list(
            node.columns,
            lambda item: (
                f"{{output={_quote(item.output)}, "
                f"expression={render_expression(item.expression)}, "
                f"error_on_null={_boolean(item.error_on_null)}, "
                f"require_total={_boolean(item.require_total)}"
                + (f", require_at_most_one={_quote(item.require_at_most_one)}"
                   if item.require_at_most_one is not None else "") + "}"
            ),
        )
        return (
            prefix + f"{'logical_window' if node.logical_window else 'project'} input={_quote(node.input)} columns={columns} "
            f"ordered={_boolean(node.ordered)}"
        )
    if isinstance(node, ir.Filter):
        return (
            prefix + f"filter input={_quote(node.input)} "
            f"predicate={render_expression(node.predicate)}"
        )
    if isinstance(node, ir.LateralApply):
        binds = ", ".join(f"{_quote(bind)}={_quote(domain)}" for bind, domain in node.bindings)
        return prefix + f"lateral_apply left={_quote(node.left)} right={_quote(node.right)} bindings=[{binds}]"
    if isinstance(node, ir.OuterBind):
        output = "" if node.output is None else f"output={_quote(node.output)} "
        return (
            prefix + f"outer_bind input={_quote(node.input)} "
            f"dependency={_quote(node.dependency)} "
            f"{output}type={_quote(node.type)} nullable={_boolean(node.nullable)}"
        )
    if isinstance(node, ir.Limit):
        return (
            prefix + f"limit input={_quote(node.input)} "
            f"count={render_expression(node.count)} "
            f"offset={_optional(node.offset, render_expression)} phase={node.phase} "
            f"ensure_at_most_one={_boolean(node.ensure_at_most_one)}"
        )
    if isinstance(node, ir.Sort):
        return (
            prefix + f"sort input={_quote(node.input)} order={_list(node.order, _order)} "
            f"limit={_optional(node.limit, render_expression)} phase={node.phase}"
        )
    if isinstance(node, ir.Aggregate):
        aggregates = _list(
            node.aggregates,
            lambda item: (
                f"{{input={_quote(item.input)}, function={_quote(item.function)}, "
                f"output={_quote(item.output)}, type={_quote(item.output_type)}, "
                f"nullable={_boolean(item.output_nullable)}, distinct={_boolean(item.distinct)}, "
                f"unwrap={_boolean(item.unwrap)}, state={_aggregate_state(item.state)}}}"
            ),
        )
        return (
            prefix + f"aggregate input={_quote(node.input)} "
            f"keys={_list(node.keys, _quote)} aggregates={aggregates} "
            f"phase={node.phase} distinct_all={_boolean(node.distinct_all)}"
        )
    if isinstance(node, ir.Join):
        return (
            prefix + f"join left={_quote(node.left)} right={_quote(node.right)} "
            f"kind={node.kind} keys={_list(node.keys, _join_key)} "
            f"predicate={render_expression(node.predicate)}"
        )
    if isinstance(node, ir.UnionAll):
        inputs = _list(
            node.inputs,
            lambda item: f"{{node={_quote(item.node)}, columns={_list(item.columns, _quote)}}}",
        )
        return (
            prefix + f"union_all inputs={inputs} output={_list(node.output, _quote)} "
            f"ordered={_boolean(node.ordered)}"
        )
    raise InspectionError(f"unknown plan node class {type(node).__name__!r}")


def render_edge(edge: ir.StageEdge) -> str:
    """Render one StageGraph connection, including all variant settings."""

    try:
        validate_edge(edge, "edge")
    except ir.SnapshotError as error:
        raise InspectionError(str(error)) from error
    common = (
        f"edge {_quote(edge.id)} producer={_quote(edge.producer)} "
        f"producer_output={edge.producer_output} consumer={_quote(edge.consumer)} "
        f"consumer_input={edge.consumer_input} occurrence={edge.occurrence} kind={edge.kind}"
    )
    if edge.kind in {"map", "stream_lookup", "broadcast"}:
        return common
    if edge.kind == "hash_shuffle":
        return (
            common + f" keys={_list(edge.keys, _quote)} "
            f"hash_function={_quote(edge.hash_function)} "
            f"use_spilling={_boolean(edge.use_spilling)}"
        )
    if edge.kind == "union_all":
        return common + f" parallel={_boolean(edge.parallel)}"
    if edge.kind == "merge":
        return common + f" order={_list(edge.order, _order)}"
    raise InspectionError(f"unknown StageGraph connection kind {edge.kind!r}")


def _column(column: ir.Column) -> str:
    nullability = "nullable" if column.nullable else "not_null"
    rank = ", integral_avg_rank=true" if column.integral_avg_rank else ""
    return f"{{name={_quote(column.name)}, type={_quote(column.type)}, {nullability}{rank}}}"


def _subplan(subplan: ir.Subplan) -> str:
    def column_metadata(column: ir.SubplanOutput) -> str:
        return (
            f"{{column={_quote(column.column)}, "
            f"type={_quote(column.type)}, "
            f"nullable={_boolean(column.nullable)}}}"
        )

    if isinstance(subplan, ir.ScalarSubplan):
        return (
            f"subplan binding={_quote(subplan.binding)} kind=scalar "
            f"root={_quote(subplan.root)} "
            f"output={column_metadata(subplan.output)} "
            f"type={_quote(subplan.output.type)} nullable=true "
            f"dependencies={_list(subplan.dependencies, _quote)} "
            f"consumers={_list(subplan.consumers, _quote)}"
        )
    if isinstance(subplan, ir.ExistsSubplan):
        return (
            f"subplan binding={_quote(subplan.binding)} kind=exists "
            f"root={_quote(subplan.root)} "
            f"predicate={_optional(subplan.predicate, render_expression)} "
            f"type={_quote(ir.BOOL)} nullable=false "
            f"dependencies={_list(subplan.dependencies, _quote)} "
            f"consumers={_list(subplan.consumers, _quote)}"
            + (" bound_body=true" if subplan.bound_body else "")
        )
    if isinstance(subplan, ir.InSubplan):
        return (
            f"subplan binding={_quote(subplan.binding)} kind=in "
            f"root={_quote(subplan.root)} "
            f"lookup={column_metadata(subplan.lookup)} "
            f"output={column_metadata(subplan.output)} "
            f"type={_quote(ir.BOOL)} nullable={_boolean(subplan.nullable)} "
            f"dependencies={_list(subplan.dependencies, _quote)} "
            f"consumers={_list(subplan.consumers, _quote)}"
            + (f" predicate={render_expression(subplan.predicate)}" if subplan.predicate is not None else "")
            + (f" element={render_expression(subplan.element)}" if subplan.element is not None else "")
            + (" bound_body=true" if subplan.bound_body else "")
        )
    raise InspectionError(
        f"unknown subplan class {type(subplan).__name__!r}"
    )


def render_snapshot(snapshot: ir.Snapshot) -> str:
    """Render one validated semantic snapshot, ending with exactly one newline."""

    schemas = ir.validate_snapshot(snapshot)
    output = tuple(schemas[snapshot.plan.root][name] for name in snapshot.plan.output)
    lines = [
        f"semantic_snapshot format={_quote(ir.FORMAT)} version={ir.VERSION} "
        f"semantic_mode={_optional(snapshot.semantic_mode, _quote)}"
        + (" unordered_result=true" if snapshot.unordered_result else ""),
        f"schema tables={len(snapshot.tables)}",
    ]
    for table in snapshot.tables:
        keys = _list(
            table.unique_keys,
            lambda key: (
                f"{{columns={_list(key.columns, _quote)}, "
                f"nulls_distinct={_boolean(key.nulls_distinct)}}}"
            ),
        )
        lines.append(
            f"  table {_quote(table.name)} columns={_list(table.columns, _column)} "
            f"unique_keys={keys}"
            + (f" primary_key={table.primary_key!r}" if table.primary_key is not None else "")
            + (f" derived_from={_quote(table.derived_from)}" if table.derived_from is not None else "")
            + (f" uniform_column_shard_keys={_list(table.uniform_column_shard_keys, _quote)}"
               if table.uniform_column_shard_keys else "")
            + (f" modulo_column_shards={table.modulo_column_shards.count}"
               f" keys={_list(table.modulo_column_shards.keys, _quote)}" if table.modulo_column_shards else "")
        )

    lines.extend((
        f"plan root={_quote(snapshot.plan.root)} output={_list(snapshot.plan.output, _quote)} "
        f"subplans={len(snapshot.plan.subplans)}",
        f"  output_schema={_list(output, _column)}",
    ))
    lines.extend(f"  {_subplan(subplan)}" for subplan in snapshot.plan.subplans)
    lines.extend(f"  {render_node(node)}" for node in snapshot.plan.nodes)

    graph = snapshot.stage_graph
    if graph is None:
        lines.append("stage_graph none")
        return "\n".join(lines) + "\n"

    task_counts = ir.stage_task_counts(snapshot)
    lines.append(
        f"stage_graph root_stage={_quote(graph.root_stage)} "
        f"stages={len(graph.stages)} edges={len(graph.edges)} assumptions=[]"
        + (f" native_block_joins={_list(sorted(graph.native_block_joins), _quote)}" if graph.native_block_joins else "")
    )
    for stage in graph.stages:
        outputs = _list(
            stage.outputs,
            lambda item: f"{{index={item.index}, node={_quote(item.node)}}}",
        )
        lines.append(
            f"  stage {_quote(stage.id)} tasks={task_counts[stage.id]} "
            f"source_storage={_optional(stage.source_storage, _quote)} "
            f"nodes={_list(stage.nodes, _quote)} inputs={_list(stage.inputs, _quote)} "
            f"outputs={outputs}"
        )
    lines.extend(f"  {render_edge(edge)}" for edge in graph.edges)
    return "\n".join(lines) + "\n"
