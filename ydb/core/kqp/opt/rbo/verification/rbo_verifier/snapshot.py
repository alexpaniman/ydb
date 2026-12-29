"""A snapshot is a set of roots and inputs. Admission establishes their joint invariants.

All operators must pass the same checks whether constructed directly, read
from semantic JSON or lowered from a native archive. A successful validation
establishes schemas, never eligibility for a particular rewrite proof.
"""

from __future__ import annotations

from dataclasses import dataclass

from .dataflow import validate_average_state_dataflow, validate_error_projection_dataflow, validate_void_dataflow
from .model import (
    BINARY64_ORDER_COMPARISON, Column, Join, MarkJoin, Plan, Scan, Sort, StageGraph, Table, _fail, _unique,
    checked_concat_corridor, query_parameters, uses_binary64, validate_catalog,
)
from .plan_schema import infer_plan_schemas, validate_node_options
from .some_selection import selection, staged_some
from .stage_validation import validate_stage_declarations, validate_stage_graph
from .subplan_validation import subplan_columns, validate_subplans
from .window_admission import validate_window_dataflow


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


def validate_snapshot(snapshot: Snapshot) -> dict[str, dict[str, Column]]:
    """Validate references and types, returning every node's output schema."""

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
        if staged_some(snapshot) and selection(snapshot) is None:
            _fail("snapshot.stage_graph", "staged SOME requires matching local and final groups over a single routed scan")
    return schemas
