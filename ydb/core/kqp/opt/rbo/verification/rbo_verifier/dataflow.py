"""Whole-plan checks for aggregate states, error projections and Void.

A locally well-typed operator cannot establish that an internal value
is used only by the matching consumer. Trace its lineage to every use.
"""

from __future__ import annotations

from typing import TYPE_CHECKING, Mapping

from . import decimal
from .model import (
    Aggregate, AggregateTrait, Column, EmptySource, Filter, Join, LateralApply, Limit, MarkJoin, OuterBind, PlanNode,
    PointLookup, Project, Scan, Sort, UnionAll, _fail, expression_columns, plan_node_inputs,
)
from .join import Payload, shape
from .types import BOOL, VOID

if TYPE_CHECKING:
    from .snapshot import Snapshot


def demanded_columns(plan, nodes, schemas, *, skip_predicates=()) -> dict[str, set[str]]:
    """Bound demand at forwarding maps, including every consumer of a shared stream.

    Only direct copies may be dead. Count every computed expression as a
    use. Unknown operators and correlated inputs retain their full schema.
    A caller moving a predicate must check that predicate independently.
    """
    def all_columns():
        return {key: set(schema) for key, schema in schemas.items()}

    if plan.subplans or nodes.keys() != schemas.keys():
        return all_columns()
    needed = {key: set() for key in nodes}
    needed[plan.root].update(plan.output)
    # Validation builds a child's schema before the parent's.
    for key in reversed(schemas):
        node = nodes[key]
        live = needed[key]
        if isinstance(node, Project):
            source = needed[node.input]
            for p in node.columns:
                if (p.expression.kind != "column" or p.output in live
                        or p.error_on_null or p.require_total or p.require_at_most_one is not None):
                    source.update(expression_columns(p.expression))
                    if p.require_at_most_one is not None:
                        source.add(p.require_at_most_one)
        elif isinstance(node, (Filter, Sort, Limit)):
            source = needed[node.input]
            source.update(live)
            if isinstance(node, Filter) and key not in skip_predicates:
                source.update(expression_columns(node.predicate))
            elif isinstance(node, Sort):
                source.update(k.column for k in node.order)
        elif isinstance(node, Aggregate):
            needed[node.input].update(node.keys)
            needed[node.input].update(t.input for t in node.aggregates)
        elif isinstance(node, (Join, MarkJoin)):
            if isinstance(node, MarkJoin):
                needed[node.left].update(live - {node.output})
                keys = node.keys + node.mark_keys
            else:
                uses = live | expression_columns(node.predicate)
                needed[node.left].update(uses.intersection(schemas[node.left]))
                needed[node.right].update(uses.intersection(schemas[node.right]))
                keys = node.keys
            needed[node.left].update(k.left for k in keys)
            needed[node.right].update(k.right for k in keys)
        elif isinstance(node, UnionAll):
            for arm in node.inputs:
                needed[arm.node].update(src for name, src in zip(node.output, arm.columns) if name in live)
        elif not isinstance(node, (EmptySource, Scan)):
            return all_columns()
    return needed


def _void_columns(columns: Mapping[str, Column]) -> set[str]:
    return {name for name, column in columns.items() if column.type == VOID}


def validate_average_state_dataflow(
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
        double_sum = final_trait.integral_average or final_trait.binary64_average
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


def validate_error_projection_dataflow(snapshot: Snapshot) -> None:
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
        # The result labels are a separate ordered Project in native plans.
        # A direct copy demanded by the result consumes the checked value
        # on exactly the same rows. No filter, limit or computed use may
        # intervene between UNWRAP and that observation.
        if node.id not in subplan_nodes and len(node_consumers) == 1:
            consumer = node_consumers[0]
            if (isinstance(consumer, Project) and consumer.id == snapshot.plan.root
                    and consumer.ordered and not consumer.logical_window
                    and all(c.expression.kind == "column" and not c.error_on_null
                            and not c.require_total and c.require_at_most_one is None for c in consumer.columns)
                    and set(marked) <= {c.expression.column for c in consumer.columns if c.output in snapshot.plan.output}):
                continue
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
            "marked output observed directly or through a result rename, or the private direct right input "
            "of one keyed left_semi Join with every marked output used "
            "as an exact right key",
        )


def validate_void_dataflow(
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

        if isinstance(node, MarkJoin):
            if _void_columns(schemas[node.right]) or any(
                k.left in _void_columns(schemas[node.left]) for k in (*node.keys, *node.mark_keys)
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

            left, right = shape(node.kind).payloads
            if (right is Payload.ABSENT and not right_voids <= left_voids
                    or left is Payload.ABSENT and not left_voids <= right_voids):
                _fail(f"node {node.id!r}", message)
            continue

        if isinstance(node, UnionAll):
            for item in node.inputs:
                input_voids = _void_columns(schemas[item.node])
                if not input_voids.issubset(item.columns):
                    _fail(f"node {node.id!r}", message)
            continue

        raise AssertionError(f"unknown node class {type(node).__name__}")
