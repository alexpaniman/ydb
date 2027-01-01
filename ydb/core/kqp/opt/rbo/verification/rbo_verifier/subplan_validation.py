"""Binding checks for subqueries and lateral plans.

First declare binding types so node schemas can be inferred. Then check
the inferred results, dependencies and consumers of every binding.
"""

from __future__ import annotations

from typing import TYPE_CHECKING, Mapping

from .effects import closed_probe_input, total_probe_expression
from .types import BOOL, FLOAT_TYPES, equality_comparison_compatible, string_comparison_compatible
from .expression_types import infer_expression
from .model import (
    Aggregate, BINARY64_SEMANTIC_MODE, Column, ExistsSubplan, Expr, Filter, InSubplan, LateralApply, Limit,
    OuterBind, PlanNode, Project, ScalarSubplan, Scan, Sort, ValueType,
    _conjuncts, _fail, _node_expressions, _plan_descendants, _unique,
    expression_columns, has_bound_body, plan_node_inputs,
)

if TYPE_CHECKING:
    from .snapshot import Snapshot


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


def subplan_columns(
    snapshot: Snapshot, nodes: Mapping[str, PlanNode],
) -> dict[str, dict[str, Column]]:
    """Declare the virtual columns visible to each filter or projection."""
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
        if isinstance(subplan, (ScalarSubplan, InSubplan)) and subplan.output.type in FLOAT_TYPES:
            _fail(path, f"subplans may not transport {subplan.output.type}")
        if isinstance(subplan, InSubplan) and subplan.lookup.type in FLOAT_TYPES:
            _fail(path, f"subplans may not transport {subplan.lookup.type}")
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

    return virtual_columns


def validate_subplans(
    snapshot: Snapshot,
    nodes: Mapping[str, PlanNode],
    schemas: Mapping[str, Mapping[str, Column]],
    virtual_columns: Mapping[str, Mapping[str, Column]],
) -> None:
    """Check correlation, scope, ownership and result types against the inferred schemas."""
    binary64_mode = snapshot.semantic_mode == BINARY64_SEMANTIC_MODE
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
        if (not isinstance(owner, ScalarSubplan) or not all(c in main_nodes for c in owner.consumers)
                or nested_bindings_by_owner[nested.binding]):
            return False
        if isinstance(nested, ScalarSubplan):
            # Each invocation binds the immediate consumer's row. An
            # enclosing capture must first become a column of that row.
            # A closed scalar would need a separate sharing contract.
            return has_bound_body(nested)
        # A Boolean lookup inside the scalar uses a fixed inner bag.
        return (not nested.bound_body
                and (nested.predicate is None or total_probe_expression(nested.predicate))
                and closed_probe_input(nested.root, nodes, virtual_columns))

    nested_error = ("unsupported nested binding: IN accepts a leaf scalar or one-level IN, "
                    "and a top-level scalar accepts a correlated leaf scalar or a deterministic leaf IN or EXISTS")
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
        schema = schemas[subplan.root]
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
                total_probe = closed_probe_input(subplan.root, nodes, virtual_columns) and total_probe_expression(predicate)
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
            # Membership uses the same ordinary equality as a mark key.
            # Keep String and Utf8 descriptors distinct at the list boundary.
            lookup, output = subplan.lookup, subplan.output
            if (not equality_comparison_compatible(lookup.type, output.type)
                    or lookup.type != output.type and string_comparison_compatible(lookup.type, output.type)):
                _fail(path, "IN operand types must match exactly or admit numeric comparison")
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
                if not closed_probe_input(subplan.root, nodes, virtual_columns):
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
                if not all(total_probe_expression(term) for term in expressions):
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
