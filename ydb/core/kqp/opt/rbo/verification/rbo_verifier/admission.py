"""Decide whether a pair is eligible for comparison and validate its interface.

All paths, including certificates, check the domain, catalog and exact result
schema. A query anchor supplies the original observation. Its predicates and
errors must not constrain the two compared programs.
"""

from __future__ import annotations

from dataclasses import dataclass, replace

from .analysis import ValidatedPlan, analyze_validated
from .bounds import RowBound, table_rows, validate_domain
from .errors import ObservationSchemaMismatch, SchemaMismatch, VerificationError
from .ir import (
    BINARY64_ORDER_COMPARISON, BINARY64_SEMANTIC_MODE, Column, Filter, INTEGRAL_AVG_RANK_COMPARISON, Join, Limit,
    NativeContextBoundary, Project, RE2_FILTER_PREFIX, ResultObservation, Scan, Snapshot, Sort, SortOrder, Table, ValueType,
    _total_probe_expression, checked_concat_corridor, query_parameters, snapshot_expressions, uses_binary64,
)

SnapshotPair = tuple[Snapshot, Snapshot]
ValidatedPair = tuple[ValidatedPlan, ValidatedPlan]


def native_context_requirement(boundary: NativeContextBoundary, row_bound: RowBound) -> str | None:
    """Check the adapter's remaining obligations afresh for this row domain."""
    from .group_cardinality import scan_group_bound
    from .logical_congruence import input_cardinality_bound

    validate_domain(row_bound, boundary.snapshot.tables)
    if not boundary.group_bounds:
        return boundary.reason
    snapshot = boundary.snapshot
    schemas = ValidatedPlan(snapshot).schemas
    nodes, tables = snapshot.plan.node_map(), snapshot.table_map()
    for limit in boundary.group_bounds:
        if snapshot.stage_graph is None and not snapshot.plan.subplans:
            cap = scan_group_bound(nodes, tables, limit, row_bound)
            if cap is not None and cap <= limit.maximum:
                continue
        maximum = input_cardinality_bound(snapshot, limit.input, row_bound, schemas, group_columns=limit.keys)
        if maximum is None or maximum > limit.maximum:
            group = f" per key {limit.keys}" if limit.keys else ""
            unit = "row" if limit.maximum == 1 else "rows"
            return (f"{limit.reason} (cannot establish a maximum of {limit.maximum} "
                    f"{unit}{group} at {limit.input})")
    return None


def _checked_concat_producer_bound(
    snapshot: Snapshot,
    producer_input: str,
    row_bound: RowBound,
) -> int:
    """Bound a scan/filter/join producer before tightening it with unique keys."""

    nodes = snapshot.plan.node_map()
    tables = snapshot.table_map()
    cache: dict[str, int] = {}

    def bound(node_id: str) -> int:
        if node_id in cache:
            return cache[node_id]
        node = nodes[node_id]
        if isinstance(node, Scan):
            result = table_rows(row_bound, tables[node.table])
        elif isinstance(node, Filter):
            result = bound(node.input)
        elif isinstance(node, Join) and node.kind in {"cross", "inner"}:
            result = bound(node.left) * bound(node.right)
        else:
            raise VerificationError(
                "checked_concat eager-cardinality gate supports only the "
                "q84 Scan/Filter/Cross-or-Inner-Join producer spine; "
                f"node {node_id!r} is {type(node).__name__}"
            )
        cache[node_id] = result
        return result

    return bound(producer_input)


def check_concat_demand(
    snapshot: Snapshot,
    row_bound: RowBound,
) -> None:
    corridor = checked_concat_corridor(snapshot)
    if corridor is None or not corridor.selectors:
        return
    logical = snapshot
    schemas = ValidatedPlan(snapshot).schemas
    if snapshot.stage_graph is not None:
        # Bound the union of producer task bags. A broadcast can multiply a
        # bag; only use logical join cardinalities after checking routing
        # and the matching local TopSort / final Merge on the actual graph.
        from .physical_congruence import _logical_endpoint
        logical = _logical_endpoint(snapshot, schemas)
        if logical is None:
            raise VerificationError("checked_concat demand requires multiplicity-preserving stage routing")
    maximum = _checked_concat_producer_bound(
        snapshot,
        corridor.producer.input,
        row_bound,
    )
    from .logical_congruence import input_cardinality_bound
    expr = next(c.expression for c in corridor.producer.columns if c.output == corridor.output)
    keyed = input_cardinality_bound(logical, corridor.producer.input, row_bound, schemas,
                                    checked_columns=tuple(a.column for a in expr.args))
    if keyed is not None:
        maximum = min(maximum, keyed)
    for selector in corridor.selectors:
        limit = selector.count if isinstance(selector, Limit) else selector.limit
        if limit is None or limit.kind != "literal" or type(limit.value) is not int:
            raise VerificationError("checked_concat demand requires a literal selector bound")
        if maximum > limit.value:
            operation = "Limit" if isinstance(selector, Limit) else "TopSort"
            raise VerificationError(
                f"checked_concat Project {corridor.producer.id!r} needs coverage of up to "
                f"{maximum} rows at row bound {row_bound}, exceeding "
                f"{operation} {selector.id!r} bound {limit.value}"
            )


def normalize_snapshots(snapshots: tuple[Snapshot, ...], *, required_mode: str | None = None) -> tuple[Snapshot, ...]:
    """One scalar interpretation for both sides and every buffered result.

    Passive snapshots retain their original wire contract. If any root requires
    binary64, interpret every Double as bits and promote legacy AVG order tags;
    otherwise leave even the snapshot objects unchanged.
    """
    # Validate every role before rewriting any mode, including those after
    # the first binary64 root. Short-circuiting would hide unsupported modes.
    modes = tuple(uses_binary64(snapshot.semantic_mode) for snapshot in snapshots)
    if not uses_binary64(required_mode) and not any(modes):
        return snapshots

    def order(items: tuple[SortOrder, ...]) -> tuple[SortOrder, ...]:
        return tuple(
            replace(item, comparison=BINARY64_ORDER_COMPARISON)
            if item.comparison == INTEGRAL_AVG_RANK_COMPARISON else item
            for item in items
        )

    return tuple(replace(
        snapshot,
        semantic_mode=BINARY64_SEMANTIC_MODE,
        plan=replace(snapshot.plan, nodes=tuple(
            replace(node, order=order(node.order)) if isinstance(node, Sort) else node
            for node in snapshot.plan.nodes
        )),
        stage_graph=None if snapshot.stage_graph is None else replace(
            snapshot.stage_graph,
            edges=tuple(replace(edge, order=order(edge.order)) for edge in snapshot.stage_graph.edges),
        ),
    ) for snapshot in snapshots)


def _check_parameters(left, right, context: str) -> None:
    for name, declaration in right.items():
        if name in left and left[name] != declaration:
            raise VerificationError(f"query parameter {name!r} has inconsistent declared types across {context}")


def _check_interface(before: Snapshot, after: Snapshot,
                     parameters: dict[str, ValueType] | None = None) -> None:
    check_catalogs(before, after)
    # A parameter pruned from the output can still influence an error.
    # Register it across all slots, including any subsequently certified.
    declared = {} if parameters is None else parameters
    for snapshot in (before, after):
        current = query_parameters(snapshot)
        _check_parameters(declared, current, "snapshots")
        declared.update(current)
    if len(before.plan.output) != len(after.plan.output):
        raise SchemaMismatch("root output arity differs")
    if before.plan.output != after.plan.output:
        raise SchemaMismatch("root output names or order differ")


def _check_columns(before_validated: ValidatedPlan, after_validated: ValidatedPlan) -> None:
    before_output = before_validated.output_schema
    after_output = after_validated.output_schema
    for index, (left, right) in enumerate(zip(before_output, after_output)):
        if left.type != right.type:
            raise SchemaMismatch(
                f"root output type differs at position {index}: {left.type!r} and {right.type!r}"
            )
        if left.nullable != right.nullable:
            raise SchemaMismatch(
                f"root output nullability differs at position {index}: "
                f"{left.nullable!r} and {right.nullable!r}"
            )


def _partial_filter(snapshot: Snapshot):
    """Preserve the complete evaluation context of a fallible RE2 predicate.

    There is no assumption that a stored or parameterized pattern compiles.
    Both programs must read the same rows and evaluate the same expression
    in the same order. Only column renaming and pruning above it may differ.
    """
    def partial(expr):
        return expr.kind == "opaque" and expr.fingerprint.startswith(RE2_FILTER_PREFIX)

    if not any(map(partial, snapshot_expressions(snapshot))):
        return None

    def reject():
        raise VerificationError("dynamic RE2 requires an unchanged filter directly on a complete row read")

    graph = snapshot.stage_graph
    if snapshot.plan.subplans or (graph is not None and (
            len(graph.stages) != 1 or graph.edges or graph.stages[0].source_storage != "row")):
        reject()
    nodes = snapshot.plan.node_map()
    node = nodes[snapshot.plan.root]
    output = snapshot.plan.output
    while isinstance(node, Project):
        if node.logical_window or any(
                c.expression.kind != "column" or c.error_on_null or c.require_total or c.require_at_most_one is not None
                for c in node.columns):
            reject()
        names = {c.output: c.expression.column for c in node.columns}
        output = tuple(names[name] for name in output)
        node = nodes[node.input]
    if not isinstance(node, Filter):
        reject()
    scan = nodes[node.input]
    if (not isinstance(scan, Scan) or scan.storage != "row" or scan.pushed_limit is not None
            or scan.predicate is not None or scan.can_fail or snapshot.table_map()[scan.table].derived_from):
        reject()

    pending = [node.predicate]
    while pending:
        expr = pending.pop()
        if expr.kind in {"and", "or", "not"}:
            pending.extend(expr.args)
        elif not (partial(expr) and len(expr.args) == 2 and expr.args[1].kind in {"parameter", "column"}
                  and all(_total_probe_expression(arg) for arg in expr.args)):
            reject()
    # Do not sort conjuncts or discard the configuration argument. The
    # fingerprint includes the operation and captured language version.
    return replace(scan, id="source"), node.predicate, output


def _validate_pair(before: Snapshot, after: Snapshot, row_bound: RowBound,
                   parameters: dict[str, ValueType] | None = None) -> ValidatedPair:
    """Check one pair against the already admitted domain of the query."""
    if before.semantic_mode != after.semantic_mode:
        raise VerificationError("comparison requires a common scalar mode")
    check_concat_demand(before, row_bound)
    check_concat_demand(after, row_bound)
    _check_interface(before, after, parameters)
    pair = ValidatedPlan(before), ValidatedPlan(after)
    _check_columns(*pair)
    if _partial_filter(before) != _partial_filter(after):
        raise VerificationError("dynamic RE2 filter, inputs, language version or output changed")
    return pair


def admit_pair(before: Snapshot, after: Snapshot, row_bound: RowBound,
               observation: ResultObservation | None = None) -> ValidatedPair:
    mode = observation.semantic_mode if observation else None
    snapshots = normalize_snapshots((before, after), required_mode=mode)
    validate_domain(row_bound, before.tables)
    pair = _validate_pair(*snapshots, row_bound)
    if observation is not None:
        _check_observation(*pair, observation)
    return pair


def validate_transformation(
    before: Snapshot, after: Snapshot, observation: Snapshot | ResultObservation, row_bound: RowBound,
) -> tuple[ValidatedPlan, ValidatedPlan, ValidatedPlan | ResultObservation]:
    """Admit each distinct role once. Only the original schema and order may flow from the anchor."""
    if isinstance(observation, ResultObservation):
        left, right = admit_pair(before, after, row_bound, observation)
        return left, right, observation
    if not isinstance(observation, Snapshot):
        raise VerificationError("expected a logical initial snapshot or result observation")
    if observation.stage_graph is not None:
        raise VerificationError("transformation-pair observation requires a logical initial snapshot")
    if observation is before:
        left, right = admit_pair(before, after, row_bound)
        return left, right, left
    before, after, observation = normalize_snapshots((before, after, observation))
    # A parameter may disappear in the middle and reappear afterwards.
    _check_parameters(query_parameters(observation), query_parameters(after), "transformation snapshots")
    validate_domain(row_bound, before.tables)
    left, right = _validate_pair(before, after, row_bound)
    try:
        check_concat_demand(observation, row_bound)
        _check_interface(observation, before)
        anchor = ValidatedPlan(observation)
        _check_columns(anchor, left)
    except SchemaMismatch as error:
        # Distinguish an earlier change of interface from a defect in this adjacent pair.
        raise ObservationSchemaMismatch(f"observation snapshot is incompatible with pair output: {error}") from error
    # Equal but distinct typed anchors still need independent validation.
    return left, right, left if observation == before else anchor


def observation_ordered(anchor: ValidatedPlan | ResultObservation) -> bool:
    """Read the order of an admitted result interface or its original plan."""
    if isinstance(anchor, ResultObservation):
        return anchor.ordered
    return analyze_validated(anchor).logical_result_ordered()


def _check_observation(before_validated: ValidatedPlan, after_validated: ValidatedPlan,
                       result_observation: ResultObservation) -> None:
    before, after = before_validated.snapshot, after_validated.snapshot
    if before.tables != result_observation.tables:
        raise VerificationError("observation and transformation pair have different ordered table schemas")
    if tuple((c.name, c.value_type) for c in before_validated.output_schema) != tuple(
            (c.name, c.value_type) for c in result_observation.output):
        raise ObservationSchemaMismatch("observation snapshot is incompatible with pair output names or types")
    for side in (before, after):
        _check_parameters(result_observation.parameters, query_parameters(side), "transformation snapshots")


def check_boundary_roles(before: Snapshot, after: Snapshot) -> None:
    if before.stage_graph is not None:
        raise VerificationError(
            "initial snapshot must be captured before stage assignment with stage_graph:null"
        )
    if after.stage_graph is None:
        raise VerificationError(
            "final snapshot must be captured after stage assignment with a non-null stage_graph"
        )


def check_catalogs(before: Snapshot, after: Snapshot) -> None:
    if before.tables != after.tables:
        raise VerificationError(
            "before and after snapshots do not have the same ordered table schema"
        )


def union_catalog(pairs: tuple[SnapshotPair, ...]) -> tuple[Table, ...]:
    """Merge partial reads of one input. All non-column metadata must agree."""
    tables: dict[str, Table] = {}
    columns: dict[str, dict[str, Column]] = {}
    for before, _ in pairs:
        for table in before.tables:
            previous = tables.get(table.name)
            if previous is not None and replace(table, columns=previous.columns) != previous:
                raise VerificationError(f"bundle table {table.name!r} has conflicting unique keys or storage metadata")
            tables[table.name] = table
            merged = columns.setdefault(table.name, {})
            for column in table.columns:
                if column.name in merged and merged[column.name] != column:
                    raise VerificationError(f"bundle column {table.name!r}.{column.name!r} has conflicting metadata")
                merged[column.name] = column
    return tuple(
        replace(table, columns=tuple(columns[name].values()))
        for name, table in tables.items()
    )


@dataclass(frozen=True, slots=True)
class ValidatedBundle:
    """All slots read one catalog. Node IDs still refer to their own plan."""

    tables: tuple[Table, ...]
    roots: tuple[ValidatedPair, ...]

    @property
    def snapshots(self) -> tuple[Snapshot, ...]:
        return tuple(plan.snapshot for pair in self.roots for plan in pair)


def admit_bundle(pairs: tuple[SnapshotPair, ...], row_bound: RowBound) -> ValidatedBundle:
    """Check the joint domain, parameter namespace and every result interface."""
    pairs = tuple(pairs)
    if not pairs:
        raise VerificationError("a result bundle must contain at least one result")
    for pair in pairs:
        if (not isinstance(pair, (tuple, list)) or len(pair) != 2
                or not all(isinstance(item, Snapshot) for item in pair)):
            raise VerificationError("each result requires exactly one initial and one final snapshot")
    snapshots = normalize_snapshots(tuple(snapshot for pair in pairs for snapshot in pair))
    pairs = tuple(zip(snapshots[::2], snapshots[1::2], strict=True))
    for before, after in pairs:
        check_boundary_roles(before, after)
    tables = union_catalog(pairs)
    validate_domain(row_bound, tables)
    parameters: dict[str, ValueType] = {}
    roots = tuple(_validate_pair(before, after, row_bound, parameters) for before, after in pairs)
    # A shared failure could mask a difference in a different result.
    # Do not drop a partial slot when checking a buffered tuple.
    if len(roots) > 1 and any(_partial_filter(left.snapshot) is not None for left, _ in roots):
        raise VerificationError("dynamic RE2 currently requires a single buffered result")
    return ValidatedBundle(tables, roots)
