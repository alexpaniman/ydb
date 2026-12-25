"""Construct and solve one bounded counterexample obligation."""

from __future__ import annotations

from dataclasses import replace
from typing import Callable, TypeAlias

from . import logical_scalar, smt
from .bounds import RowBound, at_most_rows, default_rows, table_rows
from .errors import ObservationSchemaMismatch, SchemaMismatch, SolverError, VerificationError
from .analysis import AnalysisError, ValidatedPlan, analyze_validated
from .ir import (
    Aggregate,
    BINARY64_ORDER_COMPARISON,
    BINARY64_SEMANTIC_MODE,
    Filter,
    INTEGRAL_DOUBLE_AVERAGE_STATE,
    INTEGRAL_AVG_RANK_COMPARISON,
    Join,
    Limit,
    NativeContextBoundary,
    NativeWindowProgram,
    Project,
    ResultObservation,
    Scan,
    Snapshot,
    Sort,
    SortOrder,
    checked_concat_corridor,
    plan_node_inputs,
    query_parameters,
)
from .methods import Method
from .problem import (
    Problem, Result, assemble_problem, certified_problem, discharged_problem, discharged_mismatch,
    outcome_equality_metadata,
)
from .row_lifting import bag_shape, single_row_shape
from .relation import (
    Database,
    Evaluator,
    FamilyComparison,
    MismatchBranch,
    NodeObserver,
    Relation,
    RelationError,
    RelationFamily,
    compare_families,
    _endpoint_bag_mismatch,
    family_mismatch,
    successful_family_reachable,
)
from .scalar import Encoder as ScalarEncoder, IntegralAverageCertificate
from .stages import (
    EdgeObserver,
    Evaluator as StageEvaluator,
    Router,
    StageError,
)
from .types import family
from .smt_process import SolverQuery
from .solver import query_diagnostic_obligations, query_solver, solve
from .witness import decode_model_inputs, decode_parameters, decode_string_atom, decode_witness, term_value


class WindowBoundError(VerificationError):
    """Keep the original validated pair when a window reduction exceeds its bound."""

    def __init__(self, reason, before, after):
        super().__init__(reason)
        self.before = before
        self.after = after


BoundaryObserver: TypeAlias = Callable[[str, RelationFamily], None]
ComparisonObserver: TypeAlias = Callable[[FamilyComparison], None]


def build_problem(
    before: Snapshot,
    after: Snapshot,
    row_bound: RowBound,
    timeout_ms: int | None = None,
    *,
    before_node_observer: NodeObserver | None = None,
    after_node_observer: NodeObserver | None = None,
    after_edge_observer: EdgeObserver | None = None,
    boundary_observer: BoundaryObserver | None = None,
    comparison_observer: ComparisonObserver | None = None,
    use_physical_congruence: bool = False,
    explicit_rows: bool = False,
    structural_only: bool = False,
) -> Problem | None:
    """Return None on a structural miss only if the caller deferred the row encoding."""
    _check_boundary_roles(before, after)
    return _build_problem(
        before,
        after,
        row_bound,
        timeout_ms,
        before_node_observer,
        after_node_observer,
        after_edge_observer,
        boundary_observer,
        comparison_observer,
        allow_physical_congruence=use_physical_congruence and not explicit_rows,
        allow_terminal_order_certificate=not explicit_rows,
        allow_endpoint_bag_probe=not explicit_rows,
        structural_only=structural_only,
    )


def build_logical_kernel_problem_for_tests(
    before: Snapshot,
    after: Snapshot,
    row_bound: RowBound,
    timeout_ms: int | None = None,
) -> Problem:
    """Bypass boundary roles only for direct tests of the logical kernel."""
    if before.stage_graph is not None or after.stage_graph is not None:
        raise VerificationError(
            "logical-kernel test comparisons require stage_graph:null on both snapshots"
        )
    return _build_problem(
        before,
        after,
        row_bound,
        timeout_ms,
        None,
        None,
        None,
        None,
        None,
    )


def build_transformation_prefix_problem(
    before: Snapshot,
    after: Snapshot,
    row_bound: RowBound,
    timeout_ms: int | None = None,
    *,
    boundary_observer: BoundaryObserver | None = None,
) -> Problem:
    """Build the explicitly diagnostic initial-to-transformation-prefix obligation."""

    if before.stage_graph is not None:
        raise VerificationError(
            "transformation-prefix comparison requires a logical initial snapshot"
        )
    return _build_problem(
        before,
        after,
        row_bound,
        timeout_ms,
        None,
        None,
        None,
        boundary_observer,
        None,
    )


def native_context_requirement(boundary: NativeContextBoundary, row_bound: RowBound) -> str | None:
    """Check the adapter's remaining obligations afresh for this row domain."""
    from .group_cardinality import scan_group_bound
    from .logical_congruence import input_cardinality_bound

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


def _validate_transformation(before, after, observation_snapshot, row_bound):
    same_anchor = observation_snapshot is before
    before, after, observation_snapshot = _problem_snapshots((before, after, observation_snapshot))
    # An input can disappear at the middle boundary and reappear later. Compare
    # the anchor declaration with the after side without importing anchor axioms.
    anchor_parameters = query_parameters(observation_snapshot)
    for name, declaration in query_parameters(after).items():
        if name in anchor_parameters and anchor_parameters[name] != declaration:
            raise VerificationError(
                f"query parameter {name!r} has inconsistent declared types across transformation snapshots"
            )
    left, right = _validate_pair(before, after, row_bound)
    if same_anchor:
        return left, right, left
    try:
        observation_validated, _ = _validate_pair(observation_snapshot, before, row_bound)
    except SchemaMismatch as error:
        # An earlier boundary may already have drifted from the query schema;
        # that is not a new schema defect in this adjacent transformation.
        raise ObservationSchemaMismatch(f"observation snapshot is incompatible with pair output: {error}") from error
    return left, right, observation_validated


def build_transformation_pair_problem(
    before: Snapshot | NativeWindowProgram,
    after: Snapshot | NativeWindowProgram,
    row_bound: RowBound,
    timeout_ms: int | None = None,
    *,
    observation_snapshot: Snapshot | ResultObservation,
    boundary_observer: BoundaryObserver | None = None,
    native_context_prover: Callable[[], str | None] | None = None,
    required_native_context: str | None = None,
    native_boundaries: tuple[NativeContextBoundary, ...] = (),
    structural_only: bool = False,
    explicit_rows: bool = False,
) -> Problem | None:
    """Compare two boundaries under the original logical query's observation.

    Incidental intermediate ordering must not redefine query equivalence. Derive
    bag/sequence semantics from the validated logical result operators. No
    anchor-only axioms, errors or exclusions constrain the pair obligation.
    Physical row selection is retained, with independent execution choices and
    shared routing contracts. Normal Initial/Final admission is unchanged.
    With structural_only, return None before allocating the symbolic database
    if the caller needs to perform a separate check before row evaluation.
    With explicit_rows, keep the same observation and admission checks and
    evaluate both original plans without plan-level proof shortcuts.
    """
    if isinstance(before, NativeWindowProgram) or isinstance(after, NativeWindowProgram):
        default_rows(row_bound)
        if explicit_rows or boundary_observer is not None:
            raise VerificationError("native window congruence cannot evaluate explicit rows")
        if required_native_context is not None:
            raise VerificationError("window congruence cannot discharge other native obligations")
        from . import window_proof
        try:
            method = window_proof.proof_method(before, after, observation_snapshot, row_bound)
        except window_proof.ReductionLimit as error:
            raise WindowBoundError(str(error), before, after) from error
        except ValueError as error:
            raise VerificationError(str(error)) from error
        # Replay proves equality on the requested domain. There is no
        # row interpreter or decoded witness for this IR.
        problem = discharged_problem(smt.Script(timeout_ms), {}, method, before.observation.semantic_mode, row_bound)
        return replace(problem, observation_kind="sequence")
    if explicit_rows:
        if structural_only:
            raise VerificationError("a structural-only check cannot evaluate explicit rows")
        # A context-only boundary cannot be interpreted as a complete plan.
        native_context_prover = None
    if required_native_context is not None and (boundary_observer is not None or native_context_prover is None):
        raise VerificationError(f"native boundary requires a contextual proof: {required_native_context}")

    def compare(left, right, order, result_observation=None):
        return _build_problem(
            left, right, row_bound, timeout_ms, None, None, None, boundary_observer, None,
            separate_stage_choices=True, observed_order=order, result_observation=result_observation,
            native_context_prover=native_context_prover, required_native_context=required_native_context,
            native_boundaries=native_boundaries,
            allow_logical_proofs=not explicit_rows, allow_endpoint_bag_probe=not explicit_rows,
            structural_only=structural_only,
        )

    if isinstance(observation_snapshot, ResultObservation):
        return compare(before, after, observation_snapshot.ordered, observation_snapshot)
    if observation_snapshot.stage_graph is not None:
        raise VerificationError("transformation-pair observation requires a logical initial snapshot")
    if observation_snapshot is before or observation_snapshot == before:
        # The normal pair evaluation already constructs this complete boundary.
        # Reuse its observation kind without sharing choices between the two runs.
        return compare(before, after, False if before.unordered_result else None)
    left, right, observation_validated = _validate_transformation(before, after, observation_snapshot, row_bound)
    before, after = left.snapshot, right.snapshot
    observed_order = False
    # Keep the native proof of both observations ahead of any new
    # singleton reduction for pure calls, DISTINCT or LIMIT.
    if bag_shape(observation_snapshot, plain_only=True) is None:
        if boundary_observer is None and native_context_prover is not None:
            # Contextual equality preserves both observations. Compatibility
            # with the original output was validated above; materializing the
            # anchor just to choose one of the two would add no obligation.
            problem = _native_context_problem(before, after, row_bound, timeout_ms, native_context_prover,
                                              "bag_and_sequence", native_boundaries)
            if problem is not None:
                return problem
            if required_native_context is not None:
                if structural_only:
                    return None
                raise VerificationError(f"native contexts differ: {required_native_context}")
            native_context_prover = None
        try:
            observed_order = analyze_validated(observation_validated).logical_result_ordered()
        except AnalysisError as error:
            raise VerificationError(str(error)) from error
    return compare(before, after, observed_order)


INTEGRAL_AVG_EXCLUSION = "integral AVG may round differently when partial sums are regrouped"


def _inexact_integral_average(
    relation: Relation,
    output: str,
) -> smt.Term:
    predicates: list[smt.Term] = []
    for row in relation.rows:
        value = row.values.get(output)
        if (
            value is None
            or not isinstance(
                value.average_metadata,
                IntegralAverageCertificate,
            )
        ):
            raise RelationError(
                f"integral AVG output {output!r} lost its exactness certificate"
            )
        predicates.append(
            smt.and_(
                row.present,
                smt.not_(value.is_null),
                smt.not_(value.average_metadata.exact_proper_sums),
                smt.not_(
                    smt.lt(
                        value.average_metadata.count,
                        smt.int_value(3),
                    )
                ),
            )
        )
    return smt.or_(*predicates)


def _integral_average_observer(
    snapshot: Snapshot,
    side: str,
    script: smt.Script,
    soundness_exclusions: list[MismatchBranch],
    external: NodeObserver | None,
) -> NodeObserver | None:
    outputs_by_node = {}
    for node in snapshot.plan.nodes:
        if isinstance(node, Aggregate) and node.phase != "intermediate":
            outputs = tuple(t.output for t in node.aggregates
                            if t.state is not None and t.state.kind == INTEGRAL_DOUBLE_AVERAGE_STATE.kind)
        elif isinstance(node, Project) and node.logical_window:
            # A complete frame produces its own certificate for each row.
            # Observe it before the Project's consumers can discard that row.
            outputs = tuple(c.output for c in node.columns
                            if c.expression.kind in {"window_avg", "window_frame_avg"}
                            and c.expression.result_type == "Double")
        else:
            continue
        if outputs:
            outputs_by_node[node.id] = outputs
    if external is None and not outputs_by_node:
        return None

    def observe(
        scope: str,
        node_id: str,
        family: RelationFamily,
    ) -> None:
        if external is not None:
            external(scope, node_id, family)
        names = outputs_by_node.get(node_id, ())
        if names:
            outputs = ":".join(names)
            # One source outcome is shared by every trait. Existential
            # reachability distributes over their disjunction, so audit its
            # full choice/state DAG once, not once per AVG output.
            predicate = successful_family_reachable(
                family,
                script,
                (
                    f"{side}:integral_avg_exactness:"
                    f"{scope}:{node_id}:{outputs}"
                ),
                lambda relation: smt.or_(*(
                    _inexact_integral_average(relation, name)
                    for name in names
                )),
            )
            soundness_exclusions.append(
                MismatchBranch(
                    (
                        f"{side}:integral_avg_count_gt_2:"
                        f"{scope}:{node_id}:{outputs}"
                    ),
                    predicate,
                    INTEGRAL_AVG_EXCLUSION,
                )
            )

    return observe


def _required_totality_observer(
    snapshot: Snapshot,
    side: str,
    script: smt.Script,
    exclusions: list[MismatchBranch],
    *,
    choice_scope: str | None = None,
) -> NodeObserver | None:
    """Rule out each guarded failure on actual routed Project inputs.

    This does not constrain the database or assume the projection is total.
    The solver must discharge every such obligation before comparing results.
    """
    checked = {
        node.id: tuple(column for column in node.columns
                       if column.require_total or column.require_at_most_one is not None)
        for node in snapshot.plan.nodes
        if isinstance(node, Project) and any(
            column.require_total or column.require_at_most_one is not None for column in node.columns)
    }
    if not checked:
        return None
    boundary = side if choice_scope is None else choice_scope

    def observe(scope: str, node_id: str, source: RelationFamily) -> None:
        columns = checked[node_id]
        unwraps = tuple(column for column in columns if column.require_total)
        if unwraps:
            name = f"{boundary}:string_unwrap_non_total:{scope}:{node_id}"
            predicate = successful_family_reachable(
                source, script, name,
                lambda relation: smt.or_(*(
                    smt.and_(row.present, row.values[column.expression.column].is_null)
                    for row in relation.rows for column in unwraps
                )),
            )
            exclusions.append(MismatchBranch(name, predicate, "a required unwrap may receive NULL"))
        guards = tuple(sorted({column.require_at_most_one for column in columns
                               if column.require_at_most_one is not None}))
        if guards:
            name = f"{boundary}:scalar_cardinality_non_total:{scope}:{node_id}"
            predicate = successful_family_reachable(
                source, script, name,
                lambda relation: smt.or_(*(
                    smt.and_(row.present, smt.or_(row.values[guard].is_null,
                                                  smt.lt(smt.ONE, row.values[guard].value)))
                    for row in relation.rows for guard in guards
                )),
            )
            # A nested invocation can be disabled by an outer row guard.
            # Only an unconditionally observed logical producer can bound
            # an independent scalar call elsewhere in the plan.
            root = snapshot.stage_graph is None and scope == f"{boundary}:logical"
            exclusions.append(MismatchBranch(name, predicate, "a scalar subquery cardinality guard may fail", side,
                                             logical_guard_node=node_id if root else None))

    return observe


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


def _check_checked_concat_eager_bound(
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


def _problem_snapshots(snapshots: tuple[Snapshot, ...], *, required_mode: str | None = None) -> tuple[Snapshot, ...]:
    """One scalar interpretation for both sides and every buffered result.

    Passive snapshots retain their original wire contract. If any root requires
    binary64, interpret every Double as bits and promote legacy AVG order tags;
    otherwise leave even the snapshot objects unchanged.
    """
    if required_mode != BINARY64_SEMANTIC_MODE and not any(snapshot.semantic_mode == BINARY64_SEMANTIC_MODE for snapshot in snapshots):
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


def _validate_pair(
    before: Snapshot,
    after: Snapshot,
    row_bound: RowBound,
) -> tuple[ValidatedPlan, ValidatedPlan]:
    default_rows(row_bound)
    _check_checked_concat_eager_bound(before, row_bound)
    _check_checked_concat_eager_bound(after, row_bound)
    _check_catalogs(before, after)
    left_parameters = query_parameters(before)
    for name, declaration in query_parameters(after).items():
        if name in left_parameters and left_parameters[name] != declaration:
            raise VerificationError(f"query parameter {name!r} has inconsistent declared types across snapshots")
    if len(before.plan.output) != len(after.plan.output):
        raise SchemaMismatch("root output arity differs")
    if before.plan.output != after.plan.output:
        raise SchemaMismatch("root output names or order differ")
    before_validated = ValidatedPlan(before)
    after_validated = ValidatedPlan(after)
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
    return before_validated, after_validated


def _evaluate_boundary(
    snapshot: Snapshot,
    validated: ValidatedPlan,
    database: Database,
    scalar: ScalarEncoder,
    router: Router,
    side: str,
    exclusions: list[MismatchBranch],
    node_observer: NodeObserver | None = None,
    edge_observer: EdgeObserver | None = None,
    *,
    choice_scope: str | None = None,
    model_scalar_demand: bool = False,
    complete_output: bool = True,
    page_source: Snapshot | None = None,
    global_page_source: Snapshot | None = None,
) -> RelationFamily:
    if model_scalar_demand and node_observer is None and snapshot.stage_graph is None:
        validated = logical_scalar.unordered_inputs(validated)
        snapshot = validated.snapshot
    context = analyze_validated(validated)
    scope = side if choice_scope is None else choice_scope
    observed = _integral_average_observer(snapshot, scope, scalar.script, exclusions, node_observer)
    totality = _required_totality_observer(snapshot, side, scalar.script, exclusions, choice_scope=scope)
    if snapshot.stage_graph is None:
        evaluator = Evaluator(
            snapshot, database, scalar,
            choice_scope=f"{scope}:logical",
            node_observer=observed,
            project_input_observer=totality,
            _context=context,
            result_concats=(logical_scalar.result_concats(snapshot, context.nodes)
                            if model_scalar_demand and complete_output else None),
        )
        result = evaluator.root()
        if totality is not None:
            from .global_scalar import offset_use
            page = logical_scalar.returned_page(page_source) if page_source is not None else None
            global_page = offset_use(global_page_source) if global_page_source is not None else None
            if model_scalar_demand or page is not None or global_page is not None:
                return logical_scalar.demanded_error(
                    evaluator, result, exclusions, side, complete_output=complete_output, page=page,
                    global_page=global_page)
        return result
    return StageEvaluator(
        snapshot, database, scalar, router,
        node_observer=observed,
        project_input_observer=totality,
        edge_observer=edge_observer,
        choice_scope="" if choice_scope is None else choice_scope,
        _context=context,
    ).root()


def _validate_result_observation(before_validated, after_validated, result_observation):
    before, after = before_validated.snapshot, after_validated.snapshot
    if before.tables != result_observation.tables:
        raise VerificationError("observation and transformation pair have different ordered table schemas")
    if tuple((c.name, c.value_type) for c in before_validated.output_schema) != tuple(
            (c.name, c.value_type) for c in result_observation.output):
        raise ObservationSchemaMismatch("observation snapshot is incompatible with pair output names or types")
    for side in (before, after):
        for name, declaration in query_parameters(side).items():
            if name in result_observation.parameters and result_observation.parameters[name] != declaration:
                raise VerificationError(f"query parameter {name!r} has inconsistent declared types across transformation snapshots")


def _build_problem(
    before: Snapshot,
    after: Snapshot,
    row_bound: RowBound,
    timeout_ms: int | None,
    before_node_observer: NodeObserver | None,
    after_node_observer: NodeObserver | None,
    after_edge_observer: EdgeObserver | None,
    boundary_observer: BoundaryObserver | None,
    comparison_observer: ComparisonObserver | None,
    *,
    separate_stage_choices: bool = False,
    observed_order: bool | None = None,
    result_observation: ResultObservation | None = None,
    allow_physical_congruence: bool = False,
    allow_terminal_order_certificate: bool = False,
    allow_logical_proofs: bool = False,
    allow_endpoint_bag_probe: bool = False,
    native_context_prover: Callable[[], str | None] | None = None,
    required_native_context: str | None = None,
    native_boundaries: tuple[NativeContextBoundary, ...] = (),
    structural_only: bool = False,
) -> Problem | None:
    before, after = _problem_snapshots((before, after), required_mode=result_observation.semantic_mode if result_observation else None)
    before_validated, after_validated = _validate_pair(before, after, row_bound)
    if result_observation is not None:
        _validate_result_observation(before_validated, after_validated, result_observation)
    if required_native_context is not None:
        # Only the native proof interprets the retained implementation choices.
        # The typed interfaces above establish compatibility with the anchor.
        observation = "bag_and_sequence" if observed_order is None else ("sequence" if observed_order else "bag")
        problem = _native_context_problem(before, after, row_bound, timeout_ms, native_context_prover,
                                          observation, native_boundaries)
        if problem is None and not structural_only:
            raise VerificationError(f"native contexts differ: {required_native_context}")
        return problem
    method = None
    originals = before, after
    if not separate_stage_choices and before.unordered_result:
        observed_order = False
    original_observed_order = observed_order
    no_observers = all(observer is None for observer in (
        before_node_observer, after_node_observer, after_edge_observer, boundary_observer, comparison_observer,
    ))
    logical = None
    if allow_logical_proofs and separate_stage_choices and no_observers:
        from .logical_proofs import LogicalComparison
        logical = LogicalComparison((before_validated, after_validated), row_bound, observed_order)
        before_validated, after_validated = logical.inputs
        before, after = before_validated.snapshot, after_validated.snapshot
        observed_order = logical.input_order
    terminals = logical.terminals if logical else None
    certificate = None
    if allow_terminal_order_certificate and observed_order is None and no_observers:
        from .terminal_order import certify
        certificate = certify(before_validated, after_validated)
        if certificate is not None:
            before_validated, after_validated = certificate.before, certificate.after
            before, after = before_validated.snapshot, after_validated.snapshot
            observed_order = False
    try:
        script = smt.Script(timeout_ms)
        text_size_exclusions = {}
        scalar = ScalarEncoder(script, semantic_mode=before.semantic_mode, text_size_exclusions=text_size_exclusions)
        scalar.register_parameters(query_parameters(before))
        scalar.register_parameters(query_parameters(after))
        if allow_physical_congruence and no_observers:
            from .physical_congruence import proves_endpoint
            if proves_endpoint(before_validated, after_validated, row_bound):
                return certified_problem(before, row_bound, script, scalar, Method.PHYSICAL)
        if logical is not None and (proof := logical.prove_algebra()) is not None:
            problem = certified_problem(before, row_bound, script, scalar, proof.method)
            return replace(problem, observation_kind=proof.observation)
        if native_context_prover is not None and boundary_observer is None:
            observation = ("bag" if original_observed_order is False else
                           "sequence" if original_observed_order is True or terminals is not None else "bag_and_sequence")
            problem = _native_context_problem(*originals, row_bound, timeout_ms, native_context_prover, observation)
            if problem is not None:
                return problem
        if logical is not None and (proof := logical.prove_layout()) is not None:
            problem = certified_problem(originals[0], row_bound, script, scalar, proof.method)
            return replace(problem, observation_kind=proof.observation)
        if structural_only:
            return None
        database_bound = row_bound
        folded = None
        guard_reduction = None
        solver_row_bound = None
        maximum = default_rows(row_bound)
        if maximum > 1:
            if logical is not None:
                # Check the original roots. Terminal stripping alone can
                # hide a changed comparator, offset or top count.
                shape = single_row_shape(originals[0], allow_bag=terminals is None and observed_order is not True)
                if shape is not None and shape == single_row_shape(originals[1]):
                    method = shape.method
            elif allow_physical_congruence and no_observers and certificate is None and observed_order is not True:
                from .physical_congruence import single_row_endpoint
                reduction = single_row_endpoint(before_validated, after_validated, row_bound)
                if reduction is not None:
                    method, folded = reduction
            if method is not None:
                # The input restrictions hold on every singleton subset,
                # and the common suffix is the identity on a singleton.
                solver_row_bound = 1
            elif logical is not None and maximum > 2:
                reduction = logical.guard_reduction()
                if reduction is not None and reduction.rows < maximum:
                    guard_reduction, solver_row_bound = reduction, reduction.rows
        if solver_row_bound is not None:
            database_bound = at_most_rows(row_bound, solver_row_bound)
        database = Database(before, database_bound, script, logical_key_compaction=(
            separate_stage_choices and before.stage_graph is None and after.stage_graph is None))
        router = Router(script)
        soundness_exclusions: list[MismatchBranch] = []
        model_demand = separate_stage_choices and before.stage_graph is None and after.stage_graph is None
        # Deleting a safe probe can force a failure onto the page. Only
        # a reduction that preserves its prefix may check the slice.
        def page_source(side, original):
            if model_demand and (solver_row_bound is None or (
                    guard_reduction and any(s == side for s, _ in guard_reduction.pages))):
                return original
            return None

        before_page = page_source("before", originals[0])
        after_page = page_source("after", originals[1])
        # A positive TopSort still reads every filter input. Its output can
        # omit a failing projected scalar, even after stripping the terminal.
        complete_output = terminals is None or all(not t.start and t.limit is None for t in terminals)
        # A global lookup has one shared error. Deleting probe rows cannot
        # make an empty page nonempty, even in a reduced guard check.
        check_global_page = model_demand and not complete_output
        if model_demand and not complete_output:
            # Stripping a zero Take can expose a comparison that never has
            # to execute. Only a blocking sort with positive caps is safe.
            # A Skip above a full sort preserves demand for its input
            # filter, even if it leaves no projected result to consume.
            model_demand = all(logical_scalar.preserves_filter_demand(s) for s in originals)
        before_family = _evaluate_boundary(
            before, before_validated, database, scalar, router, "before",
            soundness_exclusions, before_node_observer,
            choice_scope="before" if separate_stage_choices else None,
            model_scalar_demand=model_demand,
            complete_output=complete_output,
            page_source=before_page,
            global_page_source=originals[0] if check_global_page else None,
        )
        if separate_stage_choices and observed_order is None:
            observed_order = before_family.sequence
        after_family = _evaluate_boundary(
            after, after_validated, database, scalar, router, "after",
            soundness_exclusions, after_node_observer, after_edge_observer,
            choice_scope="after" if separate_stage_choices else None,
            model_scalar_demand=model_demand,
            complete_output=complete_output,
            page_source=after_page,
            global_page_source=originals[1] if check_global_page else None,
        )
        if boundary_observer is not None:
            boundary_observer("before", before_family)
            boundary_observer("after", after_family)
        if comparison_observer is not None:
            comparison = compare_families(before_family, after_family, scalar, observed_order=observed_order)
            comparison_observer(comparison)
            mismatch = comparison.mismatch
        else:
            mismatch = None
            if logical is not None and method is None and observed_order is not None:
                if guard_reduction is not None:
                    # Never compare general results on a reduced database.
                    if observed_order or text_size_exclusions or not guard_reduction.covers(soundness_exclusions):
                        raise VerificationError("reduced scalar guard obligations differ from the proved sites")
                    method = Method.GUARDED
                else:
                    method = logical.in_domain_method(
                        (before_family, after_family), soundness_exclusions, observed_order,
                    )
                if method is not None:
                    # Discharge only the semantic disjunct. All domain
                    # exclusions still go to the solver in assemble_problem.
                    mismatch = discharged_mismatch(method)
            if terminals is not None and mismatch is None and terminals[0].order != terminals[1].order:
                from .terminal_order import complete_order_mismatch
                mismatch = complete_order_mismatch(terminals, (before_family, after_family), scalar)
            if terminals is not None and mismatch is None:
                from .terminal_order import observed_slices
                sliced = observed_slices(terminals, (before_family, after_family))
                if sliced is None:
                    return _build_problem(*originals, row_bound, timeout_ms, None, None, None, None, None,
                                          separate_stage_choices=True, allow_endpoint_bag_probe=True,
                                          observed_order=original_observed_order)
                before_family, after_family = sliced
            if (mismatch is None and allow_endpoint_bag_probe and certificate is None
                    and (observed_order is None or (separate_stage_choices and observed_order is False))
                    and no_observers):
                mismatch = _endpoint_bag_mismatch(before_family, after_family, scalar)
            if mismatch is None:
                mismatch = family_mismatch(before_family, after_family, scalar, observed_order=observed_order)
    except (AnalysisError, RelationError, StageError, smt.SmtError) as error:
        raise VerificationError(str(error)) from error
    # Keep the ordinary endpoint verdict protocol. observation_kind is reserved
    # for transformation diagnostics; the original Initial still declares the
    # query's sequence observation, justified here by the private certificate.
    if text_size_exclusions:
        soundness_exclusions.append(MismatchBranch("text_result_size", smt.or_(*text_size_exclusions),
                                                   "a text result may exceed the size limit"))
    problem = assemble_problem(
        script, database.witness, mismatch, soundness_exclusions, scalar.semantic_mode,
        row_bound=row_bound, method=method, solver_row_bound=solver_row_bound,
        binary64_primitives=scalar.binary64.primitives if scalar.binary64 is not None else (),
        abstract_integral_average=scalar.uses_abstract_integral_average,
        abstract_udf=scalar.uses_abstract_udf or database.has_abstract_inputs,
        text_functions=scalar.text_functions,
        parameters=scalar.parameters, list_parameters=scalar.list_parameters,
    )
    if separate_stage_choices:
        sequence = observed_order or (terminals is not None and original_observed_order is not False)
        return replace(problem, observation_kind="sequence" if sequence else "bag",
                       compared_terminal_inputs=terminals is not None)
    if folded is not None:
        from .row_lifting import function_condition
        return replace(problem, equivalence_condition=function_condition(before, folded))
    return problem


def _same_native_shape(before, after):
    if len(before.plan.nodes) != len(after.plan.nodes) or before.plan.root != after.plan.root:
        return False
    right = after.plan.node_map()
    for node in before.plan.nodes:
        other = right.get(node.id)
        if type(node) is not type(other) or plan_node_inputs(node) != plan_node_inputs(other):
            return False
    return True


def _native_context_problem(before, after, row_bound, timeout_ms, prover, observation, boundaries=()):
    # Native callbacks cannot select an unrelated checker by its report code.
    allowed = (Method.ARCHIVE_IDENTITY, Method.NATIVE_EXPRESSION)
    code = prover() if _same_native_shape(before, after) else None
    method = next((rule for rule in allowed if rule.code == code), None)
    if method is None:
        from . import grouped_join
        if not boundaries or not grouped_join.matches(before, after, boundaries, row_bound):
            return None
        method = Method.GROUPED_JOIN
    script = smt.Script(timeout_ms)
    scalar = ScalarEncoder(script, semantic_mode=before.semantic_mode)
    scalar.register_parameters(query_parameters(before))
    scalar.register_parameters(query_parameters(after))
    problem = certified_problem(before, row_bound, script, scalar, method)
    return replace(problem, observation_kind=observation)


def _check_boundary_roles(before: Snapshot, after: Snapshot) -> None:
    if before.stage_graph is not None:
        raise VerificationError(
            "initial snapshot must be captured before stage assignment with stage_graph:null"
        )
    if after.stage_graph is None:
        raise VerificationError(
            "final snapshot must be captured after stage assignment with a non-null stage_graph"
        )


def _check_catalogs(before: Snapshot, after: Snapshot) -> None:
    if before.tables != after.tables:
        raise VerificationError(
            "before and after snapshots do not have the same ordered table schema"
        )
