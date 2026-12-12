"""Construct and solve one bounded counterexample obligation."""

from __future__ import annotations

import math
import subprocess
import time
from dataclasses import dataclass, field, replace
from functools import cached_property
from pathlib import Path
from typing import Any, Callable, Iterable, Iterator, Mapping, TypeAlias

from . import smt
from .bounds import RowBound, bound_json, table_rows
from .analysis import AnalysisError, ValidatedPlan, analyze_validated
from .ir import (
    Aggregate,
    BINARY64_ORDER_COMPARISON,
    BINARY64_SEMANTIC_MODE,
    Expr,
    Filter,
    INTEGRAL_DOUBLE_AVERAGE_STATE,
    INTEGRAL_AVG_RANK_COMPARISON,
    Join,
    LateralApply,
    Limit,
    Project,
    Projection,
    ResultObservation,
    Scan,
    Snapshot,
    Sort,
    SortOrder,
    _total_probe_expression,
    checked_concat_corridor,
    plan_node_inputs,
    query_parameters,
)
from .relation import (
    Database,
    Evaluator,
    FamilyComparison,
    FamilyMismatch,
    MismatchBranch,
    NodeObserver,
    Relation,
    RelationError,
    RelationFamily,
    WitnessRow,
    compare_families,
    _endpoint_bag_mismatch,
    family_mismatch,
    successful_family_reachable,
)
from .scalar import Encoder as ScalarEncoder, IntegralAverageCertificate, Value
from .stages import (
    TASKS,
    EdgeObserver,
    Evaluator as StageEvaluator,
    Router,
    StageError,
)
from .types import family
from .list_parameters import ListParameter, ListWitnessError, prepare_witnesses, decode_lists


class VerificationError(ValueError):
    pass


class SchemaMismatch(VerificationError):
    """The two plans have observably different root result schemas."""


class SolverError(RuntimeError):
    pass


class _ProcessDeadlineExceeded(RuntimeError):
    pass


BoundaryObserver: TypeAlias = Callable[[str, RelationFamily], None]
ComparisonObserver: TypeAlias = Callable[[FamilyComparison], None]
RequestedValues: TypeAlias = Iterable[smt.Term] | Callable[[int | None], Iterable[smt.Term]]


class _ProvenInputs(Mapping[str, tuple[WitnessRow, ...]]):
    """Keep inputs accessible to diagnostics after a proof discharges the mismatch."""

    def __init__(self, snapshot: Snapshot, row_bound: RowBound, script: smt.Script):
        self.snapshot = snapshot
        self.row_bound = row_bound
        self.script = script

    @cached_property
    def rows(self) -> Mapping[str, tuple[WitnessRow, ...]]:
        # No table slots are needed for UNSAT. Materializing slots on demand
        # still goes through Database's ordinary allocation and resource checks.
        try:
            return Database(self.snapshot, self.row_bound, self.script).witness
        except RelationError as error:
            raise VerificationError(str(error)) from error

    def __getitem__(self, table: str) -> tuple[WitnessRow, ...]:
        return self.rows[table]

    def __iter__(self) -> Iterator[str]:
        return (t.name for t in self.snapshot.tables if t.derived_from is None)

    def __len__(self) -> int:
        return sum(t.derived_from is None for t in self.snapshot.tables)


@dataclass(frozen=True, slots=True)
class Problem:
    script: smt.Script
    witness: Mapping[str, tuple[WitnessRow, ...]]
    # Semantic obligation: one canonical mismatch and its exact decomposition.
    mismatch_branches: tuple[MismatchBranch, ...] | None = None
    semantic_mismatch: MismatchBranch | None = None
    # Model-domain obligation: rule out every exclusion before semantics.
    soundness_exclusion: MismatchBranch | None = None
    soundness_exclusions: tuple[MismatchBranch, ...] = ()
    # Optional exact stable portfolio that replaces the canonical-first probe.
    preferred_branches: tuple[MismatchBranch, ...] | None = None
    semantic_mode: str | None = None
    abstract_integral_average: bool = False
    abstract_udf: bool = False
    abstract_text: bool = False
    observation_kind: str | None = None
    proof_method: str | None = None
    parameters: Mapping[str, Value] = field(default_factory=dict)
    list_parameters: Mapping[str, ListParameter] = field(default_factory=dict)
    sufficient_proof: tuple[MismatchBranch, ...] = ()

    def witness_values(self, timeout_ms: int | None = None) -> tuple[smt.Term, ...]:
        values: list[smt.Term] = []
        for rows in self.witness.values():
            for row in rows:
                values.append(row.present)
                for cell in row.cells.values():
                    if cell.is_null.operation == "symbol":
                        values.append(cell.is_null)
                    values.append(cell.value)
        for parameter in self.parameters.values():
            if parameter.is_null.operation == "symbol":
                values.append(parameter.is_null)
            values.append(parameter.value)
        values.extend(prepare_witnesses(self.script, self.list_parameters, timeout_ms=timeout_ms))
        return tuple(values)

    def formula(
        self,
        values: Iterable[smt.Term] = (),
        timeout_ms: int | None = None,
    ) -> str:
        try:
            return self.script.render(values, timeout_ms)
        except smt.SmtError as error:
            raise VerificationError(str(error)) from error

    def branch_formula(
        self,
        branch: MismatchBranch,
        values: Iterable[smt.Term] = (),
        timeout_ms: int | None = None,
    ) -> str:
        candidates = (
            ()
            if self.mismatch_branches is None
            else self.mismatch_branches
        ) + (
            ()
            if self.preferred_branches is None
            else self.preferred_branches
        ) + self.sufficient_proof + self.soundness_exclusions + (
            ()
            if self.semantic_mismatch is None
            else (self.semantic_mismatch,)
        ) + (
            ()
            if self.soundness_exclusion is None
            else (self.soundness_exclusion,)
        )
        if not any(branch is candidate for candidate in candidates):
            raise VerificationError("solver branch does not belong to this problem")
        try:
            return self.script.render_branch(
                branch.predicate,
                values,
                timeout_ms,
            )
        except smt.SmtError as error:
            raise VerificationError(str(error)) from error


@dataclass(frozen=True, slots=True)
class Result:
    status: str
    row_bound: RowBound
    task_bound: int = TASKS
    witness: Mapping[str, list[dict[str, Any]]] | None = None
    reason: str | None = None
    semantic_mode: str | None = None
    parameters: Mapping[str, Any] | None = None
    parameter_types: Mapping[str, Mapping[str, Any]] | None = None
    witness_error_side: str | None = None
    in_domain_proof_method: str | None = None

    def to_json(self) -> dict[str, Any]:
        result: dict[str, Any] = {
            "status": self.status,
            **bound_json(self.row_bound),
            "task_bound": self.task_bound,
        }
        if self.witness is not None:
            result["witness"] = self.witness
            if self.witness_error_side is not None:
                result["witness_error_side"] = self.witness_error_side
        if self.in_domain_proof_method is not None:
            result["in_domain_proof_method"] = self.in_domain_proof_method
        if self.parameters is not None:
            result["parameters"] = self.parameters
        if self.parameter_types is not None:
            result["parameter_types"] = self.parameter_types
        if self.reason is not None:
            result["reason"] = self.reason
        if self.semantic_mode is not None:
            result["semantic_mode"] = self.semantic_mode
        return result


@dataclass(frozen=True, slots=True)
class SolverQuery:
    status: str
    values: Mapping[str, bool | int | str]
    reason: str | None = None
    phase: str = "check"
    witness_error_side: str | None = None
    in_domain_proof_method: str | None = None


_PROCESS_TERMINATION_GRACE_SECONDS = 5.0
_CANONICAL_PROBE_NUMERATOR = 3
_CANONICAL_PROBE_DENOMINATOR = 4


@dataclass(frozen=True, slots=True)
class _SolverBudget:
    solver_deadline: float | None
    process_deadline: float | None

    @classmethod
    def start(cls, timeout_ms: int | None) -> _SolverBudget:
        if timeout_ms is None:
            return cls(None, None)
        if type(timeout_ms) is not int or timeout_ms <= 0:
            raise SolverError("solver timeout must be a positive integer")
        now = time.monotonic()
        solver_deadline = now + timeout_ms / 1000.0
        # Results arriving after this deadline cannot establish a proof or
        # supply a model, so do not keep the subprocess alive for extra grace.
        return cls(
            solver_deadline,
            solver_deadline,
        )

    def remaining_ms(self) -> int | None:
        if self.solver_deadline is None:
            return None
        remaining = self.solver_deadline - time.monotonic()
        return 0 if remaining <= 0 else max(1, math.ceil(remaining * 1000.0))

    def process_timeout_seconds(
        self,
        solver_timeout_ms: int | None = None,
    ) -> float | None:
        if self.process_deadline is None:
            global_timeout = None
        else:
            global_timeout = max(
                0.0,
                self.process_deadline - time.monotonic(),
            )
        if solver_timeout_ms is None:
            return global_timeout
        check_timeout = (
            solver_timeout_ms / 1000.0
            + _PROCESS_TERMINATION_GRACE_SECONDS
        )
        return (
            check_timeout
            if global_timeout is None
            else min(check_timeout, global_timeout)
        )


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
) -> Problem:
    """Build the canonical row encoding, or opt into the solver-only structural proof."""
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
        allow_physical_congruence=use_physical_congruence,
        allow_terminal_order_certificate=True,
        allow_endpoint_bag_probe=True,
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


def _row_local_table(snapshot: Snapshot) -> str | None:
    """A bag produced by independently filtering and mapping each row of one base table."""
    if snapshot.stage_graph is not None or snapshot.plan.subplans:
        return None
    nodes = snapshot.plan.node_map()
    node = nodes[snapshot.plan.root]
    while isinstance(node, (Project, Filter)):
        if isinstance(node, Project):
            if node.logical_window or any(c.error_on_null or c.require_total or c.require_at_most_one is not None
                                          or not _total_probe_expression(c.expression) for c in node.columns):
                return None
        elif not _total_probe_expression(node.predicate):
            return None
        node = nodes[node.input]
    if (isinstance(node, Scan) and node.pushed_limit is None and not snapshot.table_map()[node.table].derived_from
            and (node.predicate is None or _total_probe_expression(node.predicate))):
        return node.table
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
        raise VerificationError(f"observation snapshot is incompatible with pair output: {error}") from error
    return left, right, observation_validated


def build_transformation_pair_problem(
    before: Snapshot,
    after: Snapshot,
    row_bound: RowBound,
    timeout_ms: int | None = None,
    *,
    observation_snapshot: Snapshot | ResultObservation,
    boundary_observer: BoundaryObserver | None = None,
    native_context_prover: Callable[[], str | None] | None = None,
    required_native_context: str | None = None,
    structural_only: bool = False,
) -> Problem | None:
    """Compare two boundaries under the original logical query's observation.

    Incidental intermediate ordering must not redefine query equivalence. Derive
    bag/sequence semantics from the validated logical result operators. No
    anchor-only axioms, errors or exclusions constrain the pair obligation.
    Physical row selection is retained, with independent execution choices and
    shared routing contracts. Normal Initial/Final admission is unchanged.
    With structural_only, return None before allocating the symbolic database
    if the caller needs to perform a separate check before row evaluation.
    """
    if required_native_context is not None and (boundary_observer is not None or native_context_prover is None):
        raise VerificationError(f"native boundary requires a contextual proof: {required_native_context}")
    if isinstance(observation_snapshot, ResultObservation):
        return _build_problem(before, after, row_bound, timeout_ms, None, None, None, boundary_observer, None,
                              separate_stage_choices=True, observed_order=observation_snapshot.ordered,
                              result_observation=observation_snapshot,
                              native_context_prover=native_context_prover, required_native_context=required_native_context,
                              allow_logical_terminal=True, allow_endpoint_bag_probe=True, structural_only=structural_only)
    if observation_snapshot.stage_graph is not None:
        raise VerificationError("transformation-pair observation requires a logical initial snapshot")
    if observation_snapshot is before or observation_snapshot == before:
        # The normal pair evaluation already constructs this complete boundary.
        # Reuse its observation kind without sharing choices between the two runs.
        return _build_problem(before, after, row_bound, timeout_ms, None, None, None,
                              boundary_observer, None, separate_stage_choices=True, allow_endpoint_bag_probe=True,
                              native_context_prover=native_context_prover, required_native_context=required_native_context,
                              allow_logical_terminal=True, structural_only=structural_only,
                              observed_order=False if before.unordered_result else None)
    left, right, observation_validated = _validate_transformation(before, after, observation_snapshot, row_bound)
    before, after = left.snapshot, right.snapshot
    observed_order = False
    if _row_local_table(observation_snapshot) is None:
        if boundary_observer is None and native_context_prover is not None:
            # Contextual equality preserves both observations. Compatibility
            # with the original output was validated above; materializing the
            # anchor just to choose one of the two would add no obligation.
            problem = _native_context_problem(before, after, row_bound, timeout_ms, native_context_prover,
                                              "bag_and_sequence")
            if problem is not None:
                return problem
            if required_native_context is not None:
                raise VerificationError(f"native contexts differ: {required_native_context}")
            native_context_prover = None
        try:
            observed_order = analyze_validated(observation_validated).logical_result_ordered()
        except AnalysisError as error:
            raise VerificationError(str(error)) from error
    return _build_problem(
        before, after, row_bound, timeout_ms, None, None, None,
        boundary_observer, None, separate_stage_choices=True, observed_order=observed_order,
        native_context_prover=native_context_prover, required_native_context=required_native_context,
        allow_logical_terminal=True, allow_endpoint_bag_probe=True, structural_only=structural_only,
    )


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
                smt.not_(value.average_metadata.exact_sum),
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
    traits_by_node = {
        node.id: tuple(
            trait
            for trait in node.aggregates
            if (
                trait.state is not None
                and trait.state.kind == INTEGRAL_DOUBLE_AVERAGE_STATE.kind
            )
        )
        for node in snapshot.plan.nodes
        if isinstance(node, Aggregate) and node.phase != "intermediate"
    }
    traits_by_node = {
        node_id: traits
        for node_id, traits in traits_by_node.items()
        if traits
    }
    if external is None and not traits_by_node:
        return None

    def observe(
        scope: str,
        node_id: str,
        family: RelationFamily,
    ) -> None:
        if external is not None:
            external(scope, node_id, family)
        traits = traits_by_node.get(node_id, ())
        if traits:
            outputs = ":".join(trait.output for trait in traits)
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
                    _inexact_integral_average(relation, trait.output)
                    for trait in traits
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
    if isinstance(row_bound, int) and row_bound < 0:
        raise VerificationError("row bound must not be negative")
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


def _unordered_lookup_inputs(validated):
    """COUNT/MIN observes a bag even for a sorted correlated lookup."""
    snapshot = validated.snapshot
    nodes = snapshot.plan.node_map()
    uses = {}
    for node in snapshot.plan.nodes:
        for key in plan_node_inputs(node):
            uses[key] = uses.get(key, 0) + 1
    exposed = {snapshot.plan.root, *(s.root for s in snapshot.plan.subplans)}
    replacements = {}
    for node in nodes.values():
        if (not isinstance(node, Aggregate) or node.phase != "undefined" or not node.aggregates
                or any(t.function not in {"count", "min", "max"} for t in node.aggregates)):
            continue
        key = node.input
        while uses.get(key) == 1 and key not in exposed:
            child = nodes[key]
            if isinstance(child, Project) and not child.logical_window and all(
                    c.expression.kind in {"column", "literal"} and not c.error_on_null
                    and not c.require_total and not c.require_at_most_one for c in child.columns):
                key = child.input
            elif isinstance(child, LateralApply):
                key = child.right
            else:
                if (isinstance(child, Sort) and child.limit is None and child.phase == "undefined"
                        and all(family(validated.schemas[key][o.column].type) == "int" for o in child.order)):
                    columns = tuple(Projection(name, Expr("column", column=name)) for name in validated.schemas[key])
                    replacements[key] = Project(key, child.input, columns, False)
                break
    if not replacements:
        return validated
    plan = replace(snapshot.plan, nodes=tuple(replacements.get(n.id, n) for n in snapshot.plan.nodes))
    return ValidatedPlan(replace(snapshot, plan=plan))


def _demanded_scalar_error(evaluator, result, exclusions, side):
    """Turn a *matched* checked lookup into a query error, irrespective of timing.

    A grouped COUNT/MIN lookup can also contain unused keys. On those
    inputs the producer may enforce cardinality before the probe, so retain
    the exclusion unless some failing lookup is unconditionally consumed.
    """
    from .physical_congruence import _counted_scalar

    relevant = [(i, b) for i, b in enumerate(exclusions)
                if b.scalar_guard_side == side and b.logical_guard_node is not None]
    if len(relevant) != 1 or evaluator.snapshot.plan.subplans:
        return result
    index, guard = relevant[0]
    nodes = evaluator.nodes
    checked = nodes[guard.logical_guard_node]
    values = [c for c in checked.columns if c.require_at_most_one is not None]
    if len(values) != 1 or not _counted_scalar(nodes, checked, values[0], evaluator.schemas, allow_group_keys=True):
        return result
    value, count = values[0].output, values[0].require_at_most_one
    if not any(c.output == count and c.expression.kind == "column" and c.expression.column == count
               for c in checked.columns):
        return result
    current = nodes[evaluator.snapshot.plan.root]
    while ((isinstance(current, Project) and not current.logical_window)
           or (isinstance(current, Sort) and current.limit is None)):
        current = nodes[current.input]
    if not isinstance(current, Filter):
        return result
    join = nodes[current.input]
    predicate = current.predicate
    if (not isinstance(join, Join) or join.kind != "left" or join.right != checked.id
            or predicate.kind not in {"eq", "lt", "lte", "gt", "gte"}
            or len(predicate.args) != 2 or any(a.kind != "column" for a in predicate.args)):
        return result
    # A nullable probe or a compound predicate can bypass the comparison.
    probe, lookup = predicate.args
    if probe.column == value:
        probe, lookup = lookup, probe
    if lookup.column != value:
        return result
    left = evaluator.schemas[join.left]
    if probe.column not in left or left[probe.column].nullable:
        return result
    def safe_probe(relation):
        return smt.not_(smt.or_(*(smt.and_(row.present, smt.not_(row.values[count].is_null),
                                           smt.lt(smt.ONE, row.values[count].value)) for row in relation.rows)))

    # A sort in the scalar input can introduce several possible visit orders.
    # Count the error as inevitable only if none can successfully avoid it.
    safe = successful_family_reachable(evaluator.node(join.id), evaluator.scalar.script,
                                       f"{side}:unconditional_probe:{join.id}", safe_probe)
    demanded = smt.and_(guard.predicate, smt.not_(safe))
    # Do not let a conditional congruence assume a total producer from
    # discharging just the unused-key exclusion.
    exclusions[index] = replace(guard, predicate=smt.and_(guard.predicate, smt.not_(demanded)),
                                logical_guard_node=None, domain_reason="an unprobed scalar group may fail cardinality")
    return RelationFamily(tuple(replace(o, error=smt.or_(o.error, demanded)) for o in result.outcomes))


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
) -> RelationFamily:
    if model_scalar_demand and node_observer is None and snapshot.stage_graph is None:
        validated = _unordered_lookup_inputs(validated)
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
        )
        result = evaluator.root()
        if model_scalar_demand and totality is not None:
            return _demanded_scalar_error(evaluator, result, exclusions, side)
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
        raise VerificationError("observation snapshot is incompatible with pair output names or types")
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
    allow_logical_terminal: bool = False,
    allow_endpoint_bag_probe: bool = False,
    native_context_prover: Callable[[], str | None] | None = None,
    required_native_context: str | None = None,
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
        problem = _native_context_problem(before, after, row_bound, timeout_ms, native_context_prover, observation)
        if problem is None:
            raise VerificationError(f"native contexts differ: {required_native_context}")
        return problem
    logical = None
    proof_method = None
    originals = before, after
    original_validated = before_validated, after_validated
    if not separate_stage_choices and before.unordered_result:
        observed_order = False
    original_observed_order = observed_order
    if allow_logical_terminal and boundary_observer is None:
        from .terminal_order import logical_terminal
        left, right = (logical_terminal(v, allow_offset=True) for v in original_validated)
        if left is not None and right is not None and left.order == right.order and left.start == right.start:
            logical = left, right
            before_validated, after_validated = left.bag, right.bag
            before, after = left.bag.snapshot, right.bag.snapshot
            observed_order = False
    certificate = None
    if (allow_terminal_order_certificate and observed_order is None
            and all(observer is None for observer in (
                before_node_observer, after_node_observer, after_edge_observer,
                boundary_observer, comparison_observer,
            ))):
        from .terminal_order import certify
        certificate = certify(before_validated, after_validated)
        if certificate is not None:
            before_validated, after_validated = certificate.before, certificate.after
            before, after = before_validated.snapshot, after_validated.snapshot
            observed_order = False
    try:
        script = smt.Script(timeout_ms)
        proof_order = None
        physical_proof = False
        logical_method = "logical_bag_congruence"
        if allow_physical_congruence and all(observer is None for observer in (
                before_node_observer, after_node_observer, after_edge_observer, boundary_observer, comparison_observer)):
            from .physical_congruence import proves_endpoint
            physical_proof = proves_endpoint(before_validated, after_validated, row_bound)
        if (allow_logical_terminal and boundary_observer is None
                and (logical is None or logical[0].limit == logical[1].limit)):
            from .logical_congruence import proven_observation
            proof_order = proven_observation(
                before, after, before_evaluation=True, row_bound=row_bound,
                schemas=(before_validated.schemas, after_validated.schemas), match_scalar_errors=True,
            )
            if proof_order is None and observed_order is False and before.stage_graph is None and after.stage_graph is None:
                from .subquery_congruence import correlated_bag_observation
                proof_order = correlated_bag_observation(before_validated, after_validated, row_bound)
                if proof_order is None and (logical is None or not logical[0].start):
                    from .projection_congruence import common_result_maps
                    if common_result_maps(before_validated, after_validated, row_bound, logical[0].limit if logical else None):
                        proof_order = "bag"
            if proof_order is None and separate_stage_choices:
                from .physical_congruence import logical_membership_observation
                proof_order = logical_membership_observation(before_validated, after_validated, row_bound, originals)
                logical_method = "logical_membership_scalar_congruence"
                if proof_order is None and observed_order is False:
                    from .subquery_congruence import checked_filter_observation
                    proof_order = checked_filter_observation(before_validated, after_validated, row_bound, originals)
                    logical_method = "logical_checked_filter_congruence"
                if proof_order is None and observed_order is not True and before.semantic_mode is None:
                    from .physical_congruence import guarded_logical_bags
                    if (guarded_logical_bags(before_validated, after_validated, row_bound)
                            and (observed_order is False or not analyze_validated(before_validated).logical_result_ordered())):
                        proof_order = "bag"
                        logical_method = "logical_bag_congruence"
            # A separate Initial can expose sequence differences between middle
            # plans. Bag congruence alone cannot establish that observation.
            if observed_order is True and proof_order == "bag":
                proof_order = None
        text_size_exclusions = {}
        scalar = ScalarEncoder(script, semantic_mode=before.semantic_mode, text_size_exclusions=text_size_exclusions)
        scalar.register_parameters(query_parameters(before))
        scalar.register_parameters(query_parameters(after))
        if proof_order is not None or physical_proof:
            proof_method = "physical_plan_congruence" if physical_proof else logical_method
            problem = _certified_problem(before, row_bound, script, scalar, proof_method)
            if physical_proof:
                return problem
            observation = "bag" if original_observed_order is False else ("sequence" if logical is not None else proof_order)
            return replace(problem, observation_kind=observation, proof_method=proof_method)
        if native_context_prover is not None and boundary_observer is None:
            observation = ("bag" if original_observed_order is False else
                           "sequence" if original_observed_order is True or logical is not None else "bag_and_sequence")
            problem = _native_context_problem(*originals, row_bound, timeout_ms, native_context_prover, observation)
            if problem is not None:
                return problem
        if (allow_logical_terminal and separate_stage_choices and boundary_observer is None
                and comparison_observer is None and before_node_observer is None
                and after_node_observer is None and after_edge_observer is None):
            from .projection_congruence import projected_observation
            method = "logical_projection_congruence"
            observation = projected_observation(*original_validated)
            if observation is None:
                method = "logical_sort_limit_congruence"
                observation = projected_observation(*original_validated, require_layout_change=False, expand_top_sort=True)
            if observation is None:
                from .shared_subtrees import shared_subtree_observation
                method = "logical_shared_subtree_congruence"
                observation = shared_subtree_observation(*original_validated, row_bound)
            if observation is None:
                from .subquery_congruence import grouped_boolean_observation
                method = "logical_subquery_group_congruence"
                observation = grouped_boolean_observation(*original_validated, row_bound)
            if observation is None:
                from .physical_congruence import logical_concat_observation
                checked = logical_concat_observation(*original_validated, row_bound)
                if checked is not None and (original_observed_order is not True or checked[0] == "sequence"):
                    method = "logical_checked_concat_congruence"
                    observation = checked[0]
            if observation is None and logical is None and before.semantic_mode == BINARY64_SEMANTIC_MODE:
                from .terminal_order import stable_average_union_observation
                method = "logical_bag_congruence"
                observation = stable_average_union_observation(*original_validated, row_bound)
            if observation is not None:
                # The certificate compares the original roots, including their
                # ordering and LIMIT choices, even if a terminal was peeled above.
                if original_observed_order is not None:
                    observation = "sequence" if original_observed_order else "bag"
                problem = _certified_problem(originals[0], row_bound, script, scalar, method)
                return replace(problem, observation_kind=observation)
            # Compare the bags below matching sorts only when both plans
            # also take the same prefix. A separate anchor can require an
            # ordered comparison of otherwise unordered middle plans.
            if logical is None or logical[0].limit == logical[1].limit:
                from .split_aggregate import split_aggregate_observation
                observation = split_aggregate_observation(before_validated, after_validated, row_bound)
                if observation is not None and (observed_order is not True or observation == "sequence"):
                    if original_observed_order is False:
                        observation = "bag"
                    elif logical is not None:
                        observation = "sequence"
                    problem = _certified_problem(originals[0], row_bound, script, scalar, "logical_split_aggregate_congruence")
                    return replace(problem, observation_kind=observation)
        if structural_only:
            return None
        database_bound = row_bound
        if (allow_logical_terminal and separate_stage_choices and logical is None and observed_order is not True
                and boundary_observer is None and (row_bound if isinstance(row_bound, int) else row_bound.default) > 1):
            table = _row_local_table(before)
            if table is not None and table == _row_local_table(after):
                # Both plans distribute over bag union. A differing singleton
                # witnesses a real mismatch, and equality on all admissible
                # singletons lifts to any bag. The input caps and catalog
                # constraints hold on every singleton subset of a legal table.
                database_bound = 1 if isinstance(row_bound, int) else replace(row_bound, default=1)
                proof_method = "single_row_bag_smt"
        database = Database(before, database_bound, script, logical_key_compaction=(
            separate_stage_choices and before.stage_graph is None and after.stage_graph is None))
        router = Router(script)
        soundness_exclusions: list[MismatchBranch] = []
        model_demand = separate_stage_choices and before.stage_graph is None and after.stage_graph is None
        before_family = _evaluate_boundary(
            before, before_validated, database, scalar, router, "before",
            soundness_exclusions, before_node_observer,
            choice_scope="before" if separate_stage_choices else None,
            model_scalar_demand=model_demand,
        )
        if separate_stage_choices and observed_order is None:
            observed_order = before_family.sequence
        after_family = _evaluate_boundary(
            after, after_validated, database, scalar, router, "after",
            soundness_exclusions, after_node_observer, after_edge_observer,
            choice_scope="after" if separate_stage_choices else None,
            model_scalar_demand=model_demand,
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
            if (allow_logical_terminal and separate_stage_choices and boundary_observer is None
                    and before.stage_graph is None and after.stage_graph is None and observed_order is False
                    and (logical is None or logical[0].limit == logical[1].limit)
                    and any(b.logical_guard_node is not None for b in soundness_exclusions)
                    and not any(b.scalar_guard_side and b.logical_guard_node is None for b in soundness_exclusions)):
                from .physical_congruence import guarded_logical_bags
                checked = {(b.scalar_guard_side, b.logical_guard_node) for b in soundness_exclusions
                           if b.logical_guard_node is not None}
                if guarded_logical_bags(before_validated, after_validated, row_bound, checked):
                    # Only the semantic disjunct on inputs outside every
                    # exclusion is discharged. Retain the original exclusions.
                    proof_method = "logical_guarded_congruence"
                    branch = MismatchBranch(proof_method, smt.FALSE)
                    mismatch = FamilyMismatch(smt.FALSE, (branch,), (branch,))
            if (allow_logical_terminal and separate_stage_choices and boundary_observer is None and proof_method is None and observed_order is not None
                    and before.stage_graph is None and after.stage_graph is None
                    and all(o.error == smt.FALSE for fam in (before_family, after_family) for o in fam.outcomes)):
                from .logical_congruence import proven_observation
                # Both complete evaluations above retain the type, aggregate
                # headroom and resource checks. Domain exclusions still precede
                # this sufficient algebraic proof in the solver protocol.
                congruence = proven_observation(before, after)
                if congruence == "sequence" or (congruence == "bag" and not observed_order):
                    proof_method = "logical_bag_congruence"
                    branch = MismatchBranch(proof_method, smt.FALSE)
                    mismatch = FamilyMismatch(smt.FALSE, (branch,), (branch,))
            if logical is not None and (mismatch is None or logical[0].limit != logical[1].limit):
                from .terminal_order import observed_slices
                sliced = observed_slices(logical, (before_family, after_family))
                if sliced is None:
                    return _build_problem(*originals, row_bound, timeout_ms, None, None, None, None, None,
                                          separate_stage_choices=True, allow_endpoint_bag_probe=True,
                                          observed_order=original_observed_order)
                before_family, after_family = sliced
                # A proof about equal full bags cannot discharge different slices.
                mismatch = proof_method = None
            if (mismatch is None and allow_endpoint_bag_probe and certificate is None
                    and (observed_order is None or (separate_stage_choices and observed_order is False))
                    and all(observer is None for observer in (
                        before_node_observer, after_node_observer, after_edge_observer,
                        boundary_observer, comparison_observer,
                    ))):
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
    problem = _finish_problem(
        script, database.witness, mismatch, soundness_exclusions, scalar.semantic_mode,
        abstract_integral_average=scalar.uses_abstract_integral_average,
        abstract_udf=scalar.uses_abstract_udf or database.has_abstract_inputs,
        abstract_text=bool(scalar.text_functions),
        parameters=scalar.parameters, list_parameters=scalar.list_parameters,
    )
    if separate_stage_choices:
        sequence = observed_order or (logical is not None and original_observed_order is not False)
        return replace(problem, observation_kind="sequence" if sequence else "bag",
                       proof_method=proof_method)
    return problem


def _native_context_problem(before, after, row_bound, timeout_ms, prover, observation):
    if len(before.plan.nodes) != len(after.plan.nodes) or before.plan.root != after.plan.root:
        return None
    right = after.plan.node_map()
    for node in before.plan.nodes:
        other = right.get(node.id)
        if type(node) is not type(other) or plan_node_inputs(node) != plan_node_inputs(other):
            return None
    method = prover()
    if method not in {"native_archive_identity", "native_expression_congruence"}:
        return None
    script = smt.Script(timeout_ms)
    scalar = ScalarEncoder(script, semantic_mode=before.semantic_mode)
    scalar.register_parameters(query_parameters(before))
    scalar.register_parameters(query_parameters(after))
    problem = _certified_problem(before, row_bound, script, scalar, method)
    return replace(problem, observation_kind=observation)


def _certified_problem(snapshot, row_bound, script, scalar, method):
    branch = MismatchBranch(method, smt.FALSE)
    problem = _finish_problem(script, _ProvenInputs(snapshot, row_bound, script),
                              FamilyMismatch(smt.FALSE, (branch,), (branch,)), [], scalar.semantic_mode,
                              parameters=scalar.parameters, list_parameters=scalar.list_parameters)
    return replace(problem, proof_method=method)


def _finish_problem(
    script: smt.Script,
    witness: Mapping[str, tuple[WitnessRow, ...]],
    mismatch: FamilyMismatch,
    soundness_exclusions: list[MismatchBranch],
    semantic_mode: str | None = None,
    *,
    abstract_integral_average: bool = False,
    abstract_udf: bool = False,
    abstract_text: bool = False,
    parameters: Mapping[str, Value] | None = None,
    list_parameters: Mapping[str, ListParameter] | None = None,
) -> Problem:
    semantic_mismatch = MismatchBranch(
        "semantic_mismatch",
        mismatch.counterexample,
    )
    soundness_exclusion = (
        MismatchBranch(
            "bounded_model_domain",
            smt.or_(
                *(branch.predicate for branch in soundness_exclusions)
            ),
        )
        if soundness_exclusions
        else None
    )
    # Preserve the semantic predicate identity when it is the complete
    # obligation, so an emitted script can serve the canonical solver probe.
    script.assert_obligation(
        semantic_mismatch.predicate
        if soundness_exclusion is None
        else smt.or_(
            semantic_mismatch.predicate,
            soundness_exclusion.predicate,
        )
    )
    return Problem(
        script=script,
        witness=witness,
        mismatch_branches=mismatch.branches,
        semantic_mismatch=semantic_mismatch,
        soundness_exclusion=soundness_exclusion,
        soundness_exclusions=tuple(soundness_exclusions),
        preferred_branches=mismatch.preferred_branches,
        sufficient_proof=mismatch.sufficient_proof,
        semantic_mode=semantic_mode,
        abstract_integral_average=abstract_integral_average,
        abstract_udf=abstract_udf,
        abstract_text=abstract_text,
        parameters={} if parameters is None else dict(parameters),
        list_parameters={} if list_parameters is None else dict(list_parameters),
    )


def _check_boundary_roles(before: Snapshot, after: Snapshot) -> None:
    if before.stage_graph is not None:
        raise VerificationError(
            "initial snapshot must be captured before stage assignment with stage_graph:null"
        )
    if after.stage_graph is None:
        raise VerificationError(
            "final snapshot must be captured after stage assignment with a non-null stage_graph"
        )


def _function_independent_witness(problem, solver, requested, budget):
    """Prove that a concrete input distinguishes the plans for every UF.

    An abstract model only suggests the database. Leave all function graphs
    free on the second check. Also leave string ranks free, since fixing a
    relative rank could exclude valid orderings of the actual function results.
    """
    if (problem.semantic_mismatch is None or problem.abstract_text or problem.abstract_integral_average
            or problem.semantic_mode is not None or problem.parameters or problem.list_parameters
            or isinstance(problem.witness, _ProvenInputs) or callable(requested)):
        return None
    if any(family(cell.type) not in {"int", "bool", "date", "string"}
           for rows in problem.witness.values() for row in rows for cell in row.cells.values()):
        return None
    inputs = problem.witness_values()
    if not set(requested).issubset(inputs):
        return None
    candidate = _query_obligation(problem, solver, inputs, budget, problem.semantic_mismatch)
    if candidate.status != "sat" or _text_witness_error(problem, candidate.values):
        return None
    pins = []

    def flag(term):
        enabled = term_value(term, candidate.values)
        pins.append(term if enabled else smt.not_(term))
        return enabled

    for rows in problem.witness.values():
        for row in rows:
            if not flag(row.present):
                continue
            for cell in row.cells.values():
                if flag(cell.is_null) or family(cell.type) == "string":
                    continue
                if cell.type == "Bool":
                    flag(cell.value)
                else:
                    pins.append(smt.eq(cell.value, smt.int_value(term_value(cell.value, candidate.values))))
    # This path is entered only after proving all model exclusions unreachable.
    # SAT above proves the partial assignment itself is feasible.
    agreement = MismatchBranch("agreement_on_candidate",
                               smt.and_(*pins, smt.not_(problem.semantic_mismatch.predicate)))
    check = _query_obligation(replace(problem, semantic_mismatch=agreement), solver, (), budget, agreement)
    if check.status == "unsat":
        return replace(candidate, phase="function_independent")
    return None


def _prove_all_schedules(problem: Problem, solver: str | Path, budget: _SolverBudget) -> bool:
    """Try a stronger theorem after the domain checks, reserving time for exact fallback."""
    if not problem.sufficient_proof:
        return False
    remaining = budget.remaining_ms()
    allowance = 10000 if remaining is None else min(10000, remaining // 2)
    if allowance < 1:
        return False
    probe = _SolverBudget.start(allowance)
    for branch in problem.sufficient_proof:
        if branch.predicate == smt.FALSE:
            continue
        # Even two identical nondeterministic plans can have a differing
        # pair. Neither SAT nor UNKNOWN can settle language equivalence.
        if _query_obligation(problem, solver, (), probe, branch).status != "unsat":
            return False
    return True


def query_solver(
    problem: Problem,
    solver: str | Path,
    requested_values: RequestedValues = (),
    timeout_ms: int | None = None,
) -> SolverQuery:
    if problem.observation_kind == "scalar_cardinality_replay_input":
        raise VerificationError("a scalar replay-input search has no equivalence verdict")
    requested = requested_values if callable(requested_values) else tuple(requested_values)
    effective_timeout = (
        problem.script.timeout_ms
        if timeout_ms is None
        else timeout_ms
    )
    budget = _SolverBudget.start(effective_timeout)

    def values_with_text_inputs(timeout):
        values = requested(timeout) if callable(requested) else requested
        bounded = (term for present, missing, value, _ in problem.script.bounded_text_inputs
                   for term in (present, missing, value) if term.operation == "symbol")
        return tuple(dict.fromkeys((*values, *bounded)))

    # Integral AVG and binary64 primitives can over-approximate rounded results.
    # An abstract mismatch needs replay before it can become a counterexample.
    exact_requested = requested
    if problem.abstract_udf or problem.abstract_text or problem.abstract_integral_average or problem.semantic_mode is not None:
        exact_requested = ()
    elif problem.script.bounded_text_inputs:
        exact_requested = values_with_text_inputs

    def classify_exact(query: SolverQuery) -> SolverQuery:
        if query.status == "sat" and problem.abstract_udf:
            witness = _function_independent_witness(problem, solver, requested, budget)
            if witness is not None:
                return witness
            return SolverQuery("unknown", {}, "uninterpreted function or opaque input admits a mismatch requiring exact replay", "abstract")
        if query.status == "sat" and problem.abstract_text:
            return SolverQuery("unknown", {}, "byte-string function abstraction admits a mismatch; exact replay is required", "abstract")
        if query.status == "sat" and problem.semantic_mode == BINARY64_SEMANTIC_MODE:
            return SolverQuery(
                "unknown", {},
                "binary64 primitive abstraction or visitation/flush order admits a mismatch; "
                "the all-schedules sufficient proof is inconclusive",
                "abstract",
            )
        if query.status != "sat":
            return query
        if not problem.abstract_integral_average:
            if problem.script.bounded_text_inputs and (reason := _text_witness_error(problem, query.values)):
                return SolverQuery("unknown", {}, reason, "abstract")
            return query
        return SolverQuery(
            "unknown",
            {},
            "the abstract integral AVG carrier admits a possible mismatch; "
            "exact binary64 replay is required",
            "abstract",
        )

    if problem.soundness_exclusion is not None and problem.soundness_exclusion.predicate != smt.FALSE:
        exactness = _query_obligation(
            problem,
            solver,
            (),
            budget,
            problem.soundness_exclusion,
        )
        if exactness.status == "sat":
            in_domain_method = None
            if problem.proof_method == "logical_guarded_congruence":
                in_domain_method = problem.proof_method
            # A failing guard on one database rules out a universal proof.
            # Another database can still witness a mismatch if every guard
            # is total there for every legal execution on both sides.
            if (problem.semantic_mismatch is not None and not problem.abstract_integral_average
                    and not problem.abstract_text and not problem.abstract_udf and problem.semantic_mode is None):
                in_domain = smt.and_(problem.semantic_mismatch.predicate, smt.not_(problem.soundness_exclusion.predicate))
                if in_domain != smt.FALSE:
                    branch = MismatchBranch("in_domain_mismatch", in_domain)
                    witness = _query_obligation(replace(problem, semantic_mismatch=branch), solver,
                                                exact_requested, budget, branch)
                    if witness.status == "sat" or witness.phase == "model":
                        return classify_exact(witness)
                    if witness.status == "unsat":
                        in_domain_method = "smt"
            # The solver checked the disjunction. Attribute its result only
            # when all surviving disjuncts have the same explanation.
            reasons = {b.domain_reason for b in problem.soundness_exclusions if b.predicate != smt.FALSE}
            reason = "a model-domain exclusion is reachable within the bound"
            if len(reasons) == 1 and None not in reasons:
                reason += " (" + reasons.pop() + ")"
            return SolverQuery(
                "unknown",
                {},
                reason,
                "soundness",
                in_domain_proof_method=in_domain_method,
            )
        if exactness.status == "unknown":
            return SolverQuery(
                "unknown",
                {},
                "could not rule out a model-domain exclusion: "
                f"{exactness.reason or 'solver returned unknown'}",
                "soundness",
            )
        if exactness.status != "unsat":
            raise SolverError(
                "unexpected model-domain status "
                f"{exactness.status!r}"
            )

    if ((problem.proof_method in {"logical_bag_congruence", "logical_guarded_congruence"} or isinstance(problem.witness, _ProvenInputs))
            and problem.semantic_mismatch is not None
            and problem.semantic_mismatch.predicate == smt.FALSE):
        # The certificate has discharged the mismatch. Any independent domain
        # obligations have already been checked above.
        return SolverQuery("unsat", {})

    if _prove_all_schedules(problem, solver, budget):
        return SolverQuery("unsat", {}, phase="all_schedules")

    portfolio = problem.preferred_branches
    if portfolio is None:
        branches = problem.mismatch_branches
        if branches is None:
            return classify_exact(
                _query_obligation(
                    problem,
                    solver,
                    exact_requested,
                    budget,
                    None,
                )
            )
        if not branches:
            raise SolverError("exact mismatch decomposition has no branches")
        canonical_limit = (
            None
            if effective_timeout is None
            else max(
                1,
                effective_timeout
                * _CANONICAL_PROBE_NUMERATOR
                // _CANONICAL_PROBE_DENOMINATOR,
            )
        )
        canonical = _query_obligation(
            problem,
            solver,
            exact_requested,
            budget,
            problem.semantic_mismatch,
            canonical_limit,
        )
        if canonical.status in {"sat", "unsat"} or canonical.phase == "model":
            return classify_exact(canonical)
        portfolio = branches
    elif not portfolio:
        raise SolverError("preferred exact mismatch portfolio has no branches")

    first_unknown: str | None = None
    for index, branch in enumerate(portfolio):
        if budget.remaining_ms() == 0:
            if first_unknown is None:
                first_unknown = (
                    f"global solver deadline expired before branch "
                    f"{index + 1}/{len(portfolio)} ({branch.name})"
                )
            break
        query = _query_obligation(
            problem,
            solver,
            exact_requested,
            budget,
            branch,
        )
        if query.status == "sat":
            return classify_exact(replace(query, witness_error_side=branch.witness_error_side))
        if query.phase == "model":
            return query
        if query.status == "unknown" and first_unknown is None:
            first_unknown = (
                f"branch {index + 1}/{len(portfolio)} "
                f"({branch.name}): {query.reason or 'solver returned unknown'}"
            )

    if first_unknown is not None:
        return SolverQuery(
            "unknown",
            {},
            f"counterexample decomposition remains unresolved; "
            f"first: {first_unknown}",
        )
    return SolverQuery("unsat", {})


def query_diagnostic_obligations(
    problem: Problem,
    branches: Iterable[MismatchBranch],
    solver: str | Path,
    timeout_ms: int,
    *,
    include_inputs: bool = False,
    extra_values: tuple[smt.Term, ...] = (),
) -> Iterator[SolverQuery]:
    """Raw predicate checks under a separate deadline, without proof classification.

    Iteration can stop after an inconclusive prerequisite. Replacing the marked
    obligation preserves the database/model constraints, not the mismatch.
    Request diagnostic symbols alongside the inputs to observe the same
    satisfying assignment. Neither the problem nor its verdict is modified.
    """
    def requested(remaining):
        return (problem.witness_values(remaining) if include_inputs else ()) + extra_values

    budget = _SolverBudget.start(timeout_ms)
    for branch in branches:
        diagnostic = replace(problem, semantic_mismatch=branch)
        yield _query_obligation(diagnostic, solver, requested if include_inputs or extra_values else (), budget, branch)


def _query_obligation(
    problem: Problem,
    solver: str | Path,
    requested: tuple[smt.Term, ...] | Callable[[int | None], Iterable[smt.Term]],
    budget: _SolverBudget,
    branch: MismatchBranch | None,
    check_limit_ms: int | None = None,
) -> SolverQuery:
    timeout_ms = budget.remaining_ms()
    if timeout_ms == 0:
        return SolverQuery(
            "unknown",
            {},
            "global solver deadline expired before satisfiability check",
        )
    if check_limit_ms is not None:
        timeout_ms = (
            check_limit_ms
            if timeout_ms is None
            else min(timeout_ms, check_limit_ms)
        )
    formula = (
        problem.formula(timeout_ms=timeout_ms)
        if branch is None
        else problem.branch_formula(branch, timeout_ms=timeout_ms)
    )
    if budget.remaining_ms() == 0:
        return SolverQuery(
            "unknown",
            {},
            "global solver deadline expired while rendering the satisfiability check",
        )
    try:
        first = _run_solver(
            solver,
            formula,
            budget.process_timeout_seconds(timeout_ms),
        )
    except _ProcessDeadlineExceeded:
        return SolverQuery(
            "unknown",
            {},
            "solver process exceeded its satisfiability deadline",
        )
    _ensure_clean(first)
    status = _single_status(first)
    if status == "unknown":
        return SolverQuery(status, {}, "solver returned unknown")
    if status == "unsat" and budget.remaining_ms() == 0:
        return SolverQuery(
            "unknown",
            {},
            "solver returned UNSAT after the global solver deadline",
        )
    if status == "unsat" or not requested:
        return SolverQuery(status, {})
    if status != "sat":
        raise SolverError(_diagnostic(first))

    if callable(requested):
        # Dense List graphs are needed only for a concrete SAT witness. Keep
        # their aliases and budget limits out of every UNSAT proof attempt.
        try:
            requested = tuple(requested(budget.remaining_ms()))
        except ListWitnessError as error:
            return SolverQuery("unknown", {}, str(error), "model")
        if not requested:
            return SolverQuery("sat", {})

    timeout_ms = budget.remaining_ms()
    if timeout_ms == 0:
        return SolverQuery(
            "unknown",
            {},
            "counterexample found, but the global solver deadline expired "
            "before extracting its model",
            "model",
        )
    formula = (
        problem.formula(requested, timeout_ms=timeout_ms)
        if branch is None
        else problem.branch_formula(
            branch,
            requested,
            timeout_ms=timeout_ms,
        )
    )
    if budget.remaining_ms() == 0:
        return SolverQuery(
            "unknown",
            {},
            "counterexample found, but the global solver deadline expired "
            "while rendering its model query",
            "model",
        )
    try:
        second = _run_solver(
            solver,
            formula,
            budget.process_timeout_seconds(),
        )
    except _ProcessDeadlineExceeded:
        return SolverQuery(
            "unknown",
            {},
            "counterexample found, but the solver process exceeded the global "
            "deadline while extracting its model",
            "model",
        )
    responses = _responses(second.stdout)
    if responses and responses[0] == "unknown":
        return SolverQuery(
            "unknown",
            {},
            _model_unknown_reason(second, responses),
            "model",
        )
    _ensure_clean(second)
    values = _get_values(second.stdout)
    if budget.remaining_ms() == 0:
        return SolverQuery(
            "unknown",
            {},
            "counterexample found, but its model arrived after the global "
            "solver deadline",
            "model",
        )
    return SolverQuery("sat", values)


def solve(
    problem: Problem,
    solver: str | Path,
    row_bound: RowBound,
    timeout_ms: int | None = None,
) -> Result:
    defer_witness = problem.list_parameters or isinstance(problem.witness, _ProvenInputs)
    requested = problem.witness_values if defer_witness else problem.witness_values()
    query = query_solver(problem, solver, requested, timeout_ms)
    if query.status == "unsat":
        return Result("VERIFIED_BOUNDED", row_bound, semantic_mode=problem.semantic_mode)
    if query.status == "unknown":
        if (query.phase == "model" and problem.semantic_mode is None
                and not problem.list_parameters and not problem.script.bounded_text_inputs):
            return Result("COUNTEREXAMPLE", row_bound, reason=query.reason)
        return Result("UNKNOWN", row_bound, reason=query.reason, semantic_mode=problem.semantic_mode,
                      in_domain_proof_method=query.in_domain_proof_method)
    if query.status != "sat":
        raise SolverError(f"unexpected solver status {query.status!r}")

    try:
        inputs = decode_model_inputs(problem, query.values)
    except ListWitnessError as error:
        return Result("UNKNOWN", row_bound, reason=str(error), semantic_mode=problem.semantic_mode)
    return Result("COUNTEREXAMPLE", row_bound, witness_error_side=query.witness_error_side, **inputs)


def _text_witness_error(problem, values):
    literals = problem.script.string_literals
    for present, is_null, value, limit in problem.script.bounded_text_inputs:
        if term_value(present, values) and not term_value(is_null, values):
            text = decode_string_atom(term_value(value, values), literals)
            if len(text.encode("utf-8")) > limit:
                return "string order representative exceeds its input byte limit; no concrete witness established"
    return None


def decode_model_inputs(problem: Problem, values: Mapping[str, bool | int | str]) -> dict[str, Any]:
    if problem.script.bounded_text_inputs and (reason := _text_witness_error(problem, values)):
        raise VerificationError(reason)
    strings = problem.script.string_literals
    parameter_values = decode_parameters(problem.parameters, values, strings)
    parameter_values.update(decode_lists(problem.list_parameters, values, strings))
    declarations = {
        name: {"type": value.type, "nullable": value.is_null != smt.FALSE}
        for name, value in problem.parameters.items()
    }
    declarations.update({name: {"type": value.type, "nullable": False}
                         for name, value in problem.list_parameters.items()})
    result = {"witness": decode_witness(problem.witness, values, strings)}
    if parameter_values:
        result["parameters"] = parameter_values
    if problem.list_parameters:
        result["parameter_types"] = declarations
    return result


def _check_catalogs(before: Snapshot, after: Snapshot) -> None:
    if before.tables != after.tables:
        raise VerificationError(
            "before and after snapshots do not have the same ordered table schema"
        )


def _run_solver(
    solver: str | Path,
    formula: str,
    process_timeout_seconds: float | None,
) -> subprocess.CompletedProcess[str]:
    if process_timeout_seconds is not None and process_timeout_seconds <= 0:
        raise _ProcessDeadlineExceeded
    try:
        return subprocess.run(
            [str(solver), "-in", "-smt2"],
            input=formula,
            text=True,
            capture_output=True,
            timeout=process_timeout_seconds,
            check=False,
        )
    except FileNotFoundError as error:
        raise SolverError(f"solver executable not found: {solver}") from error
    except subprocess.TimeoutExpired as error:
        raise _ProcessDeadlineExceeded from error


def _ensure_clean(process: subprocess.CompletedProcess[str]) -> None:
    if process.returncode != 0 or process.stderr.strip():
        raise SolverError(_diagnostic(process))


def _responses(output: str) -> list[smt.SExpr]:
    try:
        return smt.parse_sexpressions(output)
    except smt.SmtError as error:
        raise SolverError(f"malformed solver output: {error}; stdout={output.strip()!r}") from error


def _single_status(process: subprocess.CompletedProcess[str]) -> str:
    responses = _responses(process.stdout)
    if len(responses) != 1 or responses[0] not in {"sat", "unsat", "unknown"}:
        raise SolverError(f"expected exactly one solver status: {_diagnostic(process)}")
    assert isinstance(responses[0], str)
    return responses[0]


def _model_unknown_reason(
    process: subprocess.CompletedProcess[str],
    responses: list[smt.SExpr],
) -> str:
    """Accept only a clean UNKNOWN or the expected unavailable-model error."""

    if process.stderr.strip():
        raise SolverError(_diagnostic(process))
    trailing = responses[1:]
    clean_unknown = process.returncode == 0 and not trailing
    unavailable_model = (
        process.returncode in {0, 1}
        and len(trailing) == 1
        and isinstance(trailing[0], list)
        and len(trailing[0]) == 2
        and trailing[0][0] == "error"
        and isinstance(trailing[0][1], str)
        and "model" in trailing[0][1].lower()
        and (
            "not available" in trailing[0][1].lower()
            or "unavailable" in trailing[0][1].lower()
        )
    )
    if not clean_unknown and not unavailable_model:
        raise SolverError(
            "unexpected response while extracting a SAT model: " + _diagnostic(process)
        )
    return "counterexample found, but solver returned unknown while extracting its model"


def _diagnostic(process: subprocess.CompletedProcess[str]) -> str:
    return (
        f"solver exited with code {process.returncode}; "
        f"stdout={process.stdout.strip()!r}; stderr={process.stderr.strip()!r}"
    )


def _get_values(output: str) -> dict[str, bool | int | str]:
    expressions = _responses(output)
    if len(expressions) != 2 or expressions[0] != "sat" or not isinstance(expressions[1], list):
        raise SolverError(f"expected SAT and one get-value response, got {expressions!r}")
    bindings = expressions[1]
    result: dict[str, bool | int | str] = {}
    for binding in bindings:
        if not isinstance(binding, list) or len(binding) != 2 or not isinstance(binding[0], str):
            raise SolverError(f"malformed get-value binding {binding!r}")
        result[binding[0]] = smt.atom_value(binding[1])
    return result


def term_value(term: smt.Term, values: Mapping[str, bool | int | str]) -> bool | int | str:
    if term.operation == "symbol":
        assert isinstance(term.atom, str)
        try:
            return values[term.atom]
        except KeyError as error:
            raise SolverError(f"solver omitted requested value {term.atom!r}") from error
    if term.operation in {"bool", "int"}:
        assert isinstance(term.atom, (bool, int, str))
        return term.atom
    raise SolverError(f"cannot decode non-constant witness term {term.render()}")


def decode_parameters(
    parameters: Mapping[str, Value],
    values: Mapping[str, bool | int | str],
    string_literals: Mapping[int, str],
) -> dict[str, Any]:
    result: dict[str, Any] = {}
    for name, parameter in parameters.items():
        if term_value(parameter.is_null, values) is True:
            result[name] = None
        else:
            raw_value = term_value(parameter.value, values)
            result[name] = (
                decode_string_atom(raw_value, string_literals)
                if family(parameter.type) == "string" else raw_value
            )
    return result


def decode_witness(
    witness: Mapping[str, tuple[WitnessRow, ...]],
    values: Mapping[str, bool | int | str],
    string_literals: Mapping[int, str],
) -> dict[str, list[dict[str, Any]]]:
    result: dict[str, list[dict[str, Any]]] = {}
    for table, rows in witness.items():
        present_rows: list[dict[str, Any]] = []
        for row in rows:
            if term_value(row.present, values) is not True:
                continue
            decoded: dict[str, Any] = {}
            for name, cell in row.cells.items():
                if term_value(cell.is_null, values) is True:
                    decoded[name] = None
                else:
                    raw_value = term_value(cell.value, values)
                    decoded[name] = (
                        decode_string_atom(raw_value, string_literals)
                        if family(cell.type) == "string"
                        else raw_value
                    )
            present_rows.append(decoded)
        result[table] = present_rows
    return result


def decode_string_atom(value: bool | int | str, literals: Mapping[int, str]) -> str:
    if not isinstance(value, int) or isinstance(value, bool):
        raise SolverError(f"string atom is not an integer: {value!r}")
    try:
        return literals[value]
    except KeyError as error:
        raise SolverError(
            f"string rank {value} is outside the sealed representative universe"
        ) from error
