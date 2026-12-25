"""Construct and solve one bounded counterexample obligation."""

from __future__ import annotations

import math
import subprocess
import time
from dataclasses import dataclass, field, replace
from functools import cached_property
from heapq import nsmallest
from pathlib import Path
from typing import Any, Callable, Iterable, Iterator, Mapping, TypeAlias

from . import floating, logical_scalar, smt
from .bounds import RowBound, at_most_rows, bound_json, default_rows, table_rows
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
from .outcomes import ScheduleProof
from .row_lifting import bag_shape, single_row_shape
from .relation import (
    BoundedChoice,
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
from .types import OPAQUE_INPUT_TYPES, family, integer_bounds, is_decimal_type
from .list_parameters import ListParameter, ListWitnessError, prepare_witnesses, decode_lists


class WindowBoundError(VerificationError):
    """Keep the original validated pair when a window reduction exceeds its bound."""

    def __init__(self, reason, before, after):
        super().__init__(reason)
        self.before = before
        self.after = after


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


def outcome_equality_metadata(input_mode: str) -> dict[str, str]:
    """Keep the input's scalar interpretation separate from the theorem proved."""
    return {"proof_obligation": "outcome_language_equality", "input_semantic_mode": input_mode}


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
    sufficient_proofs: tuple[ScheduleProof, ...] = ()
    compared_terminal_inputs: bool = False
    equivalence_condition: Mapping[str, Any] | None = None
    witness_errors: tuple[smt.Term, smt.Term] | None = None
    # A certified buffered result can still fail on both sides. Leaving it
    # out preserves UNSAT, but a witness must account for its shared error.
    omitted_text_error: bool = False
    # Present when a reduction uses fewer rows than the requested domain.
    solver_row_bound: int | None = None
    # Separate replay obligation for a fixed concrete input in binary64 mode.
    disjointness_blocker: smt.Term | None = None
    binary64_primitives: floating.Primitives = ()
    # Every public plan builder records its full theorem domain. A bare
    # solver-protocol test or a diagnostic predicate can have no database.
    row_bound: RowBound | None = None

    def checked_bound(self, requested: RowBound | None) -> RowBound:
        """A caller may repeat the domain, never relabel the result."""
        if requested is not None:
            default_rows(requested)
            if self.row_bound is not None and requested != self.row_bound:
                raise VerificationError("solver row bound or input restrictions differ from the constructed problem")
            return requested
        if self.row_bound is None:
            raise VerificationError("a problem without a recorded input domain requires an explicit row bound")
        return self.row_bound

    @property
    def requires_replay(self) -> bool:
        """A satisfying mismatch alone cannot establish a counterexample."""
        return (self.omitted_text_error or self.abstract_text or self.abstract_udf
                or self.abstract_integral_average or self.semantic_mode is not None
                or self.disjointness_blocker is not None)

    @property
    def can_check_disjointness(self) -> bool:
        return self.semantic_mode == BINARY64_SEMANTIC_MODE and self.disjointness_blocker is not None

    @property
    def uses_structural_reduction(self) -> bool:
        # A certificate can match choices on the two sides. In particular,
        # identical programs can both have two different rounded results.
        # Lifting bag equality through a common sort can also match peers.
        return self.proof_method is not None or self.compared_terminal_inputs

    def formula_metadata(self) -> dict[str, str]:
        if self.semantic_mode is None:
            return {}
        if self.uses_structural_reduction:
            return outcome_equality_metadata(self.semantic_mode)
        return {"semantic_mode": self.semantic_mode}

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
        values: Iterable[smt.ModelValue] = (),
        timeout_ms: int | None = None,
    ) -> str:
        try:
            text = self.script.render(values, timeout_ms)
            if self.semantic_mode is not None and self.uses_structural_reduction:
                # The residual formula alone cannot audit the structural step.
                return "; Structural reduction for outcome language equality.\n" + text
            return text
        except smt.SmtError as error:
            raise VerificationError(str(error)) from error

    def branch_formula(
        self,
        branch: MismatchBranch,
        values: Iterable[smt.ModelValue] = (),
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
        ) + tuple(
            b for proof in self.sufficient_proofs for b in proof.obligations
        ) + self.soundness_exclusions + (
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
    input_semantic_mode: str | None = None
    witness_method: str | None = None

    def to_json(self) -> dict[str, Any]:
        result: dict[str, Any] = {
            "status": self.status,
            **bound_json(self.row_bound),
            "task_bound": self.task_bound,
        }
        if self.witness is not None:
            result["witness"] = self.witness
            if self.witness_method is not None:
                result["witness_method"] = self.witness_method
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
        if self.input_semantic_mode is not None:
            result.update(outcome_equality_metadata(self.input_semantic_mode))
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
        problem = _discharged_problem(smt.Script(timeout_ms), {}, method, before.observation.semantic_mode, row_bound)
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
    proof_method = None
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
                return _certified_problem(before, row_bound, script, scalar, "physical_plan_congruence")
        if logical is not None and (proof := logical.prove_algebra()) is not None:
            problem = _certified_problem(before, row_bound, script, scalar, proof.method)
            return replace(problem, observation_kind=proof.observation)
        if native_context_prover is not None and boundary_observer is None:
            observation = ("bag" if original_observed_order is False else
                           "sequence" if original_observed_order is True or terminals is not None else "bag_and_sequence")
            problem = _native_context_problem(*originals, row_bound, timeout_ms, native_context_prover, observation)
            if problem is not None:
                return problem
        if logical is not None and (proof := logical.prove_layout()) is not None:
            problem = _certified_problem(originals[0], row_bound, script, scalar, proof.method)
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
                    proof_method = shape.method
            elif allow_physical_congruence and no_observers and certificate is None and observed_order is not True:
                from .physical_congruence import single_row_endpoint
                reduction = single_row_endpoint(before_validated, after_validated, row_bound)
                if reduction is not None:
                    proof_method, folded = reduction
            if proof_method is not None:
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
            if logical is not None and proof_method is None and observed_order is not None:
                if guard_reduction is not None:
                    # Never compare general results on a reduced database.
                    if observed_order or text_size_exclusions or not guard_reduction.covers(soundness_exclusions):
                        raise VerificationError("reduced scalar guard obligations differ from the proved sites")
                    proof_method = "logical_guarded_congruence"
                else:
                    proof_method = logical.in_domain_method(
                        (before_family, after_family), soundness_exclusions, observed_order,
                    )
                if proof_method is not None:
                    # Discharge only the semantic disjunct. All domain
                    # exclusions still go to the solver in _finish_problem.
                    branch = MismatchBranch(proof_method, smt.FALSE)
                    mismatch = FamilyMismatch(smt.FALSE, (branch,), (branch,))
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
    problem = _finish_problem(
        script, database.witness, mismatch, soundness_exclusions, scalar.semantic_mode, row_bound=row_bound,
        binary64_primitives=scalar.binary64.primitives if scalar.binary64 is not None else (),
        abstract_integral_average=scalar.uses_abstract_integral_average,
        abstract_udf=scalar.uses_abstract_udf or database.has_abstract_inputs,
        text_functions=scalar.text_functions,
        parameters=scalar.parameters, list_parameters=scalar.list_parameters,
    )
    if solver_row_bound is not None:
        problem = replace(problem, solver_row_bound=solver_row_bound)
    if separate_stage_choices:
        sequence = observed_order or (terminals is not None and original_observed_order is not False)
        return replace(problem, observation_kind="sequence" if sequence else "bag",
                       proof_method=proof_method, compared_terminal_inputs=terminals is not None)
    if folded is not None:
        from .row_lifting import function_condition
        return replace(problem, proof_method=proof_method, equivalence_condition=function_condition(before, folded))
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
    method = prover() if _same_native_shape(before, after) else None
    if method not in {"native_archive_identity", "native_expression_congruence"}:
        from . import grouped_join
        if not boundaries or not grouped_join.matches(before, after, boundaries, row_bound):
            return None
        method = "native_grouped_join_congruence"
    script = smt.Script(timeout_ms)
    scalar = ScalarEncoder(script, semantic_mode=before.semantic_mode)
    scalar.register_parameters(query_parameters(before))
    scalar.register_parameters(query_parameters(after))
    problem = _certified_problem(before, row_bound, script, scalar, method)
    return replace(problem, observation_kind=observation)


def _certified_problem(snapshot, row_bound, script, scalar, method):
    return _discharged_problem(script, _ProvenInputs(snapshot, row_bound, script), method, scalar.semantic_mode, row_bound,
                               parameters=scalar.parameters, list_parameters=scalar.list_parameters)


def _discharged_problem(script, witness, method, semantic_mode, row_bound, *, parameters=None, list_parameters=None):
    """Only call after a checked structural proof has ruled out every mismatch."""
    branch = MismatchBranch(method, smt.FALSE)
    problem = _finish_problem(script, witness, FamilyMismatch(smt.FALSE, (branch,), (branch,)), [], semantic_mode,
                              row_bound=row_bound, parameters=parameters, list_parameters=list_parameters)
    return replace(problem, proof_method=method)


def _finish_problem(
    script: smt.Script,
    witness: Mapping[str, tuple[WitnessRow, ...]],
    mismatch: FamilyMismatch,
    soundness_exclusions: list[MismatchBranch],
    semantic_mode: str | None = None,
    *,
    row_bound: RowBound | None = None,
    binary64_primitives: floating.Primitives = (),
    abstract_integral_average: bool = False,
    abstract_udf: bool = False,
    abstract_text: bool = False,
    text_functions: Mapping[str, smt.Function] | None = None,
    omitted_text_error: bool = False,
    parameters: Mapping[str, Value] | None = None,
    list_parameters: Mapping[str, ListParameter] | None = None,
) -> Problem:
    if text_functions:
        from .text_facts import constrain_literals
        constrain_literals(script, text_functions)
        abstract_text = True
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
        row_bound=row_bound,
        mismatch_branches=mismatch.branches,
        semantic_mismatch=semantic_mismatch,
        soundness_exclusion=soundness_exclusion,
        soundness_exclusions=tuple(soundness_exclusions),
        preferred_branches=mismatch.preferred_branches,
        sufficient_proofs=mismatch.sufficient_proofs,
        witness_errors=mismatch.witness_errors,
        disjointness_blocker=mismatch.disjointness_blocker,
        binary64_primitives=binary64_primitives,
        semantic_mode=semantic_mode,
        abstract_integral_average=abstract_integral_average,
        abstract_udf=abstract_udf,
        abstract_text=abstract_text,
        omitted_text_error=omitted_text_error,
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


def _input_constraints(problem: Problem, values: Mapping[str, bool | int | str]) -> smt.Term:
    """Keep the decoded input possible under every interpretation of the calls."""
    pins = []
    strings = []

    def flag(term):
        enabled = term_value(term, values)
        pins.append(term if enabled else smt.not_(term))
        return enabled

    def pin(cell):
        if flag(cell.is_null):
            return
        if cell.type == "Bool":
            flag(cell.value)
        elif family(cell.type) == "string":
            strings.append((cell.value, term_value(cell.value, values)))
        else:
            pins.append(smt.eq(cell.value, smt.int_value(term_value(cell.value, values))))

    for rows in problem.witness.values():
        for row in rows:
            if flag(row.present):
                for cell in row.cells.values():
                    pin(cell)
    for parameter in problem.parameters.values():
        pin(parameter)
    if strings:
        pins.append(problem.script.preserve_input_order(strings))
    return smt.and_(*pins)


def _literal_text_candidate(problem: Problem) -> smt.Term | None:
    """Try concrete short strings before arbitrary order representatives.

    An absent input slot has no pinned payload during replay. Make the
    string-bearing rows present so speculative size checks see concrete
    strings too. This is a search hint, never a premise for a verdict.
    """
    if not problem.abstract_text:
        return None
    literals = nsmallest(16, problem.script.literal_atoms(), key=lambda pair: len(pair[0]))
    if not literals:
        return None
    pins = []

    def suggest(cell):
        return smt.or_(cell.is_null, *(smt.eq(cell.value, term) for _, term in literals))

    for rows in problem.witness.values():
        for row in rows:
            fields = [suggest(c) for c in row.cells.values() if family(c.type) == "string"]
            if fields:
                pins.append(row.present)
                pins.extend(fields)
    pins.extend(suggest(c) for c in problem.parameters.values() if family(c.type) == "string")
    return smt.and_(*pins) if pins else None


def _small_numeric_candidate(problem: Problem, *, include_zero: bool) -> smt.Term:
    """Search hint only. The replay query uses the decoded inputs instead."""
    # Avoid a spurious difference between two unspecified NaN payloads
    # when both operands are zero. Constants can still force zero.
    sample = tuple(x for x in floating.REPLAY_INTEGERS if include_zero or x > 0)
    numbers = tuple(map(smt.int_value, sample))
    bits = tuple(map(floating.exact_bits, sample))
    # Floor, ceil and truncation agree on every integral sample.
    if any(name == "round" or name in floating.ROUNDING_RESULTS for name, _ in problem.binary64_primitives):
        bits += tuple(map(floating.exact_bits, floating.REPLAY_FRACTIONS))

    def small(cell):
        domain = bits if cell.type == "Double" else numbers if family(cell.type) == "int" else ()
        return smt.or_(*(smt.eq(cell.value, value) for value in domain)) if domain else smt.TRUE

    return smt.and_(*(small(c) for rows in problem.witness.values() for row in rows for c in row.cells.values()),
                    *(small(c) for c in problem.parameters.values()))


def _single_double_candidate(problem: Problem) -> smt.Term | None:
    """Try one contribution before a change of addition order can mask a changed argument."""
    constraints = []
    for rows in problem.witness.values():
        if not rows:
            continue
        columns = [cell for cell in rows[0].cells.values() if cell.type == "Double"]
        if not columns:
            continue
        constraints.extend(smt.not_(row.present) for row in rows[1:])
        for cell in columns:
            constraints.append(smt.or_(smt.eq(cell.value, floating.ZERO.bits), smt.eq(cell.value, floating.ONE.bits)))
    return smt.and_(*constraints) if constraints else None


def _double_pair_candidate(problem: Problem) -> smt.Term | None:
    """Try duplicate or unequal contributions whose sums and means are sampled."""
    if len(problem.witness) != 1:
        return None
    rows, = problem.witness.values()
    if len(rows) < 2 or not any(c.type == "Double" for c in rows[0].cells.values()):
        return None
    # 1+1 exposes lost multiplicity. For 1+0 both the sum and the
    # mean (1/2) are covered by replay_facts. Integer keys may differ.
    hints = [smt.not_(r.present) for r in rows[2:]]
    for index, row in enumerate(rows[:2]):
        hints.append(row.present)
        for cell in row.cells.values():
            if cell.type != "Double" and family(cell.type) != "int":
                continue
            hints.append(smt.not_(cell.is_null))
            one = smt.eq(cell.value, floating.ONE.bits if cell.type == "Double" else smt.ONE)
            hints.append(one if index == 0 else smt.or_(one, smt.eq(cell.value, smt.ZERO)))
    return smt.and_(*hints)


def _repeated_numeric_candidate(problem: Problem) -> smt.Term | None:
    """Try equal numeric values within a group, allowing one varying integer key field."""
    hints = []
    for rows in problem.witness.values():
        if len(rows) < 2:
            continue
        left, right = rows[:2]
        integers = [(cell, right.cells[name]) for name, cell in left.cells.items() if family(cell.type) == "int"]
        doubles = [(cell, right.cells[name]) for name, cell in left.cells.items() if cell.type == "Double"]
        if not integers and not doubles:
            continue
        different = smt.add(*(smt.ite(smt.eq(a.value, b.value), smt.ZERO, smt.ONE) for a, b in integers))
        allowance = smt.ONE if len(integers) + len(doubles) > 1 else smt.ZERO
        hints.append(smt.and_(left.present, right.present, smt.not_(smt.lt(allowance, different)),
                              *(smt.eq(a.value, b.value) for a, b in doubles),
                              *(smt.not_(cell.is_null) for pair in integers + doubles for cell in pair)))
    return smt.or_(*hints) if hints else None


def _disjoint_replay_impossible(problem: Problem, solver: str | Path, budget: _SolverBudget) -> bool:
    """Test a necessary condition for a disjoint witness.

    A replay must rule out the blocker for *every* choice assignment.
    In particular it must do so with every free choice set to zero.
    The blocker still checks the enabled guards, so an illegal schedule
    cannot manufacture agreement. Leave all inputs and operations free.
    Even a proof of overlap says nothing about the other outcomes.
    """
    blocker = problem.disjointness_blocker
    if blocker is None or not problem.can_check_disjointness:
        return False
    remaining = budget.remaining_ms()
    allowance = 2000 if remaining is None else min(2000, remaining // 4)
    if not allowance:
        return False
    probe = _SolverBudget.start(allowance)
    choices = problem.script.quantified_choice_dependencies((blocker,))
    if not choices:
        return False
    predicate = smt.and_(smt.not_(blocker), *(smt.eq(c, smt.ZERO) for c in choices))
    branch = MismatchBranch("possible_disjoint_input", predicate)
    query = _query_obligation(replace(problem, semantic_mismatch=branch), solver, (), probe, branch)
    return query.status == "unsat"


def _language_agreement(script: smt.Script, mismatch: smt.Term) -> smt.Term:
    """Negate the existence of an unmatched execution, not one assignment.

    The ordinary mismatch leaves the source choices free for SAT and
    binds the responding choices locally. On replay a function can make
    the languages equal only if no source choices witness a mismatch.
    Keep the response quantifiers and all enabledness conditions intact.
    """
    choices = script.quantified_choice_dependencies((mismatch,))
    if not choices:
        return smt.not_(mismatch)
    ranges = (test for c in choices for test in BoundedChoice(c, script.quantified_choice_bound(c)).range_constraints())
    return smt.not_(smt.exists(choices, smt.and_(mismatch, *ranges)))


def _forced_on_input(problem, solver, budget, fixed_input, claim, limit_ms=None):
    """Require UNSAT for every way to refute the claim on this input."""
    alternative = MismatchBranch("refute_on_input", smt.and_(fixed_input, smt.not_(claim)))
    check = _query_obligation(replace(problem, semantic_mismatch=alternative), solver, (), budget,
                              alternative, check_limit_ms=limit_ms)
    return check.status == "unsat"


def _replayed_error_side(problem, solver, budget, fixed_input):
    """Classify an established mismatch only if its direction is forced.

    The candidate model can pick a favorable function interpretation.
    Try to refute each error-only versus success-only claim afresh,
    retaining just the same input and independently established facts.
    """
    flags = problem.witness_errors
    if not flags or not smt.model_flags(flags):
        return None
    for side, status in zip(("before", "after"), flags, strict=True):
        if status == smt.FALSE:
            continue
        if _forced_on_input(problem, solver, budget, fixed_input, status, limit_ms=250):
            return side
    return None


def _replay_witness(problem, solver, requested, budget, *, ground_hint=None):
    """Prove a concrete input distinguishes the plans for every interpretation.

    An abstract model only suggests the input. Leave every admissible
    function graph possible on the second check. Preserve comparisons
    without pinning nonliteral input ranks relative to function results.
    """
    binary64 = problem.can_check_disjointness
    if not (problem.abstract_udf or problem.abstract_text or binary64):
        return None
    if (problem.semantic_mismatch is None or problem.omitted_text_error or problem.abstract_integral_average
            or problem.list_parameters
            or isinstance(problem.witness, _ProvenInputs) or callable(requested)):
        return None
    if not binary64 and (problem.semantic_mode is not None or problem.disjointness_blocker is not None):
        return None

    def concrete(cell):
        return (family(cell.type) in {"int", "bool", "date", "string"} or is_decimal_type(cell.type)
                or (binary64 and cell.type == "Double"))

    if not all(concrete(p) for p in problem.parameters.values()):
        return None
    # An opaque atom has no decoding to a database value. NULL does.
    # Restrict only candidate discovery. _input_constraints pins each
    # null flag on replay and leaves the hidden payload unconstrained.
    nulls = []
    for rows in problem.witness.values():
        for row in rows:
            for cell in row.cells.values():
                if cell.type in OPAQUE_INPUT_TYPES and cell.is_null != smt.FALSE:
                    nulls.append(cell.is_null)
                elif not concrete(cell):
                    return None
    inputs = problem.witness_values()
    if not set(requested).issubset(inputs):
        return None
    mismatch = problem.semantic_mismatch
    # In binary64 mode the negation of the universal difference is too
    # weak for replay. It can miss an agreeing pair among other outcomes.
    blocker = problem.disjointness_blocker if binary64 else _language_agreement(problem.script, mismatch.predicate)
    guard = problem.soundness_exclusion.predicate if problem.soundness_exclusion is not None else smt.FALSE
    search = MismatchBranch("candidate_input", smt.and_(mismatch.predicate, smt.not_(guard), *nulls))
    if search.predicate == smt.FALSE:
        return None

    def find_input(probe):
        return _query_obligation(replace(problem, semantic_mismatch=probe), solver, inputs, budget, probe)

    def candidates():
        if ground_hint is not None:
            facts = floating.replay_facts(problem.binary64_primitives)
            probe = MismatchBranch("single_double_input", smt.and_(search.predicate, facts, ground_hint))
            candidate = find_input(probe)
            if candidate.status == "sat":
                yield candidate, facts
            return
        hint = _literal_text_candidate(problem)
        if hint is not None:
            candidate = find_input(MismatchBranch("literal_input", smt.and_(search.predicate, hint)))
            if candidate.status == "sat":
                yield candidate, smt.TRUE
        if binary64 and (pair := _double_pair_candidate(problem)) is not None:
            facts = floating.replay_facts(problem.binary64_primitives)
            # Try one simple schedule for discovery only. Zero selects
            # the unswapped visit, a single flush epoch and left folds.
            # All guards still apply and replay frees every choice.
            choices = problem.script.quantified_choice_dependencies((search.predicate,))
            probe = smt.and_(search.predicate, facts, pair, *(smt.eq(c, smt.ZERO) for c in choices))
            candidate = find_input(MismatchBranch("double_pair_input", probe))
            if candidate.status == "sat":
                yield candidate, facts
        # A SAT mismatch may just reflect two different schedules. Check
        # whether any input can pass replay before sampling more models.
        if _disjoint_replay_impossible(problem, solver, budget):
            return
        # MIN and MAX can disagree on signed-zero or NaN payloads while
        # sharing a possible outcome. Prefer small finite inputs for pure
        # bit comparisons before looking for an arbitrary mismatch.
        if binary64 and not problem.binary64_primitives and any(
                c.type == "Double" for rows in problem.witness.values() for row in rows for c in row.cells.values()):
            small = _small_numeric_candidate(problem, include_zero=False)
            candidate = find_input(MismatchBranch("finite_input", smt.and_(search.predicate, small)))
            if candidate.status == "sat":
                yield candidate, smt.TRUE
        candidate = find_input(search)
        if candidate.status != "sat":
            return
        yield candidate, smt.TRUE
        # A change in the payload of a NULL or an absent row does not
        # change the database. Require the chosen payload to be observable
        # in this search only. Replay still pins just the decoded input.
        visible = {cell.value: smt.and_(row.present, smt.not_(cell.is_null))
                   for rows in problem.witness.values() for row in rows for cell in row.cells.values()}
        visible.update((cell.value, smt.not_(cell.is_null)) for cell in problem.parameters.values())
        change = problem.script.alternate_literal_comparison(mismatch.predicate, candidate.values, visible=visible)
        if change != smt.FALSE:
            candidate = find_input(MismatchBranch("alternate_input", smt.and_(search.predicate, change)))
            if candidate.status == "sat":
                yield candidate, smt.TRUE
        if binary64 and problem.binary64_primitives:
            facts = floating.replay_facts(problem.binary64_primitives)
            probe = smt.and_(search.predicate, facts)
            # Welford reduces two copies to zero but one copy to NaN.
            # Independent orders of different values can give a spurious
            # first candidate. Try duplicates without constraining replay.
            if {"div", "sqrt"} <= dict(problem.binary64_primitives).keys():
                repeated = _repeated_numeric_candidate(problem)
                if repeated is not None:
                    small = _small_numeric_candidate(problem, include_zero=False)
                    candidate = find_input(MismatchBranch("repeated_input", smt.and_(probe, small, repeated)))
                    if candidate.status == "sat":
                        yield candidate, facts
            # Zero can separate predicates such as x+y > 0 and x*y > 0.
            # Bound inputs can also require keys outside the sample.
            for include_zero in (False, True):
                hint = _small_numeric_candidate(problem, include_zero=include_zero)
                candidate = find_input(MismatchBranch("binary64_input", smt.and_(probe, hint)))
                if candidate.status != "unsat" or hint == smt.TRUE:
                    break
            else:
                candidate = find_input(MismatchBranch("binary64_input", probe))
            if candidate.status == "sat":
                yield candidate, facts

    for candidate, facts in candidates():
        if _text_witness_error(problem, candidate.values):
            continue
        # Retain only the input and independently established primitive
        # facts. Never copy a function result or schedule from the model.
        fixed_input = smt.and_(facts, _input_constraints(problem, candidate.values))
        agreement = MismatchBranch("agreement_on_candidate", smt.and_(fixed_input, smt.or_(guard, blocker)))
        check = _query_obligation(replace(problem, semantic_mismatch=agreement), solver, (), budget, agreement)
        if check.status == "unsat":
            side = _replayed_error_side(problem, solver, budget, fixed_input)
            phase = "disjoint_outcomes" if binary64 else "function_independent"
            if facts != smt.TRUE:
                phase = "binary64_ground_replay"
            return replace(candidate, phase=phase, witness_error_side=side)
        if check.status != "sat":
            break
    return None


def _can_sample_rows(problem: Problem) -> bool:
    return (problem.semantic_mismatch is not None and bool(problem.mismatch_branches)
            and not problem.requires_replay and not problem.list_parameters
            and not problem.uses_structural_reduction and not isinstance(problem.witness, _ProvenInputs)
            and sum(map(len, problem.witness.values())) <= 256)


def _bit_candidates(problem: Problem) -> Iterator[MismatchBranch]:
    """Try low bits and complementary masks before solving mixed Int and BV constraints."""
    if not problem.script.bit_operands or not _can_sample_rows(problem):
        return
    fields = [cell for rows in problem.witness.values() if rows for cell in rows[0].cells.values()]
    fields.extend(problem.parameters.values())
    involved = problem.script.bit_inputs(cell.value for cell in fields)
    masks = {}
    for cell in fields:
        if cell.value in involved and (bounds := integer_bounds(cell.type)) is not None:
            low, high = bounds
            masks[cell.value] = -1 if low < 0 else high - 1
    if not masks:
        return
    # Leave unrelated keys, predicates and NULL flags free. Each probe
    # retains the original mismatch and only restricts its inputs.
    absent = [smt.not_(row.present) for rows in problem.witness.values() for row in rows[1:]]
    for phase in (None, 0, 1):
        pins = []
        for i, (term, mask) in enumerate(masks.items()):
            value = 1 if phase is None else (mask if i % 2 == phase else 0)
            pins.append(smt.eq(term, smt.int_value(value)))
        yield MismatchBranch("bit_input", smt.and_(problem.semantic_mismatch.predicate, *absent, *pins))


def _single_row_candidate(problem: Problem) -> MismatchBranch | None:
    """Restrict the original mismatch to at most one row in each table.

    Keep the complete model, including its choices, keys and parameters.
    SAT is a witness at the requested bound. UNSAT says nothing about
    databases with more rows and must never discharge an obligation.
    """
    mismatch = problem.semantic_mismatch
    if (not _can_sample_rows(problem)
            or not any(len(rows) >= 4 for rows in problem.witness.values())
            or not smt.has_parallel_divisions(mismatch.predicate)):
        return None
    absent = [smt.not_(row.present) for rows in problem.witness.values() for row in rows[1:]]
    return MismatchBranch("single_row_candidate", smt.and_(mismatch.predicate, *absent))


def _schedule_residual(
    problem: Problem, solver: str | Path, budget: _SolverBudget,
) -> tuple[MismatchBranch, ...] | None:
    """Return exact remaining branches, () for equality or None for fallback."""
    if not problem.sufficient_proofs:
        return None
    remaining = budget.remaining_ms()
    # A caller requesting a long deadline may be checking a larger bound.
    # Leave at least half the time for exact fallback even then.
    allowance = 10000 if remaining is None else min(30000, remaining // 2)
    if allowance < 1:
        return None
    probe = _SolverBudget.start(allowance)

    def discharged(branch: MismatchBranch) -> bool:
        return branch.predicate == smt.FALSE or _query_obligation(problem, solver, (), probe, branch).status == "unsat"

    # A guessed execution or pairing can fail even on identical plans.
    # Only a complete proof succeeds. Never combine partial proofs.
    for proof in problem.sufficient_proofs:
        if all(discharged(b) for b in proof.checks):
            if proof.abstract_residual is not None and discharged(proof.abstract_residual):
                return ()
            return proof.residual
    return None


def _abstract_mismatch_reason(problem: Problem) -> str:
    """A SAT model does not identify which abstraction is responsible."""
    if problem.disjointness_blocker is not None and not problem.can_check_disjointness:
        return "outcome replay requires an explicit binary64 model"
    if problem.omitted_text_error:
        return "a common text-size error in an omitted buffered result could mask this mismatch"
    sources = []
    if problem.abstract_udf:
        sources.append("uninterpreted function or opaque input")
    if problem.abstract_text:
        sources.append("byte-string function")
    if problem.semantic_mode is not None:
        sources.append("binary64 primitive or visitation/flush order")
    if problem.abstract_integral_average:
        sources.append("integral AVG rounding")
    if len(sources) > 1:
        return f"possible mismatch under multiple abstractions ({', '.join(sources)}). Exact replay is required"
    if problem.abstract_udf:
        return "uninterpreted function or opaque input admits a mismatch requiring exact replay"
    if problem.abstract_text:
        return "byte-string function abstraction admits a mismatch; exact replay is required"
    if problem.semantic_mode is not None:
        return ("binary64 primitive abstraction or visitation/flush order admits a mismatch; "
                "the all-schedules sufficient proof is inconclusive")
    assert problem.abstract_integral_average
    return "the abstract integral AVG carrier admits a possible mismatch; exact binary64 replay is required"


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
    if problem.requires_replay:
        exact_requested = ()
    elif problem.script.bounded_text_inputs:
        exact_requested = values_with_text_inputs

    def check_mismatch(candidate: Problem, branch: MismatchBranch | None, limit: int | None = None) -> SolverQuery:
        # A model's error side is meaningful for exact witnesses.
        # Abstract replay checks the direction independently.
        return _query_obligation(candidate, solver, exact_requested, budget, branch, limit,
                                 witness_errors=problem.witness_errors)

    def classify_exact(query: SolverQuery) -> SolverQuery:
        if query.status != "sat":
            return query
        if problem.requires_replay:
            witness = _replay_witness(problem, solver, requested, budget)
            if witness is not None:
                return witness
            return SolverQuery("unknown", {}, _abstract_mismatch_reason(problem), "abstract")
        if problem.script.bounded_text_inputs and (reason := _text_witness_error(problem, query.values)):
            return SolverQuery("unknown", {}, reason, "abstract")
        return query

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
            if problem.requires_replay:
                # Replay rules out every exclusion on the proposed input,
                # including exclusions that depend on the unknown function.
                witness = _replay_witness(problem, solver, requested, budget)
                if witness is not None:
                    return witness
            elif problem.semantic_mismatch is not None:
                in_domain = smt.and_(problem.semantic_mismatch.predicate, smt.not_(problem.soundness_exclusion.predicate))
                if in_domain != smt.FALSE:
                    branch = MismatchBranch("in_domain_mismatch", in_domain)
                    witness = check_mismatch(replace(problem, semantic_mismatch=branch), branch)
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

    # A single contributing row can expose a changed AVG argument before
    # the solver explores permutations and merge trees. Only a successful
    # disjointness replay at the full requested bound can settle the pair.
    if (requested and problem.can_check_disjointness and not isinstance(problem.witness, _ProvenInputs)
            and {"div", "from_Uint64"} <= dict(problem.binary64_primitives).keys()):
        hint = _single_double_candidate(problem)
        remaining = budget.remaining_ms()
        allowance = 2000 if remaining is None else min(2000, remaining // 3)
        if hint is not None and allowance:
            witness = _replay_witness(problem, solver, requested, _SolverBudget.start(allowance), ground_hint=hint)
            if witness is not None:
                return witness

    # Keep both the optional search and model extraction inside a short
    # deadline. Even a solver that ignores its SMT timeout cannot consume
    # the process grace period at the expense of the unrestricted query.
    candidates = list(_bit_candidates(problem)) if requested else []
    if requested and (single := _single_row_candidate(problem)) is not None:
        candidates.append(single)
    if candidates:
        remaining = budget.remaining_ms()
        allowance = 500 if remaining is None else min(500, remaining // 5)
        search_budget = _SolverBudget.start(allowance) if allowance else None
        for candidate in candidates:
            if search_budget is None or search_budget.remaining_ms() == 0:
                break
            probe = _query_obligation(
                replace(problem, semantic_mismatch=candidate), solver, exact_requested,
                search_budget, candidate, witness_errors=problem.witness_errors,
            )
            if probe.status == "sat" and probe.values and budget.remaining_ms() != 0:
                return classify_exact(probe)

    portfolio = problem.preferred_branches
    residual = _schedule_residual(problem, solver, budget)
    if residual is not None:
        if not residual:
            return SolverQuery("unsat", {}, phase="all_schedules")
        # All admission conditions have been proved on the original inputs.
        # Use the normal exact-branch protocol for SAT and model extraction.
        portfolio = residual
    if portfolio is None:
        branches = problem.mismatch_branches
        if branches is None:
            return classify_exact(check_mismatch(problem, None))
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
        canonical = check_mismatch(problem, problem.semantic_mismatch, canonical_limit)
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
        query = check_mismatch(problem, branch)
        if query.status == "sat":
            if branch.witness_error_side:
                query = replace(query, witness_error_side=branch.witness_error_side)
            return classify_exact(query)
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
    confirm_input: Callable[[Mapping[str, bool | int | str]], smt.Term] | None = None,
) -> Iterator[SolverQuery]:
    """Raw predicate checks under a separate deadline, without proof classification.

    Iteration can stop after an inconclusive prerequisite. Replacing the marked
    obligation preserves the database/model constraints, not the mismatch.
    Request diagnostic symbols alongside the inputs to observe the same
    satisfying assignment. Neither the problem nor its verdict is modified.
    For a text abstraction the caller can require a second, universal
    check of a predicate on the proposed input under the same deadline.
    """
    if confirm_input is not None and (not include_inputs or problem.list_parameters
                                      or replace(problem, abstract_text=False).requires_replay):
        raise VerificationError("expected a replayable diagnostic with scalar inputs")

    def requested(remaining):
        return (problem.witness_values(remaining) if include_inputs else ()) + extra_values

    budget = _SolverBudget.start(timeout_ms)
    for branch in branches:
        diagnostic = replace(problem, semantic_mismatch=branch)
        answer = _query_obligation(diagnostic, solver, requested if include_inputs or extra_values else (), budget, branch)
        if confirm_input is not None and answer.status == "sat":
            values = answer.values
            if _text_witness_error(problem, values) or not _forced_on_input(
                    problem, solver, budget, _input_constraints(problem, values), confirm_input(values)):
                answer = SolverQuery("unknown", {}, "diagnostic is not established on the decoded input")
        yield answer


def _query_obligation(
    problem: Problem,
    solver: str | Path,
    requested: tuple[smt.Term, ...] | Callable[[int | None], Iterable[smt.Term]],
    budget: _SolverBudget,
    branch: MismatchBranch | None,
    check_limit_ms: int | None = None,
    *,
    witness_errors: tuple[smt.Term, smt.Term] | None = None,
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

    # Read the status of the same model as the witness rows. An exact
    # directional branch already supplies it without extra SMT terms.
    flags = ()
    if witness_errors and (branch is None or branch.witness_error_side is None):
        flags = smt.model_flags(witness_errors)
    if not requested and not flags:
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
        problem.formula(requested + flags, timeout_ms=timeout_ms)
        if branch is None
        else problem.branch_formula(
            branch,
            requested + flags,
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
    side = None
    if flags:
        before, after = (values.pop(flag.name, None) for flag in flags)
        if before is True and after is False:
            side = "before"
        elif before is False and after is True:
            side = "after"
    return SolverQuery("sat", values, witness_error_side=side)


def solve(
    problem: Problem,
    solver: str | Path,
    row_bound: RowBound | None = None,
    timeout_ms: int | None = None,
) -> Result:
    row_bound = problem.checked_bound(row_bound)
    # Even a constant query with no input columns may have status flags
    # to read on SAT. Abstract function replay needs the input terms alone.
    defer_witness = (problem.list_parameters or isinstance(problem.witness, _ProvenInputs)
                     or (problem.witness_errors is not None and not (problem.abstract_udf or problem.abstract_text)))
    requested = problem.witness_values if defer_witness else problem.witness_values()
    query = query_solver(problem, solver, requested, timeout_ms)
    if query.status == "unsat":
        if problem.semantic_mode is not None and problem.uses_structural_reduction:
            return Result("VERIFIED_BOUNDED", row_bound, input_semantic_mode=problem.semantic_mode)
        return Result("VERIFIED_BOUNDED", row_bound, semantic_mode=problem.semantic_mode)
    if query.status == "unknown":
        if (query.phase == "model" and not problem.requires_replay
                and not problem.list_parameters and not problem.script.bounded_text_inputs):
            return Result("COUNTEREXAMPLE", row_bound, reason=query.reason)
        return Result("UNKNOWN", row_bound, reason=query.reason, semantic_mode=problem.semantic_mode,
                      in_domain_proof_method=query.in_domain_proof_method)
    if query.status != "sat":
        raise SolverError(f"unexpected solver status {query.status!r}")

    disjoint = query.phase in ("disjoint_outcomes", "binary64_ground_replay")
    try:
        inputs = decode_model_inputs(problem, query.values, binary64_bits=disjoint)
    except ListWitnessError as error:
        return Result("UNKNOWN", row_bound, reason=str(error), semantic_mode=problem.semantic_mode)
    if disjoint:
        return Result("COUNTEREXAMPLE", row_bound, witness_method=query.phase,
                      witness_error_side=query.witness_error_side, input_semantic_mode=problem.semantic_mode, **inputs)
    method = "function_independent" if query.phase == "function_independent" else None
    return Result("COUNTEREXAMPLE", row_bound, witness_error_side=query.witness_error_side,
                  witness_method=method, **inputs)


def _text_witness_error(problem, values):
    literals = problem.script.string_literals
    for present, is_null, value, limit in problem.script.bounded_text_inputs:
        if term_value(present, values) and not term_value(is_null, values):
            text = decode_string_atom(term_value(value, values), literals)
            if len(text.encode("utf-8")) > limit:
                return "string order representative exceeds its input byte limit; no concrete witness established"
    return None


def decode_model_inputs(problem: Problem, values: Mapping[str, bool | int | str], *,
                        binary64_bits: bool = False) -> dict[str, Any]:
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
    result = {"witness": decode_witness(problem.witness, values, strings, binary64_bits=binary64_bits)}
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
    *,
    binary64_bits: bool = False,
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
                    if family(cell.type) == "string":
                        decoded[name] = decode_string_atom(raw_value, string_literals)
                    elif binary64_bits and cell.type == "Double":
                        if type(raw_value) is not int or not 0 <= raw_value < 1 << 64:
                            raise SolverError("expected an unsigned 64-bit Double payload")
                        decoded[name] = {"bits": f"{raw_value:016x}"}
                    else:
                        decoded[name] = raw_value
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
