"""Public entry points for building and checking bounded RBO comparisons."""

from __future__ import annotations

from dataclasses import dataclass, replace
from enum import Enum, auto
from pathlib import Path
from typing import Any, Callable, Mapping, TypeAlias

from . import admission, evaluation, join_lifting, logical_scalar, smt, terminal_order, unwrap_guard
from .admission import ValidatedPair, native_context_requirement
from .analysis import AnalysisError, analyze_validated
from .bounds import RowBound, at_most_rows, default_rows, validate_domain
from .comparison_proofs import FamilyComparison
from .database import Database
from .deadline import construction_deadline
from .errors import ObservationSchemaMismatch, RelationError, SchemaMismatch, SolverError, VerificationError
from .evaluation import BoundaryObserver, INTEGRAL_AVG_EXCLUSION
from .evidence import Step, step
from .family_comparison import compare_families, endpoint_bag_mismatch, family_mismatch
from .input_binding import TableData, TablePins
from .ir import (
    NativeContextBoundary, NativeWindowProgram, ResultObservation, Snapshot, plan_node_inputs,
)
from .logical_proofs import LogicalComparison
from .methods import Method
from .native_context import NativeContextCheck
from .outcomes import FamilyMismatch, Side
from .problem import (
    Problem, Result, certified_problem, discharged_mismatch, discharged_problem, outcome_equality_metadata,
)
from .row_lifting import bag_shape, single_row_shape
from .rows import NodeObserver, RelationFamily
from .scalar import Encoder as ScalarEncoder
from .stages import EdgeObserver, StageError
from .smt_process import SolverQuery
from .solver import query_diagnostic_obligations, query_solver, replay_input, solve, solve_observed
from .witness import decode_model_inputs, decode_parameters, decode_string_atom, decode_witness, term_value

__all__ = [
    "Problem", "Result", "SolverQuery", "VerificationError", "SchemaMismatch", "ObservationSchemaMismatch",
    "WindowBoundError", "SolverError", "build_problem", "build_transformation_pair_problem",
    "build_transformation_prefix_problem", "native_context_requirement", "solve", "replay_input",
    "replay_transformation_input", "query_solver",
    "query_diagnostic_obligations", "decode_model_inputs", "decode_parameters", "decode_string_atom",
    "decode_witness", "term_value", "outcome_equality_metadata", "INTEGRAL_AVG_EXCLUSION",
]


class WindowBoundError(VerificationError):
    """Keep the original validated pair when a window reduction exceeds its bound."""

    def __init__(self, reason, before, after):
        super().__init__(reason)
        self.before = before
        self.after = after


ComparisonObserver: TypeAlias = Callable[[FamilyComparison], None]


class _Scope(Enum):
    ENDPOINT = auto()          # Initial against staged Final
    TRANSFORMATION = auto()    # Independent choices, original query observation
    DIRECT = auto()            # Prefix diagnostics and kernel cross-checks


class _Strategy(Enum):
    AUTO = auto()
    STRUCTURAL = auto()
    EXPLICIT = auto()

    @classmethod
    def select(cls, structural_only: bool, explicit_rows: bool) -> _Strategy:
        if structural_only and explicit_rows:
            raise VerificationError("a structural-only check cannot evaluate explicit rows")
        if structural_only:
            return cls.STRUCTURAL
        return cls.EXPLICIT if explicit_rows else cls.AUTO


@dataclass(frozen=True, slots=True)
class _Observers:
    before_node: NodeObserver | None = None
    after_node: NodeObserver | None = None
    after_edge: EdgeObserver | None = None
    boundary: BoundaryObserver | None = None
    comparison: ComparisonObserver | None = None

    @property
    def active(self) -> bool:
        return any(f is not None for f in (
            self.before_node, self.after_node, self.after_edge, self.boundary, self.comparison,
        ))


@dataclass(frozen=True, slots=True)
class _Request:
    """The admitted roots and original theorem stay fixed throughout a check."""

    sources: tuple[Snapshot, Snapshot]  # Before normalization or terminal stripping.
    roots: ValidatedPair
    bound: RowBound
    timeout_ms: int | None
    scope: _Scope
    strategy: _Strategy
    observers: _Observers = _Observers()
    ordered: bool | None = None  # None defers to the Initial observation.
    physical: bool = False
    native_prover: NativeContextCheck | None = None
    anchor: Snapshot | ResultObservation | None = None

    def record(self, problem: Problem, check: Step, *, reduced_inputs=False) -> Problem:
        return problem.record((self.sources,), check, anchor=self.anchor, reduced_inputs=reduced_inputs)

    @property
    def originals(self) -> tuple[Snapshot, Snapshot]:
        return self.roots[0].snapshot, self.roots[1].snapshot

    @property
    def transformation(self) -> bool:
        return self.scope is _Scope.TRANSFORMATION

    @property
    def can_reduce(self) -> bool:
        # Observers must see the actual roots, including their choices and errors.
        return self.strategy is not _Strategy.EXPLICIT and not self.observers.active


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
    admission.check_boundary_roles(before, after)
    strategy = _Strategy.select(structural_only, explicit_rows)
    observers = _Observers(before_node_observer, after_node_observer, after_edge_observer,
                           boundary_observer, comparison_observer)
    return _build_problem(_Request(
        (before, after), admission.admit_pair(before, after, row_bound),
        row_bound, timeout_ms, _Scope.ENDPOINT, strategy, observers,
        ordered=False if before.unordered_result else None, physical=use_physical_congruence,
    ))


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
    return _build_problem(_Request(
        (before, after), admission.admit_pair(before, after, row_bound),
        row_bound, timeout_ms, _Scope.DIRECT, _Strategy.EXPLICIT,
        ordered=False if before.unordered_result else None,
    ))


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
    return _build_problem(_Request(
        (before, after), admission.admit_pair(before, after, row_bound),
        row_bound, timeout_ms, _Scope.DIRECT, _Strategy.EXPLICIT,
        _Observers(boundary=boundary_observer), ordered=False if before.unordered_result else None,
    ))


def _transformation_inputs(before, after, observation_snapshot, row_bound):
    # A thin interface fixes the observation. A full initial plan can
    # supply it during execution if it is already the left comparison root.
    anchor = None
    left, right, original = admission.validate_transformation(before, after, observation_snapshot, row_bound)
    roots = left, right
    if isinstance(original, ResultObservation):
        ordered = original.ordered
    elif original is left:
        ordered = False if before.unordered_result else None
    elif bag_shape(original.snapshot, plain_only=True) is not None:
        ordered = False
    else:
        anchor, ordered = original, None
    return roots, ordered, anchor


def _anchor_order(anchor):
    try:
        return analyze_validated(anchor).logical_result_ordered()
    except AnalysisError as error:
        raise VerificationError(str(error)) from error


def replay_transformation_input(
    before: Snapshot,
    after: Snapshot,
    row_bound: RowBound,
    solver: str | Path,
    tables: TableData,
    parameters: Mapping[str, Any] | None = None,
    *,
    observation_snapshot: Snapshot | ResultObservation,
    timeout_ms: int | None = None,
    construction_timeout_ms: int | None = None,
) -> Result:
    """Check one concrete database on the original logical pair.

    Specialization and pinning use the same validated assignments. The
    resulting restricted comparison can only replay this database.
    """
    if any(not isinstance(s, Snapshot) or s.stage_graph is not None for s in (before, after)):
        raise VerificationError("early witness replay requires two logical plans")
    with construction_deadline(construction_timeout_ms):
        roots, ordered, anchor = _transformation_inputs(before, after, observation_snapshot, row_bound)
        if anchor is not None:
            ordered = _anchor_order(anchor)
        request = _Request((before, after), roots, row_bound, timeout_ms, _Scope.TRANSFORMATION,
                           _Strategy.EXPLICIT, ordered=ordered, anchor=observation_snapshot)
        problem = _build_problem(request, fixed=_FixedInput(tables, parameters))
    if problem is None or problem.proof_method or not problem.script.restricted:
        raise VerificationError("fixed input requires a restricted explicit comparison")
    result, _ = solve_observed(problem, solver, (), timeout_ms, fixed_input=True)
    return replace(result, observation_kind=problem.observation_kind)


@dataclass(frozen=True, slots=True)
class _FixedInput:
    tables: TableData
    parameters: Mapping[str, Any] | None


def build_transformation_pair_problem(
    before: Snapshot | NativeWindowProgram,
    after: Snapshot | NativeWindowProgram,
    row_bound: RowBound,
    timeout_ms: int | None = None,
    *,
    observation_snapshot: Snapshot | ResultObservation,
    boundary_observer: BoundaryObserver | None = None,
    comparison_observer: ComparisonObserver | None = None,
    native_context_prover: NativeContextCheck | None = None,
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
    A comparison observer sees only that explicit, normalized pair.
    A native_context_prover must be bound to the exact snapshots returned
    by the adapter. Only the adapter can check the original archive details.
    """
    if comparison_observer is not None and not explicit_rows:
        raise VerificationError("a transformation comparison observer requires explicit rows")
    if isinstance(before, NativeWindowProgram) or isinstance(after, NativeWindowProgram):
        validate_domain(row_bound, before.tables)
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
        problem = replace(problem, observation_kind="sequence")
        return problem.record(((before, after),), step(method.code), anchor=observation_snapshot)
    strategy = _Strategy.select(structural_only, explicit_rows)
    if explicit_rows or boundary_observer is not None:
        native_context_prover = None
        native_boundaries = ()
    if native_context_prover is not None:
        if not isinstance(native_context_prover, NativeContextCheck):
            raise VerificationError("a native proof requires a NativeContextCheck for this pair")
        native_context_prover.require_pair(before, after)
    if required_native_context is not None and native_context_prover is None and not native_boundaries:
        raise VerificationError(f"native boundary requires a contextual proof: {required_native_context}")

    roots, ordered, anchor = _transformation_inputs(before, after, observation_snapshot, row_bound)

    if required_native_context is not None or (native_context_prover is not None and anchor is not None):
        # Contextual equality proves both observations. Try it before computing
        # the order of a separate anchor. Context-only IR must stop on a miss.
        kind = "bag_and_sequence" if ordered is None else ("sequence" if ordered else "bag")
        problem = _native_context_problem(roots[0].snapshot, roots[1].snapshot, row_bound, timeout_ms,
                                          native_context_prover, kind, native_boundaries)
        if problem is not None:
            return problem.record(((before, after),), step(problem.method.code), anchor=observation_snapshot)
        if required_native_context is not None:
            if structural_only:
                return None
            raise VerificationError(f"native contexts differ: {required_native_context}")
        native_context_prover = None
    if anchor is not None:
        ordered = _anchor_order(anchor)
    return _build_problem(_Request(
        (before, after), roots, row_bound, timeout_ms, _Scope.TRANSFORMATION, strategy,
        _Observers(boundary=boundary_observer, comparison=comparison_observer),
        ordered=ordered, native_prover=native_context_prover,
        anchor=observation_snapshot,
    ))


@dataclass(frozen=True, slots=True)
class _Inputs:
    """The actual roots or the inputs of a checked common terminal."""

    plans: ValidatedPair
    ordered: bool | None
    logical: LogicalComparison | None = None
    endpoint_terminal: bool = False

    @property
    def terminals(self):
        return self.logical.terminals if self.logical is not None else None


def _select_inputs(request: _Request) -> _Inputs:
    # Algebraic rewrites assume total reads. Singleton SMT checks both
    # the empty and nonempty cases, covering open and first-batch errors.
    if request.can_reduce and not any(s.has_scan_error for s in request.originals):
        if request.transformation:
            logical = LogicalComparison(request.roots, request.bound, request.ordered)
            return _Inputs(logical.inputs, logical.input_order, logical)
        if request.scope is _Scope.ENDPOINT and request.ordered is None:
            certificate = terminal_order.certify(*request.roots)
            if certificate is not None:
                return _Inputs((certificate.before, certificate.after), False, endpoint_terminal=True)
    return _Inputs(request.roots, request.ordered)


def _try_certificate(request: _Request, inputs: _Inputs, scalar: ScalarEncoder) -> Problem | None:
    """Only self-contained proofs may return before evaluating the plans."""
    left, right = inputs.plans
    if request.physical:
        from .physical_congruence import endpoint_proof
        if (checked := endpoint_proof(left, right, request.bound)) is not None:
            if inputs.endpoint_terminal:
                checked = step("common_terminal_order", (checked,))
            return request.record(certified_problem(left.snapshot, request.bound, scalar, Method.PHYSICAL), checked)
    if inputs.logical is not None and (proof := inputs.logical.prove_algebra()) is not None:
        problem = certified_problem(left.snapshot, request.bound, scalar, proof.method)
        return request.record(replace(problem, observation_kind=proof.observation), proof.check)
    if request.native_prover is not None:
        observation = "bag" if request.ordered is False else "sequence"
        if request.ordered is None and inputs.terminals is None:
            observation = "bag_and_sequence"
        problem = _native_context_problem(*request.originals, request.bound, request.timeout_ms,
                                          request.native_prover, observation)
        if problem is not None:
            return request.record(problem, step(problem.method.code))
    if inputs.logical is not None and (proof := inputs.logical.prove_layout()) is not None:
        problem = certified_problem(request.originals[0], request.bound, scalar, proof.method)
        return request.record(replace(problem, observation_kind=proof.observation), proof.check)
    return None


@dataclass(frozen=True, slots=True)
class _Singleton:
    """Each input row contributes independently under the same checked suffix."""

    method: Method
    folded: Snapshot | None = None  # Logical counterpart of a staged endpoint.
    check: Step | None = None

    rows = 1


_Reduction = _Singleton | join_lifting.JoinSupport | logical_scalar.GuardReduction | unwrap_guard.UnwrapReduction


def _row_reduction(request: _Request, inputs: _Inputs) -> _Reduction | None:
    maximum = default_rows(request.bound)
    if not request.can_reduce or maximum <= 1:
        return None
    if request.transformation:
        # Check the original roots. Terminal stripping alone can hide a
        # changed comparator, offset or top count. Fallible reads have
        # no algebraic inputs. The singleton still checks the original
        # scan with and without a row, including its exact error trigger.
        before, after = request.originals
        allow_bag = inputs.terminals is None and inputs.ordered is not True
        shape = single_row_shape(before, allow_bag=allow_bag)
        if shape is not None and shape == single_row_shape(after):
            return _Singleton(shape.method)
        if inputs.logical is not None and (unwrap := unwrap_guard.guard_reduction(inputs.logical)):
            return unwrap
        if maximum > 2 and inputs.logical is not None:
            if allow_bag and (support := join_lifting.certify(request.roots, request.bound)) is not None:
                return support
            guard = inputs.logical.guard_reduction()
            if guard is not None and guard.rows < maximum:
                return guard
    if request.physical and inputs.logical is None and not inputs.endpoint_terminal and inputs.ordered is not True:
        from .physical_congruence import single_row_endpoint
        singleton = single_row_endpoint(*inputs.plans, request.bound)
        if singleton is not None:
            return _Singleton(*singleton)
    return None


def _evaluate_pair(request: _Request, inputs: _Inputs, reduction: _Reduction | None,
                   state: evaluation.Evaluation) -> tuple[RelationFamily, RelationFamily]:
    observers = request.observers
    logical = request.transformation and all(p.snapshot.stage_graph is None for p in inputs.plans)
    complete = inputs.terminals is None or all(not t.start and t.limit is None for t in inputs.terminals)
    # A zero Take can suppress a comparison entirely. A positive blocking
    # sort still consumes the filter even if its output page is empty.
    demand = logical and (complete or all(map(logical_scalar.preserves_filter_demand, request.originals)))

    def evaluate(index: int, side: Side, node_observer, edge_observer=None) -> RelationFamily:
        original = request.originals[index]
        # Removing a safe probe can move a failure onto a page. A reduced
        # guard check must prove that it preserves the prefix on this side.
        preserve_page = reduction is None or (
            isinstance(reduction, logical_scalar.GuardReduction) and reduction.preserves_page(side))
        return state.boundary(
            inputs.plans[index], side, node_observer, edge_observer,
            choice_scope=side if request.transformation else None,
            model_scalar_demand=demand, complete_output=complete,
            # A reduced database may fit a page that the original one
            # can overflow. Use the original selectors on unreduced rows.
            returned_unwraps=logical_scalar.returned_unwraps(original) if logical and reduction is None else None,
            page_source=original if logical and preserve_page else None,
            # A global lookup has one shared error. Deleting probe rows cannot
            # make an empty page nonempty, even in a reduced guard check.
            global_page_source=original if logical and not complete else None,
        )

    left = evaluate(0, "before", observers.before_node)
    right = evaluate(1, "after", observers.after_node, observers.after_edge)
    if observers.boundary is not None:
        observers.boundary("before", left)
        observers.boundary("after", right)
    return left, right


def _compare_rows(
    request: _Request, inputs: _Inputs, reduction: _Reduction | None, state: evaluation.Evaluation,
    families: tuple[RelationFamily, RelationFamily], ordered: bool | None,
) -> tuple[FamilyMismatch, Method | None] | None:
    """A reduced guard database can only answer the exact sites it covers."""
    scalar = state.scalar
    if isinstance(reduction, unwrap_guard.UnwrapReduction):
        if not reduction.covers(state.domain_exclusions()):
            return None
        return discharged_mismatch(Method.GUARDED), Method.GUARDED
    if isinstance(reduction, logical_scalar.GuardReduction):
        if ordered is not False or not reduction.covers(state.domain_exclusions()):
            raise VerificationError("reduced scalar guard obligations differ from the proved sites")
        return discharged_mismatch(Method.GUARDED), Method.GUARDED
    if request.observers.comparison is not None:
        comparison = compare_families(*families, scalar, observed_order=ordered)
        request.observers.comparison(comparison)
        return comparison.mismatch, None

    method = reduction.method if reduction is not None else None
    if isinstance(reduction, join_lifting.JoinSupport):
        # The multiplicity proof covers deterministic total bags only.
        # Fall back to the original bound if the interpreter sees more.
        if ordered or state.domain_exclusions() or not reduction.covers(families):
            return None
    if method is None and inputs.logical is not None and ordered is not None:
        rule = inputs.logical.in_domain_method(families, state.exclusions, ordered)
        if rule is not None:
            # Only the semantic disjunct is discharged. All domain exclusions
            # still go to the solver, including those from text expressions.
            return discharged_mismatch(rule), rule

    terminals = inputs.terminals
    if terminals is not None:
        if terminals[0].order != terminals[1].order:
            mismatch = terminal_order.complete_order_mismatch(terminals, families, scalar)
            if mismatch is not None:
                return mismatch, method
        sliced = terminal_order.observed_slices(terminals, families)
        if sliced is None:
            return None
        families = sliced
    if (request.can_reduce and not inputs.endpoint_terminal and
            (ordered is None or (request.transformation and ordered is False))):
        mismatch = endpoint_bag_mismatch(*families, scalar)
        if mismatch is not None:
            return mismatch, method
    return family_mismatch(*families, scalar, observed_order=ordered), method


def _encode_rows(request: _Request, inputs: _Inputs, scalar: ScalarEncoder,
                 fixed: _FixedInput | None = None) -> Problem | None:
    reduction = _row_reduction(request, inputs)
    bound = request.bound if reduction is None else at_most_rows(request.bound, reduction.rows)
    # Keep the reference layout for kernel checks and node or boundary
    # diagnostics. A rewrite comparison observes the final matrix alone,
    # including the very same key compaction as the explicit check.
    if request.transformation:
        compact = request.observers.boundary is None
    else:
        compact = request.scope is _Scope.ENDPOINT and not request.observers.active
    database = Database(inputs.plans[0].snapshot, bound, scalar.script, logical_key_compaction=compact)
    if fixed is not None:
        if request.strategy is not _Strategy.EXPLICIT or reduction is not None or inputs.terminals is not None:
            raise VerificationError("fixed inputs require the original explicit comparison")
        pins = TablePins.check(database.witness, fixed.tables, binary64=scalar.binary64 is not None)
        pins.specialize(database, request.originals)
    state = evaluation.Evaluation(database, scalar)
    families = _evaluate_pair(request, inputs, reduction, state)
    ordered = families[0].sequence if request.transformation and inputs.ordered is None else inputs.ordered
    compared = _compare_rows(request, inputs, reduction, state, families, ordered)
    if compared is None:
        return None
    mismatch, method = compared
    # Only complete logical result pairs can support the optional scalar
    # witness rule. No partial result, reduced database or stage boundary.
    full_logical = (request.transformation and method is None and not request.observers.active
                    and all(s.stage_graph is None for s in request.originals))
    if full_logical and inputs.terminals is not None:
        left, right = inputs.terminals
        full_logical = (left.order == right.order
                        and terminal_order.complete_result(left, families[0])
                        and terminal_order.complete_result(right, families[1]))
    problem = state.finish(mismatch, request.bound, method=method,
                           logical_results=families if full_logical else None,
                           compared_terminal_inputs=inputs.terminals is not None,
                           solver_row_bound=reduction.rows if reduction is not None else None)
    if request.scope is _Scope.ENDPOINT and inputs.ordered is None and families[0].sequence:
        # family_mismatch observes the Initial sequence. Preserve it for
        # witness search, including keys hidden from the final projection.
        problem = replace(problem, observation_kind="sequence")
    if request.transformation:
        sequence = ordered or (inputs.terminals is not None and inputs.logical.ordered)
        problem = replace(problem, observation_kind="sequence" if sequence else "bag")
    elif isinstance(reduction, _Singleton) and reduction.folded is not None:
        from .row_lifting import function_condition
        problem = replace(problem, equivalence_condition=function_condition(request.originals[0], reduction.folded))
    children = ()
    if (isinstance(reduction, (_Singleton, join_lifting.JoinSupport, unwrap_guard.UnwrapReduction))
            and reduction.check is not None):
        children = (reduction.check,)
    check = step(method.code if method else "symbolic_rows", children)
    if inputs.terminals is not None:
        check = step("compare_terminal_inputs", (check,))
    if inputs.endpoint_terminal:
        check = step("common_terminal_order", (check,))
    result = request.record(problem, check, reduced_inputs=inputs.endpoint_terminal)
    if fixed is not None:
        pins.bind(result, fixed.parameters)
    return result


def _build_problem(request: _Request, *, fixed: _FixedInput | None = None) -> Problem | None:
    """Select a checked proof, then construct the exact residual if needed."""
    try:
        inputs = _select_inputs(request)
        scalar = evaluation.shared_encoder(smt.Script(request.timeout_ms), tuple(p.snapshot for p in inputs.plans))
        if request.can_reduce and (certificate := _try_certificate(request, inputs, scalar)) is not None:
            return certificate
        if request.strategy is _Strategy.STRUCTURAL:
            return None
        problem = _encode_rows(request, inputs, scalar, fixed)
        if problem is not None:
            return problem
        # The terminal slice could not be reconstructed. Retry once with the
        # original validated roots and a fresh script, retaining no assumptions.
        original = _Inputs(request.roots, request.ordered)
        scalar = evaluation.shared_encoder(smt.Script(request.timeout_ms), request.originals)
        problem = _encode_rows(request, original, scalar, fixed)
        if problem is None:
            raise VerificationError("an explicit comparison cannot leave an unresolved terminal slice")
        return problem
    except (AnalysisError, RelationError, StageError, smt.SmtError) as error:
        raise VerificationError(str(error)) from error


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
    if before.has_scan_error or after.has_scan_error:
        return None
    method = prover() if prover is not None and _same_native_shape(before, after) else None
    if method is None:
        from . import grouped_join
        if not boundaries or not grouped_join.matches(before, after, boundaries, row_bound):
            return None
        method = Method.GROUPED_JOIN
    script = smt.Script(timeout_ms)
    scalar = evaluation.shared_encoder(script, (before, after))
    problem = certified_problem(before, row_bound, scalar, method)
    return replace(problem, observation_kind=observation)
