"""The contract shared by plan builders, the solver and verdict reporting.

Only a comparison can produce a verdict. A structural method discharges the
semantic mismatch alone. An exclusion is a separate obligation, even when
the mismatch is already false. A lifted check retains its SMT mismatch.
"""

from __future__ import annotations

from dataclasses import InitVar, dataclass, field, replace
from types import MappingProxyType
from typing import Any, Iterable, Iterator, Literal, Mapping, get_args

from . import smt, smt_render
from .bounds import RowBound, as_table_bounds, bound_json, default_rows
from .dq_hash import RoutingEvidence
from .errors import RelationError, VerificationError
from .evidence import Evidence, Step
from .ir import BINARY64_SEMANTIC_MODE
from .list_parameters import ListParameter, prepare_witnesses
from .methods import Method, ReportMethod, WitnessMethod
from .outcomes import FamilyMismatch, MismatchBranch, ScheduleProof
from .database import Database, InputCatalog, WitnessRow
from .rows import RelationFamily
from .scalar import Encoder, Value
from .stages import TASKS
from .witness_policy import ModelSemantics, WitnessCheck, scalar_separation


@dataclass(frozen=True, slots=True)
class _LazyInputs(Mapping[str, tuple[WitnessRow, ...]]):
    """Keep inputs accessible to diagnostics after a proof discharges the mismatch."""

    catalog: InputCatalog
    row_bound: RowBound
    script: smt.Script
    _rows: Mapping[str, tuple[WitnessRow, ...]] | None = field(init=False, default=None, compare=False)

    @property
    def pending(self) -> bool:
        return self._rows is None

    def __getitem__(self, table: str) -> tuple[WitnessRow, ...]:
        # No table slots are needed for UNSAT. Materializing slots on demand
        # still goes through Database's ordinary allocation and resource checks.
        rows = self._rows
        if rows is None:
            try:
                with self.script._realize_declared_domain():
                    rows = Database(self.catalog, self.row_bound, self.script).witness
            except (RelationError, smt.SmtError) as error:
                raise VerificationError(str(error)) from error
            object.__setattr__(self, "_rows", rows)
        return rows[table]

    def __iter__(self) -> Iterator[str]:
        return (t.name for t in self.catalog.tables if t.derived_from is None)

    def __len__(self) -> int:
        return sum(t.derived_from is None for t in self.catalog.tables)


def outcome_equality_metadata(input_mode: str) -> dict[str, str]:
    """Keep the input's scalar interpretation separate from the theorem proved."""
    return {"proof_obligation": "outcome_language_equality", "input_semantic_mode": input_mode}


@dataclass(frozen=True, slots=True)
class _ProofScope:
    """Everything the solver may use to justify a verdict, bound to one script."""

    script: smt.Script
    witness: Mapping[str, tuple[WitnessRow, ...]]
    row_bound: RowBound
    target: FamilyMismatch | MismatchBranch
    method: Method | None = None
    solver_row_bound: int | None = None
    compared_terminal_inputs: bool = False
    soundness_exclusions: tuple[MismatchBranch, ...] = ()
    parameters: Mapping[str, Value] = field(default_factory=dict)
    list_parameters: Mapping[str, ListParameter] = field(default_factory=dict)
    model: ModelSemantics = ModelSemantics()
    witness_check: WitnessCheck = field(init=False)
    semantic_mismatch: MismatchBranch = field(init=False)
    soundness_exclusion: MismatchBranch | None = field(init=False, default=None)
    logical_results: InitVar[tuple[RelationFamily, RelationFamily] | None] = None
    scalar_separation: smt.Term | None = field(init=False, default=None)

    def __post_init__(self, logical_results):
        exclusions = tuple(self.soundness_exclusions)
        if isinstance(self.target, FamilyMismatch):
            goal = MismatchBranch("semantic_mismatch", self.target.counterexample)
        elif isinstance(self.target, MismatchBranch):
            if exclusions or self.method is not None or self.compared_terminal_inputs:
                raise VerificationError("a diagnostic problem must contain exactly one predicate")
            goal = self.target
        else:
            raise VerificationError("a bounded check needs a comparison or a diagnostic predicate")
        object.__setattr__(self, "semantic_mismatch", goal)
        self._check_reduction()

        object.__setattr__(self, "soundness_exclusions", exclusions)
        if exclusions:
            if any(not isinstance(b, MismatchBranch) or b.witness_error_side is not None for b in exclusions):
                raise VerificationError("an exclusion cannot certify a witness")
            predicate = smt.or_(*(branch.predicate for branch in exclusions))
            object.__setattr__(self, "soundness_exclusion", MismatchBranch("bounded_model_domain", predicate))
        if not isinstance(self.witness, (_LazyInputs, MappingProxyType)):
            rows = {name: tuple(slots) for name, slots in self.witness.items()}
            object.__setattr__(self, "witness", MappingProxyType(rows))
        object.__setattr__(self, "parameters", MappingProxyType(dict(self.parameters)))
        object.__setattr__(self, "list_parameters", MappingProxyType(dict(self.list_parameters)))
        overlap_test = isinstance(self.target, FamilyMismatch) and self.target.disjointness_blocker is not None
        check = self.model.witness_check(overlap_test=overlap_test, lists=bool(self.list_parameters))
        object.__setattr__(self, "witness_check", check)
        if (logical_results is not None and isinstance(self.target, FamilyMismatch) and self.method is None
                and not self.list_parameters and self.model.routes is None
                and check in (WitnessCheck.DIRECT, WitnessCheck.FUNCTIONS)):
            predicate = scalar_separation(logical_results, exclusions, goal.predicate)
            object.__setattr__(self, "scalar_separation", predicate)

    def _check_reduction(self) -> None:
        maximum = default_rows(self.row_bound)
        if self.method is not None and not isinstance(self.method, Method):
            raise VerificationError("only a comparison can carry a checked proof method")
        support = self.method.support_rows if self.method is not None else None
        if self.solver_row_bound is not None:
            if type(self.solver_row_bound) is not int or not 0 < self.solver_row_bound < maximum:
                raise VerificationError("a reduced check needs a strictly smaller positive row bound")
            if support is None and self.method is not Method.GUARDED:
                raise VerificationError("a smaller SMT problem requires a lifting argument")
        if support is not None and self.solver_row_bound != support:
            raise VerificationError(f"this reduction must check exactly {support} row slots per table")
        if self.method is Method.JOIN_SUPPORT and self.soundness_exclusions:
            raise VerificationError("join support requires total row expressions")
        if self.method is not None and support is None and self.semantic_mismatch.predicate != smt.FALSE:
            raise VerificationError("a structural certificate must discharge the semantic mismatch")


@dataclass(frozen=True, slots=True, kw_only=True)
class Problem:
    """A fixed check with its reporting context.

    Builders may add observation metadata. No copy can independently replace
    the script, the alternatives, the exclusions or the evidence for replay.
    """

    _scope: _ProofScope = field(repr=False)
    observation_kind: str | None = None
    equivalence_condition: Mapping[str, Any] | None = None
    evidence: Evidence | None = field(default=None, repr=False)

    def __post_init__(self):
        if self.evidence is not None:
            self.evidence.require_scope(self)

    def record(self, pairs, conclusion: Step, *, anchor=None, reduced_inputs=False) -> Problem:
        """Seal the proof trace after the builder has chosen its actual inputs."""
        return replace(self, evidence=Evidence(self, pairs, anchor, conclusion, reduced_inputs=reduced_inputs))

    @property
    def compared_terminal_inputs(self) -> bool:
        return self._scope.compared_terminal_inputs

    @property
    def script(self) -> smt.Script:
        return self._scope.script

    @property
    def witness(self) -> Mapping[str, tuple[WitnessRow, ...]]:
        return self._scope.witness

    @property
    def parameters(self) -> Mapping[str, Value]:
        return self._scope.parameters

    @property
    def list_parameters(self) -> Mapping[str, ListParameter]:
        return self._scope.list_parameters

    @property
    def row_bound(self) -> RowBound:
        return self._scope.row_bound

    @property
    def solver_row_bound(self) -> int | None:
        return self._scope.solver_row_bound

    @property
    def method(self) -> Method | None:
        return self._scope.method

    @property
    def model(self) -> ModelSemantics:
        return self._scope.model

    @property
    def semantic_mode(self) -> str | None:
        return self.model.semantic_mode

    @property
    def witness_check(self) -> WitnessCheck:
        return self._scope.witness_check

    @property
    def soundness_exclusions(self) -> tuple[MismatchBranch, ...]:
        return self._scope.soundness_exclusions

    @property
    def soundness_exclusion(self) -> MismatchBranch | None:
        return self._scope.soundness_exclusion

    @property
    def semantic_mismatch(self) -> MismatchBranch:
        return self._scope.semantic_mismatch

    @property
    def scalar_separation(self) -> smt.Term | None:
        """A witness-only condition bound to the complete pair and all guard sites."""
        return self._scope.scalar_separation

    def accepts_witness(self, method: WitnessMethod | None) -> bool:
        """Only the admitted alternative may justify a witness outside the ordinary domain."""
        return (self.witness_check.accepts(method) or
                self.scalar_separation is not None and WitnessCheck.OPTIONAL_COUNT.accepts(method))

    @property
    def diagnostic_only(self) -> bool:
        return isinstance(self._scope.target, MismatchBranch)

    @property
    def comparison(self) -> FamilyMismatch | None:
        target = self._scope.target
        return target if isinstance(target, FamilyMismatch) else None

    @property
    def mismatch_branches(self) -> tuple[MismatchBranch, ...] | None:
        family = self.comparison
        return family.branches if family is not None else None

    @property
    def preferred_branches(self) -> tuple[MismatchBranch, ...] | None:
        family = self.comparison
        return family.preferred_branches if family is not None else None

    @property
    def sufficient_proofs(self) -> tuple[ScheduleProof, ...]:
        family = self.comparison
        return family.sufficient_proofs if family is not None else ()

    @property
    def witness_errors(self) -> tuple[smt.Term, smt.Term] | None:
        family = self.comparison
        return family.witness_errors if family is not None else None

    @property
    def disjointness_blocker(self) -> smt.Term | None:
        family = self.comparison
        return family.disjointness_blocker if family is not None else None

    @property
    def proof_method(self) -> str | None:
        """Stable report identifier. Proof decisions use the typed method."""
        return None if self.method is None else self.method.code

    @property
    def semantic_proof(self) -> bool:
        """The result comparison is discharged. Check the domain separately."""
        return self.method is not None and self.method.support_rows is None

    @property
    def unconditional_certificate(self) -> bool:
        return self.semantic_proof and self.soundness_exclusion is None

    def require_comparison(self) -> None:
        if self.diagnostic_only:
            raise VerificationError("a diagnostic search has no equivalence verdict")

    def require_original_domain(self) -> None:
        self.require_comparison()
        if self.script.restricted:
            raise VerificationError(
                "comparison has extra assumptions. Use query_solver for diagnostics "
                "or replay_input on a fresh comparison for a fixed witness"
            )

    def probe(self, branch: MismatchBranch) -> Problem:
        """A temporary predicate on this database cannot inherit its proof."""
        if not isinstance(branch, MismatchBranch):
            raise VerificationError("a diagnostic needs one predicate")
        return Problem(_scope=_ProofScope(
            self.script, self.witness, self.row_bound, branch, model=self.model,
            parameters=self.parameters, list_parameters=self.list_parameters,
        ))

    def candidate_predicate(self, *hints: smt.Term) -> smt.Term:
        """A search hint may narrow the in-domain mismatch, never replace it."""
        self.require_comparison()
        excluded = self.soundness_exclusion
        allowed = smt.not_(excluded.predicate) if excluded is not None else smt.TRUE
        return smt.and_(self.semantic_mismatch.predicate, allowed, *hints)

    def check_bound(self, requested: RowBound | None) -> None:
        """A caller may repeat the domain, never relabel the result."""
        if requested is not None:
            default_rows(requested)
            if requested != self.row_bound:
                raise VerificationError("solver row bound or input restrictions differ from the constructed problem")

    @property
    def requires_replay(self) -> bool:
        """A satisfying mismatch alone cannot establish a counterexample."""
        return self.witness_check is not WitnessCheck.DIRECT

    @property
    def can_confirm_scalar_input(self) -> bool:
        """A diagnostic can recheck one scalar input with arbitrary text functions."""
        return (not self.list_parameters and not self.model.abstract_udf
                and self.witness_check in (WitnessCheck.DIRECT, WitnessCheck.FUNCTIONS))

    @property
    def can_check_disjointness(self) -> bool:
        return self.semantic_mode == BINARY64_SEMANTIC_MODE and self.disjointness_blocker is not None

    @property
    def uses_structural_reduction(self) -> bool:
        # A certificate can match choices on the two sides. In particular,
        # identical programs can both have two different rounded results.
        # Lifting bag equality through a common sort can also match peers.
        return self.method is not None or self.compared_terminal_inputs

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
        if self.diagnostic_only:
            return self.branch_formula(self.semantic_mismatch, values, timeout_ms)
        text = self._render(None, values, timeout_ms)
        if self.semantic_mode is not None and self.uses_structural_reduction:
            # The residual formula alone cannot audit the structural step.
            return "; Structural reduction for outcome language equality.\n" + text
        return text

    def obligations(self) -> Iterator[MismatchBranch]:
        """All branches authorized for rendering on this script."""
        yield self.semantic_mismatch
        if self.soundness_exclusion is not None:
            yield self.soundness_exclusion
        yield from self.soundness_exclusions
        yield from self.mismatch_branches or ()
        yield from self.preferred_branches or ()
        for proof in self.sufficient_proofs:
            yield from proof.obligations

    def branch_formula(
        self,
        branch: MismatchBranch,
        values: Iterable[smt.ModelValue] = (),
        timeout_ms: int | None = None,
        *,
        progress: smt_render.Progress | None = None,
    ) -> str:
        if not any(branch is candidate for candidate in self.obligations()):
            raise VerificationError("solver branch does not belong to this problem")
        return self._render(branch.predicate, values, timeout_ms, progress)

    def _render(self, predicate: smt.Term | None, values: Iterable[smt.ModelValue], timeout_ms: int | None,
                progress: smt_render.Progress | None = None) -> str:
        try:
            # Requesting values may itself allocate the previously unused inputs.
            projection = tuple(values)
            if isinstance(self.witness, _LazyInputs) and self.witness.pending:
                return self.script.preview(predicate, projection, timeout_ms, progress=progress)
            if predicate is None:
                return self.script.render(projection, timeout_ms)
            return self.script.render_branch(predicate, projection, timeout_ms, progress=progress)
        except smt.SmtError as error:
            raise VerificationError(str(error)) from error


ResultStatus = Literal["VERIFIED_BOUNDED", "VERIFIED_BOUNDED_CONDITIONAL", "COUNTEREXAMPLE", "UNKNOWN",
                       "WITNESS_NOT_REPRODUCED"]


@dataclass(frozen=True, slots=True)
class Result:
    """The public conclusion about one bounded comparison, after replay."""

    status: ResultStatus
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
    witness_routing: str | None = None
    observation_kind: str | None = None

    def __post_init__(self):
        default_rows(self.row_bound)
        if type(self.task_bound) is not int or self.task_bound != TASKS:
            raise VerificationError("a verdict must use the modeled task bound")
        if self.status not in get_args(ResultStatus):
            raise VerificationError("unknown comparison verdict")
        if self.observation_kind not in (None, "bag", "sequence"):
            raise VerificationError("unknown replay observation")
        if any(m not in (None, BINARY64_SEMANTIC_MODE) for m in (self.semantic_mode, self.input_semantic_mode)):
            raise VerificationError("unknown comparison semantics")
        if self.semantic_mode is not None and self.input_semantic_mode is not None:
            raise VerificationError("a verdict must identify a single comparison semantics")
        if self.in_domain_proof_method is not None and (
            self.status != "UNKNOWN" or self.in_domain_proof_method not in (Method.GUARDED.code, ReportMethod.SMT.code)
        ):
            raise VerificationError("an in-domain proof can only qualify an unresolved comparison")
        if self.witness is None:
            if self.status == "COUNTEREXAMPLE" and not self.reason:
                raise VerificationError("a missing witness needs an explanation")
            if any(field is not None for field in (
                self.parameters, self.parameter_types, self.witness_error_side, self.witness_method, self.witness_routing,
            )):
                raise VerificationError("witness metadata requires a decoded input")
            return
        if self.status != "COUNTEREXAMPLE":
            raise VerificationError("only a counterexample may contain a witness")
        domain = as_table_bounds(self.row_bound)
        if (not isinstance(self.witness, Mapping) or any(
                not isinstance(rows, list) or len(rows) > domain.caps.get(name, domain.default)
                for name, rows in self.witness.items())):
            raise VerificationError("witness rows must fit the declared table bounds")
        if self.witness_error_side not in (None, "before", "after"):
            raise VerificationError("unknown witness error side")
        replay = next((m for m in WitnessMethod if m.code == self.witness_method), None)
        if self.witness_method is not None and replay is None:
            raise VerificationError("unknown witness method")
        if replay is WitnessMethod.SCALAR_SEPARATION and (
                self.witness_error_side is not None or self.witness_routing is not None):
            raise VerificationError("a scalar separation cannot identify an error or use staged routing")
        if self.witness_routing is not None and self.witness_routing not in {r.value for r in RoutingEvidence}:
            raise VerificationError("unknown witness routing")
        if replay and self.witness_routing == RoutingEvidence.SYMBOLIC.value:
            raise VerificationError("replayed witnesses must survive arbitrary ungrounded task choices")
        if WitnessCheck.DISJOINT.accepts(replay) != (self.input_semantic_mode is not None):
            raise VerificationError("disjoint outcome evidence requires the binary64 outcome comparison")
        if self.parameter_types is not None and (
            self.parameters is None or self.parameters.keys() != self.parameter_types.keys()
        ):
            raise VerificationError("witness parameter types do not match the input")

    def to_json(self) -> dict[str, Any]:
        result: dict[str, Any] = {
            "status": self.status,
            **bound_json(self.row_bound),
            "task_bound": self.task_bound,
        }
        if self.observation_kind is not None:
            result["observation_kind"] = self.observation_kind
        if self.witness is not None:
            result["witness"] = self.witness
            if self.witness_method is not None:
                result["witness_method"] = self.witness_method
            if self.witness_routing is not None:
                result["witness_routing"] = self.witness_routing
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


def diagnostic_problem(database: Database, scalar: Encoder, branch: MismatchBranch) -> Problem:
    """Search for a predicate on the given inputs, without an equivalence claim."""
    if database.script is not scalar.script:
        raise VerificationError("database and scalar encoder must share one script")
    if not isinstance(branch, MismatchBranch):
        raise VerificationError("a diagnostic needs one predicate")
    scalar.constrain_text_inputs(database.witness)
    scalar.script.assert_obligation(branch.predicate)
    return Problem(_scope=_ProofScope(
        scalar.script, database.witness, database.row_bound, branch, model=ModelSemantics.encoded(database, scalar),
        parameters=scalar.parameters, list_parameters=scalar.list_parameters,
    ))


def certified_problem(catalog: InputCatalog, row_bound: RowBound, scalar: Encoder, method: Method) -> Problem:
    inputs = _LazyInputs(catalog, row_bound, scalar.script)
    return discharged_problem(scalar.script, inputs, method, scalar.semantic_mode, row_bound,
                              parameters=scalar.parameters, list_parameters=scalar.list_parameters)


def discharged_mismatch(method: Method) -> FamilyMismatch:
    """Keep the semantic disjunct false, regardless of outstanding exclusions."""
    branch = MismatchBranch(method.code, smt.FALSE)
    return FamilyMismatch((branch,), preferred_branches=(branch,))


def discharged_problem(script, witness, method: Method, semantic_mode, row_bound, *,
                       parameters=None, list_parameters=None) -> Problem:
    """Only call after a checked structural proof has ruled out every mismatch."""
    return assemble_problem(script, witness, discharged_mismatch(method), [], row_bound=row_bound, method=method,
                            parameters=parameters, list_parameters=list_parameters,
                            model=ModelSemantics(semantic_mode=semantic_mode))


def assemble_problem(
    script: smt.Script,
    witness: Mapping[str, tuple[WitnessRow, ...]],
    mismatch: FamilyMismatch,
    soundness_exclusions: Iterable[MismatchBranch],
    *,
    row_bound: RowBound,
    method: Method | None = None,
    solver_row_bound: int | None = None,
    compared_terminal_inputs: bool = False,
    model: ModelSemantics = ModelSemantics(),
    logical_results: tuple[RelationFamily, RelationFamily] | None = None,
    parameters: Mapping[str, Value] | None = None,
    list_parameters: Mapping[str, ListParameter] | None = None,
) -> Problem:
    if not isinstance(mismatch, FamilyMismatch):
        raise VerificationError("a comparison needs the complete mismatch")
    problem = Problem(_scope=_ProofScope(
        script, witness, row_bound, mismatch, method=method, solver_row_bound=solver_row_bound,
        compared_terminal_inputs=compared_terminal_inputs,
        logical_results=logical_results,
        soundness_exclusions=tuple(soundness_exclusions),
        model=model,
        parameters={} if parameters is None else parameters,
        list_parameters={} if list_parameters is None else list_parameters,
    ))
    # Preserve the canonical term identity when no additional check is needed.
    domain = problem.soundness_exclusion
    goal = problem.semantic_mismatch.predicate
    script.assert_obligation(goal if domain is None else smt.or_(goal, domain.predicate))
    return problem
