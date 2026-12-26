"""The contract shared by plan builders, the solver and verdict reporting.

Only a comparison can produce a verdict. A structural method discharges the
semantic mismatch alone. An exclusion is a separate obligation, even when
the mismatch is already false. A lifted check retains its SMT mismatch.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from functools import cached_property
from types import MappingProxyType
from typing import Any, Iterable, Iterator, Literal, Mapping, get_args

from . import floating, smt
from .bounds import RowBound, bound_json, default_rows
from .errors import RelationError, VerificationError
from .ir import BINARY64_SEMANTIC_MODE
from .list_parameters import ListParameter, prepare_witnesses
from .methods import Method, ReportMethod, WitnessMethod
from .outcomes import FamilyMismatch, MismatchBranch, ScheduleProof
from .database import Database, InputCatalog, WitnessRow
from .scalar import Encoder, Value
from .stages import TASKS


class _LazyInputs(Mapping[str, tuple[WitnessRow, ...]]):
    """Keep inputs accessible to diagnostics after a proof discharges the mismatch."""

    def __init__(self, catalog: InputCatalog, row_bound: RowBound, script: smt.Script):
        self.catalog = catalog
        self.row_bound = row_bound
        self.script = script

    @cached_property
    def rows(self) -> Mapping[str, tuple[WitnessRow, ...]]:
        # No table slots are needed for UNSAT. Materializing slots on demand
        # still goes through Database's ordinary allocation and resource checks.
        try:
            with self.script._realize_declared_domain():
                return Database(self.catalog, self.row_bound, self.script).witness
        except RelationError as error:
            raise VerificationError(str(error)) from error

    def __getitem__(self, table: str) -> tuple[WitnessRow, ...]:
        return self.rows[table]

    def __iter__(self) -> Iterator[str]:
        return (t.name for t in self.catalog.tables if t.derived_from is None)

    def __len__(self) -> int:
        return sum(t.derived_from is None for t in self.catalog.tables)


def outcome_equality_metadata(input_mode: str) -> dict[str, str]:
    """Keep the input's scalar interpretation separate from the theorem proved."""
    return {"proof_obligation": "outcome_language_equality", "input_semantic_mode": input_mode}


@dataclass(frozen=True, slots=True)
class _ProofScope:
    """One script, its declared input domain and any argument for using fewer slots.

    An ordinary copy of a Problem can add reporting metadata. It cannot
    change the size or kind of the comparison that was actually built.
    """

    script: smt.Script
    row_bound: RowBound | None
    method: Method | None = None
    solver_row_bound: int | None = None
    diagnostic_only: bool = False

    def __post_init__(self):
        maximum = default_rows(self.row_bound) if self.row_bound is not None else 0
        if self.solver_row_bound is not None:
            if type(self.solver_row_bound) is not int or not 0 < self.solver_row_bound < maximum:
                raise VerificationError("a reduced check needs a strictly smaller positive row bound")
            if self.method not in (Method.SINGLE_ROW_BAG, Method.SINGLE_ROW_ORDERED, Method.GUARDED):
                raise VerificationError("a smaller SMT problem requires a lifting argument")
        if self.method is None:
            return
        if not isinstance(self.method, Method) or self.diagnostic_only:
            raise VerificationError("only a comparison can carry a checked proof method")
        if self.row_bound is None:
            raise VerificationError("a proof method needs a bounded comparison")
        if self.method.needs_singleton_check and self.solver_row_bound != 1:
            raise VerificationError("a singleton reduction must check exactly one row slot")


@dataclass(frozen=True, slots=True)
class Problem:
    script: smt.Script
    witness: Mapping[str, tuple[WitnessRow, ...]]
    # Semantic obligation: one canonical mismatch and its exact decomposition.
    mismatch_branches: tuple[MismatchBranch, ...] | None = None
    semantic_mismatch: MismatchBranch | None = None
    # Model-domain obligation: rule out every exclusion before semantics.
    soundness_exclusion: MismatchBranch | None = field(init=False, default=None)
    soundness_exclusions: tuple[MismatchBranch, ...] = ()
    # Optional exact stable portfolio that replaces the canonical-first probe.
    preferred_branches: tuple[MismatchBranch, ...] | None = None
    semantic_mode: str | None = None
    abstract_integral_average: bool = False
    abstract_udf: bool = False
    abstract_text: bool = False
    observation_kind: str | None = None
    parameters: Mapping[str, Value] = field(default_factory=dict)
    list_parameters: Mapping[str, ListParameter] = field(default_factory=dict)
    sufficient_proofs: tuple[ScheduleProof, ...] = ()
    compared_terminal_inputs: bool = False
    equivalence_condition: Mapping[str, Any] | None = None
    witness_errors: tuple[smt.Term, smt.Term] | None = None
    # A certified buffered result can still fail on both sides. Leaving it
    # out preserves UNSAT, but a witness must account for its shared error.
    omitted_text_error: bool = False
    # Separate replay obligation for a fixed concrete input in binary64 mode.
    disjointness_blocker: smt.Term | None = None
    binary64_primitives: floating.Primitives = ()
    # Only low-level solver protocol tests construct an unscoped problem.
    _scope: _ProofScope | None = field(default=None, repr=False)

    def __post_init__(self):
        # The solver sees the disjunction of exactly the exclusions we report.
        # Derive it once, so callers cannot replace one without the other.
        if self.soundness_exclusions:
            predicate = smt.or_(*(branch.predicate for branch in self.soundness_exclusions))
            object.__setattr__(self, "soundness_exclusion", MismatchBranch("bounded_model_domain", predicate))
        if self._scope is not None and self._scope.script is not self.script:
            raise VerificationError("the comparison scope belongs to a different SMT script")
        if self.diagnostic_only and (self.semantic_mismatch is None or self.mismatch_branches is not None
                                     or self.preferred_branches is not None or self.soundness_exclusions
                                     or self.sufficient_proofs):
            raise VerificationError("a diagnostic problem must contain exactly one predicate")
        if self.method is not None:
            if self.semantic_mismatch is None:
                raise VerificationError("a proof method needs a bounded comparison")
            if self.semantic_proof and self.semantic_mismatch.predicate != smt.FALSE:
                raise VerificationError("a structural certificate must discharge the semantic mismatch")
        object.__setattr__(self, "parameters", MappingProxyType(dict(self.parameters)))
        object.__setattr__(self, "list_parameters", MappingProxyType(dict(self.list_parameters)))

    @property
    def row_bound(self) -> RowBound | None:
        return self._scope.row_bound if self._scope is not None else None

    @property
    def solver_row_bound(self) -> int | None:
        return self._scope.solver_row_bound if self._scope is not None else None

    @property
    def method(self) -> Method | None:
        return self._scope.method if self._scope is not None else None

    @property
    def diagnostic_only(self) -> bool:
        return self._scope is not None and self._scope.diagnostic_only

    @property
    def proof_method(self) -> str | None:
        """Stable report identifier. Proof decisions use the typed method."""
        return None if self.method is None else self.method.code

    @property
    def semantic_proof(self) -> bool:
        """The result comparison is discharged. Check the domain separately."""
        return self.method is not None and not self.method.needs_singleton_check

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
        return Problem(
            self.script, self.witness, semantic_mismatch=branch, semantic_mode=self.semantic_mode,
            _scope=_ProofScope(self.script, self.row_bound, diagnostic_only=True),
            parameters=self.parameters, list_parameters=self.list_parameters,
            abstract_text=self.abstract_text, abstract_udf=self.abstract_udf,
            abstract_integral_average=self.abstract_integral_average, omitted_text_error=self.omitted_text_error,
        )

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
    def _requires_nontext_replay(self) -> bool:
        return (self.omitted_text_error or self.abstract_udf
                or self.abstract_integral_average or self.semantic_mode is not None
                or self.disjointness_blocker is not None)

    @property
    def requires_replay(self) -> bool:
        """A satisfying mismatch alone cannot establish a counterexample."""
        return self.abstract_text or self._requires_nontext_replay

    @property
    def can_confirm_scalar_input(self) -> bool:
        """A diagnostic can recheck one scalar input with arbitrary text functions."""
        return not self.list_parameters and not self._requires_nontext_replay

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
        try:
            text = self.script.render(values, timeout_ms)
            if self.semantic_mode is not None and self.uses_structural_reduction:
                # The residual formula alone cannot audit the structural step.
                return "; Structural reduction for outcome language equality.\n" + text
            return text
        except smt.SmtError as error:
            raise VerificationError(str(error)) from error

    def obligations(self) -> Iterator[MismatchBranch]:
        """All branches authorized for rendering on this script."""
        if self.semantic_mismatch is not None:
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
    ) -> str:
        if not any(branch is candidate for candidate in self.obligations()):
            raise VerificationError("solver branch does not belong to this problem")
        try:
            return self.script.render_branch(
                branch.predicate,
                values,
                timeout_ms,
            )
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

    def __post_init__(self):
        default_rows(self.row_bound)
        if self.status not in get_args(ResultStatus):
            raise VerificationError("unknown comparison verdict")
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
                self.parameters, self.parameter_types, self.witness_error_side, self.witness_method,
            )):
                raise VerificationError("witness metadata requires a decoded input")
            return
        if self.status != "COUNTEREXAMPLE":
            raise VerificationError("only a counterexample may contain a witness")
        if self.witness_error_side not in (None, "before", "after"):
            raise VerificationError("unknown witness error side")
        if self.witness_method is not None and all(m.code != self.witness_method for m in WitnessMethod):
            raise VerificationError("unknown witness method")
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


def diagnostic_problem(database: Database, scalar: Encoder, branch: MismatchBranch) -> Problem:
    """Search for a predicate on the given inputs, without an equivalence claim."""
    if database.script is not scalar.script:
        raise VerificationError("database and scalar encoder must share one script")
    scalar.script.assert_obligation(branch.predicate)
    return Problem(
        scalar.script, database.witness, semantic_mismatch=branch, semantic_mode=scalar.semantic_mode,
        _scope=_ProofScope(scalar.script, database.row_bound, diagnostic_only=True),
        parameters=scalar.parameters, list_parameters=scalar.list_parameters,
        abstract_udf=scalar.uses_abstract_udf or database.has_abstract_inputs,
        abstract_text=bool(scalar.text_functions), abstract_integral_average=scalar.uses_abstract_integral_average,
    )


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
    return assemble_problem(script, witness, discharged_mismatch(method), [], semantic_mode,
                            row_bound=row_bound, method=method, parameters=parameters, list_parameters=list_parameters)


def assemble_problem(
    script: smt.Script,
    witness: Mapping[str, tuple[WitnessRow, ...]],
    mismatch: FamilyMismatch,
    soundness_exclusions: list[MismatchBranch],
    semantic_mode: str | None = None,
    *,
    row_bound: RowBound | None = None,
    method: Method | None = None,
    solver_row_bound: int | None = None,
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
    goal = MismatchBranch("semantic_mismatch", mismatch.counterexample)
    problem = Problem(
        script=script,
        witness=witness,
        _scope=_ProofScope(script, row_bound, method, solver_row_bound),
        mismatch_branches=mismatch.branches,
        semantic_mismatch=goal,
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
        parameters={} if parameters is None else parameters,
        list_parameters={} if list_parameters is None else list_parameters,
    )
    # Preserve the canonical term identity when no additional check is needed.
    domain = problem.soundness_exclusion
    script.assert_obligation(goal.predicate if domain is None else smt.or_(goal.predicate, domain.predicate))
    return problem
