"""Run one SMT-LIB obligation within a deadline and validate the solver protocol.

This layer has no authority to classify proof or witness evidence. A SAT
status belongs to a single predicate and can come from a diagnostic.
"""

from __future__ import annotations

import math
import os
import subprocess
import time
from dataclasses import dataclass
from enum import Enum
from pathlib import Path
from typing import Callable, Iterable, Literal, Mapping, TypeAlias

from . import smt, smt_dialog, smt_render
from .dq_hash import RoutingEvidence
from .errors import SolverError
from .list_parameters import ListWitnessError
from .methods import Method, ReportMethod, WitnessMethod
from .outcomes import MismatchBranch
from .problem import Problem


class ProcessDeadlineExceeded(RuntimeError):
    pass


class _Projection(Enum):
    CANDIDATE = "candidate"
    AFTER_SAT = "after_sat"
    INTERACTIVE = "interactive"


# Reserve the streaming protocol for wide inputs. Small checks, lazy
# projections and probes with separate time limits keep the batch path.
_WIDE_INPUT = 128


RequestedValues: TypeAlias = Iterable[smt.Term] | Callable[[int | None], Iterable[smt.Term]]


class QueryPhase(Enum):
    CHECK = "check"
    SAT_WITHOUT_MODEL = "model"
    DOMAIN = "soundness"
    UNCONFIRMED = "abstract"
    ALL_SCHEDULES = "all_schedules"


@dataclass(frozen=True, slots=True)
class SolverQuery:
    """Keep the original SAT check distinct from model extraction and replay."""

    status: Literal["sat", "unsat", "unknown"]
    values: Mapping[str, bool | int | str]
    reason: str | None = None
    evidence: QueryPhase | WitnessMethod = QueryPhase.CHECK
    witness_error_side: str | None = None
    in_domain: Method | ReportMethod | None = None
    routing: RoutingEvidence | None = None

    def __post_init__(self):
        if self.status not in ("sat", "unsat", "unknown"):
            raise SolverError(f"unknown solver status {self.status!r}")
        if self.routing is not None and (self.status != "sat" or not isinstance(self.routing, RoutingEvidence)):
            raise SolverError("only a SAT answer can carry routing evidence")
        if self.witness_error_side not in (None, "before", "after"):
            raise SolverError("invalid error side")
        if self.status != "sat" and (self.values or self.witness_error_side is not None):
            raise SolverError("only a SAT answer can carry witness values")
        if self.in_domain is not None and (
            self.evidence is not QueryPhase.DOMAIN or self.in_domain not in (Method.GUARDED, ReportMethod.SMT)
        ):
            raise SolverError("an in-domain proof requires an unresolved domain check")
        if isinstance(self.evidence, WitnessMethod):
            if self.status != "sat":
                raise SolverError("only a SAT answer can carry a replayed witness")
        elif self.evidence is QueryPhase.ALL_SCHEDULES:
            if self.status != "unsat":
                raise SolverError("a schedule proof requires UNSAT")
        elif not isinstance(self.evidence, QueryPhase):
            raise SolverError("unknown solver evidence")
        elif self.evidence is not QueryPhase.CHECK and self.status != "unknown":
            raise SolverError("an incomplete query cannot carry a completed answer")

    @property
    def phase(self) -> str:
        """Stable diagnostic label. The solver uses the typed evidence."""
        return self.evidence.code if isinstance(self.evidence, WitnessMethod) else self.evidence.value

    @property
    def in_domain_proof_method(self) -> str | None:
        return self.in_domain.code if self.in_domain is not None else None

    @classmethod
    def missing_model(cls, reason: str) -> SolverQuery:
        """An on-time SAT answer exists, but its projection is unavailable."""
        return cls("unknown", {}, reason, QueryPhase.SAT_WITHOUT_MODEL)


_PROCESS_TERMINATION_GRACE_SECONDS = 5.0


@dataclass(frozen=True, slots=True)
class SolverBudget:
    """A single deadline covers rendering, all solver checks and model extraction."""

    deadline: float | None

    @classmethod
    def start(cls, timeout_ms: int | None) -> SolverBudget:
        if timeout_ms is None:
            return cls(None)
        if type(timeout_ms) is not int or timeout_ms <= 0:
            raise SolverError("solver timeout must be a positive integer")
        return cls(time.monotonic() + timeout_ms / 1000.0)

    def remaining_ms(self) -> int | None:
        if self.deadline is None:
            return None
        remaining = self.deadline - time.monotonic()
        return 0 if remaining <= 0 else max(1, math.ceil(remaining * 1000.0))

    def share(self, parts: int, cap_ms: int, *, unbounded_ms: int | None = None) -> SolverBudget | None:
        """Allocate at most one part of the remaining budget to an optional check."""
        remaining = self.remaining_ms()
        if remaining is None:
            return self.start(unbounded_ms if unbounded_ms is not None else cap_ms)
        allowance = min(remaining // parts, cap_ms)
        if allowance < 1:
            return None
        # Rounding and time spent setting up a child cannot extend the parent.
        return SolverBudget(min(self.deadline, time.monotonic() + allowance / 1000.0))

    def process_timeout_seconds(
        self,
        solver_timeout_ms: int | None = None,
    ) -> float | None:
        global_timeout = None if self.deadline is None else max(0.0, self.deadline - time.monotonic())
        if solver_timeout_ms is None:
            return global_timeout
        # A local probe can get termination grace only within the outer budget.
        check_timeout = solver_timeout_ms / 1000.0 + _PROCESS_TERMINATION_GRACE_SECONDS
        return check_timeout if global_timeout is None else min(check_timeout, global_timeout)


def _execute(
    problem: Problem,
    solver: str | Path,
    budget: SolverBudget,
    branch: MismatchBranch,
    *,
    check_limit_ms: int | None = None,
    projection: tuple[smt.ModelValue, ...] = (),
    direct_smt: bool = False,
    interactive: bool = False,
) -> subprocess.CompletedProcess[str]:
    """Render the same predicate for check and model, charging both to one deadline."""
    timeout_ms = budget.remaining_ms()
    if timeout_ms == 0:
        stage = "extracting its model" if projection else "satisfiability check"
        raise ProcessDeadlineExceeded(f"global solver deadline expired before {stage}")
    if check_limit_ms is not None:
        timeout_ms = check_limit_ms if timeout_ms is None else min(timeout_ms, check_limit_ms)

    def check_time():
        if budget.remaining_ms() == 0:
            stage = "its model query" if projection else "the satisfiability check"
            raise ProcessDeadlineExceeded(f"global solver deadline expired while rendering {stage}")

    progress = smt_render.Progress(check_time) if budget.deadline is not None else None
    formula = problem.branch_formula(branch, projection, timeout_ms, progress=progress)
    if direct_smt:
        # Select Z3's general SMT engine without changing any assertion
        # or the timeout. The exported SMT-LIB remains solver independent.
        formula = "(set-option :tactic.default_tactic smt)\n" + formula
    check_time()
    try:
        # Only the first check may have a shorter limit. Once SAT is established,
        # allow all remaining time to extract a complete model.
        timeout = budget.process_timeout_seconds(None if projection else timeout_ms)
        if interactive:
            return run_solver(solver, formula, timeout, interactive=True)
        return run_solver(solver, formula, timeout)
    except ProcessDeadlineExceeded as error:
        if projection:
            raise ProcessDeadlineExceeded("the solver process exceeded the global deadline while extracting its model") from error
        raise ProcessDeadlineExceeded("solver process exceeded its satisfiability deadline") from error


def query_obligation(
    problem: Problem,
    solver: str | Path,
    requested: tuple[smt.Term, ...] | Callable[[int | None], Iterable[smt.Term]],
    budget: SolverBudget,
    branch: MismatchBranch,
    check_limit_ms: int | None = None,
    *,
    witness_errors: tuple[smt.Term, smt.Term] | None = None,
    direct_smt: bool = False,
    search_model: bool = False,
) -> SolverQuery:
    """Proof attempts require a clean check without any model request.

    In diagnostic model search, request an available projection in the
    same process. Keep lazy projections and separate check deadlines on
    the regular path. Neither search path can return UNSAT.
    """
    if search_model and not problem.diagnostic_only:
        raise SolverError("model search requires a diagnostic probe")
    if search_model and requested and not callable(requested) and check_limit_ms is None:
        return _read_model(problem, solver, requested, budget, branch, witness_errors,
                           direct_smt=direct_smt, mode=_Projection.CANDIDATE)
    if (not search_model and not problem.diagnostic_only and not callable(requested)
            and len(requested) >= _WIDE_INPUT and check_limit_ms is None
            and budget.deadline is not None and os.name == "posix"):
        return _read_model(problem, solver, requested, budget, branch, witness_errors,
                           direct_smt=direct_smt, mode=_Projection.INTERACTIVE)
    try:
        first = _execute(problem, solver, budget, branch, check_limit_ms=check_limit_ms, direct_smt=direct_smt)
    except ProcessDeadlineExceeded as error:
        return SolverQuery("unknown", {}, str(error))
    checked = _checked_status(first, budget)
    if search_model and checked.status == "unsat":
        return SolverQuery("unknown", {}, "no model from candidate search")
    if checked.status != "sat" or not requested:
        return checked
    if callable(requested):
        # Dense List graphs are needed only for a concrete SAT witness. Keep
        # their aliases and budget limits out of every UNSAT proof attempt.
        try:
            requested = tuple(requested(budget.remaining_ms()))
        except ListWitnessError as error:
            return SolverQuery.missing_model(str(error))

    return _read_model(problem, solver, requested, budget, branch, witness_errors,
                       direct_smt=direct_smt, mode=_Projection.AFTER_SAT)


def _read_model(
    problem: Problem,
    solver: str | Path,
    requested: tuple[smt.Term, ...],
    budget: SolverBudget,
    branch: MismatchBranch,
    witness_errors: tuple[smt.Term, smt.Term] | None,
    *,
    direct_smt: bool,
    mode: _Projection,
) -> SolverQuery:
    # Read the status of the same model as the witness rows. An exact
    # directional branch already supplies it without extra SMT terms.
    flags = ()
    if witness_errors and branch.witness_error_side is None:
        flags = smt.model_flags(witness_errors)
    if not requested and not flags:
        return SolverQuery("sat", {})

    projection = tuple(dict.fromkeys(requested)) + flags
    try:
        process = _execute(problem, solver, budget, branch, projection=projection, direct_smt=direct_smt,
                           interactive=mode is _Projection.INTERACTIVE)
    except ProcessDeadlineExceeded as error:
        if mode is not _Projection.AFTER_SAT:
            return SolverQuery("unknown", {}, str(error))
        return SolverQuery.missing_model(f"counterexample found, but {error}")
    responses = _responses(process.stdout)
    if mode is _Projection.INTERACTIVE and responses and responses[0] != "sat":
        # No model request was sent. As for an ordinary proof, accept
        # only an isolated status from a successful, timely process.
        return _checked_status(process, budget)
    if responses and mode is _Projection.CANDIDATE and responses[0] in ("unknown", "unsat"):
        _check_no_model(process, responses)
        return SolverQuery("unknown", {}, "no model from candidate search")
    if responses and responses[0] == "unknown":
        _check_no_model(process, responses)
        return SolverQuery.missing_model("counterexample found, but solver returned unknown while extracting its model")
    _ensure_clean(process)
    values = _model_values(responses, projection)
    if budget.remaining_ms() == 0:
        if mode is not _Projection.AFTER_SAT:
            return SolverQuery("unknown", {}, "candidate model arrived after the global solver deadline")
        return SolverQuery.missing_model("counterexample found, but its model arrived after the global solver deadline")
    side = None
    if flags:
        before, after = (values.pop(flag.name) for flag in flags)
        if before is True and after is False:
            side = "before"
        elif before is False and after is True:
            side = "after"
    return SolverQuery("sat", values, witness_error_side=side)


def run_solver(
    solver: str | Path,
    formula: str,
    process_timeout_seconds: float | None,
    *,
    interactive: bool = False,
) -> subprocess.CompletedProcess[str]:
    if process_timeout_seconds is not None and process_timeout_seconds <= 0:
        raise ProcessDeadlineExceeded
    try:
        if interactive:
            if process_timeout_seconds is None:
                raise SolverError("interactive solver checks require a deadline")
            return smt_dialog.run([str(solver), "-in", "-smt2"], formula, process_timeout_seconds)
        return subprocess.run(
            [str(solver), "-in", "-smt2"],
            input=formula,
            text=True,
            capture_output=True,
            timeout=process_timeout_seconds,
            check=False,
        )
    except subprocess.TimeoutExpired as error:
        raise ProcessDeadlineExceeded from error
    except FileNotFoundError as error:
        raise SolverError(f"solver executable not found: {solver}") from error
    except (OSError, UnicodeError) as error:
        raise SolverError(f"cannot run solver {solver}: {error}") from error


def _ensure_clean(process: subprocess.CompletedProcess[str]) -> None:
    if process.returncode != 0 or process.stderr.strip():
        raise SolverError(_diagnostic(process))


def _responses(output: str) -> list[smt.SExpr]:
    try:
        return smt.parse_sexpressions(output)
    except (smt.SmtError, RecursionError) as error:
        raise SolverError(f"malformed solver output: {error}; stdout={output.strip()!r}") from error


def _single_status(process: subprocess.CompletedProcess[str]) -> str:
    responses = _responses(process.stdout)
    if len(responses) != 1 or responses[0] not in ("sat", "unsat", "unknown"):
        raise SolverError(f"expected exactly one solver status: {_diagnostic(process)}")
    assert isinstance(responses[0], str)
    return responses[0]


def _checked_status(process: subprocess.CompletedProcess[str], budget: SolverBudget) -> SolverQuery:
    """Validate a check that returned no projection, including the exit status."""
    _ensure_clean(process)
    status = _single_status(process)
    if status == "unknown":
        return SolverQuery("unknown", {}, "solver returned unknown")
    if budget.remaining_ms() == 0:
        return SolverQuery("unknown", {}, f"solver returned {status.upper()} after the global solver deadline")
    return SolverQuery(status, {})


def _check_no_model(
    process: subprocess.CompletedProcess[str],
    responses: list[smt.SExpr],
) -> None:
    """Accept only a bare status or the expected unavailable-model error."""

    if process.stderr.strip():
        raise SolverError(_diagnostic(process))
    trailing = responses[1:]
    clean_status = process.returncode == 0 and not trailing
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
    if not clean_status and not unavailable_model:
        raise SolverError(
            "unexpected response while extracting a SAT model: " + _diagnostic(process)
        )


def _diagnostic(process: subprocess.CompletedProcess[str]) -> str:
    return (
        f"solver exited with code {process.returncode}; "
        f"stdout={process.stdout.strip()!r}; stderr={process.stderr.strip()!r}"
    )


def _model_values(expressions: list[smt.SExpr], projection: tuple[smt.ModelValue, ...]) -> dict[str, bool | int]:
    """Require one correctly sorted value per requested symbol, in any order.

    String ranks, Decimal coefficients and binary64 payloads all use Int.
    In particular, accepting 1 in place of true can silently drop a row.
    """
    if len(expressions) != 2 or expressions[0] != "sat" or not isinstance(expressions[1], list):
        raise SolverError(f"expected SAT and one get-value response, got {expressions!r}")
    expected = {}
    for term in projection:
        if isinstance(term, smt.ModelFlag):
            expected[term.name] = smt.BOOL
        else:
            expected[term.atom] = term.sort
    result: dict[str, bool | int] = {}
    for binding in expressions[1]:
        if not isinstance(binding, list) or len(binding) != 2 or not isinstance(binding[0], str):
            raise SolverError(f"malformed get-value binding {binding!r}")
        name, raw = binding
        if name in result:
            raise SolverError(f"duplicate get-value binding {name!r}")
        sort = expected.pop(name, None)
        if sort is None:
            raise SolverError(f"unexpected get-value binding {name!r}")
        try:
            value = smt.atom_value(raw)
        except smt.SmtError as error:
            raise SolverError(f"invalid model value for {name!r}: {error}") from error
        if not ((sort == smt.BOOL and type(value) is bool) or (sort == smt.INT and type(value) is int)):
            raise SolverError(f"expected {sort} for {name!r}, got {raw!r}")
        result[name] = value
    if expected:
        raise SolverError(f"solver omitted requested value {next(iter(expected))!r}")
    return result
