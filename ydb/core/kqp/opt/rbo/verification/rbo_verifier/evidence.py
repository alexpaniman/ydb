"""An account of one comparison, from the original inputs to its residual SMT obligations.

Object identity protects the boundary between the adapter and the proof
builder. A digest is useful for reviewing reports across processes, but it
cannot authorize a reduction. The solver never accepts serialized evidence.
"""

from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass, fields, is_dataclass
from enum import Enum
from typing import TYPE_CHECKING, Mapping

from .bounds import RowBound, bound_json, default_rows
from .errors import VerificationError

if TYPE_CHECKING:
    from .ir import NativeWindowProgram, ResultObservation, Snapshot
    from .problem import Problem, _ProofScope


class Origin(Enum):
    """How the successful comparison covers the reported bound."""

    STRUCTURAL = ("structural", "A checked reduction discharges the comparison with no remaining exclusions.")
    SYMBOLIC = ("symbolic_rows", "Compare the complete plans on the requested symbolic input domain.")
    REDUCED = ("reduction_and_smt", "SMT checks remaining mismatch or domain obligations after a reduction.")
    CHAIN = ("chain", "Compose adjacent proofs with matching archives, observations, bounds and premises.")
    INHERITED = ("inherited", "Restrict a proof at implied_by_row_bound to a smaller input domain.")

    @property
    def code(self) -> str:
        return self.value[0]


@dataclass(frozen=True, slots=True)
class Step:
    """One successful check. Do not retain steps from abandoned alternatives."""

    rule: str
    children: tuple[Step, ...] = ()
    facts: tuple[tuple[str, str | int | bool | tuple[str, ...]], ...] = ()

    def __post_init__(self):
        if not self.rule or not isinstance(self.rule, str):
            raise VerificationError("a proof step needs a rule")
        if type(self.children) is not tuple or not all(isinstance(s, Step) for s in self.children):
            raise VerificationError("a proof step needs immutable child checks")
        if type(self.facts) is not tuple:
            raise VerificationError("a proof step needs named immutable facts")
        seen = set()
        for item in self.facts:
            if type(item) is not tuple or len(item) != 2:
                raise VerificationError("expected a name and a value for each proof fact")
            name, value = item
            if type(name) is not str or not name or name in seen:
                raise VerificationError("proof facts need distinct nonempty names")
            seen.add(name)
            if type(value) not in (str, int, bool) and not (
                type(value) is tuple and all(type(v) is str for v in value)
            ):
                raise VerificationError("a proof fact needs an immutable scalar or tuple of names")

    def to_json(self) -> dict:
        record = {"rule": self.rule}
        if self.facts:
            record["facts"] = {k: list(v) if type(v) is tuple else v for k, v in self.facts}
        if self.children:
            record["children"] = [s.to_json() for s in self.children]
        return record


def step(rule: str, children: tuple[Step, ...] = (), **facts) -> Step:
    return Step(rule, children, tuple(facts.items()))


@dataclass(frozen=True, slots=True)
class ObservationMatch:
    """Local equality. The caller still has to check the original observation and premises."""

    observation: str
    check: Step

    def __post_init__(self):
        if self.observation not in ("bag", "sequence") or not isinstance(self.check, Step):
            raise VerificationError("a local match needs a checked bag or sequence observation")


def _ir_digest(value) -> str:
    """Type-sensitive, deterministic digest of the lowered IR, including DAGs.

    The native archive hashes in the caller's report cover additional details
    lost in lowering. Compute these digests only for an explicitly requested
    explanation. Sharing a subexpression must not force exponential expansion.
    """
    seen = {}

    def visit(x):
        if type(x) in (str, int, bool, type(None)):
            return x
        if id(x) in seen:
            return seen[id(x)]
        if is_dataclass(x):
            parts = [type(x).__name__, [(f.name, visit(getattr(x, f.name))) for f in fields(x)]]
        elif isinstance(x, tuple):
            parts = ["tuple", [visit(v) for v in x]]
        elif isinstance(x, frozenset):
            parts = ["frozenset", sorted(visit(v) for v in x)]
        elif isinstance(x, Mapping):
            parts = ["mapping", sorted((visit(k), visit(v)) for k, v in x.items())]
        elif isinstance(x, Enum):
            parts = ["enum", type(x).__name__, x.name]
        else:
            raise VerificationError(f"unrecognized proof input {type(x).__name__}")
        encoded = json.dumps(parts, separators=(",", ":"), ensure_ascii=True).encode("ascii")
        # A child hash cannot collide with a literal string in the parent.
        seen[id(x)] = [hashlib.sha256(encoded).hexdigest()]
        return seen[id(x)]

    return visit(value)[0]


@dataclass(frozen=True, slots=True, init=False, repr=False, eq=False)
class Evidence:
    """The exact conclusion and children of a comparison builder.

    Bind both the original objects (including the independent observation)
    and the immutable solver scope. No copying a method onto another formula,
    changing a bound, or substituting a freshly lowered archive with equal IR.
    """

    _scope: _ProofScope
    _pairs: tuple[tuple[Snapshot | NativeWindowProgram, Snapshot | NativeWindowProgram], ...]
    _anchor: Snapshot | ResultObservation | None
    observation: str | None
    conclusion: Step
    origin: str

    def __init__(self, problem: Problem, pairs, anchor, conclusion: Step, *, reduced_inputs: bool):
        problem.require_comparison()
        if problem.evidence is not None or not isinstance(conclusion, Step):
            raise VerificationError("a comparison must have exactly one derivation")
        pairs = tuple((left, right) for left, right in pairs)
        if not pairs or (anchor is not None and len(pairs) != 1):
            raise VerificationError("expected an ordered pair or a buffered result")
        object.__setattr__(self, "_scope", problem._scope)
        object.__setattr__(self, "_pairs", pairs)
        object.__setattr__(self, "_anchor", anchor)
        object.__setattr__(self, "observation", problem.observation_kind)
        object.__setattr__(self, "conclusion", conclusion)
        # A domain exclusion, singleton check, folded endpoint terminal or
        # partially discharged bundle still leaves real work to the solver.
        if problem.unconditional_certificate:
            origin = Origin.STRUCTURAL
        elif problem.uses_structural_reduction or reduced_inputs:
            origin = Origin.REDUCED
        else:
            origin = Origin.SYMBOLIC
        object.__setattr__(self, "origin", origin.code)

    def require_scope(self, problem: Problem) -> None:
        if self._scope is not problem._scope or self.observation != problem.observation_kind:
            raise VerificationError("proof evidence belongs to a different obligation or observation")

    def require(self, pairs, bound: RowBound, anchor=None) -> None:
        default_rows(bound)  # Reject Booleans even if equal to the original bound.
        if bound != self._scope.row_bound:
            raise VerificationError("proof evidence has different bounds or input restrictions")
        if anchor is not self._anchor:
            raise VerificationError("proof evidence has a different observation")
        if len(pairs) != len(self._pairs) or any(
            a is not x or b is not y for (a, b), (x, y) in zip(pairs, self._pairs)
        ):
            raise VerificationError("proof evidence has different ordered inputs")

    def to_json(self) -> dict:
        from .stages import TASKS

        scope = self._scope
        residual = []
        if scope.method is None or scope.method.support_rows is not None:
            residual.append({"name": scope.semantic_mismatch.name})
        for b in scope.soundness_exclusions:
            residual.append({"name": b.name, **({"reason": b.domain_reason} if b.domain_reason else {})})
        report = {
            "origin": self.origin,
            "bounds": {**bound_json(scope.row_bound), "task_bound": TASKS},
            "inputs": [{"before_ir_sha256": _ir_digest(a), "after_ir_sha256": _ir_digest(b)}
                       for a, b in self._pairs],
            "observation": self.observation or "initial_result",
            "derivation": self.conclusion.to_json(),
            "residual_obligations": residual,
        }
        if self._anchor is not None:
            report["observation_ir_sha256"] = _ir_digest(self._anchor)
        if scope.solver_row_bound is not None:
            report["solver_row_bound"] = scope.solver_row_bound
        if scope.method is not None:
            report["method"] = {"code": scope.method.code, "claim": scope.method.claim,
                                "checker": scope.method.checker}
        return report
