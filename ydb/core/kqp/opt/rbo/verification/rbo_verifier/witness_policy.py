"""What a satisfying model can establish about one concrete input.

Candidate search, replay and the verdict boundary must agree on the
required evidence. This policy concerns a witness only. A proof still
requires the domain check and a complete cover of the mismatch.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum, unique
from typing import TYPE_CHECKING

from . import dq_hash, floating, smt
from .errors import VerificationError
from .methods import WitnessMethod

if TYPE_CHECKING:
    from .database import Database
    from .outcomes import MismatchBranch
    from .rows import RelationFamily
    from .scalar import Encoder


def scalar_separation(
    results: tuple[RelationFamily, RelationFamily], exclusions: tuple[MismatchBranch, ...], different: smt.Term,
) -> smt.Term | None:
    """Sufficient witness condition for two deterministic logical results.

    An ignored COUNT check leaves the projected value unchanged. Reading a
    failed check can only turn that outcome into an error. If just one side
    has a failing producer, it may return its ordinary result or fail. The
    other side must return its ordinary result. Different ordinary results
    therefore separate the plans under *every* choice of check timing.

    This cannot justify a proof, elide an exclusion, or predict an error.
    In particular two failing producers could have an error in common.
    """
    if not exclusions or different == smt.FALSE:
        return None
    for family in results:
        if len(family.outcomes) != 1:
            return None
        outcome, = family.outcomes
        if outcome.enabled != smt.TRUE or outcome.error != smt.FALSE or outcome.choices or outcome.decisions:
            return None
    failures = {"before": [], "after": []}
    for branch in exclusions:
        guard = branch.scalar_guard
        if guard is None or not guard.logical_producer:
            return None
        failures[guard.side].append(branch.predicate)
    before, after = (smt.or_(*failures[side]) for side in ("before", "after"))
    claim = smt.and_(different, smt.not_(smt.eq(before, after)))
    return None if claim == smt.FALSE else claim


@unique
class WitnessCheck(Enum):
    """What remains to establish after finding a candidate input."""

    DIRECT = "Decode the exact input and check any remaining text limits."
    FUNCTIONS = "Fix the input and rule out agreement under every allowed function interpretation."
    OPTIONAL_COUNT = ("On a fixed input with deterministic logical results, exactly one side may fail a count check. "
                      "Even ignoring it must give different results under every allowed interpretation.")
    DISJOINT = "Fix the input and rule out empty languages or any shared outcome across schedules."
    UNAVAILABLE = "The model can suggest a difference. A witness needs evidence outside this comparison."

    def accepts(self, method: WitnessMethod | None) -> bool:
        if self is WitnessCheck.DIRECT:
            return method is None
        if self is WitnessCheck.FUNCTIONS:
            return method is WitnessMethod.FUNCTION_INDEPENDENT
        if self is WitnessCheck.OPTIONAL_COUNT:
            return method is WitnessMethod.SCALAR_SEPARATION
        if self is WitnessCheck.DISJOINT:
            return method in (WitnessMethod.DISJOINT_OUTCOMES, WitnessMethod.BINARY64_GROUND)
        return False


@dataclass(frozen=True, slots=True, kw_only=True)
class ModelSemantics:
    """Abstractions actually in the formula, shared by a comparison and its probes."""

    semantic_mode: str | None = None
    abstract_udf: bool = False
    abstract_text: bool = False
    abstract_integral_average: bool = False
    # A common failure in a dropped result can hide a difference in a sibling slot.
    omitted_text_error: bool = False
    binary64_primitives: floating.Primitives = ()
    # None for logical comparisons. A staged comparison with only
    # symbolic routes (e.g. private shard mappings) has an empty registry.
    routes: dq_hash.Routes | None = None
    # Discovery only. A cast can reverse the promotion used by a comparison.
    floating_to_integer: frozenset[tuple[str, str]] = frozenset()
    integer_promotions: frozenset[tuple[smt.Term, str, str]] = frozenset()
    membership_floats: frozenset[tuple[smt.Term, str]] = frozenset()
    text_samples: tuple[tuple[smt.Term, tuple[smt.Term, ...]], ...] = ()
    text_predicate_sources: frozenset[smt.Term] = frozenset()

    def __post_init__(self):
        if self.semantic_mode not in (None, floating.SEMANTIC_MODE):
            raise VerificationError("unknown scalar model semantics")
        if (self.semantic_mode is None and (self.binary64_primitives or self.floating_to_integer
                                            or self.integer_promotions or self.membership_floats)):
            raise VerificationError("binary64 replay facts require binary64 semantics")
        if any(type(flag) is not bool for flag in (
            self.abstract_udf, self.abstract_text, self.abstract_integral_average, self.omitted_text_error,
        )):
            raise VerificationError("model abstraction flags must be Boolean")
        object.__setattr__(self, "binary64_primitives", tuple(self.binary64_primitives))
        if self.routes is not None and not isinstance(self.routes, dq_hash.Routes):
            raise VerificationError("expected the registered staged routing functions")
        object.__setattr__(self, "floating_to_integer", frozenset(self.floating_to_integer))
        object.__setattr__(self, "integer_promotions", frozenset(self.integer_promotions))
        object.__setattr__(self, "membership_floats", frozenset(self.membership_floats))
        object.__setattr__(self, "text_predicate_sources", frozenset(self.text_predicate_sources))

    @classmethod
    def encoded(cls, database: Database, scalar: Encoder, *, omitted_text_error: bool = False,
                routes: dq_hash.Routes | None = None) -> ModelSemantics:
        return cls(
            semantic_mode=scalar.semantic_mode,
            abstract_udf=scalar.uses_abstract_udf or database.has_abstract_inputs,
            abstract_text=bool(scalar.text_functions),
            abstract_integral_average=scalar.uses_abstract_integral_average,
            omitted_text_error=omitted_text_error,
            binary64_primitives=scalar.binary64.primitives if scalar.binary64 is not None else (),
            routes=routes,
            floating_to_integer=scalar.binary64.integer_destinations if scalar.binary64 is not None else frozenset(),
            integer_promotions=scalar.arithmetic_proof.promotions,
            membership_floats=frozenset(scalar.membership_floats),
            text_samples=tuple(scalar.text_literals.samples.items()),
            text_predicate_sources=scalar.text_literals.predicates.sources,
        )

    def witness_check(self, *, overlap_test: bool, lists: bool) -> WitnessCheck:
        """A missing replay prerequisite never downgrades the necessary evidence."""
        if self.omitted_text_error or self.abstract_integral_average:
            return WitnessCheck.UNAVAILABLE
        if self.semantic_mode is not None or overlap_test:
            if self.semantic_mode is None or not overlap_test or lists:
                return WitnessCheck.UNAVAILABLE
            return WitnessCheck.DISJOINT
        if self.abstract_udf or self.abstract_text:
            # Function replay pins scalar cells. It cannot yet pin a List graph.
            return WitnessCheck.UNAVAILABLE if lists else WitnessCheck.FUNCTIONS
        return WitnessCheck.DIRECT

    def unconfirmed_reason(self, *, overlap_test: bool) -> str:
        """A SAT model does not identify which abstraction is responsible."""
        if overlap_test and self.semantic_mode is None:
            return "outcome replay requires an explicit binary64 model"
        if self.omitted_text_error:
            return "a common text-size error in an omitted buffered result could mask this mismatch"
        sources = []
        if self.abstract_udf:
            sources.append(("uninterpreted function or opaque input",
                            "uninterpreted function or opaque input admits a mismatch requiring exact replay"))
        if self.abstract_text:
            sources.append(("byte-string function",
                            "byte-string function abstraction admits a mismatch; exact replay is required"))
        if self.semantic_mode is not None:
            sources.append(("binary64 primitive or visitation/flush order",
                            "binary64 primitive abstraction or visitation/flush order admits a mismatch; "
                            "the all-schedules sufficient proof is inconclusive"))
        if self.abstract_integral_average:
            sources.append(("integral AVG rounding",
                            "the abstract integral AVG carrier admits a possible mismatch; exact binary64 replay is required"))
        if not sources:
            raise VerificationError("an exact input needs no abstract replay")
        if self.routes is not None:
            sources.append(("symbolic task routing", ""))
        if len(sources) == 1:
            return sources[0][1]
        labels = ", ".join(label for label, _ in sources)
        detail = ("For integral AVG, exact binary64 replay is required"
                  if self.abstract_integral_average else "Exact replay is required")
        return f"possible mismatch under multiple abstractions ({labels}). {detail}"
