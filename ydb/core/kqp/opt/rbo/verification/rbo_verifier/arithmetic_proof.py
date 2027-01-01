"""One-way proofs by forgetting arithmetic in a mismatch predicate.

Every exact model extends to the new functions by interpreting each as
the operation it replaced. Thus UNSAT transfers to the original predicate.
SAT says nothing about the exact arithmetic, even on a concrete database.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum

from . import decimal, floating_casts, smt


class Abstraction(Enum):
    """Which integer operators to forget in addition to recorded calls."""

    CALLS = frozenset()
    NONLINEAR = frozenset(("*", "div", "mod"))
    INTEGER = frozenset(("+", "-", "*", "div", "mod"))


@dataclass(frozen=True, slots=True)
class _Call:
    result: smt.Term
    operands: tuple[smt.Term, ...]
    signature: tuple[str, ...]


class ArithmeticProof:
    """Track pure operations as this encoder expands them to exact terms."""

    def __init__(self) -> None:
        self._calls: dict[int, _Call] = {}
        self.promotions: set[tuple[smt.Term, str, str]] = set()

    @property
    def has_divisions(self) -> bool:
        return any(call.signature[0] == "DecimalDiv" for call in self._calls.values())

    def _record(self, result: smt.Term, operands: tuple[smt.Term, ...], *signature: str) -> smt.Term:
        # Retain the root for identity lookup. Unrecorded occurrences can
        # keep their exact expansions without affecting the implication.
        if len(self._calls) < 4096 and result.arguments and all(result is not t for t in operands):
            self._calls[id(result)] = _Call(result, operands, signature)
        return result

    def divide(
        self, left: smt.Term, right: smt.Term, result_type: str, right_type: str,
    ) -> smt.Term:
        result = decimal.divide(left, right, result_type, right_type)
        return self._record(result, (left, right), "DecimalDiv", result_type, right_type)

    def promote_integer(self, value: smt.Term, source: str, target: str) -> smt.Term:
        result = floating_casts.from_integer(value, source, target)
        if value.operation == "symbol":
            self.promotions.add((value, source, target))
        return self._record(result, (value,), "IntegerToFloat", source, target)

    def abstract_mismatch(
        self, script: smt.Script, predicate: smt.Term, abstraction: Abstraction,
    ) -> smt.Term | None:
        """Replace pure operations in a separate, quantifier-free copy.

        Preserve both source and destination types. Integer operators use
        different functions by name and arity. Add no assumptions to the
        original script.
        """
        if not self._calls and abstraction is Abstraction.CALLS:
            return None
        functions: dict[tuple[str, ...], smt.Function] = {}
        rewritten: dict[int, smt.Term] = {}
        pending = [predicate]
        while pending:
            term = pending[-1]
            if id(term) in rewritten:
                pending.pop()
                continue
            if len(pending) + len(rewritten) > 262144 or term.operation in {"exists", "forall"}:
                return None

            call = self._calls.get(id(term))
            children = call.operands if call else term.arguments
            missing = [child for child in children if id(child) not in rewritten]
            if missing:
                pending.extend(missing)
                continue
            args = tuple(rewritten[id(child)] for child in children)
            if call:
                key = call.signature
            elif term.operation in abstraction.value:
                key = (term.operation, str(len(args)))
            else:
                rewritten[id(term)] = (
                    term if args == term.arguments else smt.Term(term.sort, term.operation, args, term.atom)
                )
                continue
            if key not in functions:
                functions[key] = script.fresh_function(" ".join(key), (smt.INT,) * len(args), smt.INT)
            rewritten[id(term)] = functions[key](*args)

        return rewritten[id(predicate)] if functions else None
