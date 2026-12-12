"""One-way proofs by forgetting arithmetic in a mismatch predicate.

Every exact model extends to the new functions by interpreting each as
the operation it replaced. Thus UNSAT transfers to the original predicate.
SAT says nothing about the exact arithmetic, even on a concrete database.
"""

from __future__ import annotations

from dataclasses import dataclass

from . import decimal, smt


@dataclass(frozen=True, slots=True)
class _Division:
    result: smt.Term
    operands: tuple[smt.Term, smt.Term]
    result_type: str
    right_type: str


class ArithmeticProof:
    """Track only calls to the exact Decimal kernel made by this encoder."""

    def __init__(self) -> None:
        self._divisions: dict[int, _Division] = {}

    @property
    def has_divisions(self) -> bool:
        return bool(self._divisions)

    def divide(
        self, left: smt.Term, right: smt.Term, result_type: str, right_type: str,
    ) -> smt.Term:
        result = decimal.divide(left, right, result_type, right_type)
        # Keep the root alive for the identity lookup. Unrecorded occurrences
        # can retain their expansions without affecting the implication.
        if (len(self._divisions) < 4096 and result.arguments
                and result is not left and result is not right):
            self._divisions[id(result)] = _Division(result, (left, right), result_type, right_type)
        return result

    def abstract_mismatch(self, script: smt.Script, predicate: smt.Term) -> smt.Term | None:
        """Replace pure operations in a separate, quantifier-free copy.

        Keep both Decimal types in the signature. Changing either precision
        or divisor type can change the result for identical integer inputs.
        All other replacements are integer operations keyed by name and arity.
        Do not add any assumptions to the original script.
        """
        if not self._divisions:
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

            division = self._divisions.get(id(term))
            children = division.operands if division else term.arguments
            missing = [child for child in children if id(child) not in rewritten]
            if missing:
                pending.extend(missing)
                continue
            args = tuple(rewritten[id(child)] for child in children)
            if division:
                key = ("DecimalDiv", division.result_type, division.right_type)
            elif term.operation in {"+", "-", "*", "div", "mod"}:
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
