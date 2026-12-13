"""Byte-function facts shared by the SMT proof and witness replay.

An order rank between literals can stand for many different strings.
Only terms created by Script.string_atom denote known bytes.
"""

from typing import Mapping

from . import smt


# Binary tables cost at most 256 applications per function. Leaving out a
# literal gives the solver more freedom and cannot manufacture a proof.
_MAX_ATOMS = 16
_MAX_CHARS = 1024
_PREDICATES = {"StartsWith": bytes.startswith, "EndsWith": bytes.endswith, "StringContains": bytes.__contains__}


def length_function(script: smt.Script, functions: dict[str, smt.Function]) -> smt.Function:
    if "byte_length" not in functions:
        functions["byte_length"] = script.fresh_function("byte_length", [smt.INT], smt.INT)
    return functions["byte_length"]


def concat(script: smt.Script, functions: dict[str, smt.Function], left: smt.Term, right: smt.Term,
           unavailable: smt.Term) -> smt.Term:
    """Track byte length and cancellation for each successful concatenation."""
    if "Concat" not in functions:
        for name in ("Concat", "remove_prefix", "remove_suffix"):
            functions[name] = script.fresh_function(f"byte_text:{name}", (smt.INT, smt.INT), smt.INT)
    result = functions["Concat"](left, right)
    script.register_string_term(result)
    # Given the result AND one operand, the other operand is unique.
    # The result alone cannot distinguish ("ab", "c") from ("a", "bc").
    # Use one length per byte value here. A local upper bound used by
    # Size on a stored field need not apply to a dead branch's payload.
    length = length_function(script, functions)
    facts = smt.and_(
        smt.eq(length(result), smt.add(length(left), length(right))),
        smt.eq(functions["remove_prefix"](result, left), right),
        smt.eq(functions["remove_suffix"](result, right), left),
    )
    script.assert_choice_invariant(smt.or_(unavailable, facts))
    return result


def constrain_literals(script: smt.Script, functions: Mapping[str, smt.Function]) -> None:
    """Constrain deterministic functions on a small set of exact byte arguments."""
    atoms = {}
    for text, term in script.literal_atoms():
        if len(text) <= _MAX_CHARS:
            atoms[text.encode("utf-8")] = term
            if len(atoms) == _MAX_ATOMS:
                break

    predicates = [(functions[name], test) for name, test in _PREDICATES.items() if name in functions]
    concat = functions.get("Concat")
    for data, left in atoms.items():
        if "byte_length" in functions:
            script.assert_global(smt.eq(functions["byte_length"](left), smt.int_value(len(data))))
        if "ValidateUtf8" in functions:
            # Every literal was validated by string_atom, even for String.
            script.assert_global(functions["ValidateUtf8"](left))
        if not (predicates or concat):
            continue
        for suffix, right in atoms.items():
            for predicate, test in predicates:
                script.assert_global(smt.eq(predicate(left, right), smt.bool_value(test(data, suffix))))
            if concat is not None and (result := atoms.get(data + suffix)) is not None:
                # All selected pairs fit in ui32. Never guess a rank for
                # a result outside the literal set.
                script.assert_global(smt.eq(concat(left, right), result))
