"""Decode named SMT constants into a concrete database and query parameters."""

from __future__ import annotations

from typing import Any, Mapping

from . import smt
from .errors import SolverError, VerificationError
from .list_parameters import decode_lists
from .problem import Problem
from .relation import WitnessRow
from .scalar import Value
from .types import family


def text_witness_error(problem, values):
    literals = problem.script.string_literals
    for present, is_null, value, limit in problem.script.bounded_text_inputs:
        if term_value(present, values) and not term_value(is_null, values):
            text = decode_string_atom(term_value(value, values), literals)
            if len(text.encode("utf-8")) > limit:
                return "string order representative exceeds its input byte limit; no concrete witness established"
    return None


def decode_model_inputs(problem: Problem, values: Mapping[str, bool | int | str], *,
                        binary64_bits: bool = False) -> dict[str, Any]:
    if problem.script.bounded_text_inputs and (reason := text_witness_error(problem, values)):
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
