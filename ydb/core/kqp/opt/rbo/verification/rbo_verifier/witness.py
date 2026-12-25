"""Translate between the solver model and a concrete database plus parameters."""

from __future__ import annotations

from typing import Any, Mapping

from . import decimal, smt
from .errors import SolverError, VerificationError
from .ir import BINARY64_SEMANTIC_MODE, SnapshotError, binary64_literal_bits
from .list_parameters import decode_lists
from .problem import Problem
from .relation import WitnessCell, WitnessRow
from .scalar import Value
from .string_order import MAX_STRING_BYTES
from .types import DATE_TIME_BOUNDS, family, integer_bounds


def _checked_payload(cell: Value | WitnessCell, value: Any, label: str, *, binary64: bool) -> str | int | bool | None:
    """Validate a non-symbolic input before adding any constraints to the script."""
    if value is None:
        if cell.is_null == smt.FALSE:
            raise VerificationError(f"{label} is NULL for a non-nullable value")
        return None
    kind = family(cell.type)
    if kind == "bool" and type(value) is bool:
        return value
    if kind == "string" and type(value) is str:
        try:
            size = len(value.encode("utf-8", errors="strict"))
        except UnicodeError as error:
            raise VerificationError(f"{label} is not valid Unicode") from error
        if size > MAX_STRING_BYTES:
            raise VerificationError(f"{label} exceeds the witness cell-size audit cap")
        return value
    if cell.type == "Double" and binary64:
        try:
            return binary64_literal_bits(value, label)
        except SnapshotError as error:
            raise VerificationError(str(error)) from error
    if type(value) is int:
        bounds = integer_bounds(cell.type) or DATE_TIME_BOUNDS.get(cell.type)
        if bounds is not None and bounds[0] <= value < bounds[1]:
            return value
        if (dtype := decimal.parse_type(cell.type)) is not None:
            if value in {-decimal.INF, decimal.INF, decimal.NAN} or abs(value) < 10**dtype.precision:
                return value
    raise VerificationError(f"{label} is outside {cell.type} or has no concrete input encoding")


def bind_input(problem: Problem, tables: Mapping[str, list[dict[str, Any]]],
               parameters: Mapping[str, Any] | None = None) -> dict[str, list[dict[str, Any]]]:
    """Pin only the input. Routing, plan choices and function interpretations stay free.

    Place the present rows in the first slots. Leave the payload of each
    NULL unconstrained. Validate the entire input before changing the SMT
    script, including text atoms whose order may already be sealed.
    """
    problem.require_original_domain()
    if not isinstance(tables, Mapping) or tables.keys() != problem.witness.keys():
        raise VerificationError("witness table identities do not exactly match the catalog")
    if parameters is None:
        parameters = {}
    if (problem.list_parameters or not isinstance(parameters, Mapping)
            or parameters.keys() != problem.parameters.keys()):
        raise VerificationError("witness must supply exactly the captured scalar parameters")
    binary64 = problem.semantic_mode == BINARY64_SEMANTIC_MODE
    cells = [(cell, _checked_payload(cell, parameters[name], name, binary64=binary64))
             for name, cell in problem.parameters.items()]
    normalized = {}
    constraints = []
    for table, slots in problem.witness.items():
        rows = tables[table]
        if not isinstance(rows, list):
            raise VerificationError(f"witness rows for table {table!r} must be an array")
        if len(rows) > len(slots):
            raise VerificationError(f"witness rows for table {table!r} exceed the declared row bound")
        normalized[table] = []
        for i, slot in enumerate(slots):
            if i >= len(rows):
                constraints.append(smt.not_(slot.present))
                continue
            row = rows[i]
            if not isinstance(row, Mapping) or row.keys() != slot.cells.keys():
                raise VerificationError(f"witness row {i} columns for table {table!r} do not match its schema")
            constraints.append(slot.present)
            for name, cell in slot.cells.items():
                label = f"witness[{table!r}][{i}][{name!r}]"
                cells.append((cell, _checked_payload(cell, row[name], label, binary64=binary64)))
            normalized[table].append(dict(row))

    try:
        for cell, value in cells:
            if value is None:
                constraints.append(cell.is_null)
                continue
            if type(value) is str:
                term = problem.script.string_atom(value)
            elif type(value) is bool:
                term = smt.bool_value(value)
            else:
                term = smt.int_value(value)
            constraints.extend((smt.not_(cell.is_null), smt.eq(cell.value, term)))
        for condition in constraints:
            problem.script.assert_global(condition)
    except smt.SmtError as error:
        raise VerificationError(str(error)) from error
    return normalized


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
