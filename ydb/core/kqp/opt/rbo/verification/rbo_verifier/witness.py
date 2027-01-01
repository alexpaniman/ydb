"""Translate between the solver model and a concrete database plus parameters."""

from __future__ import annotations

from typing import Any, Mapping

from . import smt
from .errors import SolverError, VerificationError
from .snapshot_reader import floating_literal_bits
from .ir import BINARY64_SEMANTIC_MODE, SnapshotError
from .list_parameters import decode_lists
from .problem import Problem
from .database import WitnessRow
from .scalar import Value
from .string_order import MAX_STRING_BYTES
from .types import BOOL, FLOAT_WIDTHS, STRING_TYPES, valid_numeric_payload


def _checked_payload(cell: Value, value: Any, label: str, *, binary64: bool) -> str | int | bool | None:
    """Validate a non-symbolic input before adding any constraints to the script."""
    if value is None:
        if cell.is_null == smt.FALSE:
            raise VerificationError(f"{label} is NULL for a non-nullable value")
        return None
    if cell.type == BOOL and type(value) is bool:
        return value
    if cell.type in STRING_TYPES and type(value) is str:
        try:
            size = len(value.encode("utf-8", errors="strict"))
        except UnicodeError as error:
            raise VerificationError(f"{label} is not valid Unicode") from error
        if size > MAX_STRING_BYTES:
            raise VerificationError(f"{label} exceeds the witness cell-size audit cap")
        return value
    if cell.type in FLOAT_WIDTHS and binary64:
        try:
            return floating_literal_bits(value, label, cell.type)
        except SnapshotError as error:
            raise VerificationError(str(error)) from error
    if valid_numeric_payload(cell.type, value):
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
            value = values[term.atom]
            expected = bool if term.sort == smt.BOOL else int
            if type(value) is not expected:
                raise SolverError(f"solver value for {term.atom!r} does not have {term.sort} sort")
            return value
        except KeyError as error:
            raise SolverError(f"solver omitted requested value {term.atom!r}") from error
    if term.operation in {"bool", "int"}:
        assert isinstance(term.atom, (bool, int, str))
        return term.atom
    raise SolverError(f"cannot decode non-constant witness term {term.render()}")


def _decode_cell(cell: Value, values: Mapping[str, bool | int | str],
                 literals: Mapping[int, str], *, binary64_bits: bool = False) -> Any:
    if term_value(cell.is_null, values):
        return None
    raw = term_value(cell.value, values)
    if cell.type in STRING_TYPES:
        return decode_string_atom(raw, literals)
    if cell.type in FLOAT_WIDTHS:
        width = FLOAT_WIDTHS[cell.type]
        if type(raw) is not int or not 0 <= raw < 1 << width:
            raise SolverError(f"expected an unsigned {width}-bit {cell.type} payload")
        return {"bits": f"{raw:0{width // 4}x}"} if binary64_bits else raw
    if (cell.type == BOOL and type(raw) is bool) or valid_numeric_payload(cell.type, raw):
        return raw
    raise SolverError(f"solver returned an invalid or opaque {cell.type} input")


def decode_parameters(
    parameters: Mapping[str, Value],
    values: Mapping[str, bool | int | str],
    string_literals: Mapping[int, str],
) -> dict[str, Any]:
    return {name: _decode_cell(param, values, string_literals) for name, param in parameters.items()}


def decode_witness(
    witness: Mapping[str, tuple[WitnessRow, ...]],
    values: Mapping[str, bool | int | str],
    string_literals: Mapping[int, str],
    *,
    binary64_bits: bool = False,
) -> dict[str, list[dict[str, Any]]]:
    result = {}
    for table, rows in witness.items():
        result[table] = [
            {name: _decode_cell(cell, values, string_literals, binary64_bits=binary64_bits)
             for name, cell in row.cells.items()}
            for row in rows if term_value(row.present, values)
        ]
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
