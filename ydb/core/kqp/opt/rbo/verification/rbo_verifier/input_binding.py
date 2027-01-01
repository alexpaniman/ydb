"""Validate and pin a concrete witness, optionally before relational evaluation.

Each replacement must also be an equation on the original input symbol.
The original catalog, its constraints and the model decoder always see
those symbols. The interpreter alone may use literals to prune dead rows.
"""

from __future__ import annotations

from dataclasses import dataclass, replace
from types import MappingProxyType
from typing import Any, Mapping, TypeAlias

from . import smt
from .database import Database, WitnessRow
from .errors import VerificationError
from .ir import BINARY64_SEMANTIC_MODE, Scan, Snapshot, SnapshotError
from .problem import Problem
from .rows import Row
from .scalar import Value
from .snapshot_reader import floating_literal_bits
from .string_order import MAX_STRING_BYTES
from .types import BOOL, FLOAT_WIDTHS, STRING_TYPES, valid_numeric_payload


TableData: TypeAlias = Mapping[str, list[dict[str, Any]]]
_Assignment: TypeAlias = tuple[smt.Term, smt.Term | str]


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


def _cell(cell, raw, label, binary64):
    value = _checked_payload(cell, raw, label, binary64=binary64)
    yield cell.is_null, smt.bool_value(value is None)
    if value is not None:
        if type(value) is str:
            yield cell.value, value
        elif type(value) is bool:
            yield cell.value, smt.bool_value(value)
        else:
            yield cell.value, smt.int_value(value)


def _term(script, value: smt.Term | str) -> smt.Term:
    return script.string_atom(value) if isinstance(value, str) else value


def _assertion(script, symbol, value):
    value = _term(script, value)
    if value == smt.TRUE:
        return symbol
    if value == smt.FALSE:
        return smt.not_(symbol)
    return smt.eq(symbol, value)


@dataclass(frozen=True, slots=True)
class TablePins:
    """One checked assignment to the input slots of one comparison."""

    witness: Mapping[str, tuple[WitnessRow, ...]]
    assignments: tuple[_Assignment, ...]
    rows: dict[str, list[dict[str, Any]]]

    @classmethod
    def check(cls, witness, tables: TableData, *, binary64: bool) -> TablePins:
        if not isinstance(tables, Mapping) or tables.keys() != witness.keys():
            raise VerificationError("witness table identities do not exactly match the catalog")
        normalized = {}
        assignments = []
        for table, slots in witness.items():
            rows = tables[table]
            if not isinstance(rows, list):
                raise VerificationError(f"witness rows for table {table!r} must be an array")
            if len(rows) > len(slots):
                raise VerificationError(f"witness rows for table {table!r} exceed the declared row bound")
            normalized[table] = []
            for i, slot in enumerate(slots):
                assignments.append((slot.present, smt.bool_value(i < len(rows))))
                if i >= len(rows):
                    continue
                row = rows[i]
                if not isinstance(row, Mapping) or row.keys() != slot.cells.keys():
                    raise VerificationError(f"witness row {i} columns for table {table!r} do not match its schema")
                for name, cell in slot.cells.items():
                    label = f"witness[{table!r}][{i}][{name!r}]"
                    assignments.extend(_cell(cell, row[name], label, binary64))
                normalized[table].append(dict(row))
        return cls(witness, tuple(assignments), normalized)

    def specialize(self, database: Database, snapshots: tuple[Snapshot, Snapshot]) -> None:
        """Substitute exactly the terms that bind() will assert on the inputs.

        Equal text reuses a single deferred literal. The script still
        determines its order relative to every other text value. Keep
        unused text columns out of the interpreter's literal selection.
        All columns, read or not, are constrained in bind().
        """
        if self.witness is not database.witness:
            raise VerificationError("fixed rows belong to a different database")
        reads = {(scan.table, c.source) for s in snapshots for scan in s.plan.nodes if isinstance(scan, Scan)
                 for c in scan.columns + scan.predicate_columns}
        known = {key: value for key, value in self.assignments if key.operation == "symbol"}

        def specialize_row(table: str, row: Row) -> Row:
            fields = {}
            for name, cell in row.values.items():
                value = known.get(cell.value, cell.value)
                if isinstance(value, str):
                    value = _term(database.script, value) if (table, name) in reads else cell.value
                fields[name] = replace(cell, is_null=known.get(cell.is_null, cell.is_null), value=value)
            return replace(row, present=known.get(row.present, row.present), values=MappingProxyType(fields))

        # Cover index views as well. They reuse the base symbols and do
        # not have their own user-supplied rows.
        for name, relation in database.relations.items():
            database.relations[name] = replace(relation, rows=tuple(specialize_row(name, r) for r in relation.rows))

    def bind(self, problem: Problem, parameters: Mapping[str, Any] | None) -> None:
        """Keep NULL payloads, choices, routes and function meanings free."""
        problem.require_original_domain()
        if self.witness is not problem.witness:
            raise VerificationError("fixed rows belong to a different comparison")
        if parameters is None:
            parameters = {}
        if (problem.list_parameters or not isinstance(parameters, Mapping)
                or parameters.keys() != problem.parameters.keys()):
            raise VerificationError("witness must supply exactly the captured scalar parameters")
        binary64 = problem.semantic_mode == BINARY64_SEMANTIC_MODE
        params = [pair for name, cell in problem.parameters.items()
                  for pair in _cell(cell, parameters[name], name, binary64)]
        try:
            # Check every text atom before adding the first constraint.
            script = problem.script
            terms = [_assertion(script, k, v) for k, v in (*params, *self.assignments)]
            for term in terms or (smt.TRUE,):
                script.assert_global(term)
        except smt.SmtError as error:
            raise VerificationError(str(error)) from error


def bind_input(problem: Problem, tables: TableData, parameters: Mapping[str, Any] | None = None):
    """Pin a complete database to a fresh comparison after evaluation."""
    problem.require_original_domain()
    pins = TablePins.check(problem.witness, tables, binary64=problem.semantic_mode == BINARY64_SEMANTIC_MODE)
    pins.bind(problem, parameters)
    return pins.rows
