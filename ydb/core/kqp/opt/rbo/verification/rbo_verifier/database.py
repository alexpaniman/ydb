"""Allocate one symbolic input database shared by both executions.

Table presence, key constraints, payload domains and the terms needed for
witness decoding all originate here. An index projects its base rows."""

from __future__ import annotations

from dataclasses import dataclass, replace
from itertools import combinations
from types import MappingProxyType
from typing import Mapping, Protocol, Sequence

from . import construction, decimal, smt
from .bounds import (
    RowBound, column_decimal_abs_sum, column_integer_range, column_text_limit, requires_value, table_dependencies,
    table_key_row_bounds, table_rows, validate_domain,
)
from .ir import Column, Table, UniqueKey
from .rows import Occurrence, Relation, Row
from .scalar import Encoder, Value, input_payload
from .types import INTEGER_TYPES, OPAQUE_INPUT_TYPES, STORED_TEXT_BYTES, STRING_TYPES, integer_bounds


# Retain the public name for callers constructing isolated witness cells.
WitnessCell = Value


@dataclass(frozen=True, slots=True)
class WitnessRow:
    present: smt.Term
    cells: Mapping[str, Value]

    def __post_init__(self):
        if self.present.sort != smt.BOOL:
            raise ValueError("witness presence must be an SMT Boolean")
        if not isinstance(self.cells, MappingProxyType):
            object.__setattr__(self, "cells", MappingProxyType(dict(self.cells)))


def _key_equal(left: Value, right: Value, nulls_distinct: bool) -> smt.Term:
    if nulls_distinct:
        return smt.and_(smt.not_(left.is_null), smt.not_(right.is_null), smt.eq(left.value, right.value))
    return Encoder.not_distinct(left, right)


def _packed_unique_key(script: smt.Script, key: UniqueKey, rows: Sequence[Row], capacity: int = 1) -> smt.Term:
    """Give each present key up to capacity distinct tickets; exempt rows have private tags."""
    if type(capacity) is not int or capacity <= 0:
        raise ValueError("packed key capacity must be positive")
    if not rows:
        return smt.TRUE
    records = []
    for slot, row in enumerate(rows, 1):
        values = [row.values[name] for name in key.columns]
        participating = row.present
        fields = []
        for value in values:
            if key.nulls_distinct:
                participating = smt.and_(participating, smt.not_(value.is_null))
                fields.append(value.value)
            elif value.is_null == smt.FALSE:
                fields.append(value.value)
            else:
                # A NULL has one key representation whatever its hidden payload.
                default = smt.FALSE if value.value.sort == smt.BOOL else smt.ZERO
                fields.extend((value.is_null, smt.ite(value.is_null, default, value.value)))
        if capacity > 1:
            ticket = script.fresh_constant("key occurrence", smt.INT)
            script.assert_global(smt.and_(smt.not_(smt.lt(ticket, smt.ZERO)), smt.lt(ticket, smt.int_value(capacity))))
            fields.append(ticket)
        tag = smt.ite(participating, smt.ZERO, smt.int_value(slot))
        records.append((tag, *fields))
    product = script.fresh_product_sort("unique table key", tuple(t.sort for t in records[0]))
    return smt.distinct(*(product.pack(*fields) for fields in records))


def stored_text_value(value: Value, storage: str) -> Value:
    width = STORED_TEXT_BYTES[storage]
    if value.max_text_bytes is not None:
        width = min(width, value.max_text_bytes)
    return replace(value, max_text_bytes=width)


class InputCatalog(Protocol):
    """The only information shared between slots when allocating table inputs."""

    @property
    def tables(self) -> tuple[Table, ...]: ...


class Database:
    """One shared symbolic catalog. Self-joins reuse the same table rows."""

    def __init__(self, snapshot: InputCatalog, row_bound: RowBound, script: smt.Script, *,
                 logical_key_compaction: bool = False) -> None:
        tables = snapshot.tables
        validate_domain(row_bound, tables)
        self.row_bound = row_bound
        self.script = script
        # Use stored and propagated keys inside logical and physical
        # operators. Compacting across tasks additionally needs an
        # independent proof of mutually exclusive routing.
        self.logical_key_compaction = logical_key_compaction
        self.has_abstract_inputs = any(c.type in OPAQUE_INPUT_TYPES for t in tables for c in t.columns)

        # Check the whole request before allocating any symbols.
        slots = {t.name: table_rows(row_bound, t) for t in tables}
        for size in slots.values():
            construction.require_rows(size, "database table")

        self.relations: dict[str, Relation] = {}
        witness = {}
        for table in tables:
            if table.derived_from is not None:
                continue
            rows = tuple(self._row(table, slot) for slot in range(slots[table.name]))
            self.relations[table.name] = Relation(table.columns, rows)
            witness[table.name] = tuple(WitnessRow(r.present, r.values) for r in rows)
            self._constrain_decimal_sums(table, rows)
            self._constrain_dependencies(table, rows)
            self._constrain_keys(table, rows)
        self.witness: Mapping[str, tuple[WitnessRow, ...]] = MappingProxyType(witness)

        # Indexes project their base slots. They introduce no symbols, extra
        # input assumptions or separate witness tables.
        for table in tables:
            if table.derived_from is not None:
                base = self.relations[table.derived_from]
                self.relations[table.name] = Relation(table.columns, tuple(
                    Row(row.present, {c.name: row.values[c.name] for c in table.columns},
                        Occurrence("table", table.name, slot))
                    for slot, row in enumerate(base.rows)
                ))

    def _row(self, table: Table, slot: int) -> Row:
        prefix = f"{table.name}_{slot}"
        present = self.script.fresh_constant(f"{prefix}_present", smt.BOOL)
        # Evaluation and witness decoding see one immutable mapping. Neither
        # can silently drop a field, switch its NULL flag or supply a new term.
        cells = MappingProxyType({
            column.name: self._cell(table, column, prefix, present) for column in table.columns
        })
        return Row(present, cells, Occurrence("table", table.name, slot))

    def _cell(self, table: Table, column: Column, prefix: str, present: smt.Term) -> Value:
        name = f"{prefix}_{column.name}"
        is_null = self.script.fresh_constant(f"{name}_null", smt.BOOL) if column.nullable else smt.FALSE
        if column.nullable and requires_value(self.row_bound, table, column.name):
            self.script.assert_global(smt.or_(smt.not_(present), smt.not_(is_null)))
        value = input_payload(self.script, f"{name}_value", column.type)
        width = None
        if column.type in STRING_TYPES:
            width = column_text_limit(self.row_bound, table, column.name)
            if width is not None:
                self.script.restrict_input_text(present, is_null, value, width)
        elif column.type in INTEGER_TYPES:
            interval = column_integer_range(self.row_bound, table, column.name)
            if interval is not None:
                low, high = map(smt.int_value, interval)
                self.script.assert_global(smt.or_(
                    smt.not_(present), is_null,
                    smt.and_(smt.not_(smt.lt(value, low)), smt.not_(smt.lt(high, value))),
                ))
        return Value(column.type, is_null, value, max_text_bytes=width)

    def _constrain_decimal_sums(self, table: Table, rows: tuple[Row, ...]) -> None:
        for column in table.columns:
            cap = column_decimal_abs_sum(self.row_bound, table, column.name)
            if cap is None:
                continue
            amounts = []
            for row in rows:
                cell = row.values[column.name]
                active = smt.and_(row.present, smt.not_(cell.is_null))
                magnitude = smt.ite(smt.lt(cell.value, smt.ZERO), smt.sub(smt.ZERO, cell.value), cell.value)
                self.script.assert_global(smt.or_(smt.not_(active), smt.lt(magnitude, smt.int_value(decimal.INF))))
                amounts.append(smt.ite(active, magnitude, smt.ZERO))
            self.script.assert_global(smt.not_(smt.lt(smt.int_value(cap), smt.add(*amounts))))

    def _constrain_dependencies(self, table: Table, rows: tuple[Row, ...]) -> None:
        for dependency in table_dependencies(self.row_bound, table):
            # One function enforces agreement for every eligible pair with
            # one constraint per slot. The exclusive upper bound is a spare
            # Int code for the dependent column's SQL NULL.
            fn = self.script.fresh_function("functional_dependency", [smt.INT] * len(dependency.columns), smt.INT)
            missing = smt.int_value(integer_bounds(table.column_map()[dependency.dependent].type)[1])
            for row in rows:
                keys = tuple(row.values[k] for k in dependency.columns)
                result = row.values[dependency.dependent]
                self.script.assert_global(smt.or_(
                    smt.not_(row.present), *(k.is_null for k in keys),
                    smt.eq(fn(*(k.value for k in keys)), smt.ite(result.is_null, missing, result.value)),
                ))

    def _constrain_keys(self, table: Table, rows: tuple[Row, ...]) -> None:
        for limit in table_key_row_bounds(self.row_bound, table):
            if limit.maximum == 0:
                self.script.assert_global(smt.not_(smt.or_(*(r.present for r in rows))))
            elif limit.maximum < len(rows):
                key = UniqueKey(limit.columns, False)
                self.script.assert_global(_packed_unique_key(self.script, key, rows, limit.maximum))
        for key in table.unique_keys:
            # For small tables direct comparisons cost less than a datatype.
            if len(rows) >= 16:
                self.script.assert_global(_packed_unique_key(self.script, key, rows))
                continue
            for left, right in combinations(rows, 2):
                equal = (_key_equal(left.values[c], right.values[c], key.nulls_distinct) for c in key.columns)
                self.script.assert_global(smt.not_(smt.and_(left.present, right.present, *equal)))
