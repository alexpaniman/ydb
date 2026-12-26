"""Allocate one symbolic input database shared by both executions.

Table presence, key constraints, payload domains and the terms needed for
witness decoding all originate here. An index projects its base rows."""

from __future__ import annotations

from dataclasses import dataclass, replace
from typing import Mapping, Protocol

from . import construction, decimal, smt
from .bounds import (
    RowBound, column_decimal_abs_sum, column_integer_range, column_text_limit, table_dependencies,
    table_key_row_bounds, table_rows, validate_domain,
)
from .ir import Table, UniqueKey
from .rows import Occurrence, Relation, Row
from .scalar import Value, input_payload
from .types import INTEGER_TYPES, OPAQUE_INPUT_TYPES, STORED_TEXT_BYTES, STRING_TYPES, integer_bounds


@dataclass(frozen=True, slots=True)
class WitnessCell:
    type: str
    is_null: smt.Term
    value: smt.Term


@dataclass(frozen=True, slots=True)
class WitnessRow:
    present: smt.Term
    cells: Mapping[str, WitnessCell]


def _packed_unique_key(script, key, rows, capacity=1):
    """Give each present key up to capacity distinct tickets; exempt rows have private tags."""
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


def stored_text_value(value, storage):
    width = STORED_TEXT_BYTES[storage]
    if value.max_text_bytes is not None:
        width = min(width, value.max_text_bytes)
    return replace(value, max_text_bytes=width)


class InputCatalog(Protocol):
    """The only information shared between slots when allocating table inputs."""

    @property
    def tables(self) -> tuple[Table, ...]: ...


class Database:
    """One shared symbolic catalog; self-joins reuse the same table rows."""

    def __init__(self, snapshot: InputCatalog, row_bound: RowBound, script: smt.Script, *,
                 logical_key_compaction: bool = False) -> None:
        self.logical_key_compaction = logical_key_compaction
        self.has_abstract_inputs = any(c.type in OPAQUE_INPUT_TYPES for t in snapshot.tables for c in t.columns)
        validate_domain(row_bound, snapshot.tables)
        self.row_bound = row_bound
        self.script = script
        for table in snapshot.tables:
            construction.require_rows(table_rows(row_bound, table), "database table")
        self.relations: dict[str, Relation] = {}
        self.witness: dict[str, tuple[WitnessRow, ...]] = {}
        for table in snapshot.tables:
            if table.derived_from is not None:
                continue
            rows: list[Row] = []
            witness_rows: list[WitnessRow] = []
            for slot in range(table_rows(row_bound, table)):
                present = script.fresh_constant(f"{table.name}_{slot}_present", smt.BOOL)
                values: dict[str, Value] = {}
                cells: dict[str, WitnessCell] = {}
                for column in table.columns:
                    is_null = (
                        script.fresh_constant(f"{table.name}_{slot}_{column.name}_null", smt.BOOL)
                        if column.nullable
                        else smt.FALSE
                    )
                    value = input_payload(script, f"{table.name}_{slot}_{column.name}_value", column.type)
                    width = None
                    if column.type in STRING_TYPES:
                        width = column_text_limit(row_bound, table, column.name)
                        if width is not None:
                            script.restrict_input_text(present, is_null, value, width)
                    elif column.type in INTEGER_TYPES:
                        interval = column_integer_range(row_bound, table, column.name)
                        if interval is not None:
                            low, high = map(smt.int_value, interval)
                            script.assert_global(smt.or_(
                                smt.not_(present), is_null,
                                smt.and_(smt.not_(smt.lt(value, low)), smt.not_(smt.lt(high, value))),
                            ))
                    values[column.name] = Value(column.type, is_null, value, max_text_bytes=width)
                    cells[column.name] = WitnessCell(column.type, is_null, value)
                rows.append(
                    Row(
                        present,
                        values,
                        Occurrence("table", table.name, slot),
                    )
                )
                witness_rows.append(WitnessRow(present, cells))
            self.relations[table.name] = Relation(table.columns, tuple(rows))
            self.witness[table.name] = tuple(witness_rows)
            for column in table.columns:
                cap = column_decimal_abs_sum(row_bound, table, column.name)
                if cap is None:
                    continue
                amounts = []
                for row in rows:
                    cell = row.values[column.name]
                    active = smt.and_(row.present, smt.not_(cell.is_null))
                    magnitude = smt.ite(smt.lt(cell.value, smt.ZERO), smt.sub(smt.ZERO, cell.value), cell.value)
                    script.assert_global(smt.or_(smt.not_(active), smt.lt(magnitude, smt.int_value(decimal.INF))))
                    amounts.append(smt.ite(active, magnitude, smt.ZERO))
                script.assert_global(smt.not_(smt.lt(smt.int_value(cap), smt.add(*amounts))))
            for dependency in table_dependencies(row_bound, table):
                # A function enforces agreement between every pair of eligible
                # rows with one constraint per slot. The exclusive upper bound
                # is a spare Int code for the dependent column's SQL NULL.
                function = script.fresh_function("functional_dependency", [smt.INT] * len(dependency.columns), smt.INT)
                missing = smt.int_value(integer_bounds(table.column_map()[dependency.dependent].type)[1])
                for row in rows:
                    keys = tuple(row.values[k] for k in dependency.columns)
                    result = row.values[dependency.dependent]
                    script.assert_global(smt.or_(
                        smt.not_(row.present), *(k.is_null for k in keys),
                        smt.eq(function(*(k.value for k in keys)), smt.ite(result.is_null, missing, result.value)),
                    ))
            for limit in table_key_row_bounds(row_bound, table):
                if limit.maximum == 0:
                    script.assert_global(smt.not_(smt.or_(*(r.present for r in rows))))
                elif limit.maximum < len(rows):
                    key = UniqueKey(limit.columns, False)
                    script.assert_global(_packed_unique_key(script, key, rows, limit.maximum))
            for key in table.unique_keys:
                # For small tables direct comparisons cost less than a datatype.
                if len(rows) >= 16:
                    script.assert_global(_packed_unique_key(script, key, rows))
                    continue
                for left_index, left_row in enumerate(rows):
                    for right_row in rows[left_index + 1 :]:
                        equal_columns: list[smt.Term] = []
                        for column_name in key.columns:
                            left = left_row.values[column_name]
                            right = right_row.values[column_name]
                            if key.nulls_distinct:
                                equal_columns.append(
                                    smt.and_(
                                        smt.not_(left.is_null),
                                        smt.not_(right.is_null),
                                        smt.eq(left.value, right.value),
                                    )
                                )
                            else:
                                equal_columns.append(
                                    smt.or_(
                                        smt.and_(left.is_null, right.is_null),
                                        smt.and_(
                                            smt.not_(left.is_null),
                                            smt.not_(right.is_null),
                                            smt.eq(left.value, right.value),
                                        ),
                                    )
                                )
                        script.assert_global(
                            smt.not_(
                                smt.and_(left_row.present, right_row.present, *equal_columns)
                            )
                        )

        # Indexes share exact base-row presence and value terms. Only independent
        # base tables are witness inputs; indexes never introduce symbols or
        # assumptions that could accidentally exclude a base-table database.
        for table in snapshot.tables:
            if table.derived_from is None:
                continue
            source = self.relations[table.derived_from]
            self.relations[table.name] = Relation(table.columns, tuple(
                Row(row.present, {column.name: row.values[column.name] for column in table.columns},
                    Occurrence("table", table.name, slot))
                for slot, row in enumerate(source.rows)
            ))
