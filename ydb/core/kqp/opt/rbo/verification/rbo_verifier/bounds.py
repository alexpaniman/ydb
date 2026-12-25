"""Explicit row and value bounds for the shared symbolic input database."""

from dataclasses import dataclass, field, replace
import re
from types import MappingProxyType
from typing import Mapping

from . import decimal
from .errors import VerificationError
from .ir import Table, decode_table_identity
from .types import STRING_TYPES, integer_bounds


@dataclass(frozen=True)
class FunctionalDependency:
    table: str
    columns: tuple[str, ...]
    dependent: str

    def __post_init__(self):
        object.__setattr__(self, "columns", tuple(self.columns))


@dataclass(frozen=True, order=True)
class KeyRowBound:
    table: str
    columns: tuple[str, ...]
    maximum: int

    def __post_init__(self):
        if type(self.maximum) is not int or self.maximum < 0:
            raise ValueError("key row limits must be nonnegative integers")
        object.__setattr__(self, "columns", tuple(self.columns))


@dataclass(frozen=True)
class TableRowBounds:
    default: int
    caps: Mapping[str, int]
    integer_ranges: Mapping[tuple[str, str], tuple[int, int]] = field(default_factory=dict)
    dependencies: tuple[FunctionalDependency, ...] = ()
    text_byte_limits: Mapping[tuple[str, str], int] = field(default_factory=dict)
    key_row_bounds: tuple[KeyRowBound, ...] = ()
    decimal_abs_sums: Mapping[tuple[str, str], int] = field(default_factory=dict)

    def __post_init__(self):
        if type(self.default) is not int or self.default < 0:
            raise ValueError("row bound must be a nonnegative integer")
        if any(type(n) is not int or n < 0 for n in self.caps.values()):
            raise ValueError("table row caps must be nonnegative integers")
        object.__setattr__(self, "caps", MappingProxyType({k: min(self.default, v) for k, v in self.caps.items()}))
        object.__setattr__(self, "dependencies", tuple(self.dependencies))
        object.__setattr__(self, "key_row_bounds", tuple(self.key_row_bounds))
        if any(type(n) is not int or not 0 <= n < 2**32 for n in self.text_byte_limits.values()):
            raise ValueError("text byte limits must fit a Uint32")
        object.__setattr__(self, "text_byte_limits", MappingProxyType(dict(self.text_byte_limits)))
        if any(type(n) is not int or n < 0 for n in self.decimal_abs_sums.values()):
            raise ValueError("Decimal absolute sums must be nonnegative scaled integers")
        object.__setattr__(self, "decimal_abs_sums", MappingProxyType(dict(self.decimal_abs_sums)))
        intervals = {}
        for key, (low, high) in self.integer_ranges.items():
            if type(low) is not int or type(high) is not int or high < low:
                raise ValueError("integer ranges require inclusive integer endpoints in ascending order")
            intervals[key] = (low, high)
        object.__setattr__(self, "integer_ranges", MappingProxyType(intervals))


RowBound = int | TableRowBounds


def default_rows(bound: RowBound) -> int:
    """The uniform cap before table, key and value restrictions."""
    if isinstance(bound, TableRowBounds):
        return bound.default
    if type(bound) is not int or bound < 0:
        raise VerificationError("row bound must be a nonnegative integer")
    return bound


def as_table_bounds(bound: RowBound) -> TableRowBounds:
    """Expose restrictions uniformly, including the integer shorthand."""
    return bound if isinstance(bound, TableRowBounds) else TableRowBounds(default_rows(bound), {})


def at_most_rows(bound: RowBound, maximum: int) -> RowBound:
    """Intersect the input domain with a smaller uniform per-table cap.

    This operation alone never licenses lifting a proof. A witness in
    the subset is a witness in the original domain. A proof needs its
    own argument that all possible failures have small support.
    """
    if type(maximum) is not int or maximum < 0:
        raise VerificationError("row cap must be a nonnegative integer")
    if maximum >= default_rows(bound):
        return bound
    return replace(bound, default=maximum) if isinstance(bound, TableRowBounds) else maximum


def cap_scalar_tables(bound: RowBound, tables: frozenset[str]) -> RowBound:
    """Keep inputs where the indicated whole-table scalar results can succeed."""
    if not tables:
        return bound
    original = as_table_bounds(bound)
    caps = dict(original.caps)
    for table in tables:
        caps[table] = min(caps.get(table, original.default), 1)
    return replace(original, caps=caps)


def table_rows(bound: RowBound, table: Table) -> int:
    return rows_with_fixed_columns(bound, table, frozenset())


def _fixed_by_dependencies(bound, table, columns, fixed):
    """Close a set of fixed fields under dependencies with present determinants."""
    if isinstance(bound, int) or not bound.dependencies:
        return fixed
    known = set(fixed)
    waiting = {}
    remaining = {}
    for dep in set(table_dependencies(bound, table)):
        # A fixed NULL does not activate a dependency. A nullable result
        # can be fixed (including to NULL) but cannot start the next link.
        if any(columns[c].nullable for c in dep.columns):
            continue
        remaining[dep] = len(dep.columns)
        for c in dep.columns:
            waiting.setdefault(c, []).append(dep)
            interval = column_integer_range(bound, table, c)
            if interval and interval[0] == interval[1]:
                known.add(c)
    pending = list(known)
    while pending:
        field = pending.pop()
        for dep in waiting.get(field, ()):
            remaining[dep] -= 1
            if not remaining[dep] and dep.dependent not in known:
                known.add(dep.dependent)
                pending.append(dep.dependent)
    return known


def _tuple_count(bound, table, columns, fixed, key, maximum):
    """Upper bound on distinct storage tuples, counting NULL as one value."""
    count = 1
    for name in key:
        if name in fixed:
            continue
        column = columns[name]
        interval = column_integer_range(bound, table, name)
        if interval is not None:
            size = interval[1] - interval[0] + 1
        elif (domain := integer_bounds(column.type)) is not None:
            size = domain[1] - domain[0]
        elif column.type == "Bool":
            size = 2
        else:
            return maximum
        count *= size + int(column.nullable)
        if count >= maximum:
            return maximum
    return min(count, maximum)


def distinct_group_bound(bound, table, fixed, key, maximum):
    """Count groups of base rows agreeing on a partition's direct copies."""
    if table.derived_from:
        return maximum
    columns = table.column_map()
    fixed = _fixed_by_dependencies(bound, table, columns, fixed)
    return _tuple_count(bound, table, columns, fixed, key, maximum)


def rows_with_fixed_columns(bound: RowBound, table: Table, fixed: set[str] | frozenset[str]) -> int:
    """Maximum occurrences agreeing on the named storage columns, including NULL."""
    maximum = bound.caps.get(table.derived_from or table.name, bound.default) if isinstance(bound, TableRowBounds) else bound
    if table.derived_from:
        return maximum
    limits = [(k.columns, k.nulls_distinct, 1) for k in table.unique_keys]
    limits.extend((k.columns, False, k.maximum) for k in table_key_row_bounds(bound, table))
    if not limits:
        return maximum
    columns = table.column_map()
    fixed = _fixed_by_dependencies(bound, table, columns, fixed)
    for key, nulls_distinct, copies in limits:
        # A fixed NULL may still occur arbitrarily often on a UNIQUE key
        # with NULLS DISTINCT. Explicit per-key caps include the NULL group.
        if nulls_distinct and any(columns[k].nullable for k in key):
            continue
        if not copies:
            return 0
        maximum = min(maximum, copies * _tuple_count(bound, table, columns, fixed, key, maximum))
    return maximum


def bound_json(bound: RowBound) -> dict:
    if isinstance(bound, TableRowBounds):
        result = {"row_bound": bound.default}
        if bound.caps or not (bound.integer_ranges or bound.dependencies or bound.text_byte_limits
                              or bound.key_row_bounds or bound.decimal_abs_sums):
            result["table_row_bounds"] = dict(bound.caps)
        if bound.integer_ranges:
            result["integer_ranges"] = [
                {"table": table, "column": column, "min": low, "max": high}
                for (table, column), (low, high) in sorted(bound.integer_ranges.items())
            ]
        if bound.text_byte_limits:
            result["max_text_bytes"] = [{"table": table, "column": column, "max": n}
                                        for (table, column), n in sorted(bound.text_byte_limits.items())]
        if bound.key_row_bounds:
            result["key_row_bounds"] = [{"table": k.table, "columns": list(k.columns), "max": k.maximum}
                                        for k in bound.key_row_bounds]
        if bound.decimal_abs_sums:
            result["max_decimal_abs_sum"] = [{"table": t, "column": c, "max_scaled": n}
                                             for (t, c), n in sorted(bound.decimal_abs_sums.items())]
        if bound.dependencies:
            result["functional_dependencies"] = [
                {"table": d.table, "columns": list(d.columns), "determines": d.dependent}
                for d in bound.dependencies
            ]
        return result
    return {"row_bound": bound}


def column_integer_range(bound: RowBound, table: Table, column: str) -> tuple[int, int] | None:
    if isinstance(bound, TableRowBounds):
        return bound.integer_ranges.get((table.derived_from or table.name, column))
    return None


def column_text_limit(bound: RowBound, table: Table, column: str) -> int | None:
    if isinstance(bound, TableRowBounds):
        return bound.text_byte_limits.get((table.derived_from or table.name, column))
    return None


def column_decimal_abs_sum(bound: RowBound, table: Table, column: str) -> int | None:
    if isinstance(bound, TableRowBounds):
        return bound.decimal_abs_sums.get((table.derived_from or table.name, column))
    return None


def table_dependencies(bound: RowBound, table: Table) -> tuple[FunctionalDependency, ...]:
    if isinstance(bound, TableRowBounds):
        return tuple(d for d in bound.dependencies if d.table == (table.derived_from or table.name))
    return ()


def table_key_row_bounds(bound: RowBound, table: Table) -> tuple[KeyRowBound, ...]:
    if isinstance(bound, TableRowBounds):
        return tuple(k for k in bound.key_row_bounds if k.table == (table.derived_from or table.name))
    return ()


def base_table_resolver(tables):
    aliases = {}
    catalog = {}
    for table in tables:
        aliases.setdefault(table.name, set()).add(table.name)
        catalog[table.name] = table
        try:
            identity = decode_table_identity(table.name)
        except ValueError:
            continue
        if not identity["sys_view"]:
            aliases.setdefault(identity["path"], set()).add(table.name)

    def base_table(name, option, *, allow_missing=False):
        matches = aliases.get(name, set())
        if not matches and allow_missing:
            return None
        if len(matches) != 1:
            raise ValueError(f"{option} references an unknown or ambiguous table {name!r}")
        table_id, = matches
        table = catalog[table_id]
        if table.derived_from is not None:
            raise ValueError(f"{option} must name the base table of index {name!r}")
        return table

    return base_table


def resolve_table_bounds(default: int, specifications: list[str], tables, integer_ranges=(), dependencies=(),
                         text_byte_limits=(), key_row_bounds=(), decimal_abs_sums=()) -> TableRowBounds:
    base_table = base_table_resolver(tables)
    caps = {}
    for specification in specifications:
        name, sep, count = specification.rpartition("=")
        if not name or not sep or not count.isascii() or not count.isdecimal():
            raise ValueError("--table-rows requires TABLE=NONNEGATIVE_INTEGER")
        table_id = base_table(name, "--table-rows").name
        if table_id in caps:
            raise ValueError(f"--table-rows repeats table {name!r}")
        caps[table_id] = int(count)
    intervals = {}
    for specification in integer_ranges:
        qualified, _, interval = specification.rpartition("=")
        table_name, _, column = qualified.rpartition(".")
        match = re.fullmatch(r"(-?[0-9]+)\.\.(-?[0-9]+)", interval)
        if not table_name or not column or not match:
            raise ValueError("--integer-range requires TABLE.COLUMN=MIN..MAX")
        table = base_table(table_name, "--integer-range")
        declaration = table.column_map().get(column)
        limits = integer_bounds(declaration.type) if declaration is not None else None
        if limits is None:
            raise ValueError(f"--integer-range requires a declared integer column, got {qualified!r}")
        low, high = map(int, match.groups())
        if not limits[0] <= low <= high < limits[1]:
            raise ValueError(f"--integer-range for {qualified!r} must be an inclusive interval within {declaration.type}")
        key = table.name, column
        if key in intervals:
            raise ValueError(f"--integer-range repeats column {qualified!r}")
        intervals[key] = low, high
    text_limits = {}
    for specification in text_byte_limits:
        qualified, _, width = specification.rpartition("=")
        name, _, column = qualified.rpartition(".")
        if not name or not column or not re.fullmatch(r"[0-9]+", width):
            raise ValueError("--max-text-bytes requires TABLE.COLUMN=BYTES")
        table = base_table(name, "--max-text-bytes")
        declaration = table.column_map().get(column)
        if declaration is None or declaration.type not in STRING_TYPES:
            raise ValueError(f"--max-text-bytes requires a String or Utf8 column, got {qualified!r}")
        key = table.name, column
        if key in text_limits:
            raise ValueError(f"--max-text-bytes repeats column {qualified!r}")
        text_limits[key] = int(width)
    sums = {}
    for specification in decimal_abs_sums:
        qualified, _, maximum = specification.rpartition("=")
        name, _, column = qualified.rpartition(".")
        if not name or not column or not re.fullmatch(r"[0-9]+", maximum):
            raise ValueError("--max-decimal-abs-sum requires TABLE.COLUMN=NONNEGATIVE_SCALED_INTEGER")
        table = base_table(name, "--max-decimal-abs-sum")
        declaration = table.column_map().get(column)
        if declaration is None or not decimal.is_type(declaration.type):
            raise ValueError(f"--max-decimal-abs-sum requires a Decimal column, got {qualified!r}")
        key = table.name, column
        if key in sums:
            raise ValueError(f"--max-decimal-abs-sum repeats column {qualified!r}")
        sums[key] = int(maximum)
    key_limits = {}
    for specification in key_row_bounds:
        qualified, _, maximum = specification.rpartition("=")
        name, _, names = qualified.rpartition(":")
        columns = tuple(sorted(names.split(",")))
        if not name or not all(columns) or not re.fullmatch(r"[0-9]+", maximum):
            raise ValueError("--max-key-rows requires TABLE:COLUMN[,COLUMN...]=N")
        table = base_table(name, "--max-key-rows")
        declared = table.column_map()
        if len(set(columns)) != len(columns) or any(
                c not in declared or (integer_bounds(declared[c].type) is None and declared[c].type not in STRING_TYPES)
                for c in columns):
            raise ValueError("--max-key-rows requires distinct integer, String or Utf8 columns")
        key = table.name, columns
        if key in key_limits:
            raise ValueError(f"--max-key-rows repeats key {qualified!r}")
        key_limits[key] = KeyRowBound(table.name, columns, int(maximum))
    resolved = set()
    for specification in dependencies:
        source, _, dependent = specification.rpartition("=")
        name, _, determinants = source.rpartition(":")
        columns = tuple(sorted(determinants.split(",")))
        if not name or not all(columns) or not dependent:
            raise ValueError("--determines requires TABLE:COLUMN[,COLUMN...]=COLUMN")
        if dependent in columns or len(set(columns)) != len(columns):
            raise ValueError("--determines requires distinct column names")
        table = base_table(name, "--determines")
        declared = table.column_map()
        if any(c not in declared or integer_bounds(declared[c].type) is None for c in (*columns, dependent)):
            raise ValueError(f"--determines requires declared integer columns, got {specification!r}")
        dependency = FunctionalDependency(table.name, columns, dependent)
        if dependency in resolved:
            raise ValueError(f"--determines repeats dependency {specification!r}")
        resolved.add(dependency)
    return TableRowBounds(default, caps, intervals, tuple(sorted(resolved, key=lambda d: (d.table, d.columns, d.dependent))),
                          text_limits, tuple(sorted(key_limits.values())), sums)
