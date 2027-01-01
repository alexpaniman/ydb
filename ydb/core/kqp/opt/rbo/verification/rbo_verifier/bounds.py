"""Explicit row and value bounds for the shared symbolic input database."""

from dataclasses import dataclass, field, replace
import re
from types import MappingProxyType
from typing import Mapping

from . import decimal
from .errors import VerificationError
from .model import Table, decode_table_identity
from .types import STRING_TYPES, integer_bounds


def _columns(columns, option: str) -> tuple[str, ...]:
    if isinstance(columns, str):
        raise ValueError(f"{option} needs a collection of column names")
    columns = tuple(columns)
    if not columns or any(type(c) is not str or not c for c in columns) or len(set(columns)) != len(columns):
        raise ValueError(f"{option} requires distinct column names")
    return columns


@dataclass(frozen=True)
class FunctionalDependency:
    table: str
    columns: tuple[str, ...]
    dependent: str

    def __post_init__(self):
        object.__setattr__(self, "columns", _columns(self.columns, "--determines"))
        if self.dependent in self.columns:
            raise ValueError("--determines requires distinct column names")


@dataclass(frozen=True, order=True)
class KeyRowBound:
    table: str
    columns: tuple[str, ...]
    maximum: int

    def __post_init__(self):
        if type(self.maximum) is not int or self.maximum < 0:
            raise ValueError("key row limits must be nonnegative integers")
        object.__setattr__(self, "columns", _columns(self.columns, "--max-key-rows"))


@dataclass(frozen=True)
class TableRowBounds:
    default: int
    caps: Mapping[str, int]
    integer_ranges: Mapping[tuple[str, str], tuple[int, int]] = field(default_factory=dict)
    dependencies: tuple[FunctionalDependency, ...] = ()
    text_byte_limits: Mapping[tuple[str, str], int] = field(default_factory=dict)
    key_row_bounds: tuple[KeyRowBound, ...] = ()
    decimal_abs_sums: Mapping[tuple[str, str], int] = field(default_factory=dict)
    not_null_columns: frozenset[tuple[str, str]] = frozenset()

    def __post_init__(self):
        if type(self.default) is not int or self.default < 0:
            raise ValueError("row bound must be a nonnegative integer")
        object.__setattr__(self, "not_null_columns", frozenset(self.not_null_columns))
        for mapping in (self.integer_ranges, self.text_byte_limits, self.decimal_abs_sums, self.not_null_columns):
            if any(type(k) is not tuple or len(k) != 2 or not all(type(v) is str and v for v in k) for k in mapping):
                raise ValueError("column restrictions require (table, column) keys")
        if any(type(n) is not int or n < 0 for n in self.caps.values()):
            raise ValueError("table row caps must be nonnegative integers")
        object.__setattr__(self, "caps", MappingProxyType({k: min(self.default, v) for k, v in self.caps.items()}))
        object.__setattr__(self, "dependencies", tuple(self.dependencies))
        object.__setattr__(self, "key_row_bounds", tuple(self.key_row_bounds))
        if any(not isinstance(d, FunctionalDependency) for d in self.dependencies):
            raise ValueError("expected functional dependencies")
        if any(not isinstance(k, KeyRowBound) for k in self.key_row_bounds):
            raise ValueError("expected per-key row bounds")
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


def validate_group_limit(maximum: int) -> None:
    """A conditional per-group premise counts complete input rows."""
    if type(maximum) is not int or maximum < 0:
        raise VerificationError("a group row limit must be a nonnegative integer")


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


def cap_table_rows(bound: RowBound, limits: Mapping[str, int]) -> RowBound:
    """Intersect a set of per-table caps with every existing restriction."""
    if not limits:
        return bound
    original = as_table_bounds(bound)
    caps = dict(original.caps)
    for table, limit in limits.items():
        if type(limit) is not int or limit < 0:
            raise VerificationError("row cap must be a nonnegative integer")
        caps[table] = min(caps.get(table, original.default), limit)
    return replace(original, caps=caps)


def cap_tables_at_one(bound: RowBound, tables: frozenset[str]) -> RowBound:
    return cap_table_rows(bound, dict.fromkeys(tables, 1))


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
                              or bound.key_row_bounds or bound.decimal_abs_sums or bound.not_null_columns):
            result["table_row_bounds"] = dict(bound.caps)
        if bound.not_null_columns:
            result["not_null_columns"] = [{"table": t, "column": c} for t, c in sorted(bound.not_null_columns)]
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


def requires_value(bound: RowBound, table: Table, column: str) -> bool:
    """A stored non-NULL input fact never constrains a padded join row."""
    return isinstance(bound, TableRowBounds) and (table.derived_from or table.name, column) in bound.not_null_columns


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
    if not isinstance(bound, TableRowBounds) or not bound.dependencies:
        return ()
    # One buffered root can read a strict subset of the shared schema.
    # Only use a dependency locally when every column it mentions is in
    # this root. The shared input database enforces it on the full schema.
    fields = table.column_map()
    return tuple(d for d in bound.dependencies if d.table == (table.derived_from or table.name)
                 and d.dependent in fields and all(k in fields for k in d.columns))


def table_key_row_bounds(bound: RowBound, table: Table) -> tuple[KeyRowBound, ...]:
    if not isinstance(bound, TableRowBounds) or not bound.key_row_bounds:
        return ()
    fields = table.column_map()
    return tuple(k for k in bound.key_row_bounds if k.table == (table.derived_from or table.name)
                 and all(c in fields for c in k.columns))


def validate_domain(bound: RowBound, tables: tuple[Table, ...]) -> None:
    """Check all restrictions against the catalog used by this comparison.

    These facts can reduce row counts before any SMT inputs exist. A rule
    and the database encoder must agree on exactly which facts are legal.
    The CLI resolves aliases first. Typed inputs must use actual table IDs.
    """
    default_rows(bound)
    if not isinstance(bound, TableRowBounds):
        return
    catalog = {table.name: table for table in tables}
    schemas = {}

    def schema(name: str, option: str):
        table = catalog.get(name)
        if table is None:
            raise VerificationError(f"{option} references an unknown table {name!r}")
        if table.derived_from is not None:
            raise VerificationError(f"{option} must name the base table of index {name!r}")
        if name not in schemas:
            schemas[name] = table.column_map()
        return schemas[name]

    for name in bound.caps:
        schema(name, "--table-rows")
    for name, column in sorted(bound.not_null_columns):
        if column not in schema(name, "--not-null"):
            raise VerificationError(f"--not-null requires a declared column, got {name}.{column}")
    for (name, column), (low, high) in bound.integer_ranges.items():
        field = schema(name, "--integer-range").get(column)
        limits = integer_bounds(field.type) if field is not None else None
        if limits is None:
            raise VerificationError(f"--integer-range requires a declared integer column, got {name}.{column}")
        if not limits[0] <= low <= high < limits[1]:
            raise VerificationError(f"--integer-range for {name}.{column} must be an inclusive interval within {field.type}")
    for name, column in bound.text_byte_limits:
        field = schema(name, "--max-text-bytes").get(column)
        if field is None or field.type not in STRING_TYPES:
            raise VerificationError(f"--max-text-bytes requires a String or Utf8 column, got {name}.{column}")
    for name, column in bound.decimal_abs_sums:
        field = schema(name, "--max-decimal-abs-sum").get(column)
        if field is None or not decimal.is_type(field.type):
            raise VerificationError(f"--max-decimal-abs-sum requires a Decimal column, got {name}.{column}")
    for limit in bound.key_row_bounds:
        fields = schema(limit.table, "--max-key-rows")
        if any(c not in fields or (integer_bounds(fields[c].type) is None and fields[c].type not in STRING_TYPES)
               for c in limit.columns):
            raise VerificationError("--max-key-rows requires distinct integer, String or Utf8 columns")
    for dependency in bound.dependencies:
        fields = schema(dependency.table, "--determines")
        if any(c not in fields or integer_bounds(fields[c].type) is None
               for c in (*dependency.columns, dependency.dependent)):
            raise VerificationError("--determines requires declared integer columns")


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
                         text_byte_limits=(), key_row_bounds=(), decimal_abs_sums=(), not_null_columns=()) -> TableRowBounds:
    tables = tuple(tables)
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
    present = set()
    for specification in not_null_columns:
        name, _, column = specification.rpartition(".")
        if not name or not column:
            raise ValueError("--not-null requires TABLE.COLUMN")
        key = base_table(name, "--not-null").name, column
        if key in present:
            raise ValueError(f"--not-null repeats column {specification!r}")
        present.add(key)
    intervals = {}
    for specification in integer_ranges:
        qualified, _, interval = specification.rpartition("=")
        table_name, _, column = qualified.rpartition(".")
        match = re.fullmatch(r"(-?[0-9]+)\.\.(-?[0-9]+)", interval)
        if not table_name or not column or not match:
            raise ValueError("--integer-range requires TABLE.COLUMN=MIN..MAX")
        table = base_table(table_name, "--integer-range")
        low, high = map(int, match.groups())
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
        table = base_table(name, "--determines")
        dependency = FunctionalDependency(table.name, columns, dependent)
        if dependency in resolved:
            raise ValueError(f"--determines repeats dependency {specification!r}")
        resolved.add(dependency)
    bound = TableRowBounds(
        default, caps, intervals, tuple(sorted(resolved, key=lambda d: (d.table, d.columns, d.dependent))),
        text_limits, tuple(sorted(key_limits.values())), sums, frozenset(present),
    )
    validate_domain(bound, tables)
    return bound
