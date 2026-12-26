"""CLI restrictions on the shared database and their public report fields."""

from dataclasses import dataclass

from .bounds import TableRowBounds, resolve_table_bounds


@dataclass(frozen=True, slots=True)
class Restriction:
    flag: str
    field: str
    metavar: str
    meaning: str

    @property
    def attribute(self) -> str:
        return self.flag[2:].replace("-", "_")


RESTRICTIONS = (
    Restriction("--table-rows", "table_row_bounds", "TABLE=N",
                "Cap one base table by catalog identity or absolute path."),
    Restriction("--not-null", "not_null_columns", "TABLE.COLUMN",
                "Every stored row has a non-NULL value here. Outer joins may still introduce NULLs."),
    Restriction("--integer-range", "integer_ranges", "TABLE.COLUMN=MIN..MAX",
                "Each present non-NULL integer in this column lies in the inclusive range."),
    Restriction("--max-key-rows", "key_row_bounds", "TABLE:COLUMN[,COLUMN...]=N",
                "At most N rows share a key tuple in a base table. NULLs group together."),
    Restriction("--max-text-bytes", "max_text_bytes", "TABLE.COLUMN=BYTES",
                "Each present non-NULL String or Utf8 value fits in this many bytes."),
    Restriction("--max-decimal-abs-sum", "max_decimal_abs_sum", "TABLE.COLUMN=N",
                "Non-NULL Decimal inputs are finite and their absolute scaled integers sum to at most N."),
    Restriction("--determines", "functional_dependencies", "TABLE:KEY[,KEY...]=COLUMN",
                "Matching non-NULL integer keys determine one nullable integer value."),
)
RESTRICTION_FIELDS = frozenset(option.field for option in RESTRICTIONS)
COLUMN_RESTRICTIONS = RESTRICTION_FIELDS - {"table_row_bounds"}


def add_input_restrictions(parser) -> None:
    for option in RESTRICTIONS:
        parser.add_argument(option.flag, action="append", default=[], metavar=option.metavar,
                            help=option.meaning + " Repeatable.")


def requested_fields(options) -> frozenset[str]:
    return frozenset(option.field for option in RESTRICTIONS if getattr(options, option.attribute))


def unresolved_restrictions(options, admitted) -> dict[str, list[str]]:
    """An interrupted load can report a request, never assume it was checked."""
    pending = {}
    for option in RESTRICTIONS:
        values = getattr(options, option.attribute)
        if values and option.field not in admitted:
            name = "table_rows" if option.field == "table_row_bounds" else option.field
            pending["requested_" + name] = values
    return pending


def resolve_input_bounds(options, tables, *, rows=None) -> TableRowBounds:
    return resolve_table_bounds(
        options.rows if rows is None else rows, options.table_rows, tables,
        integer_ranges=options.integer_range,
        not_null_columns=options.not_null,
        dependencies=options.determines,
        text_byte_limits=options.max_text_bytes,
        key_row_bounds=options.max_key_rows,
        decimal_abs_sums=options.max_decimal_abs_sum,
    )
