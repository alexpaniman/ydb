"""Untrusted hints shared by small-database searches.

Column names suggest values to try. They need not be unique across
branches. These hints never justify a proof or remove a row from the
requested comparison. Every database needs a fresh explicit replay.
"""

from collections import Counter, defaultdict
from dataclasses import dataclass
from datetime import date, timedelta

from . import decimal
from .bounds import RowBound, at_most_rows, cap_table_rows, table_rows
from .input_binding import TableData
from .ir import Aggregate, Expr, Filter, Join, MarkJoin, Project, Scan, Snapshot, Table, UnionAll, _conjuncts, _disjuncts
from .predicate_facts import integer_cut
from .types import BOOL, DATE_TIME_BOUNDS, INTEGER_TYPES, MAX_DATE, STRING_TYPES, integer_bounds, valid_numeric_payload


@dataclass(frozen=True)
class Sample:
    bound: RowBound
    tables: TableData


def unlift(expr: Expr):
    if expr.kind == "if" and expr.args[0].kind == "literal" and expr.args[0].value is True:
        return expr.args[1]
    return expr


def parsed_date(expr: Expr):
    if expr.kind == "text_call" and expr.fingerprint == "ParseDate" and expr.args[0].kind == "column":
        return expr.args[0].column
    return None


def iso_day(day: int):
    return (date(1970, 1, 1) + timedelta(days=day)).isoformat()


def _literal(test: Expr, sources):
    """Suggest one stored value satisfying an equality or membership test."""
    if test.kind not in ("eq", "in") or len(test.args) < 2:
        return None
    key, value = map(unlift, test.args[:2])
    if test.kind == "eq" and key.kind == "literal":
        key, value = value, key
    if ((day := parsed_date(key)) in sources
            and value.kind == "literal" and value.result_type == "Date"
            and type(value.value) is int and 0 <= value.value < MAX_DATE):
        return sources[day], iso_day(value.value)
    if (key.kind == "column" and value.kind == "literal" and type(value.value) in (str, int)
            and key.column in sources):
        return sources[key.column], value.value
    return None


def _assignments(expr, sources):
    """Treat each equality conjunction as a possible lookup row."""
    for term in _disjuncts(expr):
        by_table = defaultdict(dict)
        for test in _conjuncts(term):
            if test.kind == "eq" and (match := _literal(test, sources)):
                (table, field), value = match
                if type(value) is int:
                    by_table[table][field] = value
        for table, assignment in by_table.items():
            yield table, tuple(sorted(assignment.items()))


@dataclass(frozen=True)
class Interval:
    """Half-open range of integer, scaled Decimal or parsed day candidates."""

    low: int
    high: int
    parsed: bool = False

    def encode(self, value: int):
        if self.parsed:
            return iso_day(value) if 0 <= value < MAX_DATE else None
        return value

    def intersect(self, other):
        return Interval(max(self.low, other.low), min(self.high, other.high), self.parsed)


def _range(test, sources, tables):
    """Recognize filters with one literal cutoff, including lifted constants."""
    if test.kind not in ("lt", "lte", "gt", "gte"):
        return None
    test = integer_cut(test)
    left, right = map(unlift, test.args)
    reverse = left.kind == "literal"
    key, value = (right, left) if reverse else (left, right)
    if value.kind != "literal":
        return None

    def cut(lo, hi, point, *, parsed=False):
        if (test.kind in {"gt", "gte"}) != reverse:
            lo = max(lo, point + (test.kind in {"gt", "lt"}))
        else:
            hi = min(hi, point + (test.kind in {"gte", "lte"}))
        return Interval(lo, hi, parsed)

    if (day := parsed_date(key)) in sources and value.result_type == "Date" and type(value.value) is int:
        return sources[day], cut(0, MAX_DATE, value.value, parsed=True)
    if key.kind != "column" or key.column not in sources:
        return None
    name, column = sources[key.column]
    dtype = tables[name].column_map()[column].type
    if dtype in INTEGER_TYPES and value.result_type in INTEGER_TYPES and type(value.value) is int:
        return (name, column), cut(*integer_bounds(dtype), value.value)
    if dtype in DATE_TIME_BOUNDS and value.result_type == dtype and type(value.value) is int:
        return (name, column), cut(*DATE_TIME_BOUNDS[dtype], value.value)
    if (isinstance(value.value, decimal.Literal) and value.value.kind == decimal.FINITE
            and (number := decimal.parse_type(dtype)) and (limit := decimal.parse_type(value.result_type))
            and number.scale == limit.scale):
        end = 10**number.precision
        return (name, column), cut(1 - end, end, value.value.scaled)
    return None


def unit(field):
    if field.type in STRING_TYPES:
        return "a"
    if field.type == BOOL:
        return True
    if number := decimal.parse_type(field.type):
        return 10**number.scale if number.integral_digits else 1
    if valid_numeric_payload(field.type, 1):
        return 1
    return None


Field = tuple[str, str]


@dataclass
class Inputs:
    """Storage fields and direct references that can guide a candidate."""

    tables: dict[str, Table]
    visible: dict[str, set[str]]
    links: dict[Field, set[Field]]
    reads: Counter[str]
    sources: dict[str, Field]
    tests: dict[str, set[tuple[tuple[str, int], ...]]]
    literals: dict[Field, str | int]
    ranges: dict[Field, Interval]
    metrics: set[Field]
    distinct: set[tuple[str, Field]]

    def row(self, table: Table):
        return {c.name: unit(c) if not c.nullable or c.name in self.visible[table.name] else None
                for c in table.columns}

    def hidden_keys(self, table: Table) -> set[str]:
        return set(table.primary_key or ()) - self.visible[table.name]

    def sample(self, bound: RowBound, data: TableData) -> Sample | None:
        sizes = {name: len(rows) for name, rows in data.items()}
        if any(table_rows(bound, self.tables[name]) < size for name, size in sizes.items()):
            return None
        return Sample(cap_table_rows(at_most_rows(bound, max(sizes.values())), sizes), data)

    def defaults(self):
        rows = {name: self.row(table) for name, table in self.tables.items()}
        for (table, field), value in self.literals.items():
            rows[table][field] = value
        return rows


def extra_lookup(inputs: Inputs, data, facts, changed, *, duplicate_group=False):
    """Distinguish a missing lookup key from a missing grouping key.

    An unreferenced second lookup row tests multiplicity. For a changed
    attribute, instead put the second row in another group and add a fact
    for it, or copy every fact for a comparison between two groups.
    """
    for name, field in sorted(changed):
        table = inputs.tables[name]
        if len(data[name]) != 1 or not table.primary_key or len(table.primary_key) != 1:
            continue
        key, = table.primary_key
        columns = table.column_map()
        if columns[key].type not in INTEGER_TYPES:
            continue
        first, = data[name]
        if first[key] != 1:
            continue
        references = [(fact, ref) for fact, ref in sorted(inputs.links.get((name, key), ())) if fact in facts]
        if not references:
            continue
        second = {**first, key: 2}
        if field != key:
            if columns[field].type in STRING_TYPES:
                second[field] = "b"
            elif columns[field].type in INTEGER_TYPES:
                second[field] = 2
            elif columns[field].nullable:
                second[field] = None
            else:
                continue
        extra = {**data, name: [first, second]}
        if field == key and not duplicate_group:
            yield extra
            continue
        for fact, reference in references:
            rows = data[fact]
            hidden = inputs.hidden_keys(inputs.tables[fact])
            source = rows if duplicate_group else rows[:1]
            copies = [{**r, **{k: i for k in hidden}, reference: 2}
                      for i, r in enumerate(source, len(rows) + 1)]
            yield {**extra, fact: [*rows, *copies]}


def linked_copies(inputs: Inputs, base, field: Field, rows, *, fixed=None):
    """Vary a key and copy each neighboring row needed to keep its match."""
    name, key = field
    varying = defaultdict(set)
    for other, column in inputs.links.get(field, ()):
        if other != fixed:
            varying[other].add(column)
    data = {n: [row] for n, row in base.items()}
    data[name] = [{**row, key: i} for i, row in enumerate(rows, 1)]
    for other, columns in varying.items():
        fields = inputs.hidden_keys(inputs.tables[other]) | columns
        data[other] = [{**base[other], **{k: i for k in fields}} for i in range(1, len(rows) + 1)]
    return data


def linked_groups(inputs: Inputs, field: Field):
    """Make two groups and keep matches along a chain of references.

    Copy a table only when a reference changes. If a changed foreign
    key is outside its primary key, vary one primary component too and
    follow its own references. Visit each stored column at most once.
    """
    varying = defaultdict(set)
    pending = [field]
    while pending:
        name, column = pending.pop()
        if column in varying[name]:
            continue
        table = inputs.tables[name]
        if table.column_map()[column].type not in INTEGER_TYPES:
            return
        if not varying[name] and table.primary_key and column not in table.primary_key:
            hidden = inputs.hidden_keys(table)
            pending.append((name, min(hidden) if hidden else table.primary_key[0]))
        varying[name].add(column)
        pending.extend(sorted(inputs.links.get((name, column), ())))
    data = {n: [row] for n, row in inputs.defaults().items()}
    for name, columns in varying.items():
        row, = data[name]
        data[name] = [{**row, **dict.fromkeys(columns, i)} for i in (1, 2)]
    return data


def collect(snapshot: Snapshot) -> Inputs:
    """Gather candidate join links, constraints and aggregate arguments."""
    tables = snapshot.table_map()
    nodes = snapshot.plan.nodes
    scans = [s for s in nodes if isinstance(s, Scan)]
    reads = Counter(s.table for s in scans)
    sources, literals, ranges, alternatives = {}, {}, {}, {}
    visible, links, tests = defaultdict(set), defaultdict(set), defaultdict(set)
    metrics, distinct = set(), set()
    for scan in scans:
        for c in scan.columns + scan.predicate_columns:
            sources[c.output] = (scan.table, c.source)
            visible[scan.table].add(c.source)
    for node in nodes:
        if isinstance(node, (Filter, Scan)) and node.predicate is not None:
            for name, assignment in _assignments(node.predicate, sources):
                tests[name].add(assignment)
            for test in _conjuncts(node.predicate):
                if match := _literal(test, sources):
                    field, value = match
                    literals[field] = value
                elif interval := _range(test, sources, tables):
                    field, span = interval
                    ranges[field] = span.intersect(ranges.get(field, span))
        elif isinstance(node, Project):
            for item in node.columns:
                value = item.expression
                if value.kind == "cast_decimal":
                    value = value.args[0]
                if (value.kind == "if_present" and value.args[1].kind == "bound"
                        and value.args[1].depth == 0):
                    # A present stored value passes through COALESCE unchanged.
                    value = value.args[0]
                if (value.kind == "if" and value.args[1].kind == "column"
                        and unlift(value.args[2]).kind in ("literal", "null")):
                    # A conditional sum can partition one stored measure.
                    value = value.args[1]
                if value.kind == "column" and value.column in sources:
                    sources[item.output] = sources[value.column]
        elif isinstance(node, (Join, MarkJoin)):
            for key in node.keys:
                a, b = sources.get(key.left), sources.get(key.right)
                # When one port is a union of different fact tables, try
                # supplying the same references in each arm. These links
                # do not turn an ambiguous field into a unique source.
                known = a or b
                if not known:
                    continue
                targets = (b,) if a and b else alternatives.get(key.right if a else key.left, ())
                for target in targets:
                    if known[0] != target[0]:
                        links[known].add(target)
                        links[target].add(known)
        elif isinstance(node, UnionAll):
            # A field carried through all arms can be filtered above the union.
            for output, *columns in zip(node.output, *(arm.columns for arm in node.inputs)):
                fields = {sources.get(column) for column in columns}
                if len(fields) == 1 and None not in fields:
                    sources[output] = fields.pop()
                elif len(fields) > 1:
                    alternatives[output] = fields - {None}
        elif isinstance(node, Aggregate) and node.distinct_all:
            sources.update({out: sources[src] for out, src in node.key_sources() if src in sources})
        elif isinstance(node, Aggregate):
            for trait in node.aggregates:
                if trait.input not in sources:
                    continue
                if trait.function in ("sum", "avg"):
                    metrics.add(sources[trait.input])
                if trait.distinct and trait.function in ("avg", "count", "sum"):
                    distinct.add((trait.function, sources[trait.input]))
    for field, span in ranges.items():
        if span.low < span.high:
            table, column = field
            start = span.low if span.parsed else unit(tables[table].column_map()[column])
            literals.setdefault(field, span.encode(max(span.low, min(start, span.high - 1))))
    return Inputs(tables, visible, links, reads, sources, tests, literals, ranges, metrics, distinct)
