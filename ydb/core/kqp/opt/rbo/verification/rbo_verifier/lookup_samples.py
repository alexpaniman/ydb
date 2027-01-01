"""Suggest small databases for aggregates with duplicate-sensitive inputs.

These are untrusted examples. Literal collection need not establish
lineage or satisfy the filters. Only a separate explicit replay can
establish a difference on the original comparison.
"""

import time
from collections import Counter, defaultdict
from dataclasses import dataclass

from . import decimal
from .bounds import RowBound, at_most_rows, cap_table_rows, default_rows, table_rows
from .deadline import ConstructionTimeout, DeadlineUnavailable, construction_deadline
from .errors import VerificationError
from .input_binding import TableData
from .ir import Aggregate, Expr, Filter, Join, Project, Scan, Snapshot, Table, _conjuncts, _disjuncts
from .problem import Result
from .types import BOOL, INTEGER_TYPES, STRING_TYPES, valid_numeric_payload


_MAX_ROWS = 6
_MAX_SAMPLES = 4


@dataclass(frozen=True)
class Sample:
    bound: RowBound
    tables: TableData


def _literal(test: Expr, sources):
    """Suggest one stored value satisfying an equality or membership test."""
    if test.kind not in ("eq", "in") or len(test.args) < 2:
        return None
    key, value = test.args[:2]
    if test.kind == "eq" and key.kind == "literal":
        key, value = value, key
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


def _groups(table, tests):
    """Visit different keys and both sides of a partial restriction.

    If one branch admits every value of a field and another branch
    admits only its low endpoint, try two rows in the broad branch
    and a pair straddling the cutoff in the narrow branch. Two
    adjacent values in the broad branch also exercise self-joins
    on a predecessor or successor with a missing neighbor.
    """
    if not 3 <= len(tests) <= _MAX_ROWS:
        return
    fields = table.column_map()
    names = {name for test in tests for name, _ in test}
    if not names or any(fields[k].type not in INTEGER_TYPES or k in table.primary_key for k in names):
        return
    rows = [dict(test) for test in sorted(tests)]
    complete = [r for r in rows if r.keys() == names]
    if len(complete) >= 3:
        yield complete
    for partial in rows:
        remaining = names - partial.keys()
        if len(remaining) != 1 or len(complete) < 2:
            continue
        key, = remaining
        lo, hi = min(r[key] for r in complete), max(r[key] for r in complete)
        if lo == hi:
            continue
        pair = [{**partial, key: x} for x in (lo, hi)]
        for row in complete:
            if row[key] == lo:
                other = None if fields[key].nullable else lo - 1
            elif row[key] == hi:
                other = hi + 1
            else:
                continue
            yield [*pair, row, {**row, key: other}]
        yield [pair[0], {**partial, key: lo + 1}]
        # A rank can have both a predecessor and a successor with
        # just one additional row in another branch.
        yield [*pair, complete[-1]]


def _unit(field):
    if field.type in STRING_TYPES:
        return "a"
    if field.type == BOOL:
        return True
    if number := decimal.parse_type(field.type):
        return 10**number.scale if number.integral_digits else 1
    if valid_numeric_payload(field.type, 1):
        return 1
    return None


_Field = tuple[str, str]


@dataclass
class _Inputs:
    """Storage fields and direct references that can guide a candidate."""

    tables: dict[str, Table]
    visible: dict[str, set[str]]
    links: dict[_Field, set[_Field]]

    def row(self, table: Table):
        return {c.name: _unit(c) if not c.nullable or c.name in self.visible[table.name] else None
                for c in table.columns}

    def hidden_keys(self, table: Table) -> set[str]:
        return set(table.primary_key or ()) - self.visible[table.name]

    def sample(self, bound: RowBound, data: TableData) -> Sample | None:
        sizes = {name: len(rows) for name, rows in data.items()}
        if any(table_rows(bound, self.tables[name]) < size for name, size in sizes.items()):
            return None
        return Sample(cap_table_rows(at_most_rows(bound, max(sizes.values())), sizes), data)


def _populate(inputs, lookup, refs, groups, metric):
    """One fact per lookup, all other dimensions shared. Vary one measure."""
    result = {}
    for table in inputs.tables.values():
        name = table.name
        values = inputs.row(table)
        varying = set(refs.get(name, ()))
        if name == lookup:
            varying.update(table.primary_key)
        elif varying:
            # Give each occurrence its own unread part of a compound key.
            varying.update(inputs.hidden_keys(table))
        if not varying:
            result[name] = [values]
            continue
        result[name] = []
        for i, group in enumerate(groups):
            row = {**values, **{k: i + 1 for k in varying}}
            if name == lookup:
                row.update(group)
            if metric[0] == name:
                key = metric[1]
                if type(row[key]) is not int:
                    return None
                row[key] *= 2 * i + 1
            result[name].append(row)
    return result


def _extra_lookup(inputs: _Inputs, data, facts, changed):
    """Distinguish a missing lookup key from a missing grouping key.

    An unreferenced second lookup row tests multiplicity. For a changed
    attribute, instead put the second row in another group and add a fact
    for it. Never rely on column names to establish a correspondence.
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
        if field == key:
            yield extra
            continue
        for fact, reference in references:
            rows = data[fact]
            hidden = inputs.hidden_keys(inputs.tables[fact])
            row = {**rows[0], **{k: len(rows) + 1 for k in hidden}, reference: 2}
            yield {**extra, fact: [*rows, row]}


def _mean_inputs(inputs: _Inputs, metric: _Field, literals):
    """Give one value two occurrences and another value one.

    A measure can belong to the referencing table or to the lookup.
    In the latter case repeat the reference, keeping the lookup key
    unique. A hidden storage key can distinguish equal fact rows.
    """
    name, column = metric
    target = inputs.tables[name]
    unit = _unit(target.column_map()[column])
    if type(unit) is not int:
        return
    base = {name: inputs.row(table) for name, table in inputs.tables.items()}
    for (table, field), value in literals.items():
        base[table][field] = value
    def repeat(table, field, first, last):
        hidden = inputs.hidden_keys(inputs.tables[table])
        return [{**base[table], **{k: i for k in hidden}, field: value}
                for i, value in enumerate((first, first, last), start=1)]

    data = {n: [row] for n, row in base.items()}
    if not target.primary_key or inputs.hidden_keys(target):
        yield {**data, name: repeat(name, column, unit, 4 * unit)}
        return
    if len(target.primary_key) != 1 or column in target.primary_key:
        return
    key, = target.primary_key
    data[name] = [{**base[name], key: i, column: m * unit} for i, m in ((1, 1), (2, 4))]
    for fact, reference in sorted(inputs.links.get((name, key), ())):
        table = inputs.tables[fact]
        if not table.primary_key or inputs.hidden_keys(table):
            yield {**data, fact: repeat(fact, reference, 1, 2)}


def has_distinct_mean(snapshot, bound: RowBound) -> bool:
    """Different frequencies need at least three input rows in this search."""
    return (default_rows(bound) >= 3 and isinstance(snapshot, Snapshot)
            and any(t.function == "avg" and t.distinct
                    for n in snapshot.plan.nodes if isinstance(n, Aggregate) for t in n.aggregates))


def _suggest(snapshot, bound, changed_keys):
    tables = snapshot.table_map()
    nodes = snapshot.plan.nodes
    scans = [s for s in nodes if isinstance(s, Scan)]
    reads = Counter(s.table for s in scans)
    if not has_distinct_mean(snapshot, bound) and (len(reads) < 2 or max(reads.values()) < 2):
        return
    sources = {}
    inputs = _Inputs(tables, defaultdict(set), defaultdict(set))
    for scan in scans:
        for c in scan.columns + scan.predicate_columns:
            sources[c.output] = (scan.table, c.source)
            inputs.visible[scan.table].add(c.source)
    tests, metrics, means, literals = defaultdict(set), set(), set(), {}
    for node in nodes:
        if isinstance(node, (Filter, Scan)) and node.predicate is not None:
            for name, assignment in _assignments(node.predicate, sources):
                tests[name].add(assignment)
            for test in _conjuncts(node.predicate):
                if match := _literal(test, sources):
                    field, value = match
                    literals[field] = value
        elif isinstance(node, Project):
            for item in node.columns:
                value = item.expression
                if value.kind == "cast_decimal":
                    value = value.args[0]
                if value.kind == "column" and value.column in sources:
                    sources[item.output] = sources[value.column]
        elif isinstance(node, Join):
            for key in node.keys:
                a, b = sources.get(key.left), sources.get(key.right)
                if a and b and a[0] != b[0]:
                    inputs.links[a].add(b)
                    inputs.links[b].add(a)
        elif isinstance(node, Aggregate):
            for trait in node.aggregates:
                if trait.function in ("sum", "avg") and trait.input in sources:
                    metrics.add(sources[trait.input])
                    if trait.function == "avg" and trait.distinct:
                        means.add(sources[trait.input])
    changed = {sources[c] for c in changed_keys if c in sources}
    if default_rows(bound) >= 3:
        for metric in sorted(means):
            for data in _mean_inputs(inputs, metric, literals):
                if sample := inputs.sample(bound, data):
                    yield sample
    for name in sorted(tests):
        table = tables[name]
        if reads[name] < 2 or not table.primary_key or len(table.primary_key) != 1:
            continue
        refs = defaultdict(set)
        for target, key in inputs.links[name, table.primary_key[0]]:
            refs[target].add(key)
        measures = sorted(m for m in metrics if m[0] in refs)
        for groups in _groups(table, tests[name]):
            if len(groups) > default_rows(bound):
                continue
            for metric in measures:
                data = _populate(inputs, name, refs, groups, metric)
                if not data:
                    continue
                # Spend extra probes on the smallest complete test for
                # a group with both a predecessor and a successor.
                if changed and len(groups) == 3:
                    for alternative in _extra_lookup(inputs, data, refs, changed):
                        if sample := inputs.sample(bound, alternative):
                            yield sample
                if sample := inputs.sample(bound, data):
                    yield sample


def lookup_samples(pair: tuple[Snapshot, Snapshot], bound: RowBound):
    """Offer a few complete inputs under the caller's original restrictions."""
    if default_rows(bound) < 2 or any(
        not isinstance(s, Snapshot) or s.stage_graph is not None or s.plan.subplans
        or any(t.derived_from is not None for t in s.tables) for s in pair
    ):
        return

    def keys(side):
        return {(k.left, k.right) for node in side.plan.nodes if isinstance(node, Join) for k in node.keys}

    changed = {c for edge in keys(pair[0]) ^ keys(pair[1]) for c in edge}
    seen = []
    for side in pair:
        for candidate in _suggest(side, bound, changed):
            if candidate not in seen:
                yield candidate
                seen.append(candidate)
                if len(seen) == _MAX_SAMPLES:
                    return


def lookup_difference(pair, bound, solver, observation, budget_ms: int) -> Result | None:
    """Spend a bounded fraction of the comparison budget on concrete probes."""
    from .verify import replay_transformation_input

    if budget_ms < 100 or default_rows(bound) < 2:
        return None
    deadline = time.monotonic() + budget_ms / 1000
    try:
        with construction_deadline(budget_ms // 4):
            samples = tuple(lookup_samples(pair, bound))
        for sample in samples:
            # Reserve time for both construction and solver replay.
            share = int(500 * (deadline - time.monotonic()))
            if share <= 0:
                break
            try:
                checked = replay_transformation_input(
                    *pair, sample.bound, solver, sample.tables, observation_snapshot=observation,
                    timeout_ms=share, construction_timeout_ms=share)
            except VerificationError:
                # The generated data can violate input types or restrictions.
                continue
            if checked.status == "COUNTEREXAMPLE" and checked.witness is not None:
                return checked
    except (ConstructionTimeout, DeadlineUnavailable):
        pass
    return None
