"""Suggest small databases for aggregates with duplicate-sensitive inputs.

These are untrusted examples. Literal collection need not establish
lineage or satisfy the filters. Only a separate explicit replay can
establish a difference on the original comparison.
"""

import time
from collections import Counter, defaultdict

from .bounds import RowBound, default_rows
from .deadline import ConstructionTimeout, DeadlineUnavailable, construction_deadline
from .deviation_samples import deviation_inputs
from .errors import VerificationError
from .floating_replay import REPEATED_MEAN_INPUT
from .ir import Aggregate, Filter, Join, Scan, Snapshot, _conjuncts
from .lookup_inputs import Field, Inputs, collect
from .problem import Result
from .row_samples import terminal_sort
from .types import INTEGER_TYPES, STRING_TYPES
from .union_samples import union_inputs


_MAX_ROWS = 6
_MAX_SAMPLES = 4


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


def _extra_lookup(inputs: Inputs, data, facts, changed, *, reference_key=False):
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
        if field == key and not reference_key:
            yield extra
            continue
        for fact, reference in references:
            rows = data[fact]
            hidden = inputs.hidden_keys(inputs.tables[fact])
            row = {**rows[0], **{k: len(rows) + 1 for k in hidden}, reference: 2}
            yield {**extra, fact: [*rows, row]}


def _linked_copies(inputs: Inputs, base, field: Field, rows, *, fixed=None):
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


def _duplicate_inputs(inputs: Inputs, metric: Field, *, mean: bool):
    """Repeat one value. A mean needs another value with a lower frequency.

    A measure can belong to the referencing table or to the lookup.
    In the latter case repeat the reference, keeping the lookup key
    unique. A hidden storage key can distinguish equal fact rows.
    """
    name, column = metric
    target = inputs.tables[name]
    base = inputs.defaults()
    value = base[name][column]
    if value is None or (mean and type(value) is not int):
        return

    def repeat(table, field, first, last):
        hidden = inputs.hidden_keys(inputs.tables[table])
        values = (first, first, last) if mean else (first, first)
        return [{**base[table], **{k: i for k in hidden}, field: value}
                for i, value in enumerate(values, start=1)]

    data = {n: [row] for n, row in base.items()}
    if not target.primary_key or inputs.hidden_keys(target):
        yield {**data, name: repeat(name, column, value, 4 * value if mean else None)}
        return
    if len(target.primary_key) > 1:
        # Try the least connected component first. This can keep all
        # lookup dimensions and group keys fixed, even when two fact
        # tables must agree on every part of the key.
        rows = repeat(name, column, value, 4 * value if mean else None)
        keys = ((name, k) for k in target.primary_key if k != column and type(base[name][k]) is int)
        for field in sorted(keys, key=lambda x: len(inputs.links.get(x, ()))):
            yield _linked_copies(inputs, base, field, rows)
        return
    if mean and column in target.primary_key:
        return
    key, = target.primary_key
    if mean:
        data[name] = [{**base[name], key: i, column: m * value} for i, m in ((1, 1), (2, 4))]
    for fact, reference in sorted(inputs.links.get((name, key), ())):
        table = inputs.tables[fact]
        if not table.primary_key or inputs.hidden_keys(table):
            yield {**data, fact: repeat(fact, reference, data[name][0][key], 2)}


def _equal_mean_inputs(inputs: Inputs, metric: Field):
    """Try three copies even when the measure is itself a grouping key.

    A visible unique key can prevent duplicating a measurement. Repeat
    three references to it instead, supplying matching lookup or existence
    rows for each reference. These are guesses about the join graph.
    """
    name, column = metric
    source = inputs.tables[name]
    if source.column_map()[column].type not in ("Int64", "Uint64"):
        return
    base = inputs.defaults()
    base[name][column] = REPEATED_MEAN_INPUT
    one = {n: [row] for n, row in base.items()}

    def copies(table):
        varying = inputs.hidden_keys(inputs.tables[table])
        return [{**base[table], **{k: i for k in varying}} for i in (1, 2, 3)]

    if not source.primary_key or inputs.hidden_keys(source):
        yield {**one, name: copies(name)}
        return
    if len(source.primary_key) != 1:
        return
    for fact, reference in sorted(inputs.links.get((name, source.primary_key[0]), ())):
        table = inputs.tables[fact]
        if not table.primary_key or inputs.hidden_keys(table):
            yield {**one, fact: copies(fact)}
            continue
        if len(table.primary_key) != 1 or table.primary_key[0] == reference:
            continue
        yield _linked_copies(inputs, base, (fact, table.primary_key[0]), [base[fact]] * 3, fixed=name)


def _repeated_metric(snapshot, rows):
    """Some groups need repeated facts even when every table is scanned once."""
    return any(t.function == "stddev_samp" or
               (t.distinct and (t.function in ("sum", "count") or (t.function == "avg" and rows >= 3)))
               for n in snapshot.plan.nodes if isinstance(n, Aggregate) for t in n.aggregates)


def _null_order_change(pair):
    a, b = map(terminal_sort, pair)
    return (a is not None and b is not None
            and any(x.nulls_first != y.nulls_first for x, y in zip(a.order, b.order))
            and any(isinstance(n, Aggregate) and n.keys for s in pair for n in s.plan.nodes))


def _date_probe(pair):
    """Look for aggregates over dates split between two parts of a range."""
    for snapshot in pair:
        nodes = snapshot.plan.nodes
        if not any(isinstance(n, Aggregate) for n in nodes):
            continue
        if any(x.kind == "text_call" and x.fingerprint == "ParseDate"
               for n in nodes if isinstance(n, Filter) for term in _conjuncts(n.predicate)
               if term.kind in {"lt", "lte", "gt", "gte"} for x in term.args):
            return True
    return False


def _dated_pairs(inputs: Inputs, other: Snapshot):
    """Supply facts at both endpoints and cross just one changed cutoff."""
    dates = [(field, span) for field, span in inputs.ranges.items() if span.parsed and span.high - span.low >= 2]
    if not dates:
        return
    ranges = collect(other).ranges
    base = inputs.defaults()
    for axis, span in dates:
        name, day = axis
        key = inputs.tables[name].primary_key
        if not key or len(key) != 1 or (name, key[0]) not in inputs.links:
            continue
        pair = [{**base[name], day: span.encode(v)} for v in (span.low, span.high - 1)]
        for field, cut in inputs.ranges.items():
            if cut == ranges.get(field):
                continue
            table, column = field
            for index, edge in enumerate((cut.low - 1, cut.high)):
                value = cut.encode(edge)
                if value is None:
                    continue
                data = _linked_copies(inputs, base, (name, key[0]), pair)
                if field == axis:
                    data[name][index][day] = value
                else:
                    data[table] = [{**r, column: value} for r in data[table]]
                yield data


def has_aggregate_probe(pair, bound: RowBound) -> bool:
    rows = default_rows(bound)
    return (rows >= 2 and all(isinstance(s, Snapshot) for s in pair)
            and (any(_repeated_metric(s, rows) for s in pair) or _null_order_change(pair) or _date_probe(pair)))


def _ordered_groups(snapshot, inputs: Inputs):
    """Make one group entirely NULL and another nonempty on a measure.

    Vary a grouping field in as few aggregates as possible. On a rollup
    this leaves the totals shared and splits only the detailed groups.
    """
    fields = Counter(inputs.sources[k] for g in snapshot.plan.nodes if isinstance(g, Aggregate)
                     for k in g.keys if k in inputs.sources)
    base = {n: [row] for n, row in inputs.defaults().items()}
    measures = defaultdict(list)
    for name, column in sorted(inputs.metrics):
        if inputs.tables[name].column_map()[column].nullable:
            measures[name].append(column)
    for field in sorted(fields, key=fields.get):
        for data in _extra_lookup(inputs, base, measures.keys(), (field,), reference_key=True):
            for name, columns in measures.items():
                if name != field[0] and len(data[name]) == 2:
                    first, second = data[name]
                    for column in columns:
                        yield {**data, name: [{**first, column: None}, second]}


def _distinct_inputs(snapshot, inputs: Inputs, rows):
    keyed_means = {inputs.sources[t.input] for g in snapshot.plan.nodes if isinstance(g, Aggregate)
                   for t in g.aggregates if t.distinct and t.function == "avg"
                   and t.input in g.keys and t.input in inputs.sources}
    for function, metric in sorted(inputs.distinct):
        if function == "avg" and rows < 3:
            continue
        if function == "avg" and metric in keyed_means:
            yield from _equal_mean_inputs(inputs, metric)
        yield from _duplicate_inputs(inputs, metric, mean=function == "avg")


def _neighboring_groups(inputs: Inputs, changed, rows):
    for name in sorted(inputs.tests):
        table = inputs.tables[name]
        if inputs.reads[name] < 2 or not table.primary_key or len(table.primary_key) != 1:
            continue
        refs = defaultdict(set)
        for target, key in inputs.links[name, table.primary_key[0]]:
            refs[target].add(key)
        measures = sorted(m for m in inputs.metrics if m[0] in refs)
        for groups in _groups(table, inputs.tests[name]):
            if len(groups) > rows:
                continue
            for metric in measures:
                data = _populate(inputs, name, refs, groups, metric)
                if not data:
                    continue
                # Spend extra probes on the smallest complete test for
                # a group with both a predecessor and a successor.
                if changed and len(groups) == 3:
                    yield from _extra_lookup(inputs, data, refs, changed)
                yield data


def _suggest(snapshot, other, inputs: Inputs, changed, rows, order_changed):
    yield from deviation_inputs(snapshot, other, inputs, changed)
    if order_changed:
        yield from _ordered_groups(snapshot, inputs)
    yield from _dated_pairs(inputs, other)
    yield from _distinct_inputs(snapshot, inputs, rows)
    yield from union_inputs(snapshot, other, inputs, changed)
    yield from _neighboring_groups(inputs, changed, rows)


def lookup_samples(pair: tuple[Snapshot, Snapshot], bound: RowBound):
    """Offer a few complete inputs under the caller's original restrictions."""
    if default_rows(bound) < 2 or any(
        not isinstance(s, Snapshot) or s.stage_graph is not None or s.plan.subplans
        or any(t.derived_from is not None for t in s.tables) for s in pair
    ):
        return

    def keys(side):
        return {k for node in side.plan.nodes if isinstance(node, Join) for k in node.keys}

    changed_keys = {c for edge in keys(pair[0]) ^ keys(pair[1]) for c in (edge.left, edge.right)}
    order_changed = _null_order_change(pair)
    dates = _date_probe(pair)
    rows = default_rows(bound)
    seen = []
    for side, other in (pair, pair[::-1]):
        reads = [s.table for s in side.plan.nodes if isinstance(s, Scan)]
        repeated = 2 <= len(set(reads)) < len(reads)
        if not (dates or order_changed or repeated or _repeated_metric(side, rows)):
            continue
        inputs = collect(side)
        changed = {inputs.sources[c] for c in changed_keys if c in inputs.sources}
        for data in _suggest(side, other, inputs, changed, rows, order_changed):
            candidate = inputs.sample(bound, data)
            if candidate is not None and candidate not in seen:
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
