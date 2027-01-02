"""Suggest small joined inputs spanning both ends of a date interval.

A conditional aggregate can need contributions from both periods.
Every proposed date and its linked rows are checked on both plans.
"""

from collections import Counter

from .ir import Aggregate, Filter, Snapshot, _conjuncts
from .lookup_inputs import Inputs, collect, extra_lookup, iso_day, linked_copies, parsed_date, unlift
from .row_samples import terminal_sort
from .types import INTEGER_TYPES, MAX_DATE, MICROS_PER_UNIT


def date_probe(pair):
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


def _boundaries(inputs: Inputs, ranges, pair, axis):
    """Cross one altered range cutoff and leave all other values alone."""
    for field, cut in inputs.ranges.items():
        if cut == ranges.get(field):
            continue
        table, column = field
        for index, edge in enumerate((cut.low - 1, cut.high)):
            value = cut.encode(edge)
            if value is None:
                continue
            rows = [{**r, column: value} if field != axis or i == index else r
                    for i, r in enumerate(pair[table])]
            yield {**pair, table: rows}


def _imbalanced(inputs: Inputs, base, link, day, span, facts):
    """Repeat one contribution and match its total on the other side."""
    if span.high - span.low < 3:
        return
    for function, (name, column) in sorted(inputs.distinct):
        value = base[name][column]
        if function != "sum" or name not in facts or type(value) is not int:
            continue
        for end, neighbor, opposite in ((span.low, span.low + 1, span.high - 1),
                                        (span.high - 1, span.high - 2, span.low)):
            days = [{**base[link[0]], day: span.encode(v)} for v in (end, neighbor, opposite)]
            data = linked_copies(inputs, base, link, days)
            data[name][-1][column] = 2 * value
            yield data


def _order_changes(snapshot, other, inputs):
    left, right = map(terminal_sort, (snapshot, other))
    if left is not None and right is not None:
        for a, b in zip(left.order, right.order):
            if a != b and a.column in inputs.sources:
                yield inputs.sources[a.column]


def _separate_columns(inputs, base, predicates):
    """Two initially equal quantities can prevent a date filter from firing."""
    for test in predicates:
        if test.kind not in ("gt", "lt") or any(a.kind != "column" for a in test.args):
            continue
        x, y = test.args if test.kind == "gt" else test.args[::-1]
        high, low = (inputs.sources.get(arg.column) for arg in (x, y))
        if not high or not low or high == low or high in inputs.literals:
            continue
        table, column = high
        value = base[table][column]
        if (type(value) is int and value == base[low[0]][low[1]]
                and all(inputs.tables[t].column_map()[c].type in INTEGER_TYPES for t, c in (high, low))):
            base[table][column] = value + 1


def _day_offset(test, sources):
    """Recognize the same stored day on both sides of a shifted comparison."""
    if test.kind not in ("lt", "lte", "gt", "gte"):
        return None
    left, right = test.args
    day, shifted = (left, right) if parsed_date(left) else (right, left)
    if shifted.kind not in ("add", "sub") or shifted.result_type != "Date":
        return None
    axis = sources.get(parsed_date(day))
    start, delta = map(unlift, shifted.args)
    if (not axis or sources.get(parsed_date(start)) != axis or delta.kind != "literal"
            or delta.result_type != "Interval" or type(delta.value) is not int):
        return None
    days, remainder = divmod(abs(delta.value), MICROS_PER_UNIT["Date"])
    return (axis, days) if not remainder and 0 < days < MAX_DATE else None


def _offset_dates(snapshot, other, inputs):
    """Compare two aliases of one stored day at an exact interval boundary."""
    filters = [n for n in snapshot.plan.nodes if isinstance(n, Filter)]
    others = other.plan.node_map()
    for where in filters:
        if where == others.get(where.id):
            continue
        for test in _conjuncts(where.predicate):
            offset = _day_offset(test, inputs.sources)
            if not offset:
                continue
            (name, field), days = offset
            key = inputs.tables[name].primary_key
            if not key or len(key) != 1:
                continue
            base = inputs.defaults()
            _separate_columns(inputs, base, (t for f in filters for t in _conjuncts(f.predicate)))
            rows = [{**base[name], key[0]: i, field: iso_day(day)} for i, day in enumerate((0, days), 1)]
            # Keep one fact per table. Try a table with two references
            # first, pointing only one of them at the second day.
            refs = inputs.links.get((name, key[0]), ())
            counts = Counter(t for t, _ in refs)
            for table, ref in sorted(refs, key=lambda x: (-counts[x[0]], x)):
                yield {**{k: [v] for k, v in base.items()}, name: rows, table: [{**base[table], ref: 2}]}


def date_inputs(snapshot: Snapshot, other: Snapshot, inputs: Inputs, changed):
    yield from _offset_dates(snapshot, other, inputs)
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
        link = name, key[0]
        facts = {n for n, _ in inputs.links[link]}
        days = [{**base[name], day: span.encode(v)} for v in (span.low, span.high - 1)]
        pair = linked_copies(inputs, base, link, days)
        yield from _boundaries(inputs, ranges, pair, axis)
        if link in changed:
            # One fact can supply both periods after dropping a lookup key.
            for fact in sorted(facts):
                yield {**pair, fact: pair[fact][:1]}
        yield from _imbalanced(inputs, base, link, day, span, facts)
        order = _order_changes(snapshot, other, inputs)
        yield from extra_lookup(inputs, pair, facts, order, duplicate_group=True)
