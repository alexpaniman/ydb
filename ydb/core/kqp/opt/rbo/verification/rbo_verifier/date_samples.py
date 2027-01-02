"""Suggest small joined inputs spanning both ends of a date interval.

A conditional aggregate can need contributions from both periods.
Every proposed date and its linked rows are checked on both plans.
"""

from .ir import Aggregate, Filter, Snapshot, _conjuncts
from .lookup_inputs import Inputs, collect, extra_lookup, linked_copies
from .row_samples import terminal_sort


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


def date_inputs(snapshot: Snapshot, other: Snapshot, inputs: Inputs, changed):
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
