"""Try paired readings in groups identified by a lookup.

The lookup key identifies one reading, while another attribute (for
example a month) identifies its group. Multiple readings can therefore
share a label even when both tables have unique keys. These are input
suggestions only. The original plans must refute agreement independently.
"""

from collections import defaultdict
from dataclasses import dataclass

from .floating_replay import DEVIATION_PAIR, REPEATED_MEASURES, UNIT_COEFFICIENT_PAIR
from .ir import Aggregate, Filter, Snapshot, Sort
from .lookup_inputs import Field, Inputs, collect
from .types import INTEGER_TYPES


@dataclass(frozen=True)
class _Groups:
    lookup: str
    key: str
    reference: str
    label: str
    first: int
    last: int


def _labels(inputs: Inputs, name: str):
    values = defaultdict(set)
    for assignment in inputs.tests.get(name, ()):
        for field, value in assignment:
            values[field].add(value)
    return values


def _groups(inputs: Inputs, fact: str):
    for name, table in inputs.tables.items():
        if not table.primary_key or len(table.primary_key) != 1:
            continue
        key, = table.primary_key
        fields = table.column_map()
        if fields[key].type not in INTEGER_TYPES:
            continue
        for target, ref in sorted(inputs.links.get((name, key), ())):
            if target != fact:
                continue
            for label, values in sorted(_labels(inputs, name).items()):
                if label != key and len(values) == 2 and fields[label].type in INTEGER_TYPES:
                    yield _Groups(name, key, ref, label, *sorted(values))


def _variants(inputs: Inputs, changed: set[Field], ordered: set[Field], data, fact, lookup):
    """Miss a secondary lookup, split the groups or create two complete pairs."""
    for name, key in sorted(changed | ordered):
        if name in (fact, lookup) or inputs.tables[name].primary_key != (key,):
            continue
        if data[name][0][key] != 1:
            continue
        for target, ref in sorted(inputs.links.get((name, key), ())):
            if target != fact:
                continue
            second = [*data[name], {**data[name][0], key: 2}]
            if (name, key) in ordered:
                # One pair is insensitive to the ordering direction.
                copies = [{**row, ref: 2} for row in data[fact]]
                yield {**data, fact: [*data[fact], *copies], name: second}
            if (name, key) not in changed:
                continue
            if (fact, ref) in changed:
                # The link into the secondary lookup changed.
                yield {**data, fact: [{**row, ref: 2} for row in data[fact]]}
            else:
                # A comparison between groups changed. Make both lookups
                # succeed but give the second group a different key.
                rows = [{**row, ref: 1 if i < len(DEVIATION_PAIR) else 2} for i, row in enumerate(data[fact])]
                yield {**data, fact: rows, name: second}


def _paired(inputs, other, changed, metric, groups: _Groups, filters, ordered):
    fact, measure = metric
    lookup, key, ref, label = groups.lookup, groups.key, groups.reference, groups.label
    base = inputs.defaults()
    first, last = groups.first, groups.last

    def sample(left, right):
        points = [(first, v) for v in left] + [(last, v) for v in right]
        rows = {name: [row] for name, row in base.items()}
        rows[lookup] = [{**base[lookup], key: i, label: group} for i, (group, _) in enumerate(points, 1)]
        rows[fact] = [{**base[fact], ref: i, measure: value} for i, (_, value) in enumerate(points, 1)]
        return rows

    remaining = _labels(other, lookup).get(label, set())
    # A missing group restriction can let a group join with itself.
    if remaining == {first}:
        yield sample(DEVIATION_PAIR, ())
    if remaining == {last}:
        yield sample((), DEVIATION_PAIR)
    if ("avg", metric) in inputs.distinct ^ other.distinct:
        yield sample(REPEATED_MEASURES, DEVIATION_PAIR)
        yield sample(DEVIATION_PAIR, REPEATED_MEASURES)
    data = sample(DEVIATION_PAIR, DEVIATION_PAIR)
    yield from _variants(inputs, changed, ordered, data, fact, lookup)
    for field, value in sorted(inputs.literals.items()):
        if field[0] == lookup and field[1] != label and type(value) is int and field not in other.literals:
            yield {**data, lookup: [{**row, field[1]: value + 1} for row in data[lookup]]}
    if (fact, ref) in changed:
        # Without a matching predicate each reading may reach both groups.
        yield sample(DEVIATION_PAIR[:1], DEVIATION_PAIR[1:])
    if filters & {("gt", "gte"), ("gte", "gt"), ("lt", "lte"), ("lte", "lt")}:
        # A non-strict comparison can admit a rounded coefficient of one.
        yield sample(DEVIATION_PAIR, UNIT_COEFFICIENT_PAIR)
        yield sample(UNIT_COEFFICIENT_PAIR, DEVIATION_PAIR)
    if any(dst in ("literal", None) for _, dst in filters):
        # A missing cutoff can admit a group with no variation, or even
        # a singleton with zero mean.
        yield sample(DEVIATION_PAIR, (0, 0))
        yield sample((0,), (0,))
        yield sample(DEVIATION_PAIR, (0,))
    yield data


def deviation_inputs(side: Snapshot, peer: Snapshot, inputs: Inputs, changed: set[Field]):
    metrics = {inputs.sources[t.input] for group in side.plan.nodes if isinstance(group, Aggregate)
               for t in group.aggregates if t.function == "stddev_samp" and t.input in inputs.sources}
    if not metrics:
        return
    other = collect(peer)
    peers = peer.plan.node_map()
    filters, ordered = set(), set()
    for node in side.plan.nodes:
        match = peers.get(node.id)
        if isinstance(node, Sort) and isinstance(match, Sort):
            ordered.update(inputs.sources[k.column] for k in set(node.order) ^ set(match.order)
                           if k.column in inputs.sources)
        if isinstance(node, Filter):
            target = match.predicate.kind if isinstance(match, Filter) else None
            if node.predicate.kind != target:
                filters.add((node.predicate.kind, target))
    for metric in sorted(metrics):
        name, measure = metric
        if inputs.tables[name].column_map()[measure].type in INTEGER_TYPES:
            for groups in _groups(inputs, name):
                yield from _paired(inputs, other, changed, metric, groups, filters, ordered)
