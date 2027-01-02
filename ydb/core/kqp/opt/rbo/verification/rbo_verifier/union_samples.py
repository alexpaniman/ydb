"""Try two groups of a lookup table shared across UNION branches.

A single nonempty branch can expose a changed filter or key. A change
above the union can instead require records from two branches. Nothing
in this module can discharge a comparison. The caller must replay the
full plans including every empty input.
"""

from collections import defaultdict
from dataclasses import dataclass

from .ir import Filter, Scan, Snapshot, UnionAll, plan_node_inputs
from .lookup_inputs import Inputs
from .types import INTEGER_TYPES


@dataclass(frozen=True)
class _Arm:
    name: str
    rows: list[dict]
    amounts: tuple[str, ...]
    # Other lookup table -> (its key, the reference on the fact).
    lookups: dict[str, tuple[str, str]]
    # Multi-column joins, including optional details for each fact.
    details: dict[str, dict[str, str]]


def _arm(inputs: Inputs, base, name, reference, axis) -> _Arm:
    """One fact per group. Vary amounts and the non-lookup part of the key."""
    links = defaultdict(dict)
    for field in sorted(inputs.visible[name]):
        for other, key in sorted(inputs.links.get((name, field), ())):
            if other != axis:
                links[other][key] = field
    lookups, details = {}, {}
    for other, pairs in links.items():
        key = inputs.tables[other].primary_key
        if key and len(key) == 1 and key[0] in pairs:
            lookups[other] = key[0], pairs[key[0]]
        elif len(pairs) > 1:
            details[other] = pairs
    primary = set(inputs.tables[name].primary_key or ())
    shared = {field for _, field in lookups.values()}
    amounts = tuple(k for k in sorted(inputs.visible[name] - primary - shared - {reference})
                    if type(base[name][k]) is int and (name, k) not in inputs.literals)
    first = {**base[name], reference: 1}
    second = {**first, **{k: 2 for k in primary - shared}, reference: 2,
              **{k: 3 * first[k] for k in amounts}}
    return _Arm(name, [first, second], amounts, lookups, details)


def _focus(side: Snapshot, other: Snapshot, facts):
    """Prefer an innermost union input containing a changed operator.

    Track one fact per node, even when many branches reuse a subplan.
    """
    peers = other.plan.node_map()
    changed, source = set(), {}
    for node in side.plan.nodes:
        children = plan_node_inputs(node)
        if isinstance(node, UnionAll):
            for child in children:
                if child in changed and child in source:
                    return source[child]
        if isinstance(node, Scan) and node.table in facts:
            source[node.id] = node.table
        elif parent := next((c for c in children if c in source), None):
            source[node.id] = source[parent]
        if any(c in changed for c in children) or node != peers.get(node.id):
            changed.add(node.id)
    return None


def _within_arm(inputs, arm, base, data, changed):
    """Try a partial key match and a reference that fails a lookup filter."""
    for name, pairs in sorted(arm.details.items()):
        rows = []
        for fact in arm.rows:
            row = {**base[name], **{k: fact[v] for k, v in pairs.items()}}
            for key in pairs:
                if (name, key) in changed and type(row[key]) is int:
                    row[key] += len(arm.rows)
            rows.append(row)
        yield {**data, name: rows}
    for name, (key, ref) in sorted(arm.lookups.items()):
        # Retain the grouped attributes while changing a filtered value.
        extra = {**inputs.row(inputs.tables[name]), key: 2}
        for index in range(len(arm.rows)):
            records = list(arm.rows)
            records[index] = {**records[index], ref: 2}
            yield {**data, name: [base[name], extra], arm.name: records}


def _across_arms(inputs, first, second, base, data):
    """Supply two output groups or two tuples agreeing on one measure."""
    both = {**data, second.name: second.rows}
    both.update({name: [base[name]] for name in second.lookups})
    for name in sorted(first.lookups.keys() & second.lookups.keys()):
        key, reference = second.lookups[name]
        # Keep lookup filters satisfied. Vary the group and the amount.
        extra = {**base[name], key: 2}
        for field in inputs.visible[name] - {key}:
            if (name, field) not in inputs.literals and type(extra[field]) is int:
                extra[field] += 1
        rows = [{**r, reference: 2, **{k: 2 * r[k] for k in second.amounts}} for r in second.rows]
        yield {**both, name: [base[name], extra], second.name: rows}
    for amount in second.amounts:
        # Keep the tuples distinct even under a duplicate-eliminating union.
        rows = [{**r, amount: 2 * r[amount]} for r in second.rows]
        yield {**both, second.name: rows}


def _outside_groups(data, name, key, groups):
    """Keep one selected group and let the other miss both literal tests."""
    for field in sorted(groups[0]):
        values = {row[field] for row in groups}
        if len(values) != 2:
            continue
        fresh = next(x for x in range(3) if x not in values)
        for i in range(2):
            rows = list(data[name])
            rows[i] = {**rows[i], field: fresh}
            yield {**data, name: rows}
        # Also invert the order of the two totals for comparisons between groups.
        yield {**data, name: [{**row, key: 3 - row[key]} for row in data[name]]}
        return


def _opposite_trends(inputs: Inputs, facts, first, base, data, axis, changed):
    """Keep both branches live when a later join compares their changes.

    Alternate which amount grows between the two lookup groups. For
    a missing lookup key, let one of the two facts miss its reference.
    """
    if len(facts) != 2 or any(inputs.reads[n] < 2 for n in facts):
        return
    peer, = facts.keys() - {first.name}
    second = _arm(inputs, base, peer, facts[peer], axis)
    if not first.amounts or not second.amounts or first.details or second.details:
        return
    both = {**data, second.name: second.rows}
    both.update({name: [base[name]] for name in second.lookups})
    refs = {facts[first.name], *(ref for _, ref in first.lookups.values())}
    altered = [key for table, key in sorted(changed) if table == first.name and key in refs]
    for arm in (first, second):
        descending = [{**row, **{k: other[k] for k in arm.amounts}}
                      for row, other in zip(arm.rows, reversed(arm.rows))]
        paired = {**both, arm.name: descending}
        if not altered:
            yield paired
        for key in altered:
            for i in range(len(first.rows)):
                rows = list(paired[first.name])
                rows[i] = {**rows[i], key: 3}
                yield {**paired, first.name: rows}


def union_inputs(side, other, inputs: Inputs, changed):
    """Choose one repeated lookup with two different literal restrictions."""
    if not any(isinstance(n, UnionAll) for n in side.plan.nodes):
        return
    for name, tests in sorted(inputs.tests.items()):
        axis = inputs.tables[name]
        if len(tests) != 2 or not axis.primary_key or len(axis.primary_key) != 1:
            continue
        key, = axis.primary_key
        groups = [dict(t) for t in sorted(tests, reverse=True)]
        if (groups[0].keys() != groups[1].keys() or key in groups[0]
                or axis.column_map()[key].type not in INTEGER_TYPES):
            continue
        facts = dict(sorted(inputs.links.get((name, key), ())))
        if len(facts) < 2:
            continue
        focused = _focus(side, other, facts)
        target = focused or min(facts)
        base = inputs.defaults()
        first = _arm(inputs, base, target, facts[target], name)
        data = {n: [] for n in inputs.tables}
        data[name] = [{**base[name], **group, key: i} for i, group in enumerate(groups, 1)]
        data[first.name] = first.rows
        data.update({n: [base[n]] for n in first.lookups})
        # A nullable group can expose a missing key or a changed NULL policy
        # on the join between groups, without needing a second fact table.
        for table, field in sorted(changed):
            if table in first.lookups and inputs.tables[table].column_map()[field].nullable:
                yield {**data, table: [{**base[table], field: None}]}
        yield from _opposite_trends(inputs, facts, first, base, data, name, changed)
        yield data
        if focused:
            yield from _within_arm(inputs, first, base, data, changed)
        else:
            peers = other.plan.node_map()
            if any(isinstance(n, Filter) and n != peers.get(n.id) for n in side.plan.nodes):
                yield from _outside_groups(data, name, key, groups)
            peer = min(facts.keys() - {target})
            second = _arm(inputs, base, peer, facts[peer], name)
            yield from _across_arms(inputs, first, second, base, data)
