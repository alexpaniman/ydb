"""Try two groups of a lookup table shared across UNION branches.

A single nonempty branch can expose a changed filter or key. A change
above the union can instead require records from two branches. Nothing
in this module can discharge a comparison. The caller must replay the
full plans including every empty input.
"""

from collections import defaultdict
from dataclasses import dataclass

from .ir import Aggregate, Filter, Project, Scan, Snapshot, UnionAll, plan_node_inputs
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


def _focus(side: Snapshot, peers, facts):
    """Prefer an innermost union input containing a changed operator.

    Track one fact per node, even when many branches reuse a subplan.
    """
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


def _seed_differences(side, inputs, facts, base):
    """Equal default operands cancel a computed amount before grouping."""
    for node in side.plan.nodes:
        if not isinstance(node, Project):
            continue
        for column in node.columns:
            expr = column.expression
            if expr.kind != "sub" or not all(a.kind == "column" and a.column in inputs.sources for a in expr.args):
                continue
            (name, left), (other, right) = (inputs.sources[a.column] for a in expr.args)
            if (name == other and name in facts and left != right and (name, right) not in inputs.literals
                    and right not in (inputs.tables[name].primary_key or ()) and not inputs.links.get((name, right))
                    and type(base[name][right]) is int and base[name][left] == base[name][right]):
                base[name][right] = 0


def _second_entity(inputs, data, first, second):
    """Give two lookup keys complete sets of facts in both periods."""
    for name in sorted(first.lookups.keys() & second.lookups.keys()):
        key, _ = first.lookups[name]
        if name in {first.name, second.name} or len(data[name]) != 1:
            continue
        original, = data[name]
        new_key = 2 if original[key] != 2 else 1
        extra = {**original, key: new_key}
        for field in sorted(inputs.visible[name] - {key}):
            if (name, field) in inputs.literals:
                continue
            if type(extra[field]) is int:
                extra[field] += 1
            elif isinstance(extra[field], str):
                extra[field] += "b"
        expanded = {**data, name: [original, extra]}
        for arm in (first, second):
            _, reference = arm.lookups[name]
            hidden = inputs.hidden_keys(inputs.tables[arm.name])
            copies = [{**row, **dict.fromkeys(hidden, i), reference: new_key}
                      for i, row in enumerate(data[arm.name], start=3)]
            expanded[arm.name] = [*data[arm.name], *copies]
        yield expanded


def _additional_extremum(inputs, data, arm, index):
    """Make one smaller group straddle the other arm's threefold growth.

    With opposing 1:3 and 3:1 ratios, 12:3 beats 3:1. The minimum
    still gives 1:3. Both original periods remain populated.
    """
    hidden = inputs.hidden_keys(inputs.tables[arm.name])
    rows = data[arm.name]
    extra = {**rows[index], **dict.fromkeys(hidden, 3)}
    for field in arm.amounts:
        extra[field] *= 12
    return {**data, arm.name: [*rows, extra]}


def _opposite_trends(inputs: Inputs, facts, first, base, data, axis, changed, *, order, extrema):
    """Keep both branches live when a later join compares their changes.

    Alternate which amount grows between the two lookup groups. For
    a missing lookup key, let one of the two facts miss its reference.
    """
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
            if order:
                yield from _second_entity(inputs, paired, first, second)
            if extrema:
                yield _additional_extremum(inputs, paired, first, int(arm is first))
            yield paired
        for key in altered:
            for i in range(len(first.rows)):
                rows = list(paired[first.name])
                rows[i] = {**rows[i], key: 3}
                yield {**paired, first.name: rows}


def union_inputs(side, other, inputs: Inputs, changed, *, order_changed=False):
    """Choose one repeated lookup with two different literal restrictions."""
    if not any(isinstance(n, UnionAll) for n in side.plan.nodes):
        return
    peers = other.plan.node_map()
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
        focused = _focus(side, peers, facts)
        target = focused or min(facts)
        base = inputs.defaults()
        repeated = len(facts) == 2 and all(inputs.reads[n] >= 2 for n in facts)
        if repeated:
            _seed_differences(side, inputs, facts, base)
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
        if repeated:
            extrema = focused is not None and any(
                isinstance(n, Aggregate) and n != peers.get(n.id)
                and any(t.function in {"min", "max"} for t in n.aggregates) for n in side.plan.nodes)
            yield from _opposite_trends(inputs, facts, first, base, data, name, changed,
                                        order=order_changed, extrema=extrema)
        yield data
        if focused:
            yield from _within_arm(inputs, first, base, data, changed)
        else:
            if any(isinstance(n, Filter) and n != peers.get(n.id) for n in side.plan.nodes):
                yield from _outside_groups(data, name, key, groups)
            peer = min(facts.keys() - {target})
            second = _arm(inputs, base, peer, facts[peer], name)
            yield from _across_arms(inputs, first, second, base, data)
