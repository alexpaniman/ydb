"""Suggest small databases for aggregates with duplicate-sensitive inputs.

These are untrusted examples. Literal collection need not establish
lineage or satisfy the filters. Only a separate explicit replay can
establish a difference on the original comparison.
"""

import time
from collections import defaultdict

from .bounds import RowBound, default_rows
from .deadline import ConstructionTimeout, DeadlineUnavailable, construction_deadline
from .errors import VerificationError
from .ir import Aggregate, Join, Scan, Snapshot
from .lookup_inputs import Field, Inputs, collect, unit as field_unit
from .problem import Result
from .types import INTEGER_TYPES, STRING_TYPES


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


def _extra_lookup(inputs: Inputs, data, facts, changed):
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


def _mean_inputs(inputs: Inputs, metric: Field):
    """Give one value two occurrences and another value one.

    A measure can belong to the referencing table or to the lookup.
    In the latter case repeat the reference, keeping the lookup key
    unique. A hidden storage key can distinguish equal fact rows.
    """
    name, column = metric
    target = inputs.tables[name]
    unit = field_unit(target.column_map()[column])
    if type(unit) is not int:
        return
    base = inputs.defaults()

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
    reads = [s.table for s in snapshot.plan.nodes if isinstance(s, Scan)]
    if not has_distinct_mean(snapshot, bound) and not 2 <= len(set(reads)) < len(reads):
        return
    inputs = collect(snapshot)
    changed = {inputs.sources[c] for c in changed_keys if c in inputs.sources}
    if default_rows(bound) >= 3:
        for _, metric in sorted(inputs.distinct):
            for data in _mean_inputs(inputs, metric):
                if sample := inputs.sample(bound, data):
                    yield sample
    for name in sorted(inputs.tests):
        table = inputs.tables[name]
        if inputs.reads[name] < 2 or not table.primary_key or len(table.primary_key) != 1:
            continue
        refs = defaultdict(set)
        for target, key in inputs.links[name, table.primary_key[0]]:
            refs[target].add(key)
        measures = sorted(m for m in inputs.metrics if m[0] in refs)
        for groups in _groups(table, inputs.tests[name]):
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
