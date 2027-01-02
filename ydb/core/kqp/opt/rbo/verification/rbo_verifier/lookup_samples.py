"""Suggest small databases for aggregates with duplicate-sensitive inputs.

These are untrusted examples. Literal collection need not establish
lineage or satisfy the filters. Only a separate explicit replay can
establish a difference on the original comparison.
"""

import time
from collections import Counter, defaultdict

from .bounds import RowBound, default_rows
from .deadline import ConstructionTimeout, DeadlineUnavailable, construction_deadline
from .date_samples import date_inputs, date_probe
from .deviation_samples import deviation_inputs
from .errors import VerificationError
from .floating_replay import REPEATED_MEAN_INPUT
from .ir import Aggregate, Filter, Join, Project, Scan, Snapshot, _conjuncts, expression_columns
from .lookup_inputs import Field, Inputs, collect, extra_lookup, linked_copies, linked_groups
from .problem import Result
from .ratio_samples import changed_ratios, period_trends, ratio_inputs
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


def _populate(inputs, lookup, refs, groups, metric, factors):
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
                row[key] *= factors[i]
            result[name].append(row)
    return result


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
            yield linked_copies(inputs, base, field, rows)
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
        yield linked_copies(inputs, base, (fact, table.primary_key[0]), [base[fact]] * 3, fixed=name)


def _repeated_metric(snapshot, rows):
    """Some groups need repeated facts even when every table is scanned once."""
    return any(t.function == "stddev_samp" or
               (t.distinct and (t.function in ("sum", "count") or (t.function == "avg" and rows >= 3)))
               for n in snapshot.plan.nodes if isinstance(n, Aggregate) for t in n.aggregates)


def _group_order_change(pair):
    a, b = map(terminal_sort, pair)
    return (a is not None and b is not None
            and any(x.nulls_first != y.nulls_first or x.ascending != y.ascending for x, y in zip(a.order, b.order))
            and any(isinstance(n, Aggregate) and n.keys for s in pair for n in s.plan.nodes))


def has_aggregate_probe(pair, bound: RowBound) -> bool:
    rows = default_rows(bound)
    if not rows or not all(isinstance(s, Snapshot) for s in pair):
        return False
    return changed_ratios(pair) is not None or (rows >= 2 and (
        any(_repeated_metric(s, rows) for s in pair) or _group_order_change(pair) or date_probe(pair)))


def _different_totals(snapshot, inputs: Inputs, fields):
    """Vary a measure in two matched groups, including a computed amount."""
    arguments = {t.input for n in snapshot.plan.nodes if isinstance(n, Aggregate)
                 for t in n.aggregates if t.function in ("sum", "avg")}
    metrics = set(inputs.metrics)
    for node in snapshot.plan.nodes:
        if isinstance(node, Project):
            for c in node.columns:
                if c.output in arguments:
                    metrics.update(inputs.sources[x] for x in expression_columns(c.expression) if x in inputs.sources)
    if not metrics:
        return
    for name, key in fields:
        if key not in (inputs.tables[name].primary_key or ()):
            continue
        data = linked_groups(inputs, (name, key))
        if not data:
            continue
        for table, field in sorted(metrics):
            rows = data[table]
            value = rows[0][field]
            if len(rows) == 2 and type(value) is int and value == rows[1][field]:
                yield {**data, table: [{**row, field: i * (value or 1)} for i, row in enumerate(rows, 2)]}


def _ordered_groups(snapshot, other, inputs: Inputs):
    """Try different totals on reversal, then a group with an all-NULL measure.

    Vary a grouping field in as few aggregates as possible. On a rollup
    this leaves the totals shared and splits only the detailed groups.
    """
    fields = Counter(inputs.sources[k] for g in snapshot.plan.nodes if isinstance(g, Aggregate)
                     for k in g.keys if k in inputs.sources)
    left, right = map(terminal_sort, (snapshot, other))
    assert left is not None and right is not None  # Checked by _group_order_change.
    if any(x.ascending != y.ascending for x, y in zip(left.order, right.order)):
        yield from _different_totals(snapshot, inputs, sorted(fields, key=fields.get))
    base = {n: [row] for n, row in inputs.defaults().items()}
    measures = defaultdict(list)
    for name, column in sorted(inputs.metrics):
        if inputs.tables[name].column_map()[column].nullable:
            measures[name].append(column)
    for field in sorted(fields, key=fields.get):
        for data in extra_lookup(inputs, base, measures.keys(), (field,), duplicate_group=True):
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


def _shifted_groups(snapshot, inputs: Inputs, changed):
    """Two linked groups at a literal distance, plus one unreferenced lookup.

    Try both assignments of the two known tags to the participating rows.
    Duplicating either tag can expose a missing equality by multiplicity.
    """
    expressions = (c.expression for n in snapshot.plan.nodes if isinstance(n, Project) for c in n.columns)
    for expr in expressions:
        if expr.kind not in ("add", "sub"):
            continue
        x, k = expr.args
        if (x.kind != "column" or k.kind != "literal" or type(k.value) is not int or not k.value
                or expr.result_type not in INTEGER_TYPES or inputs.sources.get(x.column) not in changed):
            continue
        name, field = inputs.sources[x.column]
        table, tests = inputs.tables[name], inputs.tests.get(name, ())
        if (not table.primary_key or len(table.primary_key) != 1
                or len(tests) != 2 or any(len(test) != 1 for test in tests)):
            continue
        (tag, a), (other, b) = sorted(test[0] for test in tests)
        key, = table.primary_key
        if tag != other or len({key, field, tag}) < 3 or table.column_map()[key].type not in INTEGER_TYPES:
            continue
        base = inputs.defaults()
        lo, hi = sorted((0, k.value))
        extra = None if table.column_map()[field].nullable else hi + 1
        for first, last in ((a, b), (b, a)):
            rows = [{**base[name], tag: first, field: lo}, {**base[name], tag: last, field: hi}]
            data = linked_copies(inputs, base, (name, key), rows)
            for value in (a, b):
                unused = {**base[name], key: 3, tag: value, field: extra}
                yield {**data, name: [*data[name], unused]}


def _neighboring_groups(snapshot, other, inputs: Inputs, changed, rows):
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
            complete = len(refs) == len(measures) == 2 and rows >= 6
            trends = period_trends(snapshot, other, inputs, groups, measures)
            for factors in trends or (range(1, 2 * len(groups), 2),):
                originals = []
                for metric in measures:
                    data = _populate(inputs, name, refs, groups, metric, factors)
                    if not data:
                        continue
                    if changed and len(groups) == 3:
                        # Give both series a chance to expose a changed key
                        # before offering examples with a single lookup row.
                        if trends and rows >= 6:
                            yield from extra_lookup(inputs, data, refs, changed, duplicate_group=True)
                            originals.append(data)
                            continue
                        yield from extra_lookup(inputs, data, refs, changed)
                    yield data
                yield from originals


def _unequal_copies(snapshot, inputs: Inputs):
    """Look for a comparison of the same stored field on two scan aliases."""
    for node in snapshot.plan.nodes:
        if not isinstance(node, Filter):
            continue
        for test in _conjuncts(node.predicate):
            if test.kind != "not" or test.args[0].kind != "eq":
                continue
            left, right = test.args[0].args
            if left.kind != "column" or right.kind != "column" or left.column == right.column:
                continue
            source = inputs.sources.get(left.column)
            if source is not None and source == inputs.sources.get(right.column):
                yield source


def _separate_pairs(snapshot, inputs: Inputs, changed):
    """Two distinct values per key, with a matching detail for only one key."""
    for name, field in sorted(set(_unequal_copies(snapshot, inputs))):
        table = inputs.tables[name]
        columns = table.column_map()
        if inputs.reads[name] < 2 or columns[field].type not in INTEGER_TYPES:
            continue
        for other, key in sorted(changed):
            if other != name or key == field or columns[key].type not in INTEGER_TYPES:
                continue
            data = {n: [row] for n, row in inputs.defaults().items()}
            original, = data[name]
            hidden = inputs.hidden_keys(table)
            data[name] = [{**original, **dict.fromkeys(hidden, 2 * i + j), key: i + 1, field: j}
                          for i in range(2) for j in (1, 2)]
            yield data


def _suggest(snapshot, other, inputs: Inputs, changed, rows, order_changed, ratios):
    if ratios:
        yield from ratio_inputs(snapshot, inputs, *ratios)
    if rows < 2:
        return
    if changed and rows >= 4:
        yield from _separate_pairs(snapshot, inputs, changed)
    yield from deviation_inputs(snapshot, other, inputs, changed)
    if order_changed:
        yield from _ordered_groups(snapshot, other, inputs)
    yield from date_inputs(snapshot, other, inputs, changed)
    yield from _distinct_inputs(snapshot, inputs, rows)
    if changed and rows >= 3:
        yield from _shifted_groups(snapshot, inputs, changed)
    yield from union_inputs(snapshot, other, inputs, changed, order_changed=order_changed)
    yield from _neighboring_groups(snapshot, other, inputs, changed, rows)


def lookup_samples(pair: tuple[Snapshot, Snapshot], bound: RowBound):
    """Offer a few complete inputs under the caller's original restrictions."""
    if not default_rows(bound) or any(
        not isinstance(s, Snapshot) or s.stage_graph is not None or s.plan.subplans
        or any(t.derived_from is not None for t in s.tables) for s in pair
    ):
        return

    def keys(side):
        return {k for node in side.plan.nodes if isinstance(node, Join) for k in node.keys}

    changed_keys = {c for edge in keys(pair[0]) ^ keys(pair[1]) for c in (edge.left, edge.right)}
    order_changed = _group_order_change(pair)
    dates = date_probe(pair)
    ratios = changed_ratios(pair)
    rows = default_rows(bound)
    if rows < 2 and not ratios:
        return
    seen = []
    for i, (side, other) in enumerate((pair, pair[::-1])):
        reads = [s.table for s in side.plan.nodes if isinstance(s, Scan)]
        repeated = 2 <= len(set(reads)) < len(reads)
        if not (ratios or dates or order_changed or repeated or _repeated_metric(side, rows)):
            continue
        inputs = collect(side)
        changed = {inputs.sources[c] for c in changed_keys if c in inputs.sources}
        relative = ratios[::-1] if ratios and i else ratios
        for data in _suggest(side, other, inputs, changed, rows, order_changed, relative):
            candidate = inputs.sample(bound, data)
            if candidate is not None and candidate not in seen:
                yield candidate
                seen.append(candidate)
                if len(seen) == _MAX_SAMPLES:
                    return


def lookup_difference(pair, bound, solver, observation, budget_ms: int) -> Result | None:
    """Spend a bounded fraction of the comparison budget on concrete probes."""
    from .verify import replay_transformation_input

    if budget_ms < 100 or not default_rows(bound):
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
