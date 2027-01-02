"""Untrusted examples for filters that compare several scaled totals.

With one input row per table, try to give each SUM a value near one.
Two totals can both be close to a third without being close to each
other. The row evaluator checks all joins, guards and Decimal operations.
"""

from fractions import Fraction
from math import ceil, floor

from . import decimal
from .ir import Aggregate, Filter, Snapshot, _conjuncts, _expression_kind_count
from .lookup_inputs import unlift


def period_trends(snapshot, other, inputs, groups, measures):
    """Try a change in relative growth across three shared periods."""
    if (len(groups) != 3 or len(measures) != 2 or measures[0][0] == measures[1][0]
            or any(inputs.reads[name] < 3 for name, _ in measures)):
        return ()
    ratios = [n for n in snapshot.plan.nodes if isinstance(n, Filter)
              and _expression_kind_count(n.predicate, "div") >= 2]
    if not ratios:
        return ()
    peers = other.plan.node_map()
    if any(n != peers.get(n.id) for n in ratios):
        # Tie just one adjacent pair. The other comparison can still be strict.
        return (2, 2, 1), (2, 1, 1)
    # Try a falling series, then a rising one. A missing restriction on
    # either series can create an additional passing pair.
    return (3, 2, 1), (1, 3, 5)


def _ratios(snapshot: Snapshot):
    """Describe each candidate comparison as x >= factor * y."""
    for node in snapshot.plan.nodes:
        if not isinstance(node, Filter):
            continue
        for test in _conjuncts(node.predicate):
            if test.kind not in ("gte", "lte"):
                continue
            value, product = test.args
            if value.kind != "column" or product.kind != "mul":
                continue
            a, b = map(unlift, product.args)
            factor, other = (a, b) if a.kind == "literal" else (b, a)
            if (other.kind != "column" or factor.kind != "literal" or not isinstance(factor.value, decimal.Literal)
                    or factor.value.kind != decimal.FINITE or factor.value.scaled <= 0):
                continue
            scale = decimal.parse_type(factor.result_type).scale
            multiple = Fraction(factor.value.scaled, 10**scale)
            if test.kind == "gte":
                yield value.column, multiple, other.column
            else:
                yield other.column, 1 / multiple, value.column


def changed_ratios(pair):
    a, b = (set(_ratios(side)) for side in pair)
    return (a, b) if a != b else None


def ratio_inputs(snapshot, inputs, original, retained):
    """Stress a removed comparison using the other comparisons as bounds."""
    dropped = original - retained
    if not dropped:
        return
    totals = {t.output: inputs.sources[t.input] for n in snapshot.plan.nodes if isinstance(n, Aggregate)
              for t in n.aggregates if t.function == "sum" and t.input in inputs.sources}
    base = inputs.defaults()
    for x, _, y in sorted(dropped):
        if x not in totals or y not in totals or totals[x] == totals[y]:
            continue
        low, high = totals[x], totals[y]
        first, last = base[low[0]][low[1]], base[high[0]][high[1]]
        if type(first) is not int or type(last) is not int or first <= 0 or last <= 0:
            continue
        # Hold the other groups fixed. Round the lower endpoint up
        # and the upper endpoint down to whole units of stored precision.
        minimum = max((ceil(m * first) for col, m, _ in retained if col == x), default=0)
        maximum = min((floor(last / m) for _, m, col in retained if col == y), default=2 * last)
        rows = {name: [dict(row)] for name, row in base.items()}
        rows[low[0]][0][low[1]] = minimum
        rows[high[0]][0][high[1]] = maximum
        yield rows
