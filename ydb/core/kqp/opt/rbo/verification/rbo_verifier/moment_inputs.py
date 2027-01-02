"""Input suggestions for grouped means and sample deviations.

Only discovery reads these patterns. Even a bad inference about a column,
such as treating a converted key as a measure, leaves the proof and replay
obligations intact.
"""

from __future__ import annotations

from collections import defaultdict

from . import floating, floating_replay, smt
from .problem import Problem
from .types import FLOAT_TYPES, INTEGER_TYPES


_MAX_VISITS = 65_536


def integer_mean_triple(problem: Problem, *, fixed_group=False) -> smt.Term | None:
    """Try AVG versus AVG(DISTINCT) on the first distinguishing bag size.

    The compact encoder uses from_Int64 for the final rounded total and
    from_Uint64 for the count. Keep primary keys free to vary and allow
    other columns to form a single group. These are discovery hints only.
    """
    operations = {"add", "div", "from_Uint64", "from_Int64"}
    if not operations <= dict(problem.model.binary64_primitives).keys() or len(problem.witness) != 1:
        return None
    rows, = problem.witness.values()
    if len(rows) < 3:
        return None

    def present(cells, values):
        return smt.and_(*(smt.and_(smt.not_(c.is_null), smt.eq(c.value, smt.int_value(x)))
                          for c, x in zip(cells, values, strict=True)))

    hints = [row.present for row in rows[:3]]
    hints.extend(smt.not_(row.present) for row in rows[3:])
    candidates = []
    prefix = []
    for name, first in rows[0].cells.items():
        cells = tuple(row.cells[name] for row in rows[:3])
        if fixed_group and first.type in FLOAT_TYPES:
            two = floating.exact_bits(2, first.type)
            for c in cells:
                prefix.extend((smt.not_(c.is_null), smt.eq(c.value, two)))
        if first.type not in INTEGER_TYPES:
            continue
        candidate = present(cells, (1, 1, 4))
        candidates.append(candidate)
        hints.append(smt.or_(candidate, smt.and_(*(c.is_null for c in cells)),
                             present(cells, (1, 2, 3)), present(cells, (1, 1, 1))))
        if fixed_group:
            # Unit equalities let the solver propagate the first two
            # occurrences through the grouping program immediately.
            # A required integer often carries a unique key.
            for i, c in enumerate(cells, 1):
                prefix.append(smt.not_(c.is_null))
                if first.is_null == smt.FALSE:
                    prefix.append(smt.eq(c.value, smt.int_value(i)))
                elif i <= 2:
                    prefix.append(smt.eq(c.value, smt.ONE))
    return smt.and_(*hints, smt.or_(*candidates), *prefix) if candidates else None


def double_mean_triple(problem: Problem) -> smt.Term | None:
    """Distinguish a bag mean of 2 from a distinct mean of 2.5 in every visit."""
    if len(problem.witness) != 1 or not {"add", "div", "from_Uint64"} <= dict(problem.model.binary64_primitives).keys():
        return None
    rows, = problem.witness.values()
    if len(rows) < 3 or not any(c.type == "Double" for c in rows[0].cells.values()):
        return None
    hints = [smt.not_(row.present) for row in rows[3:]]
    for row, value in zip(rows[:3], (1, 1, 4), strict=True):
        hints.append(row.present)
        for cell in row.cells.values():
            if cell.type == "Double":
                hints.extend((smt.not_(cell.is_null), smt.eq(cell.value, floating.exact_bits(value))))
    return smt.and_(*hints)


def _fields(predicate: smt.Term, columns: dict[smt.Term, tuple[str, str]], conversions: set[str]):
    """Trace literal tests and conversions through conditional row selections.

    A lookup or a sort can select an input column through many ITEs.
    Try both payload arms, ignoring their conditions. Bail out on wide
    graphs, including the cost of revisiting a selection for another value.
    """
    measures = set()
    constants = defaultdict(set)
    pending = [predicate]
    seen = set()
    origins = []
    while pending:
        t = pending.pop()
        if id(t) in seen:
            continue
        seen.add(id(t))
        if len(seen) + len(pending) + len(t.arguments) > _MAX_VISITS:
            return None
        pending.extend(t.arguments)
        if t.operation in conversions:
            origins.append((t.arguments[0], None))
        elif t.operation == "=":
            x, y = t.arguments
            if x.operation == "int":
                origins.append((y, x.atom))
            elif y.operation == "int":
                origins.append((x, y.atom))

    visited = set()
    while origins:
        t, value = origins.pop()
        if (id(t), value) in visited:
            continue
        visited.add((id(t), value))
        if len(seen) + len(visited) > _MAX_VISITS:
            return None
        if t.operation == "ite":
            origins.extend((arm, value) for arm in t.arguments[1:])
        elif t.operation == "symbol" and t in columns:
            if value is None:
                measures.add(columns[t])
            else:
                constants[columns[t]].add(value)
    return measures, {k: sorted(v) for k, v in constants.items() if len(v) == 2}


def deviation_groups(problem: Problem) -> smt.Term | None:
    """Try two distinct measurements in each of one or two groups.

    Use consecutive integer keys for joins. Repeat each group literal
    twice, so both measurements reach the same group. The verifier still
    checks every original key, filter and data constraint.
    """
    functions = dict(problem.model.binary64_primitives)
    if "sqrt" not in functions:
        return None
    conversions = {f.name for name, f in functions.items() if name.startswith("from_Int")}
    if not conversions or sum(map(len, problem.witness.values())) > 64:
        return None
    if problem.script.restricted:
        # Try the supplied database with the Welford equations and the
        # initial visit order. Guessing new values can contradict the pins,
        # and early specialization can remove the measure symbols entirely.
        # As usual the independent overlap check retains every legal order.
        return smt.TRUE
    columns = {cell.value: (table, name)
               for table, rows in problem.witness.items() for row in rows
               for name, cell in row.cells.items() if cell.type in INTEGER_TYPES}
    fields = _fields(problem.semantic_mismatch.predicate, columns, conversions)
    if fields is None:
        return None
    measures, labels = fields
    if not any(len(problem.witness[table]) >= 2 for table, _ in measures):
        return None
    repeated = {table for table, _ in measures | labels.keys()}
    pins = []
    for table, rows in problem.witness.items():
        count = 4 if table in repeated else 1
        for i, row in enumerate(rows):
            if i >= count:
                pins.append(smt.not_(row.present))
                continue
            pins.append(row.present)
            first = True
            for name, cell in row.cells.items():
                if cell.type not in INTEGER_TYPES:
                    continue
                field = (table, name)
                if field in measures:
                    value = floating_replay.DEVIATION_PAIR[i % 2]
                elif field in labels:
                    value = labels[field][i // 2]
                else:
                    value = i + 1 if first else 1
                    first = False
                pins.extend((smt.not_(cell.is_null), smt.eq(cell.value, smt.int_value(value))))
    return smt.and_(*pins)
