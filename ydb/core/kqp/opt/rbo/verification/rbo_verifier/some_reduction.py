"""Prove agreement of the visits to an admitted SOME reduction."""

from .analysis import ValidatedPlan
from .ir import Filter, Plan, Scan, ScanColumn, Snapshot, SnapshotError, Table
from .logical_congruence import proven_observation
from .some_selection import Selection, selection
from .types import FLOAT_TYPES


def _input(s: Selection):
    """Check filter membership on a projection without floating payloads.

    With no keys or other constraints this includes every projected row.
    Validation fails if a predicate reads a dropped field. Equal filtered
    bags then keep exactly the same occurrences of every input tuple,
    including its unobserved floating payloads.
    """
    table = Table(s.table.name, tuple(c for c in s.table.columns if c.type not in FLOAT_TYPES), ())
    columns = tuple(ScanColumn(c.name, c.name) for c in table.columns)
    nodes = [Scan("source", s.table.name, columns, None, None)]
    for i, predicate in enumerate(s.predicates):
        nodes.append(Filter(f"filter{i}", nodes[-1].id, predicate))
    plan = Plan(tuple(nodes), nodes[-1].id, tuple(c.output for c in columns), ())
    return ValidatedPlan(Snapshot((table,), plan))


def equivalent(before, after, bound):
    """Prove the two reductions have the same possible output bags.

    For at most two rows per input, both orders within a group are
    available either locally or between singleton partials. Orders of
    disjoint groups can be concatenated. More rows can interleave in a
    way that cannot survive a local choice of several nullable lanes.
    """
    if before.stage_graph is not None or after.stage_graph is None or before.semantic_mode != after.semantic_mode:
        return False
    a, b = selection(before), selection(after)
    if (a is None or b is None or a.outputs is None or a.outputs != b.outputs or a.table != b.table
            or a.keys != b.keys or b.needs_schedule(bound)):
        return False
    if a.predicates == b.predicates:
        return True
    try:
        left, right = _input(a), _input(b)
    except SnapshotError:
        return False
    return proven_observation(left.snapshot, right.snapshot, before_evaluation=True, row_bound=bound,
                              schemas=(left.schemas, right.schemas), preserve_scan_order=False) is not None
