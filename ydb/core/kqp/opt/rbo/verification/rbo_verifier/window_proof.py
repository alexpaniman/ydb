"""Small independent side conditions for native window replay."""

from dataclasses import dataclass

from . import decimal
from .aggregate_stability import bounded_average_sums
from .bounds import (
    RowBound, column_decimal_abs_sum, column_integer_range, distinct_group_bound, rows_with_fixed_columns, table_rows,
)
from .ir import NativePartitionStep, NativeWindowProgram, Table
from .types import INTEGER_TYPES, integer_bounds


@dataclass(frozen=True)
class _Partition:
    """Bounds on the distinct stored occurrences contributing to a partition.

    The only initial grouping is by a nonempty key and its SUMs use
    disjoint groups. Every later join returns one partner per input.
    """

    table: Table
    domain: RowBound
    fixed: frozenset[str]
    sums: tuple
    group_keys: frozenset[str] | None = None

    def rows(self, *additional):
        return rows_with_fixed_columns(self.domain, self.table, self.fixed.union(additional))

    def members(self, rows):
        # A preceding GROUP BY emits one row per distinct key. The SUMs
        # inside those rows can still have arbitrarily many contributors.
        if self.group_keys is None:
            return rows
        return distinct_group_bound(self.domain, self.table, self.fixed, self.group_keys, rows)

    def order_independent_average(self, argument, rows):
        grouped = argument[0] == "sum"
        if grouped:
            argument, _ = self.sums[argument[1]]
        if argument[0] != "stored" or self.table.derived_from is not None:
            return False
        _, column, (dtype, _) = argument
        low, end = integer_bounds(dtype)
        low, high = column_integer_range(self.domain, self.table, column) or (low, end - 1)
        if grouped:
            # Every contributor to each Int64 SUM carries the fixed
            # partition fields. Bound their combined absolute magnitude,
            # ruling out both Int64 wrap and any rounded partial sum.
            return max(abs(low), abs(high)) * rows <= 1 << 53
        # Exact conversion of a stored value, then exact proper partial
        # sums. The last addition can round the common total once.
        return (max(abs(low), abs(high)) <= 1 << 53
                and bounded_average_sums(low, high, rows, self.rows(column)))


def _check_reduction(name, argument, signature, partition):
    """Ensure both implementations reduce every partition to the same value."""
    bound = partition.rows()
    dtype, _ = signature
    if name in {"count", "avg"} and bound >= 1 << 64:
        raise ValueError("partition count may overflow Uint64")
    if name == "count":
        return
    if dtype in INTEGER_TYPES:
        # MIN and MAX depend only on present values. Integer SUM is
        # addition modulo the output width. With two inputs, AVG has
        # at most one addition even when each conversion rounds.
        if name == "avg" and partition.members(bound) > 2 and not partition.order_independent_average(argument, bound):
            raise ValueError("whole-partition integer AVG may round differently above two inputs")
        if name in {"min", "max", "sum", "avg"}:
            return
    fixed = decimal.parse_type(dtype)
    if fixed is not None and name in {"sum", "avg"}:
        # Same widened accumulator and AVG finalizer as in window.py.
        # Check all finite partial sums under any reduction order.
        maximum = (10**fixed.precision - 1) * bound
        if argument[0] == "stored" and partition.table.derived_from is None:
            cap = column_decimal_abs_sum(partition.domain, partition.table, argument[1])
            if cap is not None:
                maximum = min(maximum, cap)
        if maximum >= 10**decimal.MAX_PRECISION:
            raise ValueError("whole-partition Decimal reduction may overflow the accumulator")
        return
    if dtype == "Interval" and name == "sum" and argument[:2] == ("literal", "Interval"):
        # window.yqls and aggregate.yqls both sum microseconds as
        # Decimal(35,0). Only the common finalizer casts through Int64
        # to Interval. A failed final cast returns NULL on both sides.
        if abs(argument[2]) * bound >= 10**decimal.MAX_PRECISION:
            raise ValueError("whole-partition Interval sum may overflow the Decimal accumulator")
        return
    raise ValueError(f"unreviewed whole-partition {name} over {dtype}")


def proof_method(before, after, observation, row_bound):
    """Prove identical executions, or check each changed reduction separately."""
    if not isinstance(before, NativeWindowProgram) or not isinstance(after, NativeWindowProgram):
        raise ValueError("changed window pipeline requires an independent proof")
    if before.observation != observation or after.observation != observation or not observation.ordered:
        raise ValueError("window pipeline differs from the original result interface")
    table = next(t for t in before.tables if t.name == before.steps[0][1])
    assigned = before.assigned_count_join or after.assigned_count_join
    if assigned and table_rows(row_bound, table) >= 1 << 64:
        raise ValueError("assigned window count may overflow Uint64")
    if before.steps == after.steps:
        return "native_window_count_order" if assigned else "native_window_congruence"
    if len(before.steps) != len(after.steps):
        raise ValueError("window pipelines have different operations")
    expanded = False
    for left, right in zip(before.steps, after.steps):
        if left == right:
            continue
        if not (isinstance(left, NativePartitionStep) and isinstance(right, NativePartitionStep)
                and (left.window is None or right.window is None)
                and left.partition == right.partition and left.calls == right.calls):
            raise ValueError("window inputs, kernels or observations differ after resolving aliases")
        expanded |= left.window != right.window
        # Every surviving row comes from a distinct stored occurrence.
        # Directly copied partition fields fix those storage columns even
        # through a previous nonempty grouping or a one-match join.
        fixed = frozenset(term[1] for term in left.partition if term[0] == "stored")
        initial = before.steps[1]
        sums, group_keys = (), None
        if isinstance(initial, tuple) and initial[0] == "aggregate":
            _, keys, sums = initial
            if all(key[0] == "stored" for key in keys):
                group_keys = frozenset(key[1] for key in keys)
        partition = _Partition(table, row_bound, fixed, sums, group_keys)
        for name, argument, signature in left.calls:
            _check_reduction(name, argument, signature, partition)
    return "native_partition_expansion" if expanded else "native_scalar_product_pruning"
