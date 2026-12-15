"""Small independent side conditions for native window replay."""

from dataclasses import dataclass, replace

from . import decimal
from .aggregate_stability import (
    bounded_average_sums, common_rounded_integer, power_of_two_divisor, stable_decimal_sum, stable_integer_average,
)
from .bounds import (
    KeyRowBound, RowBound, TableRowBounds, column_decimal_abs_sum, column_integer_range, distinct_group_bound,
    rows_with_fixed_columns, table_rows,
)
from .ir import NativePartitionStep, NativeWindowProgram, Table
from .types import INTEGER_TYPES, integer_bounds
from .window_filters import filtered_domain


class ReductionLimit(ValueError):
    """A smaller input domain may suffice for this arithmetic check."""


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
        # With three or fewer source rows, an AVG requiring more than
        # one addition can only see singleton groups. The same holds
        # when the group keys identify a stored occurrence.
        if not grouped or rows <= 3 or (self.group_keys is not None and self.rows(*self.group_keys) <= 1):
            converted = common_rounded_integer(low, high)
            if converted is not None:
                units = abs(converted) // power_of_two_divisor(converted)
                return stable_integer_average(rows, units, constant_input=True)
        # Every proper partial sum covers a proper subset of the present
        # contributors, even across disjoint Int64 SUM groups. With two
        # or more non-NULL groups this also prevents wrap in each SUM.
        # Only the last addition can round the common total.
        return (max(abs(low), abs(high)) <= 1 << 53
                and bounded_average_sums(low, high, rows, self.rows(column)))


def _check_reduction(name, argument, signature, partition):
    """Ensure both implementations reduce every partition to the same value."""
    bound = partition.rows()
    dtype, _ = signature
    if name in {"count", "avg"} and bound >= 1 << 64:
        raise ReductionLimit("partition count may overflow Uint64")
    if name == "count":
        return
    if dtype in INTEGER_TYPES:
        # MIN and MAX depend only on present values. Integer SUM is
        # addition modulo the output width. With two inputs, AVG has
        # at most one addition even when each conversion rounds.
        if name == "avg" and partition.members(bound) > 2 and not partition.order_independent_average(argument, bound):
            raise ReductionLimit("whole-partition integer AVG may round differently above two inputs")
        if name in {"min", "max", "sum", "avg"}:
            return
    fixed = decimal.parse_type(dtype)
    if fixed is not None and name in {"sum", "avg"}:
        # Same widened accumulator and AVG finalizer as in window.py.
        magnitude = 10**fixed.precision - 1
        maximum = magnitude * bound
        if argument[0] == "stored" and partition.table.derived_from is None:
            cap = column_decimal_abs_sum(partition.domain, partition.table, argument[1])
            if cap is not None:
                maximum = min(maximum, cap)
        if not stable_decimal_sum(bound, maximum, magnitude):
            raise ReductionLimit("whole-partition Decimal reduction may overflow the accumulator")
        return
    if dtype == "Interval" and name == "sum" and argument[:2] == ("literal", "Interval"):
        # window.yqls and aggregate.yqls both sum microseconds as
        # Decimal(35,0). Only the common finalizer casts through Int64
        # to Interval. A failed final cast returns NULL on both sides.
        if abs(argument[2]) * bound >= 10**decimal.MAX_PRECISION:
            raise ReductionLimit("whole-partition Interval sum may overflow the Decimal accumulator")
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
        raise ReductionLimit("assigned window count may overflow Uint64")
    if before.steps == after.steps:
        return "native_window_count_order" if assigned else "native_window_congruence"
    if len(before.steps) != len(after.steps):
        raise ValueError("window pipelines have different operations")
    # The reader permits only scan filters before the initial grouping.
    # Their predicates must also match exactly in the comparison below.
    filters = []
    for initial in before.steps[1:]:
        if not isinstance(initial, tuple) or initial[0] != "filter":
            break
        filters.append(initial[1])
    else:
        raise ValueError("window pipeline has no step after the scan filters")
    domain = filtered_domain(table, row_bound, filters)
    sums, group_keys = (), None
    if isinstance(initial, tuple) and initial[0] == "aggregate":
        _, keys, sums = initial
        if all(key[0] == "stored" for key in keys):
            group_keys = frozenset(key[1] for key in keys)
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
        partition = _Partition(table, domain, fixed, sums, group_keys)
        for name, argument, signature in left.calls:
            _check_reduction(name, argument, signature, partition)
    return "native_partition_expansion" if expanded else "native_scalar_product_pruning"


def explain_limit(before, after, bound, reason, timeout_ms, solver):
    """Suggest one cap, then independently recheck the complete window programs."""
    from .restricted_proof import prove_restricted_pair, restricted_report

    table = next(t for t in before.tables if t.name == before.steps[0][1])
    if table.derived_from is not None:
        return None
    limits = TableRowBounds(bound, {}) if isinstance(bound, int) else bound
    # A cap per common stored key also bounds every finer partition.
    # A global aggregate or assigned count can require a table-wide cap.
    keys = [{t[1] for t in a.partition if t[0] == "stored"}
            for a, b in zip(before.steps, after.steps) if a != b and isinstance(a, NativePartitionStep)]
    columns = tuple(sorted(set.intersection(*keys))) if keys else ()
    if before.assigned_count_join or after.assigned_count_join:
        columns = ()

    def candidate(n):
        if not columns:
            return replace(limits, caps={**limits.caps, table.name: n})
        caps = {(k.table, k.columns): k for k in limits.key_row_bounds}
        caps[table.name, columns] = KeyRowBound(table.name, columns, n)
        return replace(limits, key_row_bounds=tuple(sorted(caps.values())))

    # Search only structural checks. An accepted point always gets its
    # own full proof, so the search need not establish a necessary bound.
    lo, hi = 0, min(rows_with_fixed_columns(limits, table, frozenset(columns)), 1 << 64)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        try:
            proof_method(before, after, before.observation, candidate(mid))
            lo = mid
        except ReductionLimit:
            hi = mid
    if not lo:
        return None
    proof = prove_restricted_pair(before, after, before.observation, candidate(lo), timeout_ms, solver)
    if proof is None:
        return None
    return restricted_report(bound, reason, {"key_rows" if columns else "table_rows": proof})
