"""Small independent side conditions for native window replay."""

from . import decimal
from .bounds import rows_with_fixed_columns, table_rows
from .ir import NativePartitionStep, NativeWindowProgram
from .types import DATE_TIME_BOUNDS, INTEGER_TYPES


def _check_reduction(name, argument, signature, bound):
    """Ensure both implementations reduce every partition to the same value.

    The pipeline starts at one scan. Grouping by a nonempty key cannot add
    occurrences, and each validated join emits exactly one per input. The
    scan bound therefore also bounds every partition.
    """
    dtype, _ = signature
    if name in {"count", "avg"} and bound >= 1 << 64:
        raise ValueError("partition count may overflow Uint64")
    if name == "count":
        return
    if dtype in INTEGER_TYPES:
        # MIN and MAX depend only on present values. Integer SUM is
        # addition modulo the output width. AVG converts to Double before
        # adding, so require at most one floating addition per partition.
        if name == "avg" and bound > 2:
            raise ValueError("whole-partition integer AVG may round differently above two inputs")
        if name in {"min", "max", "sum", "avg"}:
            return
    fixed = decimal.parse_type(dtype)
    if fixed is not None and name in {"sum", "avg"}:
        # Same widened accumulator and AVG finalizer as in window.py.
        # Check all finite partial sums under any reduction order.
        if (10**fixed.precision - 1) * bound >= 10**decimal.MAX_PRECISION:
            raise ValueError("whole-partition Decimal reduction may overflow the accumulator")
        return
    if dtype == "Interval" and name == "sum" and argument[:2] == ("literal", "Interval"):
        if abs(argument[2]) * bound >= DATE_TIME_BOUNDS["Interval"][1]:
            raise ValueError("whole-partition Interval sum may leave its domain")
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
        fixed = {term[1] for term in left.partition if term[0] == "stored"}
        bound = rows_with_fixed_columns(row_bound, table, fixed)
        for name, argument, signature in left.calls:
            _check_reduction(name, argument, signature, bound)
    return "native_partition_expansion" if expanded else "native_scalar_product_pruning"
