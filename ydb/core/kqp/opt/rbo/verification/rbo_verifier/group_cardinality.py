"""Bounds on the cardinality and observable values of filtered groups."""

import math
import struct
from dataclasses import dataclass

from .bounds import rows_with_fixed_columns
from .integral_average import rounded_integer
from .ir import Aggregate, Filter, Join, Limit, Project, Scan, Sort, _conjuncts, _plan_descendants, plan_node_inputs
from .join import Payload, shape
from .types import DOUBLE, INTEGER_TYPES, integer_bounds


def sorted_group(nodes, sort: Sort):
    """Resolve each bare sort field to a group output through one projection."""
    group = nodes[sort.input]
    fields = tuple(key.column for key in sort.order)
    if isinstance(group, Project) and not group.logical_window:
        copies = {p.output: p.expression.column for p in group.columns if p.expression.kind == "column"}
        fields = tuple(copies.get(k) for k in fields)
        group = nodes[group.input]
    if isinstance(group, Aggregate) and group.keys and not group.distinct_all:
        return group, fields
    return None


def trace_group_input(nodes, input_id, keys):
    """Follow fixed fields through aliases and non-expanding operators."""
    fixed = set(keys)
    node = nodes[input_id]
    while isinstance(node, (Project, Filter, Sort, Aggregate)):
        if isinstance(node, Project):
            fixed = {p.expression.column for p in node.columns
                     if p.output in fixed and p.expression.kind == "column"}
        elif isinstance(node, Aggregate):
            if node.phase != "undefined" or not node.keys:
                break
            fixed = node.copied_keys(fixed)
        node = nodes[node.input]
    return node, fixed


def scan_source(plan, nodes, root, column=None):
    """Trace one alias, or follow the left input to guess the driving scan."""
    while True:
        node, fields = trace_group_input(nodes, root, () if column is None else (column,))
        if column is not None:
            if not fields:
                return None
            column, = fields
        if isinstance(node, Join):
            if column is None:
                root = node.left
                continue
            # One-sided joins can reuse a name on the hidden port. A
            # present value must come from the emitted input even when
            # that port can also contribute NULL padding.
            ports = [port for port, payload in zip((node.left, node.right), shape(node.kind).payloads, strict=True)
                     if payload is not Payload.ABSENT and column in plan.schemas[port]]
            if len(ports) != 1:
                return None
            root, = ports
            continue
        if not isinstance(node, Scan):
            return None
        if column is None:
            return node.table
        return next(((node.table, c.source) for c in node.columns if c.output == column), None)


def integer_requirements(plan, nodes, where: Filter):
    """Each successful equality needs that value in the original stored column.

    Follow only direct copies, including grouping keys. Join padding
    cannot supply an integer. The two sides can have different integer
    widths since the comparison uses their mathematical values.
    """
    for term in _conjuncts(where.predicate):
        if term.kind != "eq" or term.null_safe:
            continue
        column, literal = term.args
        if column.kind == "literal":
            column, literal = literal, column
        if (column.kind != "column" or literal.kind != "literal" or literal.result_type not in INTEGER_TYPES
                or type(literal.value) is not int):
            continue
        field = plan.schemas[where.input].get(column.column)
        if field is None or field.type not in INTEGER_TYPES:
            continue
        if origin := scan_source(plan, nodes, where.input, column.column):
            yield origin, literal.value


def scan_group_bound(nodes, tables, limit, bound):
    """Each surviving row needs a distinct scan occurrence, except at a global aggregate."""
    node, fixed = trace_group_input(nodes, limit.input, limit.keys)
    if isinstance(node, Aggregate) and node.phase == "undefined" and not node.keys:
        return 1
    if not isinstance(node, Scan) or tables[node.table].derived_from is not None:
        return None
    table = tables[node.table]
    columns = table.column_map()
    stored = {c.source for c in node.columns if c.output in fixed and columns[c.source].type in INTEGER_TYPES}
    return rows_with_fixed_columns(bound, table, stored)


def _integer_constant(expr):
    if expr.kind == "literal" and expr.result_type in INTEGER_TYPES:
        return expr.value
    if (expr.kind in {"add", "sub"} and expr.result_type in INTEGER_TYPES
            and all(a.kind == "literal" and a.result_type in INTEGER_TYPES for a in expr.args)):
        a, b = (arg.value for arg in expr.args)
        value = a + b if expr.kind == "add" else a - b
        low, high = integer_bounds(expr.result_type)
        if low <= value < high:
            return value
    return None


def _one_position(predicate, position):
    """Intersect necessary bounds on a one-based Uint64 ROW_NUMBER."""
    low, high = 1, (1 << 64) - 1
    shifted = []
    for term in _conjuncts(predicate):
        if term.kind not in {"eq", "lt", "lte", "gt", "gte"} or len(term.args) != 2:
            continue
        expr, limit = term.args
        if limit.kind != "literal" or limit.result_type != "Uint64":
            continue
        if expr.kind == "column" and expr.column == position:
            if term.kind in {"eq", "gt", "gte"}:
                low = max(low, limit.value + (term.kind == "gt"))
            if term.kind in {"eq", "lt", "lte"}:
                high = min(high, limit.value - (term.kind == "lt"))
        elif (term.kind == "lte" and expr.kind == "sub" and expr.result_type == "Uint64"
              and len(expr.args) == 2):
            number, offset = expr.args
            if (number.kind == "column" and number.column == position
                    and offset.kind == "literal" and offset.result_type == "Uint64"):
                shifted.append((offset.value, limit.value))
    for offset, count in shifted:
        # OFFSET followed by LIMIT can use rn > offset AND rn - offset <= count.
        # Require a separate lower bound ruling out unsigned subtraction wrap.
        if low >= offset:
            high = min(high, offset + count)
    return high <= low


def single_position_partition(group, nodes):
    """Return the ROW_NUMBER input and partition for a single-position filter.

    The caller must prove Uint64 capacity for that partition before
    inferring a singleton group. Projected group keys must
    fix the complete partition. No join or other expanding operator may
    intervene between selection of the row and its aggregate.
    """
    keys = set(group.keys)
    node = nodes[group.input]
    while isinstance(node, Project) and not node.logical_window:
        keys = {c.expression.column for c in node.columns if c.output in keys and c.expression.kind == "column"}
        node = nodes[node.input]
    if not isinstance(node, Filter):
        return None
    window = nodes[node.input]
    if not isinstance(window, Project) or not window.logical_window:
        return None
    fixed = {c.expression.column for c in window.columns if c.output in keys and c.expression.kind == "column"}
    for column in window.columns:
        expr = column.expression
        if (expr.kind == "window_row_number" and set(expr.partition_by or ()) <= fixed
                and _one_position(node.predicate, column.output)):
            return window.input, expr.partition_by or ()
    return None


def singleton_numbered_group(group, nodes):
    """Use only after the cardinality walk has checked every rank's capacity."""
    return single_position_partition(group, nodes) is not None


def _float_constant(expr):
    if expr.kind == "literal" and expr.result_type == DOUBLE:
        value, = struct.unpack(">d", expr.value.to_bytes(8, "big"))
        return value if math.isfinite(value) else None
    if expr.kind == "cast_double" and expr.args[0].kind == "literal" and expr.args[0].result_type in INTEGER_TYPES:
        return float(expr.args[0].value)
    return None


def exact_constant_variance(rows, units):
    """All non-NULL inputs have one converted value, in units of a common power of two."""
    if rows >= 1 << 64:
        return False
    if rows <= 3 or units <= 1:
        # A pair has its exact mean. The third mean is not used until a
        # fourth row arrives. For x = +/-2^k, even rounded child counts
        # satisfy RN(x*a + x*b) = x*RN(a+b), so every mean remains x.
        return True
    # Only proper partial means feed a later delta. Powers of two in any
    # proper count are exact scale factors for its product with x.
    largest_odd_weight = 2 * (rows // 2) - 1
    return largest_odd_weight * units <= 1 << 53


def _coefficient_upper(low, high, rows, constant_input=False):
    """Upper bound for a non-NaN sample deviation divided by the integral AVG of the same bag."""
    if low > high or rows >= 1 << 64:
        return None
    if high <= 0:
        # A negative integer makes the sum strictly negative in any order.
        # A zero mean then requires all present inputs to be zero: their
        # deviation is zero or NaN. Neither case gives a positive ratio.
        return 0
    if rows <= 1:
        return -math.inf
    common = rounded_integer(low)
    if common > 0 and common == rounded_integer(high) and exact_constant_variance(rows, common // (common & -common)):
        # For a common positive input even a rounded integral AVG stays
        # positive, and the sample deviation is zero or singleton NaN.
        return 0
    if (constant_input or low == high) and rows <= 1 << 50:
        # Fix the common converted value x within this group. Negative, zero
        # and all-NULL groups give a nonpositive, NaN or NULL coefficient.
        # For x > 0, write u=2^-53. A computed Welford mean of k leaves
        # differs from x by at most 8*(k-1)*u*x. Inductively each child is
        # positive and below 2x. Its existing error enters the parent as a
        # convex combination. Rounding the two weighted products, addition
        # and division adds at most ((1+u)^3-1)*2x < 8u*x. A sequential
        # update also adds < 8u*x by rounding the delta, division and sum.
        # Counts are exact and integer inputs keep all nonzero terms normal.
        #
        # For children of sizes a,b the unrounded difference of their
        # computed means is bounded by 8*(a+b)*u*x. Its squared contribution
        # has weight a*b/(a+b), including the singleton update. Summing
        # a*b*(a+b) over ANY reduction tree gives (n^3-n)/3 by telescoping
        # (a+b)^3-a^3-b^3. After dividing by n-1 and x^2 the squared ratio
        # is at most 64*u^2*n*(n+1)/3 before the remaining roundings.
        #
        # Each nonnegative cross term rounds at most 2n+16 times through
        # the squared result (two M2 additions per ancestor). The integral
        # AVG can deflate the squared denominator by at most 2n roundings.
        # Together the inflation is <= (1-u)^-(4n+16) < 2 through 2^50.
        # Even at that endpoint 128*u^2*n*(n+1)/3 is strictly below one.
        return 1
    if low > 0:
        # For varying positive leaves in [L,H], the exact population M2 is
        # <= n*(H-mean)*(mean-L). A rounded child mean has absolute error
        # <= 8*(k-1)*u*H by the same weighted-mean induction as above.
        # Apply the triangle inequality to the vector of child differences
        # scaled by sqrt(a*b/(a+b)). The exact component has norm sqrt(M2).
        # Telescoping the squared error component as above bounds its effect
        # on the sample coefficient by 8*u*(H/L)*sqrt(n*(n+1)/3).
        # Rounding the remaining operations inflates the combined upper bound
        # by at most (1-u)^-(2n+8). See TRUSTED_CORE for the endpoint checks.
        if high <= 2 * low and rows <= 1 << 48:
            return 1
        if high <= 4 * low and rows <= 1 << 46:
            return 1
        # At exactly five, a four-row group (L,L,L,5L) has true ratio one.
        # Leave enough margin for conversion and every rounded observation.
        if (5 * low - high) * (1 << 32) >= low and rows <= 1 << 40:
            return 1
    return None


def coefficient_filter_rejects(plan, nodes, group, intervals, rows, constant_inputs=()):
    """Every use of this group's output goes through a rejecting filter."""
    if plan.subplans or group.id == plan.root:
        return False
    roles = {}
    bounds = {}
    for t in group.aggregates:
        if t.unwrap or t.distinct or t.state is None or t.input not in intervals:
            continue
        if ((t.function, t.state.kind) in {("avg", "integral_double_v1"), ("stddev_samp", "binary64_variance_v1")}
                and t.state.source_type in INTEGER_TYPES):
            roles[t.output] = (t.function, t.input)
            if t.input not in bounds:
                bounds[t.input] = _coefficient_upper(*intervals[t.input], rows, t.input in constant_inputs)
    if not any(cap is not None for cap in bounds.values()):
        return False

    def upper(expr):
        if expr.kind == "null" and expr.result_type == DOUBLE:
            return -math.inf
        if expr.kind == "if" and expr.result_type == DOUBLE:
            yes, no = (upper(branch) for branch in expr.args[1:])
            return max(yes, no) if yes is not None and no is not None else None
        if expr.kind == "div" and expr.result_type == DOUBLE and all(a.kind == "column" for a in expr.args):
            numerator, denominator = (roles.get(a.column) for a in expr.args)
            if numerator and numerator[0] == "stddev_samp" and denominator == ("avg", numerator[1]):
                return bounds[numerator[1]]
        return _float_constant(expr)

    parents = {}
    for node in nodes.values():
        for child in plan_node_inputs(node):
            parents[child] = None if child in parents else node
    node = parents.get(group.id)
    while isinstance(node, Project) and _row_local(node) and all(c.expression.kind == "column" for c in node.columns):
        roles = {c.output: roles[c.expression.column] for c in node.columns if c.expression.column in roles}
        node = parents.get(node.id)
    if not isinstance(node, Filter):
        return False
    for term in _conjuncts(node.predicate):
        if term.kind == "gt" and not term.null_safe:
            limit, threshold = upper(term.args[0]), _float_constant(term.args[1])
            if limit is not None and threshold is not None and limit <= threshold:
                return True
    return False


def _singleton_upper(expr, columns):
    # -inf represents only NULL or NaN. Literal infinities get no bound.
    # A one-input integer Welford state finishes with sqrt(+0 / +0).
    if expr.kind == "column":
        return columns.get(expr.column)
    if expr.result_type != DOUBLE:
        return None
    if expr.kind == "null" or (expr.kind == "div" and _singleton_upper(expr.args[0], columns) == -math.inf):
        return -math.inf
    if expr.kind == "if":
        yes, no = (_singleton_upper(branch, columns) for branch in expr.args[1:])
        if yes is not None and no is not None:
            return max(yes, no)
    return _float_constant(expr)


def _singleton_columns(group):
    return {t.output: -math.inf for t in group.aggregates if t.function == "stddev_samp" and t.state
            and t.state.kind == "binary64_variance_v1" and t.state.source_type in INTEGER_TYPES}


def _rejects_singleton(term, columns):
    if term.kind not in {"gt", "gte"} or term.null_safe:
        return False
    left, right = term.args
    threshold = _float_constant(right)
    if threshold is None:
        return False
    upper = _singleton_upper(left, columns)
    return upper is not None and (upper < threshold or upper == threshold and term.kind == "gt")


def requires_multiple_rows(group, predicate) -> bool:
    """A surviving keyed group must contain at least two occurrences."""
    if not isinstance(group, Aggregate) or group.phase != "undefined" or group.distinct_all or not group.keys:
        return False
    columns = _singleton_columns(group)
    return bool(columns) and any(_rejects_singleton(term, columns) for term in _conjuncts(predicate))


def _row_local(node):
    if not isinstance(node, Project):
        return isinstance(node, Filter)
    return not node.logical_window and all(
        not (col.error_on_null or col.require_total or col.require_at_most_one is not None
             or col.expression.kind == "checked_concat") for col in node.columns
    )


@dataclass(frozen=True)
class CompanionGroups:
    """Two distinct groups, the keys they share and their separate row demands.

    Both groups must fit in the same slice of the input bag. The smaller
    demand bounds how many rows must be reserved for any group's partner.
    """

    group: Aggregate
    shared_keys: frozenset[str]
    minimum_rows: tuple[int, int]
    shared_outputs: frozenset[str] = frozenset()


def companion_groups(plan, nodes, schemas) -> CompanionGroups | None:
    """Find a grouped self-join whose two outputs require different groups.

    Require the same deterministic input bag on both arms. Aggregates
    themselves may depend on evaluation order. The singleton test must
    hold in every such order, with the other arm unconstrained.
    """
    if schemas is None or plan.subplans:
        return None
    node = nodes[plan.root]
    trunk = []
    while _row_local(node) or isinstance(node, Sort) or (isinstance(node, Limit) and not node.ensure_at_most_one):
        if isinstance(node, (Sort, Limit)):
            # Rows discarded after selection could already have influenced a
            # top/limit. Only predicates below this boundary restrict its input.
            trunk.clear()
        else:
            trunk.append(node)
        node = nodes[node.input]
    if not isinstance(node, Join) or node.kind not in {"inner", "cross"}:
        return None
    join = node
    if schemas[join.left].keys() & schemas[join.right].keys():
        return None
    paths = []
    group = None
    for arm in (join.left, join.right):
        node = nodes[arm]
        path = []
        while _row_local(node):
            path.append(node)
            node = nodes[node.input]
        if not isinstance(node, Aggregate) or node.phase != "undefined" or node.distinct_all or not node.keys:
            return None
        if group is not None and node.id != group.id:
            return None
        group = node
        paths.append(path)
    for name in _plan_descendants(nodes, group.input):
        node = nodes[name]
        if not (_row_local(node) or (isinstance(node, Scan) and node.pushed_limit is None)
                or (isinstance(node, Join) and node.kind in {"inner", "cross"})):
            return None

    fixed = [{}, {}]
    rejects_singleton = [False, False]
    shared_keys = set()

    def match_columns(left, right, fields):
        a, b = fields.get(left), fields.get(right)
        if a is not None and b is not None and a[0] != b[0] and a[1] == b[1]:
            shared_keys.add(a[1])

    def constrain(predicate, fields, singleton_columns):
        for term in _conjuncts(predicate):
            if term.kind == "eq" and all(arg.kind == "column" for arg in term.args):
                match_columns(term.args[0].column, term.args[1].column, fields)
            if term.kind == "eq" and not term.null_safe:
                for field, literal in (term.args, term.args[::-1]):
                    if field.kind == "column" and field.column in fields:
                        constant = _integer_constant(literal)
                        if constant is not None:
                            arm, key = fields[field.column]
                            fixed[arm][key] = constant
            for side, columns in singleton_columns.items():
                if _rejects_singleton(term, columns):
                    rejects_singleton[side] = True

    def trace(path, fields, singleton_columns):
        for node in reversed(path):
            if isinstance(node, Project):
                fields = {c.output: fields[c.expression.column] for c in node.columns
                          if c.expression.kind == "column" and c.expression.column in fields}
                singleton_columns = {
                    side: {c.output: value for c in node.columns
                           if (value := _singleton_upper(c.expression, columns)) is not None}
                    for side, columns in singleton_columns.items()
                }
            elif isinstance(node, Filter):
                constrain(node.predicate, fields, singleton_columns)
        return fields, singleton_columns

    joined = {}
    singleton_columns = {}
    for side, path in enumerate(paths):
        fields = {k: (side, k) for k in group.keys if schemas[group.id][k].type in INTEGER_TYPES}
        aliases, columns = trace(path, fields, {side: _singleton_columns(group)})
        joined.update(aliases)
        singleton_columns.update(columns)
    # Check each singleton hypothesis with the opposite arm unconstrained.
    for key in join.keys:
        match_columns(key.left, key.right, joined)
    constrain(join.predicate, joined, singleton_columns)
    trace(trunk, joined, singleton_columns)
    if not any(fixed[0][k] != fixed[1][k] for k in fixed[0].keys() & fixed[1].keys()):
        return None
    shared_keys.update(k for k in fixed[0].keys() & fixed[1].keys() if fixed[0][k] == fixed[1][k])
    shared_outputs = frozenset(name for name, (_, key) in joined.items() if key in shared_keys)
    minima = tuple(2 if reject else 1 for reject in rejects_singleton)
    return CompanionGroups(group, frozenset(shared_keys), minima, shared_outputs)
