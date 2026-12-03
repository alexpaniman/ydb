"""Bounds on the cardinality and observable values of filtered groups."""

import math
import struct

from .ir import Filter, Join, Limit, Project, Scan, Sort, _conjuncts, _plan_descendants, plan_node_inputs
from .types import DOUBLE, INTEGER_TYPES, integer_bounds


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


def _float_constant(expr):
    if expr.kind == "literal" and expr.result_type == DOUBLE:
        value, = struct.unpack(">d", expr.value.to_bytes(8, "big"))
        return value if math.isfinite(value) else None
    if expr.kind == "cast_double" and expr.args[0].kind == "literal" and expr.args[0].result_type in INTEGER_TYPES:
        return float(expr.args[0].value)
    return None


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
    if low > 0 and high <= 4 * low and rows <= 1 << 32:
        # Let L and H be the rounded endpoint values. Rounding is monotone
        # and commutes with scaling by four, so H <= 4L also holds for the
        # converted leaves. For their true mean m, (H-x)(x-L) >= 0 gives
        # M2/n <= (H-m)(m-L) <= m^2*(H-L)^2/(4HL) <= 9*m^2/16.
        #
        # Each computed Welford mean differs from its true child mean by
        # <= 16*(n-1)*u*H, u=2^-53. Inductively the children are positive
        # and below 2H. Their existing errors enter as a convex combination.
        # The local rounded weighted products, sum and division add < 8uH;
        # so do subtraction, division and addition in a sequential update.
        # Counts are exact. Thus before rounding the subtraction, each
        # delta differs from its true value by <= 32*n*u*H <= L/16384.
        # As |true delta| <= 3L, the excess in a squared delta is at most
        # L^2*(6/16384+1/16384^2). The sum of cross-term weights is at most
        # 32n (charge the smaller child, as below). The total excess is
        # < n*L^2/80. For n >= 3, sample division costs at most 3/2.
        # For n=2 the singleton delta has no inherited mean error and the
        # exact sample ratio squared is <= 2*((H-L)/(H+L))^2 <= 18/25.
        #
        # Through the squared ratio, inflating the nonnegative M2 terms
        # costs <= 2n+12 roundings; deflating integral AVG costs <= 2n
        # more (squaring its divisor). Their combined factor is below
        # (1-u)^-(4n+12) < 9/8. Both 18/25 and (9/16+1/80)*3/2
        # remain below one after inflation.
        return 1
    if low <= 0 or high > 2 * low or rows > 1 << 48:
        return None
    # Every k*endpoint, 1 <= k <= rows, must be exactly representable.
    # Monotonicity then keeps weighted means and AVG in [low, high].
    # Sequential updates stay there too: subtraction in this interval is
    # exact (Sterbenz), and the rounded step lies between zero and delta.
    if any(rows * (x // (x & -x)) > 1 << 53 for x in (low, high)):
        return None
    if rows <= 1 << 40:
        # An update or weighted merge introduces <= 4*u*high absolute
        # mean error (u=2^-53); all preceding mean errors take a convex
        # combination. Thus each delta differs from the exact difference
        # of its child means by <= 8*u*rows*high <= low/512.
        # The exact cross terms sum to the population M2, <= n*low^2/4
        # by the range bound high-low <= low. Replacing the deltas adds
        # <= n*low^2*40*(2/512+1/512^2), using the smaller-child charge
        # below. The sum is < 0.41*n*low^2. Rounding through the squared
        # output ratio costs < 9/8, sample division at most 2, and AVG
        # is at least low. The rounded coefficient is therefore < 1.
        return 1
    # A Welford merge adds at most (high-low)^2 * min(a,b) before
    # rounding. Charge one unit to each leaf in the smaller child. Its
    # group size at least doubles each time, so each leaf is charged at
    # most floor(log2(rows)) times. A sequential update has b=1.
    # Each term incurs at most 2*rows+12 roundings through the final
    # division and square root (counting root error twice when squared).
    # For rows <= 2^48 their combined relative factor is < 2. Sample
    # division contributes rows/(rows-1) <= 2. NULL and NaN never pass >.
    if 4 * (rows.bit_length() - 1) * (high - low)**2 <= low**2:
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


def _row_local(node):
    if not isinstance(node, Project):
        return isinstance(node, Filter)
    return not node.logical_window and all(
        not (col.error_on_null or col.require_total or col.require_at_most_one is not None
             or col.expression.kind == "checked_concat") for col in node.columns
    )


def companion_group_rows(plan, nodes, group, schemas):
    """Minimum rows in a distinct companion and grouping fields shared by both arms.

    Both arms must read the same deterministic grouped bag. If a group is
    larger than the total input bound minus this reserve, the other groups
    cannot supply a partner, whatever value that large group's aggregate takes.
    """
    if schemas is None or plan.subplans or group.distinct_all or not group.keys:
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
    for arm in (join.left, join.right):
        node = nodes[arm]
        path = []
        while _row_local(node):
            path.append(node)
            node = nodes[node.input]
        if node.id != group.id:
            return None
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
            if term.kind == "gt" and not term.null_safe:
                left, right = term.args
                threshold = _float_constant(right)
                if threshold is not None:
                    for side, columns in singleton_columns.items():
                        upper = _singleton_upper(left, columns)
                        if upper is not None and upper <= threshold:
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
        uppers = {t.output: -math.inf for t in group.aggregates if t.function == "stddev_samp" and t.state
                  and t.state.kind == "binary64_variance_v1" and t.state.source_type in INTEGER_TYPES}
        aliases, columns = trace(path, fields, {side: uppers})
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
    return (2 if all(rejects_singleton) else 1), frozenset(shared_keys)
