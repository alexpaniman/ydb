"""When an unstaged CBO join implements the observed logical result."""

from rbo_verifier import decimal, keys as key_facts
from rbo_verifier.analysis import ValidatedPlan
from rbo_verifier.group_cardinality import single_position_partition
from rbo_verifier.ir import (
    Aggregate, EmptySource, Filter, Join, Project, RequiredGroupBound, Scan, Sort, UnionAll,
    _total_probe_expression, expression_columns, uses_binary64,
)
from rbo_verifier.join import Payload, shape
from rbo_verifier.terminal_order import logical_terminal
from rbo_verifier.types import BOOL, DATE_TIME_BOUNDS, INTEGER_TYPES, STRING_TYPES, supports_stable_pickle

from .archive import array, keys, require, string, uint


_MAP_JOIN = 3
_GRACE_JOIN = 4
_COUNT_GUARD = "unstaged join has unreviewed evaluation of a scalar COUNT guard"
_VISIBLE_ORDER = "unstaged join needs a sort determining the visible result"
_EXACT_TYPES = INTEGER_TYPES | STRING_TYPES | DATE_TIME_BOUNDS.keys() | {BOOL, "Void"}


def check_join(node, left, right, join_settings, exact_keys):
    """Discharge the two input routes from the pre-stage CBO assignment."""
    props, fields = node["unstaged_properties"], node["fields"]
    keys(props, {"join_algo"}, {"left_shuffle_by", "right_shuffle_by"})
    algorithm = uint(props["join_algo"])
    require(algorithm in {_MAP_JOIN, _GRACE_JOIN}, "unreviewed unstaged join algorithm")
    require(fields["join_kind"] in {"Inner", "Left", "LeftSemi", "LeftOnly"} and fields["keys"],
            "unstaged join requires a supported equijoin")
    pairs = [(k["left"], k["right"]) for k in exact_keys]
    require(all(left[lhs][0] == right[rhs][0] and left[lhs][0] in INTEGER_TYPES | STRING_TYPES
                for lhs, rhs in pairs), "unstaged join needs matching key representations")
    if len(exact_keys) != len(fields["keys"]):
        require(join_settings.get("use_block_hash_join") is True,
                "unstaged promoted join requires an enabled BlockHashJoin setting")
    if algorithm == _MAP_JOIN:
        # AssignStage broadcasts the right side. Each preserved left occurrence
        # is on one task, with all matching right payloads available there.
        require(len(props) == 1, "unexpected shuffle assignment for a broadcast join")
    else:
        # An absent vector defaults to the full join key. An explicitly empty
        # vector eliminates that shuffle and needs evidence from the producer.
        # A promoted equality does not imply equal hashes of the original
        # keys. Check the actual defaults against the exact subset, even
        # if only one of the vectors was omitted.
        left_keys, right_keys = zip(*((k["left"], k["right"]) for k in fields["keys"]))
        if "left_shuffle_by" in props:
            left_keys = tuple(map(string, array(props["left_shuffle_by"])))
        if "right_shuffle_by" in props:
            right_keys = tuple(map(string, array(props["right_shuffle_by"])))
        # Hash propagation assigns one function to both incoming shuffles. Every
        # matching pair must reach the same task at every position of the vector.
        require(left_keys and len(left_keys) == len(right_keys) and set(zip(left_keys, right_keys)) <= set(pairs),
                "unstaged join needs two aligned, nonempty shuffle keys")
    if fields["predicates"]:
        return "unstaged join residual predicate evaluation is unreviewed"
    # FinalizeJoinPhysicalProps selects the block implementation for every
    # admitted algorithm and kind when this setting is enabled. The physical
    # builder accepts these scalar key types and passes EqualNulls by ordinal.
    if any(k["equal_nulls"] for k in fields["keys"]) and not join_settings.get("use_block_hash_join"):
        return "unstaged null-equal join requires an enabled BlockHashJoin setting"
    return None


def observation_requirements(snapshot, schemas) -> tuple[RequiredGroupBound, ...]:
    """Check visit-order independence and collect bounds needed to rule out errors or ties."""
    require(not snapshot.plan.subplans, "unstaged join observation has subplan demand")
    nodes = snapshot.plan.node_map()
    payloads = {ident: {k for k, c in columns.items() if c.type not in _EXACT_TYPES}
                for ident, columns in schemas.items()}
    binary64 = uses_binary64(snapshot.semantic_mode)
    promoted = {n.id for n in nodes.values() if binary64 and isinstance(n, Join)
                and _binary64_key_test(n.predicate, schemas[n.left] | schemas[n.right])}
    if any(payloads.values()):
        for node in nodes.values():
            _check_payloads(node, schemas, payloads, binary64, node.id in promoted)
    unique = _unique_keys(snapshot, schemas)
    terminal, order_bound = _visible_order(snapshot, nodes, unique, schemas)
    required = []
    for node in nodes.values():
        if isinstance(node, Project) and node.logical_window:
            admitted = _window_bag(node, schemas[node.input], unique[node.input])
        elif isinstance(node, Project):
            limit = _scalar_guard_requirement(node, nodes, unique)
            if limit is not None:
                required.append(limit)
            admitted = all(
                (p.expression.kind == "void" or _total_value(p.expression))
                and not p.error_on_null and not p.require_total for p in node.columns)
        elif isinstance(node, (Join, Filter)):
            admitted = node.id in promoted or _total_probe_expression(node.predicate)
        elif isinstance(node, Scan):
            admitted = node.pushed_limit is None and (node.predicate is None or _total_probe_expression(node.predicate))
        elif isinstance(node, Aggregate):
            admitted = _aggregate_bag(node, schemas[node.input], required)
        elif isinstance(node, Sort):
            admitted = node.phase == "undefined" and (
                node.limit is None or
                node is terminal and node.limit.kind == "literal" and node.limit.result_type == "Uint64")
        else:
            admitted = isinstance(node, (EmptySource, UnionAll))
        require(admitted, f"unstaged join observation depends on unreviewed evaluation at {node.id}")

    if order_bound is not None and (required or not _fresh_terminal_order(snapshot)):
        required.append(order_bound)
    return tuple(dict.fromkeys(required))


def _fresh_terminal_order(snapshot):
    """The final sort can choose every peer permutation of a fixed input bag.

    AssignStage gives this Sort its own task with a gathering UnionAll.
    Its choices are independent of join visitation. A literal TopSort takes
    a prefix of each such order. Keep the sort in the interpreted plan.
    Only direct result aliases may observe it, and every key must be visible.
    """
    return snapshot.semantic_mode is None and logical_terminal(ValidatedPlan(snapshot)) is not None


def _packed_column(expr):
    # Admission is deliberately local to projections. Packing cannot make a
    # failing child expression total, or authorize a different join key type.
    return (expr.kind == "stable_pickle" and supports_stable_pickle(expr.source_type)
            and len(expr.args) == 1 and expr.args[0].kind == "column")


def _total_value(expr):
    # TIntegralDiv returns NULL on division by zero or signed overflow.
    # Its two operands still need their own totality checks.
    if expr.kind == "div" and expr.result_type in INTEGER_TYPES:
        return all(_total_probe_expression(arg) for arg in expr.args)
    return _packed_column(expr) or _total_probe_expression(expr)


def _binary64_key_test(expr, inputs):
    """Total scalar comparisons produced by split_join_keys on an unstaged join."""
    if expr.kind == "and":
        return all(_binary64_key_test(arg, inputs) for arg in expr.args)
    if expr.kind != "exists" and not (expr.kind == "eq" and expr.null_safe):
        return False

    def operand(arg):
        if arg.kind == "column":
            return inputs[arg.column].type == "Double"
        return arg.kind == "cast_double" and arg.source_type in INTEGER_TYPES and arg.args[0].kind == "column"

    return all(operand(arg) for arg in expr.args)


def _check_payloads(node, schemas, payloads, binary64, promoted):
    """Track where a Decimal or a Double can affect an observation."""
    error = "unstaged join observation has an unreviewed scalar carrier"
    outputs = payloads[node.id]
    require(all(schemas[node.id][k].type == "Double" or decimal.is_type(schemas[node.id][k].type)
                for k in outputs), error)
    if isinstance(node, Scan):
        require(not outputs or node.predicate is None and (
            binary64 or all(decimal.is_type(schemas[node.id][k].type) for k in outputs)), error)
    elif isinstance(node, Join):
        a, b = payloads[node.left], payloads[node.right]
        require(all(k.left not in a and k.right not in b for k in node.keys)
                and (promoted or not (expression_columns(node.predicate) & (a | b))), error)
    elif isinstance(node, Project):
        inputs = payloads[node.input]
        for p in node.columns:
            if p.output in outputs or expression_columns(p.expression) & inputs:
                expr = p.expression
                constant = expr.kind in {"literal", "null"} and decimal.is_type(schemas[node.id][p.output].type)
                require((expr.kind == "column" or constant or _packed_column(expr))
                        and not p.error_on_null and not p.require_total and p.require_at_most_one is None, error)
    elif isinstance(node, Sort):
        require(all(k.column not in outputs for k in node.order), error)
    elif isinstance(node, Filter):
        require(not (expression_columns(node.predicate) & outputs), error)
    elif isinstance(node, Aggregate):
        require(node.distinct_all or not (set(node.keys) & payloads[node.input]), error)
    else:
        require(not outputs, error)


def _scalar_guard_requirement(node, nodes, unique):
    """Every guard must test an actual COUNT on at most one input row."""
    counts = {p.require_at_most_one for p in node.columns if p.require_at_most_one is not None}
    if not counts:
        return None
    group = nodes[node.input]
    require(isinstance(group, Aggregate) and group.phase == "undefined"
            and counts <= {t.output for t in group.aggregates if t.function == "count"
                           and t.state is None and not t.unwrap},
            f"unstaged join observation depends on unreviewed evaluation at {node.id}")
    if unique[group.input] is not None and unique[group.input] <= set(group.keys):
        return None
    selected = single_position_partition(group, nodes)
    if selected is not None:
        # A position is unique only if the partition counter cannot wrap.
        source, partition = selected
        return RequiredGroupBound(source, partition, (1 << 64) - 1, _COUNT_GUARD)
    return RequiredGroupBound(group.input, group.keys, 1, _COUNT_GUARD, guard_project=node.id)


def _project_inputs(node, outputs):
    return {name for p in node.columns if p.output in outputs for name in expression_columns(p.expression)}


def _visible_order(snapshot, nodes, unique, schemas) -> tuple[Sort | None, RequiredGroupBound | None]:
    """Find the terminal sort and prove that its peer choices are unobservable."""
    plan = snapshot.plan
    visible = set(plan.output)
    selectors = set()
    node = nodes[plan.root]
    while isinstance(node, Filter) or isinstance(node, Project) and not node.logical_window:
        if isinstance(node, Project):
            visible = _project_inputs(node, visible)
            selectors = _project_inputs(node, selectors)
        else:
            selectors.update(expression_columns(node.predicate))
        node = nodes[node.input]
    if not isinstance(node, Sort) and (snapshot.unordered_result or unique[plan.root] == frozenset()):
        # Either only the bag is observed or at most one row can be
        # returned. Inner limits and errors are still checked separately.
        return None, None
    require(isinstance(node, Sort) and node.order and all(k.comparison is None for k in node.order),
            _VISIBLE_ORDER)
    # A full sort includes every peer. A prefix can split a tie, so even
    # a hidden column tested later can change the number of visible rows.
    if node.limit is not None:
        visible.update(selectors)
    order = {k.column for k in node.order}
    fixed = set(order)
    source = nodes[node.input]
    if (isinstance(source, Join) and source.kind == "inner"
            and schemas[source.left].keys().isdisjoint(schemas[source.right])):
        # In a matched pair, an integer equality fixes the partner value,
        # including a pair of NULLs for a null-safe key. An outer miss
        # would instead introduce a NULL unrelated to the preserved key.
        for pair in source.keys:
            if (schemas[source.left][pair.left].type in INTEGER_TYPES
                    and schemas[source.left][pair.left].type == schemas[source.right][pair.right].type
                    and (pair.left in order or pair.right in order)):
                fixed.update((pair.left, pair.right))
        # A tie need not identify the entire pair. Fixing a unique
        # partner also fixes every projected payload from that input.
        for side in (source.left, source.right):
            if unique[side] is not None and unique[side] <= fixed:
                fixed.update(schemas[side])
    key = unique[node.input]
    if visible <= fixed or key is not None and key <= fixed:
        return node, None
    return node, RequiredGroupBound(node.input, tuple(sorted(order)), 1, _VISIBLE_ORDER)


def _aggregate_bag(node, inputs, required):
    """Reordering the joined rows must preserve each group's result."""
    if node.phase != "undefined":
        return False
    if node.distinct_all:
        # Validated DistinctAll traits only alias the grouping keys. Each
        # Decimal group has a single scaled code (including NaN), or NULL.
        return all(inputs[k].type in _EXACT_TYPES or decimal.is_type(inputs[k].type) for k in node.keys)
    for trait in node.aggregates:
        dtype = inputs[trait.input].type
        if dtype not in _EXACT_TYPES or trait.function == "avg":
            maximum = _reduction_limit(trait, dtype)
            if maximum is None:
                return False
            required.append(RequiredGroupBound(
                node.input, node.keys, maximum, f"unstaged {trait.function} scalar carrier needs order independence",
                reduction=node.id))
            continue
        if trait.unwrap or trait.state is not None:
            return False
        if trait.function == "sum":
            # Addition modulo 2**64 is associative and commutative. The
            # bag fixes NULL presence and the DISTINCT set independently.
            if inputs[trait.input].type not in INTEGER_TYPES:
                return False
        elif trait.function not in {"count", "min", "max"}:
            return False
    return True


def _reduction_limit(trait, dtype):
    """Sufficient group size for a non-distinct logical SUM or AVG."""
    if trait.unwrap or trait.distinct:
        return None
    if trait.function == "avg" and trait.state is not None:
        if dtype in INTEGER_TYPES and trait.state.kind == "integral_double_v1":
            return 2  # At most one addition of converted values.
        if trait.state.kind != "decimal":
            return None
        accumulator = trait.state.sum_type
    elif trait.function == "sum" and trait.state is None:
        accumulator = trait.output_type
    elif trait.function == "count" and trait.state is None and decimal.is_type(dtype):
        return (1 << 64) - 1
    else:
        return None
    source, target = decimal.parse_type(dtype), decimal.parse_type(accumulator)
    if source is None or target is None or source.scale != target.scale:
        return None
    # Bound every finite partial sum in scaled integer units, including
    # sums larger than the final result when signs cancel.
    return min((10**target.precision - 1) // (10**source.precision - 1), (1 << 64) - 1)


def _window_bag(node, inputs, unique):
    # A validated logical Window carries all input fields. RANK gives each
    # peer the same rank. ROW_NUMBER can permute a tie only if every possible
    # assignment yields the same bag of (input row, number) pairs.
    functions = [p.expression for p in node.columns if p.expression.kind != "column"]
    if len(functions) != 1:
        return False
    call = functions[0]
    if call.kind not in {"window_rank", "window_dense_rank", "window_row_number", "window_frame_count"}:
        return False
    if any(k.comparison is not None for k in call.order_by):
        return False
    if call.kind in {"window_rank", "window_dense_rank"}:
        return True
    peers = set(call.partition_by).union(k.column for k in call.order_by)
    if call.kind == "window_frame_count":
        # RANGE includes complete peer groups. For ROWS, require a
        # NULL-safe key so join visitation cannot change any position.
        return call.window_frame.unit == "range" or unique is not None and unique <= peers
    return inputs.keys() <= peers or unique is not None and unique <= peers


def _unique_keys(snapshot, schemas):
    """Track a null-safe unique key at each producer. The empty key means at most one row."""
    tables, nodes, unique = snapshot.table_map(), snapshot.plan.node_map(), {}
    for ident in schemas:
        node = nodes[ident]
        key = None
        if isinstance(node, Scan):
            table = tables[node.table]
            columns = table.column_map()
            names = {c.source: c.output for c in node.columns}
            key = next((frozenset(names[c] for c in k.columns) for k in table.unique_keys if
                        all(c in names and (not k.nulls_distinct or not columns[c].nullable) for c in k.columns)), None)
        elif isinstance(node, (Filter, Sort)):
            key = unique[node.input]
        elif isinstance(node, Project):
            key = key_facts.projected_key(unique[node.input], node)
        elif isinstance(node, EmptySource):
            key = frozenset()
        elif isinstance(node, Aggregate):
            key = key_facts.aggregate_unique_key(node) if node.keys else frozenset()
        elif isinstance(node, Join):
            left, right = unique[node.left], unique[node.right]
            lhs, rhs = shape(node.kind).payloads
            if Payload.ABSENT in (lhs, rhs):
                key = key_facts.join_key(node.kind, left, right)
            elif Payload.PRESENT in (lhs, rhs) and schemas[node.left].keys().isdisjoint(schemas[node.right]):
                # Each kept occurrence has at most one partner if the opposite
                # equality columns cover a key. An outer miss emits it once.
                if lhs is Payload.PRESENT and right is not None and right <= {k.right for k in node.keys}:
                    key = left
                if key is None and rhs is Payload.PRESENT and left is not None and left <= {k.left for k in node.keys}:
                    key = right
                if key is None and left is not None and right is not None:
                    # The pair identifies a match. An unmatched preserved row
                    # occurs once and cannot also have a matched partner.
                    key = left | right
        unique[ident] = key
    return unique
