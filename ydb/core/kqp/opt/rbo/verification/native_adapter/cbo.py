"""When an unstaged CBO join implements the observed logical result."""

from rbo_verifier import keys as key_facts
from rbo_verifier.group_cardinality import single_position_partition
from rbo_verifier.ir import (
    Aggregate, EmptySource, Filter, Join, Project, RequiredGroupBound, Scan, Sort, UnionAll,
    _total_probe_expression, expression_columns,
)
from rbo_verifier.types import BOOL, DATE_TIME_BOUNDS, INTEGER_TYPES, STRING_TYPES

from .archive import array, keys, require, string, uint


_MAP_JOIN = 3
_GRACE_JOIN = 4
_COUNT_GUARD = "unstaged join has unreviewed evaluation of a scalar COUNT guard"
_VISIBLE_ORDER = "unstaged join needs a sort determining the visible result"
_EXACT_TYPES = INTEGER_TYPES | STRING_TYPES | DATE_TIME_BOUNDS.keys() | {BOOL, "Void"}


def check_join(node, left, right, join_settings):
    """Discharge the two input routes from the pre-stage CBO assignment."""
    props, fields = node["unstaged_properties"], node["fields"]
    keys(props, {"join_algo"}, {"left_shuffle_by", "right_shuffle_by"})
    algorithm = uint(props["join_algo"])
    require(algorithm in {_MAP_JOIN, _GRACE_JOIN}, "unreviewed unstaged join algorithm")
    require(fields["join_kind"] in {"Inner", "Left", "LeftSemi", "LeftOnly"} and fields["keys"],
            "unstaged join requires a supported equijoin")
    pairs = [(string(k["left"]), string(k["right"])) for k in fields["keys"]]
    require(all(l in left and r in right and left[l][0] == right[r][0] and left[l][0] in INTEGER_TYPES | STRING_TYPES
                for l, r in pairs), "unstaged join needs matching key representations")
    if algorithm == _MAP_JOIN:
        # AssignStage broadcasts the right side. Each preserved left occurrence
        # is on one task, with all matching right payloads available there.
        require(len(props) == 1, "unexpected shuffle assignment for a broadcast join")
    else:
        # An absent vector defaults to the full join key. An explicitly empty
        # vector eliminates that shuffle and needs evidence from the producer.
        left_keys, right_keys = zip(*pairs)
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
    require(all(c.type in _EXACT_TYPES for schema in schemas.values() for c in schema.values()),
            "unstaged join observation has an unreviewed scalar carrier")
    nodes = snapshot.plan.node_map()
    unique = _unique_keys(snapshot, schemas)
    terminal, order_bound = _visible_order(snapshot.plan, nodes, unique)
    required = []
    for node in nodes.values():
        if isinstance(node, Project) and node.logical_window:
            admitted = _ranking_bag(node, schemas[node.input], unique[node.input])
        elif isinstance(node, Project):
            limit = _scalar_guard_requirement(node, nodes, unique)
            if limit is not None:
                required.append(limit)
            admitted = all(
                (p.expression.kind == "void" or _total_probe_expression(p.expression))
                and not p.error_on_null and not p.require_total for p in node.columns)
        elif isinstance(node, (Join, Filter)):
            admitted = _total_probe_expression(node.predicate)
        elif isinstance(node, Scan):
            admitted = node.pushed_limit is None and (node.predicate is None or _total_probe_expression(node.predicate))
        elif isinstance(node, Aggregate):
            admitted = _aggregate_bag(node, schemas[node.input])
        elif isinstance(node, Sort):
            admitted = node.phase == "undefined" and (
                node.limit is None or
                node is terminal and node.limit.kind == "literal" and node.limit.result_type == "Uint64")
        else:
            admitted = isinstance(node, (EmptySource, UnionAll))
        require(admitted, f"unstaged join observation depends on unreviewed evaluation at {node.id}")

    if order_bound is not None:
        required.append(order_bound)
    return tuple(dict.fromkeys(required))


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
    return RequiredGroupBound(group.input, group.keys, 1, _COUNT_GUARD)


def _project_inputs(node, outputs):
    return {name for p in node.columns if p.output in outputs for name in expression_columns(p.expression)}


def _visible_order(plan, nodes, unique) -> tuple[Sort, RequiredGroupBound | None]:
    """Find the terminal sort and prove that its peer choices are unobservable."""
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
    require(isinstance(node, Sort) and node.order and all(k.comparison is None for k in node.order),
            _VISIBLE_ORDER)
    # A full sort includes every peer. A prefix can split a tie, so even
    # a hidden column tested later can change the number of visible rows.
    if node.limit is not None:
        visible.update(selectors)
    order = {k.column for k in node.order}
    key = unique[node.input]
    if visible <= order or key is not None and key <= order:
        return node, None
    return node, RequiredGroupBound(node.input, tuple(sorted(order)), 1, _VISIBLE_ORDER)


def _aggregate_bag(node, inputs):
    """Reordering the joined rows must preserve each group's result."""
    if node.phase != "undefined":
        return False
    for trait in node.aggregates:
        if trait.unwrap or trait.state is not None:
            return False
        if trait.function == "sum":
            # Addition modulo 2**64 is associative and commutative. The
            # bag fixes NULL presence and the DISTINCT set independently.
            if inputs[trait.input].type not in INTEGER_TYPES:
                return False
        elif trait.function not in {"count", "min", "max", "distinct"}:
            return False
    return True


def _ranking_bag(node, inputs, unique):
    # A validated logical Window carries all input fields. RANK gives each
    # peer the same rank. ROW_NUMBER can permute a tie only if every possible
    # assignment yields the same bag of (input row, number) pairs.
    functions = [p.expression for p in node.columns if p.expression.kind != "column"]
    if len(functions) != 1:
        return False
    rank = functions[0]
    if rank.kind not in {"window_rank", "window_row_number"} or any(k.comparison is not None for k in rank.order_by):
        return False
    peers = set(rank.partition_by).union(k.column for k in rank.order_by)
    return rank.kind == "window_rank" or inputs.keys() <= peers or unique is not None and unique <= peers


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
            if node.kind in {"left_semi", "left_anti"}:
                key = left
            elif node.kind in {"right_semi", "right_anti"}:
                key = right
            elif schemas[node.left].keys().isdisjoint(schemas[node.right]):
                # Each kept occurrence has at most one partner if the opposite
                # equality columns cover a key. An outer miss emits it once.
                if node.kind in {"left", "inner", "cross"} and right is not None and right <= {k.right for k in node.keys}:
                    key = left
                if key is None and node.kind in {"right", "inner", "cross"} and left is not None and left <= {k.left for k in node.keys}:
                    key = right
                if key is None and node.kind in {"left", "right", "inner", "cross"} and left is not None and right is not None:
                    # The pair identifies a match. An unmatched preserved row
                    # occurs once and cannot also have a matched partner.
                    key = left | right
        unique[ident] = key
    return unique
