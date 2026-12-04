"""When an unstaged CBO join implements the observed logical result."""

from rbo_verifier.ir import (
    Aggregate, EmptySource, Filter, Join, Project, Scan, Sort, UnionAll, _total_probe_expression, expression_columns,
)
from rbo_verifier.types import BOOL, DATE_TIME_BOUNDS, INTEGER_TYPES, STRING_TYPES

from .archive import array, keys, require, string, uint


_MAP_JOIN = 3
_GRACE_JOIN = 4
_EXACT_TYPES = INTEGER_TYPES | STRING_TYPES | DATE_TIME_BOUNDS.keys() | {BOOL, "Void"}


def check_join(node, left, right):
    """Discharge the two input routes from the pre-stage CBO assignment."""
    props, fields = node["unstaged_properties"], node["fields"]
    keys(props, {"join_algo"}, {"left_shuffle_by", "right_shuffle_by"})
    algorithm = uint(props["join_algo"])
    require(algorithm in {_MAP_JOIN, _GRACE_JOIN}, "unreviewed unstaged join algorithm")
    require(fields["join_kind"] in {"Inner", "Left", "LeftSemi", "LeftOnly"} and fields["keys"]
            and not fields["predicates"] and all(k["equal_nulls"] is False for k in fields["keys"]),
            "unstaged join requires ordinary equijoin keys and no residual predicate")
    pairs = [(string(k["left"]), string(k["right"])) for k in fields["keys"]]
    require(all(l in left and r in right and left[l][0] == right[r][0] and left[l][0] in INTEGER_TYPES | STRING_TYPES
                for l, r in pairs), "unstaged join needs matching key representations")
    if algorithm == _MAP_JOIN:
        # AssignStage broadcasts the right side. Each preserved left occurrence
        # is on one task, with all matching right payloads available there.
        require(len(props) == 1, "unexpected shuffle assignment for a broadcast join")
        return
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


def check_observation(snapshot, schemas):
    """The join may change row visitation. Prove that the whole result is fixed by its bag."""
    require(not snapshot.plan.subplans, "unstaged join observation has subplan demand")
    require(all(c.type in _EXACT_TYPES for schema in schemas.values() for c in schema.values()),
            "unstaged join observation has an unreviewed scalar carrier")
    nodes = snapshot.plan.node_map()
    for node in nodes.values():
        if isinstance(node, Project):
            admitted = not node.logical_window and all(
                (p.expression.kind == "void" or _total_probe_expression(p.expression))
                and not p.error_on_null and not p.require_total and p.require_at_most_one is None for p in node.columns)
        elif isinstance(node, (Join, Filter)):
            admitted = _total_probe_expression(node.predicate)
        elif isinstance(node, Scan):
            admitted = node.pushed_limit is None and (node.predicate is None or _total_probe_expression(node.predicate))
        elif isinstance(node, Aggregate):
            admitted = node.phase == "undefined" and all(
                t.function in {"count", "min", "max", "distinct"} and not t.unwrap and t.state is None for t in node.aggregates)
        elif isinstance(node, Sort):
            admitted = node.phase == "undefined" and node.limit is None
        else:
            admitted = isinstance(node, (EmptySource, UnionAll))
        require(admitted, f"unstaged join observation depends on unreviewed evaluation at {node.id}")

    visible = set(snapshot.plan.output)
    node = nodes[snapshot.plan.root]
    while isinstance(node, (Project, Filter)):
        if isinstance(node, Project):
            visible = {name for p in node.columns if p.output in visible for name in expression_columns(p.expression)}
        node = nodes[node.input]
    # Each complete sort-key tie must have the same visible row. This also
    # covers computed result columns that depend only on the sorted fields.
    require(isinstance(node, Sort) and node.order and all(k.comparison is None for k in node.order)
            and visible <= {k.column for k in node.order}, "unstaged join needs a sort determining the visible result")
