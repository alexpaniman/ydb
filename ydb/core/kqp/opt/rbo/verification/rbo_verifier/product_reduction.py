"""Preserve logical aggregate visits when a filtered product becomes unique lookups.

The leftmost scan drives both trees. Every right input in the keyed tree
can contribute at most one row per probe. Bag equality including *all*
driver columns then fixes the result of each driver occurrence, including
duplicates. This argument does not apply to a physical join or shuffle.
"""

from dataclasses import dataclass, replace

from .analysis import AnalysisError, ValidatedPlan, analyze_validated
from .ir import (
    Aggregate, Expr, Filter, Join, Project, Scan, SnapshotError, _plan_descendants, _total_probe_expression,
    snapshot_expressions,
)
from .keys import direct_equalities, scan_unique_key
from .logical_congruence import _scheduled_trait, joint_reduction_observation, proven_observation
from .projection_congruence import same_enclosure
from .row_lifting import _pure_project
from .types import INTEGER_TYPES


@dataclass(frozen=True)
class _Product:
    bag: ValidatedPlan
    reads: tuple[Scan, ...]
    kind: str


def _reduction_source(validated):
    """Find a common input, possibly feeding several grouping sets."""
    snapshot, plan = validated.snapshot, validated.snapshot.plan
    if snapshot.stage_graph is not None or plan.subplans:
        return None
    nodes = plan.node_map()
    roots = set()
    for group in plan.nodes:
        if (not isinstance(group, Aggregate) or group.phase != "undefined" or group.distinct_all
                or not any(_scheduled_trait(t, snapshot.semantic_mode is None) for t in group.aggregates)):
            continue
        node = nodes[group.input]
        while isinstance(node, Project):
            node = nodes[node.input]
        roots.add(node.id)
    if len(roots) == 1:
        return roots.pop()
    return None


def _keeps_driver(context, first, predicate, key):
    """The delayed cross planner can swap its first two scans.

    It never swaps when the first right scan is directly probeable.
    Later factors may move within a driver visit, where at most one
    complete tuple survives. Do not flatten nested ANDs here.
    """
    left, right = context.schemas[first.left], context.schemas[first.right]
    terms = predicate.args if predicate.kind == "and" else (predicate,)
    covered = set()
    for a, b in direct_equalities(terms):
        if a in right:
            a, b = b, a
        if a in left and b in right and left[a].type == right[b].type:
            covered.add(b)
    return key <= covered


def _feeds_groups(context, root):
    """Keep the input private to reductions, including shared grouping sets.

    The compact input can carry different unique-key metadata. A later
    join could use that fact to change its driving side. Stop each path
    at an aggregate, which derives fresh keys from its grouping columns.
    """
    pending = list(context.parents[root])
    while pending:
        node = context.nodes[pending.pop()]
        if isinstance(node, Project) and not node.logical_window and context.parents[node.id]:
            pending.extend(context.parents[node.id])
        elif not isinstance(node, Aggregate) or node.phase != "undefined":
            return False
    return True


def _product(context, root):
    """Require the same left-major enumeration in the reference and compact kernels."""
    nodes, snapshot = context.nodes, context.snapshot
    tables = snapshot.table_map()

    def unfiltered(key):
        node = nodes[key]
        while isinstance(node, Filter):
            node = nodes[node.input]
        return node

    node = unfiltered(root)
    if not isinstance(node, Join) or node.kind not in {"cross", "inner"}:
        return None
    kind = node.kind
    if kind == "cross" and (not isinstance(nodes[root], Filter) or nodes[root].input != node.id):
        return None
    reads = []
    while isinstance(node, Join):
        right = nodes[node.right] if kind == "cross" else unfiltered(node.right)
        if (node.kind != kind or not isinstance(right, Scan) or right.pushed_limit is not None
                or right.predicate is not None or node.left == node.right):
            return None
        # A single non-null integer key makes the direct-scan and
        # propagated-key kernels agree about which side is unique.
        table = tables[right.table]
        key = scan_unique_key(right, table)
        schema = context.schemas[right.id]
        if (len(table.unique_keys) != 1 or not key
                or any(schema[c].nullable or schema[c].type not in INTEGER_TYPES for c in key)):
            return None
        if kind == "inner":
            exact = {k.right for k in node.keys if context.schemas[node.left][k.left].type == schema[k.right].type}
            if not key <= exact:
                return None
            left = unfiltered(node.left)
        else:
            if node.keys or node.predicate != Expr("literal", result_type="Bool", nullable=False, value=True):
                return None
            left = nodes[node.left]
            if isinstance(left, Scan) and not _keeps_driver(context, node, nodes[root].predicate, key):
                return None
        reads.append(replace(right, id=""))
        node = left
    if not isinstance(node, Scan) or node.pushed_limit is not None:
        return None
    reads.append(replace(node, id=""))
    keep = _plan_descendants(nodes, root)
    if any(len(context.parents[k]) != 1 for k in keep if k != root) or not _feeds_groups(context, root):
        return None
    # No projections inside the product. In particular retain all driver
    # columns even when the final group observes only a measure.
    plan = replace(snapshot.plan, root=root, output=tuple(sorted(context.schemas[root])),
                   nodes=tuple(n for n in snapshot.plan.nodes if n.id in keep))
    bag = replace(snapshot, plan=plan, unordered_result=True)
    # Predicates can move onto rows previously rejected by another test.
    # Decimal casts are total and all their operands are checked as well.
    if any(e.kind != "cast_decimal" and not _total_probe_expression(replace(e, args=()), decimal_arithmetic=True)
           for e in snapshot_expressions(bag)):
        return None
    return _Product(ValidatedPlan(bag), tuple(reversed(reads)), kind)


def _single_reduction(context, product):
    """Identify the exact accumulator site whose result can be read multiple times."""
    groups = [n for n in context.nodes.values() if isinstance(n, Aggregate)]
    if len(groups) != 1:
        return None
    group, = groups
    # Keep every scan inside the proved input. In particular a use of
    # the group cannot be replaced with a fresh read of a base table.
    inputs = product.bag.schemas
    if any(isinstance(n, Scan) and n.id not in inputs for n in context.nodes.values()):
        return None
    # Resolve aliases down to the actual product columns. These maps
    # forward values and cannot drop, duplicate or test a row.
    keys, traits = group.keys, group.aggregates
    node = context.nodes[group.input]
    while isinstance(node, Project) and _pure_project(node, lambda e: e.kind == "column"):
        aliases = {c.output: c.expression.column for c in node.columns}
        keys = tuple(aliases[k] for k in keys)
        traits = tuple(replace(t, input=aliases[t.input]) for t in traits)
        node = context.nodes[node.input]
    if node.id == product.bag.snapshot.plan.root:
        return replace(group, id="", input="", keys=keys, aggregates=traits)
    return None


def _same_visits(a, b, bound, site=None):
    left, right = a.bag.snapshot, b.bag.snapshot
    if site is not None:
        # A pruned dimension can omit unused payloads. Its key and
        # all predicates still participate in the ordinary bag proof.
        # Never project away a driver column, even an unused one.
        if (len(a.reads) != len(b.reads) or a.reads[0] != b.reads[0]
                or any(replace(x, columns=y.columns) != y for x, y in zip(a.reads[1:], b.reads[1:]))):
            return False
        fields = {c.output for c in a.reads[0].columns}
        fields.update(site.keys)
        fields.update(t.input for t in site.aggregates)
        output = tuple(sorted(fields))
        if any(a.bag.schemas[left.plan.root][k] != b.bag.schemas[right.plan.root][k] for k in output):
            return False
        left = replace(left, plan=replace(left.plan, output=output))
        right = replace(right, plan=replace(right.plan, output=output))
    return proven_observation(left, right, before_evaluation=True, row_bound=bound,
                              schemas=(a.bag.schemas, b.bag.schemas)) == "bag"


def product_reduction_observation(before, after, row_bound):
    roots = _reduction_source(before), _reduction_source(after)
    if (None in roots or before.output_schema != after.output_schema
            or before.snapshot.tables != after.snapshot.tables
            or before.snapshot.unordered_result != after.snapshot.unordered_result):
        return None
    try:
        left, right = analyze_validated(before), analyze_validated(after)
        a, b = _product(left, roots[0]), _product(right, roots[1])
        if a is None or b is None or a.kind == b.kind:
            return None
        if a.reads == b.reads and same_enclosure(left, right, inputs=((a.bag,), (b.bag,))):
            if not _same_visits(a, b, row_bound):
                return None
            return "sequence" if left.logical_result_ordered() else "bag"

        # A rewrite can also change the consumers, e.g. push predicates
        # across a self-join of the shared result. The ordered input proof
        # above discharges the schedule premise for this one unchanged
        # site. The algebra must match every use under that single choice.
        site = _single_reduction(left, a)
        if site is None or site != _single_reduction(right, b) or not _same_visits(a, b, row_bound, site):
            return None
        match = joint_reduction_observation(before, after, row_bound)
        if match is not None and len(match[1]) == 1:
            return match[0]
        return None
    except (AnalysisError, SnapshotError, RecursionError):
        return None
