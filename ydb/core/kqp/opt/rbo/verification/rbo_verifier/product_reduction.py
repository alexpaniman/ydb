"""Preserve logical row visits across filter and inner join rewrites.

The leftmost scan and any repeating inputs drive both trees in the
same order. All other inputs contribute at most one row per probe.
Bag equality including *all* driving columns fixes the result of each
combination of occurrences, even with duplicates. This argument does
not apply to a physical join or shuffle.
"""

from dataclasses import dataclass, replace

from .analysis import AnalysisError, ValidatedPlan, analyze_validated
from .ir import (
    Aggregate, ExistsSubplan, Expr, Filter, InSubplan, Join, Limit, Project, Scan, SnapshotError, Sort,
    _closed_probe_input, _plan_descendants, _total_probe_expression, checked_concat_corridor, plan_node_inputs,
    snapshot_expressions,
)
from .join_traversal import VisitChange, traversal_changes
from .keys import direct_equalities, scan_unique_key
from .logical_congruence import input_cardinality_bound, joint_reduction_observation, proven_observation
from .logical_reductions import scheduled_trait
from .projection_congruence import same_enclosure
from .row_lifting import _pure_project
from .types import INTEGER_TYPES


@dataclass(frozen=True)
class _VisitOrder:
    """Scan positions in the reference nesting and the compact kernel's reversals."""
    drivers: tuple[int, ...]
    right_first: tuple[int, ...] = ()


@dataclass(frozen=True)
class _Product:
    bag: ValidatedPlan
    reads: tuple[Scan, ...]
    order: _VisitOrder

    @property
    def layout(self):
        return tuple(replace(read, id="") for read in self.reads)

    def exposing(self, columns):
        """Restore pruned fields on a private copy for the bag proof only."""
        snapshot = self.bag.snapshot
        replacements = {r.id: replace(r, columns=fields) for r, fields in zip(self.reads, columns, strict=True)}
        nodes = tuple(replacements.get(n.id, n) for n in snapshot.plan.nodes)
        output = tuple(sorted(c.output for fields in columns for c in fields))
        plan = replace(snapshot.plan, nodes=nodes, output=output)
        return ValidatedPlan(replace(snapshot, plan=plan))


def _aligned_inputs(a, b):
    """Compare every field of each occurrence, even if only one side still reads it.

    Check traversal on the original trees. Restoring a pruned key can
    change which side the evaluator looks up. The wider copies below
    establish only bag equality, never uniqueness or visit order.
    """
    if a.order != b.order or len(a.reads) != len(b.reads):
        return None
    if a.layout == b.layout:
        return a.bag, b.bag
    if a.bag.snapshot.plan.subplans or b.bag.snapshot.plan.subplans:
        return None
    columns = []
    for x, y in zip(a.layout, b.layout):
        if replace(x, columns=y.columns) != y:
            return None
        # Revalidation rejects either a reused name bound to different
        # sources or a new column colliding with another input port.
        columns.append(tuple(dict.fromkeys((*x.columns, *y.columns))))
    return a.exposing(columns), b.exposing(columns)


def _reduction_sources(validated):
    """Propose inputs in consumer port order, keeping a shared input just once."""
    snapshot, plan = validated.snapshot, validated.snapshot.plan
    if snapshot.stage_graph is not None:
        return ()
    nodes = plan.node_map()
    roots = {}
    seen = set()
    pending = [plan.root]
    while pending:
        key = pending.pop()
        if key in seen:
            continue
        seen.add(key)
        group = nodes[key]
        pending.extend(reversed(plan_node_inputs(group)))
        if (not isinstance(group, Aggregate) or group.phase != "undefined" or group.distinct_all
                or not any(scheduled_trait(t, snapshot.semantic_mode is None) for t in group.aggregates)):
            continue
        node = nodes[group.input]
        while isinstance(node, Project):
            node = nodes[node.input]
        root = node.id
        while isinstance(node, Filter):
            node = nodes[node.input]
        if isinstance(node, Join) and node.kind in {"cross", "inner"}:
            roots[root] = node.kind
    return tuple(roots.items())


def _direct_lookup(context, join, predicate, key):
    """Match the delayed cross planner's equalities, without flattening nested ANDs."""
    left, right = context.schemas[join.left], context.schemas[join.right]
    terms = predicate.args if predicate.kind == "and" else (predicate,)
    covered = set()
    for a, b in direct_equalities(terms):
        if a in right:
            a, b = b, a
        if a in left and b in right and left[a].type == right[b].type:
            covered.add(b)
    return key <= covered


def _feeds_groups(context, root, row_bound):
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
        elif any(t.function == "avg" and t.state is not None and t.state.kind == "decimal"
                 for t in node.aggregates):
            # Matching visits preserves saturated sums. Decimal division
            # separately requires a non-wrapping Uint64 contributor count.
            maximum = input_cardinality_bound(context.snapshot, node.input, row_bound, context.schemas,
                                              group_columns=node.keys)
            if maximum is None or maximum >= 1 << 64:
                return False
    return True


def _driving_reads(context, root, seed, joins):
    """Return scan positions whose occurrence order determines every live visit."""
    tables = context.snapshot.table_map()
    seed_key = scan_unique_key(seed, tables[seed.table])
    drivers = [0]
    direct_prefix = True
    for i, (join, right) in enumerate(joins, 1):
        table = tables[right.table]
        sources = {c.source for c in right.columns}
        if not any(set(k.columns) <= sources for k in table.unique_keys):
            # Neither kernel can promote this scan to a unique lookup.
            # Earlier lookups must leave at most one surviving prefix
            # per visit. Never allow the planner to swap its first pair.
            if i == 1 or not direct_prefix:
                return None
            # A unique left input could reverse traversal. Every propagated
            # prefix key contains the seed key. The first unkeyed input
            # then clears uniqueness for all subsequent joins.
            if (join.kind == "inner" and len(drivers) == 1 and seed_key
                    and seed_key <= {k.left for k in join.keys}):
                return None
            drivers.append(i)
            continue

        # A single non-null integer key makes the direct-scan and
        # propagated-key kernels agree about which side is unique.
        key = scan_unique_key(right, table)
        schema = context.schemas[right.id]
        if (len(table.unique_keys) != 1 or not key
                or any(schema[c].nullable or schema[c].type not in INTEGER_TYPES for c in key)):
            return None
        if join.kind == "inner":
            left = context.schemas[join.left]
            if not key <= {k.right for k in join.keys if left[k.left].type == schema[k.right].type}:
                return None
        elif not _direct_lookup(context, join, context.nodes[root].predicate, key):
            if i == 1:
                return None
            # A trailing factor need not be directly probeable if bag
            # equality fixes its only survivor after the last driver.
            direct_prefix = False
    return tuple(drivers)


def _membership_bodies(context, product):
    """Keep closed IN and EXISTS inputs in the proof of the filtered bag.

    A membership test can reject a visit, but cannot multiply it. Only
    the lifted predicate and element may depend on the probe. Evaluating
    a test on extra product rows must be harmless.
    """
    nodes = context.nodes
    bodies = set()
    for sub in context.snapshot.plan.subplans:
        if (not isinstance(sub, (ExistsSubplan, InSubplan)) or sub.bound_body
                or any(c not in product or not isinstance(nodes[c], Filter) for c in sub.consumers)
                or not _closed_probe_input(sub.root, nodes, context.subplans_by_consumer)):
            return None
        bodies.update(_plan_descendants(nodes, sub.root))
    if not bodies.isdisjoint(product) or any(not context.parents[k] <= bodies for k in bodies):
        return None
    return bodies


def _inner_order(joins, traversal):
    """Every occurrence of every port is a candidate, including repeated keys.

    An inner join appends the new scan to the prefix's nesting order.
    A compact left lookup prepends it instead. Both plans use the same
    kernel setting, so match the positions that switch in that setting.
    """
    switches = []
    for i, (join, _) in enumerate(joins, 1):
        if join.kind != "inner":
            return None
        if join.id in traversal:
            if traversal[join.id] is not VisitChange.RIGHT_FIRST_WHEN_COMPACT:
                return None
            switches.append(i)
    return _VisitOrder(tuple(range(len(joins) + 1)), tuple(switches))


def _product(context, root, *, inner_traversal=None):
    """Record enumeration on this tree. The caller must validate all consumers."""
    nodes, snapshot = context.nodes, context.snapshot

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
    joins = []
    while isinstance(node, Join):
        right = nodes[node.right] if kind == "cross" else unfiltered(node.right)
        if (node.kind != kind or not isinstance(right, Scan) or right.pushed_limit is not None
                or right.predicate is not None or node.left == node.right):
            return None
        joins.append((node, right))
        if kind == "cross":
            if node.keys or node.predicate != Expr("literal", result_type="Bool", nullable=False, value=True):
                return None
            node = nodes[node.left]
        else:
            node = unfiltered(node.left)
    if not isinstance(node, Scan) or node.pushed_limit is not None:
        return None
    joins.reverse()
    reads = (node, *(right for _, right in joins))
    if inner_traversal is not None:
        order = _inner_order(joins, inner_traversal)
        if order is None:
            return None
    else:
        drivers = _driving_reads(context, root, node, joins)
        if drivers is None:
            return None
        order = _VisitOrder(drivers)
    keep = _plan_descendants(nodes, root)
    if any(len(context.parents[k]) != 1 for k in keep if k != root):
        return None
    bodies = _membership_bodies(context, keep)
    if bodies is None:
        return None
    keep = keep | bodies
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
    return _Product(ValidatedPlan(bag), reads, order)


def _single_reduction(context, bag):
    """Identify the exact accumulator site whose result can be read multiple times."""
    groups = [n for n in context.nodes.values() if isinstance(n, Aggregate)]
    if len(groups) != 1:
        return None
    group, = groups
    # Keep every scan inside the proved input. In particular a use of
    # the group cannot be replaced with a fresh read of a base table.
    if any(isinstance(n, Scan) and n.id not in bag.schemas for n in context.nodes.values()):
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
    if node.id == bag.snapshot.plan.root:
        return replace(group, id="", input="", keys=keys, aggregates=traits)
    return None


def _same_visits(left, right, bound):
    return proven_observation(left.snapshot, right.snapshot, before_evaluation=True, row_bound=bound,
                              schemas=(left.schemas, right.schemas)) == "bag"


def _checked_projection(context):
    """Keep the exact evaluation sites from the checked expression to the root."""
    snapshot = context.snapshot
    corridor = checked_concat_corridor(snapshot)
    if corridor is None or not corridor.selectors:
        return None
    node = context.nodes[snapshot.plan.root]
    operators = []
    while isinstance(node, (Project, Sort, Limit)):
        if isinstance(node, Project) and (node.logical_window or any(
                c.expression.kind not in {"column", "checked_concat"} or c.error_on_null
                or c.require_total or c.require_at_most_one is not None for c in node.columns)):
            return None
        # Ignore only local node IDs. Keep all aliases, typed expressions,
        # sort keys, selector positions and ordered map flags.
        operators.append(replace(node, id="", input=""))
        node = context.nodes[node.input]
    if node.id != corridor.producer.input:
        return None
    return node, operators


def checked_product_observation(before, after, row_bound):
    """Replay the same partial result computation over identical live visits."""
    if (any(s.stage_graph is not None or s.plan.subplans or s.semantic_mode is not None
            for s in (before.snapshot, after.snapshot))
            or before.snapshot.tables != after.snapshot.tables
            or before.snapshot.unordered_result != after.snapshot.unordered_result
            or before.snapshot.plan.output != after.snapshot.plan.output
            or before.output_schema != after.output_schema):
        return None
    try:
        left, right = analyze_validated(before), analyze_validated(after)
        first, second = _checked_projection(left), _checked_projection(right)
        if first is None or second is None or first[1] != second[1]:
            return None
        x, y = first[0], second[0]
        # Require a full inner lookup tree on one side. This establishes
        # at most one surviving row per driver tuple in the bag proof.
        if (not any(isinstance(n, Join) and n.kind == "inner" for n in (x, y))
                or tuple(left.schemas[x.id].items()) != tuple(right.schemas[y.id].items())):
            return None
        a, b = _product(left, x.id), _product(right, y.id)
        if (a is None or b is None or a.layout != b.layout or a.order != b.order
                or not _same_visits(a.bag, b.bag, row_bound)):
            return None
        # Unlike a bag-only proof, the identical suffix receives each row
        # at the same visit. Every peer order and demand on a discarded
        # payload has a matching execution in either direction.
        return "sequence" if left.logical_result_ordered() else "bag"
    except (AnalysisError, SnapshotError, RecursionError):
        return None


def product_reduction_observation(before, after, row_bound):
    if (before.output_schema != after.output_schema
            or before.snapshot.tables != after.snapshot.tables
            or before.snapshot.unordered_result != after.snapshot.unordered_result):
        return None
    first, second = _reduction_sources(before), _reduction_sources(after)
    if not first or len(first) != len(second):
        return None
    sources = [(x, y, lhs == rhs == "inner") for (x, lhs), (y, rhs) in zip(first, second)
               if "inner" in (lhs, rhs)]
    if not sources:
        return None
    try:
        left, right = analyze_validated(before), analyze_validated(after)
        left_order, right_order = traversal_changes(left), traversal_changes(right)
        pairs = []
        for x, y, both_inner in sources:
            if not _feeds_groups(left, x, row_bound) or not _feeds_groups(right, y, row_bound):
                return None
            a = _product(left, x, inner_traversal=left_order if both_inner else None)
            b = _product(right, y, inner_traversal=right_order if both_inner else None)
            if a is None or b is None or (aligned := _aligned_inputs(a, b)) is None:
                return None
            pairs.append(aligned)

        # Each private product has its own typed input port. Compare
        # the entire enclosing DAG once, including how subtotals are
        # shared by later groups. Then discharge every input premise.
        inputs = tuple(zip(*pairs))
        if not all(_same_visits(x, y, row_bound) for x, y in pairs):
            return None
        if same_enclosure(left, right, inputs=inputs):
            return "sequence" if left.logical_result_ordered() else "bag"

        # A rewrite can also change the consumers, e.g. push predicates
        # across a self-join of the shared result. The ordered input proof
        # above discharges the schedule premise for this one unchanged
        # site. The algebra must match every use under that single choice.
        if len(pairs) != 1:
            return None
        (a, b), = pairs
        site = _single_reduction(left, a)
        if site is None or site != _single_reduction(right, b):
            return None
        match = joint_reduction_observation(before, after, row_bound)
        if match is not None and len(match[1]) == 1:
            return match[0]
        return None
    except (AnalysisError, SnapshotError, RecursionError):
        return None
