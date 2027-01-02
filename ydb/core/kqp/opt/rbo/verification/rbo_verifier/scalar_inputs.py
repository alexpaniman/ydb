"""Recognize complete scalar inputs from validated logical or routed plans.

These checks describe the lookup, its cardinality guard and the consumers
that block on it. They never turn a potential failure into a query error.
That requires a separate demand check on the evaluated rows.
"""

from dataclasses import replace

from .analysis import ValidatedPlan, analyze_validated
from .ir import (
    Aggregate, EmptySource, Expr, Filter, Join, Limit, PlanNode, Project, Scan, SnapshotError, Sort, UnionAll,
    _plan_descendants, snapshot_expressions, stage_task_counts,
)
from .logical_congruence import input_cardinality_bound, proven_observation
from .types import INTEGER_TYPES, is_exact_group_type


def guarded_columns(plan):
    """Keep every checked column, even several on the same projection."""
    return [(n, c) for n in plan.nodes if isinstance(n, Project)
            for c in n.columns if c.require_at_most_one is not None]


def input_subtree(snapshot, nodes, root, output):
    """Keep the original catalog and occurrences. The caller must validate the new root and outputs."""
    keep = _plan_descendants(nodes, root)
    return replace(snapshot, plan=replace(snapshot.plan, nodes=tuple(n for n in snapshot.plan.nodes if n.id in keep),
                                          root=root, output=tuple(output)))


def counted_scalar(nodes, checked, value, schemas, *, allow_group_keys=False, carrier="min"):
    """Recognize a scalar carrier and a count of every input row, even NULL.

    Most callers match the optimizer's MIN. MAX is interchangeable only
    with a separate proof that at most one row can reach this group.
    """
    group = nodes[checked.input]
    if (not isinstance(group, Aggregate) or (group.keys and not allow_group_keys) or group.distinct_all or group.phase != "undefined"
            or len(group.aggregates) != 2 or any(t.unwrap or t.distinct or t.state for t in group.aggregates)):
        return None
    traits = {t.output: t for t in group.aggregates}
    count, sole = traits.get(value.require_at_most_one), traits.get(value.expression.column)
    if (count is None or count.function != "count" or count.output_type != "Uint64" or count.output_nullable
            or schemas[group.input][count.input].nullable
            or sole is None or carrier not in ("min", "max") or sole.function != carrier
            or (not group.keys and not sole.output_nullable)
            or not is_exact_group_type(sole.output_type)):
        return None
    return group, sole


def singleton_extrema(validated, row_bound, checked):
    """Use MIN for an exclusive global MAX on the count-safe domain.

    The caller must retain each specified producer exclusion or match its
    complete failure domain separately. The projection keeps its guard.
    """
    snapshot = validated.snapshot
    plan = snapshot.plan
    if snapshot.stage_graph is not None or plan.subplans:
        return validated
    nodes = plan.node_map()
    changes = {}
    parents = None
    for project, column in guarded_columns(plan):
        if project.id not in checked:
            continue
        counted = counted_scalar(nodes, project, column, validated.schemas, carrier="max")
        if counted is None:
            continue
        group, value = counted
        # Successful counts exclude multiple rows, including NULL payloads.
        # This implies at most one input only when COUNT cannot wrap.
        maximum = input_cardinality_bound(snapshot, group.input, row_bound, validated.schemas)
        if maximum is None or maximum >= 1 << 64:
            continue
        if parents is None:
            parents = analyze_validated(validated).parents
        if parents[group.id] != {project.id}:
            continue
        traits = tuple(replace(t, function="min") if t == value else t for t in group.aggregates)
        changes[group.id] = replace(group, aggregates=traits)
    if not changes:
        return validated
    updated = replace(plan, nodes=tuple(changes.get(n.id, n) for n in plan.nodes))
    return ValidatedPlan(replace(snapshot, plan=updated))


def closed_lookup(snapshot, nodes, root, column=None, *, allow_branches=False):
    """Extract a deterministic, total lookup. Omit the column for a row-count comparison."""
    ids = _plan_descendants(nodes, root)
    if any(ids.intersection(s.consumers) for s in snapshot.plan.subplans):
        return None
    for key in ids:
        node = nodes[key]
        if isinstance(node, Project):
            if node.logical_window or any(c.require_total or c.error_on_null or c.require_at_most_one is not None
                                          for c in node.columns):
                return None
        elif isinstance(node, Aggregate):
            if not (node.distinct_all or node.keys and not node.aggregates):
                return None
        elif isinstance(node, Scan):
            if not node.can_summarize_as_bag:
                return None
        elif allow_branches and isinstance(node, Join):
            if node.kind not in {"inner", "cross"}:
                return None
        elif allow_branches and isinstance(node, UnionAll):
            continue
        elif not isinstance(node, (EmptySource, Filter)):
            return None
    output = () if column is None else (column,)
    fragment = input_subtree(replace(snapshot, plan=replace(snapshot.plan, subplans=())), nodes, root, output)
    for expr in snapshot_expressions(fragment):
        if expr.kind in {"add", "sub", "mul"} and expr.result_type in INTEGER_TYPES:
            continue
        if expr.kind not in {"column", "literal", "null", "bound", "parameter", "if", "if_present", "exists",
                             "and", "or", "not", "eq", "lt", "lte", "gt", "gte", "in"}:
            return None
    return fragment


def deduplicates(node: PlanNode) -> bool:
    """A validated key-only group emits each present key exactly once.

    DistinctAll traits only rename keys. A keyless aggregate can create
    a row on empty input, and a reduction can change when a row is deleted.
    """
    return (isinstance(node, Aggregate) and node.phase == "undefined" and bool(node.keys)
            and (node.distinct_all or not node.aggregates))


def lookup_survives_probe(lookup, probe, conditions, schemas, row_bound):
    """Prove that a nonempty scalar input implies an eligible row of the probe scan."""
    nodes = lookup.plan.node_map()
    base = nodes[lookup.plan.root]
    # A nonempty grouping key needs at least one contributor.
    while isinstance(base, (Project, Filter)) or deduplicates(base):
        base = nodes[base.input]
    if (not isinstance(base, Scan) or base.table != probe.table
            or not base.can_summarize_as_bag or not probe.can_summarize_as_bag):
        return False
    predicates = ([probe.predicate] if probe.predicate is not None else []) + list(conditions)
    if not predicates:
        return True
    bindings = {c.source: c.output for c in (*base.columns, *base.predicate_columns)}
    aliases = {c.output: bindings[c.source] for c in (*probe.columns, *probe.predicate_columns) if c.source in bindings}

    def rename(expr):
        if expr.kind == "column":
            return replace(expr, column=aliases[expr.column])
        return replace(expr, args=tuple(rename(a) for a in expr.args))

    try:
        terms = tuple(rename(p) for p in predicates)
    except KeyError:
        return False
    if base.predicate is not None:
        terms += (base.predicate,)
    narrowed = replace(base, predicate=terms[0] if len(terms) == 1 else Expr("and", terms))
    restricted = replace(lookup, plan=replace(lookup.plan, nodes=tuple(
        narrowed if n.id == base.id else n for n in lookup.plan.nodes)))
    if closed_lookup(restricted, restricted.plan.node_map(), restricted.plan.root, restricted.plan.output[0]) is None:
        return False
    try:
        restricted_schemas = ValidatedPlan(restricted).schemas
    except SnapshotError:
        return False
    # The same lookup bag survives the probe predicate, so one of those
    # actual base rows must demand the scalar if the lookup has many rows.
    return proven_observation(lookup, restricted, before_evaluation=True, row_bound=row_bound,
                              schemas=(schemas, restricted_schemas), preserve_scan_order=False) == "bag"


def bounded_page(limit: Limit, top: Expr | None = None) -> bool:
    """A positive Uint64 interval with at least one position below the sort cap."""
    skip, count = limit.offset, limit.count
    return (skip is not None and all(x.kind == "literal" and x.result_type == "Uint64"
                                     and type(x.value) is int for x in (skip, count))
            and 0 <= skip.value < skip.value + count.value < 2**64
            and (top is None or (top.kind == "literal" and top.result_type == "Uint64"
                                 and type(top.value) is int and top.value > skip.value)))


def has_only_blocking_limits(snapshot, *, page_offset=None):
    """Check that each slice requires reading its underlying input to completion."""
    # A positive TopSort reads its input to completion. A streaming Take, or
    # a zero Take even after a sort, can avoid opening an input altogether.
    nodes = snapshot.plan.node_map()
    single = nodes.keys()
    if snapshot.stage_graph is not None:
        tasks = stage_task_counts(snapshot)
        single = {n for s in snapshot.stage_graph.stages if tasks[s.id] == 1 for n in s.nodes}
    for node in snapshot.plan.nodes:
        if isinstance(node, Limit):
            source = nodes[node.input]
            chain = [node.id]
            while isinstance(source, Project):
                chain.append(source.id)
                source = nodes[source.input]
            # A positive client Take over a positive single-stream Take
            # still requests the first row from the underlying blocking sort.
            serial_limit = isinstance(source, Limit) and source.id in single and all(n in single for n in chain)
            if not (isinstance(source, Sort) or serial_limit):
                return False
            # The caller must identify the exact Skip/Take and account
            # for values which may never be read on skipped rows.
            if node.offset is not None:
                if node.id != page_offset or not isinstance(source, Sort) or not bounded_page(node, source.limit):
                    return False
            count = node.count
        elif isinstance(node, Sort) and node.limit is not None:
            count = node.limit
        else:
            continue
        if count.kind != "literal" or type(count.value) is not int or count.value <= 0:
            return False
    return True
