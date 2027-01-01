"""Two independent obligations for a correlated scalar and its grouped lookup.

For each probe, the lookup's value on success is NULL (no match) or
MIN of its sole row. Compare complete bags with this substitution. Separately
compare the bags of counts *before* any consumer filter. Equality of those
bags implies agreement on whether any count exceeds one. A producer may
also check unprobed groups. A timing-independent proof therefore needs a
domain inclusion proof on each checked side.
"""

from dataclasses import dataclass, replace

from .analysis import ValidatedPlan
from .dependent_domain import _domain_keys, proves_domain_elimination
from .ir import (
    Aggregate, AggregateTrait, Expr, Filter, Join, JoinKey, Limit, OuterBind, Project, ScalarSubplan, Scan, Sort,
    SnapshotError, _closed_probe_input, _conjuncts, _plan_descendants, _total_probe_expression, plan_node_inputs,
)
from .lateral_expansion import expand_lateral_joins, parameter_invocations
from .logical_congruence import input_cardinality_bound, proven_observation
from .logical_scalar import (
    GuardReduction, ReturnedPage, _plain_projection, blocking_filter,
    comparison_input, filtered_lookup, preserves_filter_demand, read_conditions, result_source, returned_page,
    unordered_inputs,
)
from .outcomes import GuardKind, ScalarGuard, Side
from .scalar_decision import ReadConditions, ScalarDecision
from .scalar_inputs import counted_scalar, guarded_columns, has_only_blocking_limits, input_subtree
from .subquery_rules import bag_consumer, copy_column, copy_origins, counted_minimum, fresh_names, subquery_form
from .types import is_exact_group_type


_TRUE = Expr("literal", result_type="Bool", nullable=False, value=True)


@dataclass(frozen=True)
class GroupedProbe:
    join: Join
    consumer: str
    count: str
    conditions: ReadConditions = ()


def _attachment(validated, checked, column):
    """Find the count at the probe before asking whether the value is read."""
    plan = validated.snapshot.plan
    count = column.require_at_most_one
    if plan.subplans or checked.logical_window or copy_column(count, count) not in checked.columns:
        return None
    parents = [n for n in plan.nodes if checked.id in plan_node_inputs(n)]
    if len(parents) != 1:
        return None
    join, = parents
    if (not isinstance(join, Join) or join.kind != "left" or join.right != checked.id
            or not join.keys or join.predicate != _TRUE):
        return None
    return join


def grouped_probe(validated, checked, column):
    """Recognize one use, at a comparison or directly in the returned row."""
    join = _attachment(validated, checked, column)
    if join is None:
        return None
    plan = validated.snapshot.plan
    nodes = plan.node_map()
    count = column.require_at_most_one
    current, visible, consumer = result_source(nodes, plan)
    test = current if isinstance(current, Filter) else None
    source, predicate = comparison_input(nodes, test) if test else (current, None)
    if source.id != join.id:
        return None
    if test is None:
        return GroupedProbe(join, consumer or join.id, count) if column.output in visible else None
    field = validated.schemas[checked.id][column.output]
    conditions = read_conditions(predicate, field, validated.schemas[join.left])
    if conditions is None:
        return None
    return GroupedProbe(join, test.id, count, conditions)


def _present_columns(predicate: Expr):
    """Direct operands that must be present for a filter to accept a row."""
    for term in _conjuncts(predicate):
        if term.kind == "not" and term.args[0].kind == "not":
            term = term.args[0].args[0]
        if term.kind in {"exists", "eq", "lt", "lte", "gt", "gte"} and not term.null_safe:
            yield from (arg.column for arg in term.args if arg.kind == "column")


def _scan_keys(join, lookup, nodes, schemas):
    """Every contributor is itself a probe when the probe scans the full table."""
    root, aliases = copy_origins(nodes[join.left], nodes, schemas)
    probe = nodes[root]
    if (not isinstance(probe, Scan) or probe.table != lookup.table
            or probe.predicate is not None or probe.pushed_limit is not None):
        return None
    fields = {c.output: c.source for c in probe.columns}
    return ({c.output: c.source for c in lookup.columns},
            {name: fields[source] for name, source in aliases.items()})


def _all_groups_probed(validated, site: GroupedProbe):
    """Trace each produced key to a probe that must consume its count.

    A nonempty group has a contributing row. Its parameter tuple comes
    from one probe occurrence, so all matched keys and presence facts
    must refer to that same occurrence.
    """
    join = site.join
    nodes, schemas = validated.snapshot.plan.node_map(), validated.schemas
    if not _closed_probe_input(join.left, nodes, {}):
        return False
    path = []
    node = nodes[join.right]
    while isinstance(node, (Project, Filter, Aggregate)):
        path.append(node)
        node = nodes[node.input]
    if isinstance(node, Scan):
        matched = _scan_keys(join, node, nodes, schemas)
    elif isinstance(node, Join) and node.kind == "cross":
        matched = _domain_keys(join, node, nodes, schemas)
    else:
        return False
    if matched is None:
        return False
    origins, probe = matched
    present = set()
    for step in reversed(path):
        if isinstance(step, Project):
            origins = {c.output: origins[c.expression.column] for c in step.columns
                       if c.expression.kind == "column" and c.expression.column in origins}
        elif isinstance(step, Aggregate):
            origins = {k: origins[k] for k in step.keys if k in origins}
        else:
            present.update(origins[k] for k in _present_columns(step.predicate) if k in origins)
    for key in join.keys:
        field = schemas[join.left][key.left]
        origin = probe[key.left]
        if origins.get(key.right) != origin:
            return False
        if not key.matches_copy(field, present=origin in present):
            return False
    # Domain membership can establish presence on this very probe.
    # Other conjuncts require the guarded row proof.
    conditions = site.conditions.gates if isinstance(site.conditions, ScalarDecision) else site.conditions
    if conditions is None:
        return False
    for term in conditions:
        if term.kind != "exists" or term.args[0].kind != "column":
            return False
        name = term.args[0].column
        if schemas[join.left][name].nullable and probe[name] not in present:
            return False
    return True


@dataclass(frozen=True)
class _Obligations:
    values: ValidatedPlan
    counts: ValidatedPlan
    producer_join: Join | None = None

    def failure_counts(self):
        """Each view has a count above one exactly when this side fails."""
        yield self.counts
        if self.producer_join is None:
            return
        # Eager checks visit each produced group once. Matching a group
        # repeatedly or adding NULL padding preserves the disjunction of
        # failures if every group is represented at least once. An input
        # before a pushed filter can supply this coverage even when the
        # actual consumer skips some groups. Keep the values unchanged.
        snapshot = self.values.snapshot
        count, = self.counts.snapshot.plan.output
        source = input_subtree(snapshot, snapshot.plan.node_map(), self.producer_join.id, (count,))
        matched = ValidatedPlan(source)
        for view in (matched, _counts_before_filter(matched)):
            if view is not None:
                root = view.snapshot.plan.root
                join = view.snapshot.plan.node_map()[root]
                if _all_groups_probed(view, GroupedProbe(join, root, count)):
                    yield view


def _counts_before_filter(counts):
    """Include discarded probes without changing the producing groups."""
    snapshot = counts.snapshot
    nodes = snapshot.plan.node_map()
    join = nodes[snapshot.plan.root]
    if not isinstance(join, Join) or not isinstance(source := nodes[join.left], Filter):
        return None
    nodes[join.id] = replace(join, left=source.input)
    keep = _plan_descendants(nodes, join.id)
    return ValidatedPlan(subquery_form(snapshot, nodes, keep, ()))


def _obligations(form, join, group, count, bound, *, producer=False):
    """Admit only repeatable, total bag operators apart from this one check."""
    snapshot = form.snapshot
    for node in snapshot.plan.nodes:
        if isinstance(node, Scan):
            if node.pushed_limit is not None or (node.predicate and not _total_probe_expression(node.predicate)):
                return None
        elif isinstance(node, Aggregate):
            if (not node.keys or node.phase != "undefined" or node.distinct_all
                    or (node != group and node.aggregates)):
                return None
        elif not isinstance(node, (Filter, Project, Join)) or not bag_consumer(node):
            return None
    maximum = input_cardinality_bound(snapshot, group.input, bound, form.schemas, group_columns=group.keys)
    if maximum is None or maximum >= 2**64:
        return None
    root = group.id if producer else join.id
    counts = input_subtree(snapshot, snapshot.plan.node_map(), root, (count,))
    return _Obligations(form, ValidatedPlan(counts), join if producer else None)


def _implied_gate(validated, nodes, sub, consumer):
    """May we skip the scalar on rows rejected by an earlier conjunct?

    Only if a single body row already implies the gate. In particular a
    strict equality makes both arguments non-NULL and allows substituting
    either one in a comparison. An empty invocation cannot fail.
    """
    if (not isinstance(consumer, Filter) or consumer.predicate.kind != "and"
            or len(consumer.predicate.args) != 2):
        return False
    gate = consumer.predicate.args[0]
    body = nodes[sub.root]
    while _plain_projection(body):
        body = nodes[body.input]
    if not isinstance(body, Filter) or not isinstance(bind := nodes[body.input], OuterBind):
        return False
    parameter = Expr("column", column=bind.dependency)
    local = Expr("column", column=bind.local_column)
    tests = _conjuncts(body.predicate)
    for equality in tests:
        if equality.kind != "eq" or equality.null_safe or local not in equality.args:
            continue
        key = equality.args[1] if equality.args[0] == local else equality.args[0]
        if key.kind != "column" or validated.schemas[bind.id][key.column].type != bind.type:
            continue
        present = Expr("exists", (parameter,))
        if gate in (present, Expr("not", (Expr("not", (present,)),))):
            return True
        if (gate.kind not in {"eq", "lt", "lte", "gt", "gte"} or gate.args[0] != parameter
                or gate.args[1].kind != "literal"):
            continue
        for test in tests:
            if test.kind != gate.kind:
                continue
            arg = test.args[0]
            coalesced = (arg.kind == "if_present" and arg.result_type == bind.type
                         and arg.args[:2] == (key, Expr("bound", depth=0)))
            if (arg == key or coalesced) and replace(test, args=(parameter, test.args[1])) == gate:
                return True
    return False


def _correlated(validated, sub, bound, other):
    """Scalar subplans check exactly the invocations at the consumer input."""
    if (not isinstance(sub, ScalarSubplan) or len(sub.consumers) != 1 or not sub.dependencies
            or not is_exact_group_type(sub.output.type)):
        return None
    snapshot = validated.snapshot
    nodes, fresh = snapshot.plan.node_map(), fresh_names(validated)
    consumer = nodes[sub.consumers[0]]
    current = nodes[snapshot.plan.root]
    while current != consumer and _plain_projection(current):
        current = nodes[current.input]
    if (current != consumer or not isinstance(consumer, (Filter, Project)) or not bag_consumer(consumer)
            or any(not is_exact_group_type(validated.schemas[consumer.input][k].type) for k in sub.dependencies)):
        return None
    # Keep a conjunction intact when comparing against the inline
    # form. Try moving its leading filter only to match a later plan
    # that has already separated the tests. The other plan selects a
    # normal form, but cannot justify moving the filter.
    peer = other.snapshot.plan
    test, _, _ = result_source(peer.node_map(), peer)
    # Check the original field names before parameter_invocations
    # replaces the OuterBind dependencies in nodes.
    move_gate = (isinstance(test, Filter) and test.predicate.kind != "and"
                 and _implied_gate(validated, nodes, sub, consumer))
    invocation = parameter_invocations(validated, sub, consumer, nodes, fresh)
    if invocation is None:
        return None
    params, domain, apply, match = invocation
    if move_gate:
        gate, remaining = consumer.predicate.args
        restricted = Filter(fresh("eligible"), consumer.input, gate)
        nodes[restricted.id] = restricted
        params = replace(params, input=restricted.id)
        consumer = replace(consumer, input=restricted.id, predicate=remaining)
    minimum = AggregateTrait(sub.output.column, "min", sub.binding, sub.output.type, sub.output.nullable, False, False)
    marked, group, count = counted_minimum(fresh, apply.id, domain.keys, minimum)
    join = Join(fresh("attach"), consumer.input, group.id, "left", match, _TRUE)
    steps = (params, domain, apply, marked, group, join, replace(consumer, input=join.id))
    nodes.update((n.id, n) for n in steps)
    candidate = subquery_form(snapshot, nodes, _plan_descendants(nodes, snapshot.plan.root), ())
    form = expand_lateral_joins(ValidatedPlan(candidate))
    return _obligations(form, join, group, count, bound)


def _lookup(validated, checked, column, bound, timing, raw_guard):
    nodes = validated.snapshot.plan.node_map()
    counted = counted_scalar(nodes, checked, column, validated.schemas, allow_group_keys=True)
    if not counted or not counted[0].keys:
        return None
    if timing == "consumer" and raw_guard == checked.id:
        # Every producer count above one is excluded, even on a matched
        # row. No read is needed to justify the remaining successful rows.
        join = _attachment(validated, checked, column)
        if join is None:
            return None
    else:
        site = grouped_probe(validated, checked, column)
        if site is None:
            return None
        join = site.join
    columns = tuple(replace(c, require_at_most_one=None) for c in checked.columns)
    nodes[checked.id] = replace(checked, columns=columns)
    cleared = subquery_form(validated.snapshot, nodes, nodes.keys(), ())
    form = expand_lateral_joins(ValidatedPlan(cleared))
    if timing == "independent":
        # The consumer hypothesis reads every match before any test
        # of the scalar. Only here can we drop the read conditions.
        if not _all_groups_probed(form, replace(site, conditions=())):
            return None
    if timing is None:
        if not _all_groups_probed(form, site):
            return None
        # A nullable probe may use ordinary equality only when every
        # produced key matches itself. Use the invocation's NULL-safe key
        # in that case, for both the successful bag and the attached counts.
        keys = tuple(JoinKey(k.left, k.right, equal_nulls=True) if form.schemas[join.left][k.left].nullable else k
                     for k in join.keys)
        if keys != join.keys:
            join = replace(join, keys=keys)
            plan = form.snapshot.plan
            updated = replace(plan, nodes=tuple(join if n.id == join.id else n for n in plan.nodes))
            form = ValidatedPlan(replace(form.snapshot, plan=updated))
    return _obligations(form, join, counted[0], column.require_at_most_one, bound, producer=timing == "producer")


def _split(validated, other, bound, timing, *, raw_guard=None):
    validated = unordered_inputs(validated)
    plan = validated.snapshot.plan
    guards = guarded_columns(plan)
    if len(plan.subplans) == 1 and not guards:
        return _correlated(validated, plan.subplans[0], bound, other)
    if len(guards) == 1 and not plan.subplans:
        return _lookup(validated, *guards[0], bound, timing, raw_guard)
    return None


def _same_bag(left, right, bound):
    result = proven_observation(left.snapshot, right.snapshot, before_evaluation=True, row_bound=bound,
                                schemas=(left.schemas, right.schemas), preserve_scan_order=False)
    if result == "bag":
        return True
    return proves_domain_elimination(left, right, bound) or proves_domain_elimination(right, left, bound)


def keyed_scalar_equivalent(left, right, bound, originals, *, timing=None, prefix=None):
    """A timing hypothesis belongs exclusively to the conditional diagnostic."""
    if not any(guarded_columns(s.plan) for s in originals):
        return False
    if timing not in (None, "producer", "consumer", "independent") or any(s.semantic_mode or s.stage_graph for s in originals):
        return False
    # The compared input bags may already have lost the terminal sort
    # and slice. Check demand at the original filter on each side.
    needs_complete_prefix = False
    for side in originals:
        if timing is not None:
            if not has_only_blocking_limits(side):
                return False
        elif any(isinstance(n, Limit) or (isinstance(n, Sort) and n.limit is not None) for n in side.plan.nodes):
            test = blocking_filter(side)
            if test is None or any(sub.consumers != (test.id,) for sub in side.plan.subplans):
                if not prefix or not has_only_blocking_limits(side):
                    return False
                needs_complete_prefix = True
    try:
        a = _split(left, right, bound, timing)
        if a is None:
            return False
        b = _split(right, left, bound, timing)
        if b is None:
            return False
        if needs_complete_prefix:
            # Each attached count contributes at most one returned row.
            # Check both bags before the test of the scalar value. Their
            # sizes cannot depend on the result of a failing lookup.
            for counts in (a.counts, b.counts):
                maximum = input_cardinality_bound(counts.snapshot, counts.snapshot.plan.root, bound, counts.schemas)
                if maximum is None or maximum > prefix:
                    return False
        return (_same_bag(a.values, b.values, bound)
                and any(_same_bag(x, y, bound) for x in a.failure_counts() for y in b.failure_counts()))
    except SnapshotError:
        return False


def guarded_keyed_scalar(left, right, bound, originals, exclusions):
    """Prove only the semantic obligation on inputs admitted by the evaluator.

    A raw exclusion rules out every failing group. A matched exclusion
    or page exclusion turns a mandatory read of a failure into an error
    and rules out producer failures with no such read. In all three
    cases, on admitted inputs, an error is equivalent to a count above
    one at some probe. The solver must still check the exclusions.
    """
    sites = {g.side: g for branch in exclusions if (g := branch.scalar_guard) and g.node is not None}
    if len(sites) != len(exclusions):
        return False
    return _guarded_bags(left, right, bound, originals, sites)


def filter_after_attachment(validated: ValidatedPlan) -> ValidatedPlan:
    """Expose the count on each probe for bag comparison and support bounds.

    A missing match still fails the strict filter. On matches the same
    predicate tests the same payload. Demand is checked separately on
    the original plan, including groups rejected by this filter.
    """
    snapshot = validated.snapshot
    guards = guarded_columns(snapshot.plan)
    if len(guards) != 1:
        return validated
    (checked, column), = guards
    lookup = filtered_lookup(snapshot, checked, column.output, validated.schemas)
    if lookup is None:
        return validated
    join = lookup.match
    match = lookup.filter_id or fresh_names(validated)("match")
    nodes = snapshot.plan.node_map()
    nodes[match] = replace(join, id=match, kind="left")
    nodes[join.id] = Filter(join.id, match, lookup.predicate)
    try:
        return ValidatedPlan(replace(snapshot, plan=replace(snapshot.plan, nodes=tuple(nodes.values()))))
    except SnapshotError:
        return validated


def _guarded_bags(left, right, bound, originals, sites: dict[Side, ScalarGuard]):
    """Compare outputs and attached counts at the original bound, subject to the named exclusions."""
    if not sites or any(s.semantic_mode or s.stage_graph for s in originals):
        return False
    # On a page, the evaluator excludes every producer failure unless
    # the returned rows must read a failing match. Only a separate
    # matched-filter exclusion needs a proof of pre-sort filter demand.
    if (any(g.kind is GuardKind.UNPROBED for g in sites.values())
            and not all(preserves_filter_demand(s) for s in originals)):
        return False
    try:
        # A streaming Take can stop before a guard. Keep the evaluator's
        # exact exclusion on the original page. On the admitted domain,
        # compare the full bags only as a sufficient proof for both pages.
        from .terminal_order import unordered_page
        if a_page := unordered_page(left):
            b_page = unordered_page(right)
            if b_page is None or a_page.interval != b_page.interval:
                return False
            left, right = a_page.bag, b_page.bag
        obligations = []
        left, right = map(filter_after_attachment, (left, right))
        for side, validated, other in (("before", left, right), ("after", right, left)):
            plan = validated.snapshot.plan
            guards = [n.id for n, _ in guarded_columns(plan)]
            site = sites.get(side)
            if guards != ([site.node] if site else []):
                return False
            # Compare attached counts, as justified by the exclusions above.
            raw_guard = site.node if site and site.logical_producer else None
            split = _split(validated, other, bound, "consumer", raw_guard=raw_guard)
            if split is None:
                return False
            obligations.append(split)
        a, b = obligations
        if not _same_bag(a.values, b.values, bound):
            return False
        if _same_bag(a.counts, b.counts, bound):
            return True

        # Only widen the probes, keeping the producer unchanged. On the
        # admitted domain either no producer count fails, or a retained
        # probe already forces an error. In the latter case the failing
        # match is still present in the superset. Thus widening preserves
        # the existence of a failure for both raw and matched guards.
        for side, checked, other in (("after", b, a), ("before", a, b)):
            if side in sites:
                wider = _counts_before_filter(checked.counts)
                if wider is not None and _same_bag(wider, other.counts, bound):
                    return True
        return False
    except SnapshotError:
        return False


def _shared_domain_width(snapshot, nodes, group):
    """Two rows of one group can share a single distinct parameter tuple."""
    from .global_scalar import row_support

    fixed = set(group.keys)
    node = nodes[group.input]
    while isinstance(node, (Project, Filter)):
        if isinstance(node, Project):
            fixed = {c.expression.column for c in node.columns
                     if c.output in fixed and c.expression.kind == "column"}
        node = nodes[node.input]
    if not isinstance(node, Join) or node.kind != "cross":
        return None
    domain = nodes[node.left]
    if (not isinstance(domain, Aggregate) or domain.phase != "undefined" or not domain.keys
            or domain.aggregates or domain.distinct_all or not fixed.issuperset(domain.keys)):
        return None
    # One representative keeps the entire left tuple. Keep both
    # derivations on the right, even when their values coincide.
    left = row_support(snapshot, domain.input)
    right = row_support(snapshot, node.right)
    if left is None or right is None:
        return None
    return max((left + right + right).values(), default=1)


def unprobed_key_bound(validated: ValidatedPlan) -> tuple[str, int] | None:
    """Return the guard site and the row support for two occurrences of one key.

    Keep the inputs of two occurrences in that group. Positive bag operators
    lose rows under deletion, so the probe can only shrink. Every surviving
    group retains its key and its count cannot increase, with Uint64 headroom
    checked separately at the full bound. Hence no new failing match can
    appear. Probe-only conditions keep their truth values on every
    remaining row. A match on MIN, the count or a computed output
    lacks this property.
    This also sizes diagnostics. A proof additionally needs _guarded_bags
    to establish totality, demand and equality at the original bound.
    """
    from .global_scalar import unprobed_bound
    validated = filter_after_attachment(validated)
    snapshot = validated.snapshot
    guards = guarded_columns(snapshot.plan)
    if len(guards) != 1:
        return None
    (checked, column), = guards
    join = _attachment(validated, checked, column)
    nodes = snapshot.plan.node_map()
    counted = counted_scalar(nodes, checked, column, validated.schemas, allow_group_keys=True)
    if join is None or not counted or not counted[0].keys:
        return None
    group, _ = counted
    keys = {c.output for c in checked.columns
            if c.expression.kind == "column" and c.expression.column in group.keys}
    if any(key.right not in keys for key in join.keys):
        return None
    width = unprobed_bound(snapshot, group.input, snapshot, join.left)
    if width is None:
        return None
    if width > 2:
        shared = _shared_domain_width(snapshot, nodes, group)
        if shared is not None:
            width = min(width, shared)
    return checked.id, width


def page_support(validated: ValidatedPlan, page: ReturnedPage, width: int) -> int | None:
    """Keep two lookup derivations and the entire prefix through the page.

    Start from a guard recognized by unprobed_key_bound. The complete
    group key makes the left join emit one row per probe.
    Deleting lookup rows can change its payload or remove its match, but
    never its position among the surviving probes or create a failure.
    Retain one derivation of each probe in the chosen prefix, including
    skipped rows. The same tie order still witnesses an unread failure.
    """
    from .global_scalar import row_support

    snapshot = validated.snapshot
    (checked, column), = guarded_columns(snapshot.plan)
    nodes = snapshot.plan.node_map()
    join = nodes.get(page.join)
    if (not isinstance(join, Join) or join.right != checked.id or column.output not in page.visible
            or copy_column(column.require_at_most_one, column.require_at_most_one) not in checked.columns):
        return None
    probe = validated.schemas[join.left]
    if not page.probe_order(probe):
        return None
    group = nodes[checked.input]
    copies = {c.output: c.expression.column for c in checked.columns if c.expression.kind == "column"}
    if {copies.get(k.right) for k in join.keys} != set(group.keys):
        return None
    for key in join.keys:
        dtype = probe[key.left].type
        if dtype != validated.schemas[checked.id][key.right].type or not is_exact_group_type(dtype):
            return None
    probes = row_support(snapshot, join.left)
    lookup = row_support(snapshot, group.input)
    if probes is None or lookup is None or not probes.keys() & lookup.keys():
        # Reserve the larger search for sources shared with the probe.
        # A separate probe table can be empty on a failing lookup.
        return None
    stop = page.skip + page.count
    slots = max(2 * lookup[name] + stop * probes[name] for name in probes)
    # Keep large LIMITs on the cheap producer check. This is a cost
    # threshold only, never a truncation of the prefix to be preserved.
    return max(width, slots) if slots <= 6 else None


def guard_reduction(left, right, bound, originals) -> GuardReduction | None:
    """Keep the rows needed to preserve each possible unused failure."""
    sites = {}
    maximum = 0
    for side, validated, original in zip(("before", "after"), (left, right), originals, strict=True):
        support = unprobed_key_bound(validated)
        if support is None:
            # _guarded_bags rejects any guard absent from sites.
            continue
        node, width = support
        kind = GuardKind.UNPROBED
        if page := returned_page(original):
            page_width = page_support(validated, page, width)
            if page_width is None:
                kind = GuardKind.PRODUCER
            else:
                width = page_width
                kind = GuardKind.UNREAD_PAGE
        sites[side] = ScalarGuard(side, node, kind)
        maximum = max(maximum, width)
    if not _guarded_bags(left, right, bound, originals, sites):
        return None
    return GuardReduction(maximum, frozenset(sites.values()))
