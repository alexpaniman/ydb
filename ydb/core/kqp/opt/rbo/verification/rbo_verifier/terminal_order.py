"""Private completeness certificate for one terminal Sort/local-Sort+Merge.

For a common visible total order K, the complete sorted language S_K(B)
determines and is determined by its bag B.  Independent complete local Sorts
followed by a producer-order-preserving Merge realize every sequence in
S_K(sum B_i): restrict a desired global sequence to each producer, choose those
local orders, and interleave them back.  This module admits only a choice-free,
error-free equijoin prefix and direct visible aliases; generic order metadata
alone is deliberately insufficient evidence for this theorem.
"""
from __future__ import annotations

from dataclasses import dataclass, replace

from .analysis import ValidatedPlan, analyze_validated, exhausting_limits
from .ir import (
    Expr, Join, Limit, Project, Projection, Scan, Snapshot, SnapshotError, Sort,
    StageEdge, StageOutput, plan_node_inputs,
)
from .output_contract import without_optional_lift
from .types import DOUBLE, INTEGER_TYPES, is_ordered_type


@dataclass(frozen=True, slots=True)
class _VisibleKey:
    output: str
    type: str
    nullable: bool
    ascending: bool
    nulls_first: bool


@dataclass(frozen=True, slots=True)
class _Terminal:
    sort: Sort
    projects: tuple[Project, ...]  # Root first.
    scans: tuple[Scan, ...]
    join: Join
    visible_order: tuple[_VisibleKey, ...]


@dataclass(frozen=True, slots=True)
class Certificate:
    """An internal paired model reduction, bound to the exact validated inputs."""

    original_before: Snapshot
    original_after: Snapshot
    before: ValidatedPlan
    after: ValidatedPlan
    visible_order: tuple[_VisibleKey, ...]


def _direct_project(node: Project) -> bool:
    return node.ordered and all(
        projection.expression.kind == "column"
        and projection.expression == Expr("column", column=projection.expression.column)
        and not projection.error_on_null
        and not projection.require_total
        and projection.require_at_most_one is None
        for projection in node.columns
    )


def _terminal(validated: ValidatedPlan) -> _Terminal | None:
    snapshot = validated.snapshot
    if snapshot.semantic_mode is not None or snapshot.plan.subplans:
        return None
    nodes = snapshot.plan.node_map()
    scans = tuple(node for node in nodes.values() if isinstance(node, Scan))
    joins = tuple(node for node in nodes.values() if isinstance(node, Join))
    sorts = tuple(node for node in nodes.values() if isinstance(node, Sort))
    if len(scans) != 2 or len(joins) != 1 or len(sorts) != 1:
        return None
    if any(not isinstance(node, (Scan, Join, Project, Sort)) for node in nodes.values()):
        return None
    if any(node.predicate is not None or node.pushed_limit is not None or node.predicate_columns
           for node in scans):
        return None
    if any(isinstance(node, Project) and not _direct_project(node) for node in nodes.values()):
        return None
    # No aggregate/Double carrier interpretation or comparison tags are erased.
    if any(column.type == DOUBLE or column.integral_avg_rank
           for schema in validated.schemas.values() for column in schema.values()):
        return None
    join = joins[0]
    if (join.kind not in {"inner", "left"} or not join.keys
            or join.predicate != Expr("literal", value=True, result_type="Bool", nullable=False)):
        return None
    if {join.left, join.right} != {node.id for node in scans}:
        return None
    sort = sorts[0]
    if sort.limit is not None or not sort.order:
        return None
    expected_phase = "undefined" if snapshot.stage_graph is None else "intermediate"
    if sort.phase != expected_phase:
        return None

    # Trace only direct ordered projections, retaining an actual visible alias
    # for every key.  A hidden key never becomes an assumed visible expression.
    aliases = {name: name for name in snapshot.plan.output}
    terminal_projects: list[Project] = []
    node = nodes[snapshot.plan.root]
    while isinstance(node, Project):
        terminal_projects.append(node)
        projected = {p.output: p.expression.column for p in node.columns}
        aliases = {output: projected[column] for output, column in aliases.items()}
        node = nodes[node.input]
    if node is not sort:
        return None
    visible_order = []
    for key in sort.order:
        # Decimal uses the existing total raw-code Sort comparator, including
        # -Inf/+Inf/NaN.  Ordinary SQL Decimal equality is not used here.
        column = validated.schemas[sort.input][key.column]
        if key.comparison is not None or not is_ordered_type(column.type):
            return None
        visible = next((output for output, source in aliases.items() if source == key.column), None)
        if visible is None:
            return None
        visible_order.append(_VisibleKey(
            visible, column.type, column.nullable, key.ascending, key.nulls_first,
        ))

    # The complete rootward chain is the only consumer of the Sort.  Reject
    # fan-out even when extra consumers eventually feed the same result root.
    expected_child = sort.id
    for parent in reversed(terminal_projects):
        actual_parents = tuple(n.id for n in nodes.values()
                               if isinstance(n, Project) and n.input == expected_child)
        if actual_parents != (parent.id,):
            return None
        expected_child = parent.id
    if expected_child != snapshot.plan.root:
        return None
    return _Terminal(sort, tuple(terminal_projects), scans, join, tuple(visible_order))


def _merge_edge(snapshot: Snapshot, terminal: _Terminal) -> StageEdge | None:
    graph = snapshot.stage_graph
    if graph is None or len(graph.stages) != 4 or len(graph.edges) != 3:
        return None
    stages = graph.stage_map()
    root = stages[graph.root_stage]
    # Only direct projections may follow the Merge, in its single consumer.
    if (not terminal.projects or root.source_storage is not None
            or root.nodes != tuple(p.id for p in reversed(terminal.projects))
            or root.inputs != (terminal.sort.id,)
            or root.outputs != (StageOutput(0, snapshot.plan.root),)):
        return None
    merged = tuple(edge for edge in graph.edges if edge.kind == "merge")
    if len(merged) != 1:
        return None
    edge = merged[0]
    if (edge.consumer != root.id or edge.consumer_input != 0 or edge.producer_output != 0
            or edge.order != terminal.sort.order):
        return None
    producer = stages[edge.producer]
    if (producer.source_storage is not None
            or producer.nodes != (terminal.join.id, terminal.sort.id)
            or producer.inputs != (terminal.join.left, terminal.join.right)
            or producer.outputs != (StageOutput(0, terminal.sort.id),)
            or terminal.sort.input != terminal.join.id):
        return None
    source_stages = {}
    for scan in terminal.scans:
        candidates = tuple(stage for stage in graph.stages if scan.id in stage.nodes)
        if len(candidates) != 1:
            return None
        stage = candidates[0]
        if (stage.nodes != (scan.id,) or stage.inputs
                or stage.outputs != (StageOutput(0, scan.id),)
                or stage.source_storage not in {"row", "column"}):
            return None
        source_stages[scan.id] = stage.id
    if len(set(source_stages.values()) | {producer.id, root.id}) != 4:
        return None
    for port, scan_id in enumerate((terminal.join.left, terminal.join.right)):
        inputs = tuple(e for e in graph.edges if e.consumer == producer.id and e.consumer_input == port)
        if len(inputs) != 1:
            return None
        incoming = inputs[0]
        if (incoming.kind != "hash_shuffle" or incoming.producer != source_stages[scan_id]
                or incoming.producer_output != 0):
            return None
        # Keep the actual keys/hash function, including an incorrect optimizer
        # choice.  The existing routed bag proof must detect that mismatch.
    return edge


def _bag_model(validated: ValidatedPlan, terminal: _Terminal, merge: StageEdge | None) -> ValidatedPlan:
    snapshot = validated.snapshot
    identity = Project(
        terminal.sort.id, terminal.sort.input,
        tuple(Projection(name, Expr("column", column=name))
              for name in validated.schemas[terminal.sort.input]),
        ordered=False,
    )
    graph = snapshot.stage_graph
    if merge is not None:
        assert graph is not None
        graph = replace(graph, edges=tuple(
            replace(edge, kind="union_all", parallel=False, order=()) if edge is merge else edge
            for edge in graph.edges
        ))
    return ValidatedPlan(replace(snapshot, stage_graph=graph, plan=replace(
        snapshot.plan,
        nodes=tuple(identity if node is terminal.sort else node for node in snapshot.plan.nodes),
    )))


def certify(before: ValidatedPlan, after: ValidatedPlan) -> Certificate | None:
    """Return an exact paired bag model, or retain the generic sequence path.

    Original admission is mandatory before this call.  The returned copied
    snapshots undergo ordinary validation too; no caller-provided certificate
    or new semantic wire flag is accepted.
    """
    if before.snapshot.stage_graph is not None or after.snapshot.stage_graph is None:
        return None
    if before.snapshot.plan.output != after.snapshot.plan.output:
        return None
    if before.output_schema != after.output_schema:
        return None
    left, right = _terminal(before), _terminal(after)
    if left is None or right is None or left.visible_order != right.visible_order:
        return None
    edge = _merge_edge(after.snapshot, right)
    if edge is None:
        return None
    try:
        left_bag = _bag_model(before, left, None)
        right_bag = _bag_model(after, right, edge)
    except SnapshotError:
        # A valid input that does not fit the replacement validator stays on
        # the existing exact semantics instead of failing or broadening scope.
        return None
    return Certificate(before.snapshot, after.snapshot, left_bag, right_bag, left.visible_order)


def through_slice(start, stop, count, skip=0):
    """Translate a requested half-open interval back through one Skip/Take."""
    return skip + min(start, count), skip + (count if stop is None else min(stop, count))


@dataclass(frozen=True, slots=True)
class UnorderedPage:
    """Proof inputs only. Never report a difference of these bags as a witness."""
    bag: ValidatedPlan
    interval: tuple[int, int]


def unordered_page(validated: ValidatedPlan, *, exhaust_at=None) -> UnorderedPage | None:
    """Expose the bag feeding a private chain of unordered result Takes.

    Every subbag of the specified size is possible. Equal complete bags
    imply equal pages for a common interval, even across duplicate copies.
    Scalar demand is separate. If the caller needs the complete input
    evaluated, require each Take to have strict headroom at that bound.
    """
    from .logical_scalar import _plain_projection

    snap = validated.snapshot
    if snap.stage_graph is not None:
        return None
    nodes = snap.plan.node_map()
    uses = {s.root for s in snap.plan.subplans}
    uses.update(key for s in snap.plan.subplans for key in s.consumers)
    suffix, updates = set(), {}
    start, stop = 0, None
    node = nodes[snap.plan.root]
    while node.id not in uses and (_plain_projection(node) or isinstance(node, Limit)):
        suffix.add(node.id)
        if isinstance(node, Limit):
            if (node.phase != "undefined" or node.ensure_at_most_one
                    or node.count.kind != "literal" or node.count.value <= 0
                    or node.offset is not None and node.offset.kind != "literal"):
                return None
            start, stop = through_slice(start, stop, node.count.value, node.offset.value if node.offset else 0)
            updates[node.id] = _identity_map(node, validated)
        node = nodes[node.input]
    if (not updates or any(suffix.intersection(plan_node_inputs(n)) for n in nodes.values() if n.id not in suffix)
            or exhaust_at is not None and not updates.keys() <= exhausting_limits(validated, exhaust_at)):
        return None
    plan = replace(snap.plan, nodes=tuple(updates.get(n.id, n) for n in snap.plan.nodes))
    # A caller may observe only the bag of an ordered prefix. Check the
    # order entering the first Take, independently of that observation.
    bag = ValidatedPlan(replace(snap, plan=plan, unordered_result=False))
    if analyze_validated(bag).logical_result_ordered():
        return None
    return UnorderedPage(bag, (start, stop))


def _identity_map(node, validated):
    return Project(node.id, node.input, tuple(
        Projection(name, Expr("column", column=name)) for name in validated.schemas[node.input]
    ), ordered=False)


@dataclass(frozen=True, slots=True)
class LogicalTerminal:
    bag: ValidatedPlan
    order: tuple[tuple[int, bool, bool], ...]
    # Half-open interval on the full sorted bag. A bare ORDER BY has
    # no upper endpoint. Existing prefix-only certificates require start=0.
    limit: int | None
    start: int = 0


def logical_terminal(validated: ValidatedPlan, *, stable_avg_union=False, allow_offset=False) -> LogicalTerminal | None:
    """Expose the bag below a full logical ORDER BY with visible, exact keys.

    A bag determines all its tie-respecting sequences and their top-K prefixes.
    When bag equality has not been proved, the caller checks both limits before
    using bag inequality as evidence of a sequence mismatch.
    All pre-sort effects remain in the model. Projections after the sort
    may copy columns and lift them to optional. No subplan may observe a
    replaced node.
    """
    parts = _terminal_parts(validated, stable_avg_union=stable_avg_union, allow_offset=allow_offset)
    return LogicalTerminal(*parts) if parts else None


def _include_order_keys(validated: ValidatedPlan) -> LogicalTerminal | None:
    """Make each sort key a private column alongside the visible result."""
    from .subquery_rules import copy_column, fresh_names

    snapshot = validated.snapshot
    if snapshot.stage_graph is not None:
        return None
    plan = snapshot.plan
    nodes = plan.node_map()
    current = nodes[plan.root]
    projects = []
    while isinstance(current, (Project, Limit)):
        if isinstance(current, Project):
            projects.append(current)
        current = nodes[current.input]
    if not isinstance(current, Sort) or not current.order:
        return None
    schema = validated.schemas[current.input]
    if any(k.comparison is not None or schema[k.column].type not in INTEGER_TYPES for k in current.order):
        return None
    fresh = fresh_names(validated)
    keys = tuple(k.column for k in current.order)
    # Allocate the output positions before walking through aliases. The
    # two sides can have different numbers of projections above the sort.
    output = (*plan.output, *(fresh("key") for _ in keys))
    updates = {}
    for node in reversed(projects):
        names = tuple(fresh("order") for _ in keys)
        updates[node.id] = replace(node, columns=(*node.columns, *map(copy_column, names, keys)))
        keys = names
    # A Sort can itself be the root. Use fresh output positions even for
    # a repeated key or one also present in the original result.
    expose = Project(fresh("observe"), plan.root, tuple(map(copy_column, output, (*plan.output, *keys))), True)
    revised = replace(plan, nodes=(*(updates.get(n.id, n) for n in plan.nodes), expose), root=expose.id, output=output)
    try:
        # Reuse all the visibility, privacy and interval checks, including
        # the prohibition on subplans observing the replaced suffix.
        return logical_terminal(ValidatedPlan(replace(snapshot, plan=revised)), allow_offset=True)
    except SnapshotError:
        return None


def matching_lookup_orders(roots: tuple[ValidatedPlan, ValidatedPlan]):
    """Keep scalar demand checks within their supported arithmetic mode."""
    if any(v.snapshot.semantic_mode is not None for v in roots):
        return None
    return matching_integer_orders(roots)


def matching_integer_orders(roots: tuple[ValidatedPlan, ValidatedPlan]):
    """A sufficient proof target with hidden sort keys, never a row observation.

    Equal bags of (output, order keys) give the same possible ordered
    pages after dropping the extra fields. Inequality need not survive
    projection. The original plans still determine every demand check.
    """
    a, b = map(_include_order_keys, roots)
    if a is None or b is None or (a.start, a.limit, a.order) != (b.start, b.limit, b.order):
        return None
    if a.limit is not None and a.start >= a.limit:
        return None
    if tuple(c.value_type for c in a.bag.output_schema) != tuple(c.value_type for c in b.bag.output_schema):
        return None
    return a, b


def common_leading_keys(sides: tuple[ValidatedPlan, ValidatedPlan]):
    """Expose the input bags and the common visible prefix of two sort orders.

    Only the key positions in this prefix may be observed. An unobserved
    suffix can reorder peers, so this is never a full LogicalTerminal.
    """
    a, b = (_terminal_parts(v, leading_only=True, allow_offset=True) for v in sides)
    if a is None or b is None:
        return None
    left_bag, left_order, left_limit, left_start = a
    right_bag, right_order, right_limit, right_start = b
    if (left_start, left_limit) != (right_start, right_limit):
        return None
    positions = []
    for left, right in zip(left_order, right_order):
        if left != right:
            break
        positions.append(left[0])
    return ((left_bag, right_bag), positions) if positions else None


def _terminal_parts(validated: ValidatedPlan, *, stable_avg_union=False, allow_offset=False, leading_only=False):
    from .ir import BINARY64_ORDER_COMPARISON, BINARY64_SEMANTIC_MODE, UnionAll

    snap = validated.snapshot
    if snap.stage_graph is not None:
        return None
    nodes = snap.plan.node_map()
    current = nodes[snap.plan.root]
    visible = list(snap.plan.output)
    replaced = []
    start = 0
    limit = None
    suffix = set()
    while isinstance(current, (Project, Limit)):
        suffix.add(current.id)
        if isinstance(current, Project):
            if current.logical_window:
                return None
            aliases = {}
            for p in current.columns:
                # Just(x) preserves x's position and equality with every peer.
                # Keep the projection in the bag model, including its type.
                value = without_optional_lift(p.expression)
                if (value.kind != "column" or p.error_on_null or p.require_total
                        or p.require_at_most_one is not None):
                    return None
                aliases[p.output] = value.column
            visible = [aliases[name] for name in visible]
            if not set(visible) <= validated.schemas[current.input].keys():
                # A column supplied by a subplan is local to its consumer.
                return None
        else:
            if current.phase != "undefined" or current.ensure_at_most_one:
                return None
            if current.count.kind != "literal" or current.count.result_type != "Uint64":
                return None
            skip = 0
            if current.offset is not None:
                if not allow_offset or current.offset.kind != "literal" or current.offset.result_type != "Uint64":
                    return None
                skip = current.offset.value
            # Walk from the output toward the sort. Translate the requested
            # interval back through each Skip/Take, clamping both endpoints.
            start, limit = through_slice(start, limit, current.count.value, skip)
            replaced.append(current)
        current = nodes[current.input]
    if not isinstance(current, Sort) or current.phase != "undefined" or not current.order:
        return None
    if current.limit is not None:
        if current.limit.kind != "literal" or current.limit.result_type != "Uint64":
            return None
        start, limit = through_slice(start, limit, current.limit.value)
    replaced.append(current)
    suffix.add(current.id)
    if any(s.root in suffix or suffix.intersection(s.consumers) for s in snap.plan.subplans):
        return None
    if any(suffix.intersection(plan_node_inputs(n)) for n in nodes.values() if n.id not in suffix):
        return None

    # A sort key and the final output often use two aliases of one input IU.
    def origin(column):
        node = nodes[current.input]
        while isinstance(node, Project) and not node.logical_window:
            projection = next(p for p in node.columns if p.output == column)
            if (projection.expression.kind != "column" or projection.error_on_null or projection.require_total
                    or projection.require_at_most_one is not None
                    or projection.expression.column not in validated.schemas[node.input]):
                break
            column = projection.expression.column
            node = nodes[node.input]
        return node.id, column

    sources = [origin(name) for name in visible]
    if leading_only and any(k.comparison not in (None, BINARY64_ORDER_COMPARISON) for k in current.order):
        # A rank comparison can carry a separate exactness obligation.
        return None
    # This opt-in requires a separate stability check on the completed
    # means. Require ties to agree on every result field.
    average_order = (stable_avg_union and snap.semantic_mode == BINARY64_SEMANTIC_MODE
                     and all(isinstance(nodes[node], UnionAll) for node, _ in sources)
                     and set(sources) == {origin(k.column) for k in current.order})
    signature = []
    for key in current.order:
        info = validated.schemas[current.input][key.column]
        name = origin(key.column)
        mean = (average_order and info.type == DOUBLE and info.integral_avg_rank
                and key.comparison == BINARY64_ORDER_COMPARISON)
        if not mean and (key.comparison is not None or info.type == DOUBLE or info.integral_avg_rank
                         or not is_ordered_type(info.type) or name not in sources):
            if leading_only and signature:
                break
            return None
        signature.append((sources.index(name), key.ascending, key.nulls_first))
    if current.limit is not None and isinstance(nodes[current.input], UnionAll):
        # Compare the full input bags under this terminal top K. A private
        # arm sorted on the same keys can supply every eligible global prefix.
        # Keep nested top K operators, whose discarded rows can still matter
        # to a different sort or filter between them and the terminal.
        from .projection_congruence import private_union_prefixes
        replaced.extend(nodes[key] for key in private_union_prefixes(snap.plan, nodes, terminal=current))
    updates = {n.id: _identity_map(n, validated) for n in replaced}
    try:
        bag = ValidatedPlan(replace(snap, plan=replace(
            snap.plan, nodes=tuple(updates.get(n.id, n) for n in snap.plan.nodes))))
    except SnapshotError:
        return None
    return bag, tuple(signature), limit, start


def complete_result(terminal, family):
    """Every candidate occurrence fits in the observed terminal slice."""
    from . import smt

    if terminal.start:
        return False
    if terminal.limit is None:
        return True
    return all(sum(row.present != smt.FALSE for row in outcome.relation.rows) <= terminal.limit
               for outcome in family.outcomes)


def complete_order_mismatch(terminals, families, scalar):
    """Compare two complete sorted languages without constructing permutations.

    Every sequence recovers its bag. On equal bags, the strict comparisons
    on visible values determine all possible sequences. Test both directions
    of each pair so a tie becoming strict is observable too. A difference
    on either side suffices, so we can use the smaller bag for this check.
    """
    from . import smt
    from .ir import SortOrder
    from .observation import bag_equal
    from .outcomes import FamilyMismatch, MismatchBranch
    from .construction import MAX_RELATION_ROW_PAIRS
    from .ordering import row_less

    bags = []
    for terminal, family in zip(terminals, families, strict=True):
        if not complete_result(terminal, family) or len(family.outcomes) != 1:
            return None
        outcome, = family.outcomes
        if outcome.enabled != smt.TRUE or outcome.error != smt.FALSE or outcome.choices or outcome.decisions:
            return None
        bags.append(outcome.relation)
    if sum(len(r.rows) for r in bags) ** 2 > MAX_RELATION_ROW_PAIRS:
        return None
    source = min(bags, key=lambda r: len(r.rows))
    rows = [r for r in source.rows if r.present != smt.FALSE]
    orders = [tuple(SortOrder(source.columns[i].name, asc, nulls) for i, asc, nulls in t.order)
              for t in terminals]

    def changes_order(a, b):
        x, y = (row_less(a, b, order) for order in orders)
        return smt.and_(a.present, b.present, smt.not_(smt.eq(x, y)))

    changed = smt.or_(*(changes_order(a, b) for a in rows for b in rows if a is not b))
    different = smt.not_(bag_equal(*bags, scalar))
    branches = (MismatchBranch("different_order", changed), MismatchBranch("different_bags", different))
    return FamilyMismatch(branches)


def observed_slices(terminals, families):
    """Return exact output bags under a common visible order, or request full evaluation.

    With no effective truncation, seeing all sorted rows is equivalent to
    seeing the bag. For binding slices, tie order may affect the surviving
    payload unless *every* output column is a sort key. In that case the
    selected bag determines the entire observed sequence, even with duplicates.
    """
    from .ir import SortOrder
    from .limit import ordered_slice_bag

    left, right = terminals
    if left.order != right.order:
        return None
    if all(complete_result(t, f) for t, f in zip(terminals, families, strict=True)):
        return families
    if {i for i, _, _ in left.order} != set(range(len(left.bag.output_schema))):
        return None

    def select(t, family):
        names = t.bag.snapshot.plan.output
        order = tuple(SortOrder(names[i], asc, nulls) for i, asc, nulls in t.order)
        return ordered_slice_bag(family, order, t.start, t.limit)

    return tuple(select(t, f) for t, f in zip(terminals, families, strict=True))


def stable_average_union_observation(before, after, row_bound):
    """Prove a complete ordered result without changing the general SMT sort model."""
    from .ir import BINARY64_SEMANTIC_MODE, UnionAll
    from .logical_congruence import proven_observation

    if any(v.snapshot.semantic_mode != BINARY64_SEMANTIC_MODE or v.snapshot.plan.subplans
           or not any(isinstance(n, UnionAll) for n in v.snapshot.plan.nodes) for v in (before, after)):
        return None
    a, b = (logical_terminal(v, stable_avg_union=True) for v in (before, after))
    if a is None or b is None or a.order != b.order or a.limit != b.limit:
        return None
    # Check every aggregate on both sides at the requested bound, without
    # a group premise or an assumption of shared visitation order.
    left, right = a.bag, b.bag
    if proven_observation(left.snapshot, right.snapshot, before_evaluation=True, row_bound=row_bound,
                          schemas=(left.schemas, right.schemas), preserve_scan_order=False) is not None:
        return "sequence"
    return None
