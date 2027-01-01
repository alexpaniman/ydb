"""Compare complete signatures of validated logical plans under checked rewrites.

A product enumerates one occurrence of each independent factor. Filters
constrain those tuples and projections name scalar expressions on them. A
group contributes one row per distinct key, or one row for global aggregation,
with traits computed from the same multiset of selected tuples. Terminal
ORDER BY and LIMIT apply to the resulting rows. Interning uses structural
equality, including the complete scalar operation and its argument bindings.
"""

from __future__ import annotations

from collections import Counter
from dataclasses import replace

from . import decimal
from .aggregate_inputs import fold_argument_deduplication
from .analysis import takes_one
from .evidence import ObservationMatch, step
from .ir import (
    Aggregate, Filter, Join, Limit, Project, ScalarSubplan, Scan, Sort, WINDOW_PARTITION_KINDS, _conjuncts, _total_probe_expression,
    plan_node_inputs,
)
from .logical_algebra import RewriteRules, input_cardinality_bound, moment_summary, picked_scalar_signature, result_signature
from .logical_premises import InitialInputs, RecordedInputs
from .logical_reductions import ScheduledReductions, scheduled_trait
from .logical_terms import OutsideAlgebra, ResultSignature
from .scan_matching import match_scan_occurrences, scan_labels_for_aliases


__all__ = [
    "equivalent", "input_cardinality_bound", "joint_reduction_observation", "matching_decimal_scan_reductions",
    "moment_summary", "proven_observation", "required_filter_columns", "signature_match", "total_empty_results",
]


def _padding_consumers(plan):
    """Columns that must be non-NULL for a particular consumer to emit a row."""
    if not any(isinstance(n, Join) and n.kind in {"left", "right", "full"} for n in plan.nodes):
        return {}
    # Evaluating a subquery can fail even on a discarded row.
    calls = {c for s in plan.subplans for c in s.consumers}
    joins = {n.id for n in plan.nodes if isinstance(n, Join)}
    consumers = {}
    for node in plan.nodes:
        if node.id in calls:
            continue
        if isinstance(node, Filter) and node.input in joins:
            required = required_filter_columns(node.predicate)
        elif isinstance(node, Join) and node.kind == "inner" and (node.left in joins or node.right in joins):
            # Matching NaNs does not make a key NULL-safe.
            required = {name for k in node.keys if not k.equal_nulls for name in (k.left, k.right)}
            required.update(required_filter_columns(node.predicate))
        else:
            continue
        if required and _total_probe_expression(node.predicate):
            consumers[node.id] = frozenset(required)
    return consumers


def required_filter_columns(predicate):
    """Direct operands of strict conjuncts must be present for TRUE."""
    # OR, NULL-safe equality and expressions like COALESCE cannot supply
    # this fact about a column nested inside them.
    return {a.column for term in _conjuncts(predicate)
            if term.kind in {"eq", "lt", "lte", "gt", "gte"} and not term.null_safe
            for a in term.args if a.kind == "column"}


def _agreement(signature: ResultSignature, strategy: str) -> ObservationMatch:
    """Describe the successful comparison without exposing local term numbers.

    Counts explain the scope of equality. Every caller first compares the
    full signatures in the same symbol table, including output position.
    """
    return ObservationMatch(signature.observation, step(
        "equal_result_signatures", strategy=strategy,
        factors=len(signature.factors), predicates=len(signature.predicates),
        output_terms=len(signature.output), scalar_errors=len(signature.scalar_errors),
        ordered=signature.order is not None, sliced=signature.limit is not None,
    ))


def _empty_on_success(snapshot):
    """Track zero rows only through operators that cannot create a row."""
    if snapshot.stage_graph is not None or snapshot.semantic_mode is not None or snapshot.has_scan_error:
        return False
    nodes = snapshot.plan.node_map()
    node = nodes[snapshot.plan.root]
    while isinstance(node, (Project, Filter, Sort, Limit)):
        if isinstance(node, Filter):
            test = node.predicate
            if test.kind == "literal" and test.value is False:
                return True
        if isinstance(node, (Limit, Sort)):
            count = node.count if isinstance(node, Limit) else node.limit
            if count is not None and count.kind == "literal" and count.value == 0:
                return True
        node = nodes[node.input]
    return False


def total_empty_results(roots, bound):
    """Prove that the only observable result on both sides is empty.

    Check the original roots. A scalar cardinality error, a checked
    conversion or an overflowing aggregate can precede a zero Take.
    """
    if not all(_empty_on_success(v.snapshot) for v in roots):
        return False
    for root in roots:
        identifiers = {}

        def intern(key):
            return identifiers.setdefault(key, len(identifiers))

        try:
            result = result_signature(root.snapshot, intern, before_evaluation=True,
                                      row_bound=bound, schemas=root.schemas)
        except OutsideAlgebra:
            return False
        if result.scalar_errors:
            return False
    return True


def _match_filtered_joins(plans, schemas, intern, row_bound, match_scalar_errors):
    """Compare complete results after discarding provably rejected padding.

    Moving a filter through a chain of outer joins can change which join
    lies immediately below it. Each reduction is valid on its own side.
    Try both together, then either alone. Never search subsets of sites.
    """
    consumers = tuple(_padding_consumers(s.plan) for s in plans)
    if not any(consumers):
        return None

    def signature(side, sites):
        try:
            rules = RewriteRules(fold_distinct=True, padding_consumers=sites, match_scalar_errors=match_scalar_errors)
            return result_signature(plans[side], intern, before_evaluation=True, row_bound=row_bound,
                                    schemas=schemas[side], rules=rules)
        except OutsideAlgebra:
            return None

    reduced = tuple(signature(i, sites) for i, sites in enumerate(consumers))
    if reduced[0] is not None and reduced[0] == reduced[1]:
        return _agreement(reduced[0], "reject_outer_join_padding")
    if all(consumers):
        for i, result in enumerate(reduced):
            if result is not None and result == signature(1 - i, None):
                return _agreement(result, "reject_outer_join_padding_before" if i == 0 else
                                  "reject_outer_join_padding_after")
    return None


def _reduction_scan(plan, decimal_only):
    """Find one complete scan feeding an aggregate through total row-local operations."""
    if plan.subplans:
        return None
    nodes = plan.node_map()
    node = nodes[plan.root]
    while isinstance(node, Project):
        if node.logical_window or any(c.expression.kind != "column" for c in node.columns):
            return None
        node = nodes[node.input]
    if (not isinstance(node, Aggregate) or node.phase != "undefined" or node.distinct_all
            or not any(scheduled_trait(t, decimal_only) for t in node.aggregates)
            or (decimal_only and any(t.distinct or t.unwrap for t in node.aggregates))):
        return None
    site = node.id
    node = nodes[node.input]
    while isinstance(node, (Project, Filter)):
        if isinstance(node, Filter):
            if not _total_probe_expression(node.predicate):
                return None
        elif (node.logical_window or not node.ordered
              or any(c.error_on_null or c.require_total or c.require_at_most_one is not None
                     or not _total_probe_expression(c.expression) for c in node.columns)):
            return None
        node = nodes[node.input]
    if isinstance(node, Scan) and node.pushed_limit is None:
        return replace(node, id=""), site
    return None


def _matching_scan_reductions(before, after, schemas, row_bound, intern, *, decimal_only=False):
    """Transport a single scan's choices in both directions, including duplicate rows.

    The scan itself must match. For each scan occurrence the signatures must
    select the same row and produce the same ordered key and argument tuple.
    Keep the order and multiplicity of the accumulator states as well.
    """
    first = _reduction_scan(before.plan, decimal_only)
    if first is None:
        return False
    second = _reduction_scan(after.plan, decimal_only)
    if second is None or first[0] != second[0]:
        return False

    def signature(snapshot, schema, site):
        sites = ScheduledReductions({site}, decimal_only)
        result = result_signature(snapshot, intern, before_evaluation=True, row_bound=row_bound,
                                  schemas=schema, joint_reductions=sites)
        if len(sites.matches) != 1:
            raise OutsideAlgebra
        (group, (_, lanes)), = sites.matches.items()
        return result, group, lanes

    try:
        return signature(before, schemas[0], first[1]) == signature(after, schemas[1], second[1])
    except OutsideAlgebra:
        return False


def matching_decimal_scan_reductions(left, right, row_bound):
    """Match complete outcome languages. A caller cannot assume a unique sum or mean."""
    if left.snapshot.semantic_mode is not None or right.snapshot.semantic_mode is not None:
        return False
    identifiers = {}
    return _matching_scan_reductions(
        left.snapshot, right.snapshot, (left.schemas, right.schemas), row_bound,
        lambda k: identifiers.setdefault(k, len(identifiers)), decimal_only=True)


def _schedule_sites(plan, decimal_only):
    """Keep stable inner groups subject to the ordinary arithmetic checks."""
    nodes = plan.node_map()
    if plan.subplans or any(isinstance(n, Project) and n.logical_window for n in nodes.values()):
        return set()
    groups = [n for n in nodes.values() if isinstance(n, Aggregate)]
    candidates = [n for n in groups if any(scheduled_trait(t, decimal_only) for t in n.aggregates)]
    # Never transport one scheduled choice through another. Shared inner
    # groups may be copied only if each copy is independently stable.
    inner = set()
    pending = [n.input for n in candidates]
    while pending:
        node_id = pending.pop()
        if node_id not in inner:
            inner.add(node_id)
            pending.extend(plan_node_inputs(nodes[node_id]))
    sites = {n.id for n in candidates if n.id not in inner and n.phase == "undefined"
             and not n.distinct_all and not any(t.distinct or t.unwrap for t in n.aggregates)}
    if not decimal_only and len(sites) != len(groups):
        return set()
    return sites


def joint_reduction_observation(left, right, row_bound):
    """Conditional outcome equality under matching logical reduction schedules.

    Map each occurrence of a complete key/argument tuple to its counterpart.
    Either side's joint visits, flushes and merges then induce the same states
    on the other. Compare all consumers under that one choice per site. This
    does not establish agreement between independently selected schedules.
    """
    from .ir import BINARY64_SEMANTIC_MODE

    mode = left.snapshot.semantic_mode
    if mode != right.snapshot.semantic_mode or mode not in (None, BINARY64_SEMANTIC_MODE):
        return None
    decimal_only = mode is None
    sites = [_schedule_sites(side.snapshot.plan, decimal_only) for side in (left, right)]
    if not all(sites):
        return None

    labels = scan_labels_for_aliases(left.snapshot, right.snapshot)
    for pair in ((labels, (None, None)) if labels[0] else ((None, None),)):
        identifiers = {}

        def intern(key):
            return identifiers.setdefault(key, len(identifiers))

        schedules = [ScheduledReductions(ids, decimal_only) for ids in sites]
        try:
            first, second = (
                result_signature(side.snapshot, intern, before_evaluation=True, row_bound=row_bound,
                                 schemas=side.schemas, rules=RewriteRules(scan_labels=names), joint_reductions=matched)
                for side, names, matched in zip((left, right), pair, schedules)
            )
        except OutsideAlgebra:
            continue
        a, b = (s.matches for s in schedules)
        if first != second or a.keys() != b.keys():
            continue
        # A shared group feeding a self-join has one result for all uses.
        # Check a bijection of sites, and the same lane alignment at each
        # use. Only single-use sites may reorder or deduplicate traits.
        uses = Counter((a[k][0], b[k][0]) for k in a)
        if (len(uses) != len(sites[0]) or len(uses) != len(sites[1])
                or {x for x, _ in uses} != sites[0] or {y for _, y in uses} != sites[1]
                or any(uses[a[k][0], b[k][0]] > 1 and a[k][1] != b[k][1] for k in a)):
            continue
        return (first.observation,
                [{"before": x, "after": y, "uses": n} for (x, y), n in uses.items()])
    return None


def _distinct_strategies(before, after, before_evaluation):
    if not before_evaluation:
        yield False
    yield True
    if before_evaluation:
        # A standalone MIN over a key-only group can become MIN(DISTINCT x).
        # The same MIN next to a COUNT keeps both groups. If normalization
        # missed, compare the actual two layers on both plans as well.
        for snapshot in (before, after):
            if not any(isinstance(n, Aggregate) and n.keys and not n.aggregates for n in snapshot.plan.nodes):
                continue
            nodes = snapshot.plan.node_map()
            catalog = snapshot.table_map()
            if any(isinstance(n, Aggregate) and n.phase == "undefined"
                   and fold_argument_deduplication(n, nodes, catalog=catalog) is not n for n in nodes.values()):
                yield False
                return


def partition_lookup_match(before, after, schemas, row_bound, *, match_scalar_errors=False):
    """Match complete result signatures after checking the row's own partition."""
    def has_window_lookup(window_plan, join_plan):
        groups = {n.id for n in join_plan.nodes if isinstance(n, Aggregate) and n.phase == "undefined"}
        return (groups and any(isinstance(n, Join) and (n.left in groups or n.right in groups) for n in join_plan.nodes)
                and any(isinstance(n, Project) and any(c.expression.kind in WINDOW_PARTITION_KINDS for c in n.columns)
                        for n in window_plan.nodes))

    if (before.semantic_mode != after.semantic_mode or any(s is None for s in schemas)
            or not (has_window_lookup(before.plan, after.plan) or has_window_lookup(after.plan, before.plan))):
        return None

    identifiers = {}

    def intern(key):
        return identifiers.setdefault(key, len(identifiers))

    rules = RewriteRules(fold_distinct=True, fold_partition_joins=True, match_scalar_errors=match_scalar_errors)
    try:
        left, right = (
            result_signature(snapshot, intern, before_evaluation=True, row_bound=row_bound, schemas=schema, rules=rules)
            for snapshot, schema in zip((before, after), schemas)
        )
    except OutsideAlgebra:
        return None
    return _agreement(left, "partition_window_and_grouped_lookup") if left == right else None


def proven_observation(before, after, **options) -> str | None:
    """Use only the observation kind where the enclosing rule supplies the rest of the proof."""
    match = signature_match(before, after, **options)
    return match.observation if match else None


def signature_match(
    before, after, *, before_evaluation=False, row_bound=decimal.INF, schemas=(None, None),
    preserve_scan_order=True, initial_group_limit=None, exact_avg_inputs=False,
    bounded_concat_inputs=False, exact_moment_inputs=False, match_scalar_errors=False,
) -> ObservationMatch | None:
    """Retain the successful signature comparison. Failed alternatives contribute no evidence."""
    if before.semantic_mode != after.semantic_mode:
        return None
    identifiers = {}

    def intern(key):
        return identifiers.setdefault(key, len(identifiers))

    conditional = (initial_group_limit is not None or exact_avg_inputs or exact_moment_inputs or bounded_concat_inputs)
    labels = scan_labels_for_aliases(before, after)
    strategies = (labels, (None, None)) if labels[0] else ((None, None),)
    fold_deviation = before_evaluation and before.semantic_mode is not None and any(
        t.distinct and t.function == "stddev_samp" for side in (before, after)
        for n in side.plan.nodes if isinstance(n, Aggregate) for t in n.aggregates)

    def signatures(rules, label_pair, left_symbols, right_symbols):
        # Input facts contain interned symbols. Recollect them for every
        # labelling, including the final exact self-join comparison. Only
        # the initial plan may introduce premises for the other side.
        inputs = InitialInputs(group_limit=initial_group_limit, exact_averages=exact_avg_inputs,
                               include_deviation=exact_moment_inputs, bounded_concats=bounded_concat_inputs)
        left = result_signature(
            before, left_symbols, before_evaluation=before_evaluation, row_bound=row_bound, schemas=schemas[0],
            premises=inputs if conditional else RecordedInputs(), rules=replace(rules, scan_labels=label_pair[0]),
        )
        right = result_signature(
            after, right_symbols, before_evaluation=before_evaluation, row_bound=row_bound, schemas=schemas[1],
            premises=inputs.freeze() if conditional else RecordedInputs(), rules=replace(rules, scan_labels=label_pair[1]),
        )
        return left, right

    try:
        for fold_distinct in _distinct_strategies(before, after, before_evaluation):
            rules = RewriteRules(fold_distinct=fold_distinct, fold_deviation=fold_deviation,
                                 match_scalar_errors=match_scalar_errors)
            for label_pair in strategies:
                left, right = signatures(rules, label_pair, intern, intern)
                if left == right:
                    return _agreement(left, "scan_aliases" if label_pair[0] else "scan_occurrences")
        # A self-join may read a single shared scan through several ports.
        # The unlabelled signature numbers each independent row occurrence.
        if before_evaluation and not preserve_scan_order and any(
                k[0] == "scan" and k[2][1] > 0 for k in identifiers):
            def unlabelled_pair(left_symbols, right_symbols):
                rules = RewriteRules(fold_distinct=True, match_scalar_errors=match_scalar_errors)
                return signatures(rules, (None, None), left_symbols, right_symbols)

            matched = match_scan_occurrences(unlabelled_pair)
            if matched is not None:
                return _agreement(matched, "match_self_join_occurrences")
    except OutsideAlgebra:
        pass

    if (before_evaluation and preserve_scan_order and all(s is not None for s in schemas)
            and _matching_scan_reductions(before, after, schemas, row_bound, intern)):
        return ObservationMatch("bag", step("same_scan_and_reduction_lanes"))

    if (before_evaluation and not conditional and all(s is not None for s in schemas)
            and bool(before.plan.subplans) != bool(after.plan.subplans)
            and any(isinstance(sub, ScalarSubplan) and not sub.dependencies
                    for plan in (before.plan, after.plan) for sub in plan.subplans)
            and all(any(map(takes_one, plan.nodes)) for plan in (before.plan, after.plan))):
        # One closed scalar chooses a single row once. Its counted form
        # must admit exactly the same choices, including the empty input.
        try:
            a, b = (picked_scalar_signature(s, intern, row_bound=row_bound, schemas=types)
                    for s, types in zip((before, after), schemas))
            if a == b:
                return _agreement(a[0], "same_scalar_choice_domain")
        except OutsideAlgebra:
            pass

    if before_evaluation and (match := partition_lookup_match(
            before, after, schemas, row_bound, match_scalar_errors=match_scalar_errors)):
        return match
    if before_evaluation and all(s is not None for s in schemas):
        return _match_filtered_joins((before, after), schemas, intern, row_bound, match_scalar_errors)
    return None


def equivalent(before, after, *, before_evaluation=False):
    return proven_observation(before, after, before_evaluation=before_evaluation) is not None
