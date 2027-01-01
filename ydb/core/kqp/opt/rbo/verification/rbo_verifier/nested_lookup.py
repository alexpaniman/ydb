"""Compose one-row scalar lookups nested in aggregate arguments.

First enumerate the rows that can invoke each child. Then attach one
result per parameter tuple, working back from the innermost aggregate.
A candidate is only an equivalent spelling of the source. Its complete
logical signature must still match the independently supplied target.
"""

from dataclasses import replace

from .grouped_lookup import (
    carry_arguments, direct_group_result, lookup_body, parameter_rows, restored_group_result, scalar_summary,
)
from .ir import (
    Expr, Join, JoinKey, Project, ScalarSubplan, _closed_probe_input, _plan_descendants,
)
from .subquery_rules import (
    bag_consumer, bag_observed_nodes, fresh_names, grouped_aggregate, repeatable_lookup_group, subquery_form,
)
from .types import INTEGER_TYPES


_TRUE = Expr("literal", result_type="Bool", nullable=False, value=True)


def _chain(validated, nodes):
    """Recognize a private chain of total calls with the same captured tuple."""
    plan = validated.snapshot.plan
    calls = {}
    for call in plan.subplans:
        if (not isinstance(call, ScalarSubplan) or not call.dependencies or len(call.consumers) != 1
                or call.consumers[0] in calls):
            return None
        calls[call.consumers[0]] = call
    outer = calls.keys() & _plan_descendants(nodes, plan.root)
    if len(outer) != 1:
        return None
    site = nodes[next(iter(outer))]
    if (not isinstance(site, Project) or not bag_consumer(site)
            or not bag_observed_nodes(validated, nodes).get(site.id)
            or not _closed_probe_input(site.input, nodes, calls, allow_outer_joins=True)):
        return None

    layers, seen = [], set()
    consumer = site
    while True:
        if consumer.id in seen:
            return None
        seen.add(consumer.id)
        call = calls[consumer.id]
        body = lookup_body(call, nodes)
        if (body is None or any(validated.schemas[consumer.input][d].type not in INTEGER_TYPES
                                for d in call.dependencies)
                or not _closed_probe_input(body.inner.id, nodes, calls)
                or not repeatable_lookup_group(body.group)
                or not all(map(bag_consumer, (body.where, *body.arguments, *body.outputs)))):
            return None
        layers.append(body)
        if len(layers) == len(calls):
            break
        # The child sees exactly the parameters of this invocation, in
        # order, on rows surviving this level's filter. A different scope
        # or a second call at the same site needs a separate argument.
        if not body.arguments:
            return None
        consumer = body.arguments[0]
        child = calls.get(consumer.id)
        if child is None or child.dependencies != body.locals:
            return None
    return site, layers


def _compose(validated, nodes, site, layers, *, restore):
    schemas = validated.schemas
    fresh = fresh_names(validated)
    source = site.input
    steps, stack = [], []
    for body in layers:
        keys = body.inner_keys(schemas, allow_mixed=True)
        if not restore:
            # At every level a strict equality identifies the same tuple
            # of mathematical integers. Neither the aggregate nor a nested
            # invocation can inspect its original representation.
            if keys is None or set(body.locals) != body.test_only():
                return None
        elif body is not layers[-1]:
            # Carry the actual parameters, with their original types, all
            # the way to the final invocation. Repeated probes share a group.
            keys = None
        rows = parameter_rows(body, source, schemas[body.inner.id], keys, fresh)
        stack.append((body, source, rows))
        steps.extend(rows.steps)
        source = rows.source

    for body, outer, rows in reversed(stack):
        args = carry_arguments(source, body.arguments, rows.keys)
        steps.extend(args)
        group = grouped_aggregate(body.group, args[-1].id if args else source, rows.keys, schemas[body.group.input])
        call = body.call
        if restore:
            _, result = restored_group_result(body, rows, group, fresh)
            keys = rows.domain.keys
        else:
            result = direct_group_result(group, body.outputs, (call.output.column,), fresh)
            if result is None:
                return None
            keys = rows.keys
        summary = scalar_summary(call, result[-1].id, keys, fresh)
        match = tuple(JoinKey(d, k, True) for d, k in zip(call.dependencies, keys))
        attach = Join(fresh("attach"), outer, summary.id, "left", match, _TRUE)
        steps.extend((*result, summary, attach))
        source = attach.id
    steps.append(replace(site, input=source))
    candidate = nodes | {n.id: n for n in steps}
    keep = _plan_descendants(candidate, validated.snapshot.plan.root)
    return subquery_form(validated.snapshot, candidate, keep, ())


def nested_lookups(validated):
    """Try two whole-chain strategies without enumerating mixtures."""
    snapshot = validated.snapshot
    if snapshot.stage_graph or snapshot.semantic_mode or len(snapshot.plan.subplans) < 2:
        return
    nodes = snapshot.plan.node_map()
    chain = _chain(validated, nodes)
    if chain is not None:
        for restore in (False, True):
            form = _compose(validated, nodes, *chain, restore=restore)
            if form is not None:
                yield form
