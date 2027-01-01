"""Typed single-edit mutations of a captured logical result slot."""

from dataclasses import dataclass, replace

from native_adapter.cli import load_for_verification
from rbo_verifier.analysis import ValidatedPlan
from rbo_verifier.deadline import construction_deadline
from rbo_verifier.ir import Aggregate, Expr, Filter, Join, Limit, MarkJoin, Project, Projection, Scan, Snapshot, Sort

from .corpus import OfflineError, relative_file


@dataclass(frozen=True)
class Mutation:
    kind: str
    node: str
    detail: str
    after: Snapshot


def mutations(snapshot, *, extended=False):
    """Make one typed change at a time, retaining all other node identities."""
    plan = snapshot.plan
    nodes = plan.node_map()

    def change(kind, detail, replacement, *extra):
        edits = {n.id: n for n in (replacement, *extra)}
        updated = replace(plan, nodes=tuple(edits.get(n.id, n) for n in plan.nodes))
        return Mutation(kind, replacement.id, detail, replace(snapshot, plan=updated))

    toggle = {"lt": "lte", "lte": "lt", "gt": "gte", "gte": "gt"}
    joins = {"left": "inner", "right": "inner", "inner": "left", "left_semi": "left_anti",
             "left_anti": "left_semi", "right_semi": "right_anti", "right_anti": "right_semi"}
    for node in plan.nodes:
        if extended:
            yield from _extra_edits(node, change)
        if isinstance(node, (Filter, Scan)) and node.predicate is not None:
            predicate = node.predicate
            if predicate.kind != "literal":
                truth = Expr("literal", result_type="Bool", nullable=False, value=True)
                yield change("remove_filter", "always true", replace(node, predicate=truth))
            if predicate.kind in toggle:
                new = toggle[predicate.kind]
                yield change("comparison", f"{predicate.kind} to {new}",
                             replace(node, predicate=replace(predicate, kind=new)))
            if isinstance(node, Filter):
                prior = nodes[node.input]
                if isinstance(prior, Limit) and prior.ensure_at_most_one:
                    # Filtering first may hide the scalar cardinality error.
                    yield change("error_timing", "filter before scalar check",
                                 replace(prior, id=node.id, input=prior.id),
                                 replace(node, id=prior.id, input=prior.input))
        elif isinstance(node, Join):
            if node.kind in joins:
                yield change("join_kind", f"{node.kind} to {joins[node.kind]}", replace(node, kind=joins[node.kind]))
            for i, key in enumerate(node.keys):
                if key.equal_nulls:
                    keys = (*node.keys[:i], replace(key, equal_nulls=False), *node.keys[i + 1:])
                    yield change("null_equality", f"ordinary equality on key {i}", replace(node, keys=keys))
        elif isinstance(node, Aggregate) and node.phase == "undefined":
            if node.keys and not node.aggregates:
                aliases = tuple(Projection(k, Expr("column", column=k)) for k in node.keys)
                yield change("distinct", "retain duplicates", Project(node.id, node.input, aliases, False))
            for i, trait in enumerate(node.aggregates):
                if trait.distinct:
                    traits = (*node.aggregates[:i], replace(trait, distinct=False), *node.aggregates[i + 1:])
                    yield change("distinct", f"remove DISTINCT from {trait.output}", replace(node, aggregates=traits))
            if node.keys and node.aggregates and not node.distinct_all:
                yield change("group_key", f"drop {node.keys[-1]}", replace(node, keys=node.keys[:-1]))


def _extra_edits(node, change):
    """Cover individual join keys, membership, ordering and aggregate operations."""
    if isinstance(node, Scan) and node.predicate is None:
        reject = Expr("literal", result_type="Bool", nullable=False, value=False)
        yield change("empty_scan", "reject all rows", replace(node, predicate=reject))
    elif isinstance(node, Sort) and node.order:
        first, *rest = node.order
        reverse = replace(first, ascending=not first.ascending, nulls_first=not first.nulls_first)
        yield change("order", f"reverse {first.column}", replace(node, order=(reverse, *rest)))
    elif isinstance(node, Join):
        for i, key in enumerate(node.keys):
            if not key.equal_nulls and not key.equal_nan:
                keys = (*node.keys[:i], replace(key, equal_nulls=True), *node.keys[i + 1:])
                yield change("allow_null", f"match NULLs on key {i}", replace(node, keys=keys))
            keys = (*node.keys[:i], *node.keys[i + 1:])
            yield change("drop_key", f"drop key {i} ({key.left}, {key.right})", replace(node, keys=keys))
        if node.kind != "cross" and node.predicate.kind != "literal":
            truth = Expr("literal", result_type="Bool", nullable=False, value=True)
            yield change("residual", "erase join predicate", replace(node, predicate=truth))
    elif isinstance(node, MarkJoin):
        for i in range(len(node.mark_keys)):
            keys = (*node.mark_keys[:i], *node.mark_keys[i + 1:])
            yield change("drop_mark", f"drop membership key {i}", replace(node, mark_keys=keys))
    elif isinstance(node, Aggregate) and node.phase == "undefined":
        for i, trait in enumerate(node.aggregates):
            if trait.function in ("min", "max"):
                kind = "extremum"
                other = replace(trait, function="min" if trait.function == "max" else "max")
            elif trait.function in ("count", "avg", "sum") and not trait.distinct:
                kind = "dedup"
                other = replace(trait, distinct=True)
            else:
                continue
            traits = (*node.aggregates[:i], other, *node.aggregates[i + 1:])
            yield change(kind, f"change {trait.function} on {trait.output}", replace(node, aggregates=traits))


def schema(snapshot):
    fields = ValidatedPlan(snapshot).schemas[snapshot.plan.root]
    return tuple(fields[k] for k in snapshot.plan.output)


def load_seed(root, case, timeout_ms):
    """Retain the original observation while testing only changes to the optimized side."""
    def load(role):
        entry = case["inputs"][role]
        path = relative_file(root, entry["path"])
        try:
            plan, sha = load_for_verification(path, observation=role == "observation")
        except ValueError:
            plan, sha = load_for_verification(path, observation=role == "observation", explicit_rows=True)
        if sha != entry["sha256"]:
            raise OfflineError("native archive changed during mutation run")
        return plan

    with construction_deadline(timeout_ms):
        base = load("after")
        if base.stage_graph is not None:
            return None
        return base, load("observation"), schema(base)
