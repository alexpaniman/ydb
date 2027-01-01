"""Identify the input bag and grouping keys of a correlated scalar.

This module constructs candidate relations. Proofs must validate the changed
plan and compare every observation, including the surrounding consumers.
"""

from __future__ import annotations

from dataclasses import dataclass, replace

from .ir import (
    Aggregate, Expr, Filter, Join, JoinKey, OuterBind, PlanNode, Project, ScalarSubplan, _conjuncts,
    _disjuncts, expression_columns,
)
from .subquery_rules import (
    copy_column, empty_group_columns, is_scalar_group, null_on_empty_group, projection_chain, repeatable_lookup_group,
)
from .types import INTEGER_TYPES


_TRUE = Expr("literal", result_type="Bool", nullable=False, value=True)


def bind_inner(expr, keys):
    if expr.kind == "column" and expr.column in keys:
        return replace(expr, column=keys[expr.column])
    return replace(expr, args=tuple(bind_inner(a, keys) for a in expr.args)) if expr.args else expr


def inner_group_key(predicate, local, inner_schema, outer_type, *, allow_null_safe=False, integer_test_only=False):
    """Every disjunct must match this parameter to the same inner key."""
    common = None
    for branch in _disjuncts(predicate):
        terms = [t for t in _conjuncts(branch) if local in expression_columns(t)]
        if len(terms) != 1:
            return None
        term, = terms
        if (term.kind != "eq" or (term.null_safe and not allow_null_safe) or len(term.args) != 2 or
                any(a.kind != "column" for a in term.args)):
            return None
        key = next((a.column for a in term.args if a.column != local), None)
        if key not in inner_schema or common not in (None, key):
            return None
        if inner_schema[key].type != outer_type and not (
                integer_test_only and not term.null_safe
                and outer_type in INTEGER_TYPES and inner_schema[key].type in INTEGER_TYPES):
            return None
        common = key
    return common


def lookup_bindings(nodes, where, parameters):
    """Recognize the direct capture chain used by the grouped lookup proof."""
    inner = nodes[where.input]
    captures = {}
    while isinstance(inner, OuterBind):
        if inner.dependency in captures:
            return None
        captures[inner.dependency] = inner.local_column
        inner = nodes[inner.input]
    if captures.keys() == set(parameters):
        return inner, tuple(captures[k] for k in parameters)
    return None


def filtered_parameter_rows(where, body, inner_schema, source, captures, keys, fresh):
    selected = replace(where, input=source, predicate=bind_inner(where.predicate, captures))
    # Restore the filter's original names once. Keep the grouping fields
    # distinct as subsequent maps can rename or redefine any bound field.
    fields = tuple(copy_column(k, k) for k in inner_schema)
    bound = tuple(copy_column(name, value) for name, value in captures.items())
    keep = tuple(map(copy_column, keys, captures.values()))
    steps = [selected, Project(fresh("bindings"), selected.id, fields + bound + keep, False)]
    steps.extend(carry_arguments(steps[-1].id, body, keys))
    return steps


def carry_arguments(source, body, keys):
    """Keep invocation keys through aliases and argument deduplication."""
    steps = []
    carry = tuple(copy_column(k, k) for k in keys)
    for step in body:
        if isinstance(step, Aggregate):
            # Deduplicate within each invocation. Keeping the parameter tuple
            # prevents equal values from different lookups from coalescing.
            steps.append(replace(step, input=source, keys=keys + step.keys))
        else:
            steps.append(replace(step, input=source, columns=step.columns + carry))
        source = step.id
    return steps


def direct_group_result(grouped, projects, outputs, fresh):
    """Carry the group keys through the scalar computation on matching rows."""
    if not null_on_empty_group(grouped, projects, outputs):
        return None
    fields = tuple(copy_column(k, k) for k in grouped.keys)
    steps = [grouped]
    for node in projects:
        steps.append(replace(node, id=fresh("value"), input=steps[-1].id, columns=node.columns + fields))
    return steps


@dataclass(frozen=True, slots=True)
class LookupBody:
    """One filtered relation feeding a global scalar aggregate."""

    call: ScalarSubplan
    inner: PlanNode
    locals: tuple[str, ...]
    where: Filter
    arguments: tuple[Project, ...]
    group: Aggregate
    outputs: tuple[Project, ...]

    def test_only(self) -> set[str]:
        # Follow live aliases backwards and count even dead computations as
        # reads. The caller must separately account for nested invocations.
        used = {t.input for t in self.group.aggregates}
        for project in reversed(self.arguments):
            used = {k for c in project.columns if c.output in used or c.expression.kind != "column"
                    for k in expression_columns(c.expression)}
        return set(self.locals) - used

    def inner_keys(self, schemas, *, allow_mixed=False) -> tuple[str, ...] | None:
        # Exact integer equality can identify a group across widths and
        # signs when the parameter is never used as a value. Extra groups
        # outside the probe's range must also be total and repeatable.
        tests = self.test_only() if allow_mixed and repeatable_lookup_group(self.group) else set()
        keys = tuple(inner_group_key(self.where.predicate, name, schemas[self.inner.id],
                                     schemas[self.where.input][name].type, integer_test_only=name in tests)
                     for name in self.locals)
        return None if None in keys or len(set(keys)) != len(keys) else keys


def lookup_body(call: ScalarSubplan, nodes) -> LookupBody | None:
    outputs, group = projection_chain(nodes, nodes[call.root])
    if not is_scalar_group(group):
        return None
    arguments, where = projection_chain(nodes, nodes[group.input])
    if not isinstance(where, Filter):
        return None
    bindings = lookup_bindings(nodes, where, call.dependencies)
    if bindings is None:
        return None
    inner, names = bindings
    return LookupBody(call, inner, names, where, tuple(arguments), group, tuple(outputs))


@dataclass(frozen=True, slots=True)
class LookupRows:
    """One domain row per eligible tuple and the matching rows for each group."""

    eligible: Filter
    domain: Aggregate
    keys: tuple[str, ...]
    steps: tuple[PlanNode, ...]

    @property
    def source(self):
        return self.steps[-1].id


def parameter_rows(body: LookupBody, outer, inner_schema, keys, fresh, eligibility=_TRUE) -> LookupRows:
    """Bind the full tuple unless ordinary equalities already supply the keys."""
    dependencies = body.call.dependencies
    domain_keys = tuple(fresh("domain_key") for _ in dependencies)
    inner_keys = tuple(fresh("inner_key") for _ in dependencies)
    # A general scalar predicate can be evaluated before the outer filter.
    # Include every outer tuple that could demand the aggregate.
    eligible = Filter(fresh("eligible"), outer, _TRUE if keys is None else eligibility)
    fields = tuple(map(copy_column, domain_keys, dependencies))
    columns = Project(fresh("domain_columns"), eligible.id, fields, False)
    domain = Aggregate(fresh("domain"), columns.id, domain_keys, (), "undefined", False)
    steps = [eligible, columns, domain]
    source = body.inner.id
    if keys is None:
        # A separate set of field names keeps the later NULL-safe lookup disjoint.
        params = Project(fresh("parameters"), domain.id, tuple(map(copy_column, inner_keys, domain_keys)), False)
        product = Join(fresh("parameter_rows"), params.id, source, "cross", (), _TRUE)
        steps.extend((params, product))
        source, keys = product.id, inner_keys
    steps.extend(filtered_parameter_rows(body.where, (), inner_schema, source,
                                         dict(zip(body.locals, keys)), inner_keys, fresh))
    return LookupRows(eligible, domain, inner_keys, tuple(steps))


def restored_group_result(body: LookupBody, rows: LookupRows, grouped: Aggregate, fresh):
    """Supply NULL or zero for missing groups *before* computing the result."""
    keys = rows.domain.keys
    fields = tuple(copy_column(k, k) for k in keys)
    match = tuple(JoinKey(d, k, True) for d, k in zip(keys, rows.keys))
    lookup = Join(fresh("lookup"), rows.domain.id, grouped.id, "left", match, _TRUE)
    steps = [grouped, lookup]
    traits = body.group.aggregates
    if any(t.function == "count" for t in traits):
        steps.append(Project(fresh("defaults"), lookup.id, empty_group_columns(traits, fields), False))
    for project in body.outputs:
        steps.append(replace(project, input=steps[-1].id, columns=project.columns + fields))
    return lookup, steps


def scalar_summary(call: ScalarSubplan, source, keys, fresh):
    fields = tuple(copy_column(k, k) for k in keys)
    value = copy_column(call.binding, call.output.column)
    return Project(fresh("summary"), source, (*fields, value), False)
