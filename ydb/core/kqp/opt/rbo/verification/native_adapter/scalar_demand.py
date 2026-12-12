"""Find a logical rewrite whose error behavior depends on scalar check timing."""

from dataclasses import replace

from rbo_verifier import smt, verify
from rbo_verifier.analysis import ValidatedPlan, analyze_validated
from rbo_verifier.bounds import TableRowBounds, bound_json, table_rows
from rbo_verifier.cli import _ConstructionTimeout, _construction_deadline
from rbo_verifier.ir import Aggregate, Expr, Filter, InSubplan, Join, Project, expression_columns, plan_node_inputs
from rbo_verifier.logical_congruence import input_cardinality_bound
from rbo_verifier.physical_congruence import _counted_scalar, _has_only_blocking_limits
from rbo_verifier.relation import MismatchBranch
from rbo_verifier.stages import TASKS
from rbo_verifier.subquery_congruence import _fresh_names
from rbo_verifier.terminal_order import logical_terminal


def guarded_columns(plan):
    return [(n, c) for n in plan.nodes if isinstance(n, Project)
            for c in n.columns if c.require_at_most_one is not None]


def _bounded(validated, guards, bound):
    """If every lookup returns at most one row, its check timing cannot matter."""
    snapshot = validated.snapshot
    nodes = snapshot.plan.node_map()
    for node, column in guards:
        counted = _counted_scalar(nodes, node, column, validated.schemas)
        if counted is None:
            return False
        group, _ = counted
        maximum = input_cardinality_bound(snapshot, group.input, bound, validated.schemas)
        if maximum is None or maximum > 1:
            return False
    return True


def _uses(plan, guard, field):
    """Track a single global scalar through all copies and input ports."""
    nodes = plan.nodes
    aliases = {}
    sites = {}
    captures = {}
    for sub in plan.snapshot.plan.subplans:
        for key in sub.consumers:
            inputs = captures.setdefault(key, set())
            inputs.update(sub.dependencies)
            if isinstance(sub, InSubplan):
                inputs.add(sub.lookup.column)
    for key in plan.schemas:  # Child schemas precede all consumers.
        n = nodes[key]
        if key == guard:
            aliases[key] = {field}
            continue
        fields = set().union(*(aliases.get(i, ()) for i in plan_node_inputs(n)))
        if not fields:
            continue
        if fields.intersection(captures.get(key, ())):
            raise ValueError(f"scalar {field} feeds another subplan at {key}")
        if isinstance(n, Project) and not n.logical_window:
            for c in n.columns:
                direct = (c.expression.kind == "column" and c.require_at_most_one is None
                          and not c.error_on_null and not c.require_total)
                if c.require_at_most_one in fields or (not direct and fields.intersection(expression_columns(c.expression))):
                    raise ValueError(f"computed use of scalar {field} at {key}")
            aliases[key] = {c.output for c in n.columns if c.expression.column in fields}
        elif isinstance(n, Filter):
            if fields.intersection(expression_columns(n.predicate)):
                sites[key] = (n.input,)
            aliases[key] = fields
        elif isinstance(n, Join):
            # A padded NULL need not have come from the checked producer.
            if n.kind not in {"inner", "cross", "left_semi", "left_anti", "right_semi", "right_anti"} and not (
                    n.kind == "left" and not aliases.get(n.right)):
                raise ValueError(f"unsupported scalar input to {n.kind} join at {key}")
            if (fields.intersection(expression_columns(n.predicate))
                    or any(k.left in fields or k.right in fields for k in n.keys)):
                if n.kind != "inner":
                    raise ValueError(f"unsupported scalar join test at {key}")
                sites[key] = (n.left, n.right)
            aliases[key] = fields.intersection(plan.schemas[key])
        elif isinstance(n, Aggregate) and not fields.intersection(n.keys) and not any(
                t.input in fields for t in n.aggregates):
            continue  # An unused alias disappears here.
        else:
            raise ValueError(f"unsupported consumer of scalar {field} at {key}")
    root = plan.snapshot.plan.root
    if set(plan.snapshot.plan.output).intersection(aliases.get(root, ())):
        raise ValueError(f"scalar {field} must be used only by filters or inner joins")
    for sub in plan.snapshot.plan.subplans:
        # A plain IN set only exposes its selected element. Other columns
        # carried by this projection can be dead, including the scalar.
        fields = aliases.get(sub.root)
        if fields and not (isinstance(sub, InSubplan) and not sub.predicate and not sub.element
                           and sub.output.column not in fields):
            raise ValueError(f"scalar {field} feeds subplan {sub.binding}")
    return sites


def _sites(validated):
    context = analyze_validated(validated)
    sites = {}
    for node, c in guarded_columns(validated.snapshot.plan):
        counted = _counted_scalar(context.nodes, node, c, context.schemas)
        if counted is None or node.id in sites:
            raise ValueError(f"expected a single COUNT/MIN lookup at {node.id}")
        sites[node.id] = (c.output, _uses(context, node.id, c.output))
    return sites


def _consumer_inputs(validated):
    """Expose the input to a second conjunct after a two-valued membership test."""
    plan = validated.snapshot.plan
    nodes = plan.node_map()
    fresh = _fresh_names(validated)
    calls = {}
    for sub in plan.subplans:
        for site in sub.consumers:
            calls.setdefault(site, []).append(sub)
    moved = {}
    for key, bindings in calls.items():
        site = nodes[key]
        if (len(bindings) != 1 or not isinstance(site, Filter)
                or site.predicate.kind != "and" or len(site.predicate.args) != 2):
            continue
        sub, = bindings
        first, second = site.predicate.args
        if (not isinstance(sub, InSubplan) or sub.nullable or sub.dependencies or len(sub.consumers) != 1
                or sub.predicate or sub.element or sub.bound_body or sub.lookup.nullable or sub.output.nullable
                or first != Expr("column", column=sub.binding) or sub.binding in expression_columns(second)):
            continue
        gate = Filter(fresh("membership"), site.input, first)
        nodes[gate.id] = gate
        nodes[key] = replace(site, input=gate.id, predicate=second)
        moved[sub.binding] = replace(sub, consumers=(gate.id,))
    if not moved:
        return validated
    subs = tuple(moved.get(s.binding, s) for s in plan.subplans)
    return ValidatedPlan(replace(validated.snapshot, plan=replace(plan, nodes=tuple(nodes.values()), subplans=subs)))


def _outcome(family):
    if family is None or len(family.outcomes) != 1 or family.outcomes[0].choices or family.outcomes[0].decisions:
        raise ValueError("scalar timing requires one deterministic logical outcome")
    return family.outcomes[0]


def _search(left, right, bound, timeout_ms):
    # A blocking terminal sort and positive prefix cannot suppress an
    # input error. Keep all other operators, including the original guards.
    plans = tuple(_consumer_inputs(t.bag if (t := logical_terminal(v)) else v) for v in (left, right))
    sides = ("before", "after")
    sites = {s: _sites(v) for s, v in zip(sides, plans)}
    roots, inputs = {}, {}

    def observe(side):
        needed = {i for _, uses in sites[side].values() for port in uses.values() for i in port}

        def record(scope, key, family):
            if scope == f"{side}:logical" and key in needed:
                inputs[side, key] = smt.or_(*(r.present for r in _outcome(family).relation.rows))
        return record

    # Ignore result order only for these error predicates. The row kernel
    # constructs both boundaries over the same database and parameters.
    problem = verify._build_problem(
        plans[0].snapshot, plans[1].snapshot, bound, timeout_ms,
        observe("before"), observe("after"), None, roots.__setitem__, None,
        separate_stage_choices=True, observed_order=False)
    if problem.abstract_integral_average or problem.list_parameters:
        raise ValueError("scalar timing does not support approximate AVG or list parameters")
    symbols = {}

    def report(key, term):
        value = problem.script.fresh_constant("scalar demand", smt.BOOL)
        problem.script.assert_global(smt.eq(value, term))
        symbols[key] = value
        return value

    failures = {}
    for exclusion in problem.soundness_exclusions:
        index = exclusion.scalar_guard_side, exclusion.logical_guard_node
        if index[1] not in sites.get(index[0], {}) or index in failures:
            raise ValueError(f"cannot isolate a scalar guard from {exclusion.name}")
        failures[index] = exclusion.predicate
    constraints = []
    for side in sides:
        root = _outcome(roots[side])
        constraints.append(root.enabled)
        producer, consumer = [root.error], [root.error]
        for node, (_, uses) in sites[side].items():
            if (side, node) not in failures or any((side, i) not in inputs for port in uses.values() for i in port):
                raise ValueError(f"unobserved scalar producer or consumer at {side} {node}")
            failed = report((side, node, "failed"), failures[side, node])
            # At operator entry, every filter input or candidate join
            # pair demands its operands. Dead copies have no such input.
            reached = smt.or_(*(smt.and_(*(inputs[side, i] for i in port)) for port in uses.values()))
            demanded = report((side, node, "demanded"), reached)
            producer.append(failed)
            consumer.append(smt.and_(failed, demanded))
        report((side, "producer"), smt.or_(*producer))
        report((side, "consumer"), smt.or_(*consumer))
    agree = [smt.eq(*(symbols[s, mode] for s in sides)) for mode in ("producer", "consumer")]
    changed = smt.and_(*constraints, smt.not_(smt.eq(*agree)))
    rows = [r for table in problem.witness.values() for r in table]
    count = smt.add(*(smt.ite(r.present, smt.ONE, smt.ZERO) for r in rows))
    branches = [MismatchBranch(f"up_to_{n}", smt.and_(changed, smt.lt(count, smt.int_value(n + 1))))
                for n in (2, 4) if n < len(rows)]
    branches.append(MismatchBranch("full", changed))
    return problem, sites, symbols, branches


def find_demand_input(before, after, observation, bound, solver, timeout_ms, construction_ms):
    """A timing-sensitive example is a replay candidate, never an equivalence verdict."""
    if isinstance(bound, int):
        bound = TableRowBounds(bound, {})
    report = {"scope": "logical_scalar_demand", **bound_json(bound), "task_bound": TASKS, "attempts": []}
    with _construction_deadline(construction_ms):
        if any(s.stage_graph for s in (before, after, observation)):
            raise ValueError("scalar timing requires logical plans")
        left, right, _ = verify._validate_transformation(before, after, observation, bound)
        guards = [(v, guarded_columns(v.snapshot.plan)) for v in (left, right)]
        if not any(columns for _, columns in guards):
            return {**report, "status": "NO_GUARD"}
        if any(s.semantic_mode for s in (before, after, observation)):
            raise ValueError("scalar timing requires the default scalar mode")
        if all(_bounded(v, columns, bound) for v, columns in guards):
            return {**report, "status": "NO_CANDIDATE", "proof_method": "scalar_guard_cardinality"}
        if not all(_has_only_blocking_limits(v) for v in (before, after)):
            raise ValueError("streaming limits can suppress scalar evaluation")
        searches = [bound]
        if any(table_rows(bound, t) > 2 for t in before.tables if not t.derived_from):
            searches.insert(0, replace(bound, default=2))
    for search in searches:
        try:
            with _construction_deadline(construction_ms):
                problem, sites, symbols, branches = _search(left, right, search, timeout_ms)
        except (_ConstructionTimeout, ValueError) as error:
            report["attempts"].append({**bound_json(search), "status": "UNKNOWN", "reason": str(error)})
            continue
        queries = verify.query_diagnostic_obligations(
            problem, branches, solver, timeout_ms, include_inputs=True, extra_values=tuple(symbols.values()))
        for branch, query in zip(branches, queries, strict=True):
            attempt = {**bound_json(search), "search": branch.name, "status": query.status.upper()}
            report["attempts"].append(attempt)
            if query.reason:
                attempt["reason"] = query.reason
            if query.status != "sat":
                continue
            if problem.abstract_udf or problem.abstract_text:
                return {**report, "status": "UNKNOWN", "reason": "candidate uses abstract functions"}
            candidate = verify.decode_model_inputs(problem, query.values)
            values = {k: verify.term_value(v, query.values) for k, v in symbols.items()}
            if any(type(value) is not bool for value in values.values()):
                raise verify.SolverError("invalid scalar timing flag")
            outcomes = {mode: {s: "error" if values[s, mode] else "success" for s in sites}
                        for mode in ("producer", "consumer")}
            checks = [{"side": s, "node": n, "column": field, "consumers": sorted(uses),
                       "count_exceeded": values[s, n, "failed"], "has_consumer_input": values[s, n, "demanded"]}
                      for s, group in sites.items() for n, (field, uses) in group.items()]
            return {**report, "status": "CANDIDATE", "candidate": candidate, "outcomes": outcomes, "guards": checks}
    last = report["attempts"][-1]
    if last["status"] == "UNSAT":
        return {**report, "status": "NO_CANDIDATE"}
    return {**report, "status": "UNKNOWN", "reason": last.get("reason", "inconclusive scalar timing search")}
