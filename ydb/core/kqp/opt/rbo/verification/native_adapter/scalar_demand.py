"""Find a logical rewrite whose error behavior depends on scalar check timing."""

from copy import copy
from dataclasses import dataclass, replace

from rbo_verifier.methods import Method, ReportMethod
from rbo_verifier import smt, verify
from rbo_verifier.analysis import ValidatedPlan, analyze_validated
from rbo_verifier.admission import validate_transformation
from rbo_verifier.bounds import as_table_bounds, at_most_rows, bound_json, default_rows, table_rows
from rbo_verifier.evaluation import Evaluation
from rbo_verifier.problem import diagnostic_problem
from rbo_verifier.deadline import ConstructionTimeout, construction_deadline
from rbo_verifier.global_scalar import global_scalar_equivalent, global_use
from rbo_verifier.ir import (
    Aggregate, Expr, Filter, InSubplan, Join, Limit, PointLookup, Project, Scan, expression_columns,
    plan_node_inputs, query_parameters,
)
from rbo_verifier.keyed_scalar import GroupedProbe, filter_after_attachment, grouped_probe, keyed_scalar_equivalent
from rbo_verifier.logical_congruence import input_cardinality_bound
from rbo_verifier.logical_scalar import comparison_input, matched_failure, unordered_inputs
from rbo_verifier.scalar_inputs import counted_scalar, guarded_columns, has_only_blocking_limits
from rbo_verifier.relation import Database, MismatchBranch
from rbo_verifier.returned_scalars import returned_guards
from rbo_verifier.scalar import Encoder
from rbo_verifier.stages import TASKS
from rbo_verifier.subquery_rules import fresh_names
from rbo_verifier.terminal_order import logical_terminal, matching_lookup_orders, unordered_page


class _StreamingLimit(ValueError):
    """A smaller legal input may still require the complete probe stream."""


RESULT_DEMAND = "Result expressions are evaluated before a terminal sort and page, including skipped rows."


def _timing_input(validated, terminal, bound):
    """Require the probe stream to be drained under both timing hypotheses."""
    offset = None
    if terminal is not None:
        # A positive page over a blocking sort still evaluates the filter.
        # For projections the pre-sort read is an explicit timing hypothesis.
        nodes = terminal.bag.snapshot.plan.node_map()
        offset = next((n.id for n in validated.snapshot.plan.nodes
                       if isinstance(n, Limit) and n.offset is not None
                       and isinstance(nodes.get(n.id), Project)), None)
    if has_only_blocking_limits(validated.snapshot, page_offset=offset):
        return validated
    page = unordered_page(validated, exhaust_at=bound)
    if page is not None and has_only_blocking_limits(page.bag.snapshot):
        return page.bag
    raise _StreamingLimit("streaming limits can suppress scalar evaluation")


@dataclass(frozen=True)
class TimingInputs:
    """The actual demand sites and the successful bags sufficient for a proof."""
    roots: tuple[ValidatedPlan, ValidatedPlan]
    bags: tuple[ValidatedPlan, ValidatedPlan]
    matching_order: bool
    # A private key or discarded row may explain the entire bag difference.
    # Only errors can witness a difference without reapplying the terminal.
    proof_only: bool


def timing_inputs(left, right, bound):
    roots = (left, right)
    a, b = (logical_terminal(v, allow_offset=True) for v in roots)
    private = False
    if (a is None or b is None) and (pages := matching_lookup_orders(roots)):
        a, b = pages
        private = True
    checked = (_timing_input(left, a, bound), _timing_input(right, b, bound))
    matching = (a is not None and b is not None
                and (a.order, a.start, a.limit) == (b.order, b.start, b.limit))
    # Error search is independent of order. Successful results may only be
    # compared below a common terminal, even for an unordered observation.
    if not matching:
        return TimingInputs(checked, checked, False, False)
    return TimingInputs(checked, (a.bag, b.bag), True, private or a.limit is not None)


def _bounded(validated, guards, bound):
    """If every lookup returns at most one row, its check timing cannot matter."""
    snapshot = validated.snapshot
    nodes = snapshot.plan.node_map()
    for node, column in guards:
        counted = counted_scalar(nodes, node, column, validated.schemas, allow_group_keys=True)
        if counted is None:
            return False
        group, _ = counted
        maximum = input_cardinality_bound(snapshot, group.input, bound, validated.schemas, group_columns=group.keys)
        if maximum is None or maximum > 1:
            return False
    return True


def _tested_projection(plan, node, outputs):
    """A private integer operand has exactly the input rows of its filter."""
    parents = plan.parents[node.id]
    if len(parents) != 1:
        return False
    test = plan.nodes[next(iter(parents))]
    if not isinstance(test, Filter) or not outputs <= expression_columns(test.predicate):
        return False
    # Use the same one-layer, total expression check as the ordinary
    # scalar proof. Keep the actual projection in the evaluated plan.
    source, _ = comparison_input(plan.nodes, test)
    return source.id != node.id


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
            copied, computed = set(), set()
            for c in n.columns:
                direct = (c.expression.kind == "column" and c.require_at_most_one is None
                          and not c.error_on_null and not c.require_total)
                if c.require_at_most_one in fields:
                    raise ValueError(f"computed use of scalar {field} at {key}")
                if fields.intersection(expression_columns(c.expression)):
                    (copied if direct else computed).add(c.output)
            if computed and not _tested_projection(plan, n, computed):
                raise ValueError(f"computed use of scalar {field} at {key}")
            aliases[key] = copied | computed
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


@dataclass(frozen=True)
class _Site:
    field: str
    uses: dict[str, tuple[str, ...]]
    grouped: GroupedProbe | None = None


def _sites(validated):
    context = analyze_validated(validated)
    sites = {}
    plan = validated.snapshot.plan
    columns = guarded_columns(plan)
    returned = returned_guards(validated) if len(columns) > 1 else {}
    use = global_use(validated.snapshot, validated.schemas) if len(columns) == 1 else None
    for node, c in columns:
        counted = counted_scalar(context.nodes, node, c, context.schemas, allow_group_keys=True)
        if counted is None or node.id in sites:
            raise ValueError(f"expected a single COUNT/MIN lookup at {node.id}")
        if node.id in returned:
            # A global COUNT/MIN contributes one row even on empty input.
            # A grouped one contributes its count only on a real match.
            site = returned[node.id]
            probe = GroupedProbe(context.nodes[site.join], plan.root, site.count)
            sites[node.id] = _Site(c.output, {plan.root: (site.join,)}, probe)
        elif counted[0].keys:
            probe = grouped_probe(validated, node, c)
            if probe is None:
                raise ValueError(f"cannot trace the checked group to a single left join at {node.id}")
            sites[node.id] = _Site(c.output, {probe.consumer: (probe.join.id,)}, probe)
        elif use is not None and use.guard == node.id and use.returned:
            # Every returned occurrence carries the same scalar. Even a
            # positive top prefix keeps a copy if the probe is nonempty.
            sites[node.id] = _Site(c.output, {validated.snapshot.plan.root: (use.probe.plan.root,)})
        else:
            sites[node.id] = _Site(c.output, _uses(context, node.id, c.output))
    return sites


def _consumer_inputs(validated):
    """Expose the candidate rows required by the consumer timing hypothesis."""
    validated = filter_after_attachment(validated)
    plan = validated.snapshot.plan
    nodes = plan.node_map()
    fresh = fresh_names(validated)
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


def _evaluate(plans, sites, database, scalar, *, independent=False):
    """Keep the original successful rows. Timing changes only the error bits."""
    roots, inputs, symbols = {}, {}, {}
    exclusions = []

    def observe(side):
        needed = {i for site in sites[side].values() for port in site.uses.values() for i in port}

        def record(scope, key, family):
            if scope != f"{side}:logical":
                return
            if key in sites[side]:
                _outcome(family)  # A producer's check must have a single error bit.
            if key in needed:
                inputs[side, key] = _outcome(family).relation
        return record

    evaluation = Evaluation(database, scalar, exclusions)
    for side, plan in plans.items():
        # A private complete sort cannot change scalar cardinality or
        # the only successful value. Keep any TopSort, slice or fanout.
        roots[side] = evaluation.boundary(unordered_inputs(plan), side, observe(side), choice_scope=side)

    def report(key, term):
        value = scalar.script.fresh_constant("scalar demand", smt.BOOL)
        scalar.script.assert_global(smt.eq(value, term))
        symbols[key] = value
        return value

    failures = {}
    for exclusion in exclusions:
        guard = exclusion.scalar_guard
        if guard is None or not guard.logical_producer:
            raise ValueError(f"cannot isolate a scalar guard from {exclusion.name}")
        index = guard.side, guard.node
        if index[1] not in sites.get(index[0], {}) or index in failures:
            raise ValueError(f"cannot isolate a scalar guard from {exclusion.name}")
        failures[index] = exclusion.predicate
    for side in sites:
        root = _outcome(roots[side])
        producer, consumer = [root.error], [root.error]
        selected = [root.error]
        for node, site in sites[side].items():
            uses = site.uses
            if (side, node) not in failures or any((side, i) not in inputs for port in uses.values() for i in port):
                raise ValueError(f"unobserved scalar producer or consumer at {side} {node}")
            failed = report((side, node, "failed"), failures[side, node])
            producer.append(failed)
            if site.grouped:
                # Existence of a probe and a failure on a different key
                # does not mean that any failing group was consumed.
                joined = inputs[side, site.grouped.join.id]
                count = site.grouped.count
                reached = smt.or_(*(smt.and_(r.present, smt.not_(r.values[count].is_null)) for r in joined.rows))
                # The consumer hypothesis checks every matched input,
                # even if another conjunct could reject the row first.
                consumed = report((side, node, "matched_failure"), matched_failure(joined, count, scalar))
            else:
                # The consuming filter, join or direct result has input.
                def populated(i):
                    return smt.or_(*(r.present for r in inputs[side, i].rows))

                reached = smt.or_(*(smt.and_(*(populated(i) for i in port)) for port in uses.values()))
                consumed = smt.and_(failed, reached)
            report((side, node, "demanded"), reached)
            consumer.append(consumed)
            if independent:
                # The two plans need not contain the same checks. Give
                # each producer on each side its own choice, shared by
                # every invocation of that check on this input.
                eager = scalar.script.fresh_constant("check at producer", smt.BOOL)
                symbols[side, node, "eager"] = eager
                selected.append(smt.ite(eager, failed, consumed))
        report((side, "producer"), smt.or_(*producer))
        report((side, "consumer"), smt.or_(*consumer))
        if independent:
            report((side, "independent"), smt.or_(*selected))
    outcomes = {side: _outcome(family) for side, family in roots.items()}
    if scalar.text_functions and any(o.enabled != smt.TRUE for o in outcomes.values()):
        raise ValueError("text replay requires an unconditionally enabled outcome")
    return symbols, outcomes


def _lookup_tables(plans):
    """Trace all checked inputs, including nested calls and derived index reads."""
    tables = set()
    for plan in plans.values():
        snapshot = plan.snapshot
        nodes = snapshot.plan.node_map()
        catalog = snapshot.table_map()
        calls = {}
        for sub in snapshot.plan.subplans:
            for site in sub.consumers:
                calls.setdefault(site, []).append(sub.root)
        pending = [node.input for node, _ in guarded_columns(snapshot.plan)]
        seen = set()
        while pending:
            key = pending.pop()
            if key in seen:
                continue
            seen.add(key)
            node = nodes[key]
            if isinstance(node, (Scan, PointLookup)):
                tables.add(catalog[node.table].derived_from or node.table)
            pending.extend(plan_node_inputs(node))
            pending.extend(calls.get(key, ()))
    return tables


def confirm_timing_flags(problem, symbols, *, compare_results):
    """Recheck every exposed bit for all text interpretations on this input.

    Only the chosen placement may be held fixed. Neither observed error
    flags nor the result of a text call can become replay assumptions.
    """
    if not problem.model.abstract_text or not problem.can_confirm_scalar_input:
        return None

    def claim(model):
        placements, required = [], []
        for key, flag in symbols.items():
            value = verify.term_value(flag, model)
            if type(value) is not bool:
                raise verify.SolverError("invalid scalar timing flag")
            bucket = placements if key[-1] == "eager" else required
            bucket.append(flag if value else smt.not_(flag))
        # A demand example only reports guard bits. For a full verdict,
        # success on both sides must still force different returned bags.
        if compare_results:
            required.append(problem.semantic_mismatch.predicate)
        return smt.or_(smt.not_(smt.and_(*placements)), smt.and_(*required))

    return claim


def _paired_condition(sites, populated, sparse):
    """Rule out even mixed fixed choices of check timing, one per producer."""
    alternatives = []
    for fixed, other in (("after", "before"), ("before", "after")):
        # With no consumer input, any fixed subset of eager checks gives
        # the same error bit on both databases. The other plan must flip.
        same = []
        for node in sites[fixed]:
            same.append(smt.eq(populated[fixed, node, "failed"], sparse[fixed, node, "failed"]))
            for view in (populated, sparse):
                same.append(smt.not_(view[fixed, node, "demanded"]))
        for view in (populated, sparse):
            same.extend((view[fixed, "producer"], smt.not_(view[fixed, "consumer"]),
                         smt.eq(view[other, "producer"], view[other, "consumer"])))
        alternatives.append(smt.and_(*same, smt.not_(smt.eq(populated[other, "producer"], sparse[other, "producer"]))))
    return smt.or_(*alternatives)


def _single_condition(symbols):
    """A timing choice changes whether the plans agree on success versus error."""
    agree = [smt.eq(symbols["before", mode], symbols["after", mode]) for mode in ("producer", "consumer")]
    return smt.not_(smt.eq(*agree))


def _search(left, right, bound, timeout_ms, *, paired=False, prefer_pair=False):
    plans = {side: _consumer_inputs(v)
             for side, v in (("before", left), ("after", right))}
    sites = {s: _sites(v) for s, v in plans.items()}
    script = smt.Script(timeout_ms)
    scalar = Encoder(script, text_size_exclusions={})
    for v in plans.values():
        scalar.register_parameters(query_parameters(v.snapshot))
    database = Database(left.snapshot, bound, script, logical_key_compaction=True)
    symbols, outcomes = _evaluate(plans, sites, database, scalar)
    for root in outcomes.values():
        script.assert_global(root.enabled)
    shared = None
    if paired or prefer_pair:
        shared = _lookup_tables(plans)
        # Reuse the exact rows and parameters. Remove every unrelated
        # table together with all of its derived indexes.
        projected = copy(database)
        projected.relations = dict(database.relations)
        projected.witness = {name: rows if name in shared else () for name, rows in database.witness.items()}
        for table in left.snapshot.tables:
            if (table.derived_from or table.name) not in shared:
                projected.relations[table.name] = replace(database.relations[table.name], rows=())
        sparse, outcomes = _evaluate(plans, sites, projected, scalar)
        for root in outcomes.values():
            script.assert_global(root.enabled)
        changed = _paired_condition(sites, symbols, sparse)
        symbols.update({("lookup_only", *key): term for key, term in sparse.items()})
    else:
        changed = _single_condition(symbols)
    if scalar.uses_abstract_integral_average or scalar.list_parameters:
        raise ValueError("scalar timing does not support approximate AVG or list parameters")
    if scalar.text_size_exclusions:
        raise ValueError("cannot isolate a scalar guard from a text size exclusion")
    problem = diagnostic_problem(database, scalar, MismatchBranch("scalar_demand", changed))
    rows = [r for table in problem.witness.values() for r in table]
    count = smt.add(*(smt.ite(r.present, smt.ONE, smt.ZERO) for r in rows))

    def compact(predicate, size):
        return smt.and_(predicate, smt.lt(count, smt.int_value(size + 1)))

    if prefer_pair:
        # Try a conflict with one probe row per unrelated table first.
        # The single-input fallback uses the same query parameters, row
        # slots and solver budget, with no extra limit on the probe.
        sparse_probes = (smt.not_(row.present) for name, slots in problem.witness.items() if name not in shared
                         for row in slots[1:])
        branches = [MismatchBranch("paired", smt.and_(compact(changed, 8), *sparse_probes))]
        single = _single_condition(symbols)
        sizes = (2, 3, 4) if len(problem.witness) == 1 else (2, 4)
        branches.extend(MismatchBranch(f"single_{n}", compact(single, n)) for n in sizes if n < len(rows))
        branches.append(MismatchBranch("single", single))
    else:
        sizes = (2, 4, 6, 8) if paired else (2, 4)
        branches = [MismatchBranch(f"up_to_{n}", compact(changed, n)) for n in sizes if n < len(rows)]
        branches.append(MismatchBranch("full", changed))
    return problem, sites, symbols, branches, shared


def _example(sites, values, candidate):
    outcomes = {mode: {s: "error" if values[s, mode] else "success" for s in sites}
                for mode in ("producer", "consumer", "independent") if ("before", mode) in values}
    checks = [{"side": s, "node": n, "column": site.field, "consumers": sorted(site.uses),
               "count_exceeded": values[s, n, "failed"], "has_consumer_input": values[s, n, "demanded"],
               **({"failing_group_consumed": values[s, n, "matched_failure"]} if site.grouped else {})}
              for s, group in sites.items() for n, site in group.items()]
    if "independent" in outcomes:
        for check in checks:
            eager = values[check["side"], check["node"], "eager"]
            check["timing"] = "producer" if eager else "consumer"
    return {"candidate": candidate, "outcomes": outcomes, "guards": checks}


def find_demand_input(before, after, observation, bound, solver, timeout_ms, construction_ms, *,
                      paired=False, prefer_pair=False):
    """A timing-sensitive example is a replay candidate, never an equivalence verdict."""
    if paired and prefer_pair:
        raise ValueError("the exhaustive paired search cannot fall back to a single input")
    bound = as_table_bounds(bound)
    report = {"scope": "logical_scalar_demand", **bound_json(bound), "task_bound": TASKS, "attempts": []}
    if paired:
        report["scope"] = "logical_scalar_demand_pair"
    with construction_deadline(construction_ms):
        if any(s.stage_graph for s in (before, after, observation)):
            raise ValueError("scalar timing requires logical plans")
        left, right, _ = validate_transformation(before, after, observation, bound)
        guards = [(v, guarded_columns(v.snapshot.plan)) for v in (left, right)]
        if not any(columns for _, columns in guards):
            return {**report, "status": "NO_GUARD"}
        if any(s.semantic_mode for s in (before, after, observation)):
            raise ValueError("scalar timing requires the default scalar mode")
        if all(_bounded(v, columns, bound) for v, columns in guards):
            return {**report, "status": "NO_CANDIDATE", "proof_method": ReportMethod.GUARD_CARDINALITY.code}
        checked = timing_inputs(left, right, bound)
        # If both plans must consume every failing group, neither timing
        # hypothesis can change their agreement, even on the paired search.
        inputs = checked.bags
        originals = tuple(v.snapshot for v in checked.roots)
        if keyed_scalar_equivalent(*inputs, bound, originals):
            return {**report, "status": "NO_CANDIDATE", "proof_method": Method.KEYED_SCALAR.code}
        if global_scalar_equivalent(*inputs, bound, originals):
            return {**report, "status": "NO_CANDIDATE", "proof_method": Method.GLOBAL_SCALAR.code}
        searches = [bound]
        if any(table_rows(bound, t) > 2 for t in before.tables if not t.derived_from):
            searches.insert(0, at_most_rows(bound, 2))
    for search in searches:
        try:
            with construction_deadline(construction_ms):
                problem, sites, symbols, branches, shared = _search(
                    *inputs, search, timeout_ms, paired=paired, prefer_pair=prefer_pair)
        except (ConstructionTimeout, ValueError) as error:
            report["attempts"].append({**bound_json(search), "status": "UNKNOWN", "reason": str(error)})
            continue
        replay = confirm_timing_flags(problem, symbols, compare_results=False)
        queries = verify.query_diagnostic_obligations(
            problem, branches, solver, timeout_ms, include_inputs=True, extra_values=tuple(symbols.values()),
            confirm_input=replay)
        for branch, query in zip(branches, queries, strict=True):
            attempt = {**bound_json(search), "search": branch.name, "status": query.status.upper()}
            report["attempts"].append(attempt)
            if query.reason:
                attempt["reason"] = query.reason
            if query.status != "sat":
                continue
            if problem.model.abstract_udf or problem.model.abstract_text and replay is None:
                return {**report, "status": "UNKNOWN", "reason": "candidate uses abstract functions"}
            candidate = verify.decode_model_inputs(problem, query.values)
            values = {k: verify.term_value(v, query.values) for k, v in symbols.items()}
            if any(type(value) is not bool for value in values.values()):
                raise verify.SolverError("invalid scalar timing flag")
            result = {**report, "status": "CANDIDATE", **_example(sites, values, candidate)}
            if replay is not None:
                result["timing_replay"] = "function_independent"
            if paired or branch.name == "paired":
                result["scope"] = "logical_scalar_demand_pair"
                tables = {t: rows if t in shared else [] for t, rows in candidate["witness"].items()}
                result["shared_lookup_tables"] = sorted(shared)
                sparse = {key[1:]: v for key, v in values.items() if key[0] == "lookup_only"}
                result["lookup_only"] = _example(sites, sparse, {**candidate, "witness": tables})
                result["timing_sensitive_side"] = next(s for s in sites if values[s, "producer"] != values[s, "consumer"])
            return result
    last = report["attempts"][-1]
    if last["status"] == "UNSAT":
        return {**report, "status": "NO_CANDIDATE"}
    return {**report, "status": "UNKNOWN", "reason": last.get("reason", "inconclusive scalar timing search")}


def timing_example(before, after, observation, bound, solver, timeout_ms, construction_ms):
    """Return conditional error evidence only. Never promote it to a pair verdict."""
    def search(sample):
        return find_demand_input(before, after, observation, sample, solver, timeout_ms, construction_ms,
                                 prefer_pair=True)

    try:
        result = search(bound)
    except _StreamingLimit:
        # A wider hint may exceed a streaming page even though the usual
        # two-row domain still drains it.
        if default_rows(bound) > 2:
            return timing_example(before, after, observation, at_most_rows(bound, 2),
                                  solver, timeout_ms, construction_ms)
        # A streaming page can hide a failure, even with one successful
        # row. Try only the checked lookup tables. Revalidate that every
        # cap drains on this smaller domain, including on self-reads.
        with construction_deadline(construction_ms):
            bound = as_table_bounds(bound)
            left, right, _ = validate_transformation(before, after, observation, bound)
            shared = _lookup_tables({"before": left, "after": right})
            empty = {t.name: 0 for t in before.tables if not t.derived_from and t.name not in shared
                     and table_rows(bound, t)}
            if not empty:
                return None
        try:
            result = search(replace(bound, caps={**bound.caps, **empty}))
        except _StreamingLimit:
            return None
    if result["status"] != "CANDIDATE":
        return None
    # The successful attempt can be smaller than the requested cap.
    # Preserve its table overrides, parameters and other restrictions.
    result["row_bound"] = result.pop("attempts")[-1]["row_bound"]
    result["timing_assumption"] = (
        "Each checked projection consistently checks either at its producer or at its modeled consumer. "
        + RESULT_DEMAND)
    if "lookup_only" in result:
        result["conflict"] = "every_fixed_placement"
    else:
        mode, = (name for name, sides in result["outcomes"].items() if sides["before"] != sides["after"])
        result["conflict"] = mode
    return result
