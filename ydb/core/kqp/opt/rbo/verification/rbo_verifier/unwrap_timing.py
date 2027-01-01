"""Show when evaluating a logical Unwrap before a filter or page can matter.

An eager projection checks each input. A delayed result checks just the
returned occurrences. Neither policy is implied by an ordinary plan.
This diagnostic cannot supply an unconditional mismatch or proof.
"""

from dataclasses import dataclass, replace

from . import smt
from .analysis import ValidatedPlan
from .bounds import at_most_rows, bound_json
from .database import Database
from .effects import total_probe_expression, total_scan
from .evaluation import Evaluation, shared_encoder
from .family_comparison import successful_family_reachable
from .ir import Filter, Limit, Project, Scan, Snapshot, Sort, expression_columns
from .outcomes import MismatchBranch
from .problem import diagnostic_problem
from .solver import query_diagnostic_obligations
from .witness import decode_model_inputs, term_value


@dataclass(frozen=True)
class _Trace:
    nullable: ValidatedPlan
    project: str
    checked: tuple[str, ...]
    returned: tuple[str, ...]


def _trace(snapshot: Snapshot) -> _Trace | None:
    """Keep the original NULL flags through direct copies to the output."""
    if snapshot.stage_graph or snapshot.plan.subplans or snapshot.semantic_mode:
        return None
    validated = ValidatedPlan(snapshot)
    plan = snapshot.plan
    nodes = plan.node_map()
    project = None
    aliases = {}
    # Schema inference visits producers before consumers. This fragment
    # has just one path, with no branches or references across scopes.
    for key in validated.schemas:
        node = nodes[key]
        if isinstance(node, Project) and not node.logical_window:
            if any(c.expression.kind != "column" or c.require_at_most_one is not None for c in node.columns):
                return None
            if marked := tuple(c.output for c in node.columns if c.error_on_null):
                if project is not None:
                    return None
                project, checked = key, marked
                aliases = {k: k for k in marked}
                columns = tuple(replace(c, error_on_null=False, require_total=False) for c in node.columns)
                nodes[key] = replace(node, columns=columns)
            else:
                aliases = {c.output: aliases[c.expression.column] for c in node.columns if c.expression.column in aliases}
        elif isinstance(node, Filter):
            if not total_probe_expression(node.predicate) or not expression_columns(node.predicate).isdisjoint(aliases):
                return None
        elif isinstance(node, (Sort, Limit)) and node.phase == "undefined":
            if isinstance(node, Sort) and any(k.column in aliases for k in node.order):
                return None
            if isinstance(node, Limit) and node.ensure_at_most_one:
                return None
        elif not isinstance(node, Scan) or not total_scan(node):
            return None
    visible = tuple(c for c in plan.output if c in aliases)
    if project is None or {aliases[c] for c in visible} != set(checked):
        return None
    nullable = replace(snapshot, plan=replace(plan, nodes=tuple(nodes.values())))
    return _Trace(ValidatedPlan(nullable), project, checked, visible)


def _events(state, side, trace):
    """Require each reported effect for every enabled ordering of ties."""
    families = {}

    def record(scope, key, family):
        if scope == f"{side}:logical" and key == trace.project:
            families[key] = family

    result = state.boundary(trace.nullable, side, record)

    def possible(family, fields, stage, *, null):
        def event(relation):
            missing = smt.or_(*(smt.and_(row.present, row.values[k].is_null)
                                for row in relation.rows for k in fields))
            return missing if null else smt.not_(missing)
        name = f"unwrap:{side}:{stage}:{null}"
        return successful_family_reachable(family, state.scalar.script, name, event)

    def certain(family, fields, stage, null):
        return smt.and_(possible(family, fields, stage, null=null),
                        smt.not_(possible(family, fields, stage, null=not null)))

    eager = families[trace.project]
    return (certain(eager, trace.checked, "producer", True),
            certain(eager, trace.checked, "producer", False),
            certain(result, trace.returned, "returned", False))


def timing_example(before, after, bound, solver, timeout_ms):
    """Seek one discarded NULL. Recheck the exact timing pattern on the decoded input."""
    left, right = _trace(before), _trace(after)
    if left is None or right is None or before.tables != after.tables:
        return None
    sample = at_most_rows(bound, 2)
    scalar = shared_encoder(smt.Script(timeout_ms), (before, after))
    database = Database(before, sample, scalar.script)
    state = Evaluation(database, scalar)
    a, ok_a, retained_a = _events(state, "before", left)
    b, ok_b, retained_b = _events(state, "after", right)
    if state.domain_exclusions() or scalar.list_parameters or scalar.text_functions:
        return None
    # Both plans must return safely under delayed evaluation. Distinguish
    # a change under one common eager policy from a hazard on both sides.
    retained = smt.and_(retained_a, retained_b)
    patterns = {
        ("after",): smt.and_(retained, ok_a, b),
        ("before",): smt.and_(retained, a, ok_b),
        ("before", "after"): smt.and_(retained, a, b),
    }
    flags = {sides: scalar.script.fresh_constant("eager Unwrap failures", smt.BOOL) for sides in patterns}
    for sides, term in patterns.items():
        scalar.script.assert_global(smt.eq(flags[sides], term))
    branch = MismatchBranch("discarded_null", smt.or_(*flags.values()))
    problem = diagnostic_problem(database, scalar, branch)
    if not problem.can_confirm_scalar_input:
        return None

    def selected(values):
        return next(key for key, flag in flags.items() if term_value(flag, values))

    answer, = query_diagnostic_obligations(
        problem, (branch,), solver, timeout_ms, include_inputs=True, extra_values=tuple(flags.values()),
        confirm_input=lambda values: patterns[selected(values)])
    if answer.status != "sat":
        return None
    return {
        "scope": "logical_unwrap_timing", "sample_bounds": bound_json(sample),
        "projects": {"before": left.project, "after": right.project},
        "eager_failure_sides": list(selected(answer.values)), "returned_failure_sides": [],
        **decode_model_inputs(problem, answer.values),
    }
