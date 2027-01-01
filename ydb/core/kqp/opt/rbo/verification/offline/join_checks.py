"""Audit a changed NULL policy separately from a whole result comparison.

The explicit row interpreter compares one pair of independent input
values, then, if necessary, the captured input subtrees. In both tests
the only observable is the output of an inner join on this key. An
upstream predicate can prevent a NULL even on a nullable column.

A local result never changes the verdict of either full-plan checker.
"""

from dataclasses import replace

from rbo_verifier import verify
from rbo_verifier.analysis import ValidatedPlan
from rbo_verifier.deadline import ConstructionTimeout, construction_deadline
from rbo_verifier.ir import (
    Column, Expr, Join, JoinKey, Plan, Scan, ScanColumn, Snapshot, Table, _plan_descendants,
)

_TRUE = Expr("literal", result_type="Bool", nullable=False, value=True)


def _one_change(before, after, node_id):
    """Check the edit itself, independently of its description."""
    if before.stage_graph is not None:
        return None
    old = before.plan.node_map().get(node_id)
    new = after.plan.node_map().get(node_id)
    if not isinstance(old, Join) or not isinstance(new, Join) or len(old.keys) != len(new.keys):
        return None
    changed = [(x, y) for x, y in zip(old.keys, new.keys, strict=True) if x != y]
    if len(changed) != 1 or replace(old, keys=new.keys) != new:
        return None
    left, right = changed[0]
    if not left.sql_equality or replace(left, equal_nulls=True) != right:
        return None
    nodes = tuple(new if n.id == node_id else n for n in before.plan.nodes)
    if replace(before, plan=replace(before.plan, nodes=nodes)) != after:
        return None
    return old, left


def _check(base, nodes, join, key, rows, solver, timeout_ms):
    def plan(mode):
        probe = replace(join, kind="inner", keys=(replace(key, equal_nulls=mode),), predicate=_TRUE)
        body = Plan((*nodes, probe), probe.id, (key.left,), ())
        return replace(base, plan=body, unordered_result=True)

    with construction_deadline(timeout_ms):
        before, after = plan(False), plan(True)
        problem = verify.build_transformation_pair_problem(
            before, after, rows, timeout_ms, observation_snapshot=before, explicit_rows=True)
    if problem.proof_method or problem.solver_row_bound is not None:
        raise ValueError("join key check requires the explicit row model")
    return verify.solve(problem, solver, rows, timeout_ms).status


def _arbitrary_pair(left, right, mode, solver, timeout_ms):
    """One unconstrained row per input suffices to observe a single match."""
    tables = Table("L", (left,), ()), Table("R", (right,), ())
    scans = tuple(Scan(t.name, t.name, (ScanColumn(c.name, c.name),), None, None)
                  for t, c in zip(tables, (left, right), strict=True))
    key = JoinKey(left.name, right.name)
    join = Join("probe", "L", "R", "inner", (key,), _TRUE)
    base = Snapshot(tables, Plan((*scans, join), join.id, (left.name,), ()), semantic_mode=mode)
    return _check(base, scans, join, key, 1, solver, timeout_ms)


def null_key_check(before, after, node_id, rows, solver, timeout_ms):
    """A local match cannot certify surrounding guards, schedules or operators."""
    try:
        with construction_deadline(timeout_ms):
            change = _one_change(before, after, node_id)
            if change is None:
                return None
            join, key = change
            fields = ValidatedPlan(before).schemas
            left, right = fields[join.left][key.left], fields[join.right][key.right]
        a, b = Column("x", left.type, left.nullable), Column("y", right.type, right.nullable)
        arbitrary = _arbitrary_pair(a, b, before.semantic_mode, solver, timeout_ms)
        result = {"arbitrary_pair": arbitrary, "left": key.left, "right": key.right}
        if arbitrary == "VERIFIED_BOUNDED":
            return {**result, "status": arbitrary, "scope": "arbitrary_key_pair", "row_bound": 1}
        if before.plan.subplans:
            return {**result, "status": "UNKNOWN", "reason": "join inputs reference subplans"}
        with construction_deadline(timeout_ms):
            tree = before.plan.node_map()
            inputs = set(_plan_descendants(tree, join.left)) | set(_plan_descendants(tree, join.right))
            nodes = tuple(n for n in before.plan.nodes if n.id in inputs)
        status = _check(before, nodes, join, key, rows, solver, timeout_ms)
        return {**result, "status": status, "scope": "join_inputs", "row_bound": rows}
    except (ValueError, KeyError, ConstructionTimeout, verify.SolverError) as error:
        return {"status": "UNKNOWN", "reason": str(error)}
