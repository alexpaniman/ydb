"""Check row behavior separately when a rewrite narrows an optional output.

The original schema check stays strict. For the diagnostic only, append an
ordered projection to each changed root. Just(x) preserves every value and
never removes a NULL. The unchanged observation still controls ordering.
"""

from dataclasses import replace

from .analysis import ValidatedPlan
from .ir import Expr, Project, Projection, ResultObservation


_TRUE = Expr("literal", result_type="Bool", nullable=False, value=True)


def without_optional_lift(expr):
    """Recognize the native adapter's Just(x) encoding on validated expressions."""
    if expr.kind == "if" and expr.args[0] == _TRUE and expr.args[2].kind == "null":
        return expr.args[1]
    return expr


def padded_column(expr: Expr) -> Expr | None:
    """A direct field or NULL padding, allowing the adapter's optional lift."""
    expr = without_optional_lift(expr)
    return expr if expr.kind in {"column", "null"} else None


def _restore(snapshot, expected):
    actual = ValidatedPlan(snapshot).output_schema
    if len(actual) != len(expected):
        return None
    columns = []
    lifted = []
    for original, current in zip(expected, actual, strict=True):
        if original.name != current.name or original.type != current.type:
            return None
        value = Expr("column", column=current.name)
        if current.nullable != original.nullable:
            # Going the other way would require discarding a NULL or inventing
            # a value. Never change an input schema or assume non-NULL rows.
            if current.nullable or current.integral_avg_rank or original.integral_avg_rank:
                return None
            missing = Expr("null", result_type=current.type, nullable=True)
            value = Expr("if", (_TRUE, value, missing), result_type=current.type, nullable=True)
            lifted.append(current.name)
        columns.append(Projection(current.name, value))
    if not lifted:
        return snapshot, lifted

    plan = snapshot.plan
    names = plan.node_map()
    index = 0
    while f"$optional_result.{index}" in names:
        index += 1
    root = Project(f"$optional_result.{index}", plan.root, tuple(columns), ordered=True)
    return replace(snapshot, plan=replace(plan, root=root.id, nodes=(*plan.nodes, root))), lifted


def lift_optional_outputs(before, after, observation):
    """Return adapted logical inputs and changed fields, or decline the diagnostic."""
    if before.stage_graph is not None or after.stage_graph is not None:
        return None
    expected = (observation.output if isinstance(observation, ResultObservation)
                else ValidatedPlan(observation).output_schema)
    left, right = _restore(before, expected), _restore(after, expected)
    if left is None or right is None or not (left[1] or right[1]):
        return None
    return (left[0], right[0]), {"before": left[1], "after": right[1]}
