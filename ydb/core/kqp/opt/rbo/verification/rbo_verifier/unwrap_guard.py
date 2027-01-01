"""Separate nullable projection failures from successful logical results.

A required Unwrap can run on a row later discarded by a page or filter.
A successful-results proof cannot decide whether that error is observable.
Keep the original guard and reduce only its reachability to one input row.
"""

from dataclasses import dataclass

from .analysis import AnalysisError, ValidatedPlan, analyze_validated
from .distinct_unwrap import checked_input
from .effects import row_local, total_probe_expression, total_scan
from .evidence import Step, step
from .ir import Limit, Project, Scan, SnapshotError, Sort
from .logical_proofs import LogicalComparison
from .outcomes import MismatchBranch, Side, UnwrapGuard


@dataclass(frozen=True)
class UnwrapReduction:
    sites: frozenset[UnwrapGuard]
    check: Step

    rows = 1

    def covers(self, exclusions: list[MismatchBranch]) -> bool:
        return bool(self.sites) and len(exclusions) == len(self.sites) and {
            e.unwrap_guard for e in exclusions
        } == self.sites


def _success(validated: ValidatedPlan, side: Side) -> tuple[ValidatedPlan, UnwrapGuard | None] | None:
    """For each guarded row-local Map, retain the guard and assume it passes.

    Above the Map, selection and sorting may change which rows are
    returned. Below it, keeping a single source row must preserve the
    checked input exactly. In particular a guard *after* a slice or
    another partial Map cannot use this reduction.
    """
    snapshot = validated.snapshot
    if snapshot.stage_graph or snapshot.plan.subplans or snapshot.semantic_mode:
        return None
    context = analyze_validated(validated)
    node = context.nodes[snapshot.plan.root]
    site = None
    while not isinstance(node, Scan):
        if row_local(node):
            node = context.nodes[node.input]
            continue
        if site is not None:
            return None
        if isinstance(node, (Sort, Limit)) and node.phase == "undefined":
            count = node.limit if isinstance(node, Sort) else node.count
            if count is not None and count.kind != "literal":
                return None
            if isinstance(node, Limit) and (node.ensure_at_most_one or node.offset is not None):
                return None
        elif isinstance(node, Project) and not node.logical_window:
            guard = context.project_effects[node.id].totality
            if (not guard or not guard.non_null or guard.scalar_counts
                    or any(c.error_on_null != c.require_total or not total_probe_expression(c.expression)
                           for c in node.columns)):
                return None
            site = UnwrapGuard(side, node.id, guard.non_null)
            success = checked_input(snapshot, node.id, node.input, site.columns)
            if success is None:
                return None
            validated = ValidatedPlan(success)
        else:
            return None
        node = context.nodes[node.input]
    if not total_scan(node):
        return None
    return validated, site


def guard_reduction(pair: LogicalComparison) -> UnwrapReduction | None:
    if pair.terminals or not any(isinstance(n, Project) and any(c.require_total for c in n.columns)
                                 for v in pair.roots for n in v.snapshot.plan.nodes):
        return None
    try:
        left = _success(pair.roots[0], "before")
        right = _success(pair.roots[1], "after")
        if left is None or right is None:
            return None
        sites = frozenset(g for g in (left[1], right[1]) if g is not None)
        if not sites:
            return None
        # The inserted filters pass every row on the admitted domain.
        # Prove the complete observation under the *original* bound.
        success = LogicalComparison((left[0], right[0]), pair.row_bound, pair.ordered)
        proof = success.prove_algebra()
        if proof is not None:
            return UnwrapReduction(sites, step("unwrap_success", (proof.check,), guards=len(sites)))
    except (AnalysisError, SnapshotError):
        pass
    return None
