"""Structural proofs for a pair of validated transformation snapshots.

A rule may compare the actual roots, or the bags feeding a common terminal
sort and slice. Only the latter kind of proof can use the terminal to lift
bag equality to sequence equality. In either case check the observation of
the original query before returning a certificate.

Only prove_algebra and prove_layout can bypass row evaluation. The separate
in_domain_method may rely on the evaluator's checks and exclusions. Its
result can discharge only the semantic part of the SMT obligation.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import TYPE_CHECKING

from . import smt
from .analysis import ValidatedPlan, analyze_validated
from .bounds import RowBound
from .evidence import Step, step
from .ir import Aggregate, BINARY64_SEMANTIC_MODE
from .methods import Method
from .terminal_order import LogicalTerminal, logical_terminal, matching_integer_orders, matching_lookup_orders

if TYPE_CHECKING:
    from .logical_scalar import GuardReduction
    from .outcomes import MismatchBranch
    from .rows import RelationFamily


@dataclass(frozen=True, slots=True)
class Proof:
    method: Method
    observation: str
    check: Step


def _guarded_inputs(left, right, bound, originals, exclusions):
    """All exclusions must still be checked after this in-domain proof."""
    guards = [g for b in exclusions if (g := b.scalar_guard) is not None]
    if not guards:
        return False
    from .global_scalar import producer_guarded_bags
    if producer_guarded_bags(left, right, bound, guards):
        return True
    from .keyed_scalar import guarded_keyed_scalar
    if guarded_keyed_scalar(left, right, bound, originals, exclusions):
        return True
    if len(exclusions) > 1:
        from .returned_scalars import guard_reduction
        reduction = guard_reduction(left, right, bound, originals)
        if reduction is not None and reduction.covers(exclusions):
            return True
    from .global_scalar import global_scalar_equivalent
    return global_scalar_equivalent(left, right, bound, originals, exclusions=exclusions)


@dataclass(frozen=True, slots=True)
class LogicalComparison:
    roots: tuple[ValidatedPlan, ValidatedPlan]
    row_bound: RowBound
    # None means the left root is Initial and supplies its own observation.
    ordered: bool | None
    terminals: tuple[LogicalTerminal, LogicalTerminal] | None = field(init=False, default=None)

    def __post_init__(self):
        # A self-observed Initial has the same order contract as a separate
        # anchor. Resolve it before selecting any bag-only proof, while the
        # original root and its windows are still present.
        if self.ordered is None:
            object.__setattr__(self, "ordered", analyze_validated(self.roots[0]).logical_result_ordered())
        left, right = (logical_terminal(v, allow_offset=True) for v in self.roots)
        if left is None or right is None or left.start != right.start:
            return
        # A different order requires an explicit comparison of both
        # comparators on the output. Only try that for complete sequences.
        if left.order != right.order:
            if left.start or any(v.snapshot.semantic_mode is not None for v in self.roots):
                return
            if not self.ordered:
                return
        object.__setattr__(self, "terminals", (left, right))

    @property
    def inputs(self) -> tuple[ValidatedPlan, ValidatedPlan]:
        if self.terminals is None:
            return self.roots
        left, right = self.terminals
        return left.bag, right.bag

    @property
    def input_order(self) -> bool:
        return self.terminals is None and bool(self.ordered)

    @property
    def can_lift_bag_proof(self) -> bool:
        if self.terminals is None:
            return True
        left, right = self.terminals
        return left.order == right.order and left.limit == right.limit

    def _root_proof(self, method: Method, observation: str | None, check: Step | None = None) -> Proof | None:
        if observation not in ("bag", "sequence"):
            return None
        if observation == "bag" and self.ordered:
            return None
        return Proof(method, "bag" if self.ordered is False else observation,
                     check or step(method.code, observation=observation))

    def _input_proof(self, method: Method, observation: str | None, *, rule=None, reverse=False,
                     children: tuple[Step, ...] = ()) -> Proof | None:
        if observation not in ("bag", "sequence"):
            return None
        check = step(rule or method.code, children, observation=observation, reverse=reverse)
        if self.terminals is None:
            return self._root_proof(method, observation, check)
        if not self.can_lift_bag_proof:
            return None
        return self._ordered_proof(method, check, self.terminals[0])

    def _ordered_proof(self, method: Method, check: Step, terminal: LogicalTerminal) -> Proof | None:
        # The same bag permits exactly the same peer permutations. Applying
        # the same interval preserves equality of the resulting languages.
        order = tuple(f"{pos} {'ASC' if asc else 'DESC'} NULLS {'FIRST' if first else 'LAST'}"
                      for pos, asc, first in terminal.order)
        end = terminal.limit if terminal.limit is not None else "unbounded"
        lift = step("common_order_and_slice", (check,), order=order, start=terminal.start, exclusive_end=end)
        return self._root_proof(method, "sequence", lift)

    def _prove_directed_bags(self, *, reverse: bool) -> Proof | None:
        """Match a source pattern and its expansion in either argument order.

        Only the matcher changes direction. The comparison still owns the
        original order requirement, interval, and bound. These rules prove
        equality without assumptions about either side's evaluation.
        """
        if self.input_order or not self.can_lift_bag_proof:
            return None
        left, right = self.inputs[::-1] if reverse else self.inputs
        if left.snapshot.stage_graph is not None or right.snapshot.stage_graph is not None:
            return None
        bound = self.row_bound
        from .paired_keys import redundant_pair_key
        if check := redundant_pair_key(left, right, bound):
            return self._input_proof(Method.BAG, "bag", rule="redundant_pair_key",
                                     reverse=reverse, children=(check,))

        from .full_join import restore_full_join
        from .logical_congruence import proven_observation
        restored = restore_full_join(right)
        if restored is not None and proven_observation(
                left.snapshot, restored.snapshot, before_evaluation=True, row_bound=bound,
                schemas=(left.schemas, restored.schemas), preserve_scan_order=False) == "bag":
            return self._input_proof(Method.BAG, "bag", rule="restore_full_join", reverse=reverse)

        from .subquery_congruence import correlated_bag_observation, probe_support_match
        if correlated_bag_observation(left, right, bound) is not None:
            return self._input_proof(Method.BAG, "bag", rule="correlated_bag", reverse=reverse)
        support = probe_support_match(left, right.snapshot, right.schemas, bound)
        if support is not None and support.observation == "bag":
            return self._input_proof(Method.BAG, "bag", rule="simplify_probe_inputs",
                                     reverse=reverse, children=(support.check,))
        if self.terminals is None or not self.terminals[0].start:
            from .projection_congruence import common_result_maps
            limit = self.terminals[0].limit if self.terminals else None
            if common_result_maps(left, right, bound, limit):
                return self._input_proof(Method.BAG, "bag", rule="common_result_maps", reverse=reverse)

        # Keep each input paired with its enclosing LIMIT when checking
        # which scalar failures can reach the original result.
        from .subquery_congruence import checked_filter_observation
        first, second = self.roots[::-1] if reverse else self.roots
        result = checked_filter_observation(left, right, bound, (first.snapshot, second.snapshot))
        if result is not None:
            return self._input_proof(Method.CHECKED_FILTER, result, reverse=reverse)

        from .dependent_domain import proves_domain_elimination
        if proves_domain_elimination(left, right, bound):
            return self._input_proof(Method.DOMAIN, "bag", reverse=reverse)
        return None

    def prove_algebra(self) -> Proof | None:
        """Check equality of the inputs before attempting native identity."""
        from .logical_congruence import matching_decimal_scan_reductions, signature_match, total_empty_results
        # A total empty result has exactly one ordering, including when
        # only one plan has a Sort. Never pass this through a nested proof.
        if check := total_empty_results(self.roots, self.row_bound):
            return self._root_proof(Method.BAG, "sequence", check)
        if not self.can_lift_bag_proof:
            return None

        left, right = self.inputs
        before, after = left.snapshot, right.snapshot
        bound = self.row_bound
        match = signature_match(
            before, after, before_evaluation=True, row_bound=bound,
            schemas=(left.schemas, right.schemas), match_scalar_errors=True,
        )
        if match is not None:
            return self._input_proof(Method.BAG, match.observation, children=(match.check,))

        if matching_decimal_scan_reductions(left, right, bound):
            return self._input_proof(Method.SCAN_REDUCTION, "bag")

        from .existence_join import existence_match
        if (match := existence_match(left, right)) is not None:
            if proof := self._input_proof(Method.BAG, match.observation, children=(match.check,)):
                return proof

        from .reduction_projection import independent_projection
        order = self.terminals[0].order if self.terminals else ()
        # A proof of selected fields alone must never settle the pair.
        if independent_projection(self.inputs, bound, order, require_all=True):
            return self._input_proof(Method.REDUCTION_PROJECTION, "bag")

        if proof := self._prove_directed_bags(reverse=False):
            return proof

        # A projected-away key is useful for proving a total lookup. Keep
        # it private to the sufficient proof, never the evaluator or its
        # demand analysis. This rule must discharge every scalar check.
        if self.terminals is None and (before.plan.subplans or after.plan.subplans):
            if pages := matching_lookup_orders(self.roots):
                from .subquery_congruence import subquery_observation
                for reverse in (False, True):
                    source, target = pages[::-1] if reverse else pages
                    if subquery_observation(source.bag, target.bag.snapshot, target.bag.schemas, bound) == "bag":
                        check = step("correlated_bag_with_order_keys", reverse=reverse, keys=len(source.order))
                        return self._ordered_proof(Method.BAG, check, source)

        # Scalar errors may be hidden by an enclosing LIMIT. Check demand
        # against the original plans even when proving the inputs as bags.
        from .global_scalar import guarded_logical_bags
        from .membership_scalar import logical_membership_observation
        originals = self.roots[0].snapshot, self.roots[1].snapshot
        result = logical_membership_observation(left, right, bound, originals)
        if result is not None:
            return self._input_proof(Method.MEMBERSHIP, result)
        if not self.input_order:
            from .keyed_scalar import keyed_scalar_equivalent
            prefix = (self.terminals[0].limit if self.can_lift_bag_proof and self.terminals
                      and not self.terminals[0].start else None)
            if keyed_scalar_equivalent(left, right, bound, originals, prefix=prefix):
                return self._input_proof(Method.KEYED_SCALAR, "bag")
            from .global_scalar import global_scalar_equivalent
            if global_scalar_equivalent(left, right, bound, originals):
                return self._input_proof(Method.GLOBAL_SCALAR, "bag")
            from .returned_scalars import returned_scalars
            if returned_scalars(left, right, bound, originals):
                return self._input_proof(Method.RETURNED_SCALARS, "bag")
            if before.semantic_mode is None and guarded_logical_bags(left, right, bound):
                return self._input_proof(Method.BAG, "bag", rule="guarded_logical_bags")
        return None

    def prove_layout(self) -> Proof | None:
        """Check whole-plan transformations, then try independent aggregate arms."""
        from .projection_congruence import projection_match, reassociated_union_observation
        roots, bound = self.roots, self.row_bound
        # A floating reduction can have several possible results even
        # when both plans are identical. Its full signature preserves
        # the visit, peer and merge choices. Match those choices even
        # with an unchanged layout before trying independent schedules.
        has_schedule = any(
            isinstance(n, Aggregate) and (n.uses_floating_schedule or n.has_floating_keys(roots[0].schemas[n.input]))
            for n in roots[0].snapshot.plan.nodes
        )
        match = projection_match(*roots, require_layout_change=not has_schedule)
        if match is not None:
            return self._root_proof(Method.PROJECTION, match.observation, match.check)
        match = projection_match(*roots, require_layout_change=False, expand_top_sort=True, row_bound=bound)
        if match is not None:
            return self._root_proof(Method.SORT_LIMIT, match.observation, match.check)

        from .group_order import matching_group_orders
        if match := matching_group_orders(*roots, bound):
            return self._root_proof(Method.PROJECTION, match.observation, match.check)

        from .group_padding import grouped_padding_match
        if match := grouped_padding_match(*roots, bound):
            return self._root_proof(Method.PROJECTION, match.observation, match.check)

        from .logical_union import filtered_union_match
        if match := filtered_union_match(*roots):
            return self._root_proof(Method.PROJECTION, match.observation, match.check)

        from .semijoin_containment import semijoin_match
        if match := semijoin_match(*roots):
            return self._root_proof(Method.BAG, match.observation, match.check)

        from .lookup_reduction import matching_lookup_reductions
        if self.can_lift_bag_proof and matching_lookup_reductions(*self.inputs, bound):
            return self._input_proof(Method.LOOKUP_REDUCTION, "bag")

        if self.can_lift_bag_proof:
            if has_schedule:
                from .double_reductions import private_distinct_visits
                if check := private_distinct_visits(*self.inputs, bound):
                    return self._input_proof(Method.DISTINCT_REDUCTION, "bag", children=(check,))
            from .key_average import matching_key_averages
            if matching_key_averages(*self.inputs, bound):
                return self._input_proof(Method.KEY_AVERAGE, "bag")
            from .product_reduction import product_reduction_observation
            result = product_reduction_observation(*self.inputs, bound)
            if result is not None:
                return self._input_proof(Method.PRODUCT_REDUCTION, result)
            result = reassociated_union_observation(*self.inputs)
            if result is not None:
                return self._input_proof(Method.UNION, result)

        from .shared_subtrees import shared_subtree_observation
        result = shared_subtree_observation(*roots, bound)
        if result is not None:
            return self._root_proof(Method.SHARED_SUBTREE, result)

        from .subquery_congruence import grouped_boolean_observation
        result = grouped_boolean_observation(*roots, bound)
        if result is not None:
            return self._root_proof(Method.SUBQUERY_GROUP, result)

        from .physical_congruence import logical_concat_observation
        checked = logical_concat_observation(*roots, bound)
        if checked is not None:
            return self._root_proof(Method.CHECKED_CONCAT, checked[0])
        if self.terminals is None:
            from .reduction_projection import leading_key_projection
            if leading_key_projection(roots, bound, require_all=True):
                return self._root_proof(Method.REDUCTION_PROJECTION, "sequence")
        if self.terminals is None and roots[0].snapshot.semantic_mode == BINARY64_SEMANTIC_MODE:
            from .terminal_order import stable_average_union_observation
            result = stable_average_union_observation(*roots, bound)
            if result is not None:
                return self._root_proof(Method.BAG, result)

        if not self.can_lift_bag_proof:
            return None
        from .split_aggregate import split_aggregate_observation, split_reduction_visits
        result = split_aggregate_observation(*self.inputs, bound)
        if proof := self._input_proof(Method.SPLIT_AGGREGATE, result):
            return proof
        if check := split_reduction_visits(*self.inputs, bound):
            return self._input_proof(Method.SPLIT_VISITS, "bag", children=(check,))
        if (self.terminals is None and self.ordered and roots[0].snapshot.semantic_mode == BINARY64_SEMANTIC_MODE
                and any(isinstance(n, Aggregate) and n.phase == "final"
                        for side in self.roots for n in side.snapshot.plan.nodes)
                and (pages := matching_integer_orders(self.roots))):
            if check := split_reduction_visits(pages[0].bag, pages[1].bag, bound):
                matched = step("split_bag_with_order_keys", (check,), keys=len(pages[0].order))
                return self._ordered_proof(Method.SPLIT_VISITS, matched, pages[0])
        # Defer the second orientation until the usual fast paths miss.
        return self._prove_directed_bags(reverse=True)

    def guard_reduction(self) -> GuardReduction | None:
        """Check the original observation and any terminal before reducing a guard query."""
        if self.input_order or self._input_proof(Method.GUARDED, "bag") is None:
            return None
        from . import global_scalar, keyed_scalar, returned_scalars
        originals = tuple(root.snapshot for root in self.roots)
        return (global_scalar.guard_reduction(*self.inputs, self.row_bound, originals)
                or keyed_scalar.guard_reduction(*self.inputs, self.row_bound, originals)
                or returned_scalars.guard_reduction(*self.inputs, self.row_bound, originals))

    def guarded_result(self, exclusions: list[MismatchBranch]) -> bool:
        """Check the same original observation at the full and diagnostic bounds."""
        if not exclusions or not self.can_lift_bag_proof:
            return False
        originals = tuple(root.snapshot for root in self.roots)
        if not self.input_order and _guarded_inputs(*self.inputs, self.row_bound, originals, exclusions):
            return True
        if self.terminals is None and all(e.scalar_guard is not None for e in exclusions):
            if pages := matching_lookup_orders(self.roots):
                from .keyed_scalar import guarded_keyed_scalar
                return guarded_keyed_scalar(pages[0].bag, pages[1].bag, self.row_bound, originals, exclusions)
        return False

    def in_domain_method(
        self,
        families: tuple[RelationFamily, RelationFamily],
        exclusions: list[MismatchBranch],
        ordered: bool,
    ) -> Method | None:
        """Return a method only for the already evaluated, in-domain inputs.

        A nested scalar guard depends on its invocation. A matched guard
        covers only unconsumed failures. Neither proves a producer total.
        """
        left, right = self.inputs
        if not self.can_lift_bag_proof or left.snapshot.stage_graph is not None or right.snapshot.stage_graph is not None:
            return None
        if ordered == self.input_order and self.guarded_result(exclusions):
            return Method.GUARDED

        # The complete evaluations retain the type, aggregate headroom and
        # resource checks. The algebra alone cannot discharge query errors.
        if any(o.error != smt.FALSE for family in families for o in family.outcomes):
            return None
        from .logical_congruence import proven_observation
        result = proven_observation(left.snapshot, right.snapshot)
        if result == "sequence" or (result == "bag" and not ordered):
            return Method.BAG
        return None
