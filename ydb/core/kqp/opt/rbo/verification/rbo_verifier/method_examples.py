"""Review pointers for --explain and the catalog. No proof imports this module."""

from dataclasses import dataclass
from types import MappingProxyType

from .methods import Method, ReportMethod, WitnessMethod


@dataclass(frozen=True, slots=True)
class Example:
    heading: str
    module: str
    test: str

    @property
    def anchor(self) -> str:
        return self.heading.lower().replace(" ", "-")

    @property
    def path(self) -> str:
        return self.module.replace(".", "/") + ".py"

    @property
    def command(self) -> str:
        # The core and adapter tests have different package prefixes.
        return f"python3 dev.py --suite all --require-solver --filter '*{self.module}.*.{self.test}'"


# Follow the order of methods.py. Each test illustrates the rule or a required premise.
EXAMPLES = MappingProxyType({
    Method.BAG.code: Example(
        "Logical bag signatures", "ut.test_logical_congruence",
        "test_early_bag_proof_preserves_error_and_multiplicity_checks",
    ),
    Method.PROJECTION.code: Example(
        "Auditing predicate and lookup proofs", "ut.test_projection_congruence",
        "test_checked_field_demand_is_paired_at_the_original_site",
    ),
    Method.SORT_LIMIT.code: Example(
        "Expanding a top sort", "ut.test_projection_congruence",
        "test_logical_top_sort_is_one_private_sort_and_one_ordered_limit",
    ),
    Method.UNION.code: Example(
        "Reassociating logical UNION ALL", "ut.test_projection_congruence",
        "test_private_union_preserves_input_order_and_composes_field_maps",
    ),
    Method.SHARED_SUBTREE.code: Example(
        "Replaying shared subtrees", "ut.test_shared_subtrees",
        "test_deeply_shared_union_uses_the_captured_ports",
    ),
    Method.DOMAIN.code: Example(
        "Removing a DISTINCT lookup domain", "ut.test_dependent_domain",
        "test_domain_proof_without_an_explicit_order",
    ),
    Method.CHECKED_FILTER.code: Example(
        "Checking join order under a scalar filter", "native_adapter.tests.test_scalar_demand",
        "test_order_and_limit_must_match_for_a_sequence_proof",
    ),
    Method.MEMBERSHIP.code: Example(
        "Matching scalar errors inside membership tests", "ut.test_physical_congruence",
        "test_logical_membership_requires_the_same_scalar_error_and_success_domains",
    ),
    Method.KEYED_SCALAR.code: Example(
        "Unread groups in a correlated scalar", "native_adapter.tests.test_keyed_scalar",
        "test_domain_reaches_every_group_including_null_keys",
    ),
    Method.GLOBAL_SCALAR.code: Example(
        "Bounding the rows needed for an unread global scalar", "native_adapter.tests.test_scalar_demand",
        "test_large_proof_requires_a_probe_for_every_failing_lookup",
    ),
    Method.RETURNED_SCALARS.code: Example(
        "Several scalars in one result row", "native_adapter.tests.test_returned_scalars",
        "test_complete_result_and_both_lookup_errors",
    ),
    Method.SUBQUERY_GROUP.code: Example(
        "Correlated aggregate and existence predicates", "ut.test_logical_congruence",
        "test_equivalent_membership_bags_at_all_consumers_of_a_shared_filter",
    ),
    Method.GUARDED.code: Example(
        "Keeping every unresolved scalar guard", "ut.test_physical_congruence",
        "test_guarded_bag_proof_keeps_exclusions_and_checks_the_counted_rows",
    ),
    Method.SCAN_REDUCTION.code: Example(
        "Matching one scan", "native_adapter.tests.test_group_csv",
        "test_decimal_mean_preserves_order_on_one_scan_and_requires_a_representable_count",
    ),
    Method.REDUCTION_PROJECTION.code: Example(
        "Outputs independent of rounding", "ut.test_logical_congruence",
        "test_split_projection_retains_top_count_but_not_rounded_average",
    ),
    Method.LOOKUP_REDUCTION.code: Example(
        "Matching visits through logical lookups", "ut.test_lookup_reduction",
        "test_domain_expansion_preserves_only_the_requested_keys",
    ),
    Method.KEY_AVERAGE.code: Example(
        "Averaging a grouping key", "ut.test_key_average",
        "test_limit_applies_to_the_complete_input",
    ),
    Method.PRODUCT_REDUCTION.code: Example(
        "Filtered products feeding logical aggregates", "ut.test_product_reduction",
        "test_both_directions_including_two_unique_sides",
    ),
    Method.DISTINCT_REDUCTION.code: Example(
        "Operation traces for a private DISTINCT", "ut.test_double_distinct",
        "test_expanded_visit_preserves_joint_operation_trees",
    ),
    Method.SPLIT_AGGREGATE.code: Example(
        "Logical aggregates split across UNION ALL", "ut.test_logical_congruence",
        "test_split_aggregate_matches_explicit_empty_nullable_and_duplicate_rows",
    ),
    Method.SPLIT_VISITS.code: Example(
        "Independent reduction trees across a logical split", "ut.test_double_split",
        "test_ordinary_trees_cannot_be_split_into_independent_visits",
    ),
    Method.CHECKED_CONCAT.code: Example(
        "Concatenation in a logical result", "ut.test_checked_concat",
        "test_logical_concat_through_filter_reordering_and_top_requires_each_input_tuple",
    ),
    Method.ARCHIVE_IDENTITY.code: Example(
        "Native archive evidence", "ut.test_row_lifting",
        "test_native_identity_still_proves_both_observations",
    ),
    Method.NATIVE_EXPRESSION.code: Example(
        "Native archive evidence", "native_adapter.tests.test_adapter",
        "test_unstaged_join_context_requires_a_native_certificate",
    ),
    Method.GROUPED_JOIN.code: Example(
        "Unstaged CBO joins", "native_adapter.tests.test_window_context",
        "test_exact_same_reduction_can_be_replayed_before_both_join_algorithms",
    ),
    Method.WINDOW.code: Example(
        "Identical logical window operations", "native_adapter.tests.test_window_context",
        "test_filtered_top_replays_occurrences_and_slice",
    ),
    Method.WINDOW_COUNT_ORDER.code: Example(
        "Counting ordered window rows", "native_adapter.tests.test_window_context",
        "test_count_frame_requires_identifiable_positions_only_for_rows",
    ),
    Method.PARTITION.code: Example(
        "Whole-partition expansion", "native_adapter.tests.test_window_context",
        "test_partition_cap_applies_to_expansion_and_join_assignment",
    ),
    Method.SCALAR_PRODUCT.code: Example(
        "Whole-partition expansion", "native_adapter.tests.test_window_context",
        "test_pruning_a_scalar_product_rechecks_the_downstream_reduction",
    ),
    Method.PHYSICAL.code: Example(
        "Routed native aggregate endpoints", "ut.test_logical_reductions",
        "test_explicit_and_structural_results_agree_on_tiny_inputs",
    ),
    Method.BUFFERED_SCALAR.code: Example(
        "Using a common failure across buffered results", "ut.test_physical_congruence",
        "test_returned_scalar_checks_the_value_cardinality_and_demand",
    ),
    Method.SINGLE_ROW_BAG.code: Example(
        "One-row SMT for DISTINCT and LIMIT", "ut.test_row_lifting",
        "test_equivalent_and_changed_filters_through_distinct_and_take",
    ),
    Method.SINGLE_ROW_ORDERED.code: Example(
        "One-row SMT for DISTINCT and LIMIT", "ut.test_row_lifting",
        "test_order_changes_need_two_rows",
    ),
    Method.JOIN_SUPPORT.code: Example(
        "Two rows per table for logical joins", "ut.test_join_lifting",
        "test_one_match_can_hide_a_lost_duplicate",
    ),

    ReportMethod.SMT.code: Example(
        "Following an explicit comparison", "ut.test_proof_contract",
        "test_expanded_mismatch_agrees_with_the_factored_boolean_formula",
    ),
    ReportMethod.CHAIN.code: Example(
        "Composing a proof chain", "ut.test_cli_budget",
        "test_native_chain_composes_only_the_same_domain_observation_and_plan_bytes",
    ),
    ReportMethod.GROUP_INPUTS.code: Example(
        "Matching logical reduction schedules", "native_adapter.tests.test_group_csv",
        "test_visible_key_average_compares_bags_and_aggregate_arguments",
    ),
    ReportMethod.REDUCTION_SCHEDULES.code: Example(
        "Matching logical reduction schedules", "native_adapter.tests.test_group_csv",
        "test_schedule_equality_stays_conditional_and_allows_duplicate_traits",
    ),
    ReportMethod.SHARED_REPLAY.code: Example(
        "Replaying shared subtrees", "ut.test_shared_subtrees",
        "test_one_way_replay_keeps_the_original_observation_and_direction",
    ),
    ReportMethod.PHYSICAL_PROJECTION.code: Example(
        "Outputs independent of rounding", "ut.test_endpoint_probe",
        "test_projected_counts_use_the_original_bound_and_routing",
    ),
    ReportMethod.KEYED_DEMAND.code: Example(
        "Comparing scalar timing hypotheses", "native_adapter.tests.test_keyed_scalar",
        "test_unrelated_groups_require_explicit_timing",
    ),
    ReportMethod.SCALAR_DEMAND.code: Example(
        "Comparing scalar timing hypotheses", "native_adapter.tests.test_scalar_demand",
        "test_returned_scalar_with_independent_probe_needs_a_timing_contract",
    ),
    ReportMethod.TIMING_SMT.code: Example(
        "Comparing scalar timing hypotheses", "native_adapter.tests.test_scalar_demand",
        "test_direct_smt_checks_both_branches",
    ),
    ReportMethod.GUARD_CARDINALITY.code: Example(
        "Searching for a scalar failure", "native_adapter.tests.test_scalar_demand",
        "test_one_lookup_row_needs_no_solver",
    ),
    ReportMethod.GUARD_MATCH.code: Example(
        "Searching for a scalar failure", "ut.test_physical_congruence",
        "test_scalar_inside_membership_matches_failure_domain_and_success_rows",
    ),

    WitnessMethod.FUNCTION_INDEPENDENT.code: Example(
        "Checking a witness with abstract functions", "ut.test_string_proof",
        "test_concat_replay_checks_outer_failure_and_keeps_inner_exclusions",
    ),
    WitnessMethod.SCALAR_SEPARATION.code: Example(
        "Separating results with an optional scalar error", "native_adapter.tests.test_scalar_demand",
        "test_one_optional_failure_with_disjoint_successful_results",
    ),
    WitnessMethod.DISJOINT_OUTCOMES.code: Example(
        "Checking a witness with abstract functions", "ut.test_schedule_proofs",
        "test_binary64_witness_needs_disjoint_nonempty_languages",
    ),
    WitnessMethod.BINARY64_GROUND.code: Example(
        "Checking a witness with abstract functions", "ut.test_schedule_proofs",
        "test_fractional_replay_exposes_a_rounding_change",
    ),
})
