PY3TEST()

SIZE(MEDIUM)

# The larger SMT test modules can take several seconds each to lint.
# Use smaller batches within the standard one-minute Flake8 limit.
SET(FLAKE8_FILE_PROCESSING_TIME 5)

# Keep the solver-backed tests within the medium suite's ten-minute limit.
FORK_SUBTESTS()
SPLIT_FACTOR(4)

TEST_SRCS(
    test_average_limits.py
    test_cardinality_projection.py
    test_checked_concat.py
    test_cli_budget.py
    test_double_average.py
    test_double_distinct.py
    test_double_reduction.py
    test_double_split.py
    test_full_join.py
    test_integral_average.py
    test_integral_variance.py
    test_ir.py
    test_analysis.py
    test_join.py
    test_mark_join.py
    test_key_average.py
    test_logical_congruence.py
    test_lookup_reduction.py
    test_row_cardinality.py
    test_row_lifting.py
    test_physical_congruence.py
    test_proof_contract.py
    test_product_reduction.py
    test_scalar_visits.py
    test_projection_congruence.py
    test_key_only_aggregate.py
    test_logical_reductions.py
    test_decimal.py
    test_decimal_probe.py
    test_dependent_domain.py
    test_distinct_aliases.py
    test_diagnostics.py
    test_encoding_strategies.py
    test_endpoint_bag_probe.py
    test_endpoint_probe.py
    test_limit.py
    test_lateral_expansion.py
    test_logical_reference.py
    test_observation.py
    test_olap_filter.py
    test_operations.py
    test_project_error.py
    test_sort.py
    test_scalar.py
    test_shared_subtrees.py
    test_parameters.py
    test_list_parameters.py
    test_point_lookup.py
    test_unique_constraints.py
    test_list_lookup_joint.py
    test_sql_in.py
    test_stage_compaction.py
    test_stage_ports.py
    test_stagegraph_reference.py
    test_string_order.py
    test_string_proof.py
    test_subplans.py
    test_union_all_variadic.py
    test_schedule_proofs.py
    test_smt.py
    test_solver.py
    test_stable_pickle.py
    test_temporal.py
    test_terminal_order.py
    test_type_catalog.py
    test_verify.py
    test_window_avg.py
    test_window_rank.py
    test_window_rows.py
    test_window_sum.py
)

PEERDIR(
    ydb/core/kqp/opt/rbo/verification
    ydb/core/kqp/opt/rbo/verification/inspector
    ydb/core/kqp/opt/rbo/verification/replay
)

DEPENDS(
    contrib/tools/z3
)

END()
