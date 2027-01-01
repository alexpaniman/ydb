PY3_PROGRAM(kqp_rbo_verify)

PY_SRCS(
    __main__.py
)

# Match the imports used by python3 -m native_adapter. This target only
# needs one copy of each module, under its standalone package name.
SRCDIR(ydb/core/kqp/opt/rbo/verification)
INCLUDE(${ARCADIA_ROOT}/ydb/core/kqp/opt/rbo/verification/verifier_sources.inc)

PY_SRCS(
    TOP_LEVEL
    ${RBO_VERIFIER_PY_SOURCES}
    native_adapter/__init__.py
    native_adapter/annotations.py
    native_adapter/archive.py
    native_adapter/cbo.py
    native_adapter/cli.py
    native_adapter/concat_csv.py
    native_adapter/constant_context.py
    native_adapter/contracts.py
    native_adapter/decimal_states.py
    native_adapter/endpoints.py
    native_adapter/group_csv.py
    native_adapter/inventory.py
    native_adapter/json_example.py
    native_adapter/lookup.py
    native_adapter/lower.py
    native_adapter/moment_csv.py
    native_adapter/olap_predicates.py
    native_adapter/reads.py
    native_adapter/reannotation.py
    native_adapter/relational.py
    native_adapter/routes.py
    native_adapter/scalar_csv.py
    native_adapter/scalar_demand.py
    native_adapter/scalar_diagnostic.py
    native_adapter/scalar_timing.py
    native_adapter/scalars.py
    native_adapter/source_csv.py
    native_adapter/source_profile.py
    native_adapter/storage.py
    native_adapter/subplans.py
    native_adapter/table_parameters.py
    native_adapter/udfs.py
    native_adapter/verify_corpus.py
    native_adapter/window_context.py
    native_adapter/window_partition.py
    offline/__init__.py
    offline/corpus.py
)

END()
