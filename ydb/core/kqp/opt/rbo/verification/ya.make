PY3_LIBRARY()

INCLUDE(${ARCADIA_ROOT}/ydb/core/kqp/opt/rbo/verification/verifier_sources.inc)

PY_SRCS(
    rbo_verifier/__main__.py
    ${RBO_VERIFIER_PY_SOURCES}
)

END()

RECURSE_FOR_TESTS(
    benchmark_policy/ut
    benchmark_ut
    bisect_ut
    confirmation_ut
    cpp_ut
    inspect_ut
    integration_ut
    native_cpp_ut
    packing_ut
    prefix_capture/ut
    replay_ut
    routing_ut
    ut
)

RECURSE(
    bin
    bisect_bin
    confirm_bin
    confirmation
    inspect_bin
    inspector
    prefix_capture
    prefix_capture/bin
    replay
    replay_bin
    tools
)
