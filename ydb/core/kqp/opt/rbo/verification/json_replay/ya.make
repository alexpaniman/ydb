PROGRAM(kqp_rbo_json_replay)

SRCS(
    main.cpp
)

PEERDIR(
    ydb/core/formats/arrow/accessor/plain
    ydb/core/formats/arrow/accessor/sub_columns
    yql/essentials/minikql/computation
    yql/essentials/minikql/jsonpath
    yql/essentials/public/udf/service/exception_policy
    yql/essentials/sql/pg_dummy
    yql/essentials/types/binary_json
)

YQL_LAST_ABI_VERSION()

END()
