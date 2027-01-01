UNITTEST()

SRCS(decimal_shuffle_ut.cpp)

PEERDIR(
    ydb/library/formats/arrow/hash
    ydb/library/yql/dq/runtime
    yql/essentials/public/udf/service/exception_policy
    yql/essentials/sql/pg_dummy
)

SIZE(SMALL)

YQL_LAST_ABI_VERSION()

END()
