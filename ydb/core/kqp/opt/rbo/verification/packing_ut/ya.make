UNITTEST()

SRCS(stable_pickle_ut.cpp)

PEERDIR(
    yql/essentials/minikql
    yql/essentials/minikql/computation
    yql/essentials/public/decimal
    yql/essentials/public/udf/service/exception_policy
    yql/essentials/sql/pg_dummy
)

SIZE(SMALL)

YQL_LAST_ABI_VERSION()

END()
