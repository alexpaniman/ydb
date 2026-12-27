#include <ydb/core/client/minikql_compile/mkql_compile_service.h>
#include <ydb/core/kqp/common/kqp.h>
#include <ydb/core/kqp/common/kqp_yql.h>
#include <ydb/core/kqp/gateway/kqp_metadata_loader.h>
#include <ydb/core/kqp/host/kqp_host.h>
#include <ydb/core/kqp/opt/rbo/verification/semantic_snapshot.h>
#include <ydb/core/kqp/ut/common/kqp_ut_common.h>

#include <yql/essentials/core/services/mounts/yql_mounts.h>
#include <yql/essentials/providers/common/provider/yql_provider.h>
#include <yql/essentials/public/langver/yql_langver.h>

#include <library/cpp/json/json_reader.h>
#include <library/cpp/json/json_writer.h>
#include <library/cpp/testing/common/env.h>
#include <library/cpp/testing/unittest/registar.h>

#include <util/folder/tempdir.h>
#include <util/stream/file.h>
#include <util/string/subst.h>
#include <util/system/shellcommand.h>

#include <mutex>
#include <optional>
#include <regex>
#include <string>

namespace NKikimr::NKqp {
namespace {

constexpr const char* TestCluster = "local_ut";
constexpr const char* HermeticSolverTarget = "contrib/tools/z3/z3";

TString HermeticSolver() {
    return BinaryPath(HermeticSolverTarget);
}

class TRecordingSemanticSnapshotSink final : public IRBOSemanticSnapshotSink {
public:
    explicit TRecordingSemanticSnapshotSink(
        std::optional<ui64> transformationPrefixTarget = std::nullopt, TString stage = {}, bool native = false)
        : TransformationPrefixTarget(transformationPrefixTarget)
        , Stage(std::move(stage))
        , Native(native)
    {
    }

    void OnSemanticSnapshot(TRBOSemanticSnapshotBoundaryResultV1 result) override {
        std::lock_guard guard(Mutex);
        Results.push_back(std::move(result));
    }

    std::optional<ui64> GetTransformationPrefixTarget() const override {
        return TransformationPrefixTarget;
    }

    TString GetTransformationStageTarget() const override {
        return Stage;
    }

    bool CaptureNativeStructure() const override {
        return Native;
    }

    TVector<TRBOSemanticSnapshotBoundaryResultV1> Extract() {
        std::lock_guard guard(Mutex);
        return std::move(Results);
    }

private:
    const std::optional<ui64> TransformationPrefixTarget;
    const TString Stage;
    const bool Native;
    std::mutex Mutex;
    TVector<TRBOSemanticSnapshotBoundaryResultV1> Results;
};

TIntrusivePtr<IKqpGateway> MakeGateway(Tests::TServer& server) {
    auto counters = MakeIntrusive<TKqpRequestCounters>();
    counters->Counters = new TKqpCounters(server.GetRuntime()->GetAppData(0).Counters);
    counters->TxProxyMon = new NTxProxy::TTxProxyMon(server.GetRuntime()->GetAppData(0).Counters);
    auto loader = std::make_shared<TKqpTableMetadataLoader>(
        TestCluster,
        server.GetRuntime()->GetAnyNodeActorSystem(),
        TIntrusivePtr<NYql::TKikimrConfiguration>(),
        false);
    loader->EnableColumnShardLayoutCapture();
    return CreateKikimrIcGateway(
        TestCluster,
        NKikimrKqp::QUERY_TYPE_SQL_GENERIC_QUERY,
        "/Root",
        "/Root",
        std::move(loader),
        server.GetRuntime()->GetAnyNodeActorSystem(),
        server.GetRuntime()->GetNodeId(0),
        counters,
        server.GetSettings().AppConfig->GetQueryServiceConfig());
}

NYql::TKikimrConfiguration::TPtr MakeConfiguration() {
    auto config = MakeIntrusive<NYql::TKikimrConfiguration>();
    const auto defaultsData = NResource::Find("kqp_default_settings.txt");
    TStringInput defaultsStream(defaultsData);
    NKikimrKqp::TKqpDefaultSettings defaults;
    UNIT_ASSERT(TryParseFromTextFormat(defaultsStream, defaults));
    config->Init(
        defaults.GetDefaultSettings(),
        TestCluster,
        TVector<NKikimrKqp::TKqpSetting>{},
        true);
    config->SetEnableNewRBO(true);
    config->SetEnableFallbackToYqlOptimizer(false);
    config->SetEnableFallbackOnRowTables(false);
    config->SetAllowOlapDataQuery(true);
    config->SetBackportMode(NKikimrConfig::TTableServiceConfig_EBackportMode_All);
    config->SetDefaultLangVer(NYql::GetMaxLangVersion());
    config->_ResultRowsLimit.Clear();
    return config;
}

TIntrusivePtr<IKqpHost> MakeHost(
    Tests::TServer& server,
    NYql::IModuleResolver::TPtr moduleResolver,
    std::shared_ptr<IRBOSemanticSnapshotSink> sink)
{
    return CreateKqpHost(
        MakeGateway(server),
        TestCluster,
        "/Root",
        MakeConfiguration(),
        std::move(moduleResolver),
        std::nullopt,
        nullptr,
        nullptr,
        server.GetSettings().AppConfig->GetQueryServiceConfig(),
        {},
        server.GetFunctionRegistry(),
        true,  // keepConfigChanges: preserve the cleared result-row cap.
        false, // isInternalCall
        nullptr,
        server.GetRuntime()->GetAnyNodeActorSystem(),
        nullptr,
        nullptr,
        false,
        {},
        std::move(sink));
}

NJson::TJsonValue ParseSnapshot(const TRBOSemanticSnapshotBoundaryResultV1& result) {
    UNIT_ASSERT_C(result.IsSupported(), result.UnsupportedReason);
    NJson::TJsonValue snapshot;
    UNIT_ASSERT_C(NJson::ReadJsonTree(result.Json, &snapshot, true), result.Json);
    return snapshot;
}

TVector<const NJson::TJsonValue*> PlanNodes(
    const NJson::TJsonValue& snapshot,
    const TString& op)
{
    TVector<const NJson::TJsonValue*> matches;
    for (const auto& node : snapshot["plan"]["nodes"].GetArraySafe()) {
        if (node["op"].GetStringSafe() == op) {
            matches.push_back(&node);
        }
    }
    return matches;
}

const NJson::TJsonValue& OnlyPlanNode(
    const NJson::TJsonValue& snapshot,
    const TString& op)
{
    const auto matches = PlanNodes(snapshot, op);
    UNIT_ASSERT_VALUES_EQUAL_C(matches.size(), 1, op);
    return *matches.front();
}

const NJson::TJsonValue& PlanNode(
    const NJson::TJsonValue& snapshot,
    const TString& id)
{
    const NJson::TJsonValue* match = nullptr;
    for (const auto& node : snapshot["plan"]["nodes"].GetArraySafe()) {
        if (node["id"].GetStringSafe() == id) {
            UNIT_ASSERT_C(!match, id);
            match = &node;
        }
    }
    UNIT_ASSERT_C(match, id);
    return *match;
}

// Snapshots use plan-local IU numbers. Resolve physical names only via
// actual scan bindings and direct aliases, never by assuming a label or ID.
TString SourceColumn(const NJson::TJsonValue& snapshot, const TString& id) {
    THashMap<TString, TString> names;
    for (const auto& node : snapshot["plan"]["nodes"].GetArraySafe()) {
        const auto& op = node["op"].GetStringSafe();
        if (op == "scan") {
            for (const auto* key : {"columns", "predicate_columns"}) {
                if (node[key].IsArray()) {
                    for (const auto& col : node[key].GetArraySafe()) {
                        names[col["output"].GetStringSafe()] = col["source"].GetStringSafe();
                    }
                }
            }
        } else if (op == "project") {
            const auto prior = names;
            for (const auto& col : node["columns"].GetArraySafe()) {
                const auto& expr = col["expression"];
                const auto output = col["output"].GetStringSafe();
                names.erase(output);
                if (expr["kind"].GetStringSafe() == "column") {
                    if (const auto* source = prior.FindPtr(expr["column"].GetStringSafe())) {
                        names.emplace(output, *source);
                    }
                }
            }
        }
    }
    UNIT_ASSERT_C(names.contains(id), id << " has no direct storage binding");
    return names.at(id);
}

// Main implements a whole-partition window as a grouped aggregate
// joined back with NULL-equal partition keys. Check both phases and
// their actual dataflow without relying on generated column labels.
void AssertPartitionAggregate(const NJson::TJsonValue& plan, TStringBuf function, const TVector<TString>& partition) {
    const NJson::TJsonValue* result = nullptr;
    for (const auto* group : PlanNodes(plan, "aggregate")) {
        const auto& keys = (*group)["keys"].GetArraySafe();
        if ((*group)["phase"].GetStringSafe() == "final" && keys.size() == partition.size() &&
            (*group)["aggregates"][0]["function"].GetStringSafe() == function)
        {
            UNIT_ASSERT(!result);
            result = group;
        }
    }
    UNIT_ASSERT(result);
    const auto& partial = PlanNode(plan, (*result)["input"].GetStringSafe());
    UNIT_ASSERT_VALUES_EQUAL(partial["op"].GetStringSafe(), "aggregate");
    UNIT_ASSERT_VALUES_EQUAL(partial["phase"].GetStringSafe(), "intermediate");
    UNIT_ASSERT_VALUES_EQUAL(partial["keys"], (*result)["keys"]);
    UNIT_ASSERT_VALUES_EQUAL(partial["aggregates"][0]["function"].GetStringSafe(), function);
    const auto& trait = (*result)["aggregates"][0];
    UNIT_ASSERT_VALUES_EQUAL(trait["input"], partial["aggregates"][0]["output"]);
    UNIT_ASSERT_VALUES_EQUAL(trait["type"].GetStringSafe(), "Decimal(35,2)");
    UNIT_ASSERT(trait["nullable"].GetBooleanSafe());
    THashSet<TString> grouping;
    for (size_t i = 0; i < partition.size(); ++i) {
        const auto& id = (*result)["keys"][i].GetStringSafe();
        UNIT_ASSERT_VALUES_EQUAL(SourceColumn(plan, id), partition[i]);
        UNIT_ASSERT(grouping.insert(id).second);
    }
    size_t matches = 0;
    for (const auto* join : PlanNodes(plan, "join")) {
        if ((*join)["right"] != (*result)["id"]) {
            continue;
        }
        ++matches;
        UNIT_ASSERT_VALUES_EQUAL((*join)["kind"].GetStringSafe(), "inner");
        for (const auto& key : (*join)["keys"].GetArraySafe()) {
            UNIT_ASSERT(key["equal_nulls"].GetBooleanSafe());
            const auto& right = key["right"].GetStringSafe();
            UNIT_ASSERT(grouping.erase(right));
            UNIT_ASSERT_VALUES_EQUAL(SourceColumn(plan, key["left"].GetStringSafe()), SourceColumn(plan, right));
        }
    }
    UNIT_ASSERT_VALUES_EQUAL(matches, 1);
    UNIT_ASSERT(grouping.empty());
    bool shuffled = false;
    for (const auto& edge : plan["stage_graph"]["edges"].GetArraySafe()) {
        shuffled |= edge["kind"].GetStringSafe() == "hash_shuffle" && edge["keys"] == (*result)["keys"];
    }
    UNIT_ASSERT(shuffled);
}

void CollectConjuncts(
    const NJson::TJsonValue& expression,
    TVector<const NJson::TJsonValue*>& conjuncts)
{
    if (expression["kind"].GetStringSafe() != "and") {
        conjuncts.push_back(&expression);
        return;
    }
    for (const auto& argument : expression["args"].GetArraySafe()) {
        CollectConjuncts(argument, conjuncts);
    }
}

const NJson::TJsonValue& UnwrapFilterTruth(
    const NJson::TJsonValue& expression)
{
    UNIT_ASSERT(expression["kind"].IsString());
    if (expression["kind"].GetStringSafe() != "if_present") {
        return expression;
    }

    UNIT_ASSERT_VALUES_EQUAL(expression["type"].GetStringSafe(), "Bool");
    UNIT_ASSERT(!expression["nullable"].GetBooleanSafe());
    const auto& present = expression["present"];
    UNIT_ASSERT_VALUES_EQUAL(present["kind"].GetStringSafe(), "bound");
    UNIT_ASSERT_VALUES_EQUAL(present["depth"].GetUIntegerSafe(), 0);
    const auto& missing = expression["missing"];
    UNIT_ASSERT_VALUES_EQUAL(missing["kind"].GetStringSafe(), "literal");
    UNIT_ASSERT_VALUES_EQUAL(missing["type"].GetStringSafe(), "Bool");
    UNIT_ASSERT(!missing["value"].GetBooleanSafe());
    UNIT_ASSERT(expression["optional"]["kind"].IsString());
    return expression["optional"];
}

void CollectExpressions(
    const NJson::TJsonValue& value,
    TStringBuf kind,
    TVector<const NJson::TJsonValue*>& matches)
{
    if (value.IsMap()) {
        const auto& fields = value.GetMapSafe();
        const auto kindIt = fields.find("kind");
        if (kindIt != fields.end() && kindIt->second.IsString() &&
            kindIt->second.GetStringSafe() == kind)
        {
            matches.push_back(&value);
        }
        for (const auto& [name, field] : fields) {
            Y_UNUSED(name);
            CollectExpressions(field, kind, matches);
        }
    } else if (value.IsArray()) {
        for (const auto& item : value.GetArraySafe()) {
            CollectExpressions(item, kind, matches);
        }
    }
}

void AssertLimit(const NJson::TJsonValue& limit, const TString& phase) {
    UNIT_ASSERT_VALUES_EQUAL(limit["phase"].GetStringSafe(), phase);
    const auto& count = limit["count"];
    UNIT_ASSERT_VALUES_EQUAL(count["kind"].GetStringSafe(), "literal");
    UNIT_ASSERT_VALUES_EQUAL(count["type"].GetStringSafe(), "Uint64");
    UNIT_ASSERT_VALUES_EQUAL(count["value"].GetUIntegerSafe(), 1);
    UNIT_ASSERT(limit["offset"].IsNull());
}

void AssertSort(
    const NJson::TJsonValue& sort,
    const TString& phase,
    bool hasLimit)
{
    UNIT_ASSERT_VALUES_EQUAL(sort["phase"].GetStringSafe(), phase);
    const auto& order = sort["order"].GetArraySafe();
    UNIT_ASSERT_VALUES_EQUAL(order.size(), 2);
    UNIT_ASSERT_VALUES_EQUAL(order[0]["ascending"].GetBooleanSafe(), false);
    UNIT_ASSERT_VALUES_EQUAL(order[0]["nulls_first"].GetBooleanSafe(), false);
    UNIT_ASSERT_VALUES_EQUAL(order[1]["ascending"].GetBooleanSafe(), true);
    UNIT_ASSERT_VALUES_EQUAL(order[1]["nulls_first"].GetBooleanSafe(), true);
    if (!hasLimit) {
        UNIT_ASSERT(sort["limit"].IsNull());
        return;
    }
    const auto& limit = sort["limit"];
    UNIT_ASSERT_VALUES_EQUAL(limit["kind"].GetStringSafe(), "literal");
    UNIT_ASSERT_VALUES_EQUAL(limit["type"].GetStringSafe(), "Uint64");
    UNIT_ASSERT_VALUES_EQUAL(limit["value"].GetUIntegerSafe(), 1);
}

void CreateOrderedColumnTable(TKikimrRunner& kikimr) {
    auto session = kikimr.GetTableClient().CreateSession().GetValueSync().GetSession();
    const auto result = session.ExecuteSchemeQuery(R"(
        CREATE TABLE `/Root/RboOrdered` (
            Id Uint64 NOT NULL,
            A Int64,
            B Int64,
            Payload Uint64,
            PRIMARY KEY (Id)
        ) WITH (STORE = COLUMN);
    )").GetValueSync();
    UNIT_ASSERT_C(result.IsSuccess(), result.GetIssues().ToString());
}

void CreateTextOrderedColumnTable(TKikimrRunner& kikimr) {
    auto session = kikimr.GetTableClient().CreateSession().GetValueSync().GetSession();
    const auto result = session.ExecuteSchemeQuery(R"(
        CREATE TABLE `/Root/RboTextOrdered` (
            Id Uint64 NOT NULL,
            Bytes String,
            Text Utf8,
            PRIMARY KEY (Id)
        ) WITH (STORE = COLUMN);
    )").GetValueSync();
    UNIT_ASSERT_C(result.IsSuccess(), result.GetIssues().ToString());
}

void CreateSqlInColumnTable(TKikimrRunner& kikimr) {
    auto session = kikimr.GetTableClient().CreateSession().GetValueSync().GetSession();
    const auto result = session.ExecuteSchemeQuery(R"(
        CREATE TABLE `/Root/RboSqlIn` (
            Id Uint64 NOT NULL,
            S String,
            N Int64,
            PRIMARY KEY (Id)
        ) WITH (STORE = COLUMN);
    )").GetValueSync();
    UNIT_ASSERT_C(result.IsSuccess(), result.GetIssues().ToString());
}

void CreateRuntimeStringTable(TKikimrRunner& kikimr, ui32 shards = 0) {
    auto session = kikimr.GetTableClient().CreateSession().GetValueSync().GetSession();
    std::string schema = R"(
        CREATE TABLE `/Root/RboRuntimeString` (
            Id Int64 NOT NULL,
            S String,
            PRIMARY KEY (Id)
        ) WITH (STORE = COLUMN)";
    if (shards) {
        schema += ", AUTO_PARTITIONING_MIN_PARTITIONS_COUNT = " + std::to_string(shards);
    }
    schema += ");";
    const auto result = session.ExecuteSchemeQuery(schema).GetValueSync();
    UNIT_ASSERT_C(result.IsSuccess(), result.GetIssues().ToString());
}

void CreateDecimalColumnTable(TKikimrRunner& kikimr) {
    auto session = kikimr.GetTableClient().CreateSession().GetValueSync().GetSession();
    const auto result = session.ExecuteSchemeQuery(R"(
        CREATE TABLE `/Root/RboDecimal` (
            Id Uint64 NOT NULL,
            D Decimal(7, 2),
            PRIMARY KEY (Id)
        ) WITH (STORE = COLUMN);
    )").GetValueSync();
    UNIT_ASSERT_C(result.IsSuccess(), result.GetIssues().ToString());
}

void CreateDateColumnTable(TKikimrRunner& kikimr) {
    auto session = kikimr.GetTableClient().CreateSession().GetValueSync().GetSession();
    const auto result = session.ExecuteSchemeQuery(R"(
        CREATE TABLE `/Root/RboDate` (
            Id Uint64 NOT NULL,
            D Date,
            PRIMARY KEY (Id)
        ) WITH (STORE = COLUMN);
    )").GetValueSync();
    UNIT_ASSERT_C(result.IsSuccess(), result.GetIssues().ToString());
}

void CreateExistsColumnTables(TKikimrRunner& kikimr) {
    auto session = kikimr.GetTableClient().CreateSession().GetValueSync().GetSession();
    const auto result = session.ExecuteSchemeQuery(R"(
        CREATE TABLE `/Root/RboExistsOuter` (
            Id Int64 NOT NULL,
            MatchKey Int64 NOT NULL,
            Payload Int64,
            PRIMARY KEY (Id)
        ) WITH (STORE = COLUMN);

        CREATE TABLE `/Root/RboExistsInner` (
            Id Int64 NOT NULL,
            MatchKey Int64,
            Payload Int64,
            Amount Decimal(7, 2),
            PRIMARY KEY (Id)
        ) WITH (STORE = COLUMN);
    )").GetValueSync();
    UNIT_ASSERT_C(result.IsSuccess(), result.GetIssues().ToString());
}

void CreateStringInColumnTables(TKikimrRunner& kikimr) {
    auto session = kikimr.GetTableClient().CreateSession().GetValueSync().GetSession();
    const auto result = session.ExecuteSchemeQuery(R"(
        CREATE TABLE `/Root/RboStringInOuter` (
            Id Int64 NOT NULL,
            MatchKey String NOT NULL,
            Payload Int64,
            PRIMARY KEY (Id)
        ) WITH (STORE = COLUMN);

        CREATE TABLE `/Root/RboStringInInner` (
            Id Int64 NOT NULL,
            MatchKey String NOT NULL,
            PRIMARY KEY (Id)
        ) WITH (STORE = COLUMN);
    )").GetValueSync();
    UNIT_ASSERT_C(result.IsSuccess(), result.GetIssues().ToString());
}

TKikimrRunner MakeTpcdsRunner(bool enableNewRbo = true, ui32 fixedScanTasks = 0) {
    NKikimrConfig::TAppConfig appConfig;
    auto* service = appConfig.MutableTableServiceConfig();
    service->SetEnableNewRBO(enableNewRbo);
    service->SetEnableFallbackToYqlOptimizer(false);
    service->SetEnableFallbackOnRowTables(false);
    service->SetAllowOlapDataQuery(true);
    service->SetDefaultLangVer(NYql::GetMaxLangVersion());
    service->SetBackportMode(
        NKikimrConfig::TTableServiceConfig_EBackportMode_All);
    TKikimrSettings settings(appConfig);
    if (fixedScanTasks) {
        // Keep the shard assignment stable for tests of local TopSort demand.
        settings.FeatureFlags.SetEnableSeparationComputeActorsFromRead(false);
        auto* aggregation = settings.AppConfig.MutableTableServiceConfig()->MutableAggregationConfig();
        aggregation->SetCSScanThreadsPerNode(fixedScanTasks);
    }
    return TKikimrRunner(settings.SetWithSampleTables(false));
}

void CreateTpcdsColumnTables(TKikimrRunner& kikimr) {
    const TString path = ArcadiaSourceRoot() +
        "/ydb/core/kqp/ut/rbo/data/schema/tpcds.sql";
    std::string schema = TFileInput(path).ReadAll();
    const std::regex table(R"(CREATE TABLE [^\(]+ \([^;]*\))", std::regex::multiline);
    schema = std::regex_replace(
        schema,
        table,
        "$& WITH (STORE = COLUMN, AUTO_PARTITIONING_MIN_PARTITIONS_COUNT = 16);");

    auto session = kikimr.GetTableClient().CreateSession().GetValueSync().GetSession();
    const auto result = session.ExecuteSchemeQuery(TString(schema)).GetValueSync();
    UNIT_ASSERT_C(result.IsSuccess(), result.GetIssues().ToString());
}

TString TpcdsQuery(ui32 queryId) {
    const TString prelude = R"(
$to_decimal = ($x) -> { return cast($x as Decimal(12, 2)); };
$to_decimal_max_precision = ($x) -> { return cast($x as Decimal(35, 2)); };
$round = ($x,$y) -> { return $x; };
PRAGMA TablePathPrefix = '/Root/test/ds';
)";
    return prelude + TFileInput(
        ArcadiaSourceRoot() +
        "/ydb/core/kqp/ut/rbo/data/yql-tpcds/q" +
        ToString(queryId) + ".yql").ReadAll();
}

enum class EVerificationMode {
    SemanticEndpoint,
    SemanticPrefix,
    NativeEndpoint,
    NativePair,
};

NJson::TJsonValue BuildVerificationProblem(
    const TRBOSemanticSnapshotBoundaryResultV1& initial,
    const TRBOSemanticSnapshotBoundaryResultV1& final,
    ui64 timeoutMs = 10'000,
    EVerificationMode mode = EVerificationMode::SemanticEndpoint,
    const TString& query = {})
{
    const bool native = mode == EVerificationMode::NativeEndpoint || mode == EVerificationMode::NativePair;
    auto tempDir = TTempDir::NewTempDir(GetOutputPath().GetPath());
    tempDir.DoNotRemove();
    Cerr << "Verification artifacts: " << tempDir.Path().GetPath() << Endl;
    if (!query.empty()) {
        TFileOutput((tempDir.Path() / "query.sql").GetPath()).Write(query);
    }
    const auto initialPath = tempDir.Path() / "initial.json";
    const auto finalPath = tempDir.Path() / "final.json";
    const auto formulaPath = tempDir.Path() / "problem.smt2";
    TFileOutput(initialPath.GetPath()).Write(native ? initial.NativeStructureJson : initial.Json);
    TFileOutput(finalPath.GetPath()).Write(native ? final.NativeStructureJson : final.Json);

    TShellCommand command(BinaryPath(
        "ydb/core/kqp/opt/rbo/verification/bin/kqp_rbo_verify"));
    if (mode == EVerificationMode::NativeEndpoint) {
        command << "--native-endpoint";
    } else if (mode == EVerificationMode::NativePair) {
        command << "--native";
    }
    command
        << initialPath.GetPath()
        << finalPath.GetPath()
        << "--rows" << "2"
        << "--timeout-ms" << ToString(timeoutMs);
    if (!native) {
        // The native endpoint also checks restricted proofs on a reachable
        // exclusion. Requesting the explicit formula disables that pass.
        command << "--emit-smt" << formulaPath.GetPath();
    }
    if (mode == EVerificationMode::SemanticPrefix) {
        command << "--diagnostic-transformation-prefix";
    } else if (mode == EVerificationMode::NativePair) {
        command << "--diagnostic-observation-snapshot" << initialPath.GetPath();
    }
    command << "--solver" << HermeticSolver();
    command.Run();
    // Admission failures are emitted on stderr with exit code 2.
    const auto& report = command.GetOutput().empty() ? command.GetError() : command.GetOutput();
    TFileOutput((tempDir.Path() / "verdict.json").GetPath()).Write(report);
    TFileOutput((tempDir.Path() / "verifier.stderr").GetPath()).Write(command.GetError());
    UNIT_ASSERT_C(
        command.GetExitCode().Defined(),
        command.GetError() << command.GetOutput());

    NJson::TJsonValue verdict;
    UNIT_ASSERT_C(NJson::ReadJsonTree(report, &verdict, true), report);
    const TString status = verdict["status"].GetStringSafe();
    if (mode == EVerificationMode::NativePair && status == "UNSUPPORTED") {
        UNIT_ASSERT_VALUES_EQUAL_C(command.GetExitCode().GetRef(), 2, report);
        return verdict;
    }
    const int expectedExitCode =
        status == "VERIFIED_BOUNDED"
            ? 0
            : status == "COUNTEREXAMPLE"
                ? 1
                : status == "UNKNOWN"
                    ? 2
                    : -1;
    UNIT_ASSERT_C(expectedExitCode >= 0, command.GetOutput());
    UNIT_ASSERT_VALUES_EQUAL_C(
        command.GetExitCode().GetRef(),
        expectedExitCode,
        command.GetError() << command.GetOutput());
    UNIT_ASSERT_C(native || formulaPath.Exists(), command.GetOutput());
    return verdict;
}

struct TSnapshotPair {
    NJson::TJsonValue Initial;
    NJson::TJsonValue Final;
    NJson::TJsonValue Verdict;
};

TVector<TRBOSemanticSnapshotBoundaryResultV1> CaptureBoundaries(
    TKikimrRunner& kikimr,
    const TString& query,
    bool native,
    const TString& stage = {})
{
    NYql::TExprContext moduleContext;
    NYql::IModuleResolver::TPtr moduleResolver;
    UNIT_ASSERT(NYql::GetYqlDefaultModuleResolver(moduleContext, moduleResolver));

    auto sink = std::make_shared<TRecordingSemanticSnapshotSink>(std::nullopt, stage, native);
    auto host = MakeHost(
        kikimr.GetTestServer(),
        std::move(moduleResolver),
        sink);
    IKqpHost::TPrepareSettings settings;
    settings.YqlSelect = NSQLTranslation::EYqlSelect::Force;
    const auto prepared = kikimr.GetTestServer().GetRuntime()->RunCall([host, query, settings] {
        return host->SyncPrepareDataQuery(query, settings);
    });
    // A requested stage stops preparation as soon as its snapshot is saved.
    UNIT_ASSERT_C(prepared.Success() == stage.empty(), prepared.Issues().ToString());

    auto results = sink->Extract();
    UNIT_ASSERT_VALUES_EQUAL_C(results.size(), 2, prepared.Issues().ToString());
    UNIT_ASSERT(results[0].Boundary == ERBOSemanticSnapshotBoundaryV1::Initial);
    if (stage.empty()) {
        UNIT_ASSERT(results[1].Boundary == ERBOSemanticSnapshotBoundaryV1::Final);
    } else {
        UNIT_ASSERT(results[1].Boundary == ERBOSemanticSnapshotBoundaryV1::TransformationPrefix);
        UNIT_ASSERT_VALUES_EQUAL(results[1].CompletedStage, stage);
    }
    return results;
}

TSnapshotPair CaptureRealHostSnapshotPair(
    TKikimrRunner& kikimr,
    const TString& query)
{
    const auto results = CaptureBoundaries(kikimr, query, false);
    auto initial = ParseSnapshot(results[0]);
    auto final = ParseSnapshot(results[1]);
    UNIT_ASSERT(initial["stage_graph"].IsNull());
    UNIT_ASSERT(final["stage_graph"].IsMap());

    auto verdict = BuildVerificationProblem(results[0], results[1], 10'000, EVerificationMode::SemanticEndpoint, query);
    return {
        .Initial = std::move(initial),
        .Final = std::move(final),
        .Verdict = std::move(verdict),
    };
}

TSnapshotPair VerifyRealHostSnapshotPair(
    TKikimrRunner& kikimr,
    const TString& query)
{
    auto pair = CaptureRealHostSnapshotPair(kikimr, query);
    UNIT_ASSERT_VALUES_EQUAL_C(
        pair.Verdict["status"].GetStringSafe(),
        "VERIFIED_BOUNDED",
        NJson::WriteJson(pair.Verdict, false));
    UNIT_ASSERT_VALUES_EQUAL(pair.Verdict["row_bound"].GetIntegerSafe(), 2);
    UNIT_ASSERT_VALUES_EQUAL(pair.Verdict["task_bound"].GetIntegerSafe(), 2);
    return pair;
}

struct TRuntimeStringDemandObservation {
    bool Success = false;
    TString Issues;
    TVector<TString> Rows;
};

TRuntimeStringDemandObservation ObserveRuntimeStringDemand(
    TKikimrRunner& kikimr,
    const TString& query,
    const std::optional<std::string>& secondValue)
{

    NYdb::TValueBuilder rows;
    rows.BeginList()
        .AddListItem()
            .BeginStruct()
                .AddMember("Id").Int64(1)
                .AddMember("S").OptionalString("present")
            .EndStruct()
        .AddListItem()
            .BeginStruct()
                .AddMember("Id").Int64(4)
                .AddMember("S").OptionalString(secondValue)
            .EndStruct()
        .EndList();
    const auto bulkResult = kikimr.GetTableClient()
        .BulkUpsert("/Root/RboRuntimeString", rows.Build())
        .GetValueSync();
    UNIT_ASSERT_C(
        bulkResult.IsSuccess(),
        bulkResult.GetIssues().ToString());

    auto session = kikimr.GetTableClient()
        .CreateSession()
        .GetValueSync()
        .GetSession();
    const auto prepared =
        session.PrepareDataQuery(query).ExtractValueSync();
    UNIT_ASSERT_C(
        prepared.IsSuccess(),
        prepared.GetIssues().ToString());
    const auto result = prepared.GetQuery().Execute(
        NYdb::NTable::TTxControl::BeginTx().CommitTx())
        .ExtractValueSync();

    TRuntimeStringDemandObservation observation{
        .Success = result.IsSuccess(),
        .Issues = result.GetIssues().ToString(),
    };
    if (result.IsSuccess()) {
        UNIT_ASSERT_VALUES_EQUAL(result.GetResultSets().size(), 1);
        NYdb::TResultSetParser parser(result.GetResultSet(0));
        while (parser.TryNextRow()) {
            observation.Rows.emplace_back(
                parser.ColumnParser("RequiredString").GetString());
        }
    }
    return observation;
}

} // namespace

Y_UNIT_TEST_SUITE(TRBOSemanticSnapshotIntegration) {
    Y_UNIT_TEST(HermeticSolverIsPinned) {
        TShellCommand command(HermeticSolver());
        command << "--version";
        command.Run();
        UNIT_ASSERT_C(
            command.GetExitCode().Defined() && command.GetExitCode().GetRef() == 0,
            command.GetError() << command.GetOutput());
        UNIT_ASSERT_STRING_CONTAINS(command.GetOutput(), "Z3 version 4.16.0");
    }

    Y_UNIT_TEST(RealHostStopsAtNoOpConstantFoldingAtomicCheckpoint) {
        TKikimrRunner kikimr;

        const TString query = R"(--!syntax_v1
                SELECT Key FROM `/Root/KeyValue` LIMIT 1;
            )";
        IKqpHost::TPrepareSettings settings;
        settings.YqlSelect = NSQLTranslation::EYqlSelect::Force;
        auto capture = [&](std::optional<ui64> ordinal, TString stage) {
            NYql::IModuleResolver::TPtr moduleResolver;
            UNIT_ASSERT(NYql::GetYqlDefaultModuleResolverWithContext(moduleResolver));
            auto sink = std::make_shared<TRecordingSemanticSnapshotSink>(ordinal, std::move(stage));
            auto host = MakeHost(kikimr.GetTestServer(), std::move(moduleResolver), sink);
            const auto prepared = kikimr.GetTestServer().GetRuntime()->RunCall([host, query, settings] {
                return host->SyncPrepareDataQuery(query, settings);
            });
            UNIT_ASSERT(!prepared.Success());
            auto captured = sink->Extract();
            UNIT_ASSERT_VALUES_EQUAL_C(captured.size(), 2, prepared.Issues().ToString());
            return captured;
        };
        const auto stage = capture(std::nullopt, "Constant folding stage");
        UNIT_ASSERT(!stage.back().TransformationEvents.empty());
        const auto target = stage.back().TransformationEvents.back().Ordinal;
        const auto results = capture(target, {});
        UNIT_ASSERT(results[0].Boundary == ERBOSemanticSnapshotBoundaryV1::Initial);
        UNIT_ASSERT(
            results[1].Boundary ==
            ERBOSemanticSnapshotBoundaryV1::TransformationPrefix);
        UNIT_ASSERT(results[0].TransformationEvents.empty());
        UNIT_ASSERT_VALUES_EQUAL(results[1].TransformationEvents.size(), target);
        const auto& event = results[1].TransformationEvents.back();
        UNIT_ASSERT_VALUES_EQUAL(event.Ordinal, target);
        UNIT_ASSERT(event.Kind == ERBOTransformationEventKindV1::AtomicStageCommit);
        UNIT_ASSERT_VALUES_EQUAL(event.Stage, "Constant folding stage");
        UNIT_ASSERT_VALUES_EQUAL(event.Name, "Fold constant expressions");

        const auto initial = ParseSnapshot(results[0]);
        const auto prefix = ParseSnapshot(results[1]);
        UNIT_ASSERT(initial["stage_graph"].IsNull());
        UNIT_ASSERT(prefix["stage_graph"].IsNull());
        const auto verdict = BuildVerificationProblem(
            results[0],
            results[1],
            10'000,
            EVerificationMode::SemanticPrefix);
        UNIT_ASSERT_VALUES_EQUAL(
            verdict["status"].GetStringSafe(),
            "VERIFIED_BOUNDED");
        UNIT_ASSERT_VALUES_EQUAL(
            verdict["comparison_scope"].GetStringSafe(),
            "OPTIMIZER_TRANSFORMATION_PREFIX");
    }

    Y_UNIT_TEST(RealHostProducesInitialAndFinalSnapshots) {
        TKikimrRunner kikimr;

        NYql::TExprContext moduleContext;
        NYql::IModuleResolver::TPtr moduleResolver;
        UNIT_ASSERT(NYql::GetYqlDefaultModuleResolver(moduleContext, moduleResolver));

        auto sink = std::make_shared<TRecordingSemanticSnapshotSink>();
        auto host = MakeHost(kikimr.GetTestServer(), std::move(moduleResolver), sink);
        const TString query = R"(--!syntax_v1
                SELECT Key FROM `/Root/KeyValue` LIMIT 1;
            )";
        IKqpHost::TPrepareSettings settings;
        settings.YqlSelect = NSQLTranslation::EYqlSelect::Force;
        const auto prepared = kikimr.GetTestServer().GetRuntime()->RunCall([host, query, settings] {
            return host->SyncPrepareDataQuery(query, settings);
        });
        UNIT_ASSERT_C(prepared.Success(), prepared.Issues().ToString());

        const auto results = sink->Extract();
        UNIT_ASSERT_VALUES_EQUAL(results.size(), 2);
        UNIT_ASSERT(results[0].Boundary == ERBOSemanticSnapshotBoundaryV1::Initial);
        UNIT_ASSERT(results[1].Boundary == ERBOSemanticSnapshotBoundaryV1::Final);
        UNIT_ASSERT(results[0].TransformationEvents.empty());
        UNIT_ASSERT(results[1].TransformationEvents.empty());

        const auto initial = ParseSnapshot(results[0]);
        const auto final = ParseSnapshot(results[1]);
        UNIT_ASSERT_VALUES_EQUAL(initial["format"].GetStringSafe(), "ydb-rbo-semantic-snapshot");
        UNIT_ASSERT_VALUES_EQUAL(final["format"].GetStringSafe(), "ydb-rbo-semantic-snapshot");
        UNIT_ASSERT_VALUES_EQUAL(initial["version"].GetIntegerSafe(), 1);
        UNIT_ASSERT_VALUES_EQUAL(final["version"].GetIntegerSafe(), 1);
        UNIT_ASSERT(initial["stage_graph"].IsNull());
        UNIT_ASSERT(final["stage_graph"].IsMap());

        const auto& initialScan = OnlyPlanNode(initial, "scan");
        const auto& initialProject = PlanNode(initial, initial["plan"]["root"].GetStringSafe());
        UNIT_ASSERT_VALUES_EQUAL(initialProject["op"].GetStringSafe(), "project");
        const auto& initialLimit = OnlyPlanNode(initial, "limit");
        UNIT_ASSERT(initialScan["pushed_limit"].IsNull());
        AssertLimit(initialLimit, "undefined");
        UNIT_ASSERT_VALUES_EQUAL(
            initialProject["input"].GetStringSafe(),
            initialLimit["id"].GetStringSafe());

        const auto& finalScan = OnlyPlanNode(final, "scan");
        UNIT_ASSERT_VALUES_EQUAL(finalScan["storage"].GetStringSafe(), "row");
        const auto& prefix = finalScan["pushed_limit"];
        UNIT_ASSERT_VALUES_EQUAL(prefix["kind"].GetStringSafe(), "literal");
        UNIT_ASSERT_VALUES_EQUAL(prefix["type"].GetStringSafe(), "Uint64");
        UNIT_ASSERT_VALUES_EQUAL(prefix["value"].GetUIntegerSafe(), 1);
        const auto& finalLimit = OnlyPlanNode(final, "limit");
        AssertLimit(finalLimit, "final");
        UNIT_ASSERT_VALUES_EQUAL(finalLimit["input"].GetStringSafe(), finalScan["id"].GetStringSafe());
        const auto& finalProject = PlanNode(final, final["plan"]["root"].GetStringSafe());
        UNIT_ASSERT_VALUES_EQUAL(finalProject["op"].GetStringSafe(), "project");
        UNIT_ASSERT_VALUES_EQUAL(finalProject["input"].GetStringSafe(), finalLimit["id"].GetStringSafe());

        const auto& stages = final["stage_graph"]["stages"].GetArraySafe();
        UNIT_ASSERT_VALUES_EQUAL(stages.size(), 2);
        const NJson::TJsonValue* rowSource = nullptr;
        for (const auto& stage : stages) {
            if (!stage["source_storage"].IsNull() &&
                stage["source_storage"].GetStringSafe() == "row")
            {
                UNIT_ASSERT(!rowSource);
                rowSource = &stage;
            }
        }
        UNIT_ASSERT(rowSource);
        const auto& edges = final["stage_graph"]["edges"].GetArraySafe();
        UNIT_ASSERT_VALUES_EQUAL(edges.size(), 1);
        UNIT_ASSERT_VALUES_EQUAL(edges[0]["kind"].GetStringSafe(), "union_all");
        UNIT_ASSERT_VALUES_EQUAL(edges[0]["parallel"].GetBooleanSafe(), false);
        UNIT_ASSERT_VALUES_EQUAL(
            edges[0]["producer"].GetStringSafe(),
            (*rowSource)["id"].GetStringSafe());
        UNIT_ASSERT_VALUES_EQUAL(
            edges[0]["consumer"].GetStringSafe(),
            final["stage_graph"]["root_stage"].GetStringSafe());

        const auto verdict = BuildVerificationProblem(results[0], results[1]);
        UNIT_ASSERT_VALUES_EQUAL(
            verdict["status"].GetStringSafe(),
            "VERIFIED_BOUNDED");
        UNIT_ASSERT_VALUES_EQUAL(verdict["row_bound"].GetIntegerSafe(), 2);
        UNIT_ASSERT_VALUES_EQUAL(verdict["task_bound"].GetIntegerSafe(), 2);
    }

    Y_UNIT_TEST(RealHostCapturesMultipleRootsWithLocalStageIds) {
        TKikimrRunner kikimr;
        NYql::TExprContext moduleContext;
        NYql::IModuleResolver::TPtr moduleResolver;
        UNIT_ASSERT(NYql::GetYqlDefaultModuleResolver(moduleContext, moduleResolver));
        auto sink = std::make_shared<TRecordingSemanticSnapshotSink>();
        auto host = MakeHost(kikimr.GetTestServer(), std::move(moduleResolver), sink);
        IKqpHost::TPrepareSettings settings;
        settings.YqlSelect = NSQLTranslation::EYqlSelect::Force;
        const TString query = R"(--!syntax_v1
            SELECT Key FROM `/Root/KeyValue`;
            SELECT Key AS OtherKey FROM `/Root/KeyValue`;
        )";
        const auto prepared = kikimr.GetTestServer().GetRuntime()->RunCall([host, query, settings] {
            return host->SyncPrepareDataQuery(query, settings);
        });
        UNIT_ASSERT_C(prepared.Success(), prepared.Issues().ToString());
        const auto results = sink->Extract();
        UNIT_ASSERT_VALUES_EQUAL(results.size(), 4);
        for (ui32 index = 0; index < 2; ++index) {
            const auto& initial = results[index];
            const auto& final = results[index + 2];
            UNIT_ASSERT(initial.Boundary == ERBOSemanticSnapshotBoundaryV1::Initial);
            UNIT_ASSERT(final.Boundary == ERBOSemanticSnapshotBoundaryV1::Final);
            UNIT_ASSERT_VALUES_EQUAL(initial.RootOrdinal, index);
            UNIT_ASSERT_VALUES_EQUAL(final.RootOrdinal, index);
            UNIT_ASSERT_VALUES_EQUAL(initial.RootCount, 2);
            UNIT_ASSERT_VALUES_EQUAL(final.RootCount, 2);
            UNIT_ASSERT(initial.ResultOrdinal && final.ResultOrdinal);
            UNIT_ASSERT_VALUES_EQUAL(*initial.ResultOrdinal, index);
            UNIT_ASSERT_VALUES_EQUAL(*final.ResultOrdinal, index);
            UNIT_ASSERT_VALUES_EQUAL(initial.ResultCount, 2);
            UNIT_ASSERT_VALUES_EQUAL(final.ResultCount, 2);
            UNIT_ASSERT(ParseSnapshot(initial)["stage_graph"].IsNull());
            const auto snapshot = ParseSnapshot(final);
            const auto& stages = snapshot["stage_graph"]["stages"].GetArraySafe();
            UNIT_ASSERT_VALUES_EQUAL(stages.size(), 1);
            UNIT_ASSERT_VALUES_EQUAL(stages[0]["id"].GetStringSafe(), "s0");
            const auto verdict = BuildVerificationProblem(initial, final);
            UNIT_ASSERT_VALUES_EQUAL(verdict["status"].GetStringSafe(), "VERIFIED_BOUNDED");
        }
    }

    Y_UNIT_TEST(RealHostKeepsTheSlotOfAZeroColumnResult) {
        TKikimrRunner kikimr;
        auto session = kikimr.GetTableClient().CreateSession().GetValueSync().GetSession();
        const auto created = session.ExecuteSchemeQuery(R"(
            CREATE TABLE `/Root/EmptyProjection` (
                a Int64 NOT NULL, b Int64, c Int64, d Int64, PRIMARY KEY(a)
            ) WITH (STORE = COLUMN);
        )").GetValueSync();
        UNIT_ASSERT_C(created.IsSuccess(), created.GetIssues().ToString());

        const TString query = R"(--!syntax_v1
            SELECT DISTINCT * WITHOUT a, b, c, d FROM `/Root/EmptyProjection` AS t
            GROUP BY t.a, t.b, t.c, t.d;
        )";
        const auto plans = CaptureBoundaries(kikimr, query, true);
        for (const auto& boundary : plans) {
            UNIT_ASSERT_VALUES_EQUAL(boundary.ResultCount, 1);
            UNIT_ASSERT(boundary.ResultOrdinal);
            UNIT_ASSERT_VALUES_EQUAL(*boundary.ResultOrdinal, 0);
        }
        const auto verdict = BuildVerificationProblem(plans.front(), plans.back(), 10'000, EVerificationMode::NativeEndpoint, query);
        UNIT_ASSERT_VALUES_EQUAL(verdict["status"].GetStringSafe(), "VERIFIED_BOUNDED");
    }

    Y_UNIT_TEST(RealHostVerifiesNativeWholePartitionDecimalWindows) {
        TKikimrRunner kikimr;
        auto session = kikimr.GetTableClient().CreateSession().GetValueSync().GetSession();
        const auto created = session.ExecuteSchemeQuery(R"(
            CREATE TABLE `/Root/RboNativeWindow` (
                Id Uint64 NOT NULL,
                Bucket String,
                Price Decimal(15, 2),
                PRIMARY KEY (Id)
            ) WITH (STORE = COLUMN);
        )").GetValueSync();
        UNIT_ASSERT_C(created.IsSuccess(), created.GetIssues().ToString());
        for (const TString& function : {TString("SUM"), TString("AVG")}) {
            const TString query = TStringBuilder() << R"(--!syntax_v1
                SELECT Bucket, Total, )" << function << R"((Total) OVER (
                    PARTITION BY Bucket
                    ROWS BETWEEN UNBOUNDED PRECEDING AND UNBOUNDED FOLLOWING
                ) AS WindowTotal
                FROM (
                    SELECT Bucket, Id, SUM(Price) AS Total
                    FROM `/Root/RboNativeWindow` GROUP BY Bucket, Id
                );
            )";
            const auto pair = VerifyRealHostSnapshotPair(kikimr, query);
            TVector<const NJson::TJsonValue*> windows;
            CollectExpressions(pair.Initial, function == "SUM" ? "window_sum" : "window_avg", windows);
            UNIT_ASSERT_VALUES_EQUAL(windows.size(), 1);
            UNIT_ASSERT_VALUES_EQUAL((*windows.front())["type"].GetStringSafe(), "Decimal(35,2)");
            UNIT_ASSERT((*windows.front())["nullable"].GetBooleanSafe());
            AssertPartitionAggregate(pair.Final, function == "SUM" ? "sum" : "avg", {"Bucket"});
        }
        const TString query = R"(--!syntax_v1
            SELECT SUM(Total) OVER (
                PARTITION BY Bucket ORDER BY Id ROWS UNBOUNDED PRECEDING
            ) AS RunningTotal
            FROM (
                SELECT Bucket, Id, SUM(Price) AS Total
                FROM `/Root/RboNativeWindow` GROUP BY Bucket, Id
            );
        )";
        const auto pair = VerifyRealHostSnapshotPair(kikimr, query);
        for (const auto* snapshot : {&pair.Initial, &pair.Final}) {
            TVector<const NJson::TJsonValue*> running;
            CollectExpressions(*snapshot, "window_rows_sum", running);
            UNIT_ASSERT_VALUES_EQUAL(running.size(), 1);
            const auto& expression = *running.front();
            UNIT_ASSERT_VALUES_EQUAL(expression["frame"].GetStringSafe(), "rows_unbounded_preceding_current_row");
            UNIT_ASSERT_VALUES_EQUAL(expression["type"].GetStringSafe(), "Decimal(35,2)");
            UNIT_ASSERT(expression["nullable"].GetBooleanSafe());
            UNIT_ASSERT_VALUES_EQUAL(expression["partition_by"].GetArraySafe().size(), 1);
            UNIT_ASSERT_VALUES_EQUAL(expression["order_by"].GetArraySafe().size(), 1);
            UNIT_ASSERT(expression["order_by"][0]["ascending"].GetBooleanSafe());
        }
    }

    Y_UNIT_TEST(RealHostVerifiesMapCopyingOneSourceToTwoOutputs) {
        TKikimrRunner kikimr;
        CreateOrderedColumnTable(kikimr);

        const auto pair = VerifyRealHostSnapshotPair(kikimr, R"(--!syntax_v1
            SELECT row.Id AS FirstId, row.Id AS SecondId
            FROM `/Root/RboOrdered` AS row;
        )");

        UNIT_ASSERT_VALUES_EQUAL(
            pair.Initial["plan"]["output"].GetArraySafe().size(),
            2);
        bool foundDuplicateSource = false;
        for (const auto* project : PlanNodes(pair.Initial, "project")) {
            THashMap<TString, ui32> sourceCounts;
            for (const auto& column :
                 (*project)["columns"].GetArraySafe())
            {
                const auto& expression = column["expression"];
                if (expression["kind"].GetStringSafe() != "column") {
                    continue;
                }
                const TString source =
                    expression["column"].GetStringSafe();
                foundDuplicateSource =
                    ++sourceCounts[source] >= 2 ||
                    foundDuplicateSource;
            }
        }
        UNIT_ASSERT_C(
            foundDuplicateSource,
            "initial snapshot must retain the duplicate-source projection");
    }

    Y_UNIT_TEST(RealHostVerifiesDistinctAllAcrossHashShuffle) {
        TKikimrRunner kikimr;
        CreateExistsColumnTables(kikimr);

        const auto pair = VerifyRealHostSnapshotPair(kikimr, R"(--!syntax_v1
            SELECT DISTINCT MatchKey
            FROM `/Root/RboExistsInner`;
        )");

        const auto initialAggregates = PlanNodes(pair.Initial, "aggregate");
        UNIT_ASSERT_VALUES_EQUAL(initialAggregates.size(), 1);
        UNIT_ASSERT((*initialAggregates[0])["distinct_all"].GetBooleanSafe());
        UNIT_ASSERT_VALUES_EQUAL(
            (*initialAggregates[0])["phase"].GetStringSafe(),
            "undefined");

        const auto finalAggregates = PlanNodes(pair.Final, "aggregate");
        UNIT_ASSERT_VALUES_EQUAL(finalAggregates.size(), 2);
        THashSet<TString> phases;
        TString intermediateOutput;
        for (const auto* aggregate : finalAggregates) {
            UNIT_ASSERT((*aggregate)["distinct_all"].GetBooleanSafe());
            const TString phase = (*aggregate)["phase"].GetStringSafe();
            phases.insert(phase);
            const auto& keys = (*aggregate)["keys"].GetArraySafe();
            const auto& traits = (*aggregate)["aggregates"].GetArraySafe();
            UNIT_ASSERT_VALUES_EQUAL(keys.size(), 1);
            UNIT_ASSERT_VALUES_EQUAL(traits.size(), 1);
            UNIT_ASSERT_VALUES_EQUAL(
                traits[0]["input"].GetStringSafe(),
                keys[0].GetStringSafe());
            UNIT_ASSERT_VALUES_EQUAL(
                traits[0]["function"].GetStringSafe(),
                "distinct");
            if (phase == "intermediate") {
                intermediateOutput = traits[0]["output"].GetStringSafe();
            }
        }
        UNIT_ASSERT(
            phases == THashSet<TString>({"intermediate", "final"}));
        UNIT_ASSERT(!intermediateOutput.empty());

        bool foundShuffle = false;
        for (const auto& edge :
             pair.Final["stage_graph"]["edges"].GetArraySafe())
        {
            if (edge["kind"].GetStringSafe() != "hash_shuffle") {
                continue;
            }
            const auto& keys = edge["keys"].GetArraySafe();
            if (keys.size() == 1 &&
                keys[0].GetStringSafe() == intermediateOutput)
            {
                foundShuffle = true;
            }
        }
        UNIT_ASSERT(foundShuffle);
    }

    Y_UNIT_TEST(RealHostVerifiesUncorrelatedExists) {
        TKikimrRunner kikimr;
        CreateExistsColumnTables(kikimr);

        const auto pair = VerifyRealHostSnapshotPair(kikimr, R"(--!syntax_v1
            SELECT outer_row.Id
            FROM `/Root/RboExistsOuter` AS outer_row
            WHERE EXISTS (
                SELECT inner_row.Id
                FROM `/Root/RboExistsInner` AS inner_row
                WHERE inner_row.Payload > 0
            );
        )");

        const auto& subplans = pair.Initial["plan"]["subplans"].GetArraySafe();
        UNIT_ASSERT_VALUES_EQUAL(subplans.size(), 1);
        UNIT_ASSERT_VALUES_EQUAL(subplans[0]["kind"].GetStringSafe(), "exists");
        UNIT_ASSERT(subplans[0]["predicate"].IsNull());
        UNIT_ASSERT(subplans[0]["dependencies"].GetArraySafe().empty());
        UNIT_ASSERT(pair.Final["plan"]["subplans"].GetArraySafe().empty());
    }

    Y_UNIT_TEST(RealHostVerifiesUncorrelatedNonNullDynamicInAsLeftSemi) {
        TKikimrRunner kikimr;
        CreateExistsColumnTables(kikimr);

        const auto pair = VerifyRealHostSnapshotPair(kikimr, R"(--!syntax_v1
            SELECT outer_row.Payload
            FROM `/Root/RboExistsOuter` AS outer_row
            WHERE outer_row.MatchKey IN (
                SELECT inner_row.Id
                FROM `/Root/RboExistsInner` AS inner_row
            );
        )");

        const auto& subplans = pair.Initial["plan"]["subplans"].GetArraySafe();
        UNIT_ASSERT_VALUES_EQUAL(subplans.size(), 1);
        const auto& subplan = subplans[0];
        UNIT_ASSERT_VALUES_EQUAL(subplan.GetMapSafe().size(), 9);
        UNIT_ASSERT_VALUES_EQUAL(subplan["kind"].GetStringSafe(), "in");
        UNIT_ASSERT_VALUES_EQUAL(subplan["type"].GetStringSafe(), "Bool");
        UNIT_ASSERT(!subplan["nullable"].GetBooleanSafe());
        UNIT_ASSERT(subplan["dependencies"].GetArraySafe().empty());
        UNIT_ASSERT_VALUES_EQUAL(
            subplan["consumers"].GetArraySafe().size(),
            1);

        const auto assertColumn = [](const NJson::TJsonValue& column) {
            UNIT_ASSERT_VALUES_EQUAL(column.GetMapSafe().size(), 3);
            UNIT_ASSERT(!column["column"].GetStringSafe().empty());
            UNIT_ASSERT_VALUES_EQUAL(column["type"].GetStringSafe(), "Int64");
            UNIT_ASSERT(!column["nullable"].GetBooleanSafe());
        };
        assertColumn(subplan["lookup"]);
        assertColumn(subplan["output"]);

        UNIT_ASSERT(pair.Final["plan"]["subplans"].GetArraySafe().empty());
        const auto joins = PlanNodes(pair.Final, "join");
        UNIT_ASSERT_VALUES_EQUAL(joins.size(), 1);
        UNIT_ASSERT_VALUES_EQUAL(
            (*joins[0])["kind"].GetStringSafe(),
            "left_semi");
    }

    Y_UNIT_TEST(RealHostVerifiesPositiveNullableDynamicInAsLeftSemi) {
        TKikimrRunner kikimr;
        CreateExistsColumnTables(kikimr);

        const auto pair = VerifyRealHostSnapshotPair(kikimr, R"(--!syntax_v1
            SELECT outer_row.Id
            FROM `/Root/RboExistsOuter` AS outer_row
            WHERE outer_row.Payload IN (
                SELECT inner_row.MatchKey
                FROM `/Root/RboExistsInner` AS inner_row
            );
        )");

        const auto& subplans = pair.Initial["plan"]["subplans"].GetArraySafe();
        UNIT_ASSERT_VALUES_EQUAL(subplans.size(), 1);
        const auto& subplan = subplans[0];
        UNIT_ASSERT_VALUES_EQUAL(subplan["kind"].GetStringSafe(), "in");
        UNIT_ASSERT_VALUES_EQUAL(subplan["type"].GetStringSafe(), "Bool");
        UNIT_ASSERT(subplan["nullable"].GetBooleanSafe());
        UNIT_ASSERT_VALUES_EQUAL(
            subplan["lookup"]["type"].GetStringSafe(),
            "Int64");
        UNIT_ASSERT(subplan["lookup"]["nullable"].GetBooleanSafe());
        UNIT_ASSERT_VALUES_EQUAL(
            subplan["output"]["type"].GetStringSafe(),
            "Int64");
        UNIT_ASSERT(subplan["output"]["nullable"].GetBooleanSafe());

        UNIT_ASSERT(pair.Final["plan"]["subplans"].GetArraySafe().empty());
        const auto joins = PlanNodes(pair.Final, "join");
        UNIT_ASSERT_VALUES_EQUAL(joins.size(), 1);
        UNIT_ASSERT_VALUES_EQUAL(
            (*joins[0])["kind"].GetStringSafe(),
            "left_semi");
    }

    Y_UNIT_TEST(RealHostVerifiesPositiveNullableDateDynamicInAsLeftSemi) {
        TKikimrRunner kikimr;
        CreateDateColumnTable(kikimr);

        const auto pair = VerifyRealHostSnapshotPair(kikimr, R"(--!syntax_v1
            SELECT outer_row.Id
            FROM `/Root/RboDate` AS outer_row
            WHERE outer_row.D IN (
                SELECT inner_row.D
                FROM `/Root/RboDate` AS inner_row
            );
        )");

        const auto& subplans = pair.Initial["plan"]["subplans"].GetArraySafe();
        UNIT_ASSERT_VALUES_EQUAL(subplans.size(), 1);
        const auto& subplan = subplans[0];
        UNIT_ASSERT_VALUES_EQUAL(subplan["kind"].GetStringSafe(), "in");
        UNIT_ASSERT_VALUES_EQUAL(subplan["type"].GetStringSafe(), "Bool");
        UNIT_ASSERT(subplan["nullable"].GetBooleanSafe());
        UNIT_ASSERT_VALUES_EQUAL(
            subplan["lookup"]["type"].GetStringSafe(),
            "Date");
        UNIT_ASSERT(subplan["lookup"]["nullable"].GetBooleanSafe());
        UNIT_ASSERT_VALUES_EQUAL(
            subplan["output"]["type"].GetStringSafe(),
            "Date");
        UNIT_ASSERT(subplan["output"]["nullable"].GetBooleanSafe());

        UNIT_ASSERT(pair.Final["plan"]["subplans"].GetArraySafe().empty());
        const auto joins = PlanNodes(pair.Final, "join");
        UNIT_ASSERT_VALUES_EQUAL(joins.size(), 1);
        UNIT_ASSERT_VALUES_EQUAL(
            (*joins[0])["kind"].GetStringSafe(),
            "left_semi");
    }

    Y_UNIT_TEST(RealHostVerifiesUncorrelatedNonNullStringDynamicInAsLeftSemi) {
        TKikimrRunner kikimr;
        CreateStringInColumnTables(kikimr);

        const auto pair = VerifyRealHostSnapshotPair(kikimr, R"(--!syntax_v1
            SELECT outer_row.Payload
            FROM `/Root/RboStringInOuter` AS outer_row
            WHERE outer_row.MatchKey IN (
                SELECT inner_row.MatchKey
                FROM `/Root/RboStringInInner` AS inner_row
            );
        )");

        const auto& subplans = pair.Initial["plan"]["subplans"].GetArraySafe();
        UNIT_ASSERT_VALUES_EQUAL(subplans.size(), 1);
        const auto& subplan = subplans[0];
        UNIT_ASSERT_VALUES_EQUAL(subplan["kind"].GetStringSafe(), "in");
        UNIT_ASSERT_VALUES_EQUAL(
            subplan["lookup"]["type"].GetStringSafe(),
            "String");
        UNIT_ASSERT(!subplan["lookup"]["nullable"].GetBooleanSafe());
        UNIT_ASSERT_VALUES_EQUAL(
            subplan["output"]["type"].GetStringSafe(),
            "String");
        UNIT_ASSERT(!subplan["output"]["nullable"].GetBooleanSafe());

        UNIT_ASSERT(pair.Final["plan"]["subplans"].GetArraySafe().empty());
        const auto joins = PlanNodes(pair.Final, "join");
        UNIT_ASSERT_VALUES_EQUAL(joins.size(), 1);
        UNIT_ASSERT_VALUES_EQUAL(
            (*joins[0])["kind"].GetStringSafe(),
            "left_semi");
    }

    Y_UNIT_TEST(RealHostVerifiesEqualityCorrelatedExists) {
        TKikimrRunner kikimr;
        CreateExistsColumnTables(kikimr);

        const auto pair = VerifyRealHostSnapshotPair(kikimr, R"(--!syntax_v1
            SELECT outer_row.Id
            FROM `/Root/RboExistsOuter` AS outer_row
            WHERE EXISTS (
                SELECT inner_row.Id
                FROM `/Root/RboExistsInner` AS inner_row
                WHERE inner_row.MatchKey == outer_row.MatchKey
            );
        )");

        const auto& subplans = pair.Initial["plan"]["subplans"].GetArraySafe();
        UNIT_ASSERT_VALUES_EQUAL(subplans.size(), 1);
        UNIT_ASSERT_VALUES_EQUAL(subplans[0]["kind"].GetStringSafe(), "exists");
        UNIT_ASSERT_VALUES_EQUAL(
            subplans[0]["predicate"]["kind"].GetStringSafe(),
            "eq");
        UNIT_ASSERT_VALUES_EQUAL(
            subplans[0]["dependencies"].GetArraySafe().size(),
            1);
        UNIT_ASSERT(pair.Final["plan"]["subplans"].GetArraySafe().empty());
    }

    Y_UNIT_TEST(NativeCaptureFollowsTheGroupingShuffleThroughABroadcastJoin) {
        TKikimrRunner kikimr;
        auto session = kikimr.GetTableClient().CreateSession().GetValueSync().GetSession();
        const auto created = session.ExecuteSchemeQuery(R"(
            CREATE TABLE `/Root/t1` (a Int64 NOT NULL, b Int64 NOT NULL, c Int64 NOT NULL, e Int64,
                PRIMARY KEY(a)) WITH (STORE = COLUMN);
            CREATE TABLE `/Root/t2` (a Int64 NOT NULL, b Int64 NOT NULL, c Int64 NOT NULL, e Int64,
                PRIMARY KEY(a)) WITH (STORE = COLUMN);
        )").GetValueSync();
        UNIT_ASSERT_C(created.IsSuccess(), created.GetIssues().ToString());
        const auto plans = CaptureBoundaries(kikimr, R"(--!syntax_v1
            SELECT t1.a FROM `/Root/t1` AS t1
            WHERE t1.e > (
                SELECT t2.c FROM `/Root/t2` AS t2 WHERE t2.b = t1.b AND t1.e IS NOT NULL
            );
        )", true);
        const auto& final = plans.back();
        NJson::TJsonValue archive;
        UNIT_ASSERT_C(NJson::ReadJsonTree(final.NativeStructureJson, &archive, true), final.NativeStructureError);
        UNIT_ASSERT_C(archive["execution"].IsMap(), archive["execution_error"].GetStringSafe());
        const auto& edges = archive["execution"]["graph"]["edges"].GetArraySafe();
        THashSet<TString> kinds;
        for (const auto& edge : edges) {
            kinds.insert(edge["kind"].GetStringSafe());
        }
        UNIT_ASSERT_C(kinds.contains("hash_shuffle") && kinds.contains("map") && kinds.contains("broadcast"),
            NJson::WriteJson(archive["execution"]["graph"], false));
    }

    Y_UNIT_TEST(NativeShardLayoutSurvivesLocalGroupingAndBroadcast) {
        TKikimrRunner kikimr;
        auto session = kikimr.GetTableClient().CreateSession().GetValueSync().GetSession();
        const auto created = session.ExecuteSchemeQuery(R"(
            CREATE TABLE `/Root/t1` (a Int64 NOT NULL, b Int64 NOT NULL, PRIMARY KEY(a)) WITH (STORE = COLUMN);
            CREATE TABLE `/Root/t2` (a Int64 NOT NULL, b Int64 NOT NULL, PRIMARY KEY(a)) WITH (STORE = COLUMN);
        )").GetValueSync();
        UNIT_ASSERT_C(created.IsSuccess(), created.GetIssues().ToString());
        const auto plans = CaptureBoundaries(kikimr, R"(--!syntax_v1
            SELECT t1.a FROM `/Root/t1` AS t1
            WHERE EXISTS (
                SELECT t2.b FROM `/Root/t2` AS t2 WHERE t2.a <= t1.a GROUP BY t2.b HAVING count(*) > 3
            )
            ORDER BY t1.a;
        )", true);
        UNIT_ASSERT(!plans.empty());
        const auto& final = plans.back();
        NJson::TJsonValue archive;
        UNIT_ASSERT_C(NJson::ReadJsonTree(final.NativeStructureJson, &archive, true), final.NativeStructureError);
        UNIT_ASSERT_C(archive["execution"].IsMap(), archive["execution_error"].GetStringSafe());
        const auto& graph = archive["execution"]["graph"];
        bool hasStorageShuffle = false;
        bool hasBroadcast = false;
        for (const auto& edge : graph["edges"].GetArraySafe()) {
            const auto& kind = edge["kind"].GetStringSafe();
            if (kind == "hash_shuffle") {
                hasStorageShuffle |= edge["hash_function"].GetStringSafe() == "ColumnShardHashV1";
            }
            hasBroadcast |= kind == "broadcast";
        }
        UNIT_ASSERT_C(hasStorageShuffle && hasBroadcast, NJson::WriteJson(graph, false));
    }

    Y_UNIT_TEST(NativeMarkJoinMapsTheRangeFilteredColumnShards) {
        TKikimrRunner kikimr;
        CreateExistsColumnTables(kikimr);
        const auto results = CaptureBoundaries(kikimr, R"(--!syntax_v1
            SELECT l.Id
            FROM `/Root/RboExistsInner` AS l
            WHERE l.Payload IS NOT NULL OR EXISTS (
                SELECT 1 FROM `/Root/RboExistsOuter` AS r
                WHERE l.MatchKey = r.Id AND r.Id > 0
            );
        )", true);
        const auto& final = results.back();
        NJson::TJsonValue archive;
        UNIT_ASSERT_C(NJson::ReadJsonTree(final.NativeStructureJson, &archive, true), final.NativeStructureError);
        UNIT_ASSERT_C(archive["execution"].IsMap(), archive["execution_error"].GetStringSafe());
        const auto& execution = archive["execution"];
        size_t ranges = 0;
        for (const auto& op : archive["operators"].GetArraySafe()) {
            if (op["kind"].GetStringSafe() == "Read" && op["fields"]["has_range_info"].GetBooleanSafe()) {
                const auto& read = execution["reads"][op["id"].GetStringSafe()];
                UNIT_ASSERT(read["predicate"].IsMap() || read["native_range"].GetBooleanSafe());
                ++ranges;
            }
        }
        UNIT_ASSERT_VALUES_EQUAL(ranges, 1);
        size_t shuffles = 0;
        for (const auto& edge : execution["graph"]["edges"].GetArraySafe()) {
            if (edge["kind"].GetStringSafe() == "hash_shuffle") {
                UNIT_ASSERT_VALUES_EQUAL(edge["hash_function"].GetStringSafe(), "ColumnShardHashV1");
                ++shuffles;
            }
        }
        UNIT_ASSERT_VALUES_EQUAL(shuffles, 1);
    }

    Y_UNIT_TEST(RealHostVerifiesTwoDependencyCorrelatedExists) {
        TKikimrRunner kikimr;
        CreateExistsColumnTables(kikimr);

        const auto pair = VerifyRealHostSnapshotPair(kikimr, R"(--!syntax_v1
            SELECT outer_row.Id
            FROM `/Root/RboExistsOuter` AS outer_row
            WHERE EXISTS (
                SELECT inner_row.Id
                FROM `/Root/RboExistsInner` AS inner_row
                WHERE inner_row.MatchKey == outer_row.MatchKey
                  AND inner_row.Id != outer_row.Id
            );
        )");

        const auto& subplans = pair.Initial["plan"]["subplans"].GetArraySafe();
        UNIT_ASSERT_VALUES_EQUAL(subplans.size(), 1);
        const auto& subplan = subplans[0];
        UNIT_ASSERT_VALUES_EQUAL(subplan["kind"].GetStringSafe(), "exists");
        UNIT_ASSERT_VALUES_EQUAL(
            subplan["dependencies"].GetArraySafe().size(),
            2);
        TVector<const NJson::TJsonValue*> conjuncts;
        CollectConjuncts(subplan["predicate"], conjuncts);
        UNIT_ASSERT_VALUES_EQUAL(conjuncts.size(), 2);
        size_t equalityCount = 0;
        size_t inequalityCount = 0;
        for (const auto* conjunct : conjuncts) {
            if ((*conjunct)["kind"].GetStringSafe() == "eq") {
                ++equalityCount;
            } else if (
                (*conjunct)["kind"].GetStringSafe() == "not" &&
                (*conjunct)["arg"]["kind"].GetStringSafe() == "eq")
            {
                ++inequalityCount;
            }
        }
        UNIT_ASSERT_VALUES_EQUAL(equalityCount, 1);
        UNIT_ASSERT_VALUES_EQUAL(inequalityCount, 1);

        UNIT_ASSERT(pair.Final["plan"]["subplans"].GetArraySafe().empty());
        const auto joins = PlanNodes(pair.Final, "join");
        size_t leftSemiCount = 0;
        for (const auto* join : joins) {
            leftSemiCount +=
                (*join)["kind"].GetStringSafe() == "left_semi";
        }
        UNIT_ASSERT_VALUES_EQUAL(leftSemiCount, 1);
    }

    Y_UNIT_TEST(RealHostVerifiesEqualityCorrelatedScalarAvgLeftJoin) {
        TKikimrRunner kikimr;
        CreateExistsColumnTables(kikimr);

        const auto pair = VerifyRealHostSnapshotPair(kikimr, R"(--!syntax_v1
            SELECT
                outer_row.Id,
                (
                    SELECT Avg(inner_row.Amount)
                    FROM `/Root/RboExistsInner` AS inner_row
                    WHERE inner_row.MatchKey == outer_row.MatchKey
                ) AS MeanAmount
            FROM `/Root/RboExistsOuter` AS outer_row;
        )");

        const auto& subplans = pair.Initial["plan"]["subplans"].GetArraySafe();
        UNIT_ASSERT_VALUES_EQUAL(subplans.size(), 1);
        const auto& subplan = subplans[0];
        UNIT_ASSERT_VALUES_EQUAL(subplan.GetMapSafe().size(), 8);
        UNIT_ASSERT_VALUES_EQUAL(subplan["kind"].GetStringSafe(), "scalar");
        UNIT_ASSERT_VALUES_EQUAL(subplan["type"].GetStringSafe(), "Decimal(7,2)");
        UNIT_ASSERT(subplan["nullable"].GetBooleanSafe());
        UNIT_ASSERT_VALUES_EQUAL(
            subplan["output"]["type"].GetStringSafe(),
            "Decimal(7,2)");
        UNIT_ASSERT(subplan["output"]["nullable"].GetBooleanSafe());
        UNIT_ASSERT_VALUES_EQUAL(
            subplan["dependencies"].GetArraySafe().size(),
            1);
        UNIT_ASSERT_VALUES_EQUAL(subplan["consumers"].GetArraySafe().size(), 1);
        const TString dependency =
            subplan["dependencies"][0].GetStringSafe();

        const auto outerBindings = PlanNodes(pair.Initial, "outer_bind");
        UNIT_ASSERT_VALUES_EQUAL(outerBindings.size(), 1);
        const auto& outerBinding = *outerBindings[0];
        UNIT_ASSERT_VALUES_EQUAL(
            outerBinding["dependency"].GetStringSafe(),
            dependency);
        UNIT_ASSERT_VALUES_EQUAL(
            outerBinding["type"].GetStringSafe(),
            "Int64");
        UNIT_ASSERT(!outerBinding["nullable"].GetBooleanSafe());

        const auto* shape = &PlanNode(
            pair.Initial,
            subplan["root"].GetStringSafe());
        const NJson::TJsonValue* scalarAggregate = nullptr;
        while ((*shape)["op"].GetStringSafe() == "project" ||
               (*shape)["op"].GetStringSafe() == "aggregate")
        {
            if ((*shape)["op"].GetStringSafe() == "aggregate") {
                UNIT_ASSERT(!scalarAggregate);
                scalarAggregate = shape;
            }
            shape = &PlanNode(
                pair.Initial,
                (*shape)["input"].GetStringSafe());
        }
        UNIT_ASSERT(scalarAggregate);
        UNIT_ASSERT((*scalarAggregate)["keys"].GetArraySafe().empty());
        UNIT_ASSERT_VALUES_EQUAL(
            (*scalarAggregate)["aggregates"].GetArraySafe().size(),
            1);
        UNIT_ASSERT_VALUES_EQUAL(
            (*scalarAggregate)["aggregates"][0]["function"].GetStringSafe(),
            "avg");

        const auto& correlationFilter = *shape;
        UNIT_ASSERT_VALUES_EQUAL(
            correlationFilter["op"].GetStringSafe(),
            "filter");
        UNIT_ASSERT_VALUES_EQUAL(
            correlationFilter["input"].GetStringSafe(),
            outerBinding["id"].GetStringSafe());
        UNIT_ASSERT_VALUES_EQUAL(
            correlationFilter["predicate"]["kind"].GetStringSafe(),
            "eq");
        const auto& left = correlationFilter["predicate"]["left"];
        const auto& right = correlationFilter["predicate"]["right"];
        UNIT_ASSERT_VALUES_EQUAL(left["kind"].GetStringSafe(), "column");
        UNIT_ASSERT_VALUES_EQUAL(right["kind"].GetStringSafe(), "column");
        UNIT_ASSERT(
            left["column"].GetStringSafe() == dependency ||
            right["column"].GetStringSafe() == dependency);

        UNIT_ASSERT(pair.Final["plan"]["subplans"].GetArraySafe().empty());
        UNIT_ASSERT(PlanNodes(pair.Final, "outer_bind").empty());
        const auto joins = PlanNodes(pair.Final, "join");
        // AVG on an empty input already returns the NULL supplied by a
        // missing group. COUNT below still needs an explicit default.
        UNIT_ASSERT_VALUES_EQUAL(joins.size(), 1);
        UNIT_ASSERT_VALUES_EQUAL((*joins[0])["keys"].GetArraySafe().size(), 1);
        UNIT_ASSERT_VALUES_EQUAL(
            (*joins[0])["kind"].GetStringSafe(),
            "left");
    }

    Y_UNIT_TEST(RealHostVerifiesCorrelatedScalarCountOnEmptyInput) {
        TKikimrRunner kikimr;
        CreateExistsColumnTables(kikimr);

        const auto pair = CaptureRealHostSnapshotPair(kikimr, R"(--!syntax_v1
            SELECT
                outer_row.Id,
                (
                    SELECT COUNT(*)
                    FROM `/Root/RboExistsInner` AS inner_row
                    WHERE inner_row.MatchKey == outer_row.MatchKey
                ) AS Matches
            FROM `/Root/RboExistsOuter` AS outer_row;
        )");

        const auto& subplans = pair.Initial["plan"]["subplans"].GetArraySafe();
        UNIT_ASSERT_VALUES_EQUAL(subplans.size(), 1);
        UNIT_ASSERT_VALUES_EQUAL(
            subplans[0]["kind"].GetStringSafe(),
            "scalar");
        UNIT_ASSERT_VALUES_EQUAL(
            subplans[0]["dependencies"].GetArraySafe().size(),
            1);
        UNIT_ASSERT(subplans[0]["nullable"].GetBooleanSafe());
        UNIT_ASSERT(!subplans[0]["output"]["nullable"].GetBooleanSafe());
        const auto& aggregate = OnlyPlanNode(pair.Initial, "aggregate");
        UNIT_ASSERT(aggregate["keys"].GetArraySafe().empty());
        UNIT_ASSERT_VALUES_EQUAL(
            aggregate["aggregates"].GetArraySafe().size(),
            1);
        UNIT_ASSERT_VALUES_EQUAL(
            aggregate["aggregates"][0]["function"].GetStringSafe(),
            "count");

        UNIT_ASSERT(pair.Final["plan"]["subplans"].GetArraySafe().empty());
        const auto joins = PlanNodes(pair.Final, "join");
        UNIT_ASSERT_VALUES_EQUAL(joins.size(), 2);
        UNIT_ASSERT_VALUES_EQUAL(
            (*joins[0])["kind"].GetStringSafe(),
            "left");

        UNIT_ASSERT_VALUES_EQUAL_C(
            pair.Verdict["status"].GetStringSafe(),
            "VERIFIED_BOUNDED",
            NJson::WriteJson(pair.Verdict, false));
        UNIT_ASSERT_VALUES_EQUAL(
            pair.Verdict["row_bound"].GetIntegerSafe(),
            2);
        UNIT_ASSERT_VALUES_EQUAL(
            pair.Verdict["task_bound"].GetIntegerSafe(),
            2);

    }

    Y_UNIT_TEST(RealHostChecksEmptyScalarDefaultsAgainstExecution) {
        for (const bool newRbo : {true, false}) {
            auto kikimr = MakeTpcdsRunner(newRbo);
            CreateExistsColumnTables(kikimr);
            NYdb::TValueBuilder outer;
            outer.BeginList();
            for (i64 id = 1; id <= 3; ++id) {
                outer.AddListItem().BeginStruct().AddMember("Id").Int64(id)
                    .AddMember("MatchKey").Int64(id).AddMember("Payload").OptionalInt64(std::nullopt).EndStruct();
            }
            const auto inserted = kikimr.GetTableClient().BulkUpsert("/Root/RboExistsOuter", outer.EndList().Build()).GetValueSync();
            UNIT_ASSERT_C(inserted.IsSuccess(), inserted.GetIssues().ToString());
            auto session = kikimr.GetQueryClient().GetSession().GetValueSync().GetSession();
            for (const bool populated : {false, true}) {
                if (populated) {
                    auto inner = NYdb::TValueBuilder().BeginList()
                        .AddListItem().BeginStruct().AddMember("Id").Int64(1)
                            .AddMember("MatchKey").OptionalInt64(1).AddMember("Payload").OptionalInt64(5)
                            .AddMember("Amount").BeginOptional().Decimal(NYdb::TDecimalValue("0", 7, 2)).EndOptional().EndStruct()
                        .AddListItem().BeginStruct().AddMember("Id").Int64(2)
                            .AddMember("MatchKey").OptionalInt64(2).AddMember("Payload").OptionalInt64(std::nullopt)
                            .AddMember("Amount").BeginOptional().Decimal(NYdb::TDecimalValue("0", 7, 2)).EndOptional().EndStruct()
                        .EndList().Build();
                    const auto result = kikimr.GetTableClient().BulkUpsert("/Root/RboExistsInner", std::move(inner)).GetValueSync();
                    UNIT_ASSERT_C(result.IsSuccess(), result.GetIssues().ToString());
                }
                for (const TString& function : {TString("SUM"), TString("MIN"), TString("MAX")}) {
                    const TString query = TStringBuilder()
                        << "PRAGMA YqlSelect = 'force'; SELECT o.Id, (SELECT COALESCE(" << function
                        << "(i.Payload), CAST(0 AS Int64)) FROM `/Root/RboExistsInner` AS i "
                           "WHERE i.MatchKey = o.MatchKey) AS Value FROM `/Root/RboExistsOuter` AS o;";
                    const auto result = session.ExecuteQuery(query, NYdb::NQuery::TTxControl::NoTx()).ExtractValueSync();
                    UNIT_ASSERT_C(result.IsSuccess(), result.GetIssues().ToString());
                    const auto evidence = GetOutputPath() / (TStringBuilder() << "empty_scalar_"
                        << (newRbo ? "new_" : "old_") << function << (populated ? "_populated" : "_empty"));
                    evidence.MkDirs();
                    TFileOutput((evidence / "query.yql").GetPath()).Write(query);
                    TFileOutput((evidence / "result.yson").GetPath()).Write(FormatResultSetYson(result.GetResultSet(0)));

                    // Both optimizers can drop the row for an empty correlated
                    // aggregate (R7 and R25). A left join keeps every outer key.
                    const TString reference = TStringBuilder()
                        << "PRAGMA YqlSelect = 'force'; SELECT o.Id AS Id, COALESCE(" << function
                        << "(i.Payload), CAST(0 AS Int64)) AS Value FROM `/Root/RboExistsOuter` AS o "
                           "LEFT JOIN `/Root/RboExistsInner` AS i ON i.MatchKey = o.MatchKey GROUP BY o.Id;";
                    const auto control = session.ExecuteQuery(reference, NYdb::NQuery::TTxControl::NoTx()).ExtractValueSync();
                    UNIT_ASSERT_C(control.IsSuccess(), control.GetIssues().ToString());
                    TFileOutput((evidence / "reference.yql").GetPath()).Write(reference);
                    TFileOutput((evidence / "expected.yson").GetPath()).Write(FormatResultSetYson(control.GetResultSet(0)));
                    NYdb::TResultSetParser expected(control.GetResultSet(0));
                    THashMap<i64, i64> values;
                    while (expected.TryNextRow()) {
                        const auto id = expected.ColumnParser("Id").GetInt64();
                        const auto value = expected.ColumnParser("Value").GetInt64();
                        UNIT_ASSERT_VALUES_EQUAL(value, (populated && id == 1 ? 5 : 0));
                        UNIT_ASSERT(values.emplace(id, value).second);
                    }
                    UNIT_ASSERT_VALUES_EQUAL(values.size(), 3);

                    NYdb::TResultSetParser parser(result.GetResultSet(0));
                    THashSet<i64> seen;
                    while (parser.TryNextRow()) {
                        const auto id = parser.ColumnParser("Id").GetInt64();
                        UNIT_ASSERT(id >= 1 && id <= 3);
                        UNIT_ASSERT(seen.insert(id).second);
                        const auto value = parser.ColumnParser("Value").GetOptionalInt64();
                        UNIT_ASSERT(values.contains(id));
                        if (!populated || id == 3) {
                            UNIT_ASSERT_VALUES_EQUAL(values.at(id), 0);
                            UNIT_ASSERT_C(!value, "Revisit the missing-group reproducer for " << function << " and row " << id);
                        } else {
                            // A matching row with a NULL payload is an existing group.
                            UNIT_ASSERT(value);
                            UNIT_ASSERT_VALUES_EQUAL(*value, values.at(id));
                        }
                    }
                    UNIT_ASSERT_VALUES_EQUAL(seen.size(), 3);
                    if (newRbo) {
                        const auto pair = CaptureRealHostSnapshotPair(kikimr, query);
                        const auto& verdict = pair.Verdict;
                        TFileOutput((evidence / "verdict.json").GetPath()).Write(NJson::WriteJson(verdict, false));
                        UNIT_ASSERT_VALUES_EQUAL_C(verdict["status"].GetStringSafe(),
                            "COUNTEREXAMPLE", NJson::WriteJson(verdict, false));
                    }
                }
            }
        }
    }

    Y_UNIT_TEST(RealHostFindsMissingGroupInCorrelatedSumWitness) {
        auto kikimr = MakeTpcdsRunner();
        CreateExistsColumnTables(kikimr);
        const TString query = R"(
            SELECT o.Id, (SELECT COALESCE(SUM(i.Payload), CAST(0 AS Int64))
                FROM `/Root/RboExistsInner` AS i WHERE i.MatchKey = o.MatchKey) AS Value
            FROM `/Root/RboExistsOuter` AS o;
        )";
        const auto pair = CaptureRealHostSnapshotPair(kikimr, query);
        const auto evidence = GetOutputPath() / "correlated_scalar_sum_coalesce";
        evidence.MkDirs();
        TFileOutput((evidence / "query.yql").GetPath()).Write(query);
        TFileOutput((evidence / "initial.json").GetPath()).Write(NJson::WriteJson(pair.Initial, false));
        TFileOutput((evidence / "final.json").GetPath()).Write(NJson::WriteJson(pair.Final, false));
        TFileOutput((evidence / "verdict.json").GetPath()).Write(NJson::WriteJson(pair.Verdict, false));
        UNIT_ASSERT_VALUES_EQUAL_C(pair.Verdict["status"].GetStringSafe(), "COUNTEREXAMPLE",
            NJson::WriteJson(pair.Verdict, false));
        // A genuine witness must contain an outer key with no matching
        // inner row. A match with a NULL payload still produces zero.
        THashSet<i64> outerKeys;
        THashSet<i64> innerKeys;
        const auto& tables = pair.Verdict["witness"].GetMapSafe();
        UNIT_ASSERT_VALUES_EQUAL(tables.size(), 2);
        for (const auto& [name, rows] : tables) {
            const bool outer = name.Contains("/Root/RboExistsOuter");
            UNIT_ASSERT(outer || name.Contains("/Root/RboExistsInner"));
            for (const auto& row : rows.GetArraySafe()) {
                const auto& key = row["MatchKey"];
                if (outer) {
                    outerKeys.insert(key.GetIntegerSafe());
                } else if (!key.IsNull()) {
                    innerKeys.insert(key.GetIntegerSafe());
                }
            }
        }
        for (i64 key : innerKeys) {
            outerKeys.erase(key);
        }
        UNIT_ASSERT_C(!outerKeys.empty(), NJson::WriteJson(pair.Verdict, false));
    }

    Y_UNIT_TEST(RealHostVerifiesMiniQ41CorrelatedScalarCount) {
        TKikimrRunner kikimr;
        CreateExistsColumnTables(kikimr);

        const auto pair = VerifyRealHostSnapshotPair(kikimr, R"(--!syntax_v1
            SELECT
                outer_row.Id,
                (
                    SELECT COUNT(*)
                    FROM `/Root/RboExistsInner` AS inner_row
                    WHERE
                        (inner_row.MatchKey == outer_row.MatchKey AND inner_row.Payload == 7)
                        OR
                        (inner_row.MatchKey == outer_row.MatchKey AND inner_row.Payload == 8)
                ) AS Matches
            FROM `/Root/RboExistsOuter` AS outer_row;
        )");

        const auto& subplans = pair.Initial["plan"]["subplans"].GetArraySafe();
        UNIT_ASSERT_VALUES_EQUAL(subplans.size(), 1);
        const auto& subplan = subplans[0];
        UNIT_ASSERT_VALUES_EQUAL(subplan["kind"].GetStringSafe(), "scalar");
        UNIT_ASSERT_VALUES_EQUAL(
            subplan["dependencies"].GetArraySafe().size(),
            1);
        UNIT_ASSERT(subplan["nullable"].GetBooleanSafe());
        UNIT_ASSERT(!subplan["output"]["nullable"].GetBooleanSafe());

        const TString dependency =
            subplan["dependencies"][0].GetStringSafe();
        const auto outerBindings = PlanNodes(pair.Initial, "outer_bind");
        UNIT_ASSERT_VALUES_EQUAL(outerBindings.size(), 1);
        const auto& outerBinding = *outerBindings[0];
        UNIT_ASSERT_VALUES_EQUAL(
            outerBinding["dependency"].GetStringSafe(),
            dependency);

        const auto* shape = &PlanNode(
            pair.Initial,
            subplan["root"].GetStringSafe());
        while ((*shape)["op"].GetStringSafe() == "project" ||
               (*shape)["op"].GetStringSafe() == "aggregate")
        {
            shape = &PlanNode(
                pair.Initial,
                (*shape)["input"].GetStringSafe());
        }
        const auto& correlationFilter = *shape;
        UNIT_ASSERT_VALUES_EQUAL(
            correlationFilter["op"].GetStringSafe(),
            "filter");
        UNIT_ASSERT_VALUES_EQUAL(
            correlationFilter["input"].GetStringSafe(),
            outerBinding["id"].GetStringSafe());

        const auto& predicate = correlationFilter["predicate"];
        UNIT_ASSERT_VALUES_EQUAL(predicate["kind"].GetStringSafe(), "or");
        const auto& branches = predicate["args"].GetArraySafe();
        UNIT_ASSERT_VALUES_EQUAL(branches.size(), 2);

        TString commonCorrelation;
        THashSet<TString> residualPredicates;
        for (const auto& branch : branches) {
            TVector<const NJson::TJsonValue*> conjuncts;
            CollectConjuncts(branch, conjuncts);
            UNIT_ASSERT_VALUES_EQUAL(conjuncts.size(), 2);

            const NJson::TJsonValue* correlation = nullptr;
            const NJson::TJsonValue* residual = nullptr;
            for (const auto* conjunct : conjuncts) {
                UNIT_ASSERT_VALUES_EQUAL(
                    (*conjunct)["kind"].GetStringSafe(),
                    "eq");
                const auto& left = (*conjunct)["left"];
                const auto& right = (*conjunct)["right"];
                const bool isCorrelation =
                    left["kind"].GetStringSafe() == "column" &&
                    right["kind"].GetStringSafe() == "column" &&
                    (left["column"].GetStringSafe() == dependency ||
                     right["column"].GetStringSafe() == dependency);
                if (isCorrelation) {
                    UNIT_ASSERT_C(!correlation, NJson::WriteJson(branch, false));
                    correlation = conjunct;
                } else {
                    UNIT_ASSERT_C(!residual, NJson::WriteJson(branch, false));
                    residual = conjunct;
                }
            }
            UNIT_ASSERT_C(correlation, NJson::WriteJson(branch, false));
            UNIT_ASSERT_C(residual, NJson::WriteJson(branch, false));

            const TString serializedCorrelation =
                NJson::WriteJson(*correlation, false);
            if (commonCorrelation.empty()) {
                commonCorrelation = serializedCorrelation;
            } else {
                UNIT_ASSERT_VALUES_EQUAL(
                    serializedCorrelation,
                    commonCorrelation);
            }
            UNIT_ASSERT(residualPredicates.insert(
                NJson::WriteJson(*residual, false)).second);
        }
        UNIT_ASSERT_VALUES_EQUAL(residualPredicates.size(), 2);

        const auto& aggregate = OnlyPlanNode(pair.Initial, "aggregate");
        UNIT_ASSERT(aggregate["keys"].GetArraySafe().empty());
        UNIT_ASSERT_VALUES_EQUAL(
            aggregate["aggregates"].GetArraySafe().size(),
            1);
        UNIT_ASSERT_VALUES_EQUAL(
            aggregate["aggregates"][0]["function"].GetStringSafe(),
            "count");

        UNIT_ASSERT(pair.Final["plan"]["subplans"].GetArraySafe().empty());
        UNIT_ASSERT(PlanNodes(pair.Final, "outer_bind").empty());
        const auto joins = PlanNodes(pair.Final, "join");
        UNIT_ASSERT_VALUES_EQUAL(joins.size(), 2);
        UNIT_ASSERT_VALUES_EQUAL(
            (*joins[0])["kind"].GetStringSafe(),
            "left");

        TVector<const NJson::TJsonValue*> repairBranches;
        CollectExpressions(pair.Final["plan"], "if_present", repairBranches);
        const NJson::TJsonValue* repair = nullptr;
        for (const auto* branch : repairBranches) {
            if ((*branch)["type"].GetStringSafe() == "Uint64" &&
                (*branch)["missing"]["kind"].GetStringSafe() == "literal" &&
                (*branch)["missing"]["value"].GetUIntegerSafe() == 0)
            {
                UNIT_ASSERT(!repair);
                repair = branch;
            }
        }
        UNIT_ASSERT_C(repair, NJson::WriteJson(pair.Final, false));
        UNIT_ASSERT_VALUES_EQUAL((*repair)["present"]["kind"].GetStringSafe(), "bound");
        UNIT_ASSERT_VALUES_EQUAL((*repair)["present"]["depth"].GetUIntegerSafe(), 0);
        UNIT_ASSERT(!(*repair)["nullable"].GetBooleanSafe());
    }

    Y_UNIT_TEST(RealHostVerifiesScalarAndEqualityCorrelatedNotExists) {
        TKikimrRunner kikimr;
        CreateExistsColumnTables(kikimr);

        TString query = R"(--!syntax_v1
            SELECT outer_row.Id
            FROM `/Root/RboExistsOuter` AS outer_row
            WHERE outer_row.Payload == (
                SELECT scalar_row.Payload
                FROM `/Root/RboExistsInner` AS scalar_row
                WHERE scalar_row.MatchKey == 0
            ) AND NOT EXISTS (
                SELECT inner_row.Id
                FROM `/Root/RboExistsInner` AS inner_row
                WHERE inner_row.MatchKey == outer_row.MatchKey
            );
        )";
        // MatchKey is nullable and not unique. Two matching rows are
        // possible, and this semantic snapshot has no block-join demand
        // evidence for the checked build. Keep the exclusion observable.
        const auto unchecked = CaptureRealHostSnapshotPair(kikimr, query);
        UNIT_ASSERT_VALUES_EQUAL(unchecked.Verdict["status"].GetStringSafe(), "UNKNOWN");
        UNIT_ASSERT_VALUES_EQUAL(unchecked.Verdict["in_domain_proof_method"].GetStringSafe(), "smt");
        UNIT_ASSERT_STRING_CONTAINS(unchecked.Verdict["reason"].GetStringSafe(), "scalar subquery cardinality guard");

        // Fixing the complete primary key discharges the guard independently.
        UNIT_ASSERT_VALUES_EQUAL(SubstGlobal(query, "scalar_row.MatchKey == 0", "scalar_row.Id == 0"), 1);
        const auto pair = VerifyRealHostSnapshotPair(kikimr, query);

        const auto& subplans = pair.Initial["plan"]["subplans"].GetArraySafe();
        UNIT_ASSERT_VALUES_EQUAL(subplans.size(), 2);
        THashSet<TString> kinds;
        const NJson::TJsonValue* exists = nullptr;
        TString consumerId;
        for (const auto& subplan : subplans) {
            const TString kind = subplan["kind"].GetStringSafe();
            UNIT_ASSERT(kinds.insert(kind).second);
            const auto& consumers = subplan["consumers"].GetArraySafe();
            UNIT_ASSERT_VALUES_EQUAL(consumers.size(), 1);
            if (consumerId.empty()) {
                consumerId = consumers[0].GetStringSafe();
            } else {
                UNIT_ASSERT_VALUES_EQUAL(
                    consumers[0].GetStringSafe(),
                    consumerId);
            }
            if (kind == "scalar") {
                UNIT_ASSERT(subplan["dependencies"].GetArraySafe().empty());
            } else {
                UNIT_ASSERT_VALUES_EQUAL(kind, "exists");
                exists = &subplan;
                UNIT_ASSERT_VALUES_EQUAL(
                    subplan["predicate"]["kind"].GetStringSafe(),
                    "eq");
                UNIT_ASSERT_VALUES_EQUAL(
                    subplan["dependencies"].GetArraySafe().size(),
                    1);
            }
        }
        UNIT_ASSERT_VALUES_EQUAL(
            kinds,
            THashSet<TString>({"exists", "scalar"}));

        UNIT_ASSERT(exists);
        const auto& consumer = PlanNode(pair.Initial, consumerId);
        TVector<const NJson::TJsonValue*> negations;
        CollectExpressions(consumer["predicate"], "not", negations);
        UNIT_ASSERT_VALUES_EQUAL(negations.size(), 1);
        UNIT_ASSERT_VALUES_EQUAL(
            (*negations[0])["arg"]["kind"].GetStringSafe(),
            "column");
        UNIT_ASSERT_VALUES_EQUAL(
            (*negations[0])["arg"]["column"].GetStringSafe(),
            (*exists)["binding"].GetStringSafe());
        UNIT_ASSERT(pair.Final["plan"]["subplans"].GetArraySafe().empty());
    }

    Y_UNIT_TEST(RealHostVerifiesWorkloadShapedCorrelatedExists) {
        TKikimrRunner kikimr;
        CreateExistsColumnTables(kikimr);

        const TVector<TString> queries = {
            R"(--!syntax_v1
                SELECT outer_row.Id
                FROM `/Root/RboExistsOuter` AS outer_row
                WHERE EXISTS (
                    SELECT a.Id
                    FROM `/Root/RboExistsInner` AS a
                    WHERE a.MatchKey == outer_row.MatchKey
                      AND a.MatchKey > 0
                      AND a.Payload > 0
                ) AND (
                    EXISTS (
                        SELECT b.Id
                        FROM `/Root/RboExistsInner` AS b
                        WHERE b.MatchKey == outer_row.MatchKey
                          AND b.MatchKey > 10
                          AND b.Payload > 10
                    ) OR EXISTS (
                        SELECT c.Id
                        FROM `/Root/RboExistsInner` AS c
                        WHERE c.MatchKey == outer_row.MatchKey
                          AND c.MatchKey > 20
                          AND c.Payload > 20
                    )
                );
            )",
            R"(--!syntax_v1
                SELECT outer_row.Id
                FROM `/Root/RboExistsOuter` AS outer_row
                WHERE EXISTS (
                    SELECT a.Id
                    FROM `/Root/RboExistsInner` AS a
                    WHERE a.MatchKey == outer_row.MatchKey
                      AND a.MatchKey > 0
                      AND a.Payload > 0
                ) AND NOT EXISTS (
                    SELECT b.Id
                    FROM `/Root/RboExistsInner` AS b
                    WHERE b.MatchKey == outer_row.MatchKey
                      AND b.MatchKey > 10
                      AND b.Payload > 10
                ) AND NOT EXISTS (
                    SELECT c.Id
                    FROM `/Root/RboExistsInner` AS c
                    WHERE c.MatchKey == outer_row.MatchKey
                      AND c.MatchKey > 20
                      AND c.Payload > 20
                );
            )",
        };

        for (const auto& query : queries) {
            const auto pair = VerifyRealHostSnapshotPair(kikimr, query);
            const auto& subplans =
                pair.Initial["plan"]["subplans"].GetArraySafe();
            UNIT_ASSERT_VALUES_EQUAL(subplans.size(), 3);

            THashSet<TString> bindings;
            THashSet<TString> roots;
            THashSet<TString> consumers;
            for (const auto& subplan : subplans) {
                UNIT_ASSERT_VALUES_EQUAL(
                    subplan["kind"].GetStringSafe(),
                    "exists");
                UNIT_ASSERT(bindings.insert(
                    subplan["binding"].GetStringSafe()).second);
                UNIT_ASSERT(roots.insert(
                    subplan["root"].GetStringSafe()).second);
                UNIT_ASSERT_VALUES_EQUAL(
                    subplan["dependencies"].GetArraySafe().size(),
                    1);
                const auto& subplanConsumers =
                    subplan["consumers"].GetArraySafe();
                UNIT_ASSERT_VALUES_EQUAL(subplanConsumers.size(), 1);
                consumers.insert(subplanConsumers[0].GetStringSafe());

                TVector<const NJson::TJsonValue*> conjuncts;
                CollectConjuncts(subplan["predicate"], conjuncts);
                UNIT_ASSERT_VALUES_EQUAL(conjuncts.size(), 3);
                TVector<const NJson::TJsonValue*> equalities;
                TVector<const NJson::TJsonValue*> comparisons;
                CollectExpressions(
                    subplan["predicate"],
                    "eq",
                    equalities);
                CollectExpressions(
                    subplan["predicate"],
                    "gt",
                    comparisons);
                UNIT_ASSERT_VALUES_EQUAL(equalities.size(), 1);
                UNIT_ASSERT_VALUES_EQUAL(comparisons.size(), 2);
                const auto& project = PlanNode(pair.Initial, subplan["root"].GetStringSafe());
                UNIT_ASSERT_VALUES_EQUAL(project["op"].GetStringSafe(), "project");
                for (const auto& column : project["columns"].GetArraySafe()) {
                    const auto& expression = column["expression"];
                    UNIT_ASSERT_VALUES_EQUAL(expression["kind"].GetStringSafe(), "column");
                    UNIT_ASSERT_VALUES_EQUAL(expression["column"].GetStringSafe(), column["output"].GetStringSafe());
                }
                const auto& scan = PlanNode(pair.Initial, project["input"].GetStringSafe());
                UNIT_ASSERT_VALUES_EQUAL(scan["op"].GetStringSafe(), "scan");
            }
            UNIT_ASSERT_VALUES_EQUAL(bindings.size(), 3);
            UNIT_ASSERT_VALUES_EQUAL(roots.size(), 3);
            UNIT_ASSERT_VALUES_EQUAL(consumers.size(), 1);
            UNIT_ASSERT(pair.Final["plan"]["subplans"].GetArraySafe().empty());

            bool sawNullableInnerKey = false;
            for (const auto& table :
                pair.Initial["schema"]["tables"].GetArraySafe())
            {
                if (!table["name"].GetStringSafe().Contains(
                        "/Root/RboExistsInner"))
                {
                    continue;
                }
                for (const auto& column :
                    table["columns"].GetArraySafe())
                {
                    if (column["name"].GetStringSafe() == "MatchKey") {
                        sawNullableInnerKey =
                            column["nullable"].GetBooleanSafe();
                    }
                }
            }
            UNIT_ASSERT(sawNullableInnerKey);
        }
    }

    Y_UNIT_TEST(RealHostCompletionAndHashPrefixIncludeAtomicStages) {
        TKikimrRunner kikimr;
        const TString query = R"(--!syntax_v1
                SELECT Key FROM `/Root/KeyValue` LIMIT 1;
            )";
        IKqpHost::TPrepareSettings settings;
        settings.YqlSelect = NSQLTranslation::EYqlSelect::Force;

        TVector<TRBOSemanticSnapshotBoundaryResultV1> complete;
        {
            NYql::TExprContext moduleContext;
            NYql::IModuleResolver::TPtr moduleResolver;
            UNIT_ASSERT(NYql::GetYqlDefaultModuleResolver(moduleContext, moduleResolver));

            auto sink = std::make_shared<TRecordingSemanticSnapshotSink>(10'000);
            auto host = MakeHost(kikimr.GetTestServer(), std::move(moduleResolver), sink);
            const auto prepared = kikimr.GetTestServer().GetRuntime()->RunCall([host, query, settings] {
                return host->SyncPrepareDataQuery(query, settings);
            });
            UNIT_ASSERT_C(prepared.Success(), prepared.Issues().ToString());
            complete = sink->Extract();
        }

        UNIT_ASSERT_VALUES_EQUAL(complete.size(), 2);
        UNIT_ASSERT(complete[0].Boundary == ERBOSemanticSnapshotBoundaryV1::Initial);
        UNIT_ASSERT(complete[1].Boundary == ERBOSemanticSnapshotBoundaryV1::Final);
        UNIT_ASSERT(complete[0].TransformationEvents.empty());
        UNIT_ASSERT(!complete[1].TransformationEvents.empty());
        UNIT_ASSERT(ParseSnapshot(complete[1])["stage_graph"].IsMap());

        std::optional<ui64> stageAssignmentOrdinal;
        std::optional<ui64> constantFoldingOrdinal;
        std::optional<ui64> hashPropagationOrdinal;
        const auto& events = complete[1].TransformationEvents;
        for (ui64 index = 0; index < events.size(); ++index) {
            const auto& event = events[index];
            UNIT_ASSERT_VALUES_EQUAL(event.Ordinal, index + 1);
            UNIT_ASSERT(!event.Stage.empty());
            UNIT_ASSERT(!event.Name.empty());

            if (event.Stage == "Assign physical stages") {
                UNIT_ASSERT(!stageAssignmentOrdinal);
                UNIT_ASSERT(event.Kind == ERBOTransformationEventKindV1::AtomicStageCommit);
                UNIT_ASSERT_VALUES_EQUAL(event.Name, "Assign physical stages");
                stageAssignmentOrdinal = event.Ordinal;
            } else if (event.Stage == "Constant folding stage") {
                UNIT_ASSERT(!constantFoldingOrdinal);
                UNIT_ASSERT(
                    event.Kind ==
                    ERBOTransformationEventKindV1::AtomicStageCommit);
                UNIT_ASSERT_VALUES_EQUAL(event.Name, "Fold constant expressions");
                constantFoldingOrdinal = event.Ordinal;
            } else if (event.Stage == "Hash function propagation") {
                UNIT_ASSERT(!hashPropagationOrdinal);
                UNIT_ASSERT(
                    event.Kind ==
                    ERBOTransformationEventKindV1::AtomicStageCommit);
                UNIT_ASSERT_VALUES_EQUAL(event.Name, "Propagate hash functions");
                hashPropagationOrdinal = event.Ordinal;
            }
        }

        UNIT_ASSERT(stageAssignmentOrdinal);
        UNIT_ASSERT(constantFoldingOrdinal);
        UNIT_ASSERT(hashPropagationOrdinal);
        UNIT_ASSERT(*stageAssignmentOrdinal < *hashPropagationOrdinal);
        UNIT_ASSERT(*constantFoldingOrdinal < *hashPropagationOrdinal);
        UNIT_ASSERT_VALUES_EQUAL(*hashPropagationOrdinal, events.size());

        TVector<TRBOSemanticSnapshotBoundaryResultV1> stopped;
        {
            NYql::TExprContext moduleContext;
            NYql::IModuleResolver::TPtr moduleResolver;
            UNIT_ASSERT(NYql::GetYqlDefaultModuleResolver(moduleContext, moduleResolver));

            auto sink = std::make_shared<TRecordingSemanticSnapshotSink>(
                *hashPropagationOrdinal);
            auto host = MakeHost(kikimr.GetTestServer(), std::move(moduleResolver), sink);
            const auto prepared = kikimr.GetTestServer().GetRuntime()->RunCall([host, query, settings] {
                return host->SyncPrepareDataQuery(query, settings);
            });
            UNIT_ASSERT(!prepared.Success());
            stopped = sink->Extract();
        }

        UNIT_ASSERT_VALUES_EQUAL(stopped.size(), 2);
        UNIT_ASSERT(stopped[0].Boundary == ERBOSemanticSnapshotBoundaryV1::Initial);
        UNIT_ASSERT(
            stopped[1].Boundary ==
            ERBOSemanticSnapshotBoundaryV1::TransformationPrefix);
        UNIT_ASSERT_VALUES_EQUAL(stopped[1].TransformationEvents.size(), events.size());
        for (ui64 index = 0; index < events.size(); ++index) {
            const auto& expected = events[index];
            const auto& actual = stopped[1].TransformationEvents[index];
            UNIT_ASSERT_VALUES_EQUAL(actual.Ordinal, expected.Ordinal);
            UNIT_ASSERT(actual.Kind == expected.Kind);
            UNIT_ASSERT_VALUES_EQUAL(actual.Stage, expected.Stage);
            UNIT_ASSERT_VALUES_EQUAL(actual.Name, expected.Name);
        }
        UNIT_ASSERT(ParseSnapshot(stopped[1])["stage_graph"].IsMap());
    }

    Y_UNIT_TEST(RealHostProducesTopSortAndMergeSnapshots) {
        TKikimrRunner kikimr;
        CreateOrderedColumnTable(kikimr);

        NYql::TExprContext moduleContext;
        NYql::IModuleResolver::TPtr moduleResolver;
        UNIT_ASSERT(NYql::GetYqlDefaultModuleResolver(moduleContext, moduleResolver));

        auto sink = std::make_shared<TRecordingSemanticSnapshotSink>();
        auto host = MakeHost(kikimr.GetTestServer(), std::move(moduleResolver), sink);
        const TString query = R"(--!syntax_v1
                SELECT A, B
                FROM `/Root/RboOrdered`
                ORDER BY A DESC, B ASC
                LIMIT 1;
            )";
        IKqpHost::TPrepareSettings settings;
        settings.YqlSelect = NSQLTranslation::EYqlSelect::Force;
        const auto prepared = kikimr.GetTestServer().GetRuntime()->RunCall([host, query, settings] {
            return host->SyncPrepareDataQuery(query, settings);
        });
        UNIT_ASSERT_C(prepared.Success(), prepared.Issues().ToString());

        const auto results = sink->Extract();
        UNIT_ASSERT_VALUES_EQUAL(results.size(), 2);
        UNIT_ASSERT(results[0].Boundary == ERBOSemanticSnapshotBoundaryV1::Initial);
        UNIT_ASSERT(results[1].Boundary == ERBOSemanticSnapshotBoundaryV1::Final);
        const auto initial = ParseSnapshot(results[0]);
        const auto final = ParseSnapshot(results[1]);

        const auto& initialSort = OnlyPlanNode(initial, "sort");
        AssertSort(initialSort, "undefined", false);
        const auto& initialLimit = OnlyPlanNode(initial, "limit");
        AssertLimit(initialLimit, "undefined");
        const auto initialProjects = PlanNodes(initial, "project");
        UNIT_ASSERT_VALUES_EQUAL(initialProjects.size(), 3);
        const NJson::TJsonValue* orderedProject = nullptr;
        for (const auto* project : initialProjects) {
            if ((*project)["input"].GetStringSafe() ==
                initialSort["id"].GetStringSafe())
            {
                orderedProject = project;
            }
        }
        UNIT_ASSERT(orderedProject);
        UNIT_ASSERT_VALUES_EQUAL(
            (*orderedProject)["ordered"].GetBooleanSafe(),
            true);
        UNIT_ASSERT_VALUES_EQUAL(
            initialLimit["input"].GetStringSafe(),
            (*orderedProject)["id"].GetStringSafe());

        const auto& finalSort = OnlyPlanNode(final, "sort");
        AssertSort(finalSort, "intermediate", true);
        // A final result projection now fixes the public output names
        // independently of the ordered copy immediately after the merge.
        UNIT_ASSERT_VALUES_EQUAL(PlanNodes(final, "project").size(), 2);
        const auto& finalLimit = OnlyPlanNode(final, "limit");
        AssertLimit(finalLimit, "final");
        const auto& finalProject = PlanNode(final, finalLimit["input"].GetStringSafe());
        UNIT_ASSERT_VALUES_EQUAL(finalProject["op"].GetStringSafe(), "project");
        UNIT_ASSERT(finalProject["ordered"].GetBooleanSafe());
        UNIT_ASSERT_VALUES_EQUAL(finalProject["input"].GetStringSafe(), finalSort["id"].GetStringSafe());
        for (const auto* snapshot : {&initial, &final}) {
            const auto& terminal = PlanNode(*snapshot, (*snapshot)["plan"]["root"].GetStringSafe());
            UNIT_ASSERT_VALUES_EQUAL(terminal["op"].GetStringSafe(), "project");
            UNIT_ASSERT(terminal["ordered"].GetBooleanSafe());
            UNIT_ASSERT_VALUES_EQUAL(terminal["input"].GetStringSafe(), OnlyPlanNode(*snapshot, "limit")["id"].GetStringSafe());
            const auto& order = OnlyPlanNode(*snapshot, "sort")["order"].GetArraySafe();
            UNIT_ASSERT_VALUES_EQUAL(SourceColumn(*snapshot, order[0]["column"].GetStringSafe()), "A");
            UNIT_ASSERT_VALUES_EQUAL(SourceColumn(*snapshot, order[1]["column"].GetStringSafe()), "B");
        }

        const auto& edges = final["stage_graph"]["edges"].GetArraySafe();
        UNIT_ASSERT_VALUES_EQUAL(edges.size(), 1);
        UNIT_ASSERT_VALUES_EQUAL(edges[0]["kind"].GetStringSafe(), "merge");
        UNIT_ASSERT_VALUES_EQUAL(
            edges[0]["order"].GetArraySafe(),
            finalSort["order"].GetArraySafe());

        const auto verdict = BuildVerificationProblem(results[0], results[1]);
        UNIT_ASSERT_VALUES_EQUAL(
            verdict["status"].GetStringSafe(),
            "VERIFIED_BOUNDED");
        UNIT_ASSERT_VALUES_EQUAL(verdict["row_bound"].GetIntegerSafe(), 2);
        UNIT_ASSERT_VALUES_EQUAL(verdict["task_bound"].GetIntegerSafe(), 2);
    }

    Y_UNIT_TEST(RealHostVerifiesStringAndUtf8TopSortAndMerge) {
        TKikimrRunner kikimr;
        CreateTextOrderedColumnTable(kikimr);

        NYql::TExprContext moduleContext;
        NYql::IModuleResolver::TPtr moduleResolver;
        UNIT_ASSERT(NYql::GetYqlDefaultModuleResolver(moduleContext, moduleResolver));

        auto sink = std::make_shared<TRecordingSemanticSnapshotSink>();
        auto host = MakeHost(kikimr.GetTestServer(), std::move(moduleResolver), sink);
        const TString query = R"(--!syntax_v1
                SELECT Bytes, Text
                FROM `/Root/RboTextOrdered`
                WHERE Bytes >= "binary\x00tail"
                    AND Text >= Utf8("Cafe\xCC\x81/привет")
                ORDER BY Bytes DESC, Text ASC
                LIMIT 1;
            )";
        IKqpHost::TPrepareSettings settings;
        settings.YqlSelect = NSQLTranslation::EYqlSelect::Force;
        const auto prepared = kikimr.GetTestServer().GetRuntime()->RunCall([host, query, settings] {
            return host->SyncPrepareDataQuery(query, settings);
        });
        UNIT_ASSERT_C(prepared.Success(), prepared.Issues().ToString());

        const auto results = sink->Extract();
        UNIT_ASSERT_VALUES_EQUAL(results.size(), 2);
        UNIT_ASSERT(results[0].Boundary == ERBOSemanticSnapshotBoundaryV1::Initial);
        UNIT_ASSERT(results[1].Boundary == ERBOSemanticSnapshotBoundaryV1::Final);
        const auto initial = ParseSnapshot(results[0]);
        const auto final = ParseSnapshot(results[1]);

        const auto assertTextSchema = [](const NJson::TJsonValue& snapshot) {
            THashMap<TString, TString> types;
            for (const auto& table : snapshot["schema"]["tables"].GetArraySafe()) {
                if (!table["name"].GetStringSafe().Contains("/Root/RboTextOrdered")) {
                    continue;
                }
                for (const auto& column : table["columns"].GetArraySafe()) {
                    types[column["name"].GetStringSafe()] =
                        column["type"].GetStringSafe();
                }
            }
            UNIT_ASSERT_VALUES_EQUAL(types["Bytes"], "String");
            UNIT_ASSERT_VALUES_EQUAL(types["Text"], "Utf8");
        };
        assertTextSchema(initial);
        assertTextSchema(final);

        TVector<const NJson::TJsonValue*> literals;
        CollectExpressions(initial["plan"], "literal", literals);
        THashMap<TString, TString> textLiterals;
        for (const auto* literal : literals) {
            const TString type = (*literal)["type"].GetStringSafe();
            if (type == "String" || type == "Utf8") {
                textLiterals[type] = (*literal)["value"].GetStringSafe();
            }
        }
        UNIT_ASSERT_VALUES_EQUAL(
            textLiterals["String"],
            TString("binary\0tail", 11));
        UNIT_ASSERT_VALUES_EQUAL(
            textLiterals["Utf8"],
            TString("Cafe\xCC\x81/привет"));

        const auto& initialSort = OnlyPlanNode(initial, "sort");
        AssertSort(initialSort, "undefined", false);
        AssertLimit(OnlyPlanNode(initial, "limit"), "undefined");

        const auto& finalSort = OnlyPlanNode(final, "sort");
        AssertSort(finalSort, "intermediate", true);
        AssertLimit(OnlyPlanNode(final, "limit"), "final");
        const auto& edges = final["stage_graph"]["edges"].GetArraySafe();
        UNIT_ASSERT_VALUES_EQUAL(edges.size(), 1);
        UNIT_ASSERT_VALUES_EQUAL(edges[0]["kind"].GetStringSafe(), "merge");
        UNIT_ASSERT_VALUES_EQUAL(
            edges[0]["order"].GetArraySafe(),
            finalSort["order"].GetArraySafe());

        const auto verdict = BuildVerificationProblem(results[0], results[1]);
        UNIT_ASSERT_VALUES_EQUAL(
            verdict["status"].GetStringSafe(),
            "VERIFIED_BOUNDED");
        UNIT_ASSERT_VALUES_EQUAL(verdict["row_bound"].GetIntegerSafe(), 2);
        UNIT_ASSERT_VALUES_EQUAL(verdict["task_bound"].GetIntegerSafe(), 2);
    }

    Y_UNIT_TEST(RealHostVerifiesRestrictedSubstring) {
        TKikimrRunner kikimr;
        CreateTextOrderedColumnTable(kikimr);

        NYql::TExprContext moduleContext;
        NYql::IModuleResolver::TPtr moduleResolver;
        UNIT_ASSERT(NYql::GetYqlDefaultModuleResolver(moduleContext, moduleResolver));

        auto sink = std::make_shared<TRecordingSemanticSnapshotSink>();
        auto host = MakeHost(kikimr.GetTestServer(), std::move(moduleResolver), sink);
        const TString query = R"(--!syntax_v1
                SELECT Id, Substring(Bytes, 1, 5) AS Prefix
                FROM `/Root/RboTextOrdered`;
            )";
        IKqpHost::TPrepareSettings settings;
        settings.YqlSelect = NSQLTranslation::EYqlSelect::Force;
        const auto prepared = kikimr.GetTestServer().GetRuntime()->RunCall([host, query, settings] {
            return host->SyncPrepareDataQuery(query, settings);
        });
        UNIT_ASSERT_C(prepared.Success(), prepared.Issues().ToString());

        const auto results = sink->Extract();
        UNIT_ASSERT_VALUES_EQUAL(results.size(), 2);
        UNIT_ASSERT(results[0].Boundary == ERBOSemanticSnapshotBoundaryV1::Initial);
        UNIT_ASSERT(results[1].Boundary == ERBOSemanticSnapshotBoundaryV1::Final);
        const auto initial = ParseSnapshot(results[0]);
        const auto final = ParseSnapshot(results[1]);

        const auto substringExpressions = [](const NJson::TJsonValue& snapshot) {
            TVector<const NJson::TJsonValue*> opaque;
            CollectExpressions(snapshot["plan"], "opaque", opaque);
            TVector<const NJson::TJsonValue*> result;
            for (const auto* expression : opaque) {
                if ((*expression)["fingerprint"].GetStringSafe().Contains("Substring")) {
                    result.push_back(expression);
                }
            }
            return result;
        };
        const auto initialSubstrings = substringExpressions(initial);
        const auto finalSubstrings = substringExpressions(final);
        UNIT_ASSERT_VALUES_EQUAL(initialSubstrings.size(), 1);
        UNIT_ASSERT_VALUES_EQUAL(finalSubstrings.size(), 1);
        const auto assertSubstring = [](const NJson::TJsonValue& expression) {
            UNIT_ASSERT_VALUES_EQUAL(expression["type"].GetStringSafe(), "String");
            UNIT_ASSERT(expression["nullable"].GetBooleanSafe());
            const auto& arguments = expression["args"].GetArraySafe();
            UNIT_ASSERT_VALUES_EQUAL(arguments.size(), 1);
            UNIT_ASSERT_VALUES_EQUAL(
                arguments[0]["kind"].GetStringSafe(),
                "column");
        };
        assertSubstring(*initialSubstrings[0]);
        assertSubstring(*finalSubstrings[0]);
        UNIT_ASSERT_VALUES_EQUAL(
            (*initialSubstrings[0])["fingerprint"].GetStringSafe(),
            (*finalSubstrings[0])["fingerprint"].GetStringSafe());

        const auto verdict = BuildVerificationProblem(results[0], results[1]);
        UNIT_ASSERT_VALUES_EQUAL(
            verdict["status"].GetStringSafe(),
            "VERIFIED_BOUNDED");
        UNIT_ASSERT_VALUES_EQUAL(verdict["row_bound"].GetIntegerSafe(), 2);
        UNIT_ASSERT_VALUES_EQUAL(verdict["task_bound"].GetIntegerSafe(), 2);
    }

    Y_UNIT_TEST(RealHostVerifiesBoundedStoredStringConcat) {
        TKikimrRunner kikimr;
        CreateTextOrderedColumnTable(kikimr);

        NYql::TExprContext moduleContext;
        NYql::IModuleResolver::TPtr moduleResolver;
        UNIT_ASSERT(NYql::GetYqlDefaultModuleResolver(moduleContext, moduleResolver));

        auto sink = std::make_shared<TRecordingSemanticSnapshotSink>();
        auto host = MakeHost(kikimr.GetTestServer(), std::move(moduleResolver), sink);
        const TString query = R"(--!syntax_v1
                SELECT
                    Id,
                    Coalesce(Bytes, '') || ':' AS Label
                FROM `/Root/RboTextOrdered`;
            )";
        IKqpHost::TPrepareSettings settings;
        settings.YqlSelect = NSQLTranslation::EYqlSelect::Force;
        const auto prepared = kikimr.GetTestServer().GetRuntime()->RunCall([host, query, settings] {
            return host->SyncPrepareDataQuery(query, settings);
        });
        UNIT_ASSERT_C(prepared.Success(), prepared.Issues().ToString());

        const auto results = sink->Extract();
        UNIT_ASSERT_VALUES_EQUAL(results.size(), 2);
        UNIT_ASSERT(results[0].Boundary == ERBOSemanticSnapshotBoundaryV1::Initial);
        UNIT_ASSERT(results[1].Boundary == ERBOSemanticSnapshotBoundaryV1::Final);
        const auto initial = ParseSnapshot(results[0]);
        const auto final = ParseSnapshot(results[1]);

        const auto concatExpression = [](const NJson::TJsonValue& snapshot) {
            TVector<const NJson::TJsonValue*> opaque;
            CollectExpressions(snapshot["plan"], "opaque", opaque);
            const NJson::TJsonValue* result = nullptr;
            for (const auto* expression : opaque) {
                if ((*expression)["fingerprint"].GetStringSafe().Contains("Concat")) {
                    UNIT_ASSERT(!result);
                    result = expression;
                }
            }
            UNIT_ASSERT(result);
            return result;
        };
        const auto* initialConcat = concatExpression(initial);
        const auto* finalConcat = concatExpression(final);
        const auto assertConcat = [](const NJson::TJsonValue& expression) {
            UNIT_ASSERT_VALUES_EQUAL(expression["type"].GetStringSafe(), "String");
            UNIT_ASSERT(!expression["nullable"].GetBooleanSafe());
            const auto& arguments = expression["args"].GetArraySafe();
            UNIT_ASSERT_VALUES_EQUAL(arguments.size(), 1);
            UNIT_ASSERT_VALUES_EQUAL(arguments[0]["kind"].GetStringSafe(), "column");
        };
        assertConcat(*initialConcat);
        assertConcat(*finalConcat);
        UNIT_ASSERT_VALUES_EQUAL(
            (*initialConcat)["fingerprint"].GetStringSafe(),
            (*finalConcat)["fingerprint"].GetStringSafe());

        const auto verdict = BuildVerificationProblem(results[0], results[1]);
        UNIT_ASSERT_VALUES_EQUAL(
            verdict["status"].GetStringSafe(),
            "VERIFIED_BOUNDED");
        UNIT_ASSERT_VALUES_EQUAL(verdict["row_bound"].GetIntegerSafe(), 2);
        UNIT_ASSERT_VALUES_EQUAL(verdict["task_bound"].GetIntegerSafe(), 2);
    }

    Y_UNIT_TEST(RealHostVerifiesExplicitIntegerArithmetic) {
        TKikimrRunner kikimr;
        CreateOrderedColumnTable(kikimr);

        NYql::TExprContext moduleContext;
        NYql::IModuleResolver::TPtr moduleResolver;
        UNIT_ASSERT(NYql::GetYqlDefaultModuleResolver(moduleContext, moduleResolver));

        auto sink = std::make_shared<TRecordingSemanticSnapshotSink>();
        auto host = MakeHost(kikimr.GetTestServer(), std::move(moduleResolver), sink);
        const TString query = R"(--!syntax_v1
                SELECT A + 1l AS Adjusted
                FROM `/Root/RboOrdered`;
            )";
        IKqpHost::TPrepareSettings settings;
        settings.YqlSelect = NSQLTranslation::EYqlSelect::Force;
        const auto prepared = kikimr.GetTestServer().GetRuntime()->RunCall([host, query, settings] {
            return host->SyncPrepareDataQuery(query, settings);
        });
        UNIT_ASSERT_C(prepared.Success(), prepared.Issues().ToString());

        const auto results = sink->Extract();
        UNIT_ASSERT_VALUES_EQUAL(results.size(), 2);
        const auto initial = ParseSnapshot(results[0]);
        const auto final = ParseSnapshot(results[1]);

        const auto additions = [](const NJson::TJsonValue& snapshot) {
            TVector<const NJson::TJsonValue*> result;
            for (const auto* project : PlanNodes(snapshot, "project")) {
                for (const auto& column : (*project)["columns"].GetArraySafe()) {
                    const auto& expression = column["expression"];
                    if (expression["kind"].GetStringSafe() == "add") {
                        result.push_back(&expression);
                    }
                }
            }
            return result;
        };

        const auto initialAdditions = additions(initial);
        const auto finalAdditions = additions(final);
        UNIT_ASSERT_VALUES_EQUAL(initialAdditions.size(), 1);
        UNIT_ASSERT_VALUES_EQUAL(finalAdditions.size(), 1);
        const auto assertAddition = [](const NJson::TJsonValue& expression) {
            UNIT_ASSERT_VALUES_EQUAL(expression["type"].GetStringSafe(), "Int64");
            UNIT_ASSERT(expression["nullable"].GetBooleanSafe());
            UNIT_ASSERT_VALUES_EQUAL(expression["left"]["kind"].GetStringSafe(), "column");
            UNIT_ASSERT_VALUES_EQUAL(expression["right"]["kind"].GetStringSafe(), "literal");
            UNIT_ASSERT_VALUES_EQUAL(expression["right"]["type"].GetStringSafe(), "Int64");
            UNIT_ASSERT_VALUES_EQUAL(expression["right"]["value"].GetIntegerSafe(), 1);
        };
        assertAddition(*initialAdditions[0]);
        assertAddition(*finalAdditions[0]);

        const auto verdict = BuildVerificationProblem(results[0], results[1]);
        UNIT_ASSERT_VALUES_EQUAL(
            verdict["status"].GetStringSafe(),
            "VERIFIED_BOUNDED");
        UNIT_ASSERT_VALUES_EQUAL(verdict["row_bound"].GetIntegerSafe(), 2);
        UNIT_ASSERT_VALUES_EQUAL(verdict["task_bound"].GetIntegerSafe(), 2);
    }

    Y_UNIT_TEST(RealHostVerifiesMixedSignedUnsignedComparison) {
        TKikimrRunner kikimr;
        CreateOrderedColumnTable(kikimr);

        NYql::TExprContext moduleContext;
        NYql::IModuleResolver::TPtr moduleResolver;
        UNIT_ASSERT(NYql::GetYqlDefaultModuleResolver(moduleContext, moduleResolver));

        auto sink = std::make_shared<TRecordingSemanticSnapshotSink>();
        auto host = MakeHost(kikimr.GetTestServer(), std::move(moduleResolver), sink);
        const TString query = R"(--!syntax_v1
                SELECT COUNT(*) > 1 AS HasMultipleRows
                FROM `/Root/RboOrdered`;
            )";
        IKqpHost::TPrepareSettings settings;
        settings.YqlSelect = NSQLTranslation::EYqlSelect::Force;
        const auto prepared = kikimr.GetTestServer().GetRuntime()->RunCall([host, query, settings] {
            return host->SyncPrepareDataQuery(query, settings);
        });
        UNIT_ASSERT_C(prepared.Success(), prepared.Issues().ToString());

        const auto results = sink->Extract();
        UNIT_ASSERT_VALUES_EQUAL(results.size(), 2);
        const auto initial = ParseSnapshot(results[0]);
        const auto final = ParseSnapshot(results[1]);

        const auto assertComparison = [](const NJson::TJsonValue& snapshot) {
            TVector<const NJson::TJsonValue*> comparisons;
            CollectExpressions(snapshot["plan"], "gt", comparisons);
            UNIT_ASSERT_VALUES_EQUAL(comparisons.size(), 1);
            const auto& comparison = *comparisons.front();
            UNIT_ASSERT_VALUES_EQUAL(
                comparison["left"]["kind"].GetStringSafe(),
                "column");
            UNIT_ASSERT_VALUES_EQUAL(
                comparison["right"]["type"].GetStringSafe(),
                "Int32");
            UNIT_ASSERT_VALUES_EQUAL(
                comparison["right"]["value"].GetIntegerSafe(),
                1);

            const TString leftColumn =
                comparison["left"]["column"].GetStringSafe();
            bool foundUint64AggregateOutput = false;
            for (const auto* aggregate : PlanNodes(snapshot, "aggregate")) {
                for (const auto& trait : (*aggregate)["aggregates"].GetArraySafe()) {
                    foundUint64AggregateOutput =
                        foundUint64AggregateOutput ||
                        (trait["output"].GetStringSafe() == leftColumn &&
                         trait["type"].GetStringSafe() == "Uint64");
                }
            }
            UNIT_ASSERT(foundUint64AggregateOutput);
        };
        assertComparison(initial);
        assertComparison(final);

        const auto verdict = BuildVerificationProblem(results[0], results[1]);
        UNIT_ASSERT_VALUES_EQUAL(
            verdict["status"].GetStringSafe(),
            "VERIFIED_BOUNDED");
        UNIT_ASSERT_VALUES_EQUAL(verdict["row_bound"].GetIntegerSafe(), 2);
        UNIT_ASSERT_VALUES_EQUAL(verdict["task_bound"].GetIntegerSafe(), 2);
    }

    Y_UNIT_TEST(RealHostVerifiesDirectNullableStringUnwrap) {
        TKikimrRunner kikimr;
        CreateSqlInColumnTable(kikimr);

        const auto pair = VerifyRealHostSnapshotPair(kikimr, R"(--!syntax_v1
            SELECT UNWRAP(S) AS RequiredString
            FROM `/Root/RboSqlIn`;
        )");

        const auto assertCheckedProjection = [](
            const NJson::TJsonValue& snapshot)
        {
            const NJson::TJsonValue* checked = nullptr;
            for (const auto* project : PlanNodes(snapshot, "project")) {
                for (const auto& column :
                     (*project)["columns"].GetArraySafe())
                {
                    if (!column["error_on_null"].IsBoolean() ||
                        !column["error_on_null"].GetBooleanSafe())
                    {
                        continue;
                    }
                    UNIT_ASSERT_C(
                        !checked,
                        NJson::WriteJson(snapshot, false));
                    checked = &column;
                }
            }
            UNIT_ASSERT_C(checked, NJson::WriteJson(snapshot, false));
            UNIT_ASSERT_VALUES_EQUAL(
                (*checked)["expression"]["kind"].GetStringSafe(),
                "column");
            UNIT_ASSERT(
                !(*checked)["expression"]["column"].GetStringSafe().empty());
        };

        assertCheckedProjection(pair.Initial);
        assertCheckedProjection(pair.Final);
    }

    Y_UNIT_TEST(RealRuntimeStringUnwrapEagerBoundaries) {
        auto kikimr = MakeTpcdsRunner();
        CreateRuntimeStringTable(kikimr);

        NYdb::TValueBuilder rows;
        rows.BeginList()
            .AddListItem()
                    .BeginStruct()
                    .AddMember("Id").Int64(1)
                    .AddMember("S").OptionalString("present")
                .EndStruct()
            .AddListItem()
                    .BeginStruct()
                    .AddMember("Id").Int64(2)
                    .AddMember("S").OptionalString(std::nullopt)
                .EndStruct()
            .EndList();
        const auto bulkResult = kikimr.GetTableClient()
            .BulkUpsert("/Root/RboRuntimeString", rows.Build())
            .GetValueSync();
        UNIT_ASSERT_C(
            bulkResult.IsSuccess(),
            bulkResult.GetIssues().ToString());

        auto rootSession = kikimr.GetTableClient()
            .CreateSession()
            .GetValueSync()
            .GetSession();
        const TString rootQuery = R"(
            SELECT UNWRAP(S)
            FROM `/Root/RboRuntimeString`
            WHERE Id = 2;
        )";
        const auto preparedRoot =
            rootSession.PrepareDataQuery(rootQuery).ExtractValueSync();
        UNIT_ASSERT_C(
            preparedRoot.IsSuccess(),
            preparedRoot.GetIssues().ToString());
        auto result = preparedRoot.GetQuery().Execute(
            NYdb::NTable::TTxControl::BeginTx().CommitTx())
            .ExtractValueSync();
        UNIT_ASSERT(!result.IsSuccess());
        UNIT_ASSERT_STRING_CONTAINS(
            result.GetIssues().ToString(),
            "Failed to unwrap empty optional");

        auto intersectSession = kikimr.GetTableClient()
            .CreateSession()
            .GetValueSync()
            .GetSession();
        const TString intersectQuery = R"(
            SELECT CAST("never" AS String) AS S
            FROM `/Root/RboRuntimeString`
            WHERE Id = 999
            INTERSECT
            SELECT UNWRAP(S) AS S
            FROM `/Root/RboRuntimeString`
            WHERE Id = 2;
        )";
        const auto prepared =
            intersectSession
                .PrepareDataQuery(intersectQuery)
                .ExtractValueSync();
        UNIT_ASSERT_C(prepared.IsSuccess(), prepared.GetIssues().ToString());

        const auto pair =
            VerifyRealHostSnapshotPair(kikimr, intersectQuery);
        const auto assertPrivateKeyedRhs = [](
            const NJson::TJsonValue& snapshot)
        {
            const NJson::TJsonValue* checkedProject = nullptr;
            TString checkedOutput;
            for (const auto* project : PlanNodes(snapshot, "project")) {
                for (const auto& column :
                     (*project)["columns"].GetArraySafe())
                {
                    if (
                        column["error_on_null"].IsBoolean() &&
                        column["error_on_null"].GetBooleanSafe())
                    {
                        UNIT_ASSERT_C(
                            !checkedProject,
                            NJson::WriteJson(snapshot, false));
                        checkedProject = project;
                        checkedOutput =
                            column["output"].GetStringSafe();
                    }
                }
            }
            UNIT_ASSERT_C(
                checkedProject,
                NJson::WriteJson(snapshot, false));
            const TString projectId =
                (*checkedProject)["id"].GetStringSafe();
            UNIT_ASSERT_VALUES_UNEQUAL(
                snapshot["plan"]["root"].GetStringSafe(),
                projectId);

            const NJson::TJsonValue* consumingJoin = nullptr;
            size_t consumerCount = 0;
            static const std::array<TStringBuf, 3> InputFields = {
                "input",
                "left",
                "right",
            };
            for (const auto& node :
                 snapshot["plan"]["nodes"].GetArraySafe())
            {
                for (const TStringBuf field : InputFields)
                {
                    if (
                        node[field].IsString() &&
                        node[field].GetStringSafe() == projectId)
                    {
                        ++consumerCount;
                    }
                }
                if (node["inputs"].IsArray()) {
                    for (const auto& input :
                         node["inputs"].GetArraySafe())
                    {
                        consumerCount +=
                            input["node"].IsString() &&
                            input["node"].GetStringSafe() == projectId;
                    }
                }
            }
            UNIT_ASSERT_VALUES_EQUAL(consumerCount, 1);
            for (const auto* join : PlanNodes(snapshot, "join")) {
                if (
                    (*join)["kind"].GetStringSafe() == "left_semi" &&
                    (*join)["right"].GetStringSafe() == projectId)
                {
                    UNIT_ASSERT_C(
                        !consumingJoin,
                        NJson::WriteJson(snapshot, false));
                    consumingJoin = join;
                }
            }
            UNIT_ASSERT_C(
                consumingJoin,
                NJson::WriteJson(snapshot, false));
            bool keyed = false;
            for (const auto& key :
                 (*consumingJoin)["keys"].GetArraySafe())
            {
                keyed =
                    keyed ||
                    key["right"].GetStringSafe() == checkedOutput;
            }
            UNIT_ASSERT_C(keyed, NJson::WriteJson(snapshot, false));
        };
        assertPrivateKeyedRhs(pair.Initial);
        assertPrivateKeyedRhs(pair.Final);

        result = prepared.GetQuery().Execute(
            NYdb::NTable::TTxControl::BeginTx().CommitTx())
            .ExtractValueSync();
        UNIT_ASSERT(!result.IsSuccess());
        UNIT_ASSERT_STRING_CONTAINS(
            result.GetIssues().ToString(),
            "Failed to unwrap empty optional");
    }

    Y_UNIT_TEST(RealRuntimeStringUnwrapOrderLimitDemand) {
        const TString query = R"(
            SELECT UNWRAP(S) AS RequiredString
            FROM `/Root/RboRuntimeString`
            ORDER BY Id
            LIMIT 1;
        )";

        // Ids 1 and 4 map to opposite halves of the ColumnShard hash space.
        // With separate read actors the two shards can feed the same task.
        // Bind one scan per shard so the test exercises both layouts.
        {
            auto legacy = MakeTpcdsRunner(false, 2);
            CreateRuntimeStringTable(legacy, 2);
            const auto result = ObserveRuntimeStringDemand(legacy, query, std::nullopt);
            UNIT_ASSERT_C(result.Success, result.Issues);
            UNIT_ASSERT_VALUES_EQUAL(result.Rows, TVector<TString>({"present"}));
        }

        {
            auto local = MakeTpcdsRunner(true, 1);
            CreateRuntimeStringTable(local, 1);
            const auto result = ObserveRuntimeStringDemand(local, query, std::nullopt);
            UNIT_ASSERT_C(result.Success, result.Issues);
            UNIT_ASSERT_VALUES_EQUAL(result.Rows, TVector<TString>({"present"}));
        }

        auto kikimr = MakeTpcdsRunner(true, 2);
        CreateRuntimeStringTable(kikimr, 2);
        const auto plans = CaptureBoundaries(kikimr, query, true);
        const auto verdict = BuildVerificationProblem(plans.front(), plans.back(), 10'000, EVerificationMode::NativeEndpoint, query);
        UNIT_ASSERT_VALUES_EQUAL_C(verdict["status"].GetStringSafe(), "UNKNOWN", NJson::WriteJson(verdict, false));
        UNIT_ASSERT_STRING_CONTAINS(verdict["reason"].GetStringSafe(), "unwrap may receive NULL");
        const auto& restricted = verdict["restricted_proofs"]["not_null_columns"];
        UNIT_ASSERT_VALUES_EQUAL(restricted["status"].GetStringSafe(), "VERIFIED_BOUNDED");
        const auto& columns = restricted["not_null_columns"].GetArraySafe();
        UNIT_ASSERT_VALUES_EQUAL(columns.size(), 1);
        UNIT_ASSERT_VALUES_EQUAL(columns[0]["column"].GetStringSafe(), "S");

        // Each task projects its own TopSort winner before the global LIMIT.
        // The second task must evaluate UNWRAP(NULL) on this layout.
        const auto failing = ObserveRuntimeStringDemand(kikimr, query, std::nullopt);
        UNIT_ASSERT_C(!failing.Success, "Revisit the NULL witness if projection pushdown has changed");
        UNIT_ASSERT_STRING_CONTAINS(failing.Issues, "Failed to unwrap empty optional");
        const auto control = ObserveRuntimeStringDemand(kikimr, query, std::string("unused"));
        UNIT_ASSERT_C(control.Success, control.Issues);
        UNIT_ASSERT_VALUES_EQUAL(control.Rows, TVector<TString>({"present"}));
    }

    Y_UNIT_TEST(RealHostVerifiesStaticSqlInWithNullableLookups) {
        TKikimrRunner kikimr;
        CreateSqlInColumnTable(kikimr);

        NYql::TExprContext moduleContext;
        NYql::IModuleResolver::TPtr moduleResolver;
        UNIT_ASSERT(NYql::GetYqlDefaultModuleResolver(moduleContext, moduleResolver));

        auto sink = std::make_shared<TRecordingSemanticSnapshotSink>();
        auto host = MakeHost(kikimr.GetTestServer(), std::move(moduleResolver), sink);
        const TString query = R"(--!syntax_v1
                SELECT
                    S IN ('first', 'second') AS StringMatched,
                    N IN (1, 2) AS IntegerMatched
                FROM `/Root/RboSqlIn`;
            )";
        IKqpHost::TPrepareSettings settings;
        settings.YqlSelect = NSQLTranslation::EYqlSelect::Force;
        const auto prepared = kikimr.GetTestServer().GetRuntime()->RunCall([host, query, settings] {
            return host->SyncPrepareDataQuery(query, settings);
        });
        UNIT_ASSERT_C(prepared.Success(), prepared.Issues().ToString());

        const auto results = sink->Extract();
        UNIT_ASSERT_VALUES_EQUAL(results.size(), 2);
        UNIT_ASSERT(results[0].Boundary == ERBOSemanticSnapshotBoundaryV1::Initial);
        UNIT_ASSERT(results[1].Boundary == ERBOSemanticSnapshotBoundaryV1::Final);
        const auto initial = ParseSnapshot(results[0]);
        ParseSnapshot(results[1]);

        TVector<const NJson::TJsonValue*> memberships;
        for (const auto* project : PlanNodes(initial, "project")) {
            for (const auto& column : (*project)["columns"].GetArraySafe()) {
                const auto& expression = column["expression"];
                if (expression["kind"].GetStringSafe() == "in") {
                    memberships.push_back(&expression);
                }
            }
        }
        UNIT_ASSERT_VALUES_EQUAL(memberships.size(), 2);
        THashMap<TString, const NJson::TJsonValue*> byItemType;
        for (const auto* membership : memberships) {
            UNIT_ASSERT_VALUES_EQUAL(membership->GetMapSafe().size(), 3);
            UNIT_ASSERT_VALUES_EQUAL(
                (*membership)["lookup"]["kind"].GetStringSafe(),
                "column");
            const auto& items = (*membership)["items"].GetArraySafe();
            UNIT_ASSERT_VALUES_EQUAL(items.size(), 2);
            byItemType.emplace(items[0]["type"].GetStringSafe(), membership);
        }
        UNIT_ASSERT_VALUES_EQUAL(byItemType.size(), 2);
        const auto& stringItems = (*byItemType.at("String"))["items"].GetArraySafe();
        UNIT_ASSERT_VALUES_EQUAL(stringItems[0]["value"].GetStringSafe(), "first");
        UNIT_ASSERT_VALUES_EQUAL(stringItems[1]["value"].GetStringSafe(), "second");
        const auto& integerItems = (*byItemType.at("Int32"))["items"].GetArraySafe();
        UNIT_ASSERT_VALUES_EQUAL(integerItems[0]["value"].GetIntegerSafe(), 1);
        UNIT_ASSERT_VALUES_EQUAL(integerItems[1]["value"].GetIntegerSafe(), 2);

        const auto verdict = BuildVerificationProblem(results[0], results[1]);
        UNIT_ASSERT_VALUES_EQUAL(
            verdict["status"].GetStringSafe(),
            "VERIFIED_BOUNDED");
        UNIT_ASSERT_VALUES_EQUAL(verdict["row_bound"].GetIntegerSafe(), 2);
        UNIT_ASSERT_VALUES_EQUAL(verdict["task_bound"].GetIntegerSafe(), 2);
    }

    Y_UNIT_TEST(RealHostVerifiesDecimalComparison) {
        auto kikimr = MakeTpcdsRunner();
        CreateDecimalColumnTable(kikimr);

        NYql::TExprContext moduleContext;
        NYql::IModuleResolver::TPtr moduleResolver;
        UNIT_ASSERT(NYql::GetYqlDefaultModuleResolver(moduleContext, moduleResolver));

        auto sink = std::make_shared<TRecordingSemanticSnapshotSink>();
        auto host = MakeHost(kikimr.GetTestServer(), std::move(moduleResolver), sink);
        const TString query = R"(--!syntax_v1
                SELECT Id
                FROM `/Root/RboDecimal`
                WHERE D BETWEEN Decimal("100", 12, 2)
                    AND Decimal("150", 12, 2);
            )";
        IKqpHost::TPrepareSettings settings;
        settings.YqlSelect = NSQLTranslation::EYqlSelect::Force;
        const auto prepared = kikimr.GetTestServer().GetRuntime()->RunCall([host, query, settings] {
            return host->SyncPrepareDataQuery(query, settings);
        });
        UNIT_ASSERT_C(prepared.Success(), prepared.Issues().ToString());

        const auto results = sink->Extract();
        UNIT_ASSERT_VALUES_EQUAL(results.size(), 2);
        UNIT_ASSERT(results[0].Boundary == ERBOSemanticSnapshotBoundaryV1::Initial);
        UNIT_ASSERT(results[1].Boundary == ERBOSemanticSnapshotBoundaryV1::Final);
        const auto initial = ParseSnapshot(results[0]);
        const auto final = ParseSnapshot(results[1]);

        const auto assertDecimalPredicate = [](const NJson::TJsonValue& snapshot, const NJson::TJsonValue& predicate) {
            TVector<const NJson::TJsonValue*> comparisons;
            CollectConjuncts(predicate, comparisons);
            UNIT_ASSERT_VALUES_EQUAL(comparisons.size(), 2);

            THashSet<TString> kinds;
            THashSet<TString> scaledValues;
            for (const auto* comparison : comparisons) {
                kinds.insert((*comparison)["kind"].GetStringSafe());
                UNIT_ASSERT_VALUES_EQUAL(
                    (*comparison)["left"]["kind"].GetStringSafe(),
                    "column");
                UNIT_ASSERT_VALUES_EQUAL(
                    SourceColumn(snapshot, (*comparison)["left"]["column"].GetStringSafe()), "D");
                const auto& literal = (*comparison)["right"];
                UNIT_ASSERT_VALUES_EQUAL(literal["kind"].GetStringSafe(), "literal");
                UNIT_ASSERT_VALUES_EQUAL(
                    literal["type"].GetStringSafe(),
                    "Decimal(12,2)");
                UNIT_ASSERT_VALUES_EQUAL(
                    literal["value"]["kind"].GetStringSafe(),
                    "finite");
                scaledValues.insert(literal["value"]["scaled"].GetStringSafe());
            }
            UNIT_ASSERT_VALUES_EQUAL(kinds, THashSet<TString>({"gte", "lte"}));
            UNIT_ASSERT_VALUES_EQUAL(
                scaledValues,
                THashSet<TString>({"10000", "15000"}));
        };

        const auto& initialScan = OnlyPlanNode(initial, "scan");
        UNIT_ASSERT(initialScan["predicate"].IsNull());
        assertDecimalPredicate(initial, OnlyPlanNode(initial, "filter")["predicate"]);

        const auto finalFilters = PlanNodes(final, "filter");
        UNIT_ASSERT_VALUES_EQUAL(finalFilters.size(), 1);
        assertDecimalPredicate(final, (*finalFilters.front())["predicate"]);
        UNIT_ASSERT(OnlyPlanNode(final, "scan")["predicate"].IsNull());

        const auto verdict = BuildVerificationProblem(results[0], results[1]);
        UNIT_ASSERT_VALUES_EQUAL(
            verdict["status"].GetStringSafe(),
            "VERIFIED_BOUNDED");
        UNIT_ASSERT_VALUES_EQUAL(verdict["row_bound"].GetIntegerSafe(), 2);
        UNIT_ASSERT_VALUES_EQUAL(verdict["task_bound"].GetIntegerSafe(), 2);
    }

    Y_UNIT_TEST(RealHostVerifiesDecimalArithmetic) {
        auto kikimr = MakeTpcdsRunner();
        CreateDecimalColumnTable(kikimr);

        NYql::TExprContext moduleContext;
        NYql::IModuleResolver::TPtr moduleResolver;
        UNIT_ASSERT(NYql::GetYqlDefaultModuleResolver(moduleContext, moduleResolver));

        auto sink = std::make_shared<TRecordingSemanticSnapshotSink>();
        auto host = MakeHost(kikimr.GetTestServer(), std::move(moduleResolver), sink);
        const TString query = R"(--!syntax_v1
                SELECT
                    D + Decimal("1.25", 7, 2) AS DecimalSum,
                    D - Decimal("0.50", 7, 2) AS DecimalDifference,
                    D * Decimal("2.00", 7, 2) AS DecimalProduct,
                    D * 3 AS IntegerProduct,
                    3 * D AS ReversedIntegerProduct,
                    D / Decimal("2.00", 7, 2) AS DecimalQuotient,
                    D / 4 AS IntegerQuotient
                FROM `/Root/RboDecimal`;
            )";
        IKqpHost::TPrepareSettings settings;
        settings.YqlSelect = NSQLTranslation::EYqlSelect::Force;
        const auto prepared = kikimr.GetTestServer().GetRuntime()->RunCall([host, query, settings] {
            return host->SyncPrepareDataQuery(query, settings);
        });
        UNIT_ASSERT_C(prepared.Success(), prepared.Issues().ToString());

        const auto results = sink->Extract();
        UNIT_ASSERT_VALUES_EQUAL(results.size(), 2);
        UNIT_ASSERT(results[0].Boundary == ERBOSemanticSnapshotBoundaryV1::Initial);
        UNIT_ASSERT(results[1].Boundary == ERBOSemanticSnapshotBoundaryV1::Final);

        const auto assertArithmetic = [](const NJson::TJsonValue& snapshot) {
            TVector<const NJson::TJsonValue*> expressions;
            for (const auto* project : PlanNodes(snapshot, "project")) {
                for (const auto& column : (*project)["columns"].GetArraySafe()) {
                    const auto& expression = column["expression"];
                    const TString kind = expression["kind"].GetStringSafe();
                    if ((kind == "add" || kind == "sub" || kind == "mul" ||
                         kind == "div") &&
                        expression["type"].GetStringSafe() == "Decimal(7,2)")
                    {
                        expressions.push_back(&expression);
                    }
                }
            }
            UNIT_ASSERT_VALUES_EQUAL(expressions.size(), 7);

            THashMap<TString, ui32> kindCounts;
            THashSet<TString> rightTypes;
            THashSet<TString> scaledValues;
            THashSet<i64> integerValues;
            for (const auto* expression : expressions) {
                ++kindCounts[(*expression)["kind"].GetStringSafe()];
                UNIT_ASSERT((*expression)["nullable"].GetBooleanSafe());
                UNIT_ASSERT_VALUES_EQUAL(
                    (*expression)["left"]["kind"].GetStringSafe(),
                    "column");
                const auto& right = (*expression)["right"];
                UNIT_ASSERT_VALUES_EQUAL(right["kind"].GetStringSafe(), "literal");
                const TString rightType = right["type"].GetStringSafe();
                rightTypes.insert(rightType);
                if (rightType == "Decimal(7,2)") {
                    UNIT_ASSERT_VALUES_EQUAL(
                        right["value"]["kind"].GetStringSafe(),
                        "finite");
                    scaledValues.insert(
                        right["value"]["scaled"].GetStringSafe());
                } else {
                    UNIT_ASSERT_VALUES_EQUAL(rightType, "Int32");
                    integerValues.insert(right["value"].GetIntegerSafe());
                }
            }
            UNIT_ASSERT_VALUES_EQUAL(kindCounts["add"], 1);
            UNIT_ASSERT_VALUES_EQUAL(kindCounts["sub"], 1);
            UNIT_ASSERT_VALUES_EQUAL(kindCounts["mul"], 3);
            UNIT_ASSERT_VALUES_EQUAL(kindCounts["div"], 2);
            UNIT_ASSERT_VALUES_EQUAL(
                rightTypes,
                THashSet<TString>({"Decimal(7,2)", "Int32"}));
            UNIT_ASSERT_VALUES_EQUAL(
                scaledValues,
                THashSet<TString>({"50", "125", "200"}));
            UNIT_ASSERT_VALUES_EQUAL(
                integerValues,
                THashSet<i64>({3, 4}));
        };

        assertArithmetic(ParseSnapshot(results[0]));
        assertArithmetic(ParseSnapshot(results[1]));

        const auto verdict = BuildVerificationProblem(results[0], results[1]);
        UNIT_ASSERT_VALUES_EQUAL(
            verdict["status"].GetStringSafe(),
            "VERIFIED_BOUNDED");
        UNIT_ASSERT_VALUES_EQUAL(verdict["row_bound"].GetIntegerSafe(), 2);
        UNIT_ASSERT_VALUES_EQUAL(verdict["task_bound"].GetIntegerSafe(), 2);
    }

    Y_UNIT_TEST(RealHostVerifiesIntegralSafeCastToDecimal) {
        auto kikimr = MakeTpcdsRunner();
        CreateDecimalColumnTable(kikimr);

        NYql::TExprContext moduleContext;
        NYql::IModuleResolver::TPtr moduleResolver;
        UNIT_ASSERT(NYql::GetYqlDefaultModuleResolver(moduleContext, moduleResolver));

        auto sink = std::make_shared<TRecordingSemanticSnapshotSink>();
        auto host = MakeHost(kikimr.GetTestServer(), std::move(moduleResolver), sink);
        const TString query = R"(--!syntax_v1
                SELECT
                    CAST(COUNT(*) AS Decimal(15, 4)) /
                    CAST(1 + COUNT(*) AS Decimal(15, 4)) AS Ratio
                FROM `/Root/RboDecimal`;
            )";
        IKqpHost::TPrepareSettings settings;
        settings.YqlSelect = NSQLTranslation::EYqlSelect::Force;
        const auto prepared = kikimr.GetTestServer().GetRuntime()->RunCall([host, query, settings] {
            return host->SyncPrepareDataQuery(query, settings);
        });
        UNIT_ASSERT_C(prepared.Success(), prepared.Issues().ToString());

        const auto results = sink->Extract();
        UNIT_ASSERT_VALUES_EQUAL(results.size(), 2);
        UNIT_ASSERT(results[0].Boundary == ERBOSemanticSnapshotBoundaryV1::Initial);
        UNIT_ASSERT(results[1].Boundary == ERBOSemanticSnapshotBoundaryV1::Final);
        const auto initial = ParseSnapshot(results[0]);
        const auto final = ParseSnapshot(results[1]);

        const auto assertCasts = [](const NJson::TJsonValue& snapshot) {
            TVector<const NJson::TJsonValue*> casts;
            CollectExpressions(snapshot["plan"], "cast_decimal", casts);
            UNIT_ASSERT_VALUES_EQUAL(casts.size(), 2);
            for (const auto* cast : casts) {
                UNIT_ASSERT_VALUES_EQUAL(cast->GetMapSafe().size(), 5);
                UNIT_ASSERT_VALUES_EQUAL(
                    (*cast)["source_type"].GetStringSafe(),
                    "Uint64");
                UNIT_ASSERT_VALUES_EQUAL(
                    (*cast)["type"].GetStringSafe(),
                    "Decimal(15,4)");
                UNIT_ASSERT(!(*cast)["nullable"].GetBooleanSafe());
                const auto& argument = (*cast)["arg"];
                const TString argumentKind = argument["kind"].GetStringSafe();
                UNIT_ASSERT_C(
                    argumentKind == "column" || argumentKind == "add" ||
                        argumentKind == "opaque",
                    NJson::WriteJson(argument, false, true));
                if (argumentKind != "column") {
                    UNIT_ASSERT_VALUES_EQUAL(
                        argument["type"].GetStringSafe(),
                        "Uint64");
                    UNIT_ASSERT(!argument["nullable"].GetBooleanSafe());
                }
            }

            TVector<const NJson::TJsonValue*> divisions;
            CollectExpressions(snapshot["plan"], "div", divisions);
            UNIT_ASSERT_VALUES_EQUAL(divisions.size(), 1);
            UNIT_ASSERT_VALUES_EQUAL(
                (*divisions.front())["type"].GetStringSafe(),
                "Decimal(15,4)");
            UNIT_ASSERT(!(*divisions.front())["nullable"].GetBooleanSafe());
        };
        assertCasts(initial);
        assertCasts(final);

        UNIT_ASSERT_VALUES_EQUAL(PlanNodes(initial, "aggregate").size(), 1);
        UNIT_ASSERT_VALUES_EQUAL(PlanNodes(final, "aggregate").size(), 2);

        const auto verdict = BuildVerificationProblem(results[0], results[1]);
        UNIT_ASSERT_VALUES_EQUAL(
            verdict["status"].GetStringSafe(),
            "VERIFIED_BOUNDED");
        UNIT_ASSERT_VALUES_EQUAL(verdict["row_bound"].GetIntegerSafe(), 2);
        UNIT_ASSERT_VALUES_EQUAL(verdict["task_bound"].GetIntegerSafe(), 2);
    }

    Y_UNIT_TEST(RealHostVerifiesNullableExactSafeCastsToDecimal) {
        auto kikimr = MakeTpcdsRunner();
        CreateExistsColumnTables(kikimr);

        const auto pair = VerifyRealHostSnapshotPair(kikimr, R"(--!syntax_v1
                SELECT
                    CAST(Payload AS Decimal(12, 2)) AS FromInteger,
                    CAST(Amount AS Decimal(12, 2)) AS FromDecimal
                FROM `/Root/RboExistsInner`;
            )");

        const auto assertCasts = [](const NJson::TJsonValue& snapshot) {
            TVector<const NJson::TJsonValue*> casts;
            CollectExpressions(snapshot["plan"], "cast_decimal", casts);
            UNIT_ASSERT_VALUES_EQUAL(casts.size(), 2);

            THashSet<TString> sources;
            THashSet<TString> auditedSourceTypes;
            for (const auto* cast : casts) {
                UNIT_ASSERT_VALUES_EQUAL(cast->GetMapSafe().size(), 5);
                UNIT_ASSERT_VALUES_EQUAL(
                    (*cast)["type"].GetStringSafe(),
                    "Decimal(12,2)");
                UNIT_ASSERT((*cast)["nullable"].GetBooleanSafe());
                auditedSourceTypes.insert(
                    (*cast)["source_type"].GetStringSafe());

                const auto& argument = (*cast)["arg"];
                UNIT_ASSERT_VALUES_EQUAL(
                    argument["kind"].GetStringSafe(),
                    "column");
                sources.insert(SourceColumn(snapshot, argument["column"].GetStringSafe()));
            }
            const THashSet<TString> expectedSources = {
                "Payload",
                "Amount",
            };
            UNIT_ASSERT_VALUES_EQUAL(sources, expectedSources);
            const THashSet<TString> expectedAuditedSourceTypes = {
                "Int64",
                "Decimal(7,2)",
            };
            UNIT_ASSERT_VALUES_EQUAL(
                auditedSourceTypes,
                expectedAuditedSourceTypes);

            THashMap<TString, TString> sourceTypes;
            for (const auto& table :
                snapshot["schema"]["tables"].GetArraySafe())
            {
                if (!table["name"].GetStringSafe().Contains(
                    "/Root/RboExistsInner"))
                {
                    continue;
                }
                for (const auto& column : table["columns"].GetArraySafe()) {
                    const TString name = column["name"].GetStringSafe();
                    if (name == "Payload" || name == "Amount") {
                        UNIT_ASSERT(column["nullable"].GetBooleanSafe());
                        sourceTypes[name] = column["type"].GetStringSafe();
                    }
                }
            }
            const THashMap<TString, TString> expectedSourceTypes = {
                {"Payload", "Int64"},
                {"Amount", "Decimal(7,2)"},
            };
            UNIT_ASSERT_VALUES_EQUAL(sourceTypes, expectedSourceTypes);
        };

        assertCasts(pair.Initial);
        assertCasts(pair.Final);
    }

    Y_UNIT_TEST(RealHostVerifiesDecimalSumPhases) {
        auto kikimr = MakeTpcdsRunner();
        CreateDecimalColumnTable(kikimr);

        NYql::TExprContext moduleContext;
        NYql::IModuleResolver::TPtr moduleResolver;
        UNIT_ASSERT(NYql::GetYqlDefaultModuleResolver(moduleContext, moduleResolver));

        auto sink = std::make_shared<TRecordingSemanticSnapshotSink>();
        auto host = MakeHost(kikimr.GetTestServer(), std::move(moduleResolver), sink);
        const TString query = R"(--!syntax_v1
                SELECT SUM(D) AS Total
                FROM `/Root/RboDecimal`;
            )";
        IKqpHost::TPrepareSettings settings;
        settings.YqlSelect = NSQLTranslation::EYqlSelect::Force;
        const auto prepared = kikimr.GetTestServer().GetRuntime()->RunCall([host, query, settings] {
            return host->SyncPrepareDataQuery(query, settings);
        });
        UNIT_ASSERT_C(prepared.Success(), prepared.Issues().ToString());

        const auto results = sink->Extract();
        UNIT_ASSERT_VALUES_EQUAL(results.size(), 2);
        UNIT_ASSERT(results[0].Boundary == ERBOSemanticSnapshotBoundaryV1::Initial);
        UNIT_ASSERT(results[1].Boundary == ERBOSemanticSnapshotBoundaryV1::Final);
        const auto initial = ParseSnapshot(results[0]);
        const auto final = ParseSnapshot(results[1]);

        const auto assertSum = [](
            const NJson::TJsonValue& aggregate,
            TStringBuf phase,
            TStringBuf input)
        {
            UNIT_ASSERT_VALUES_EQUAL(
                aggregate["phase"].GetStringSafe(),
                phase);
            const auto& traits = aggregate["aggregates"].GetArraySafe();
            UNIT_ASSERT_VALUES_EQUAL(traits.size(), 1);
            UNIT_ASSERT_VALUES_EQUAL(traits[0]["input"].GetStringSafe(), input);
            UNIT_ASSERT_VALUES_EQUAL(
                traits[0]["function"].GetStringSafe(),
                "sum");
            UNIT_ASSERT_VALUES_EQUAL(
                traits[0]["type"].GetStringSafe(),
                "Decimal(35,2)");
            UNIT_ASSERT(traits[0]["nullable"].GetBooleanSafe());
        };

        const auto initialAggregates = PlanNodes(initial, "aggregate");
        UNIT_ASSERT_VALUES_EQUAL(initialAggregates.size(), 1);
        const auto initialInput = (*initialAggregates.front())["aggregates"][0]["input"].GetStringSafe();
        UNIT_ASSERT_VALUES_EQUAL(SourceColumn(initial, initialInput), "D");
        assertSum(*initialAggregates.front(), "undefined", initialInput);

        const auto finalAggregates = PlanNodes(final, "aggregate");
        UNIT_ASSERT_VALUES_EQUAL(finalAggregates.size(), 2);
        const NJson::TJsonValue* intermediate = nullptr;
        const NJson::TJsonValue* finalAggregate = nullptr;
        for (const auto* aggregate : finalAggregates) {
            const TString phase = (*aggregate)["phase"].GetStringSafe();
            if (phase == "intermediate") {
                intermediate = aggregate;
            } else if (phase == "final") {
                finalAggregate = aggregate;
            }
        }
        UNIT_ASSERT(intermediate);
        UNIT_ASSERT(finalAggregate);
        const auto partialInput = (*intermediate)["aggregates"][0]["input"].GetStringSafe();
        UNIT_ASSERT_VALUES_EQUAL(SourceColumn(final, partialInput), "D");
        assertSum(*intermediate, "intermediate", partialInput);
        const TString partialOutput =
            (*intermediate)["aggregates"][0]["output"].GetStringSafe();
        assertSum(*finalAggregate, "final", partialOutput);

        const auto& edges = final["stage_graph"]["edges"].GetArraySafe();
        UNIT_ASSERT_VALUES_EQUAL(edges.size(), 1);
        UNIT_ASSERT_VALUES_EQUAL(edges[0]["kind"].GetStringSafe(), "union_all");
        UNIT_ASSERT(!edges[0]["parallel"].GetBooleanSafe());

        const auto verdict = BuildVerificationProblem(results[0], results[1]);
        UNIT_ASSERT_VALUES_EQUAL(
            verdict["status"].GetStringSafe(),
            "VERIFIED_BOUNDED");
        UNIT_ASSERT_VALUES_EQUAL(verdict["row_bound"].GetIntegerSafe(), 2);
        UNIT_ASSERT_VALUES_EQUAL(verdict["task_bound"].GetIntegerSafe(), 2);
    }

    Y_UNIT_TEST(RealHostVerifiesDecimalTopSortAndMerge) {
        auto kikimr = MakeTpcdsRunner();
        CreateDecimalColumnTable(kikimr);

        NYql::TExprContext moduleContext;
        NYql::IModuleResolver::TPtr moduleResolver;
        UNIT_ASSERT(NYql::GetYqlDefaultModuleResolver(moduleContext, moduleResolver));

        auto sink = std::make_shared<TRecordingSemanticSnapshotSink>();
        auto host = MakeHost(kikimr.GetTestServer(), std::move(moduleResolver), sink);
        const TString query = R"(--!syntax_v1
                SELECT Id, D
                FROM `/Root/RboDecimal`
                ORDER BY D DESC
                LIMIT 1;
            )";
        IKqpHost::TPrepareSettings settings;
        settings.YqlSelect = NSQLTranslation::EYqlSelect::Force;
        const auto prepared = kikimr.GetTestServer().GetRuntime()->RunCall([host, query, settings] {
            return host->SyncPrepareDataQuery(query, settings);
        });
        UNIT_ASSERT_C(prepared.Success(), prepared.Issues().ToString());

        const auto results = sink->Extract();
        UNIT_ASSERT_VALUES_EQUAL(results.size(), 2);
        UNIT_ASSERT(results[0].Boundary == ERBOSemanticSnapshotBoundaryV1::Initial);
        UNIT_ASSERT(results[1].Boundary == ERBOSemanticSnapshotBoundaryV1::Final);
        const auto initial = ParseSnapshot(results[0]);
        const auto final = ParseSnapshot(results[1]);

        const auto assertDecimalSort = [](const NJson::TJsonValue& sort) {
            const auto& order = sort["order"].GetArraySafe();
            UNIT_ASSERT_VALUES_EQUAL(order.size(), 1);
            UNIT_ASSERT(!order[0]["ascending"].GetBooleanSafe());
            UNIT_ASSERT(!order[0]["nulls_first"].GetBooleanSafe());
        };
        const auto& initialSort = OnlyPlanNode(initial, "sort");
        const auto& finalSort = OnlyPlanNode(final, "sort");
        assertDecimalSort(initialSort);
        assertDecimalSort(finalSort);
        UNIT_ASSERT(initialSort["limit"].IsNull());
        UNIT_ASSERT_VALUES_EQUAL(
            finalSort["limit"]["value"].GetUIntegerSafe(),
            1);

        const auto& edges = final["stage_graph"]["edges"].GetArraySafe();
        UNIT_ASSERT_VALUES_EQUAL(edges.size(), 1);
        UNIT_ASSERT_VALUES_EQUAL(edges[0]["kind"].GetStringSafe(), "merge");
        UNIT_ASSERT_VALUES_EQUAL(
            edges[0]["order"].GetArraySafe(),
            finalSort["order"].GetArraySafe());

        bool sawDecimal = false;
        for (const auto& table : initial["schema"]["tables"].GetArraySafe()) {
            for (const auto& column : table["columns"].GetArraySafe()) {
                sawDecimal = sawDecimal ||
                    column["type"].GetStringSafe() == "Decimal(7,2)";
            }
        }
        UNIT_ASSERT(sawDecimal);

        const auto verdict = BuildVerificationProblem(results[0], results[1]);
        UNIT_ASSERT_VALUES_EQUAL(
            verdict["status"].GetStringSafe(),
            "VERIFIED_BOUNDED");
        UNIT_ASSERT_VALUES_EQUAL(verdict["row_bound"].GetIntegerSafe(), 2);
        UNIT_ASSERT_VALUES_EQUAL(verdict["task_bound"].GetIntegerSafe(), 2);
    }

    Y_UNIT_TEST(RealHostVerifiesPrunedGroupingSetMultiplicity) {
        auto kikimr = MakeTpcdsRunner();
        auto session = kikimr.GetTableClient().CreateSession().GetValueSync().GetSession();
        const auto created = session.ExecuteSchemeQuery(
            "CREATE TABLE `/Root/RboGroups` (Id Int64 NOT NULL, PRIMARY KEY (Id));").GetValueSync();
        UNIT_ASSERT_C(created.IsSuccess(), created.GetIssues().ToString());
        const TString query = R"(
            PRAGMA YqlSelect = 'force';
            SELECT COUNT(*) AS Groups FROM (
                SELECT COUNT(*) AS Unused FROM `/Root/RboGroups`
                GROUP BY GROUPING SETS ((Id), ())
            ) AS g;
        )";
        // The group keys still determine cardinality even after all result
        // columns are pruned. Expansion also creates a scalar group without traits.
        for (const TString& stage : {TString("Early pruning"), TString("Expand aggregation")}) {
            const auto plans = CaptureBoundaries(kikimr, query, true, stage);
            for (const auto& plan : plans) {
                UNIT_ASSERT_C(plan.IsSupported(), stage << ": " << plan.UnsupportedReason);
            }
            for (auto mode : {EVerificationMode::NativePair, EVerificationMode::SemanticPrefix}) {
                const auto verdict = BuildVerificationProblem(plans.front(), plans.back(), 10'000, mode, query);
                UNIT_ASSERT_VALUES_EQUAL_C(verdict["status"].GetStringSafe(), "VERIFIED_BOUNDED",
                    stage << ": " << NJson::WriteJson(verdict, false));
            }
        }
    }

    Y_UNIT_TEST(RealHostPreservesUnusedGroupingSetMultiplicity) {
        auto kikimr = MakeTpcdsRunner();
        auto tableSession = kikimr.GetTableClient().CreateSession().GetValueSync().GetSession();
        const auto created = tableSession.ExecuteSchemeQuery(
            "CREATE TABLE `/Root/RboEmptyGrouping` (Id Int64 NOT NULL, PRIMARY KEY (Id));").GetValueSync();
        UNIT_ASSERT_C(created.IsSuccess(), created.GetIssues().ToString());
        const TString query = R"(
            PRAGMA YqlSelect = 'force';
            SELECT COUNT(*) AS Groups FROM (
                SELECT COUNT(*) AS Unused FROM `/Root/RboEmptyGrouping`
                GROUP BY GROUPING SETS ((), ())
            ) AS g;
        )";
        const auto plans = CaptureBoundaries(kikimr, query, true, "Early pruning");
        UNIT_ASSERT_C(plans.front().IsSupported(), plans.front().UnsupportedReason);
        const auto compare = [&](const auto& candidate) {
            return BuildVerificationProblem(plans.front(), candidate, 10'000, EVerificationMode::NativePair, query);
        };
        // Independent reference: each global COUNT emits one row, even on an
        // empty table. Losing a UNION ALL arm must be observable.
        for (const bool both : {true, false}) {
            const TString branch = "SELECT COUNT(*) AS n FROM `/Root/RboEmptyGrouping`";
            const TString reference = TStringBuilder()
                << "PRAGMA YqlSelect = 'force'; SELECT COUNT(*) AS Groups FROM ("
                << branch << (both ? TString(" UNION ALL ") + branch : TString{}) << ") AS g;";
            const auto candidate = CaptureBoundaries(kikimr, reference, true, "Early pruning");
            const auto verdict = compare(candidate.back());
            UNIT_ASSERT_VALUES_EQUAL_C(verdict["status"].GetStringSafe(),
                (both ? "VERIFIED_BOUNDED" : "COUNTEREXAMPLE"), NJson::WriteJson(verdict, false));
        }

        const auto verdict = compare(plans.back());
        if (plans.back().IsSupported()) {
            UNIT_ASSERT_VALUES_EQUAL_C(verdict["status"].GetStringSafe(), "VERIFIED_BOUNDED",
                NJson::WriteJson(verdict, false));
        } else {
            // Main can replace the GroupingSets template with EmptySource.
            // Assert both diagnostics before the next stage dereferences it.
            // replay_grouping_sets.py runs the unsafe query in its own process.
            UNIT_ASSERT_STRING_CONTAINS(plans.back().UnsupportedReason, "GroupingSets must have one Aggregate template input");
            UNIT_ASSERT_VALUES_EQUAL(verdict["status"].GetStringSafe(), "UNSUPPORTED");
            UNIT_ASSERT_STRING_CONTAINS(verdict["reason"].GetStringSafe(), "GroupingSets requires an Aggregate template");
        }
        const TString visible = R"(
            PRAGMA YqlSelect = 'force';
            SELECT COUNT(*) AS Groups, SUM(n) AS RowsTotal FROM (
                SELECT COUNT(*) AS n FROM `/Root/RboEmptyGrouping`
                GROUP BY GROUPING SETS ((), ())
            ) AS g;
        )";
        auto session = kikimr.GetQueryClient().GetSession().GetValueSync().GetSession();
        for (const bool populated : {false, true}) {
            if (populated) {
                auto rows = NYdb::TValueBuilder().BeginList().AddListItem().BeginStruct()
                    .AddMember("Id").Int64(1).EndStruct().AddListItem().BeginStruct()
                    .AddMember("Id").Int64(2).EndStruct().EndList().Build();
                const auto inserted = kikimr.GetTableClient()
                    .BulkUpsert("/Root/RboEmptyGrouping", std::move(rows)).GetValueSync();
                UNIT_ASSERT_C(inserted.IsSuccess(), inserted.GetIssues().ToString());
            }
            const auto result = session.ExecuteQuery(visible, NYdb::NQuery::TTxControl::NoTx()).ExtractValueSync();
            UNIT_ASSERT_C(result.IsSuccess(), result.GetIssues().ToString());
            NYdb::TResultSetParser parser(result.GetResultSet(0));
            UNIT_ASSERT(parser.TryNextRow());
            UNIT_ASSERT_VALUES_EQUAL(parser.ColumnParser("Groups").GetUint64(), 2);
            const auto total = parser.ColumnParser("RowsTotal").GetOptionalUint64();
            UNIT_ASSERT(total && *total == (populated ? 4u : 0u));
            UNIT_ASSERT(!parser.TryNextRow());
            if (plans.back().IsSupported()) {
                const auto original = session.ExecuteQuery(query, NYdb::NQuery::TTxControl::NoTx()).ExtractValueSync();
                UNIT_ASSERT_C(original.IsSuccess(), original.GetIssues().ToString());
                UNIT_ASSERT_VALUES_EQUAL(FormatResultSetYson(original.GetResultSet(0)), "[[2u]]");
            }
        }
    }

    Y_UNIT_TEST(RealHostVerifiesFullJoinGroupingWithShuffleElimination) {
        auto kikimr = MakeTpcdsRunner();
        auto session = kikimr.GetTableClient().CreateSession().GetValueSync().GetSession();
        const auto created = session.ExecuteSchemeQuery(R"(
            CREATE TABLE `/Root/RboFullLeft` (
                Id Uint64 NOT NULL, K Int64 NOT NULL, PRIMARY KEY (Id)
            ) WITH (STORE = COLUMN, AUTO_PARTITIONING_MIN_PARTITIONS_COUNT = 16);
            CREATE TABLE `/Root/RboFullRight` (
                Id Uint64 NOT NULL, K Int64 NOT NULL, PRIMARY KEY (Id)
            ) WITH (STORE = COLUMN, AUTO_PARTITIONING_MIN_PARTITIONS_COUNT = 16);
        )").GetValueSync();
        UNIT_ASSERT_C(created.IsSuccess(), created.GetIssues().ToString());
        for (const bool eliminate : {false, true}) {
            const TString query = TStringBuilder()
                << "PRAGMA ydb.CostBasedOptimizationLevel = '4';\n"
                << "PRAGMA ydb.OptShuffleElimination = '" << (eliminate ? "true" : "false") << "';\n"
                << "PRAGMA ydb.OptimizerHints = 'JoinType(l r Shuffle) JoinOrder(l r)';\n"
                << "SELECT l.K AS k, COUNT(r.K) AS n FROM `/Root/RboFullLeft` AS l "
                   "FULL OUTER JOIN `/Root/RboFullRight` AS r ON l.K = r.K GROUP BY l.K;";
            const auto pair = CaptureRealHostSnapshotPair(kikimr, query);
            const auto artifacts = GetOutputPath() /
                (eliminate ? "full_join_shuffle_enabled" : "full_join_shuffle_disabled");
            artifacts.MkDirs();
            TFileOutput((artifacts / "initial.json").GetPath()).Write(NJson::WriteJson(pair.Initial, false));
            TFileOutput((artifacts / "final.json").GetPath()).Write(NJson::WriteJson(pair.Final, false));
            TFileOutput((artifacts / "verdict.json").GetPath()).Write(NJson::WriteJson(pair.Verdict, false));
            TFileOutput((artifacts / "query.yql").GetPath()).Write(query);
            const auto& join = OnlyPlanNode(pair.Final, "join");
            UNIT_ASSERT_VALUES_EQUAL(join["kind"].GetStringSafe(), "full");
            UNIT_ASSERT_VALUES_EQUAL_C(pair.Verdict["status"].GetStringSafe(), "VERIFIED_BOUNDED",
                NJson::WriteJson(pair.Verdict, false));
        }
    }

    Y_UNIT_TEST(RealHostPreservesFullJoinGroupingWithShuffleEliminationRuntime) {
        auto kikimr = MakeTpcdsRunner();
        auto tableSession = kikimr.GetTableClient().CreateSession().GetValueSync().GetSession();
        const auto created = tableSession.ExecuteSchemeQuery(R"(
            CREATE TABLE `/Root/RboFullRuntimeLeft` (
                Id Uint64 NOT NULL, K Int64 NOT NULL, PRIMARY KEY (Id)
            ) WITH (STORE = COLUMN, AUTO_PARTITIONING_MIN_PARTITIONS_COUNT = 16);
            CREATE TABLE `/Root/RboFullRuntimeRight` (
                Id Uint64 NOT NULL, K Int64 NOT NULL, PRIMARY KEY (Id)
            ) WITH (STORE = COLUMN, AUTO_PARTITIONING_MIN_PARTITIONS_COUNT = 16);
        )").GetValueSync();
        UNIT_ASSERT_C(created.IsSuccess(), created.GetIssues().ToString());
        NYdb::TValueBuilder rows;
        rows.BeginList();
        for (ui64 id = 0; id < 32; ++id) {
            rows.AddListItem().BeginStruct().AddMember("Id").Uint64(id)
                .AddMember("K").Int64(static_cast<i64>(id) - 16).EndStruct();
        }
        const auto inserted = kikimr.GetTableClient()
            .BulkUpsert("/Root/RboFullRuntimeRight", rows.EndList().Build()).GetValueSync();
        UNIT_ASSERT_C(inserted.IsSuccess(), inserted.GetIssues().ToString());
        auto session = kikimr.GetQueryClient().GetSession().GetValueSync().GetSession();
        for (const bool eliminate : {false, true}) {
            const TString query = TStringBuilder()
                << "PRAGMA YqlSelect = 'force';\n"
                << "PRAGMA ydb.CostBasedOptimizationLevel = '4';\n"
                << "PRAGMA ydb.OptShuffleElimination = '" << (eliminate ? "true" : "false") << "';\n"
                << "PRAGMA ydb.OptimizerHints = 'JoinType(l r Shuffle) JoinOrder(l r)';\n"
                << "SELECT l.K AS k, COUNT(r.K) AS n FROM `/Root/RboFullRuntimeLeft` AS l "
                   "FULL OUTER JOIN `/Root/RboFullRuntimeRight` AS r ON l.K = r.K GROUP BY l.K;";
            const auto result = session.ExecuteQuery(query, NYdb::NQuery::TTxControl::NoTx()).ExtractValueSync();
            UNIT_ASSERT_C(result.IsSuccess(), result.GetIssues().ToString());
            const auto evidence = GetOutputPath() /
                (eliminate ? "full_join_runtime_enabled" : "full_join_runtime_disabled");
            evidence.MkDirs();
            TFileOutput((evidence / "query.yql").GetPath()).Write(query);
            TFileOutput((evidence / "result.yson").GetPath()).Write(FormatResultSetYson(result.GetResultSet(0)));
            NYdb::TResultSetParser parser(result.GetResultSet(0));
            UNIT_ASSERT(parser.TryNextRow());
            UNIT_ASSERT(!parser.ColumnParser("k").GetOptionalInt64());
            UNIT_ASSERT_VALUES_EQUAL_C(parser.ColumnParser("n").GetUint64(), 32,
                "full join split one NULL group; shuffle elimination=" << eliminate);
            UNIT_ASSERT_C(!parser.TryNextRow(), "full join emitted duplicate NULL groups; shuffle elimination=" << eliminate);
        }
    }

    Y_UNIT_TEST(RealHostVerifiesCountOverPayloadFreeScan) {
        TKikimrRunner kikimr;
        CreateOrderedColumnTable(kikimr);
        auto pair = VerifyRealHostSnapshotPair(kikimr,
            "SELECT COUNT(*) FROM `/Root/RboOrdered`;");
        UNIT_ASSERT(OnlyPlanNode(pair.Final, "scan")["columns"].GetArraySafe().empty());
        for (auto& node : pair.Final["plan"]["nodes"].GetArraySafe()) {
            if (node["op"].GetStringSafe() == "scan") {
                auto limit = NJson::TJsonValue(NJson::JSON_MAP);
                limit["kind"] = "literal";
                limit["type"] = "Uint64";
                // Zero disables the ColumnShard cap. One cuts two co-located rows.
                limit["value"] = ui64(1);
                node["pushed_limit"] = std::move(limit);
            }
        }
        TRBOSemanticSnapshotBoundaryResultV1 initial, changed;
        initial.Json = NJson::WriteJson(pair.Initial, false);
        changed.Json = NJson::WriteJson(pair.Final, false);
        const auto verdict = BuildVerificationProblem(initial, changed);
        UNIT_ASSERT_VALUES_EQUAL(verdict["status"].GetStringSafe(), "COUNTEREXAMPLE");
    }

    Y_UNIT_TEST(RealHostVerifiesDynamicDateCasts) {
        TKikimrRunner kikimr;
        CreateTextOrderedColumnTable(kikimr);
        for (const TString& column : {TString("Bytes"), TString("Text")}) {
            VerifyRealHostSnapshotPair(kikimr, TStringBuilder()
                << "SELECT Id, CAST(" << column << " AS Date) FROM `/Root/RboTextOrdered`;");
            VerifyRealHostSnapshotPair(kikimr, TStringBuilder()
                << "SELECT Id, COALESCE(CAST(" << column << " AS Date), CAST(0 AS Date)) "
                   "FROM `/Root/RboTextOrdered`;");
        }
    }

    Y_UNIT_TEST(RealHostVerifiesPushedDateCastPredicates) {
        TKikimrRunner kikimr;
        CreateTextOrderedColumnTable(kikimr);
        for (const TString& column : {TString("Bytes"), TString("Text")}) {
            for (const TString& comparison : {TString("="), TString(">=")}) {
                const auto pair = VerifyRealHostSnapshotPair(kikimr, TStringBuilder()
                    << "SELECT Id, " << column << " FROM `/Root/RboTextOrdered` WHERE CAST("
                    << column << " AS Date) " << comparison << " Date('2001-01-12');");
                bool pushed = false;
                for (const auto& node : pair.Final["plan"]["nodes"].GetArraySafe()) {
                    if (node["op"].GetStringSafe() == "scan" && node["predicate"].IsMap()) {
                        pushed = true;
                    }
                }
                UNIT_ASSERT_C(pushed, NJson::WriteJson(pair.Final, false));
            }
        }
    }


    Y_UNIT_TEST(RealHostVerifiesTextExtrema) {
        TKikimrRunner kikimr;
        CreateTextOrderedColumnTable(kikimr);
        VerifyRealHostSnapshotPair(kikimr,
            "SELECT MIN(Bytes), MAX(Bytes), MIN(Text), MAX(Text) FROM `/Root/RboTextOrdered`;");
    }

    Y_UNIT_TEST(RealHostVerifiesPushedLikeJunctions) {
        auto kikimr = MakeTpcdsRunner();
        CreateTextOrderedColumnTable(kikimr);
        for (const TString& column : {TString("Bytes"), TString("Text")}) {
            for (const TString& junction : {TString("AND"), TString("OR")}) {
                VerifyRealHostSnapshotPair(kikimr, TStringBuilder()
                    << "SELECT Id, " << column << " FROM `/Root/RboTextOrdered` WHERE "
                    << column << " LIKE '%a%b%' " << junction << " "
                    << column << " LIKE '%x%y%';");
            }
        }
    }

    Y_UNIT_TEST(RealHostVerifiesReadPredicateBindings) {
        auto kikimr = MakeTpcdsRunner();
        auto session = kikimr.GetTableClient().CreateSession().GetValueSync().GetSession();
        const auto created = session.ExecuteSchemeQuery(R"(
            CREATE TABLE `/Root/RboPrivatePredicate` (
                Id Int32 NOT NULL, FilterValue Int32, Payload Int32, PRIMARY KEY (Id)
            ) WITH (STORE = COLUMN);
        )").GetValueSync();
        UNIT_ASSERT_C(created.IsSuccess(), created.GetIssues().ToString());
        for (const TString& column : {TString("Id"), TString("FilterValue")}) {
            const auto pair = VerifyRealHostSnapshotPair(kikimr, TStringBuilder()
                << "SELECT Payload FROM `/Root/RboPrivatePredicate` WHERE "
                << column << " = CAST(42 AS Int32);");
            const auto& scan = OnlyPlanNode(pair.Final, "scan");
            UNIT_ASSERT(scan["predicate"].IsMap());
            // Required-column propagation can keep the predicate's column in
            // the Read output. Both public and private bindings must refer to
            // the same captured source without leaking private bindings.
            size_t predicateBindings = 0;
            THashSet<TString> privateOutputs;
            for (const auto& mapping : scan["predicate_columns"].GetArraySafe()) {
                predicateBindings += mapping["source"].GetStringSafe() == column;
                UNIT_ASSERT(privateOutputs.insert(mapping["output"].GetStringSafe()).second);
            }
            for (const auto& mapping : scan["columns"].GetArraySafe()) {
                predicateBindings += mapping["source"].GetStringSafe() == column;
                UNIT_ASSERT(!privateOutputs.contains(mapping["output"].GetStringSafe()));
            }
            UNIT_ASSERT_VALUES_EQUAL(predicateBindings, 1);
            const auto& result = OnlyPlanNode(pair.Final, "project");
            UNIT_ASSERT_VALUES_EQUAL(result["columns"].GetArraySafe().size(), 1);
            UNIT_ASSERT(!privateOutputs.contains(
                result["columns"].GetArraySafe().front()["expression"]["column"].GetStringSafe()));
        }
    }

    Y_UNIT_TEST(RealHostVerifiesRequiredTextPredicates) {
        auto kikimr = MakeTpcdsRunner();
        auto session = kikimr.GetTableClient().CreateSession().GetValueSync().GetSession();
        const auto created = session.ExecuteSchemeQuery(R"(
            CREATE TABLE `/Root/RboRequiredText` (
                Id Uint64 NOT NULL, Bytes String NOT NULL, Text Utf8 NOT NULL, PRIMARY KEY (Id)
            ) WITH (STORE = COLUMN);
        )").GetValueSync();
        UNIT_ASSERT_C(created.IsSuccess(), created.GetIssues().ToString());
        for (const TString& column : {TString("Bytes"), TString("Text")}) {
            for (const TString& predicate : {
                    column + " LIKE '%special%requests%'", column + " NOT LIKE '%special%requests%'",
                    column + " LIKE '%BRASS'", column + " LIKE '%green%'",
                    column + " IN ('red', 'blue', 'green')"})
            {
                VerifyRealHostSnapshotPair(kikimr, TStringBuilder()
                    << "SELECT Id, " << column << " FROM `/Root/RboRequiredText` WHERE " << predicate << ";");
            }
            VerifyRealHostSnapshotPair(kikimr, TStringBuilder()
                << "SELECT Id, " << column << " LIKE '%special%requests%' AS Matches FROM `/Root/RboRequiredText`;");
        }
    }

    Y_UNIT_TEST(RealHostVerifiesPushedTextPredicates) {
        TKikimrRunner kikimr;
        CreateTextOrderedColumnTable(kikimr);
        for (const TString& column : {TString("Bytes"), TString("Text")}) {
            for (const TString& predicate : {
                    column + " LIKE '%special%requests%'",
                    column + " NOT LIKE '%special%requests%'",
                    column + " LIKE '%BRASS'",
                    column + " LIKE '%green%'",
                    column + " IN ('red', 'blue', 'green')"})
            {
                VerifyRealHostSnapshotPair(kikimr, TStringBuilder()
                    << "SELECT Id, " << column << " FROM `/Root/RboTextOrdered` WHERE " << predicate << ";");
            }
        }
    }

    Y_UNIT_TEST(RealHostVerifiesPushedOlapFilter) {
        TKikimrRunner kikimr;
        CreateOrderedColumnTable(kikimr);

        NYql::TExprContext moduleContext;
        NYql::IModuleResolver::TPtr moduleResolver;
        UNIT_ASSERT(NYql::GetYqlDefaultModuleResolver(moduleContext, moduleResolver));

        auto sink = std::make_shared<TRecordingSemanticSnapshotSink>();
        auto host = MakeHost(kikimr.GetTestServer(), std::move(moduleResolver), sink);
        const TString query = R"(--!syntax_v1
                SELECT Id, A, B, Payload
                FROM `/Root/RboOrdered`
                WHERE A >= 30 AND B == 5 AND Payload IS NULL;
            )";
        IKqpHost::TPrepareSettings settings;
        settings.YqlSelect = NSQLTranslation::EYqlSelect::Force;
        const auto prepared = kikimr.GetTestServer().GetRuntime()->RunCall([host, query, settings] {
            return host->SyncPrepareDataQuery(query, settings);
        });
        UNIT_ASSERT_C(prepared.Success(), prepared.Issues().ToString());

        const auto results = sink->Extract();
        UNIT_ASSERT_VALUES_EQUAL(results.size(), 2);
        UNIT_ASSERT(results[0].Boundary == ERBOSemanticSnapshotBoundaryV1::Initial);
        UNIT_ASSERT(results[1].Boundary == ERBOSemanticSnapshotBoundaryV1::Final);
        const auto initial = ParseSnapshot(results[0]);
        const auto final = ParseSnapshot(results[1]);

        const auto& initialScan = OnlyPlanNode(initial, "scan");
        UNIT_ASSERT(initialScan["predicate"].IsNull());
        const auto& initialFilter = OnlyPlanNode(initial, "filter");
        UNIT_ASSERT_VALUES_EQUAL(
            initialFilter["predicate"]["kind"].GetStringSafe(),
            "and");
        TVector<const NJson::TJsonValue*> initialExists;
        CollectExpressions(initialFilter["predicate"], "exists", initialExists);
        UNIT_ASSERT_VALUES_EQUAL(initialExists.size(), 1);
        const TString initialPresenceColumn =
            (*initialExists.front())["arg"]["column"].GetStringSafe();
        UNIT_ASSERT_VALUES_EQUAL(SourceColumn(initial, initialPresenceColumn), "Payload");

        const auto& finalScan = OnlyPlanNode(final, "scan");
        UNIT_ASSERT(!finalScan["predicate"].IsNull());
        UNIT_ASSERT(finalScan["pushed_limit"].IsNull());
        UNIT_ASSERT_VALUES_EQUAL(
            finalScan["predicate"]["kind"].GetStringSafe(),
            "and");
        const auto& conjuncts = finalScan["predicate"]["args"].GetArraySafe();
        UNIT_ASSERT_VALUES_EQUAL(conjuncts.size(), 3);
        THashSet<TString> kinds;
        THashSet<TString> columns;
        for (const auto& wrappedConjunct : conjuncts) {
            const auto& conjunct = UnwrapFilterTruth(wrappedConjunct);
            const TString kind = conjunct["kind"].GetStringSafe();
            if (kind == "not") {
                const auto& exists = conjunct["arg"];
                UNIT_ASSERT_VALUES_EQUAL(exists["kind"].GetStringSafe(), "exists");
                UNIT_ASSERT_VALUES_EQUAL(exists["arg"]["kind"].GetStringSafe(), "column");
                UNIT_ASSERT_VALUES_EQUAL(SourceColumn(final, exists["arg"]["column"].GetStringSafe()), "Payload");
                UNIT_ASSERT(kinds.insert("empty").second);
                UNIT_ASSERT(columns.insert("Payload").second);
                continue;
            }
            const TString column = SourceColumn(final, conjunct["left"]["column"].GetStringSafe());
            kinds.insert(kind);
            columns.insert(column);
            UNIT_ASSERT_VALUES_EQUAL(
                conjunct["right"]["kind"].GetStringSafe(),
                "literal");
            UNIT_ASSERT_VALUES_EQUAL(
                conjunct["right"]["type"].GetStringSafe(),
                "Int32");
            if (column == "A") {
                UNIT_ASSERT_VALUES_EQUAL(kind, "gte");
                UNIT_ASSERT_VALUES_EQUAL(
                    conjunct["right"]["value"].GetIntegerSafe(),
                    30);
            } else {
                UNIT_ASSERT_VALUES_EQUAL(column, "B");
                UNIT_ASSERT_VALUES_EQUAL(kind, "eq");
                UNIT_ASSERT_VALUES_EQUAL(
                    conjunct["right"]["value"].GetIntegerSafe(),
                    5);
            }
        }
        UNIT_ASSERT_VALUES_EQUAL(kinds, THashSet<TString>({"empty", "eq", "gte"}));
        UNIT_ASSERT_VALUES_EQUAL(columns, THashSet<TString>({"A", "B", "Payload"}));
        UNIT_ASSERT(PlanNodes(final, "filter").empty());

        const auto verdict = BuildVerificationProblem(results[0], results[1]);
        UNIT_ASSERT_VALUES_EQUAL(
            verdict["status"].GetStringSafe(),
            "VERIFIED_BOUNDED");
        UNIT_ASSERT_VALUES_EQUAL(verdict["row_bound"].GetIntegerSafe(), 2);
        UNIT_ASSERT_VALUES_EQUAL(verdict["task_bound"].GetIntegerSafe(), 2);
    }

    Y_UNIT_TEST(RealHostVerifiesCanonicalStringPredicatePushdown) {
        TKikimrRunner kikimr;
        CreateTextOrderedColumnTable(kikimr);

        const auto pair = VerifyRealHostSnapshotPair(kikimr, R"(--!syntax_v1
            SELECT Id
            FROM `/Root/RboTextOrdered`
            WHERE Bytes LIKE "%tail"
                OR Bytes LIKE "%needle%";
        )");

        const auto fingerprints = [](const NJson::TJsonValue& snapshot) {
            TVector<const NJson::TJsonValue*> opaque;
            CollectExpressions(snapshot["plan"], "opaque", opaque);
            THashSet<TString> result;
            for (const auto* expression : opaque) {
                const TString fingerprint =
                    (*expression)["fingerprint"].GetStringSafe();
                if (!fingerprint.StartsWith("yql-string-predicate-v1:")) {
                    continue;
                }
                UNIT_ASSERT_VALUES_EQUAL(
                    (*expression)["type"].GetStringSafe(),
                    "Bool");
                UNIT_ASSERT((*expression)["nullable"].GetBooleanSafe());
                const auto& args = (*expression)["args"].GetArraySafe();
                UNIT_ASSERT_VALUES_EQUAL(args.size(), 2);
                UNIT_ASSERT_VALUES_EQUAL(
                    args[0]["kind"].GetStringSafe(),
                    "column");
                UNIT_ASSERT_VALUES_EQUAL(
                    args[1]["kind"].GetStringSafe(),
                    "literal");
                UNIT_ASSERT_VALUES_EQUAL(
                    args[1]["type"].GetStringSafe(),
                    "String");
                UNIT_ASSERT(result.insert(fingerprint).second);
            }
            return result;
        };

        const THashSet<TString> expected = {
            "yql-string-predicate-v1:ends_with",
            "yql-string-predicate-v1:string_contains",
        };
        UNIT_ASSERT_VALUES_EQUAL(fingerprints(pair.Initial), expected);
        UNIT_ASSERT_VALUES_EQUAL(fingerprints(pair.Final), expected);
        UNIT_ASSERT(PlanNodes(pair.Initial, "filter").size() == 1);
        UNIT_ASSERT(PlanNodes(pair.Final, "filter").empty());
        UNIT_ASSERT(!OnlyPlanNode(pair.Final, "scan")["predicate"].IsNull());
    }

    Y_UNIT_TEST(RealHostVerifiesNullableDateYearProjection) {
        TKikimrRunner kikimr;
        CreateDateColumnTable(kikimr);

        const auto pair = VerifyRealHostSnapshotPair(kikimr, R"(--!syntax_v1
            SELECT
                Id,
                DateTime::GetYear(CAST(D AS Timestamp)) AS ShipYear
            FROM `/Root/RboDate`;
        )");

        const auto yearExpression = [](const NJson::TJsonValue& snapshot) {
            TVector<const NJson::TJsonValue*> expressions;
            CollectExpressions(snapshot["plan"], "if_present", expressions);
            UNIT_ASSERT_VALUES_EQUAL_C(
                expressions.size(),
                1,
                NJson::WriteJson(snapshot, false));
            return expressions.front();
        };

        const auto assertYearExpression = [](const NJson::TJsonValue& expression) {
            UNIT_ASSERT_VALUES_EQUAL(expression.GetMapSafe().size(), 6);
            UNIT_ASSERT_VALUES_EQUAL(
                expression["type"].GetStringSafe(),
                "Uint16");
            UNIT_ASSERT(expression["nullable"].GetBooleanSafe());

            const auto& optional = expression["optional"];
            UNIT_ASSERT_VALUES_EQUAL(optional.GetMapSafe().size(), 2);
            UNIT_ASSERT_VALUES_EQUAL(
                optional["kind"].GetStringSafe(),
                "column");

            const auto& present = expression["present"];
            UNIT_ASSERT_VALUES_EQUAL(present.GetMapSafe().size(), 6);
            UNIT_ASSERT_VALUES_EQUAL(
                present["kind"].GetStringSafe(),
                "if");
            UNIT_ASSERT_VALUES_EQUAL(
                present["type"].GetStringSafe(),
                "Uint16");
            UNIT_ASSERT(present["nullable"].GetBooleanSafe());
            UNIT_ASSERT_VALUES_EQUAL(
                present["condition"].GetMapSafe().size(),
                3);
            UNIT_ASSERT_VALUES_EQUAL(
                present["condition"]["kind"].GetStringSafe(),
                "literal");
            UNIT_ASSERT_VALUES_EQUAL(
                present["condition"]["type"].GetStringSafe(),
                "Bool");
            UNIT_ASSERT(present["condition"]["value"].GetBooleanSafe());

            const auto& year = present["then"];
            UNIT_ASSERT_VALUES_EQUAL(year.GetMapSafe().size(), 5);
            UNIT_ASSERT_VALUES_EQUAL(
                year["kind"].GetStringSafe(),
                "opaque");
            UNIT_ASSERT_VALUES_EQUAL(
                year["fingerprint"].GetStringSafe(),
                "yql-datetime-year-v1");
            UNIT_ASSERT_VALUES_EQUAL(
                year["type"].GetStringSafe(),
                "Uint16");
            UNIT_ASSERT(!year["nullable"].GetBooleanSafe());
            const auto& arguments = year["args"].GetArraySafe();
            UNIT_ASSERT_VALUES_EQUAL(arguments.size(), 1);
            UNIT_ASSERT_VALUES_EQUAL(arguments[0].GetMapSafe().size(), 2);
            UNIT_ASSERT_VALUES_EQUAL(
                arguments[0]["kind"].GetStringSafe(),
                "bound");
            UNIT_ASSERT_VALUES_EQUAL(
                arguments[0]["depth"].GetUIntegerSafe(),
                0);
            UNIT_ASSERT_VALUES_EQUAL(
                present["else"].GetMapSafe().size(),
                2);
            UNIT_ASSERT_VALUES_EQUAL(
                present["else"]["kind"].GetStringSafe(),
                "null");
            UNIT_ASSERT_VALUES_EQUAL(
                present["else"]["type"].GetStringSafe(),
                "Uint16");

            const auto& missing = expression["missing"];
            UNIT_ASSERT_VALUES_EQUAL(missing.GetMapSafe().size(), 2);
            UNIT_ASSERT_VALUES_EQUAL(
                missing["kind"].GetStringSafe(),
                "null");
            UNIT_ASSERT_VALUES_EQUAL(
                missing["type"].GetStringSafe(),
                "Uint16");
        };

        const auto* initialYear = yearExpression(pair.Initial);
        const auto* finalYear = yearExpression(pair.Final);
        assertYearExpression(*initialYear);
        assertYearExpression(*finalYear);
    }

    Y_UNIT_TEST(RealHostVerifiesProvenTotalDateUnwrap) {
        TKikimrRunner kikimr;
        CreateDateColumnTable(kikimr);

        NYql::TExprContext moduleContext;
        NYql::IModuleResolver::TPtr moduleResolver;
        UNIT_ASSERT(NYql::GetYqlDefaultModuleResolver(
            moduleContext,
            moduleResolver));

        auto sink = std::make_shared<TRecordingSemanticSnapshotSink>();
        auto host = MakeHost(
            kikimr.GetTestServer(),
            std::move(moduleResolver),
            sink);
        const TString query = R"(--!syntax_v1
            SELECT
                Id,
                UNWRAP(COALESCE(CAST(D AS Date), CAST(0 AS Date))) AS FilledDate
            FROM `/Root/RboDate`;
        )";
        IKqpHost::TPrepareSettings settings;
        settings.YqlSelect = NSQLTranslation::EYqlSelect::Force;
        const auto prepared = kikimr.GetTestServer().GetRuntime()->RunCall([
            host,
            query,
            settings
        ] {
            return host->SyncPrepareDataQuery(query, settings);
        });
        UNIT_ASSERT_C(prepared.Success(), prepared.Issues().ToString());

        const auto results = sink->Extract();
        UNIT_ASSERT_VALUES_EQUAL(results.size(), 2);
        UNIT_ASSERT(
            results[0].Boundary ==
            ERBOSemanticSnapshotBoundaryV1::Initial);
        UNIT_ASSERT(
            results[1].Boundary ==
            ERBOSemanticSnapshotBoundaryV1::Final);

        TSnapshotPair pair{
            .Initial = ParseSnapshot(results[0]),
            .Final = ParseSnapshot(results[1]),
            .Verdict = BuildVerificationProblem(results[0], results[1]),
        };
        UNIT_ASSERT_VALUES_EQUAL_C(
            pair.Verdict["status"].GetStringSafe(),
            "VERIFIED_BOUNDED",
            NJson::WriteJson(pair.Verdict, false));
        UNIT_ASSERT_VALUES_EQUAL(
            pair.Verdict["row_bound"].GetIntegerSafe(),
            2);
        UNIT_ASSERT_VALUES_EQUAL(
            pair.Verdict["task_bound"].GetIntegerSafe(),
            2);

        const auto dateExpression = [](const NJson::TJsonValue& snapshot) {
            TVector<const NJson::TJsonValue*> expressions;
            CollectExpressions(snapshot["plan"], "if_present", expressions);
            UNIT_ASSERT_VALUES_EQUAL_C(
                expressions.size(),
                1,
                NJson::WriteJson(snapshot, false));
            return expressions.front();
        };

        const auto assertDateExpression = [](
            const NJson::TJsonValue& expression)
        {
            UNIT_ASSERT_VALUES_EQUAL(expression.GetMapSafe().size(), 6);
            UNIT_ASSERT_VALUES_EQUAL(
                expression["kind"].GetStringSafe(),
                "if_present");
            UNIT_ASSERT_VALUES_EQUAL(
                expression["type"].GetStringSafe(),
                "Date");
            UNIT_ASSERT(!expression["nullable"].GetBooleanSafe());

            const auto& optional = expression["optional"];
            UNIT_ASSERT_VALUES_EQUAL(optional.GetMapSafe().size(), 2);
            UNIT_ASSERT_VALUES_EQUAL(
                optional["kind"].GetStringSafe(),
                "column");

            const auto& present = expression["present"];
            UNIT_ASSERT_VALUES_EQUAL(present.GetMapSafe().size(), 2);
            UNIT_ASSERT_VALUES_EQUAL(
                present["kind"].GetStringSafe(),
                "bound");
            UNIT_ASSERT_VALUES_EQUAL(
                present["depth"].GetUIntegerSafe(),
                0);

            const auto& missing = expression["missing"];
            UNIT_ASSERT_VALUES_EQUAL(missing.GetMapSafe().size(), 3);
            UNIT_ASSERT_VALUES_EQUAL(
                missing["kind"].GetStringSafe(),
                "literal");
            UNIT_ASSERT_VALUES_EQUAL(
                missing["type"].GetStringSafe(),
                "Date");
            UNIT_ASSERT_VALUES_EQUAL(
                missing["value"].GetUIntegerSafe(),
                0);
        };

        const auto* initialDate = dateExpression(pair.Initial);
        const auto* finalDate = dateExpression(pair.Final);
        assertDateExpression(*initialDate);
        assertDateExpression(*finalDate);
        UNIT_ASSERT_VALUES_EQUAL(
            NJson::WriteJson(*initialDate, false, true),
            NJson::WriteJson(*finalDate, false, true));
    }

    Y_UNIT_TEST(RealHostVerifiesConstantDateIntervalPushedOlapFilter) {
        TKikimrRunner kikimr;
        CreateDateColumnTable(kikimr);

        NYql::TExprContext moduleContext;
        NYql::IModuleResolver::TPtr moduleResolver;
        UNIT_ASSERT(NYql::GetYqlDefaultModuleResolver(moduleContext, moduleResolver));

        auto sink = std::make_shared<TRecordingSemanticSnapshotSink>();
        auto host = MakeHost(kikimr.GetTestServer(), std::move(moduleResolver), sink);
        const TString query = R"(--!syntax_v1
                SELECT Id, D
                FROM `/Root/RboDate`
                WHERE D BETWEEN
                    CAST('1998-08-04' AS Date)
                    AND
                    (CAST('1998-08-04' AS Date) + DateTime::IntervalFromDays(14));
            )";
        IKqpHost::TPrepareSettings settings;
        settings.YqlSelect = NSQLTranslation::EYqlSelect::Force;
        // Date literal folding calls MiniKQL code that requires an active actor
        // context, just as normal query preparation has inside the server.
        const auto prepared = kikimr.GetTestServer().GetRuntime()->RunCall([
            host,
            query,
            settings
        ] {
            return host->SyncPrepareDataQuery(query, settings);
        });
        UNIT_ASSERT_C(prepared.Success(), prepared.Issues().ToString());

        const auto results = sink->Extract();
        UNIT_ASSERT_VALUES_EQUAL(results.size(), 2);
        UNIT_ASSERT(results[0].Boundary == ERBOSemanticSnapshotBoundaryV1::Initial);
        UNIT_ASSERT(results[1].Boundary == ERBOSemanticSnapshotBoundaryV1::Final);
        const auto initial = ParseSnapshot(results[0]);
        const auto final = ParseSnapshot(results[1]);

        const auto assertBounds = [](const NJson::TJsonValue& predicate) {
            TVector<const NJson::TJsonValue*> literals;
            CollectExpressions(predicate, "literal", literals);
            THashSet<ui64> days;
            for (const auto* literal : literals) {
                if ((*literal)["type"].GetStringSafe() == "Date") {
                    UNIT_ASSERT(days.insert(
                        (*literal)["value"].GetUIntegerSafe()).second);
                }
            }
            UNIT_ASSERT_VALUES_EQUAL(days, THashSet<ui64>({10'442, 10'456}));
        };

        const auto& initialScan = OnlyPlanNode(initial, "scan");
        UNIT_ASSERT(initialScan["predicate"].IsNull());
        assertBounds(OnlyPlanNode(initial, "filter")["predicate"]);

        const auto& finalScan = OnlyPlanNode(final, "scan");
        UNIT_ASSERT(!finalScan["predicate"].IsNull());
        assertBounds(finalScan["predicate"]);
        UNIT_ASSERT(PlanNodes(final, "filter").empty());

        const auto verdict = BuildVerificationProblem(results[0], results[1]);
        UNIT_ASSERT_VALUES_EQUAL(
            verdict["status"].GetStringSafe(),
            "VERIFIED_BOUNDED");
        UNIT_ASSERT_VALUES_EQUAL(verdict["row_bound"].GetIntegerSafe(), 2);
        UNIT_ASSERT_VALUES_EQUAL(verdict["task_bound"].GetIntegerSafe(), 2);
    }

    Y_UNIT_TEST(RealHostVerifiesDirectDateIntervalPushedOlapFilter) {
        TKikimrRunner kikimr;
        CreateDateColumnTable(kikimr);

        NYql::TExprContext moduleContext;
        NYql::IModuleResolver::TPtr moduleResolver;
        UNIT_ASSERT(NYql::GetYqlDefaultModuleResolver(moduleContext, moduleResolver));

        auto sink = std::make_shared<TRecordingSemanticSnapshotSink>();
        auto host = MakeHost(kikimr.GetTestServer(), std::move(moduleResolver), sink);
        const TString query = R"(--!syntax_v1
                SELECT Id, D
                FROM `/Root/RboDate`
                WHERE D <= Date('1998-12-01') - Interval('P90D');
            )";
        IKqpHost::TPrepareSettings settings;
        settings.YqlSelect = NSQLTranslation::EYqlSelect::Force;
        // Query preparation evaluates the Interval literal through the KQP
        // literal executor, which requires an active actor context.
        const auto prepared = kikimr.GetTestServer().GetRuntime()->RunCall([
            host,
            query,
            settings
        ] {
            return host->SyncPrepareDataQuery(query, settings);
        });
        UNIT_ASSERT_C(prepared.Success(), prepared.Issues().ToString());

        const auto results = sink->Extract();
        UNIT_ASSERT_VALUES_EQUAL(results.size(), 2);
        UNIT_ASSERT(results[0].Boundary == ERBOSemanticSnapshotBoundaryV1::Initial);
        UNIT_ASSERT(results[1].Boundary == ERBOSemanticSnapshotBoundaryV1::Final);
        const auto initial = ParseSnapshot(results[0]);
        const auto final = ParseSnapshot(results[1]);

        const auto assertBound = [](const NJson::TJsonValue& predicate) {
            TVector<const NJson::TJsonValue*> literals;
            CollectExpressions(predicate, "literal", literals);
            TVector<ui64> dates;
            for (const auto* literal : literals) {
                if ((*literal)["type"].GetStringSafe() == "Date") {
                    dates.push_back((*literal)["value"].GetUIntegerSafe());
                }
            }
            UNIT_ASSERT_VALUES_EQUAL(dates, TVector<ui64>({10'471}));
        };

        UNIT_ASSERT(OnlyPlanNode(initial, "scan")["predicate"].IsNull());
        assertBound(OnlyPlanNode(initial, "filter")["predicate"]);

        const auto& finalScan = OnlyPlanNode(final, "scan");
        UNIT_ASSERT(!finalScan["predicate"].IsNull());
        assertBound(finalScan["predicate"]);
        UNIT_ASSERT(PlanNodes(final, "filter").empty());

        const auto verdict = BuildVerificationProblem(results[0], results[1]);
        UNIT_ASSERT_VALUES_EQUAL(
            verdict["status"].GetStringSafe(),
            "VERIFIED_BOUNDED");
        UNIT_ASSERT_VALUES_EQUAL(verdict["row_bound"].GetIntegerSafe(), 2);
        UNIT_ASSERT_VALUES_EQUAL(verdict["task_bound"].GetIntegerSafe(), 2);
    }

    Y_UNIT_TEST(RealHostVerifiesShiftedDateConstantsInPushedOlapFilter) {
        TKikimrRunner kikimr;
        CreateDateColumnTable(kikimr);

        NYql::TExprContext moduleContext;
        NYql::IModuleResolver::TPtr moduleResolver;
        UNIT_ASSERT(NYql::GetYqlDefaultModuleResolver(moduleContext, moduleResolver));

        auto sink = std::make_shared<TRecordingSemanticSnapshotSink>();
        auto host = MakeHost(kikimr.GetTestServer(), std::move(moduleResolver), sink);
        const TString query = R"(--!syntax_v1
                SELECT Id, D
                FROM `/Root/RboDate`
                WHERE D >= DateTime::MakeDate(
                    DateTime::ShiftMonths(Date('1993-10-01'), 3))
                  AND D < DateTime::MakeDate(
                    DateTime::ShiftYears(Date('1994-01-01'), 1));
            )";
        IKqpHost::TPrepareSettings settings;
        settings.YqlSelect = NSQLTranslation::EYqlSelect::Force;
        // Query preparation evaluates the DateTime UDF constants in an actor
        // context, just as it does for normal server-side preparation.
        const auto prepared = kikimr.GetTestServer().GetRuntime()->RunCall([
            host,
            query,
            settings
        ] {
            return host->SyncPrepareDataQuery(query, settings);
        });
        UNIT_ASSERT_C(prepared.Success(), prepared.Issues().ToString());

        const auto results = sink->Extract();
        UNIT_ASSERT_VALUES_EQUAL(results.size(), 2);
        UNIT_ASSERT(results[0].Boundary == ERBOSemanticSnapshotBoundaryV1::Initial);
        UNIT_ASSERT(results[1].Boundary == ERBOSemanticSnapshotBoundaryV1::Final);
        const auto initial = ParseSnapshot(results[0]);
        const auto final = ParseSnapshot(results[1]);

        const auto assertBounds = [](const NJson::TJsonValue& predicate) {
            TVector<const NJson::TJsonValue*> literals;
            CollectExpressions(predicate, "literal", literals);
            THashSet<ui64> days;
            for (const auto* literal : literals) {
                if ((*literal)["type"].GetStringSafe() == "Date") {
                    UNIT_ASSERT(days.insert(
                        (*literal)["value"].GetUIntegerSafe()).second);
                }
            }
            UNIT_ASSERT_VALUES_EQUAL(days, THashSet<ui64>({8'766, 9'131}));
        };

        UNIT_ASSERT(OnlyPlanNode(initial, "scan")["predicate"].IsNull());
        assertBounds(OnlyPlanNode(initial, "filter")["predicate"]);

        const auto& finalScan = OnlyPlanNode(final, "scan");
        UNIT_ASSERT(!finalScan["predicate"].IsNull());
        assertBounds(finalScan["predicate"]);
        UNIT_ASSERT(PlanNodes(final, "filter").empty());

        const auto verdict = BuildVerificationProblem(results[0], results[1]);
        UNIT_ASSERT_VALUES_EQUAL(
            verdict["status"].GetStringSafe(),
            "VERIFIED_BOUNDED");
        UNIT_ASSERT_VALUES_EQUAL(verdict["row_bound"].GetIntegerSafe(), 2);
        UNIT_ASSERT_VALUES_EQUAL(verdict["task_bound"].GetIntegerSafe(), 2);
    }

    Y_UNIT_TEST(RealHostVerifiesPushedOlapPresencePredicates) {
        TKikimrRunner kikimr;
        CreateOrderedColumnTable(kikimr);

        NYql::TExprContext moduleContext;
        NYql::IModuleResolver::TPtr moduleResolver;
        UNIT_ASSERT(NYql::GetYqlDefaultModuleResolver(moduleContext, moduleResolver));

        auto sink = std::make_shared<TRecordingSemanticSnapshotSink>();
        auto host = MakeHost(kikimr.GetTestServer(), std::move(moduleResolver), sink);
        const TString query = R"(--!syntax_v1
                SELECT Id, A, B
                FROM `/Root/RboOrdered`
                WHERE A IS NULL OR B IS NOT NULL;
            )";
        IKqpHost::TPrepareSettings settings;
        settings.YqlSelect = NSQLTranslation::EYqlSelect::Force;
        const auto prepared = kikimr.GetTestServer().GetRuntime()->RunCall([host, query, settings] {
            return host->SyncPrepareDataQuery(query, settings);
        });
        UNIT_ASSERT_C(prepared.Success(), prepared.Issues().ToString());

        const auto results = sink->Extract();
        UNIT_ASSERT_VALUES_EQUAL(results.size(), 2);
        const auto initial = ParseSnapshot(results[0]);
        const auto final = ParseSnapshot(results[1]);

        auto assertPresencePredicate = [](const NJson::TJsonValue& snapshot, const NJson::TJsonValue& predicate) {
            UNIT_ASSERT_VALUES_EQUAL(predicate["kind"].GetStringSafe(), "or");
            const auto& alternatives = predicate["args"].GetArraySafe();
            UNIT_ASSERT_VALUES_EQUAL(alternatives.size(), 2);

            THashSet<TString> columns;
            for (const auto& alternative : alternatives) {
                const NJson::TJsonValue* presence = &alternative;
                bool negated = false;
                size_t notCount = 0;
                while ((*presence)["kind"].GetStringSafe() == "not") {
                    negated = !negated;
                    presence = &(*presence)["arg"];
                    UNIT_ASSERT(++notCount <= 2);
                }
                UNIT_ASSERT_VALUES_EQUAL((*presence)["kind"].GetStringSafe(), "exists");
                const TString column = (*presence)["arg"]["column"].GetStringSafe();
                if (negated) {
                    UNIT_ASSERT_VALUES_EQUAL(SourceColumn(snapshot, column), "A");
                    UNIT_ASSERT(columns.insert("empty:A").second);
                } else {
                    UNIT_ASSERT_VALUES_EQUAL(SourceColumn(snapshot, column), "B");
                    UNIT_ASSERT(columns.insert("exists:B").second);
                }
            }
            UNIT_ASSERT_VALUES_EQUAL(
                columns,
                THashSet<TString>({"empty:A", "exists:B"}));
        };

        const auto& initialScan = OnlyPlanNode(initial, "scan");
        UNIT_ASSERT(initialScan["predicate"].IsNull());
        assertPresencePredicate(initial, OnlyPlanNode(initial, "filter")["predicate"]);

        UNIT_ASSERT(PlanNodes(final, "filter").empty());
        assertPresencePredicate(final, OnlyPlanNode(final, "scan")["predicate"]);

        const auto verdict = BuildVerificationProblem(results[0], results[1]);
        UNIT_ASSERT_VALUES_EQUAL(
            verdict["status"].GetStringSafe(),
            "VERIFIED_BOUNDED");
        UNIT_ASSERT_VALUES_EQUAL(verdict["row_bound"].GetIntegerSafe(), 2);
        UNIT_ASSERT_VALUES_EQUAL(verdict["task_bound"].GetIntegerSafe(), 2);
    }

    Y_UNIT_TEST(RealHostCapturesExactTpcdsGlobalRanks) {
        NYql::IModuleResolver::TPtr moduleResolver;
        UNIT_ASSERT(
            NYql::GetYqlDefaultModuleResolverWithContext(moduleResolver));

        auto kikimr = MakeTpcdsRunner();
        CreateTpcdsColumnTables(kikimr);
        auto sink = std::make_shared<TRecordingSemanticSnapshotSink>();
        auto host = MakeHost(
            kikimr.GetTestServer(),
            std::move(moduleResolver),
            sink);
        IKqpHost::TPrepareSettings settings;
        settings.YqlSelect = NSQLTranslation::EYqlSelect::Force;
        const TString query = TpcdsQuery(49);
        const auto prepared = kikimr.GetTestServer().GetRuntime()->RunCall([
            host,
            query,
            settings
        ] {
            return host->SyncPrepareDataQuery(query, settings);
        });
        UNIT_ASSERT_C(prepared.Success(), prepared.Issues().ToString());

        const auto results = sink->Extract();
        UNIT_ASSERT_VALUES_EQUAL_C(
            results.size(),
            2,
            prepared.Issues().ToString());
        UNIT_ASSERT(
            results[0].Boundary ==
            ERBOSemanticSnapshotBoundaryV1::Initial);
        UNIT_ASSERT(
            results[1].Boundary ==
            ERBOSemanticSnapshotBoundaryV1::Final);
        const auto initial = ParseSnapshot(results[0]);
        const auto final = ParseSnapshot(results[1]);

        const auto assertRanks = [](
            const NJson::TJsonValue& snapshot)
        {
            THashSet<TString> names;
            TVector<TString> rankProjects;
            size_t rankCount = 0;
            for (const auto* project : PlanNodes(snapshot, "project")) {
                size_t localRanks = 0;
                THashSet<ui64> executionOrder;
                for (const auto& column :
                     (*project)["columns"].GetArraySafe())
                {
                    const auto& expression = column["expression"];
                    if (expression["kind"].GetStringSafe() !=
                        "window_rank")
                    {
                        continue;
                    }
                    ++localRanks;
                    ++rankCount;
                    UNIT_ASSERT_VALUES_EQUAL(
                        expression.GetMapSafe().size(),
                        8);
                    UNIT_ASSERT(names.insert(
                        expression["window_name"]
                            .GetStringSafe()).second);
                    executionOrder.insert(
                        expression["execution_order"]
                            .GetUIntegerSafe());
                    UNIT_ASSERT_VALUES_EQUAL(
                        expression["partition_by"]
                            .GetArraySafe().size(),
                        0);
                    const auto& order =
                        expression["order_by"].GetArraySafe();
                    UNIT_ASSERT_VALUES_EQUAL(order.size(), 1);
                    UNIT_ASSERT(order[0]["ascending"].GetBooleanSafe());
                    UNIT_ASSERT(order[0]["nulls_first"].GetBooleanSafe());
                    UNIT_ASSERT_VALUES_EQUAL(
                        expression["frame"].GetStringSafe(),
                        "rows_unbounded_preceding_current_row");
                    UNIT_ASSERT_VALUES_EQUAL(
                        expression["type"].GetStringSafe(),
                        "Uint64");
                    UNIT_ASSERT(
                        !expression["nullable"].GetBooleanSafe());
                }
                if (localRanks) {
                    UNIT_ASSERT_VALUES_EQUAL(localRanks, 1);
                    UNIT_ASSERT_VALUES_EQUAL(executionOrder, THashSet<ui64>({0}));
                    const auto& id = (*project)["id"].GetStringSafe();
                    UNIT_ASSERT(names.contains(TString("native_rank_") + id));
                    rankProjects.push_back(id);
                }
            }
            UNIT_ASSERT_VALUES_EQUAL(rankCount, 6);
            UNIT_ASSERT_VALUES_EQUAL(rankProjects.size(), 6);
            UNIT_ASSERT_VALUES_EQUAL(names.size(), 6);
            // Three independent branches each contain two ranks in series.
            for (size_t i = 0; i < rankProjects.size(); i += 2) {
                UNIT_ASSERT_VALUES_EQUAL(PlanNode(snapshot, rankProjects[i + 1])["input"].GetStringSafe(), rankProjects[i]);
            }

            TVector<const NJson::TJsonValue*> casts;
            CollectExpressions(snapshot, "cast_decimal", casts);
            size_t integralCasts = 0;
            size_t decimalCasts = 0;
            for (const auto* cast : casts) {
                if ((*cast)["type"].GetStringSafe() !=
                    "Decimal(15,4)")
                {
                    continue;
                }
                const TString source =
                    (*cast)["source_type"].GetStringSafe();
                UNIT_ASSERT_C(
                    source == "Int64" || source == "Decimal(35,2)",
                    source);
                integralCasts += source == "Int64";
                decimalCasts += source == "Decimal(35,2)";
            }
            UNIT_ASSERT_VALUES_EQUAL(integralCasts, 6);
            UNIT_ASSERT_VALUES_EQUAL(decimalCasts, 6);
            return rankProjects;
        };

        const auto initialRankProjects = assertRanks(initial);
        Y_UNUSED(initialRankProjects);
        UNIT_ASSERT(initial["stage_graph"].IsNull());
        const auto finalRankProjects = assertRanks(final);
        UNIT_ASSERT(!final["stage_graph"].IsNull());
        for (const auto& projectId : finalRankProjects) {
            TString stageId;
            for (const auto& stage :
                 final["stage_graph"]["stages"].GetArraySafe())
            {
                for (const auto& node : stage["nodes"].GetArraySafe()) {
                    if (node.GetStringSafe() == projectId) {
                        UNIT_ASSERT(stageId.empty());
                        stageId = stage["id"].GetStringSafe();
                    }
                }
            }
            UNIT_ASSERT(!stageId.empty());
            size_t inputs = 0;
            for (const auto& edge :
                 final["stage_graph"]["edges"].GetArraySafe())
            {
                if (edge["consumer"].GetStringSafe() != stageId) {
                    continue;
                }
                ++inputs;
                UNIT_ASSERT_VALUES_EQUAL(
                    edge["kind"].GetStringSafe(),
                    "union_all");
                UNIT_ASSERT(!edge["parallel"].GetBooleanSafe());
            }
            UNIT_ASSERT_VALUES_EQUAL(inputs, 1);
        }
    }

    Y_UNIT_TEST(RealHostCapturesExactTpcdsQuery51RowsWindows) {
        NYql::IModuleResolver::TPtr moduleResolver;
        UNIT_ASSERT(
            NYql::GetYqlDefaultModuleResolverWithContext(moduleResolver));

        auto kikimr = MakeTpcdsRunner();
        CreateTpcdsColumnTables(kikimr);

        auto sink = std::make_shared<TRecordingSemanticSnapshotSink>();
        auto host = MakeHost(
            kikimr.GetTestServer(),
            std::move(moduleResolver),
            sink);
        IKqpHost::TPrepareSettings settings;
        settings.YqlSelect = NSQLTranslation::EYqlSelect::Force;
        const TString query = TpcdsQuery(51);
        const auto prepared = kikimr.GetTestServer().GetRuntime()->RunCall([
            host,
            query,
            settings
        ] {
            return host->SyncPrepareDataQuery(query, settings);
        });
        const TString issues = prepared.Issues().ToString();
        UNIT_ASSERT_C(prepared.Success(), issues);
        UNIT_ASSERT_C(!issues.Contains("Member not found: x.item_sk"), issues);
        UNIT_ASSERT_C(!issues.Contains("Member not found: x.d_date"), issues);

        const auto results = sink->Extract();
        UNIT_ASSERT_VALUES_EQUAL_C(results.size(), 2, issues);
        UNIT_ASSERT(results[0].Boundary == ERBOSemanticSnapshotBoundaryV1::Initial);
        UNIT_ASSERT(results[1].Boundary == ERBOSemanticSnapshotBoundaryV1::Final);
        const auto initial = ParseSnapshot(results[0]);
        const auto final = ParseSnapshot(results[1]);

        const auto assertWindows = [](const NJson::TJsonValue& snapshot, TStringBuf sumPhase) {
            TVector<std::pair<TString, TString>> windowProjects;
            THashSet<TString> names;
            size_t sums = 0, maxima = 0;
            TString maxPartition, maxOrder;
            for (const auto* project : PlanNodes(snapshot, "logical_window")) {
                TVector<const NJson::TJsonValue*> windows;
                CollectExpressions(*project, "window_rows_sum", windows);
                CollectExpressions(*project, "window_rows_max", windows);
                UNIT_ASSERT_VALUES_EQUAL(windows.size(), 1);
                const auto& expr = *windows.front();
                const auto& id = (*project)["id"].GetStringSafe();
                UNIT_ASSERT_VALUES_EQUAL(expr.GetMapSafe().size(), 9);
                UNIT_ASSERT_VALUES_EQUAL(expr["window_name"].GetStringSafe(), id);
                UNIT_ASSERT(names.insert(id).second);
                UNIT_ASSERT_VALUES_EQUAL(expr["execution_order"].GetUIntegerSafe(), 0);
                UNIT_ASSERT_VALUES_EQUAL(expr["frame"].GetStringSafe(), "rows_unbounded_preceding_current_row");
                UNIT_ASSERT_VALUES_EQUAL(expr["type"].GetStringSafe(), "Decimal(35,2)");
                UNIT_ASSERT(expr["nullable"].GetBooleanSafe());
                UNIT_ASSERT_VALUES_EQUAL(expr["partition_by"].GetArraySafe().size(), 1);
                UNIT_ASSERT_VALUES_EQUAL(expr["order_by"].GetArraySafe().size(), 1);
                const auto& partition = expr["partition_by"][0].GetStringSafe();
                const auto& order = expr["order_by"][0];
                UNIT_ASSERT(order["ascending"].GetBooleanSafe());
                UNIT_ASSERT(order["nulls_first"].GetBooleanSafe());
                const auto& key = order["column"].GetStringSafe();
                const auto& value = expr["input"].GetStringSafe();
                UNIT_ASSERT(!partition.empty() && !key.empty() && !value.empty());
                windowProjects.emplace_back(id, partition);
                if (expr["kind"].GetStringSafe() == "window_rows_max") {
                    if (maxima++) {
                        UNIT_ASSERT_VALUES_EQUAL(partition, maxPartition);
                        UNIT_ASSERT_VALUES_EQUAL(key, maxOrder);
                    }
                    maxPartition = partition;
                    maxOrder = key;
                    continue;
                }

                ++sums;
                const auto& input = PlanNode(snapshot, (*project)["input"].GetStringSafe());
                const bool renamed = input["op"].GetStringSafe() == "project";
                const auto& group = renamed ? PlanNode(snapshot, input["input"].GetStringSafe()) : input;
                auto resolve = [&](const TString& field) -> TString {
                    if (!renamed) {
                        return field;
                    }
                    for (const auto& col : input["columns"].GetArraySafe()) {
                        if (col["output"].GetStringSafe() == field) {
                            UNIT_ASSERT_VALUES_EQUAL(col["expression"]["kind"].GetStringSafe(), "column");
                            return col["expression"]["column"].GetStringSafe();
                        }
                    }
                    UNIT_FAIL("Missing sum window input " << field);
                    return {};
                };
                UNIT_ASSERT_VALUES_EQUAL(group["op"].GetStringSafe(), "aggregate");
                UNIT_ASSERT_VALUES_EQUAL(group["phase"].GetStringSafe(), sumPhase);
                UNIT_ASSERT_VALUES_EQUAL(group["keys"].GetArraySafe().size(), 2);
                UNIT_ASSERT_VALUES_EQUAL(group["keys"][0].GetStringSafe(), resolve(partition));
                UNIT_ASSERT_VALUES_EQUAL(group["keys"][1].GetStringSafe(), resolve(key));
                UNIT_ASSERT_VALUES_EQUAL(group["aggregates"][0]["function"].GetStringSafe(), "sum");
                UNIT_ASSERT_VALUES_EQUAL(group["aggregates"][0]["output"].GetStringSafe(), resolve(value));
                if (sumPhase == "final") {
                    const auto& partial = PlanNode(snapshot, group["input"].GetStringSafe());
                    UNIT_ASSERT_VALUES_EQUAL(partial["op"].GetStringSafe(), "aggregate");
                    UNIT_ASSERT_VALUES_EQUAL(partial["phase"].GetStringSafe(), "intermediate");
                    UNIT_ASSERT_VALUES_EQUAL(partial["keys"], group["keys"]);
                    UNIT_ASSERT_VALUES_EQUAL(partial["aggregates"][0]["output"], group["aggregates"][0]["input"]);
                }
            }
            UNIT_ASSERT_VALUES_EQUAL(sums, 2);
            UNIT_ASSERT_VALUES_EQUAL(maxima, 2);
            UNIT_ASSERT_VALUES_EQUAL(windowProjects.size(), 4);
            return windowProjects;
        };

        const auto initialWindowProjects =
            assertWindows(initial, "undefined");
        Y_UNUSED(initialWindowProjects);
        UNIT_ASSERT(initial["stage_graph"].IsNull());

        const auto finalWindowProjects =
            assertWindows(final, "final");
        UNIT_ASSERT(final["stage_graph"].IsMap());
        size_t windowShuffles = 0;
        for (const auto& [projectId, partition] :
             finalWindowProjects)
        {
            TString stageId;
            for (const auto& stage :
                 final["stage_graph"]["stages"].GetArraySafe())
            {
                for (const auto& node : stage["nodes"].GetArraySafe()) {
                    if (node.GetStringSafe() == projectId) {
                        UNIT_ASSERT(stageId.empty());
                        stageId = stage["id"].GetStringSafe();
                    }
                }
            }
            UNIT_ASSERT(!stageId.empty());
            size_t inputs = 0;
            for (const auto& edge :
                 final["stage_graph"]["edges"].GetArraySafe())
            {
                if (edge["consumer"].GetStringSafe() != stageId) {
                    continue;
                }
                ++inputs;
                ++windowShuffles;
                UNIT_ASSERT_VALUES_EQUAL(
                    edge["kind"].GetStringSafe(),
                    "hash_shuffle");
                UNIT_ASSERT_VALUES_EQUAL(
                    edge["keys"].GetArraySafe().size(),
                    1);
                UNIT_ASSERT_VALUES_EQUAL(
                    edge["keys"][0].GetStringSafe(),
                    partition);
                UNIT_ASSERT_VALUES_EQUAL(
                    edge["hash_function"].GetStringSafe(),
                    "HashV2");
                UNIT_ASSERT(!edge["use_spilling"].GetBooleanSafe());
            }
            UNIT_ASSERT_VALUES_EQUAL(inputs, 1);
        }
        UNIT_ASSERT_VALUES_EQUAL(windowShuffles, 4);
    }

    Y_UNIT_TEST(RealHostCapturesExactTpcdsWholePartitionWindowAvgs) {
        auto kikimr = MakeTpcdsRunner();
        CreateTpcdsColumnTables(kikimr);

        struct TCase {
            ui32 Query;
            TVector<TString> PartitionBy;
            TVector<size_t> AggregateKeyIndices;
            TString PartitionType;
        };
        const TCase cases[] = {
            {
                53,
                {"i_manufact_id"},
                {0},
                "Int64",
            },
            {
                63,
                {"i_manager_id"},
                {0},
                "Int64",
            },
            {
                89,
                {
                    "i_category",
                    "i_brand",
                    "s_store_name",
                    "s_company_name",
                },
                {0, 2, 3, 4},
                "Utf8",
            },
        };

        for (const auto& test : cases) {
            NYql::IModuleResolver::TPtr moduleResolver;
            UNIT_ASSERT(
                NYql::GetYqlDefaultModuleResolverWithContext(moduleResolver));

            auto sink = std::make_shared<TRecordingSemanticSnapshotSink>();
            auto host = MakeHost(
                kikimr.GetTestServer(),
                std::move(moduleResolver),
                sink);
            IKqpHost::TPrepareSettings settings;
            settings.YqlSelect = NSQLTranslation::EYqlSelect::Force;
            const TString query = TpcdsQuery(test.Query);
            const auto prepared =
                kikimr.GetTestServer().GetRuntime()->RunCall([
                    host,
                    query,
                    settings
                ] {
                    return host->SyncPrepareDataQuery(query, settings);
                });
            UNIT_ASSERT_C(prepared.Success(), prepared.Issues().ToString());

            const auto results = sink->Extract();
            UNIT_ASSERT_VALUES_EQUAL_C(results.size(), 2, test.Query);
            UNIT_ASSERT(
                results[0].Boundary ==
                ERBOSemanticSnapshotBoundaryV1::Initial);
            UNIT_ASSERT(
                results[1].Boundary ==
                ERBOSemanticSnapshotBoundaryV1::Final);
            const auto initial = ParseSnapshot(results[0]);
            const auto final = ParseSnapshot(results[1]);

            const auto assertWindow = [&test](
                const NJson::TJsonValue& snapshot,
                const TVector<TString>& expectedPartitionBy)
            {
                TVector<const NJson::TJsonValue*> windows;
                CollectExpressions(snapshot, "window_avg", windows);
                UNIT_ASSERT_VALUES_EQUAL_C(
                    windows.size(),
                    1,
                    test.Query);
                const auto& window = *windows.front();
                UNIT_ASSERT_VALUES_EQUAL(
                    window["partition_by"].GetArraySafe().size(),
                    expectedPartitionBy.size());
                for (size_t index = 0;
                     index < expectedPartitionBy.size();
                     ++index)
                {
                    UNIT_ASSERT_VALUES_EQUAL(
                        SourceColumn(snapshot, window["partition_by"][index].GetStringSafe()),
                        expectedPartitionBy[index]);
                }
                UNIT_ASSERT_VALUES_EQUAL(
                    window["type"].GetStringSafe(),
                    "Decimal(35,2)");
                UNIT_ASSERT(window["nullable"].GetBooleanSafe());

                for (const auto* aggregate :
                     PlanNodes(snapshot, "aggregate"))
                {
                    const auto& keys = (*aggregate)["keys"].GetArraySafe();
                    UNIT_ASSERT(
                        keys.size() > test.AggregateKeyIndices.back());
                    for (size_t index = 0;
                         index < expectedPartitionBy.size();
                         ++index)
                    {
                        UNIT_ASSERT_VALUES_EQUAL(
                            SourceColumn(snapshot, keys[test.AggregateKeyIndices[index]].GetStringSafe()),
                            expectedPartitionBy[index]);
                    }
                }

                TVector<const NJson::TJsonValue*> absoluteValues;
                CollectExpressions(snapshot, "decimal_abs", absoluteValues);
                UNIT_ASSERT_VALUES_EQUAL_C(
                    absoluteValues.size(),
                    1,
                    test.Query);
                UNIT_ASSERT_VALUES_EQUAL(
                    (*absoluteValues.front())["arg"]["kind"].GetStringSafe(),
                    "sub");
            };
            assertWindow(initial, test.PartitionBy);
            AssertPartitionAggregate(final, "avg", test.PartitionBy);
            TVector<const NJson::TJsonValue*> absoluteValues;
            CollectExpressions(final, "decimal_abs", absoluteValues);
            UNIT_ASSERT_VALUES_EQUAL(absoluteValues.size(), 1);
            UNIT_ASSERT_VALUES_EQUAL((*absoluteValues.front())["arg"]["kind"].GetStringSafe(), "sub");

            for (const auto& partition : test.PartitionBy) {
                size_t matchingColumns = 0;
                for (const auto& table :
                     initial["schema"]["tables"].GetArraySafe())
                {
                    for (const auto& column :
                         table["columns"].GetArraySafe())
                    {
                        if (column["name"].GetStringSafe() != partition) {
                            continue;
                        }
                        ++matchingColumns;
                        UNIT_ASSERT_VALUES_EQUAL(
                            column["type"].GetStringSafe(),
                            test.PartitionType);
                        UNIT_ASSERT(column["nullable"].GetBooleanSafe());
                    }
                }
                UNIT_ASSERT_VALUES_EQUAL_C(
                    matchingColumns,
                    1,
                    partition);
            }
        }
    }

    Y_UNIT_TEST(RealHostVerifiesTpcdsQuery96) {
        auto kikimr = MakeTpcdsRunner();
        CreateTpcdsColumnTables(kikimr);

        NYql::TExprContext moduleContext;
        NYql::IModuleResolver::TPtr moduleResolver;
        UNIT_ASSERT(NYql::GetYqlDefaultModuleResolver(moduleContext, moduleResolver));

        auto sink = std::make_shared<TRecordingSemanticSnapshotSink>();
        auto host = MakeHost(kikimr.GetTestServer(), std::move(moduleResolver), sink);
        IKqpHost::TPrepareSettings settings;
        settings.YqlSelect = NSQLTranslation::EYqlSelect::Force;
        const auto prepared = kikimr.GetTestServer().GetRuntime()->RunCall([host, settings] {
            return host->SyncPrepareDataQuery(TpcdsQuery(96), settings);
        });
        UNIT_ASSERT_C(prepared.Success(), prepared.Issues().ToString());

        const auto results = sink->Extract();
        UNIT_ASSERT_VALUES_EQUAL(results.size(), 2);
        UNIT_ASSERT(results[0].Boundary == ERBOSemanticSnapshotBoundaryV1::Initial);
        UNIT_ASSERT(results[1].Boundary == ERBOSemanticSnapshotBoundaryV1::Final);
        const auto initial = ParseSnapshot(results[0]);
        const auto final = ParseSnapshot(results[1]);

        UNIT_ASSERT_VALUES_EQUAL(PlanNodes(initial, "scan").size(), 4);
        UNIT_ASSERT_VALUES_EQUAL(PlanNodes(final, "scan").size(), 4);
        UNIT_ASSERT_VALUES_EQUAL(PlanNodes(initial, "join").size(), 3);
        UNIT_ASSERT_VALUES_EQUAL(PlanNodes(final, "join").size(), 3);
        UNIT_ASSERT_VALUES_EQUAL(PlanNodes(final, "aggregate").size(), 2);
        UNIT_ASSERT_VALUES_EQUAL(PlanNodes(final, "sort").size(), 1);

        for (const auto* scan : PlanNodes(initial, "scan")) {
            UNIT_ASSERT((*scan)["predicate"].IsNull());
        }
        const auto initialFilters = PlanNodes(initial, "filter");
        UNIT_ASSERT_VALUES_EQUAL(initialFilters.size(), 1);
        TVector<const NJson::TJsonValue*> initialConjuncts;
        CollectConjuncts((*initialFilters.front())["predicate"], initialConjuncts);
        UNIT_ASSERT_VALUES_EQUAL(initialConjuncts.size(), 7);

        UNIT_ASSERT(PlanNodes(final, "filter").empty());
        TVector<const NJson::TJsonValue*> pushedConjuncts;
        size_t scansWithPredicate = 0;
        for (const auto* scan : PlanNodes(final, "scan")) {
            const auto& predicate = (*scan)["predicate"];
            if (!predicate.IsNull()) {
                ++scansWithPredicate;
                CollectConjuncts(predicate, pushedConjuncts);
            }
        }
        UNIT_ASSERT_VALUES_EQUAL(scansWithPredicate, 3);
        UNIT_ASSERT_VALUES_EQUAL(pushedConjuncts.size(), 4);
        THashSet<TString> pushedColumns;
        for (const auto* wrappedPredicate : pushedConjuncts) {
            const auto& predicate = UnwrapFilterTruth(*wrappedPredicate);
            UNIT_ASSERT_VALUES_EQUAL(predicate["left"]["kind"].GetStringSafe(), "column");
            UNIT_ASSERT_VALUES_EQUAL(predicate["right"]["kind"].GetStringSafe(), "literal");
            const TString column = SourceColumn(final, predicate["left"]["column"].GetStringSafe());
            UNIT_ASSERT(pushedColumns.insert(column).second);
            const TString kind = predicate["kind"].GetStringSafe();
            const auto& literal = predicate["right"];
            if (column == "t_hour") {
                UNIT_ASSERT_VALUES_EQUAL(kind, "eq");
                UNIT_ASSERT_VALUES_EQUAL(literal["type"].GetStringSafe(), "Int32");
                UNIT_ASSERT_VALUES_EQUAL(literal["value"].GetIntegerSafe(), 8);
            } else if (column == "t_minute") {
                UNIT_ASSERT_VALUES_EQUAL(kind, "gte");
                UNIT_ASSERT_VALUES_EQUAL(literal["type"].GetStringSafe(), "Int32");
                UNIT_ASSERT_VALUES_EQUAL(literal["value"].GetIntegerSafe(), 30);
            } else if (column == "hd_dep_count") {
                UNIT_ASSERT_VALUES_EQUAL(kind, "eq");
                UNIT_ASSERT_VALUES_EQUAL(literal["type"].GetStringSafe(), "Int32");
                UNIT_ASSERT_VALUES_EQUAL(literal["value"].GetIntegerSafe(), 5);
            } else {
                UNIT_ASSERT_VALUES_EQUAL(column, "s_store_name");
                UNIT_ASSERT_VALUES_EQUAL(kind, "eq");
                UNIT_ASSERT_VALUES_EQUAL(literal["type"].GetStringSafe(), "String");
                UNIT_ASSERT_VALUES_EQUAL(literal["value"].GetStringSafe(), "ese");
            }
        }
        UNIT_ASSERT_VALUES_EQUAL(pushedColumns, THashSet<TString>({
            "t_hour",
            "t_minute",
            "hd_dep_count",
            "s_store_name",
        }));

        bool sawDate = false;
        bool sawDecimal = false;
        for (const auto& table : initial["schema"]["tables"].GetArraySafe()) {
            for (const auto& column : table["columns"].GetArraySafe()) {
                const TString type = column["type"].GetStringSafe();
                sawDate = sawDate || type == "Date";
                sawDecimal = sawDecimal || type.StartsWith("Decimal(");
            }
        }
        UNIT_ASSERT(sawDate);
        UNIT_ASSERT(sawDecimal);

        const auto countVoidExpressions = [](const NJson::TJsonValue& snapshot) {
            size_t count = 0;
            for (const auto* project : PlanNodes(snapshot, "project")) {
                for (const auto& column : (*project)["columns"].GetArraySafe()) {
                    count += column["expression"]["kind"].GetStringSafe() == "void";
                }
            }
            return count;
        };
        UNIT_ASSERT_VALUES_EQUAL(countVoidExpressions(initial), 1);
        UNIT_ASSERT_VALUES_EQUAL(countVoidExpressions(final), 1);

        THashMap<TString, size_t> edgeKinds;
        for (const auto& edge : final["stage_graph"]["edges"].GetArraySafe()) {
            ++edgeKinds[edge["kind"].GetStringSafe()];
        }
        // Two column reads are fused into the consuming stages. Count
        // only the explicit connections in the exported physical graph.
        UNIT_ASSERT_VALUES_EQUAL(edgeKinds.size(), 4);
        UNIT_ASSERT_VALUES_EQUAL(edgeKinds["map"], 1);
        UNIT_ASSERT_VALUES_EQUAL(edgeKinds["broadcast"], 3);
        UNIT_ASSERT_VALUES_EQUAL(edgeKinds["union_all"], 1);
        UNIT_ASSERT_VALUES_EQUAL(edgeKinds["merge"], 1);

        const auto verdict = BuildVerificationProblem(results[0], results[1], 60'000);
        UNIT_ASSERT_VALUES_EQUAL(
            verdict["status"].GetStringSafe(),
            "VERIFIED_BOUNDED");
        UNIT_ASSERT_VALUES_EQUAL(verdict["row_bound"].GetIntegerSafe(), 2);
        UNIT_ASSERT_VALUES_EQUAL(verdict["task_bound"].GetIntegerSafe(), 2);
    }
}

} // namespace NKikimr::NKqp
