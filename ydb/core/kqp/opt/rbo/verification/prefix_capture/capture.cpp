#include "capture.h"

#include <library/cpp/json/json_writer.h>

#include <util/generic/yexception.h>

#include <regex>

namespace NKikimr::NKqp::NRBOPrefixCapture {
namespace {

constexpr TStringBuf Protocol = "ydb-rbo-transformation-prefix-capture-v2";
constexpr TStringBuf InitialSnapshotName = "initial.json";
constexpr TStringBuf PrefixSnapshotName = "prefix.json";
constexpr TStringBuf FinalSnapshotName = "final.json";

void ValidateEvents(
    const TVector<TRBOTransformationEventV1>& events,
    ui64 expectedCount)
{
    if (events.size() != expectedCount) {
        ythrow yexception()
            << "capture has " << events.size()
            << " transformation events; expected " << expectedCount;
    }
    for (ui64 index = 0; index < events.size(); ++index) {
        const auto& event = events[index];
        if (event.Ordinal != index + 1 ||
            event.Stage.empty() ||
            event.Name.empty())
        {
            ythrow yexception()
                << "transformation event " << index + 1
                << " is not contiguous or has an empty stage/name";
        }
        EventKindName(event.Kind);
    }
}

void ValidateSnapshotResult(
    const TRBOSemanticSnapshotBoundaryResultV1& result,
    TStringBuf boundary)
{
    if (result.IsSupported() == result.Json.empty()) {
        ythrow yexception()
            << boundary
            << " snapshot must have exactly one of JSON or an unsupported reason";
    }
}

void ValidateOutput(const TCaptureOutput& capture) {
    if (capture.RequestedOrdinal == 0) {
        ythrow yexception() << "requested transformation ordinal must be positive";
    }
    if (capture.InitialSnapshot.empty()) {
        ythrow yexception() << "initial snapshot is empty";
    }
    if (StatusName(capture.Status) == "UNKNOWN") {
        ythrow yexception() << "capture has an unknown status";
    }

    const bool prefix =
        capture.Status == ECaptureStatus::PrefixCaptured ||
        capture.Status == ECaptureStatus::PrefixUnsupported;
    const ui64 expectedEvents = prefix
        ? capture.RequestedOrdinal
        : capture.Events.size();
    ValidateEvents(capture.Events, expectedEvents);
    if (!prefix && capture.Events.size() >= capture.RequestedOrdinal) {
        ythrow yexception()
            << "completed optimizer reached the requested transformation ordinal";
    }

    const bool supported =
        capture.Status == ECaptureStatus::PrefixCaptured ||
        capture.Status == ECaptureStatus::OptimizerComplete;
    if (supported == capture.CandidateSnapshot.empty()) {
        ythrow yexception()
            << StatusName(capture.Status)
            << " must have exactly one candidate snapshot";
    }
    if (supported != capture.UnsupportedReason.empty()) {
        ythrow yexception()
            << StatusName(capture.Status)
            << " has inconsistent unsupported diagnostics";
    }
}

void ValidateNativeCapture(ERBOSemanticSnapshotBoundaryV1 expected, TStringBuf stage,
    const TVector<TRBOSemanticSnapshotBoundaryResultV1>& boundaries)
{
    const size_t roots = boundaries.size() / 2;
    if (!roots || boundaries.size() % 2) {
        ythrow yexception() << "missing initial or candidate boundaries";
    }
    // The optimizer freezes every initial root before processing any candidate.
    for (size_t i = 0; i < roots; ++i) {
        const auto& initial = boundaries[i];
        const auto& candidate = boundaries[roots + i];
        if (initial.Boundary != ERBOSemanticSnapshotBoundaryV1::Initial ||
            candidate.Boundary != expected ||
            !initial.CompletedStage.empty() || candidate.CompletedStage != stage ||
            initial.NativeRootInput || candidate.NativeRootInput ||
            initial.RootOrdinal != i || candidate.RootOrdinal != i ||
            initial.RootCount != roots || candidate.RootCount != roots ||
            initial.ResultCount != candidate.ResultCount || initial.ResultOrdinal != candidate.ResultOrdinal ||
            initial.NativeStructureJson.empty() || candidate.NativeStructureJson.empty() ||
            !initial.NativeStructureError.empty() || !candidate.NativeStructureError.empty())
        {
            ythrow yexception() << "incomplete native capture for root " << i;
        }
        ValidateEvents(candidate.TransformationEvents, candidate.TransformationEvents.size());
    }
}

} // namespace

void ValidateStageCapture(TStringBuf stage, const TVector<TRBOSemanticSnapshotBoundaryResultV1>& boundaries) {
    if (stage.empty()) {
        ythrow yexception() << "stage name is empty";
    }
    ValidateNativeCapture(ERBOSemanticSnapshotBoundaryV1::TransformationPrefix, stage, boundaries);
}

void ValidateFinalCapture(const TVector<TRBOSemanticSnapshotBoundaryResultV1>& boundaries) {
    ValidateNativeCapture(ERBOSemanticSnapshotBoundaryV1::Final, {}, boundaries);
}

void ValidateRootPrefixCapture(ui32 root, ui64 ordinal,
    const TVector<TRBOSemanticSnapshotBoundaryResultV1>& boundaries)
{
    using EBoundary = ERBOSemanticSnapshotBoundaryV1;
    const size_t count = boundaries.empty() ? 0 : boundaries.front().RootCount;
    if (!ordinal || root >= count || boundaries.size() <= count + root) {
        ythrow yexception() << "missing native boundary for selected root " << root;
    }
    const auto& selected = boundaries[count + root];
    const bool stopped = selected.Boundary == EBoundary::TransformationPrefix;
    if (boundaries.size() != count + (stopped ? size_t(root) + 1 : count)) {
        ythrow yexception() << "incomplete or unexpected boundaries for selected-root capture";
    }
    for (size_t i = 0; i < boundaries.size(); ++i) {
        const bool initial = i < count;
        const size_t slot = initial ? i : i - count;
        const auto& item = boundaries[i];
        const auto& origin = boundaries[slot];
        const auto expected = initial ? EBoundary::Initial
            : stopped && slot == root ? EBoundary::TransformationPrefix : EBoundary::Final;
        if (item.Boundary != expected || item.RootCount != count || item.RootOrdinal != slot ||
            item.ResultCount != origin.ResultCount || item.ResultOrdinal != origin.ResultOrdinal ||
            !item.CompletedStage.empty() || item.NativeStructureJson.empty() || !item.NativeStructureError.empty())
        {
            ythrow yexception() << "inconsistent native boundary for root " << slot;
        }
        const bool needsInput = expected == EBoundary::TransformationPrefix && root != 0 && ordinal == 1;
        if (needsInput != item.NativeRootInput.has_value() ||
            (needsInput && (!item.NativeRootInput->IsSupported() || item.NativeRootInput->Json.empty())))
        {
            ythrow yexception() << "missing, invalid or unexpected native root input for root " << slot;
        }
        if (initial || slot != root) {
            ValidateEvents(item.TransformationEvents, 0);
        }
    }
    ValidateEvents(selected.TransformationEvents, stopped ? ordinal : selected.TransformationEvents.size());
    if (!stopped && selected.TransformationEvents.size() >= ordinal) {
        ythrow yexception() << "selected root reached the ordinal without a prefix stop";
    }
}

TCaptureOutput ClassifyCapture(
    ui64 requestedOrdinal,
    bool preparationSucceeded,
    TVector<TRBOSemanticSnapshotBoundaryResultV1> boundaries,
    TStringBuf preparationIssues)
{
    if (requestedOrdinal == 0) {
        ythrow yexception() << "requested transformation ordinal must be positive";
    }
    if (boundaries.size() != 2) {
        ythrow yexception()
            << "expected exactly two semantic snapshot boundaries, got "
            << boundaries.size() << "; preparation succeeded=" << preparationSucceeded
            << "; preparation issues: " << preparationIssues;
    }

    auto& initial = boundaries[0];
    auto& candidate = boundaries[1];
    if (initial.RootCount != 1 || candidate.RootCount != 1 ||
        initial.RootOrdinal != 0 || candidate.RootOrdinal != 0) {
        ythrow yexception() << "transformation-prefix capture requires a single optimizer root";
    }
    if (initial.Boundary != ERBOSemanticSnapshotBoundaryV1::Initial ||
        !initial.TransformationEvents.empty())
    {
        ythrow yexception()
            << "first boundary must be Initial with no transformation events";
    }
    if (!initial.IsSupported()) {
        ythrow yexception()
            << "initial semantic snapshot is unsupported: "
            << initial.UnsupportedReason;
    }
    ValidateSnapshotResult(initial, "initial");

    const bool prefix = candidate.Boundary ==
        ERBOSemanticSnapshotBoundaryV1::TransformationPrefix;
    const bool final = candidate.Boundary ==
        ERBOSemanticSnapshotBoundaryV1::Final;
    if (!prefix && !final) {
        ythrow yexception()
            << "second boundary must be TransformationPrefix or Final";
    }
    if (prefix && preparationSucceeded) {
        ythrow yexception()
            << "preparation succeeded after an observed transformation-prefix stop";
    }
    if (final && !preparationSucceeded) {
        ythrow yexception()
            << "optimizer preparation failed without an observed transformation-prefix stop: "
            << preparationIssues;
    }

    const ui64 expectedEvents = prefix
        ? requestedOrdinal
        : candidate.TransformationEvents.size();
    ValidateEvents(candidate.TransformationEvents, expectedEvents);
    if (final && candidate.TransformationEvents.size() >= requestedOrdinal) {
        ythrow yexception()
            << "Final boundary reached or exceeded the requested ordinal";
    }
    ValidateSnapshotResult(candidate, prefix ? "prefix" : "final");

    TCaptureOutput output;
    output.RequestedOrdinal = requestedOrdinal;
    output.InitialSnapshot = std::move(initial.Json);
    output.Events = std::move(candidate.TransformationEvents);
    if (candidate.IsSupported()) {
        output.Status = prefix
            ? ECaptureStatus::PrefixCaptured
            : ECaptureStatus::OptimizerComplete;
        output.CandidateSnapshot = std::move(candidate.Json);
    } else {
        output.Status = prefix
            ? ECaptureStatus::PrefixUnsupported
            : ECaptureStatus::FinalUnsupported;
        output.UnsupportedReason = std::move(candidate.UnsupportedReason);
    }
    ValidateOutput(output);
    return output;
}

TStringBuf StatusName(ECaptureStatus status) noexcept {
    switch (status) {
        case ECaptureStatus::PrefixCaptured:
            return "PREFIX_CAPTURED";
        case ECaptureStatus::PrefixUnsupported:
            return "PREFIX_UNSUPPORTED";
        case ECaptureStatus::OptimizerComplete:
            return "OPTIMIZER_COMPLETE";
        case ECaptureStatus::FinalUnsupported:
            return "FINAL_UNSUPPORTED";
    }
    return "UNKNOWN";
}

TStringBuf EventKindName(ERBOTransformationEventKindV1 kind) {
    switch (kind) {
        case ERBOTransformationEventKindV1::RuleApplication:
            return "RULE_APPLICATION";
        case ERBOTransformationEventKindV1::AtomicStageCommit:
            return "ATOMIC_STAGE_COMMIT";
    }
    ythrow yexception() << "capture has an unknown transformation event kind";
}

NJson::TJsonValue SerializeEvents(const TVector<TRBOTransformationEventV1>& history) {
    NJson::TJsonValue events(NJson::JSON_ARRAY);
    for (const auto& event : history) {
        NJson::TJsonValue item(NJson::JSON_MAP);
        item["ordinal"] = event.Ordinal;
        item["kind"] = TString(EventKindName(event.Kind));
        item["stage"] = event.Stage;
        item["name"] = event.Name;
        events.AppendValue(std::move(item));
    }
    return events;
}

TString RenderManifest(const TCaptureOutput& capture) {
    ValidateOutput(capture);

    NJson::TJsonValue root(NJson::JSON_MAP);
    root["protocol"] = TString(Protocol);
    root["requested_ordinal"] = capture.RequestedOrdinal;
    root["status"] = TString(StatusName(capture.Status));
    root["initial_snapshot"] = TString(InitialSnapshotName);

    root["events"] = SerializeEvents(capture.Events);

    switch (capture.Status) {
        case ECaptureStatus::PrefixCaptured:
            root["prefix_snapshot"] = TString(PrefixSnapshotName);
            break;
        case ECaptureStatus::OptimizerComplete:
            root["final_snapshot"] = TString(FinalSnapshotName);
            break;
        case ECaptureStatus::PrefixUnsupported:
        case ECaptureStatus::FinalUnsupported:
            root["unsupported_reason"] = capture.UnsupportedReason;
            break;
    }
    return NJson::WriteJson(root, true, true, true) + "\n";
}

TString RewriteBenchmarkSchemaToColumnStore(const TString& schema) {
    const std::regex table(
        R"(CREATE TABLE [^\(]+ \([^;]*\))",
        std::regex::multiline);
    return TString(std::regex_replace(
        std::string(schema.data(), schema.size()),
        table,
        "$& WITH (STORE = COLUMN, AUTO_PARTITIONING_MIN_PARTITIONS_COUNT = 16);"));
}

TString AddBenchmarkQueryPrelude(const TString& query, TStringBuf queryDirectory) {
    const TString prelude = R"(
$to_decimal = ($x) -> { return cast($x as Decimal(12, 2)); };
$to_decimal_max_precision = ($x) -> { return cast($x as Decimal(35, 2)); };
$round = ($x,$y) -> { return $x; };
)";
    if (queryDirectory == "yql-tpcds") {
        return prelude + "PRAGMA TablePathPrefix = '/Root/test/ds';\n" + query;
    }
    return prelude + query;
}

} // namespace NKikimr::NKqp::NRBOPrefixCapture
