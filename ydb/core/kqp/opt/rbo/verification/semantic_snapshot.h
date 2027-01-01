#pragma once

#include "transformation_event.h"

#include <util/generic/string.h>
#include <util/generic/vector.h>

#include <optional>

namespace NKikimr::NKqp {

class TOpRoot;
class TRBOContext;

struct TSemanticSnapshotCatalogColumnV1 {
    TString Name;
    TString Type;
    bool Nullable = false;
};

struct TSemanticSnapshotCatalogKeyV1 {
    TVector<TString> Columns;
    bool NullsDistinct = false;
};

struct TSemanticSnapshotModuloShardsV1 {
    TVector<TString> Keys;
    ui32 Count;
};

struct TSemanticSnapshotCatalogTableV1 {
    // Length-prefixed cluster/path/path-id/sys-view/schema-version identity.
    // This exact string is also used by scan nodes and as the witness table key.
    TString Name;
    // Internal exporter evidence; deliberately absent from snapshot JSON.
    // Zero means that no universal logical String-cell bound was established.
    ui64 MaximumStoredStringCellBytes = 0;
    TVector<TSemanticSnapshotCatalogColumnV1> Columns;
    TVector<TSemanticSnapshotCatalogKeyV1> UniqueKeys;
    // Ready ordinary GLOBAL SYNC index, exact same-name base-row projection.
    std::optional<TString> DerivedFrom;
    // Exact physical key identity; never inferred from a uniqueness constraint.
    std::optional<TVector<TString>> PrimaryKey;
    TVector<TString> UniformColumnShardKeys = {};
    std::optional<TSemanticSnapshotModuloShardsV1> ModuloColumnShards = {};
};

// Capture this once from the initial plan, then reuse it for both exports.  In
// particular, a table removed by optimization must remain in both snapshots.
struct TSemanticSnapshotCatalogV1 {
    TVector<TSemanticSnapshotCatalogTableV1> Tables;
};

struct TSemanticSnapshotCatalogCaptureResult {
    bool IsSupported() const noexcept {
        return UnsupportedReason.empty();
    }

    TSemanticSnapshotCatalogV1 Catalog;
    TString UnsupportedReason;
};

struct TSemanticSnapshotExportResult {
    bool IsSupported() const noexcept {
        return UnsupportedReason.empty();
    }

    TString Json;
    TString UnsupportedReason;
};

enum class ERBOSemanticSnapshotBoundaryV1 {
    Initial,
    Final,
    TransformationPrefix,
};

struct TRBOSemanticSnapshotBoundaryResultV1 {
    bool IsSupported() const noexcept {
        return UnsupportedReason.empty();
    }

    ERBOSemanticSnapshotBoundaryV1 Boundary;
    TString Json;
    TString UnsupportedReason;
    // Empty for Initial and for non-diagnostic runs. A diagnostic Prefix has
    // [1..target]; diagnostic Final has the complete shorter sequence.
    TVector<TRBOTransformationEventV1> TransformationEvents;
    // Identity within one compiler root bundle, in deterministic AST traversal
    // order. These are optimizer roots, not necessarily SQL result ordinals.
    ui32 RootOrdinal = 0;
    ui32 RootCount = 1;
    // Present only for a complete read-only, distinct-root result-slot mapping.
    // Unknown is not result zero. These fields describe capture, not a proof.
    std::optional<ui32> ResultOrdinal = std::nullopt;
    ui32 ResultCount = 0;
    // Optional diagnostic sidecar. Never a semantic snapshot or a proof input
    // without a separately reviewed offline adapter. A strict export rejection
    // must not discard this structural evidence.
    TString NativeStructureJson = {};
    TString NativeStructureError = {};
    TString CompletedStage = {};
    // First event on a native diagnostic prefix. Initial remains the observation
    // and catalog anchor even when earlier roots have changed this input.
    std::optional<TSemanticSnapshotExportResult> NativeRootInput = std::nullopt;
};

class IRBOSemanticSnapshotSink {
public:
    virtual ~IRBOSemanticSnapshotSink() = default;

    // The result is passed by value so the sink owns the JSON or diagnostic.
    virtual void OnSemanticSnapshot(TRBOSemanticSnapshotBoundaryResultV1 result) = 0;

    // Diagnostic-only opt-in. Transformations are numbered from one across the
    // complete optimizer pipeline.  The default cannot affect optimization.
    virtual std::optional<ui64> GetTransformationPrefixTarget() const {
        return std::nullopt;
    }

    virtual std::optional<ui64> GetTransformationPrefixTargetForRoot(ui32 /*rootOrdinal*/) const {
        return GetTransformationPrefixTarget();
    }

    virtual TString GetTransformationStageTarget() const {
        return {};
    }

    // Disabled by default: ordinary capture keeps its existing cost and wire
    // contract. Observing structure never recomputes types or plan properties.
    virtual bool CaptureNativeStructure() const {
        return false;
    }
};

// Query-local helper that captures one shared initial catalog and uses it for
// either the normal Final boundary or a diagnostic Prefix boundary.  A null
// sink makes capture a no-op.  Export and sink failures never escape into
// normal query compilation.
class TSemanticSnapshotPairCaptureV1 {
public:
    explicit TSemanticSnapshotPairCaptureV1(IRBOSemanticSnapshotSink* sink) noexcept;

    TSemanticSnapshotPairCaptureV1(const TSemanticSnapshotPairCaptureV1&) = delete;
    TSemanticSnapshotPairCaptureV1& operator=(const TSemanticSnapshotPairCaptureV1&) = delete;

    // For native capture the root and context must stay alive through
    // prefix selection. Optimize owns both for the entire capture.
    void CaptureInitial(TOpRoot& root, TRBOContext& ctx) noexcept;
    void CaptureFinal(TOpRoot& root, const TRBOContext& ctx) noexcept;
    void CaptureTransformationPrefix(
        TOpRoot& root,
        TRBOContext& ctx,
        const TVector<TRBOTransformationEventV1>& events,
        TStringBuf completedStage = {}) noexcept;

    // Sink configuration is untrusted instrumentation.  Invalid values and
    // exceptions disable the debug hook without changing query compilation.
    // Called at entry to this root, after optimizing all earlier roots.
    // A request for event one also freezes the native input at this point.
    std::optional<ui64> GetTransformationPrefixTarget() noexcept;
    TString GetTransformationStageTarget() const noexcept;

private:
    void CaptureRootInput(TOpRoot& root, const TRBOContext& ctx) noexcept;
    void Deliver(TRBOSemanticSnapshotBoundaryResultV1 result) noexcept;
    void AttachNativeStructure(
        TOpRoot& root, const TRBOContext& ctx,
        TRBOSemanticSnapshotBoundaryResultV1& result,
        TRBOContext* contextForMissingTypes = nullptr) noexcept;

    IRBOSemanticSnapshotSink* Sink = nullptr;
    std::optional<TSemanticSnapshotCatalogV1> Catalog;
    std::optional<TSemanticSnapshotCatalogV1> NativeCatalog;
    struct TNativeRootView {
        TOpRoot* Root = nullptr;
        const TRBOContext* Context = nullptr;
    };
    TNativeRootView PendingInput;
    std::optional<TSemanticSnapshotExportResult> RootInput;
    TString CatalogFailure;
    bool InitialAttempted = false;
};

// Export the strict logical version-one snapshot consumed by rbo_verifier.
// The function performs no I/O and reports every unmodeled semantic construct
// as unsupported instead of omitting it from the snapshot.
TSemanticSnapshotCatalogCaptureResult CaptureSemanticSnapshotCatalogV1(
    TOpRoot& initialRoot, const TRBOContext& ctx);

TSemanticSnapshotExportResult ExportSemanticSnapshotV1(
    TOpRoot& root, const TRBOContext& ctx, const TSemanticSnapshotCatalogV1& catalog);

// Convenience overload for inspecting one plan.  Pairwise verification should
// use CaptureSemanticSnapshotCatalogV1 and the overload above.
TSemanticSnapshotExportResult ExportSemanticSnapshotV1(TOpRoot& root, const TRBOContext& ctx);

// Versioned diagnostic structure for offline admission/model development. It
// preserves typed native scalar trees even when the semantic exporter rejects
// their callables. `logical_complete` only describes the explicitly captured
// logical operator corridor; it does not certify semantic support or safety.
// Missing catalog, unhandled operators, subplans and physical stage state are
// explicit. No mutation, type annotation or property recomputation is performed.
TSemanticSnapshotExportResult ExportNativeStructureSnapshotV1(
    TOpRoot& root, const TRBOContext& ctx,
    const TSemanticSnapshotCatalogV1* catalog = nullptr);

} // namespace NKikimr::NKqp
