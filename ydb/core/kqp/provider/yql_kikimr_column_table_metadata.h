#pragma once

#include "yql_kikimr_gateway.h"

#include <ydb/core/protos/flat_scheme_op.pb.h>
#include <util/generic/hash_set.h>

namespace NYql {

// Keep the distribution fact from the same scheme-cache version as the
// column names. A list of partition columns alone does not identify a layout.
struct TKikimrColumnTableMetadata final : TKikimrTableMetadata {
    enum class ELayout {
        Unknown,
        UniformConsistency64,
        ModuloN,
    };

    TKikimrColumnTableMetadata(const TString& cluster, const TString& name,
                               const NKikimrSchemeOp::TColumnTableDescription& description)
        : TKikimrTableMetadata(cluster, name)
        , Layout(DetectLayout(description))
        , ShardCount(description.GetColumnShardCount())
    {}

    const ELayout Layout;
    const ui32 ShardCount;

    static ELayout DetectLayout(const NKikimrSchemeOp::TColumnTableDescription& description) {
        using THash = NKikimrSchemeOp::TColumnTableSharding::THashSharding;
        const auto& layout = description.GetSharding();
        const auto& hash = layout.GetHashSharding();
        const auto count = layout.ColumnShardsSize();
        if (!count || count != description.GetColumnShardCount() || !layout.HasHashSharding() ||
            !hash.HasFunction() || !hash.ColumnsSize() || hash.TabletsForConsistencySize() ||
            hash.HasModuloPartsCount() || hash.TabletsForModuloSize())
        {
            return ELayout::Unknown;
        }
        THashSet<ui64> ids;
        for (auto id : layout.GetColumnShards()) {
            if (!id || !ids.insert(id).second) {
                return ELayout::Unknown;
            }
        }
        if (layout.ShardsInfoSize()) {
            // Storage orders by SequenceIdx when ShardsInfo is populated.
            // The executor indexes ColumnShards when constructing its channels.
            if (layout.ShardsInfoSize() != count) {
                return ELayout::Unknown;
            }
            for (const auto& shard : layout.GetShardsInfo()) {
                if (!shard.GetIsOpenForRead() || !shard.GetIsOpenForWrite() ||
                    shard.GetSequenceIdx() >= count || layout.GetColumnShards(shard.GetSequenceIdx()) != shard.GetTabletId() ||
                    !ids.erase(shard.GetTabletId()))
                {
                    return ELayout::Unknown;
                }
            }
        }
        switch (hash.GetFunction()) {
            case THash::HASH_FUNCTION_CONSISTENCY_64:
                return ELayout::UniformConsistency64;
            case THash::HASH_FUNCTION_MODULO_N:
                return ELayout::ModuloN;
            default:
                return ELayout::Unknown;
        }
    }
};

} // namespace NYql
