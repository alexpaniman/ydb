// Exercise the real two-output DQ partitioners used by witness replay.
#include <library/cpp/testing/unittest/registar.h>

#include <ydb/library/formats/arrow/hash/xx_hash.h>
#include <ydb/library/yql/dq/runtime/dq_columns_resolve.h>
#include <ydb/library/yql/dq/runtime/dq_output_channel.h>
#include <ydb/library/yql/dq/runtime/dq_output_consumer.h>

#include <yql/essentials/minikql/mkql_mem_info.h>
#include <yql/essentials/minikql/computation/mkql_computation_node_holders.h>
#include <yql/essentials/minikql/mkql_alloc.h>
#include <yql/essentials/public/decimal/yql_decimal.h>

#include <limits>

namespace NKikimr::NKqp {
namespace {

using namespace NYql;
using namespace NYql::NDq;

// No serializer or mock hash is involved in the routing decision. Send
// one wide scalar row through the partitioner and inspect both channels.
template<class T, class TMakeType>
ui32 Task(T value, TMakeType makeType, NDqProto::TTaskOutputHashPartition partition) {
    NMiniKQL::TScopedAlloc alloc(__LOCATION__);
    NMiniKQL::TTypeEnvironment env(alloc);
    NMiniKQL::TMemoryUsageHolder memory("DQ partitioning");
    NMiniKQL::THolderFactory holders(alloc.Ref(), memory);
    NMiniKQL::TType* key = makeType(env);
    auto* row = NMiniKQL::TMultiType::Create(1, &key, env);

    TDqChannelSettings settings;
    settings.RowType = row;
    settings.HolderFactory = &holders;
    settings.DstStageId = 1;
    settings.TransportVersion = NDqProto::DATA_TRANSPORT_UV_PICKLE_1_0;
    settings.MaxStoredBytes = 4096;
    settings.MaxChunkBytes = 4096;
    settings.ChannelId = 0;
    auto first = CreateDqOutputChannel(settings);
    settings.ChannelId = 1;
    auto second = CreateDqOutputChannel(settings);
    partition.SetPartitionsCount(2);
    partition.AddKeyColumns("K");
    auto consumer = CreateOutputHashPartitionConsumer(
        {first, second}, {TColumnInfo("K", 0, key, Nothing())}, row, holders, Nothing(), partition, nullptr);
    NUdf::TUnboxedValue cell{NUdf::TUnboxedValuePod(value)};
    consumer->WideConsume(&cell, 1);
    consumer->Finish();
    UNIT_ASSERT(first->HasData() != second->HasData());
    return second->HasData() ? 1 : 0;
}

NDqProto::TTaskOutputHashPartition HashV2() {
    NDqProto::TTaskOutputHashPartition partition;
    partition.MutableHashV2();
    return partition;
}

ui32 DecimalTask(ui8 precision, ui8 scale, NDecimal::TInt128 coefficient) {
    return Task(coefficient, [&](auto& env) {
        return NMiniKQL::TDataDecimalType::Create(precision, scale, env);
    }, HashV2());
}

template<class T>
ui32 NumericTask(T value, NDqProto::TTaskOutputHashPartition partition = HashV2()) {
    return Task(value, [](auto& env) {
        return NMiniKQL::TDataType::Create(NUdf::TDataType<T>::Id, env);
    }, std::move(partition));
}

} // namespace

Y_UNIT_TEST_SUITE(TNumericShuffleContract) {
    Y_UNIT_TEST(UseStoredWidthsBeforeComparingMixedKeys) {
        UNIT_ASSERT_VALUES_EQUAL(NumericTask(1.0f), 1);
        UNIT_ASSERT_VALUES_EQUAL(NumericTask(1.0), 0);
        UNIT_ASSERT_VALUES_EQUAL(NumericTask(2.0f), 0);
        UNIT_ASSERT_VALUES_EQUAL(NumericTask(2.0), 0);
        UNIT_ASSERT_VALUES_EQUAL(NumericTask(-0.0f), NumericTask(0.0f));
        UNIT_ASSERT_VALUES_EQUAL(NumericTask(-0.0), NumericTask(0.0));
        UNIT_ASSERT_VALUES_EQUAL(NumericTask(std::numeric_limits<float>::quiet_NaN()), 0);
        UNIT_ASSERT_VALUES_EQUAL(NumericTask(std::numeric_limits<double>::quiet_NaN()), 0);
        UNIT_ASSERT_VALUES_EQUAL(NumericTask(i32(-1)), NumericTask(i64(-1)));
        UNIT_ASSERT_VALUES_EQUAL(NumericTask(ui32(1)), NumericTask(i64(1)));
    }

    Y_UNIT_TEST(ColumnShardRangeCannotMatchBothModuloShards) {
        for (const ui32 first : {0U, 1U}) {
            NDqProto::TTaskOutputHashPartition partition;
            auto& hash = *partition.MutableColumnShardHashV1();
            hash.SetShardCount(2);
            hash.AddKeyColumnTypes(NUdf::TDataType<i32>::Id);
            hash.AddTaskIndexByHash(first);
            hash.AddTaskIndexByHash(1 - first);
            for (const i32 key : {2, 4}) {
                NArrow::NHash::NXX64::TStreamStringHashCalcer storage(0);
                storage.Start();
                storage.Update(reinterpret_cast<const ui8*>(&key), sizeof(key));
                UNIT_ASSERT_VALUES_EQUAL(storage.Finish() % 2, key == 2 ? 0 : 1);
                UNIT_ASSERT_VALUES_EQUAL(NumericTask(key, partition), first);
            }
        }
    }
}

Y_UNIT_TEST_SUITE(TDecimalShuffleContract) {
    Y_UNIT_TEST(ScaleCanChangeTheTaskBeforeJoinKeyConversion) {
        // 1 and 1.0 are equal after conversion, but their source codes
        // hash differently. 3 and 3.0 happen to collide on two tasks.
        UNIT_ASSERT_VALUES_EQUAL(DecimalTask(10, 0, 1), 0);
        UNIT_ASSERT_VALUES_EQUAL(DecimalTask(12, 1, 10), 1);
        UNIT_ASSERT_VALUES_EQUAL(DecimalTask(10, 0, 3), 0);
        UNIT_ASSERT_VALUES_EQUAL(DecimalTask(12, 1, 30), 0);
        UNIT_ASSERT_VALUES_EQUAL(DecimalTask(10, 0, -1), 0);
        UNIT_ASSERT_VALUES_EQUAL(DecimalTask(12, 1, -10), 1);
        UNIT_ASSERT_VALUES_EQUAL(DecimalTask(10, 0, 9999999999LL), 1);
        UNIT_ASSERT_VALUES_EQUAL(DecimalTask(12, 1, 99999999990LL), 0);
    }

    Y_UNIT_TEST(PrecisionDoesNotChangeTheTaskAtTheSameScale) {
        using namespace NYql::NDecimal;
        const TVector<TInt128> values{0, 1, -1, 3, 10, -10, Inf(), -Inf(), Nan()};
        for (auto v : values) {
            UNIT_ASSERT_VALUES_EQUAL(DecimalTask(10, 1, v), DecimalTask(12, 1, v));
        }
    }
}

} // namespace NKikimr::NKqp
