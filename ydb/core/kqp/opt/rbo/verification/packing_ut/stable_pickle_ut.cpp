#include <library/cpp/testing/unittest/registar.h>
#include <yql/essentials/minikql/mkql_mem_info.h>
#include <yql/essentials/minikql/computation/mkql_computation_node_holders.h>
#include <yql/essentials/minikql/computation/mkql_computation_node_pack.h>
#include <yql/essentials/minikql/mkql_alloc.h>
#include <yql/essentials/minikql/mkql_string_util.h>
#include <yql/essentials/public/decimal/yql_decimal.h>

#include <limits>

namespace NKikimr::NKqp {
namespace {

using namespace NYql;

template <typename T>
void CheckScalarCodes(NMiniKQL::TDataType* type, NMiniKQL::TTypeEnvironment& environment,
                      NMiniKQL::THolderFactory& holders, const TVector<T>& values) {
    auto* optionalType = NMiniKQL::TOptionalType::Create(type, environment);
    NMiniKQL::TValuePacker required(true, type), optional(true, optionalType);
    const TString nullBytes(optional.Pack(NUdf::TUnboxedValuePod()));
    UNIT_ASSERT(!optional.Unpack(nullBytes, holders));
    TVector<TString> encodings;
    for (size_t index = 0; index < values.size(); ++index) {
        const T value = values[index];
        const TString bytes(required.Pack(NUdf::TUnboxedValuePod(value)));
        const TString present(optional.Pack(NUdf::TUnboxedValuePod(value)));
        UNIT_ASSERT_VALUES_EQUAL(bytes, present);
        UNIT_ASSERT(bytes != nullBytes);
        UNIT_ASSERT(required.Unpack(bytes, holders).template Get<T>() == value);
        UNIT_ASSERT(optional.Unpack(present, holders).template Get<T>() == value);
        for (size_t previous = 0; previous < index; ++previous) {
            UNIT_ASSERT_VALUES_EQUAL(bytes == encodings[previous], value == values[previous]);
        }
        encodings.push_back(bytes);
    }
}

template <typename T>
void CheckStableScalarPacking(NUdf::EDataSlot slot, TVector<T> values) {
    NMiniKQL::TScopedAlloc alloc(__LOCATION__);
    NMiniKQL::TTypeEnvironment environment(alloc);
    NMiniKQL::TMemoryUsageHolder memory("StablePickle contract");
    NMiniKQL::THolderFactory holders(alloc.Ref(), memory);
    auto* type = NMiniKQL::TDataType::Create(NUdf::GetDataTypeInfo(slot).TypeId, environment);
    CheckScalarCodes(type, environment, holders, values);
}

void CheckStableTextPacking(NUdf::EDataSlot slot) {
    NMiniKQL::TScopedAlloc alloc(__LOCATION__);
    NMiniKQL::TTypeEnvironment environment(alloc);
    NMiniKQL::TMemoryUsageHolder memory("StablePickle text contract");
    NMiniKQL::THolderFactory holders(alloc.Ref(), memory);
    auto* type = NMiniKQL::TDataType::Create(NUdf::GetDataTypeInfo(slot).TypeId, environment);
    auto* optionalType = NMiniKQL::TOptionalType::Create(type, environment);
    NMiniKQL::TValuePacker required(true, type), optional(true, optionalType);
    const TString nullBytes(optional.Pack(NUdf::TUnboxedValuePod()));
    UNIT_ASSERT(!optional.Unpack(nullBytes, holders));
    TVector<TString> values{"", "a", "b", TString("a\0b", 3), TString("\0", 1),
                           TString("\xc3\xa9"), TString("\xe6\xbc\xa2"), TString("\xf0\x9f\x98\x80")};
    for (size_t length : {7, 8, 15, 16, 127, 128, 255, 256, 16383, 16384}) {
        values.push_back(TString(length, 'x'));
    }
    if (slot == NUdf::EDataSlot::String) {
        values.push_back(TString("\xff\x80\0\xfe", 4));
    }
    TVector<TString> encodings;
    for (size_t index = 0; index < values.size(); ++index) {
        const NUdf::TUnboxedValue value(NMiniKQL::MakeString(values[index]));
        const TString bytes(required.Pack(value)), present(optional.Pack(value));
        UNIT_ASSERT_VALUES_EQUAL(bytes, present);
        UNIT_ASSERT(bytes != nullBytes);
        const auto restoredRequired = required.Unpack(bytes, holders);
        const auto restoredOptional = optional.Unpack(present, holders);
        UNIT_ASSERT(restoredOptional);
        UNIT_ASSERT_VALUES_EQUAL(TString(restoredRequired.AsStringRef()), values[index]);
        UNIT_ASSERT_VALUES_EQUAL(TString(restoredOptional.AsStringRef()), values[index]);
        for (size_t previous = 0; previous < index; ++previous) {
            UNIT_ASSERT_VALUES_EQUAL(bytes == encodings[previous], values[index] == values[previous]);
        }
        encodings.push_back(bytes);
    }
}

} // namespace

Y_UNIT_TEST_SUITE(TStablePickleContract) {
    Y_UNIT_TEST(NativeStablePickleMatchesRuntimeScalarPacking) {
        CheckStableScalarPacking<bool>(NUdf::EDataSlot::Bool, {false, true});
        CheckStableScalarPacking<i8>(NUdf::EDataSlot::Int8, {-128, -1, 0, 1, 127});
        CheckStableScalarPacking<ui8>(NUdf::EDataSlot::Uint8, {0, 1, 127, 128, 255});
        CheckStableScalarPacking<i16>(NUdf::EDataSlot::Int16, {-32768, -1, 0, 1, 127, 128, 32767});
        CheckStableScalarPacking<ui16>(NUdf::EDataSlot::Uint16, {0, 1, 127, 128, 65535});
        CheckStableScalarPacking<i32>(NUdf::EDataSlot::Int32,
            {std::numeric_limits<i32>::min(), -1, 0, 1, 127, 128, 16383, 16384, std::numeric_limits<i32>::max()});
        CheckStableScalarPacking<ui32>(NUdf::EDataSlot::Uint32,
            {0, 1, 127, 128, 16383, 16384, std::numeric_limits<ui32>::max()});
        CheckStableScalarPacking<i64>(NUdf::EDataSlot::Int64,
            {std::numeric_limits<i64>::min(), -1, 0, 1, 127, 128, 16383, 16384, std::numeric_limits<i64>::max()});
        CheckStableScalarPacking<ui64>(NUdf::EDataSlot::Uint64,
            {0, 1, 127, 128, 16383, 16384, std::numeric_limits<ui64>::max()});
        CheckStableScalarPacking<ui16>(NUdf::EDataSlot::Date, {0, 1, 127, 128, 49672});
        CheckStableScalarPacking<ui32>(NUdf::EDataSlot::Datetime, {0, 1, 127, 128, 4291747199U});
        CheckStableScalarPacking<ui64>(NUdf::EDataSlot::Timestamp, {0, 1, 127, 128, 4291747199999999ULL});
    }

    Y_UNIT_TEST(NativeStablePickleMatchesRuntimeTextPacking) {
        CheckStableTextPacking(NUdf::EDataSlot::String);
        CheckStableTextPacking(NUdf::EDataSlot::Utf8);
    }

    Y_UNIT_TEST(DecimalPackingPreservesScaledCodesIncludingNaN) {
        using namespace NYql::NDecimal;
        NMiniKQL::TScopedAlloc alloc(__LOCATION__);
        NMiniKQL::TTypeEnvironment environment(alloc);
        NMiniKQL::TMemoryUsageHolder memory("StablePickle Decimal contract");
        NMiniKQL::THolderFactory holders(alloc.Ref(), memory);

        // Equality of the serialized codes is reflexive even for NaN.
        TVector<TInt128> values{Nan(), -Inf(), Inf(), 0, 1, -1, Nan(), Inf() - 1, -Inf() + 1};
        for (TInt128 boundary = 256; boundary < Inf(); boundary *= 256) {
            for (int delta : {-1, 0, 1}) {
                values.push_back(boundary + delta);
                values.push_back(-boundary + delta);
            }
        }
        CheckScalarCodes(NMiniKQL::TDataDecimalType::Create(35, 0, environment), environment, holders, values);
        CheckScalarCodes<TInt128>(NMiniKQL::TDataDecimalType::Create(15, 4, environment),
                                  environment, holders, {Nan(), 12345, 0, -12345, Nan()});
    }
}

} // namespace NKikimr::NKqp
