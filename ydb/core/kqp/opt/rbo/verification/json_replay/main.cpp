// Compare the scalar JSON_VALUE UDF and the ColumnShard subcolumn accessor
// on the same binary documents, without a database or optimizer run.
#include <ydb/core/formats/arrow/accessor/plain/accessor.h>
#include <ydb/core/formats/arrow/accessor/sub_columns/accessor.h>
#include <ydb/core/formats/arrow/accessor/sub_columns/json_value_path.h>
#include <yql/essentials/minikql/computation/mkql_computation_node_holders.h>
#include <yql/essentials/minikql/computation/mkql_value_builder.h>
#include <yql/essentials/minikql/mkql_alloc.h>
#include <yql/essentials/types/binary_json/write.h>
#include <yql/essentials/udfs/common/json2/sql_value.h>

#include <util/stream/output.h>
#include <util/string/builder.h>

#include <optional>
#include <set>
#include <string_view>
#include <variant>
#include <vector>

namespace {

using namespace NKikimr;
namespace NS = NArrow::NAccessor::NSubColumns;
constexpr TStringBuf Path = R"($."a.b.c")";

TString ScalarValue(const NBinaryJson::TBinaryJson& binary, NMiniKQL::THolderFactory& factory) {
    using namespace NYql::NUdf;
    using TExtract = NJson2Udf::TSqlValue<EDataSlot::JsonDocument, TUtf8, true>;

    NMiniKQL::TDefaultValueBuilder builder(factory);
    NYql::TIssues issues;
    const auto path = NYql::NJsonPath::ParseJsonPath(Path, issues, 10);
    Y_ENSURE(issues.Empty(), issues.ToString());
    const TUnboxedValue extract = TUnboxedValuePod(new TExtract(TSourcePosition{}));
    const TUnboxedValue args[] = {
        builder.NewString(TStringRef(binary.data(), binary.size())),
        TUnboxedValuePod(new NJson2Udf::TJsonPathResource(path)),
        factory.GetEmptyContainerLazy(),
    };
    auto result = extract.Run(&builder, args);
    Y_ENSURE(result.GetVariantIndex() == 1, "JSON_VALUE returned an error");
    auto value = result.GetVariantItem();
    Y_ENSURE(value, "Expected a scalar value");
    return TString(value.AsStringRef());
}

std::vector<TString> Project(const std::shared_ptr<NArrow::NAccessor::IChunkedArray>& input, NS::EValueType format) {
    NS::TSettings settings(4, 1024, 0, 0, NS::TDataAdapterContainer::GetDefault());
    settings.SetEnableNativeColumns(format == NS::EValueType::Double);
    auto columns = NArrow::NAccessor::TSubColumnsArray::Make(input, settings, input->GetDataType()).DetachResult();
    const auto path = NS::ParseJsonPath(Path).DetachResult();
    auto accessor = columns->GetPathAccessor(path, columns->GetRecordsCount()).DetachResult();
    Y_ENSURE(accessor && accessor->IsValid() && accessor->GetValueType() == format);
    // TGetJsonPath::ExtractArray visits values only after ruling out direct
    // reuse of a native string column.
    Y_ENSURE(!accessor->GetNativeStringArray());
    std::vector<TString> values;
    accessor->VisitValues([&](const std::optional<TStringBuf>& value) {
        Y_ENSURE(value, "Expected a scalar subcolumn");
        values.emplace_back(*value);
    });
    Y_ENSURE(values.size() == input->GetRecordsCount());
    return values;
}

size_t Distinct(const std::vector<TString>& values) {
    return std::set<TString>(values.begin(), values.end()).size();
}

} // namespace

int main() {
    NMiniKQL::TScopedAlloc alloc(__LOCATION__);
    NMiniKQL::TMemoryUsageInfo memory("JSON_VALUE replay");
    NMiniKQL::THolderFactory factory(alloc.Ref(), memory, nullptr);
    NArrow::NAccessor::TTrivialArray::TPlainBuilder<arrow::BinaryType> input;
    const std::vector<TString> numbers = {"1", "2.5", "10000000000", "10000000001", "9007199254740991"};
    std::vector<TString> scalar;
    for (ui32 i = 0; i < numbers.size(); ++i) {
        const TString document = TStringBuilder() << R"({"a.b.c":)" << numbers[i] << "}";
        auto serialized = NBinaryJson::SerializeToBinaryJson(document);
        const auto& binary = std::get<NBinaryJson::TBinaryJson>(serialized);
        input.AddRecord(i, std::string_view(binary.data(), binary.size()));
        scalar.push_back(ScalarValue(binary, factory));
    }
    const auto rows = input.Finish(numbers.size());
    const auto binary = Project(rows, NS::EValueType::BinaryJson);
    const auto native = Project(rows, NS::EValueType::Double);
    Cout << "number\tscalar\tbinary subcolumn\tnative subcolumn" << Endl;
    for (ui32 i = 0; i < numbers.size(); ++i) {
        Cout << numbers[i] << '\t' << scalar[i] << '\t' << binary[i] << '\t' << native[i] << Endl;
    }
    Cout << "distinct values\t" << Distinct(scalar) << '\t' << Distinct(binary) << '\t' << Distinct(native) << Endl;
}
