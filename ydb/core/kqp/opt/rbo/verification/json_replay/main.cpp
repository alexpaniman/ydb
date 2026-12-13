// Compare the scalar JSON_VALUE UDF and the ColumnShard subcolumn accessor
// on the same binary documents, without a database or optimizer run.
#include <ydb/core/formats/arrow/accessor/plain/accessor.h>
#include <ydb/core/formats/arrow/accessor/sub_columns/accessor.h>
#include <ydb/core/formats/arrow/accessor/sub_columns/json_value_path.h>
#include <yql/essentials/minikql/computation/mkql_computation_node_holders.h>
#include <yql/essentials/minikql/computation/mkql_value_builder.h>
#include <yql/essentials/minikql/mkql_alloc.h>
#include <yql/essentials/minikql/mkql_type_ops.h>
#include <yql/essentials/types/binary_json/write.h>
#include <yql/essentials/udfs/common/json2/sql_value.h>

#include <util/stream/output.h>
#include <util/string/builder.h>

#include <algorithm>
#include <bit>
#include <optional>
#include <set>
#include <string_view>
#include <variant>
#include <vector>

namespace {

using namespace NKikimr;
namespace NS = NArrow::NAccessor::NSubColumns;
constexpr TStringBuf DefaultPath = R"($."a.b.c")";

TString ScalarValue(const NBinaryJson::TBinaryJson& binary, NMiniKQL::THolderFactory& factory, TStringBuf source) {
    using namespace NYql::NUdf;
    using TExtract = NJson2Udf::TSqlValue<EDataSlot::JsonDocument, TUtf8, true>;

    NMiniKQL::TDefaultValueBuilder builder(factory);
    NYql::TIssues issues;
    const auto path = NYql::NJsonPath::ParseJsonPath(source, issues, 10);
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

std::vector<TString> Project(const std::shared_ptr<NArrow::NAccessor::IChunkedArray>& input, NS::EValueType format,
                             const NS::TParsedJsonPath& path) {
    NS::TSettings settings(4, 1024, 0, 0, NS::TDataAdapterContainer::GetDefault());
    settings.SetEnableNativeColumns(format == NS::EValueType::Double);
    auto columns = NArrow::NAccessor::TSubColumnsArray::Make(input, settings, input->GetDataType()).DetachResult();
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

double ParseDouble(const TString& text) {
    const auto value = NMiniKQL::ValueFromString(NUdf::EDataSlot::Double, NUdf::TStringRef(text.data(), text.size()));
    Y_ENSURE(value, "Expected a numeric JSON result");
    return value.Get<double>();
}

} // namespace

int main(int argc, char** argv) {
    NMiniKQL::TScopedAlloc alloc(__LOCATION__);
    const bool example = argc == 4 && TStringBuf(argv[1]) == "--example-rows"
        && (TStringBuf(argv[2]) == "1" || TStringBuf(argv[2]) == "2");
    const bool cast = argc == 3 && TStringBuf(argv[1]) == "--cast-example";
    if (argc > 2 && !example && !cast) {
        Cerr << "Usage: kqp_rbo_json_replay [[--example-rows 1|2 | --cast-example] single-member-path]" << Endl;
        return 2;
    }
    const TStringBuf source = argc > 1 ? TStringBuf(argv[argc - 1]) : DefaultPath;
    auto parsed = NS::ParseJsonPath(source);
    if (parsed.IsFail()) {
        Cerr << "Invalid JSON path" << Endl;
        return 2;
    }
    const auto path = parsed.DetachResult();
    if (path.Items.PathTypes.size() != 1 || path.Items.PathTypes.front() != NYql::NJsonPath::EJsonPathItemType::MemberAccess) {
        Cerr << "Expected one JSON object member" << Endl;
        return 2;
    }
    const TString& member = path.Items.PathItems.front();
    // QuoteJsonItem escapes quotes and backslashes, but not JSON controls.
    if (member.empty() || std::ranges::any_of(member, [](unsigned char ch) { return ch < 0x20; })) {
        Cerr << "Unsupported JSON member name" << Endl;
        return 2;
    }
    const TString key = NS::QuoteJsonItem(member);
    NMiniKQL::TMemoryUsageInfo memory("JSON_VALUE replay");
    NMiniKQL::THolderFactory factory(alloc.Ref(), memory, nullptr);
    NArrow::NAccessor::TTrivialArray::TPlainBuilder<arrow::BinaryType> input;
    std::vector<TString> numbers;
    if (cast) {
        // The extra unit is lost by the scalar formatter before SafeCast.
        numbers.push_back("10000000001");
    } else if (example) {
        // Build exactly the batch in the conditional witness. A larger
        // reference batch could exercise a different accessor path.
        numbers.push_back("10000000000");
        if (TStringBuf(argv[2]) == "2") {
            numbers.push_back("10000000001");
        }
    } else {
        numbers = {"1", "2.5", "10000000000", "10000000001", "9007199254740991"};
    }
    std::vector<TString> scalar;
    for (ui32 i = 0; i < numbers.size(); ++i) {
        const TString document = TStringBuilder() << "{" << key << ":" << numbers[i] << "}";
        auto serialized = NBinaryJson::SerializeToBinaryJson(document);
        const auto& binary = std::get<NBinaryJson::TBinaryJson>(serialized);
        input.AddRecord(i, std::string_view(binary.data(), binary.size()));
        scalar.push_back(ScalarValue(binary, factory, source));
    }
    const auto rows = input.Finish(numbers.size());
    const auto binary = Project(rows, NS::EValueType::BinaryJson, path);
    const auto native = Project(rows, NS::EValueType::Double, path);
    Cout << "number\tscalar\tbinary subcolumn\tnative subcolumn" << Endl;
    bool matches = true;
    for (ui32 i = 0; i < numbers.size(); ++i) {
        Cout << numbers[i] << '\t' << scalar[i] << '\t' << binary[i] << '\t' << native[i] << Endl;
        if ((example || cast) && (scalar[i] != "1e+10" || binary[i] != numbers[i] || native[i] != numbers[i])) {
            matches = false;
        }
        if (cast) {
            const double a = ParseDouble(scalar[i]);
            const double b = ParseDouble(binary[i]);
            const double c = ParseDouble(native[i]);
            Cout << "Double bits\t" << std::bit_cast<ui64>(a) << '\t' << std::bit_cast<ui64>(b)
                 << '\t' << std::bit_cast<ui64>(c) << Endl;
            matches &= a == 10000000000.0 && b == 10000000001.0 && c == b;
        }
    }
    Cout << "distinct values\t" << Distinct(scalar) << '\t' << Distinct(binary) << '\t' << Distinct(native) << Endl;
    if (!matches) {
        Cerr << "Native results differ from the verifier's conditional example" << Endl;
        return 1;
    }
    return 0;
}
