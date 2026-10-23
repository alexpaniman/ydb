#include <ydb/core/kqp/ut/rbo/kqp_rbo_test_helpers.h>

#include <ydb/core/kqp/opt/rbo/copy_logical_subtree.h>
#include <ydb/core/kqp/opt/rbo/rules/decorrelation/dependent_join_pushdown.h>
#include <ydb/library/testlib/helpers.h>

#include <yql/essentials/core/yql_expr_optimize.h>

#include <library/cpp/testing/unittest/registar.h>

namespace NKikimr::NKqp {
namespace {

struct TPlan {
    NTests::TIdTestContext Test;
    TExprContext& Ctx = Test.ExprCtx;
    const TPositionHandle Pos;
    TOpRoot Root;

    explicit TPlan(TOrderedIUs<TString> outputs = {})
        : Root(MakeIntrusive<TOpEmptySource>(Pos), Pos, std::move(outputs))
    {}

    TInfoUnitId Id() { return Root.PlanProps.InfoUnitRegistry.AddGenerated(); }

    TExpression Column(TInfoUnitId id) {
        return MakeColumnAccess(id, Pos, &Ctx, &Root.PlanProps);
    }

    TIntrusivePtr<IOperator> Source(TUnorderedIUs ids) {
        TMapIUs values;
        for (const auto id : ids) {
            values.Add(id, MakeConstant("Uint64", "1", Pos, &Ctx));
        }
        return MakeIntrusive<TOpMap>(MakeIntrusive<TOpEmptySource>(Pos), Pos, std::move(values));
    }

    TIntrusivePtr<TOpAddDependencies> Capture(TIntrusivePtr<IOperator> input,
        std::initializer_list<std::pair<TInfoUnitId, TInfoUnitId>> bindings)
    {
        TDependencyIUs captures;
        for (const auto& [local, outer] : bindings) {
            captures.Add(local, TCapturedIU{outer, Ctx.MakeType<TDataExprType>(EDataSlot::Uint64)});
        }
        return MakeIntrusive<TOpAddDependencies>(std::move(input), Pos, std::move(captures));
    }

    TIntrusivePtr<IOperator> Producer(TInfoUnitId parameter, TInfoUnitId local, TInfoUnitId value,
        const TString& comparison = ">")
    {
        return MakeIntrusive<TOpFilter>(Capture(Source({value}), {{local, parameter}}), Pos,
            MakeBinaryPredicate(comparison, Column(value), Column(local)));
    }

    TIntrusivePtr<TOpAggregate> Count(TIntrusivePtr<IOperator> input, TInfoUnitId value, TInfoUnitId output) {
        TAggregationIUs functions;
        functions.Add(output, TOpAggregationTraits{value, "count"});
        return MakeIntrusive<TOpAggregate>(std::move(input), std::move(functions), TOrderedIUs<>{},
            EOpPhase::Undefined, false, Pos);
    }

    TIntrusivePtr<IOperator> DependentJoin(TIntrusivePtr<IOperator> body, TUnorderedIUs parameters) {
        return MakeIntrusive<TOpDependentJoin>(MakeDomainProjection(Source(parameters), parameters, Pos),
            std::move(body), std::move(parameters), Pos);
    }

    void Attach(TIntrusivePtr<IOperator> body, TUnorderedIUs parameters) {
        Root.SetInput(DependentJoin(std::move(body), std::move(parameters)));
    }

    void Decorrelate() {
        TVector<std::unique_ptr<IRule>> rules;
        rules.emplace_back(std::make_unique<TRewriteDependentJoinToCrossJoinNoFreeVarsRule>());
        rules.emplace_back(std::make_unique<TRewriteDependentJoinToCrossJoinRule>());
        rules.emplace_back(std::make_unique<TEliminateDependentJoinDomainRule>());
        rules.emplace_back(std::make_unique<TPushDependentJoinThroughFilterRule>());
        rules.emplace_back(std::make_unique<TPushDependentJoinThroughMapRule>());
        rules.emplace_back(std::make_unique<TPushDependentJoinThroughAggregateRule>());
        rules.emplace_back(std::make_unique<TPushDependentJoinThroughUnionAllRule>());
        rules.emplace_back(std::make_unique<TPushDependentJoinThroughJoinRule>());
        rules.emplace_back(std::make_unique<TPushDependentJoinThroughReplicateRule>());
        rules.emplace_back(std::make_unique<TPushDependentJoinThroughSortRule>());
        rules.emplace_back(std::make_unique<TPushDependentJoinThroughLimitRule>());
        rules.emplace_back(std::make_unique<TDependentJoinNotSupportedRule>());
        TRuleBasedStage("Decorrelation", std::move(rules)).RunStage(Root, Test.RboCtx);
    }

    void Rewrite() {
        Decorrelate();
        Root.ComputeParents();
        Root.RecomputeOutputIUsSubtree();
        UNIT_ASSERT_VALUES_EQUAL(CountKind(EOperator::DependentJoin), 0);
        NTests::AssertIdInvariants(Root, Root.PlanProps);
    }

    size_t CountKind(EOperator kind) {
        size_t count = 0;
        for (const auto& item : IterateSubtree(&Root)) {
            count += item.Current->Kind == kind;
        }
        return count;
    }
};

TInfoUnitId ReplicateOutputColumnId(TOpReplicate& replicateOutput, TInfoUnitId source) {
    return replicateOutput.IsPrimary() ? source : *replicateOutput.GetRebindings().Find(source);
}

// A caller and a subplan that reads the caller's Outer column through Capture.
struct TPullUpFixture : NTests::TIdTestContext {
    const bool Nullable;
    const TInfoUnitId Outer = Id();
    const TInfoUnitId Inner = Id();
    const TInfoUnitId Capture = Id();
    const TInfoUnitId Lookup = Id();
    const TInfoUnitId Result = Id();
    const TInfoUnitId Call = Id();
    const TIntrusivePtr<IOperator> Left = Read({Outer, Lookup});
    const TIntrusivePtr<IOperator> Input = Read({Inner, Result});

    explicit TPullUpFixture(bool nullable = false)
        : Nullable(nullable)
    {
        SetTypes(*Left);
    }

    void SetTypes(IOperator& op) {
        SetType(op, Nullable ? op.GetOutputIUs() : TUnorderedIUs{});
    }

    TExpression Compare(const TString& comparison) {
        return MakeBinaryPredicate(comparison, Column(Inner), Column(Capture));
    }

    TIntrusivePtr<IOperator> Captured(TIntrusivePtr<IOperator> input, TInfoUnitId capture) {
        TDependencyIUs captures;
        captures.Add(capture, TCapturedIU{Outer, Left->GetIUType(Outer, ExprCtx)});
        return MakeIntrusive<TOpAddDependencies>(std::move(input), Pos, std::move(captures));
    }

    TIntrusivePtr<TOpFilter> Correlated(const TExpression& predicate, TIntrusivePtr<IOperator> input) {
        return MakeIntrusive<TOpFilter>(Captured(std::move(input), Capture), Pos, predicate);
    }

    TIntrusivePtr<TOpFilter> Correlated(const TExpression& predicate) {
        return Correlated(predicate, Input);
    }

    void AddExists(TIntrusivePtr<IOperator> body, TInfoUnitId call) {
        SetTypes(*body);
        Props.Subplans.Add(call, std::move(body), ESubplanType::EXISTS);
        Props.Subplans.RefreshDependencies(call);
    }

    void AddExists(TIntrusivePtr<IOperator> body) {
        AddExists(std::move(body), Call);
    }

    void AddIn(TIntrusivePtr<IOperator> body, TInfoUnitId result) {
        SetTypes(*body);
        Props.Subplans.Add(Call, std::move(body), ESubplanType::IN_SUBPLAN, {Lookup}, result);
        Props.Subplans.RefreshDependencies(Call);
    }

    void AddIn(TIntrusivePtr<IOperator> body) {
        AddIn(std::move(body), Result);
    }

    TIntrusivePtr<IOperator> PullUp(const TExpression& predicate) {
        auto result = TPullUpCorrelatedPredicateRule().SimpleMatchAndApply(MakeIntrusive<TOpFilter>(Left, Pos, predicate), RboCtx, Props);
        NTests::AssertIdInvariants(*result, Props);
        return result;
    }

    void AssertDeclined(const TExpression& predicate) {
        auto filter = MakeIntrusive<TOpFilter>(Left, Pos, predicate);
        const auto* original = filter.get();
        auto result = TPullUpCorrelatedPredicateRule().SimpleMatchAndApply(filter, RboCtx, Props);
        UNIT_ASSERT(result.get() == original);
        UNIT_ASSERT(Props.Subplans.Contains(Call));
    }
};

void AssertOnlyKey(const TOpJoin& join, TInfoUnitId caller, TInfoUnitId subplan) {
    UNIT_ASSERT_VALUES_EQUAL(join.JoinKeys.Items().size(), 1);
    UNIT_ASSERT_VALUES_EQUAL(join.JoinKeys.Items()[0].first, caller);
    UNIT_ASSERT_VALUES_EQUAL(join.JoinKeys.Items()[0].second, subplan);
}

bool HasKey(const TOpJoin& join, TInfoUnitId caller, TInfoUnitId subplan) {
    return AnyOf(join.JoinKeys.Items(), [&](const auto& key) {
        return key.first == caller && key.second == subplan;
    });
}

} // anonymous namespace

Y_UNIT_TEST_SUITE(KqpRboDecorrelation) {
    Y_UNIT_TEST(ScalarAggregatesRestoreTheEmptyDomainRowBeforeProjection) {
        for (const TString& function : {TString("count"), TString("sum"), TString("min"), TString("max")}) {
            TPlan plan;
            const auto parameter = plan.Id(), local = plan.Id(), value = plan.Id(), aggregateValue = plan.Id(), output = plan.Id();
            auto aggregate = MakeIntrusive<TOpAggregate>(plan.Producer(parameter, local, value),
                TAggregationIUs{{aggregateValue, {value, function, false, false}}},
                TOrderedIUs<>{}, EOpPhase::Undefined, false, plan.Pos);
            TMapIUs projection;
            projection.Add(output, MakeBinaryPredicate("Coalesce", plan.Column(aggregateValue),
                MakeConstant("Uint64", "0", plan.Pos, &plan.Ctx)));
            auto projected = MakeIntrusive<TOpMap>(aggregate, plan.Pos, std::move(projection));
            plan.Attach(projected, {parameter});
            plan.Rewrite();
            bool restoresDomain = false;
            for (const auto& item : IterateSubtree(&plan.Root)) {
                if (item.Current->Kind == EOperator::Join) {
                    restoresDomain = restoresDomain || CastOperator<TOpJoin>(*item.Current).JoinKind == "Left";
                }
            }
            UNIT_ASSERT_C(restoresDomain, function << " lost the scalar aggregate row for an empty domain group");
        }
    }

    Y_UNIT_TEST(DomainKeysPreserveKnownNullabilityBeforeRetyping) {
        for (const bool annotated : {false, true}) {
            for (const bool nullable : {false, true}) {
                NTests::TIdTestContext f;
                const auto parameter = f.Id();
                TIntrusivePtr<IOperator> caller = f.Read({parameter});
                if (annotated) {
                    f.SetType(*caller, nullable ? TUnorderedIUs{parameter} : TUnorderedIUs{});
                }
                auto domain = MakeSubplanDomain(caller, {parameter}, f.Pos, f.Props);
                TJoinIUs keys;
                keys.Add(parameter, domain.Keys.Items()[0].second);
                auto result = MakeNullSafeJoinKeys(caller, domain.Input, keys, f.Pos, f.RboCtx, f.Props);
                const bool encoded = result.Left() != keys.Left();
                UNIT_ASSERT_VALUES_EQUAL(encoded || HasEqualNullsKey(result), !annotated || nullable);
                if (annotated && !nullable) {
                    UNIT_ASSERT(result.Right() == keys.Right());
                    UNIT_ASSERT(caller->Kind == EOperator::Replicate);
                    UNIT_ASSERT(domain.Input->Kind == EOperator::Aggregate);
                }
            }
        }
    }

    Y_UNIT_TEST(DomainKeysPreserveRequiredDecimalIdentity) {
        for (const bool nativeEqualNulls : {false, true}) {
            for (const bool decimal : {false, true}) {
                for (const bool nullable : {false, true}) {
                    for (ui32 knownSides = 0; knownSides < 4; ++knownSides) {
                        NTests::TIdTestContext f;
                        f.Config->UseBlockHashJoin = nativeEqualNulls;
                        f.Config->EnableBlockHashJoinEqualNulls = nativeEqualNulls;
                        const auto a = f.Id("left"), b = f.Id("right");
                        TIntrusivePtr<IOperator> left = f.Read({a}), right = f.Read({b});
                        const TTypeAnnotationNode* item = decimal
                            ? static_cast<const TTypeAnnotationNode*>(f.ExprCtx.MakeType<TDataExprParamsType>(EDataSlot::Decimal, "10", "0"))
                            : f.ExprCtx.MakeType<TDataExprType>(EDataSlot::Int32);
                        if (nullable) {
                            item = f.ExprCtx.MakeType<TOptionalExprType>(item);
                        }
                        const auto setType = [&](IOperator& op, TInfoUnitId id) {
                            op.Type = f.ExprCtx.MakeType<TListExprType>(f.ExprCtx.MakeType<TStructExprType>(
                                TVector<const TItemExprType*>{f.ExprCtx.MakeType<TItemExprType>(f.ExprCtx.GetIndexAsString(id), item)}));
                        };
                        if (knownSides & 1) {
                            setType(*left, a);
                        }
                        if (knownSides & 2) {
                            setType(*right, b);
                        }
                        const TJoinIUs keys{{a, b}};
                        const auto result = MakeNullSafeJoinKeys(left, right, keys, f.Pos, f.RboCtx, f.Props);
                        const bool identityEncoding = !knownSides || nullable || decimal;
                        UNIT_ASSERT_VALUES_EQUAL(HasEqualNullsKey(result), identityEncoding && nativeEqualNulls);
                        UNIT_ASSERT_VALUES_EQUAL(result.Left() != keys.Left(), identityEncoding && !nativeEqualNulls);
                        UNIT_ASSERT_VALUES_EQUAL(result.Right() != keys.Right(), identityEncoding && !nativeEqualNulls);
                        UNIT_ASSERT(left->GetOutputIUs().Contains(a));
                        UNIT_ASSERT(right->GetOutputIUs().Contains(b));
                        if (identityEncoding && !nativeEqualNulls) {
                            for (const auto& side : {left, right}) {
                                const auto& elements = CastOperator<TOpMap>(*side).GetMapElements();
                                UNIT_ASSERT_VALUES_EQUAL(elements.Keys().Size(), 1);
                                UNIT_ASSERT(elements.Items().begin()->second.GetExpression().GetExpressionBody()->IsCallable("StablePickle"));
                            }
                        }
                    }
                }
            }
        }
    }

    Y_UNIT_TEST(WholePartitionDecimalKeysUsePartitionIdentity) {
        for (const bool nativeEqualNulls : {false, true}) {
            for (const bool decimal : {false, true}) {
                for (const bool nullable : {false, true}) {
                    NTests::TIdTestContext f;
                    f.Config->WindowFunctionsV2 = true;
                    f.Config->UseBlockHashJoin = nativeEqualNulls;
                    f.Config->EnableBlockHashJoinEqualNulls = nativeEqualNulls;
                    const auto key = f.Id("key"), count = f.Id("count");
                    auto source = f.Read({key});
                    const TTypeAnnotationNode* item = decimal
                        ? static_cast<const TTypeAnnotationNode*>(f.ExprCtx.MakeType<TDataExprParamsType>(EDataSlot::Decimal, "10", "0"))
                        : f.ExprCtx.MakeType<TDataExprType>(EDataSlot::Int32);
                    if (nullable) {
                        item = f.ExprCtx.MakeType<TOptionalExprType>(item);
                    }
                    source->Type = f.ExprCtx.MakeType<TListExprType>(f.ExprCtx.MakeType<TStructExprType>(
                        TVector<const TItemExprType*>{f.ExprCtx.MakeType<TItemExprType>(f.ExprCtx.GetIndexAsString(key), item)}));
                    TWindowIUs functions;
                    functions.Add(count, TOpWindowFunc{"count", EWindowFuncKind::Aggregate, {key}});
                    TOpWindowFrame frame;
                    frame.EndKind = EWindowFrameBound::UnboundedFollowing;
                    auto window = MakeIntrusive<TOpWindow>(source, f.Pos, functions, TOrderedIUs<>{key}, TSortIUs{}, frame);
                    const auto result = TExpandWholePartitionWindowRule().SimpleMatchAndApply(window, f.RboCtx, f.Props);
                    UNIT_ASSERT(result->Kind == EOperator::Map);
                    const auto& join = CastOperator<TOpJoin>(*result->GetChild(0));
                    UNIT_ASSERT_VALUES_EQUAL(join.JoinKind, "Inner");
                    UNIT_ASSERT_VALUES_EQUAL(join.JoinKeys.Items().size(), 1);
                    const bool identityEncoding = decimal || nullable;
                    UNIT_ASSERT_VALUES_EQUAL(HasEqualNullsKey(join.JoinKeys), identityEncoding && nativeEqualNulls);
                    UNIT_ASSERT_VALUES_EQUAL(join.JoinKeys.Left().Contains(key), !identityEncoding || nativeEqualNulls);
                    UNIT_ASSERT(join.GetLeftInput()->GetOutputIUs().Contains(key));
                    UNIT_ASSERT(result->GetOutputIUs().Contains(count));
                    if (identityEncoding && !nativeEqualNulls) {
                        for (const auto* side : join.GetChildren()) {
                            const auto& elements = CastOperator<TOpMap>(*side).GetMapElements();
                            UNIT_ASSERT_VALUES_EQUAL(elements.Keys().Size(), 1);
                            UNIT_ASSERT(elements.Items().begin()->second.GetExpression().GetExpressionBody()->IsCallable("StablePickle"));
                        }
                    }
                }
            }
        }
    }

    Y_UNIT_TEST(InlinedJoinFiltersUseLeftRowIdentity) {
        for (const bool nativeEqualNulls : {false, true}) {
            for (const bool decimal : {false, true}) {
                for (const TString& kind : {TString("Left"), TString("LeftSemi"), TString("LeftOnly")}) {
                    NTests::TIdTestContext f;
                    f.Config->UseBlockHashJoin = nativeEqualNulls;
                    f.Config->EnableBlockHashJoinEqualNulls = nativeEqualNulls;
                    f.Config->SetEnableInlineJoinFiltersAfterCBO(true);
                    const auto a = f.Id("identity"), payload = f.Id("payload"), b = f.Id("right");
                    auto left = f.Read({a, payload}), right = f.Read({b});
                    const TTypeAnnotationNode* item = decimal
                        ? static_cast<const TTypeAnnotationNode*>(f.ExprCtx.MakeType<TDataExprParamsType>(EDataSlot::Decimal, "10", "0"))
                        : f.ExprCtx.MakeType<TDataExprType>(EDataSlot::Int32);
                    TVector<const TItemExprType*> fields;
                    for (const auto id : left->GetOutputIUs()) {
                        fields.push_back(f.ExprCtx.MakeType<TItemExprType>(f.ExprCtx.GetIndexAsString(id), item));
                    }
                    left->Type = f.ExprCtx.MakeType<TListExprType>(f.ExprCtx.MakeType<TStructExprType>(fields));
                    left->Props.Metadata.emplace();
                    left->Props.Metadata->KeyColumns = {a};
                    const TJoinIUs ordinaryKeys{{payload, b}};
                    auto original = MakeIntrusive<TOpJoin>(left, right, f.Pos, kind, ordinaryKeys,
                        TVector<TExpression>{MakeBinaryPredicate(">", f.Column(payload), f.Column(b))});
                    const auto result = TInlineJoinFiltersRule().SimpleMatchAndApply(original, f.RboCtx, f.Props);
                    const auto& outer = CastOperator<TOpJoin>(*result);
                    UNIT_ASSERT_VALUES_EQUAL(outer.JoinKind, kind);
                    UNIT_ASSERT_VALUES_EQUAL(outer.JoinKeys.Items().size(), 1);
                    UNIT_ASSERT_VALUES_EQUAL(HasEqualNullsKey(outer.JoinKeys), decimal && nativeEqualNulls);
                    UNIT_ASSERT_VALUES_EQUAL(outer.JoinKeys.Left().Contains(a), !decimal || nativeEqualNulls);
                    UNIT_ASSERT(outer.GetLeftInput()->GetOutputIUs().Contains(a));
                    auto filtered = outer.GetRightInput();
                    if (decimal && !nativeEqualNulls) {
                        UNIT_ASSERT(filtered->Kind == EOperator::Map);
                        filtered = filtered->GetChild(0);
                    }
                    UNIT_ASSERT(filtered->Kind == EOperator::Filter);
                    UNIT_ASSERT(CastOperator<TOpFilter>(*filtered).GetFilterExpression().GetExpressionBody()->IsCallable(">"));
                    const auto& inner = CastOperator<TOpJoin>(*filtered->GetChild(0));
                    UNIT_ASSERT_VALUES_EQUAL(inner.JoinKind, "Inner");
                    UNIT_ASSERT_VALUES_EQUAL(inner.JoinKeys.Items().size(), 1);
                    UNIT_ASSERT(!HasEqualNullsKey(inner.JoinKeys));
                    UNIT_ASSERT(inner.JoinKeys.Right() == ordinaryKeys.Right());
                    UNIT_ASSERT(original->JoinKeys.Left() == ordinaryKeys.Left());
                }
            }
        }
    }


    Y_UNIT_TEST(SubplanDomainRebindsSourcesNotCaptureDefinitions) {
        TPlan plan;
        const auto parameter = plan.Id(), payload = plan.Id(), local = plan.Id(), other = plan.Id(), outer = plan.Id();
        auto caller = plan.Source({parameter, payload});
        auto body = plan.Capture(plan.Source({}), {{local, parameter}, {other, outer}});
        auto domain = MakeSubplanDomain(caller, {parameter}, plan.Pos, plan.Root.PlanProps);
        const auto key = domain.Keys.Items()[0].second;
        UNIT_ASSERT(key != parameter);
        UNIT_ASSERT(caller->GetOutputIUs() == (TUnorderedIUs{parameter, payload}));
        UNIT_ASSERT(domain.Input->GetOutputIUs() == TUnorderedIUs{key});
        auto bound = std::move(domain).Bind(std::move(body), plan.Pos);
        auto& join = CastOperator<TOpDependentJoin>(*bound);
        auto& rebound = CastOperator<TOpAddDependencies>(*join.GetInput());
        UNIT_ASSERT(rebound.GetDependencies().Keys() == (TUnorderedIUs{local, other}));
        UNIT_ASSERT_VALUES_EQUAL(rebound.GetDependencies().Find(local)->Outer, key);
        UNIT_ASSERT_VALUES_EQUAL(rebound.GetDependencies().Find(other)->Outer, outer);
        UNIT_ASSERT(join.Dependencies == TUnorderedIUs{key});
        auto& replicateOutput = CastOperator<TOpReplicate>(*CastOperator<TOpAggregate>(join.GetDomain())->GetInput());
        UNIT_ASSERT(&replicateOutput.GetReplicate() == &CastOperator<TOpReplicate>(*caller).GetReplicate());
    }

    // Each branch reads its own copy of the domain and of the shared producer,
    // as when the rules rebuilt every shared operator they pushed through.
    Y_UNIT_TEST(UnionBranchesGetDomainCopiesAndPrivateProducers) {
        for (const bool reverse : {false, true}) {
            TPlan plan({{0, "parameter"}, {0, "again"}});
            const auto parameter = plan.Id(), local = plan.Id(), value = plan.Id(), output = plan.Id();
            auto hub = TReplicate::Create(plan.Producer(parameter, local, value),
                plan.Pos, plan.Root.PlanProps.InfoUnitRegistry);
            auto first = hub->AddOutput(), second = hub->AddOutput();
            if (reverse) {
                first.Swap(second);
            }
            TUnionAllIUs columns(TUnionInputPolicy{2});
            columns.Add(output, TUnionInputRow{{ReplicateOutputColumnId(*first, value), ReplicateOutputColumnId(*second, value)}});
            plan.Attach(MakeIntrusive<TOpUnionAll>(std::move(first), std::move(second), plan.Pos, std::move(columns)),
                {parameter});

            plan.Rewrite();

            auto& merge = CastOperator<TOpUnionAll>((*plan.Root.GetInput()));
            const auto domain = plan.Root.GetColumns().Items()[0].first;
            UNIT_ASSERT(domain != parameter);
            UNIT_ASSERT_VALUES_EQUAL(plan.Root.GetColumns().Items()[1].first, domain);
            UNIT_ASSERT_VALUES_EQUAL(plan.Root.GetColumns().Items()[0].second, "parameter");
            UNIT_ASSERT_VALUES_EQUAL(plan.Root.GetColumns().Items()[1].second, "again");
            UNIT_ASSERT_VALUES_EQUAL(plan.CountKind(EOperator::AddDependencies), 0);
            UNIT_ASSERT_VALUES_EQUAL(plan.CountKind(EOperator::Join), 2);
            UNIT_ASSERT_VALUES_EQUAL(plan.CountKind(EOperator::Filter), 2);
            const auto* row = merge.GetColumns().Find(domain);
            UNIT_ASSERT(row && row->Inputs[0] != row->Inputs[1]);
            UNIT_ASSERT(!HasFreeCorrelation(plan.Root.GetInput(), {parameter}));
        }
    }

    Y_UNIT_TEST_TWIN(JoinSidesGetNullSafeDomainPairs, EqualNullsJoinKeys) {
        TPlan plan;
        plan.Test.Config->SetUseBlockHashJoin(true);
        plan.Test.Config->SetEnableBlockHashJoinEqualNulls(EqualNullsJoinKeys);
        const auto parameter = plan.Id(), local = plan.Id(), value = plan.Id();
        auto hub = TReplicate::Create(plan.Producer(parameter, local, value),
            plan.Pos, plan.Root.PlanProps.InfoUnitRegistry);
        auto left = hub->AddOutput(), right = hub->AddOutput();
        const auto rightValue = ReplicateOutputColumnId(*right, value);
        auto predicate = MakeBinaryPredicate(">", plan.Column(value), plan.Column(rightValue));
        plan.Attach(MakeIntrusive<TOpJoin>(std::move(left), std::move(right), plan.Pos, "Cross",
            TPairedIUs{}, TVector<TExpression>{predicate}), {parameter});
        plan.Rewrite();
        auto& join = CastOperator<TOpJoin>((*plan.Root.GetInput()));
        UNIT_ASSERT_VALUES_EQUAL(join.JoinKind, "Inner");
        UNIT_ASSERT_VALUES_EQUAL(join.JoinKeys.Items().size(), 1);
        UNIT_ASSERT_VALUES_EQUAL(join.JoinKeys.Items().front().EqualNulls, EqualNullsJoinKeys);
        UNIT_ASSERT_VALUES_EQUAL(join.JoinFilters.size(), 1);
        UNIT_ASSERT(join.JoinFilters.front().GetExpressionBody()->IsCallable(">"));
        for (auto* side : join.GetChildren()) {
            if (!EqualNullsJoinKeys) {
                UNIT_ASSERT(side->Kind == EOperator::Map);
                const auto& map = CastOperator<TOpMap>(*side);
                UNIT_ASSERT_VALUES_EQUAL(map.GetMapElements().Keys().Size(), 1);
                const auto& entry = *map.GetMapElements().Items().begin();
                UNIT_ASSERT(entry.second.GetExpression().GetExpressionBody()->IsCallable("StablePickle"));
            } else {
                for (const auto& item : IterateSubtree(side)) {
                    if (item.Current->Kind != EOperator::Map) {
                        continue;
                    }
                    const auto& map = CastOperator<TOpMap>(*item.Current);
                    for (const auto& entry : map.GetMapElements().Items()) {
                        UNIT_ASSERT(!entry.second.GetExpression().GetExpressionBody()->IsCallable("StablePickle"));
                    }
                }
            }
        }
        UNIT_ASSERT(!HasFreeCorrelation(plan.Root.GetInput(), {parameter}));
    }

    Y_UNIT_TEST(ScalarCountsRestoreZeroAndKeepOneResultDefinition) {
        TPlan plan;
        const auto parameter = plan.Id(), local = plan.Id(), value = plan.Id();
        const auto firstCount = plan.Id(), secondCount = plan.Id(), output = plan.Id();
        auto hub = TReplicate::Create(plan.Producer(parameter, local, value),
            plan.Pos, plan.Root.PlanProps.InfoUnitRegistry);
        auto first = hub->AddOutput(), second = hub->AddOutput();
        const auto secondValue = ReplicateOutputColumnId(*second, value);
        TUnionAllIUs columns(TUnionInputPolicy{2});
        columns.Add(output, TUnionInputRow{{firstCount, secondCount}});
        auto left = plan.Count(std::move(first), value, firstCount);
        auto right = plan.Count(std::move(second), secondValue, secondCount);
        plan.Attach(MakeIntrusive<TOpUnionAll>(std::move(left), std::move(right), plan.Pos, std::move(columns)),
            {parameter});
        plan.Rewrite();
        TUnorderedIUs restored, partials;
        for (const auto& item : IterateSubtree(&plan.Root)) {
            if (item.Current->Kind == EOperator::Map) {
                for (const auto& [id, definition] : CastOperator<TOpMap>(*item.Current).GetMapElements().Items()) {
                    if (definition.GetExpression().GetExpressionBody()->IsCallable("Coalesce")) {
                        restored.Add(id);
                    }
                }
            } else if (item.Current->Kind == EOperator::Aggregate) {
                for (const auto& [id, traits] : CastOperator<TOpAggregate>(*item.Current).GetAggregationTraits().Items()) {
                    if (traits.AggFunction == "count") {
                        partials.Add(id);
                    }
                }
            }
        }
        UNIT_ASSERT(partials == (TUnorderedIUs{firstCount, secondCount}));
        UNIT_ASSERT_VALUES_EQUAL(restored.Size(), 2);
        UNIT_ASSERT(!partials.HasAny(restored));
        const auto& row = *CastOperator<TOpUnionAll>(*plan.Root.GetInput()).GetColumns().Find(output);
        UNIT_ASSERT(restored == (TUnorderedIUs{row.Inputs[0], row.Inputs[1]}));
        UNIT_ASSERT_VALUES_EQUAL(plan.CountKind(EOperator::Filter), 2);
        UNIT_ASSERT_VALUES_EQUAL(plan.CountKind(EOperator::Join), 4); // Per branch: domain cross join + restoration.
    }

    Y_UNIT_TEST(DistinctAllDefinesFreshDomainResults) {
        TPlan plan({{0, "parameter"}});
        const auto parameter = plan.Id(), local = plan.Id(), value = plan.Id(), output = plan.Id();
        TAggregationIUs functions;
        functions.Add(output, TOpAggregationTraits{value, "distinct"});
        auto aggregate = MakeIntrusive<TOpAggregate>(plan.Producer(parameter, local, value),
            std::move(functions), TOrderedIUs<>{value}, EOpPhase::Undefined, true, plan.Pos);
        plan.Attach(std::move(aggregate), {parameter});
        plan.Rewrite();
        auto& result = CastOperator<TOpAggregate>((*plan.Root.GetInput()));
        const auto domain = plan.Root.GetColumns().Items()[0].first;
        UNIT_ASSERT(result.IsDistinctAll());
        UNIT_ASSERT(domain != parameter);
        UNIT_ASSERT(result.GetAggregationTraits().Find(output));
        UNIT_ASSERT(result.GetAggregationTraits().Find(domain));
        UNIT_ASSERT_VALUES_EQUAL(result.GetAggregationTraits().Find(domain)->Input, parameter);
    }

    Y_UNIT_TEST(EqualityBoundDomainEliminatesOnlyBoundKeys) {
        for (const bool partial : {false, true}) {
            TPlan plan(partial ? TOrderedIUs<TString>{{0, "first"}, {1, "second"}}
                               : TOrderedIUs<TString>{{0, "first"}});
            const auto first = plan.Id(), second = plan.Id(), local = plan.Id(), value = plan.Id();
            plan.Attach(plan.Producer(first, local, value, "=="),
                partial ? TUnorderedIUs{first, second} : TUnorderedIUs{first});
            plan.Rewrite();
            UNIT_ASSERT_VALUES_EQUAL(plan.Root.GetColumns().Items()[0].first, local);
            if (partial) {
                auto& join = CastOperator<TOpJoin>(*plan.Root.GetInput());
                auto& domain = CastOperator<TOpAggregate>(*join.GetLeftInput());
                UNIT_ASSERT_VALUES_EQUAL(domain.GetKeyColumns().Items().size(), 1);
                UNIT_ASSERT(domain.GetOutputIUs().Contains(plan.Root.GetColumns().Items()[1].first));
            } else {
                UNIT_ASSERT_VALUES_EQUAL(plan.CountKind(EOperator::Join), 0);
                UNIT_ASSERT_VALUES_EQUAL(plan.CountKind(EOperator::Replicate), 0);
                auto& filter = CastOperator<TOpFilter>(*plan.Root.GetInput());
                // Domain binding must retain scalar equality, rather than only
                // testing presence: NaN equality is false even when present.
                UNIT_ASSERT(filter.GetFilterExpression().MaybeEquiJoinCondition());
                const TEquiJoinCondition equality(filter.GetFilterExpression());
                UNIT_ASSERT_VALUES_EQUAL(equality.GetLeftIU(), value);
                UNIT_ASSERT_VALUES_EQUAL(equality.GetRightIU(), local);
                auto& bindings = CastOperator<TOpMap>(*filter.GetInput());
                UNIT_ASSERT_VALUES_EQUAL(bindings.FindOutputElement(local)->GetColumnAccess(), value);
            }
        }
    }

    Y_UNIT_TEST(EqualityBoundDomainLeavesResolvedPgEqualityUnchanged) {
        for (const bool annotated : {false, true}) {
            for (const bool heterogeneous : {false, true}) {
                TPlan plan({{0, "parameter"}});
                const auto parameter = plan.Id(), local = plan.Id(), value = plan.Id();
                // PostgreSQL OID 15 is int4 = int8; OID 410 is int8 = int8.
                const auto* captureType = plan.Ctx.MakeType<TPgExprType>(heterogeneous ? 23 : 20);
                const auto* innerType = plan.Ctx.MakeType<TPgExprType>(20);
                auto source = plan.Test.Read({value});
                auto domain = plan.Test.Read({parameter});
                if (annotated) {
                    source->Type = plan.Ctx.MakeType<TListExprType>(plan.Ctx.MakeType<TStructExprType>(
                        TVector<const TItemExprType*>{plan.Ctx.MakeType<TItemExprType>(
                            plan.Ctx.GetIndexAsString(value), innerType)}));
                    domain->Type = plan.Ctx.MakeType<TListExprType>(plan.Ctx.MakeType<TStructExprType>(
                        TVector<const TItemExprType*>{plan.Ctx.MakeType<TItemExprType>(
                            plan.Ctx.GetIndexAsString(parameter), captureType)}));
                }
                TDependencyIUs captures;
                captures.Add(local, TCapturedIU{parameter, captureType});
                auto captured = MakeIntrusive<TOpAddDependencies>(source, plan.Pos, std::move(captures));
                auto row = plan.Ctx.NewArgument(plan.Pos, "row");
                auto predicate = plan.Ctx.NewCallable(plan.Pos, "PgResolvedOp", {
                    plan.Ctx.NewAtom(plan.Pos, "="),
                    plan.Ctx.NewAtom(plan.Pos, heterogeneous ? "15" : "410"),
                    plan.Ctx.NewCallable(plan.Pos, "Member", {row, plan.Ctx.NewAtom(plan.Pos, local)}),
                    plan.Ctx.NewCallable(plan.Pos, "Member", {row, plan.Ctx.NewAtom(plan.Pos, value)})});
                auto lambda = plan.Ctx.NewLambda(plan.Pos, plan.Ctx.NewArguments(plan.Pos, {row}), std::move(predicate));
                auto filter = MakeIntrusive<TOpFilter>(captured, plan.Pos,
                    TExpression(lambda, &plan.Ctx, &plan.Root.PlanProps));
                auto dependent = MakeIntrusive<TOpDependentJoin>(domain, filter, TUnorderedIUs{parameter}, plan.Pos);
                plan.Root.SetInput(dependent);
                plan.Root.ComputeParents();
                const auto sourceType = source->Type;
                const auto domainType = domain->Type;
                const auto registrySize = plan.Root.PlanProps.InfoUnitRegistry.Size();
                UNIT_ASSERT(filter->GetFilterExpression().MaybeEquiJoinCondition());

                auto result = TEliminateDependentJoinDomainRule().SimpleMatchAndApply(
                    dependent, plan.Test.RboCtx, plan.Root.PlanProps);

                UNIT_ASSERT(result == dependent);
                UNIT_ASSERT(plan.Root.GetInput() == dependent);
                UNIT_ASSERT(dependent->GetDomain() == domain);
                UNIT_ASSERT(dependent->GetInput() == filter);
                UNIT_ASSERT(filter->GetInput() == captured);
                UNIT_ASSERT(captured->GetInput() == source);
                UNIT_ASSERT(filter->GetFilterExpression().GetLambda() == lambda);
                UNIT_ASSERT(captured->GetDependencies().Find(local)->Type == captureType);
                UNIT_ASSERT_VALUES_EQUAL(captured->GetDependencies().Find(local)->Outer, parameter);
                UNIT_ASSERT(source->Type == sourceType);
                UNIT_ASSERT(domain->Type == domainType);
                UNIT_ASSERT_VALUES_EQUAL(plan.Root.GetColumns().Items()[0].first, parameter);
                UNIT_ASSERT_VALUES_EQUAL(plan.Root.PlanProps.InfoUnitRegistry.Size(), registrySize);
                UNIT_ASSERT_VALUES_EQUAL(plan.CountKind(EOperator::Map), 0);
            }
        }
    }

    Y_UNIT_TEST(EqualityBoundDomainPreservesDecimalCaptureAnnotations) {
        for (ui32 optionalDepth = 0; optionalDepth < 3; ++optionalDepth) {
            for (const bool reversed : {false, true}) {
                // Same annotation remains optimizable. Other cases must leave
                // the domain intact, including an unavailable inner annotation.
                for (ui32 variant = 0; variant < 5; ++variant) {
                    TPlan plan({{0, "parameter"}});
                    const auto parameter = plan.Id(), local = plan.Id(), value = plan.Id();
                    const TTypeAnnotationNode* captureType = plan.Ctx.MakeType<TDataExprParamsType>(EDataSlot::Decimal, "10", "1");
                    const TTypeAnnotationNode* innerType = plan.Ctx.MakeType<TDataExprParamsType>(EDataSlot::Decimal,
                        variant == 1 ? "12" : "10", variant == 2 ? "0" : "1");
                    for (ui32 depth = 0; depth < optionalDepth; ++depth) {
                        captureType = plan.Ctx.MakeType<TOptionalExprType>(captureType);
                    }
                    const ui32 innerDepth = variant == 3 ? (optionalDepth ? optionalDepth - 1 : 1) : optionalDepth;
                    for (ui32 depth = 0; depth < innerDepth; ++depth) {
                        innerType = plan.Ctx.MakeType<TOptionalExprType>(innerType);
                    }
                    auto source = plan.Test.Read({value});
                    auto domain = plan.Test.Read({parameter});
                    domain->Type = plan.Ctx.MakeType<TListExprType>(plan.Ctx.MakeType<TStructExprType>(
                        TVector<const TItemExprType*>{plan.Ctx.MakeType<TItemExprType>(plan.Ctx.GetIndexAsString(parameter), captureType)}));
                    if (variant != 4) {
                        source->Type = plan.Ctx.MakeType<TListExprType>(plan.Ctx.MakeType<TStructExprType>(
                            TVector<const TItemExprType*>{plan.Ctx.MakeType<TItemExprType>(plan.Ctx.GetIndexAsString(value), innerType)}));
                    }
                    TDependencyIUs captures;
                    captures.Add(local, TCapturedIU{parameter, captureType});
                    auto captured = MakeIntrusive<TOpAddDependencies>(source, plan.Pos, std::move(captures));
                    auto predicate = MakeBinaryPredicate("==", plan.Column(reversed ? value : local), plan.Column(reversed ? local : value));
                    const auto lambda = predicate.GetLambda();
                    auto filter = MakeIntrusive<TOpFilter>(captured, plan.Pos, std::move(predicate));
                    auto dependent = MakeIntrusive<TOpDependentJoin>(domain, filter, TUnorderedIUs{parameter}, plan.Pos);
                    plan.Root.SetInput(dependent);
                    plan.Root.ComputeParents();
                    const auto sourceType = source->Type, domainType = domain->Type;
                    const auto registrySize = plan.Root.PlanProps.InfoUnitRegistry.Size();
                    UNIT_ASSERT(filter->GetFilterExpression().MaybeEquiJoinCondition());

                    const auto result = TEliminateDependentJoinDomainRule().SimpleMatchAndApply(
                        dependent, plan.Test.RboCtx, plan.Root.PlanProps);

                    if (variant == 0) {
                        UNIT_ASSERT(result != dependent);
                        UNIT_ASSERT(result->Kind == EOperator::Filter);
                        UNIT_ASSERT(result->GetChild(0)->Kind == EOperator::Map);
                        bool retainedEquality = false;
                        for (const auto& conjunct : CastOperator<TOpFilter>(*result).GetFilterExpression().SplitConjunct()) {
                            retainedEquality |= conjunct.GetExpressionBody()->IsCallable("==");
                        }
                        UNIT_ASSERT(retainedEquality);
                        continue;
                    }
                    UNIT_ASSERT(result == dependent);
                    UNIT_ASSERT(plan.Root.GetInput() == dependent);
                    UNIT_ASSERT(dependent->GetDomain() == domain);
                    UNIT_ASSERT(dependent->GetInput() == filter);
                    UNIT_ASSERT(filter->GetInput() == captured);
                    UNIT_ASSERT(captured->GetInput() == source);
                    UNIT_ASSERT(filter->GetFilterExpression().GetLambda() == lambda);
                    UNIT_ASSERT(captured->GetDependencies().Find(local)->Type == captureType);
                    UNIT_ASSERT_VALUES_EQUAL(captured->GetDependencies().Find(local)->Outer, parameter);
                    UNIT_ASSERT(source->Type == sourceType);
                    UNIT_ASSERT(domain->Type == domainType);
                    UNIT_ASSERT_VALUES_EQUAL(plan.Root.GetColumns().Items()[0].first, parameter);
                    UNIT_ASSERT_VALUES_EQUAL(plan.Root.PlanProps.InfoUnitRegistry.Size(), registrySize);
                    UNIT_ASSERT_VALUES_EQUAL(plan.CountKind(EOperator::Map), 0);
                }
            }
        }
    }


    Y_UNIT_TEST(RepeatedCapturesReadTheDomainColumn) {
        TPlan plan({{1, "one"}, {2, "two"}});
        const auto parameter = plan.Id(), one = plan.Id(), two = plan.Id();
        plan.Attach(plan.Capture(plan.Source({}), {{one, parameter}, {two, parameter}}), {parameter});
        plan.Rewrite();
        UNIT_ASSERT(!HasFreeCorrelation(plan.Root.GetInput(), {parameter}));
        UNIT_ASSERT_VALUES_EQUAL(CastOperator<TOpJoin>(*plan.Root.GetInput()).JoinKind, "Cross");
        UNIT_ASSERT_VALUES_EQUAL(plan.Root.GetColumns().Items()[0].first, parameter);
        UNIT_ASSERT_VALUES_EQUAL(plan.Root.GetColumns().Items()[1].first, parameter);
    }

    Y_UNIT_TEST(NestedScopesLowerInsideOut) {
        TPlan plan;
        const auto parameter = plan.Id(), innerParameter = plan.Id(), innerLocal = plan.Id();
        auto domain = MakeDomainProjection(plan.Capture(plan.Source({}), {{innerParameter, parameter}}),
            {innerParameter}, plan.Pos);
        auto inner = MakeIntrusive<TOpDependentJoin>(std::move(domain),
            plan.Capture(plan.Source({}), {{innerLocal, innerParameter}}), TUnorderedIUs{innerParameter}, plan.Pos);
        UNIT_ASSERT(HasFreeCorrelation(inner, {parameter}));
        plan.Attach(std::move(inner), {parameter});
        plan.Rewrite();
        UNIT_ASSERT_VALUES_EQUAL(plan.CountKind(EOperator::AddDependencies), 0);
    }

    Y_UNIT_TEST(UnsupportedCorrelatedOperatorFails) {
        TPlan plan;
        const auto parameter = plan.Id(), local = plan.Id(), value = plan.Id();
        // The count reads a parameter: there is no common bound for the row numbers.
        auto limit = MakeIntrusive<TOpLimit>(plan.Producer(parameter, local, value), plan.Pos,
            plan.Column(local), EOpPhase::Undefined);
        plan.Attach(std::move(limit), {parameter});
        auto* old = plan.Root.GetInput().Get();
        UNIT_ASSERT_EXCEPTION_CONTAINS(plan.Decorrelate(), yexception, "Cannot decorrelate");
        UNIT_ASSERT(plan.Root.GetInput().Get() == old);
        UNIT_ASSERT(HasFreeCorrelation(CastOperator<TOpDependentJoin>(*old).GetInput(), {parameter}));
    }

    // Consumers outside the dependent join keep reading the original producer.
    Y_UNIT_TEST(CorrelatedReplicateIsCopiedForItsConsumer) {
        TPlan plan;
        const auto parameter = plan.Id(), local = plan.Id(), value = plan.Id();
        auto hub = TReplicate::Create(plan.Producer(parameter, local, value),
            plan.Pos, plan.Root.PlanProps.InfoUnitRegistry);
        auto inside = hub->AddOutput(), outside = hub->AddOutput();
        auto dependent = plan.DependentJoin(std::move(inside), {parameter});
        plan.Root.SetInput(MakeIntrusive<TOpJoin>(std::move(dependent), std::move(outside), plan.Pos, "Cross", TPairedIUs{}));
        plan.Decorrelate();
        UNIT_ASSERT_VALUES_EQUAL(plan.CountKind(EOperator::DependentJoin), 0);
        auto& join = CastOperator<TOpJoin>(*plan.Root.GetInput());
        UNIT_ASSERT(!HasFreeCorrelation(join.GetLeftInput(), {parameter}));
        UNIT_ASSERT(HasFreeCorrelation(join.GetRightInput(), {parameter}));
        UNIT_ASSERT(&CastOperator<TOpReplicate>(*join.GetRightInput()).GetReplicate() == hub.Get());
        UNIT_ASSERT(HasFreeCorrelation(hub->GetInput(), {parameter}));
    }

    Y_UNIT_TEST(CorrelatedReplicateRejectsUnsafeCopiesBeforeChangingInputs) {
        enum class EBlocker { Average, Random, SubplanCall };
        for (const auto blocker : {EBlocker::Average, EBlocker::Random, EBlocker::SubplanCall}) {
            TPlan plan;
            const auto parameter = plan.Id(), local = plan.Id(), value = plan.Id(), result = plan.Id();
            TIntrusivePtr<IOperator> producer = plan.Producer(parameter, local, value);
            if (blocker == EBlocker::Average) {
                TAggregationIUs functions;
                functions.Add(result, TOpAggregationTraits{value, "avg"});
                producer = MakeIntrusive<TOpAggregate>(producer, std::move(functions), TOrderedIUs<>{},
                    EOpPhase::Undefined, false, plan.Pos);
            } else if (blocker == EBlocker::Random) {
                producer = MakeIntrusive<TOpFilter>(producer, plan.Pos,
                    MakeBinaryPredicate(">", MakeUnaryCallable("RandomNumber", plan.Column(value)), plan.Column(local)));
            } else {
                const auto call = plan.Id(), inner = plan.Id();
                plan.Root.PlanProps.Subplans.Add(call, plan.Source({inner}), ESubplanType::EXPR, {}, inner);
                TMapIUs definitions;
                definitions.Add(result, plan.Column(call));
                producer = MakeIntrusive<TOpMap>(producer, plan.Pos, std::move(definitions));
            }
            const auto originalInput = producer->GetChild(0);
            auto hub = TReplicate::Create(producer, plan.Pos, plan.Root.PlanProps.InfoUnitRegistry);
            auto inside = hub->AddOutput(), outside = hub->AddOutput();
            auto dependent = plan.DependentJoin(inside, {parameter});
            plan.Root.SetInput(MakeIntrusive<TOpJoin>(dependent, outside, plan.Pos, "Cross", TJoinIUs{}));
            plan.Root.ComputeParents();
            const auto previousSize = plan.Root.PlanProps.InfoUnitRegistry.Size();
            TPushDependentJoinThroughReplicateRule rule;

            auto rewritten = rule.SimpleMatchAndApply(dependent, plan.Test.RboCtx, plan.Root.PlanProps);

            UNIT_ASSERT(rewritten == dependent);
            UNIT_ASSERT(hub->GetInput() == producer);
            UNIT_ASSERT(producer->GetChild(0) == originalInput);
            UNIT_ASSERT_VALUES_EQUAL(plan.Root.PlanProps.InfoUnitRegistry.Size(), previousSize);
            UNIT_ASSERT_VALUES_EQUAL(hub->GetOutputs().size(), 2);
        }
    }

    Y_UNIT_TEST(CorrelatedReplicateCopiesSumWithoutTypes) {
        TPlan plan;
        const auto parameter = plan.Id(), local = plan.Id(), value = plan.Id(), result = plan.Id();
        auto input = plan.Producer(parameter, local, value);
        TAggregationIUs functions;
        functions.Add(result, TOpAggregationTraits{value, "sum"});
        auto producer = MakeIntrusive<TOpAggregate>(input, std::move(functions), TOrderedIUs<>{},
            EOpPhase::Undefined, false, plan.Pos);
        auto hub = TReplicate::Create(producer, plan.Pos, plan.Root.PlanProps.InfoUnitRegistry);
        auto inside = hub->AddOutput(), outside = hub->AddOutput();
        auto dependent = plan.DependentJoin(inside, {parameter});
        plan.Root.SetInput(MakeIntrusive<TOpJoin>(dependent, outside, plan.Pos, "Cross", TJoinIUs{}));
        plan.Root.ComputeParents();
        UNIT_ASSERT(!input->Type);

        auto rewritten = TPushDependentJoinThroughReplicateRule().SimpleMatchAndApply(
            dependent, plan.Test.RboCtx, plan.Root.PlanProps);

        UNIT_ASSERT(rewritten != dependent);
        auto& copy = CastOperator<TOpAggregate>(*CastOperator<TOpDependentJoin>(*rewritten).GetInput());
        UNIT_ASSERT(&copy != producer.Get());
        UNIT_ASSERT(!copy.GetAggregationTraits().Keys().Contains(result));
        auto& originalReplicateOutput = CastOperator<TOpReplicate>(*producer->GetInput());
        auto& copiedReplicateOutput = CastOperator<TOpReplicate>(*copy.GetInput());
        UNIT_ASSERT(&originalReplicateOutput.GetReplicate() == &copiedReplicateOutput.GetReplicate());
        UNIT_ASSERT(originalReplicateOutput.GetInput() == input);
    }

    Y_UNIT_TEST(ExistsPullUpTurnsPredicatesIntoJoinConditions) {
        for (const bool negated : {false, true}) {
            TPullUpFixture f;
            f.AddExists(f.Correlated(MakeConjunction({f.Compare("=="), f.Compare("!=")})));

            auto result = f.PullUp(negated ? MakeNegation(f.Column(f.Call)) : f.Column(f.Call));

            auto& join = CastOperator<TOpJoin>(*result);
            UNIT_ASSERT_VALUES_EQUAL(join.JoinKind, negated ? "LeftOnly" : "LeftSemi");
            UNIT_ASSERT(join.GetLeftInput() == f.Left);
            UNIT_ASSERT(join.GetRightInput() == f.Input);
            AssertOnlyKey(join, f.Outer, f.Inner);
            UNIT_ASSERT_VALUES_EQUAL(join.JoinFilters.size(), 1);
            UNIT_ASSERT(join.JoinFilters[0].GetRawInputIUs() == (TUnorderedIUs{f.Inner, f.Outer}));
            UNIT_ASSERT(!f.Props.Subplans.Contains(f.Call));
        }
    }

    Y_UNIT_TEST(ExistsPullUpOrientsJoinKeys) {
        TPullUpFixture f;
        f.AddExists(f.Correlated(MakeBinaryPredicate("==", f.Column(f.Capture), f.Column(f.Inner))));

        auto result = f.PullUp(f.Column(f.Call));

        AssertOnlyKey(CastOperator<TOpJoin>(*result), f.Outer, f.Inner);
    }

    Y_UNIT_TEST(ExistsPullUpKeepsLocalPredicatesOnTheInput) {
        TPullUpFixture f;
        f.AddExists(f.Correlated(MakeConjunction({f.Compare("=="), MakeBinaryPredicate(">", f.Column(f.Inner), f.Constant())})));

        auto result = f.PullUp(f.Column(f.Call));

        auto& join = CastOperator<TOpJoin>(*result);
        UNIT_ASSERT(join.JoinFilters.empty());
        auto& local = CastOperator<TOpFilter>(*join.GetRightInput());
        UNIT_ASSERT(local.GetInput() == f.Input);
        UNIT_ASSERT(local.GetFilterExpression().GetRawInputIUs() == TUnorderedIUs{f.Inner});
    }

    Y_UNIT_TEST(ExistsPullUpKeepsCallerOnlyPredicatesInTheJoin) {
        TPullUpFixture f;
        f.AddExists(f.Correlated(MakeConjunction({f.Compare("=="), MakeBinaryPredicate(">", f.Column(f.Capture), f.Constant())})));

        auto result = f.PullUp(f.Column(f.Call));

        auto& join = CastOperator<TOpJoin>(*result);
        UNIT_ASSERT(join.GetLeftInput() == f.Left);
        UNIT_ASSERT_VALUES_EQUAL(join.JoinFilters.size(), 1);
        UNIT_ASSERT(join.JoinFilters[0].GetRawInputIUs() == TUnorderedIUs{f.Outer});
    }

    Y_UNIT_TEST(ExistsPullUpLooksThroughMaps) {
        TPullUpFixture f;
        const auto alias = f.Id();
        auto map = f.Copies(f.Correlated(f.Compare("==")), {{alias, f.Inner}});
        f.AddExists(MakeIntrusive<TOpFilter>(map, f.Pos, MakeBinaryPredicate("!=", f.Column(alias), f.Column(f.Capture))));

        auto result = f.PullUp(f.Column(f.Call));

        auto& join = CastOperator<TOpJoin>(*result);
        AssertOnlyKey(join, f.Outer, f.Inner);
        UNIT_ASSERT_VALUES_EQUAL(join.JoinFilters.size(), 1);
        UNIT_ASSERT(join.JoinFilters[0].GetRawInputIUs() == (TUnorderedIUs{alias, f.Outer}));
        UNIT_ASSERT(CastOperator<TOpMap>(*join.GetRightInput()).GetInput() == f.Input);
    }

    Y_UNIT_TEST(ExistsPullUpUsesPlainKeysForNullableColumns) {
        TPullUpFixture f(/*nullable=*/true);
        f.AddExists(f.Correlated(MakeConjunction({f.Compare("=="), f.Compare("!=")})));

        auto result = f.PullUp(f.Column(f.Call));

        auto& join = CastOperator<TOpJoin>(*result);
        AssertOnlyKey(join, f.Outer, f.Inner);
        UNIT_ASSERT(!HasEqualNullsKey(join.JoinKeys));
    }

    Y_UNIT_TEST(ExistsPullUpKeepsTheUncorrelatedInputWhole) {
        TPullUpFixture f;
        const auto value = f.Id();
        TAggregationIUs functions;
        functions.Add(f.Id(), TOpAggregationTraits{value, "avg"});
        TOrderedIUs<> groupKeys;
        groupKeys.Append(f.Inner);
        TIntrusivePtr<IOperator> input = MakeIntrusive<TOpAggregate>(f.Read({f.Inner, value}), std::move(functions), std::move(groupKeys),
            EOpPhase::Undefined, false, f.Pos);
        // Nothing below the correlation is copied, so this input is not a barrier.
        UNIT_ASSERT(!CanDuplicateOperator(*input, f.RboCtx.UdfDeterminism));
        f.AddExists(f.Correlated(f.Compare("=="), input));

        auto result = f.PullUp(f.Column(f.Call));

        UNIT_ASSERT(CastOperator<TOpJoin>(*result).GetRightInput() == input);
    }

    Y_UNIT_TEST(ExistsPullUpSkipsConjunctsItCannotRewrite) {
        TPullUpFixture f;
        const auto key = f.Id(), capture = f.Id(), rewritable = f.Id();
        f.AddExists(f.Correlated(f.Compare(">")));
        f.AddExists(MakeIntrusive<TOpFilter>(f.Captured(f.Read({key}), capture), f.Pos,
            MakeBinaryPredicate("==", f.Column(key), f.Column(capture))), rewritable);

        auto result = f.PullUp(MakeConjunction({f.Column(f.Call), f.Column(rewritable)}));

        auto& remaining = CastOperator<TOpFilter>(*result);
        UNIT_ASSERT(remaining.GetFilterExpression().GetRawInputIUs() == TUnorderedIUs{f.Call});
        AssertOnlyKey(CastOperator<TOpJoin>(*remaining.GetInput()), f.Outer, key);
        UNIT_ASSERT(f.Props.Subplans.Contains(f.Call));
        UNIT_ASSERT(!f.Props.Subplans.Contains(rewritable));
    }

    Y_UNIT_TEST(ExistsPullUpDeclinesWithoutEquality) {
        TPullUpFixture f;
        f.AddExists(f.Correlated(f.Compare(">")));
        f.AssertDeclined(f.Column(f.Call));
    }

    Y_UNIT_TEST(ExistsPullUpDeclinesCorrelationBelowLimit) {
        TPullUpFixture f;
        f.AddExists(MakeIntrusive<TOpLimit>(f.Correlated(f.Compare("==")), f.Pos, f.Constant(), EOpPhase::Undefined));
        f.AssertDeclined(f.Column(f.Call));
    }

    Y_UNIT_TEST(ExistsPullUpDeclinesCorrelationBelowAggregate) {
        TPullUpFixture f;
        TAggregationIUs functions;
        functions.Add(f.Id(), TOpAggregationTraits{f.Inner, "count"});
        f.AddExists(MakeIntrusive<TOpAggregate>(f.Correlated(f.Compare("==")), std::move(functions), TOrderedIUs<>{},
            EOpPhase::Undefined, false, f.Pos));
        f.AssertDeclined(f.Column(f.Call));
    }

    Y_UNIT_TEST(ExistsPullUpDeclinesVolatilePredicates) {
        TPullUpFixture f;
        f.AddExists(f.Correlated(MakeConjunction({f.Compare("=="),
            MakeBinaryPredicate(">", MakeUnaryCallable("Random", f.Column(f.Inner)), f.Constant())})));
        f.AssertDeclined(f.Column(f.Call));
    }

    Y_UNIT_TEST(ExistsPullUpDeclinesFiltersWithoutBlockHashJoin) {
        TPullUpFixture f;
        f.Config->SetUseBlockHashJoin(false);
        f.AddExists(f.Correlated(MakeConjunction({f.Compare("=="), f.Compare("!=")})));
        f.AssertDeclined(f.Column(f.Call));
    }

    Y_UNIT_TEST(ExistsPullUpDeclinesFiltersOnNonDataKeys) {
        TPullUpFixture f;
        TIntrusivePtr<IOperator> body = f.Correlated(MakeConjunction({f.Compare("=="), f.Compare("!=")}));
        f.AddExists(body);
        const auto* listType = f.ExprCtx.MakeType<TListExprType>(f.ExprCtx.MakeType<TDataExprType>(EDataSlot::Int32));
        TVector<const TItemExprType*> fields{f.ExprCtx.MakeType<TItemExprType>(f.ExprCtx.GetIndexAsString(f.Inner), listType)};
        body->Type = f.ExprCtx.MakeType<TListExprType>(f.ExprCtx.MakeType<TStructExprType>(fields));
        f.AssertDeclined(f.Column(f.Call));
    }

    Y_UNIT_TEST(ExistsPullUpDeclinesRepeatedCalls) {
        TPullUpFixture f;
        f.AddExists(f.Correlated(f.Compare("==")));
        f.AssertDeclined(MakeConjunction({f.Column(f.Call),
            MakeBinaryPredicate("==", f.Column(f.Call), MakeConstant("Bool", "true", f.Pos, &f.ExprCtx))}));
    }

    Y_UNIT_TEST(ExistsPullUpDeclinesUncorrelatedExists) {
        TPullUpFixture f;
        f.Props.Subplans.Add(f.Call, f.Input, ESubplanType::EXISTS);
        f.AssertDeclined(f.Column(f.Call));
    }

    Y_UNIT_TEST(InPullUpAddsTheLookupKey) {
        for (const bool negated : {false, true}) {
            TPullUpFixture f;
            f.AddIn(f.Correlated(f.Compare("==")));

            auto result = f.PullUp(negated ? MakeNegation(f.Column(f.Call)) : f.Column(f.Call));

            auto& join = CastOperator<TOpJoin>(*result);
            UNIT_ASSERT_VALUES_EQUAL(join.JoinKind, negated ? "LeftOnly" : "LeftSemi");
            UNIT_ASSERT(join.GetRightInput() == f.Input);
            UNIT_ASSERT_VALUES_EQUAL(join.JoinKeys.Items().size(), 2);
            UNIT_ASSERT(HasKey(join, f.Outer, f.Inner));
            UNIT_ASSERT(HasKey(join, f.Lookup, f.Result));
            UNIT_ASSERT(join.JoinFilters.empty());
            UNIT_ASSERT(!f.Props.Subplans.Contains(f.Call));
        }
    }

    Y_UNIT_TEST(InPullUpNeedsNoEqualityInTheSubplan) {
        TPullUpFixture f;
        f.AddIn(f.Correlated(f.Compare(">")));

        auto result = f.PullUp(f.Column(f.Call));

        auto& join = CastOperator<TOpJoin>(*result);
        AssertOnlyKey(join, f.Lookup, f.Result);
        UNIT_ASSERT_VALUES_EQUAL(join.JoinFilters.size(), 1);
        UNIT_ASSERT(join.JoinFilters[0].GetRawInputIUs() == (TUnorderedIUs{f.Inner, f.Outer}));
    }

    Y_UNIT_TEST(InPullUpAllowsNullableColumns) {
        TPullUpFixture f(/*nullable=*/true);
        f.AddIn(f.Correlated(f.Compare("==")));

        auto result = f.PullUp(f.Column(f.Call));

        auto& join = CastOperator<TOpJoin>(*result);
        UNIT_ASSERT_VALUES_EQUAL(join.JoinKind, "LeftSemi");
        UNIT_ASSERT(!HasEqualNullsKey(join.JoinKeys));
    }

    Y_UNIT_TEST(InPullUpDeclinesUncorrelatedSubplans) {
        TPullUpFixture f;
        f.Props.Subplans.Add(f.Call, f.Input, ESubplanType::IN_SUBPLAN, {f.Lookup}, f.Result);
        f.AssertDeclined(f.Column(f.Call));
    }

    Y_UNIT_TEST(InPullUpDeclinesResultReadingTheCaller) {
        TPullUpFixture f;
        const auto result = f.Id();
        f.AddIn(f.Copies(f.Correlated(f.Compare("==")), {{result, f.Capture}}), result);
        f.AssertDeclined(f.Column(f.Call));
    }

    Y_UNIT_TEST(NotInPullUpAllowsNullableCorrelationColumns) {
        TPullUpFixture f;
        f.SetType(*f.Left, {f.Outer});
        auto body = f.Correlated(f.Compare("=="));
        f.AddIn(body);
        f.SetType(*body, {f.Inner, f.Capture});

        auto result = f.PullUp(MakeNegation(f.Column(f.Call)));

        UNIT_ASSERT_VALUES_EQUAL(CastOperator<TOpJoin>(*result).JoinKind, "LeftOnly");
    }

    Y_UNIT_TEST(NotInPullUpDeclinesNullableLookup) {
        TPullUpFixture f;
        f.SetType(*f.Left, {f.Lookup});
        f.AddIn(f.Correlated(f.Compare("==")));
        f.AssertDeclined(MakeNegation(f.Column(f.Call)));
    }

    Y_UNIT_TEST(NotInPullUpDeclinesNullableResult) {
        TPullUpFixture f;
        auto body = f.Correlated(f.Compare("=="));
        f.AddIn(body);
        f.SetType(*body, {f.Result});
        f.AssertDeclined(MakeNegation(f.Column(f.Call)));
    }

    Y_UNIT_TEST(ExistsPullUpLeavesTheSubplanIntactForTheDependentJoin) {
        TPullUpFixture f;
        auto correlated = f.Correlated(f.Compare("=="));
        const auto captured = correlated->GetInput();
        // The map reads the capture, so the rule declines only after reaching the filter below it.
        f.AddExists(f.Copies(correlated, {{f.Id(), f.Capture}}));

        f.AssertDeclined(f.Column(f.Call));

        UNIT_ASSERT(correlated->GetInput() == captured);
        UNIT_ASSERT(correlated->GetFilterExpression().GetRawInputIUs() == (TUnorderedIUs{f.Inner, f.Capture}));

        auto result = TInlineSimpleInExistsSubplanRule().SimpleMatchAndApply(MakeIntrusive<TOpFilter>(f.Left, f.Pos, f.Column(f.Call)), f.RboCtx, f.Props);

        size_t dependentJoins = 0;
        for (const auto& item : IterateSubtree(result.get())) {
            dependentJoins += item.Current->Kind == EOperator::DependentJoin;
        }
        UNIT_ASSERT_VALUES_EQUAL(dependentJoins, 1);
        UNIT_ASSERT(!f.Props.Subplans.Contains(f.Call));
        NTests::AssertIdInvariants(*result, f.Props);
    }

    Y_UNIT_TEST(SimpleInLeavesRepeatedCallsForTheGenericPath) {
        for (const bool repeated : {false, true}) {
            NTests::TIdTestContext f;
            const auto lookup = f.Id(), value = f.Id(), call = f.Id();
            auto left = f.Read({lookup});
            auto right = f.Read({value});
            f.SetType(*left);
            f.SetType(*right);
            f.Props.Subplans.Add(call, std::move(right), ESubplanType::IN_SUBPLAN, {lookup}, value);
            auto predicate = f.Column(call);
            if (repeated) {
                predicate = MakeBinaryPredicate("And", predicate, MakeBinaryPredicate("==", predicate,
                    MakeConstant("Bool", "true", f.Pos, &f.ExprCtx)));
            }
            auto filter = MakeIntrusive<TOpFilter>(std::move(left), f.Pos, predicate);
            const auto* original = filter.get();
            TInlineSimpleInExistsSubplanRule simple;
            auto result = simple.SimpleMatchAndApply(std::move(filter), f.RboCtx, f.Props);
            if (repeated) {
                UNIT_ASSERT(result.get() == original);
                UNIT_ASSERT(f.Props.Subplans.Contains(call));
                TInlineGenericInExistsSubplanRule generic;
                result = generic.SimpleMatchAndApply(std::move(result), f.RboCtx, f.Props);
                UNIT_ASSERT(result->Kind == EOperator::Filter);
                UNIT_ASSERT(result->GetOutputIUs().Contains(call));
                UNIT_ASSERT(CastOperator<TOpFilter>(*result).GetFilterExpression().GetRawInputIUs().Contains(call));
            } else {
                UNIT_ASSERT_VALUES_EQUAL(CastOperator<TOpJoin>(*result).JoinKind, "LeftSemi");
                UNIT_ASSERT(result->GetOutputIUs() == TUnorderedIUs{lookup});
            }
            UNIT_ASSERT(!f.Props.Subplans.Contains(call));
            NTests::AssertIdInvariants(*result, f.Props);
        }
    }

    Y_UNIT_TEST(NullableNotInUsesDisjointMatchAndNullSummaryBranches) {
        for (const bool correlated : {false, true}) {
            NTests::TIdTestContext f;
            // Uncorrelated NOT IN uses the null summary even with mark joins enabled.
            f.Config->SetEnableBlockHashJoinMark(!correlated);
            const auto lookup = f.Id(), value = f.Id(), call = f.Id();
            auto left = f.Read({lookup});
            f.SetType(*left, {lookup});
            TIntrusivePtr<IOperator> right = f.Read({value});
            if (correlated) {
                TDependencyIUs captures;
                captures.Add(f.Id(), TCapturedIU{lookup, left->GetIUType(lookup, f.ExprCtx)});
                right = MakeIntrusive<TOpAddDependencies>(std::move(right), f.Pos, std::move(captures));
            }
            f.SetType(*right, {value});
            f.Props.Subplans.Add(call, std::move(right), ESubplanType::IN_SUBPLAN, {lookup}, value);
            f.Props.Subplans.RefreshDependencies(call);
            auto predicate = MakeNegation(f.Column(call));
            auto filter = MakeIntrusive<TOpFilter>(std::move(left), f.Pos, predicate);
            const auto* original = filter.get();
            TInlineSimpleInExistsSubplanRule simple;
            auto result = simple.SimpleMatchAndApply(std::move(filter), f.RboCtx, f.Props);
            UNIT_ASSERT(result.get() == original);
            UNIT_ASSERT(f.Props.Subplans.Contains(call));
            TInlineGenericInExistsSubplanRule generic;
            result = generic.SimpleMatchAndApply(std::move(result), f.RboCtx, f.Props);
            UNIT_ASSERT(!f.Props.Subplans.Contains(call));
            auto& output = CastOperator<TOpMap>((*CastOperator<TOpFilter>(*result).GetInput()));
            UNIT_ASSERT(output.GetMapElements().Keys() == TUnorderedIUs{call});
            UNIT_ASSERT(output.GetOutputIUs().Contains(lookup));
            THashSet<const TReplicate*> hubs;
            for (const auto& item : IterateSubtree(result.get())) {
                if (item.Current->Kind == EOperator::Replicate) {
                    hubs.insert(&CastOperator<TOpReplicate>(*item.Current).GetReplicate());
                }
            }
            UNIT_ASSERT_VALUES_EQUAL(hubs.size(), 2);
            NTests::AssertIdInvariants(*result, f.Props);
        }
    }

    Y_UNIT_TEST(CorrelatedNullableNotInUsesMarkJoin) {
        NTests::TIdTestContext f;
        f.Config->SetEnableBlockHashJoinMark(true);
        const auto lookup = f.Id(), value = f.Id(), call = f.Id();
        auto left = f.Read({lookup});
        f.SetType(*left, {lookup});
        TDependencyIUs captures;
        captures.Add(f.Id(), TCapturedIU{lookup, left->GetIUType(lookup, f.ExprCtx)});
        auto right = MakeIntrusive<TOpAddDependencies>(f.Read({value}), f.Pos, std::move(captures));
        f.SetType(*right, {value});
        f.Props.Subplans.Add(call, std::move(right), ESubplanType::IN_SUBPLAN, {lookup}, value);
        f.Props.Subplans.RefreshDependencies(call);
        auto filter = MakeIntrusive<TOpFilter>(std::move(left), f.Pos, MakeNegation(f.Column(call)));

        TInlineGenericInExistsSubplanRule generic;
        auto result = generic.SimpleMatchAndApply(std::move(filter), f.RboCtx, f.Props);
        UNIT_ASSERT(!f.Props.Subplans.Contains(call));

        // The call reads the mark as it is: NULL stays NULL under NOT.
        auto& output = CastOperator<TOpMap>(*CastOperator<TOpFilter>(*result).GetInput());
        UNIT_ASSERT(output.GetMapElements().Keys() == TUnorderedIUs{call});
        auto& join = CastOperator<TOpJoin>(*output.GetInput());
        UNIT_ASSERT_VALUES_EQUAL(join.JoinKind, "LeftMark");
        UNIT_ASSERT(join.IsMarkJoin());
        const auto mark = *join.MarkOutput;
        UNIT_ASSERT(output.FindOutputElement(call)->GetExpression().GetInputIUs() == TUnorderedIUs{mark});
        UNIT_ASSERT(join.GetOutputIUs().Contains(mark));
        UNIT_ASSERT(join.GetOutputIUs().Contains(lookup));

        // The lookup and the result are the mark key. The domain contributes the null-safe group key.
        UNIT_ASSERT_VALUES_EQUAL(join.MarkKeys.Items().size(), 1);
        UNIT_ASSERT(join.MarkKeys.Contains(lookup, value));
        UNIT_ASSERT_VALUES_EQUAL(join.JoinKeys.Items().size(), 1);
        UNIT_ASSERT(join.GetRightInput()->Kind == EOperator::DependentJoin);

        // The caller and its domain share one Replicate hub.
        THashSet<const TReplicate*> hubs;
        for (const auto& item : IterateSubtree(result.get())) {
            if (item.Current->Kind == EOperator::Replicate) {
                hubs.insert(&CastOperator<TOpReplicate>(*item.Current).GetReplicate());
            }
        }
        UNIT_ASSERT_VALUES_EQUAL(hubs.size(), 1);
        NTests::AssertIdInvariants(*result, f.Props);
    }

    Y_UNIT_TEST(MarkJoinStatisticsPreserveLeftInput) {
        NTests::TIdTestContext f;
        const auto lookup = f.Id(), value = f.Id(), mark = f.Id();
        auto left = f.Read({lookup});
        left->Props.Metadata.emplace();
        left->Props.Metadata->ColumnsCount = 1;
        left->Props.Metadata->KeyColumns.Append(lookup);
        left->Props.Statistics = TRBOStatistics{.ERows = 128, .EBytes = 1024, .Selectivity = 0.25};
        left->Props.Cost = 10;

        auto right = f.Read({value});
        right->Props.Metadata.emplace();
        right->Props.Metadata->ColumnsCount = 1;
        right->Props.Cost = 20;

        TJoinIUs groupKeys;
        groupKeys.Add(TJoinKey{lookup, value, true});
        auto join = MakeIntrusive<TOpJoin>(left, right, f.Pos, std::move(groupKeys), TJoinIUs{}, mark);
        join->Props.JoinAlgo = EJoinAlgoType::GraceJoin;
        auto& cbo = f.RboCtx.CBOCtx;
        cbo.CONSTS_GRACEJOIN_OUTPUT_MULT = 1;

        join->ComputeMetadata(f.RboCtx, f.Props);
        UNIT_ASSERT(join->Props.Metadata->Type == EStatisticsType::FilteredFactTable);
        UNIT_ASSERT_VALUES_EQUAL(join->Props.Metadata->ColumnsCount, 2);
        UNIT_ASSERT(join->Props.Metadata->KeyColumns == TOrderedIUs<>{lookup});

        const auto leftStats = BuildOptimizerStatistics(*left, f.Props.ColumnLineage, true, f.TypeCtx);
        for (const double rightRows : {0.0, 256.0}) {
            right->Props.Statistics = TRBOStatistics{.ERows = rightRows, .EBytes = rightRows * 8};
            join->ComputeStatistics(f.RboCtx, f.Props);
            UNIT_ASSERT_VALUES_EQUAL(join->Props.Statistics->ERows, 128);
            UNIT_ASSERT_VALUES_EQUAL(join->Props.Statistics->EBytes, 1152);
            UNIT_ASSERT_VALUES_EQUAL(join->Props.Statistics->Selectivity, 0.25);

            const auto rightStats = BuildOptimizerStatistics(*right, f.Props.ColumnLineage, true, f.TypeCtx);
            const auto expectedCost = cbo.ComputeJoinCost(leftStats, rightStats, 128, 1152, EJoinAlgoType::GraceJoin)
                + leftStats.Cost + cbo.CONSTS_RIGHT_SIDE_COST_MULT * rightStats.Cost;
            UNIT_ASSERT_VALUES_EQUAL(*join->Props.Cost, expectedCost);
        }
    }

    Y_UNIT_TEST_TWIN(GenericInExistsInlinesIntoMap, MarkJoin) {
        for (const bool exists : {false, true}) {
            for (const bool correlated : {false, true}) {
                for (const bool nullable : {false, true}) {
                    NTests::TIdTestContext f;
                    f.Config->SetEnableBlockHashJoinMark(MarkJoin);
                    const auto lookup = f.Id(), value = f.Id(), call = f.Id(), output = f.Id();
                    auto left = f.Read({lookup});
                    f.SetType(*left, nullable ? TUnorderedIUs{lookup} : TUnorderedIUs{});
                    TIntrusivePtr<IOperator> right = f.Read({value});
                    if (correlated) {
                        TDependencyIUs captures;
                        captures.Add(f.Id(), TCapturedIU{lookup, left->GetIUType(lookup, f.ExprCtx)});
                        right = MakeIntrusive<TOpAddDependencies>(std::move(right), f.Pos, std::move(captures));
                    }
                    f.SetType(*right, nullable ? TUnorderedIUs{value} : TUnorderedIUs{});
                    if (exists) {
                        f.Props.Subplans.Add(call, std::move(right), ESubplanType::EXISTS);
                    } else {
                        // A nullable lookup makes the query type the IN result Bool?.
                        f.Props.Subplans.Add(call, std::move(right), ESubplanType::IN_SUBPLAN, {lookup}, value, nullable);
                    }
                    f.Props.Subplans.RefreshDependencies(call);

                    // The projection returns the subplan result as a column.
                    TMapIUs elements;
                    elements.Add(output, f.Column(call));
                    TIntrusivePtr<IOperator> map = MakeIntrusive<TOpMap>(std::move(left), f.Pos, std::move(elements));
                    const auto* original = map.get();

                    TInlineGenericInExistsSubplanRule generic;
                    UNIT_ASSERT(generic.QuickMatch(map, f.Props));
                    auto result = generic.SimpleMatchAndApply(map, f.RboCtx, f.Props);

                    UNIT_ASSERT(result.get() != original);
                    UNIT_ASSERT(result->Kind == EOperator::Map);
                    const auto& newMap = CastOperator<TOpMap>(*result);
                    UNIT_ASSERT(newMap.GetMapElements().Keys() == TUnorderedIUs{output});
                    UNIT_ASSERT(newMap.GetInput()->GetOutputIUs().Contains(call));
                    UNIT_ASSERT(!f.Props.Subplans.Contains(call));

                    size_t dependentJoins = 0;
                    for (const auto& item : IterateSubtree(result.get())) {
                        dependentJoins += item.Current->Kind == EOperator::DependentJoin;
                    }
                    UNIT_ASSERT_VALUES_EQUAL(dependentJoins, correlated ? 1 : 0);

                    // Only a Bool? IN result can be NULL.
                    const TMapElement* definition = nullptr;
                    for (const auto& item : IterateSubtree(result.get())) {
                        if (item.Current != result.get() && item.Current->Kind == EOperator::Map) {
                            if (const auto* element = CastOperator<TOpMap>(*item.Current).FindOutputElement(call)) {
                                definition = element;
                            }
                        }
                    }
                    UNIT_ASSERT(definition);
                    // The emulation spells the NULL out. With the mark join the call reads the mark as it is.
                    const bool expectMarkJoin = MarkJoin && correlated;
                    const bool canBeNull = expectMarkJoin
                        ? definition->IsColumnAccess()
                        : !!FindNode(definition->GetExpression().GetExpressionBody(),
                            [](const TExprNode::TPtr& node) { return node->IsCallable("Nothing"); });
                    UNIT_ASSERT_VALUES_EQUAL(canBeNull, !exists && nullable);

                    size_t markJoins = 0;
                    for (const auto& item : IterateSubtree(result.get())) {
                        markJoins += item.Current->Kind == EOperator::Join && CastOperator<TOpJoin>(*item.Current).IsMarkJoin();
                    }
                    UNIT_ASSERT_VALUES_EQUAL(markJoins, expectMarkJoin ? 1 : 0);
                    NTests::AssertIdInvariants(*result, f.Props);
                }
            }
        }
    }
}

} // namespace NKikimr::NKqp
