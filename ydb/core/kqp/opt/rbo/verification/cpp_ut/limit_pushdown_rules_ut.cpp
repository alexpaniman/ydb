#include <ydb/core/kqp/common/simple/user_request_context.h>
#include <ydb/core/kqp/opt/kqp_opt_impl.h>
#include <ydb/core/kqp/opt/rbo/kqp_operator.h>
#include <ydb/core/kqp/opt/rbo/kqp_rbo_rules.h>
#include <ydb/core/kqp/provider/yql_kikimr_provider.h>
#include <ydb/core/kqp/provider/yql_kikimr_settings.h>

#include <library/cpp/random_provider/random_provider.h>
#include <library/cpp/testing/unittest/registar.h>
#include <library/cpp/time_provider/time_provider.h>

#include <yql/essentials/core/yql_graph_transformer.h>
#include <yql/essentials/core/yql_type_annotation.h>
#include <yql/essentials/minikql/invoke_builtins/mkql_builtins.h>
#include <yql/essentials/minikql/mkql_function_registry.h>

#include <algorithm>

namespace {

using namespace NKikimr;
using namespace NKikimr::NKqp;
using namespace NYql;

struct TRuleTestContext {
    TRuleTestContext()
        : FuncRegistry(NKikimr::NMiniKQL::CreateFunctionRegistry(
              NKikimr::NMiniKQL::CreateBuiltinRegistry()))
        , Config(MakeIntrusive<TKikimrConfiguration>())
        , QueryCtx(MakeIntrusive<TKikimrQueryContext>(
              FuncRegistry.Get(), CreateDefaultTimeProvider(), CreateDefaultRandomProvider()))
        , Tables(MakeIntrusive<TKikimrTablesData>())
        , UserRequestContext(MakeIntrusive<TUserRequestContext>())
        , KqpCtx("ut", Config, QueryCtx, Tables, UserRequestContext)
        , RboCtx(KqpCtx, ExprCtx, TypeCtx, TypeAnnTransformer, *FuncRegistry)
    {
    }

    TExprContext ExprCtx;
    TTypeAnnotationContext TypeCtx;
    TNullTransformer TypeAnnTransformer;
    TIntrusivePtr<NKikimr::NMiniKQL::IFunctionRegistry> FuncRegistry;
    TIntrusivePtr<TKikimrConfiguration> Config;
    TIntrusivePtr<TKikimrQueryContext> QueryCtx;
    TIntrusivePtr<TKikimrTablesData> Tables;
    TIntrusivePtr<TUserRequestContext> UserRequestContext;
    NOpt::TKqpOptimizeContext KqpCtx;
    TRBOContext RboCtx;
    TPlanProps PlanProps;

    TInfoUnitId Column(const TString& name) {
        return PlanProps.InfoUnitRegistry.Add(TInfoUnit(name));
    }

    TIntrusivePtr<TOpRead> Read(TUnorderedIUs columns, NYql::EStorageType storage = NYql::EStorageType::ColumnStorage) {
        return MakeIntrusive<TOpRead>("", std::move(columns), storage, nullptr, nullptr, nullptr,
            std::nullopt, std::nullopt, ESortDir::None, TPhysicalOpProps{}, Pos);
    }

    TExpression Reference(TInfoUnitId id) {
        return MakeColumnAccess(id, Pos, &ExprCtx, &PlanProps);
    }

    TIntrusivePtr<TOpLimit> Limit(TIntrusivePtr<IOperator> input, EOpPhase phase = EOpPhase::Undefined) {
        return MakeIntrusive<TOpLimit>(input, Pos, MakeConstant("Uint64", "1", Pos, &ExprCtx), phase);
    }

    TIntrusivePtr<TOpSort> Sort(TIntrusivePtr<IOperator> input, TInfoUnitId key) {
        return MakeIntrusive<TOpSort>(input, Pos, TSortIUs{{key, {true, true}}});
    }

    const TPositionHandle Pos;
};

struct TProjectionCase: TRuleTestContext {
    const TInfoUnitId Id = Column("id");
    const TInfoUnitId Payload = Column("payload");
    const TInfoUnitId Projected = Column("projected");
    const TIntrusivePtr<TOpRead> Source = Read({Id, Payload});

    TExpression Increment(TInfoUnitId column) {
        return MakeBinaryPredicate("+", Reference(column), MakeConstant("Int64", "1", Pos, &ExprCtx));
    }

    TIntrusivePtr<TOpMap> Map(TExpression value) {
        return MakeIntrusive<TOpMap>(Source, Pos, TMapIUs{{Projected, TMapElement(value)}});
    }

    TIntrusivePtr<TOpWindow> Window() {
        return MakeIntrusive<TOpWindow>(Source, Pos,
            TWindowIUs{{Projected, {"sum", EWindowFuncKind::Aggregate, TOrderedIUs<>{Payload}}}},
            TOrderedIUs<>{}, TSortIUs{{Id, {true, true}}}, TOpWindowFrame{});
    }

    // The limit rule fuses a prefix with the sort. It must leave the
    // operator producing the sort's input and the actual key intact.
    void CheckTopSort(const TIntrusivePtr<IOperator>& input, TInfoUnitId key) {
        auto sort = Sort(input, key);
        auto limit = Limit(sort);
        TOpRoot root(limit, Pos, {{Projected, "result"}});
        root.ComputeParents();
        TPushLimitIntoSortRule rule;
        const auto result = rule.SimpleMatchAndApply(limit, RboCtx, PlanProps);
        UNIT_ASSERT_VALUES_EQUAL(result.Get(), sort.Get());
        UNIT_ASSERT(sort->LimitCond);
        UNIT_ASSERT_VALUES_EQUAL(sort->GetInput().Get(), input.Get());
        const auto& order = sort->GetSortElements().Items();
        UNIT_ASSERT_VALUES_EQUAL(order.size(), 1);
        UNIT_ASSERT_VALUES_EQUAL(order.front().first, key);
        UNIT_ASSERT(order.front().second.Ascending);
        UNIT_ASSERT(order.front().second.NullsFirst);
    }
};

Y_UNIT_TEST_SUITE(KqpRboLimitPushdownRules) {
    Y_UNIT_TEST(FusesTopSortOverPureProjection) {
        TProjectionCase f;
        const auto map = f.Map(f.Increment(f.Payload));
        f.CheckTopSort(map, f.Id);
        UNIT_ASSERT(map->GetMapElements().Find(f.Projected));
    }

    Y_UNIT_TEST(FusesTopSortUsingTheProjectedKey) {
        TProjectionCase f;
        const auto map = f.Map(f.Reference(f.Id));
        f.CheckTopSort(map, f.Projected);
        UNIT_ASSERT_VALUES_EQUAL(map->GetMapElements().At(f.Projected).GetColumnAccess(), f.Id);
    }

    Y_UNIT_TEST(KeepsComputedSortKeyBelowTopSort) {
        TProjectionCase f;
        f.CheckTopSort(f.Map(f.Increment(f.Id)), f.Projected);
    }

    Y_UNIT_TEST(KeepsSharedProjectionBelowTopSort) {
        TProjectionCase f;
        auto map = f.Map(f.Increment(f.Id));
        auto hub = TReplicate::Create(map, f.Pos, f.PlanProps.InfoUnitRegistry);
        auto first = hub->AddOutput();
        auto second = hub->AddOutput();
        auto sort = f.Sort(first, f.Id);
        auto limit = f.Limit(sort);
        auto both = MakeIntrusive<TOpJoin>(limit, second, f.Pos, "Cross", TJoinIUs{});
        TOpRoot root(both, f.Pos, {{f.Projected, "result"}});
        root.ComputeParents();
        TPushLimitIntoSortRule rule;
        const auto result = rule.SimpleMatchAndApply(limit, f.RboCtx, f.PlanProps);
        UNIT_ASSERT_VALUES_EQUAL(result.Get(), sort.Get());
        UNIT_ASSERT(sort->LimitCond);
        UNIT_ASSERT_VALUES_EQUAL(sort->GetInput().Get(), first.Get());
        UNIT_ASSERT_VALUES_EQUAL(second->GetInput().Get(), map.Get());
        UNIT_ASSERT_VALUES_EQUAL(hub->GetOutputs().size(), 2);
    }

    Y_UNIT_TEST(KeepsSideEffectingProjectionBelowTopSort) {
        TProjectionCase f;
        auto value = f.Reference(f.Id);
        value.GetExpressionBody()->SetSideEffects(ESideEffects::General);
        f.CheckTopSort(f.Map(value), f.Id);
    }

    Y_UNIT_TEST(KeepsWindowBelowTopSort) {
        TProjectionCase f;
        f.CheckTopSort(f.Window(), f.Id);
    }

    Y_UNIT_TEST(KeepsNestedPositionAwareProjectionBelowTopSort) {
        TProjectionCase f;
        auto value = f.Increment(f.Id);
        UNIT_ASSERT(!value.GetExpressionBody()->IsPosAware());
        value.GetExpressionBody()->Child(0)->SetPosAware();
        f.CheckTopSort(f.Map(value), f.Id);
    }

    Y_UNIT_TEST(DoesNotPushIntermediateLimitIntoSharedRead) {
        TProjectionCase f;
        auto hub = TReplicate::Create(f.Source, f.Pos, f.PlanProps.InfoUnitRegistry);
        auto first = hub->AddOutput();
        auto second = hub->AddOutput();
        auto limit = f.Limit(first, EOpPhase::Intermediate);
        auto both = MakeIntrusive<TOpJoin>(limit, second, f.Pos, "Cross", TJoinIUs{});
        TOpRoot root(both, f.Pos, {{f.Id, "result"}});
        root.ComputeParents();

        TPropagateLimitThroughStageRule rule;
        const auto result = rule.SimpleMatchAndApply(limit, f.RboCtx, f.PlanProps);
        UNIT_ASSERT_VALUES_EQUAL(result.Get(), limit.Get());
        UNIT_ASSERT_VALUES_EQUAL(hub->GetOutputs().size(), 2);
        UNIT_ASSERT(!f.Source->Limit);
    }

    Y_UNIT_TEST(DoesNotPushIntermediateLimitThroughWindow) {
        TProjectionCase f;
        auto window = f.Window();
        auto limit = f.Limit(window, EOpPhase::Intermediate);
        TOpRoot root(limit, f.Pos, {{f.Projected, "result"}});
        root.ComputeParents();

        TPropagateLimitThroughStageRule rule;
        const auto result = rule.SimpleMatchAndApply(limit, f.RboCtx, f.PlanProps);
        UNIT_ASSERT_VALUES_EQUAL(result.Get(), limit.Get());
        UNIT_ASSERT_VALUES_EQUAL(limit->GetInput().Get(), window.Get());
        UNIT_ASSERT_VALUES_EQUAL(window->GetInput().Get(), f.Source.Get());
    }

    Y_UNIT_TEST(DoesNotPushLimitIntoSharedSort) {
        TProjectionCase f;
        auto sort = f.Sort(f.Source, f.Id);
        auto hub = TReplicate::Create(sort, f.Pos, f.PlanProps.InfoUnitRegistry);
        auto limit = f.Limit(hub->AddOutput());
        auto other = hub->AddOutput();
        auto both = MakeIntrusive<TOpJoin>(limit, other, f.Pos, "Cross", TJoinIUs{});
        TOpRoot root(both, f.Pos, {{f.Id, "result"}});
        root.ComputeParents();
        UNIT_ASSERT_VALUES_EQUAL(hub->GetOutputs().size(), 2);
        TPushLimitIntoSortRule rule;
        const auto result = rule.SimpleMatchAndApply(limit, f.RboCtx, f.PlanProps);
        UNIT_ASSERT_VALUES_EQUAL(result.Get(), limit.Get());
        UNIT_ASSERT_VALUES_EQUAL(other->GetInput().Get(), sort.Get());
        UNIT_ASSERT(!sort->LimitCond);
    }
}

Y_UNIT_TEST_SUITE(KqpRboWindowMapRules) {
    Y_UNIT_TEST(DoesNotPushFilterUnderWindow) {
        TProjectionCase f;
        auto window = f.Window();
        auto filter = MakeIntrusive<TOpFilter>(window, f.Pos,
            MakeBinaryPredicate("==", f.Reference(f.Id), f.Reference(f.Payload)));
        TOpRoot root(filter, f.Pos, {{f.Projected, "result"}});
        root.ComputeParents();
        TPushFilterUnderMapRule rule;
        const auto result = rule.SimpleMatchAndApply(filter, f.RboCtx, f.PlanProps);
        UNIT_ASSERT_VALUES_EQUAL(result.Get(), filter.Get());
        UNIT_ASSERT_VALUES_EQUAL(filter->GetInput().Get(), window.Get());
    }
}

Y_UNIT_TEST_SUITE(KqpRboOrderSensitiveJoinRules) {
    Y_UNIT_TEST(KeepsMarkedJoinOutsideCboWhileOptimizingBothSides) {
        TRuleTestContext ctx;
        const auto pos = TPositionHandle();
        TBuildInitialCBOTreeRule buildCboTree;

        auto markedJoin = MakeIntrusive<TOpJoin>(
            ctx.Read({ctx.Column("k")}, NYql::EStorageType::RowStorage),
            ctx.Read({ctx.Column("k")}, NYql::EStorageType::RowStorage),
            pos,
            "Cross",
            TJoinIUs{});
        markedJoin->PreserveInputOrder = true;

        const auto markedResult =
            buildCboTree.SimpleMatchAndApply(markedJoin, ctx.RboCtx, ctx.PlanProps);
        UNIT_ASSERT_VALUES_EQUAL(markedResult.Get(), markedJoin.Get());

        auto makeCboSide = [&]() {
            auto join = MakeIntrusive<TOpJoin>(
                ctx.Read({ctx.Column("k")}, NYql::EStorageType::RowStorage),
                ctx.Read({ctx.Column("k")}, NYql::EStorageType::RowStorage),
                pos,
                "Cross",
                TJoinIUs{});
            auto result =
                buildCboTree.SimpleMatchAndApply(join, ctx.RboCtx, ctx.PlanProps);
            UNIT_ASSERT_VALUES_UNEQUAL(result.Get(), join.Get());
            UNIT_ASSERT(result->Kind == EOperator::CBOTree);
            return result;
        };

        auto leftCboTree = makeCboSide();
        auto rightCboTree = makeCboSide();
        auto markedJoinWithCboSides = MakeIntrusive<TOpJoin>(
            leftCboTree,
            rightCboTree,
            pos,
            "Cross",
            TJoinIUs{});
        markedJoinWithCboSides->PreserveInputOrder = true;

        TExpandCBOTreeRule expandCboTree;
        const auto expandedResult = expandCboTree.SimpleMatchAndApply(
            markedJoinWithCboSides,
            ctx.RboCtx,
            ctx.PlanProps);

        UNIT_ASSERT_VALUES_EQUAL(
            expandedResult.Get(),
            markedJoinWithCboSides.Get());
        UNIT_ASSERT_VALUES_EQUAL(
            markedJoinWithCboSides->GetLeftInput().Get(),
            leftCboTree.Get());
        UNIT_ASSERT_VALUES_EQUAL(
            markedJoinWithCboSides->GetRightInput().Get(),
            rightCboTree.Get());
    }

    Y_UNIT_TEST(DoesNotConvertMarkedCrossJoinThroughFilterPushdown) {
        TRuleTestContext ctx;
        const auto pos = TPositionHandle();
        const auto leftColumn = ctx.Column("left");
        const auto rightColumn = ctx.Column("right");

        auto markedJoin = MakeIntrusive<TOpJoin>(
            ctx.Read({leftColumn}, NYql::EStorageType::RowStorage),
            ctx.Read({rightColumn}, NYql::EStorageType::RowStorage),
            pos,
            "Cross",
            TJoinIUs{});
        markedJoin->PreserveInputOrder = true;
        auto equality = MakeBinaryPredicate(
            "==",
            MakeColumnAccess(leftColumn, pos, &ctx.ExprCtx, &ctx.PlanProps),
            MakeColumnAccess(rightColumn, pos, &ctx.ExprCtx, &ctx.PlanProps));
        auto filter = MakeIntrusive<TOpFilter>(
            markedJoin,
            pos,
            equality);
        TOpRoot root(filter, pos, {{leftColumn, "left"}, {rightColumn, "right"}});
        root.ComputeParents();
        UNIT_ASSERT(markedJoin->Parents.size() == 1);

        TPushFilterIntoJoinRule pushFilter;
        const auto result =
            pushFilter.SimpleMatchAndApply(filter, ctx.RboCtx, ctx.PlanProps);

        UNIT_ASSERT_VALUES_EQUAL(result.Get(), filter.Get());
        UNIT_ASSERT_VALUES_EQUAL(markedJoin->JoinKind, "Cross");
        UNIT_ASSERT(markedJoin->JoinKeys.Items().empty());
    }

    Y_UNIT_TEST(PushesOnlyTheVisibleFieldsToTheLeftOfASemiJoin) {
        TRuleTestContext ctx;
        const auto pos = TPositionHandle();
        const auto factKey = ctx.Column("store_sales.ss_item_sk");
        const auto itemId = ctx.Column("i_item_id");
        const auto itemKey = ctx.Column("item.i_item_sk");
        // These bindings have identical labels and independent identities.
        const auto innerId = ctx.Column("i_item_id");
        const auto innerKey = ctx.Column("item.i_item_sk");
        auto input = MakeIntrusive<TOpJoin>(
            ctx.Read({factKey}), ctx.Read({itemId, itemKey}), pos, "Cross", TJoinIUs{});
        auto inner = ctx.Read({innerId, innerKey});
        auto semiJoin = MakeIntrusive<TOpJoin>(
            input, inner, pos, "LeftSemi", TJoinIUs{{itemId, innerId}});
        auto equality = MakeBinaryPredicate("==", ctx.Reference(factKey), ctx.Reference(itemKey));
        auto filter = MakeIntrusive<TOpFilter>(semiJoin, pos, equality);
        TOpRoot root(filter, pos, {{factKey, "fact"}, {itemId, "id"}, {itemKey, "key"}});
        root.ComputeParents();
        UNIT_ASSERT_VALUES_EQUAL(semiJoin->Parents.size(), 1);

        TPushFilterIntoJoinRule pushFilter;
        const auto result = pushFilter.SimpleMatchAndApply(filter, ctx.RboCtx, ctx.PlanProps);
        UNIT_ASSERT_VALUES_EQUAL(result.Get(), semiJoin.Get());
        UNIT_ASSERT_VALUES_EQUAL(semiJoin->JoinKind, "LeftSemi");
        const auto& keys = semiJoin->JoinKeys.Items();
        UNIT_ASSERT_VALUES_EQUAL(keys.size(), 1);
        UNIT_ASSERT_VALUES_EQUAL(keys.front().first, itemId);
        UNIT_ASSERT_VALUES_EQUAL(keys.front().second, innerId);
        UNIT_ASSERT_VALUES_EQUAL(semiJoin->GetRightInput().Get(), inner.Get());
        UNIT_ASSERT(semiJoin->GetLeftInput()->Kind == EOperator::Filter);
        auto pushed = CastOperator<TOpFilter>(semiJoin->GetLeftInput());
        UNIT_ASSERT_VALUES_EQUAL(pushed->GetInput().Get(), input.Get());
        const auto& columns = pushed->GetFilterExpression().GetInputIUs(true, true);
        UNIT_ASSERT_VALUES_EQUAL(columns.Size(), 2);
        UNIT_ASSERT(columns.Contains(factKey));
        UNIT_ASSERT(columns.Contains(itemKey));
    }
}

} // namespace
