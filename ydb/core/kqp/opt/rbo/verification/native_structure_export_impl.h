// Private implementation included by semantic_snapshot.cpp after ExportCatalog.
// This is descriptive capture, separate from the semantic snapshot producer.
// New expression callables need no additions here: reviewed Python adapters can
// interpret the complete typed AST. Unhandled relational families stay explicit.

class TNativeStructureExporter {
public:
    TNativeStructureExporter(TOpRoot& root, const TRBOContext& context, const TSemanticSnapshotCatalogV1* catalog)
        : Root(root)
        , Context(context.KqpCtx)
        , Catalog(catalog)
        , LanguageVersion(context.TypeCtx.LangVer)
    {
    }

    TString Export() {
        auto result = JsonMap();
        result["format"] = "ydb-rbo-native-structure";
        result["version"] = 1;
        result["observation"] = "diagnostic_only";
        result["root"] = OperatorId(&Root);
        result["catalog"] = NJson::TJsonValue(NJson::JSON_NULL);
        result["catalog_complete"] = false;
        if (Catalog) {
            try {
                CheckCatalogBudget(*Catalog);
                result["catalog"] = ExportCatalog(*Catalog, true);
                result["catalog_complete"] = true;
            } catch (const std::exception& error) {
                result["catalog_error"] = error.what();
            }
        }
        if (Root.PlanProps.UnorderedResult) {
            result["unordered_result"] = true;
        }
        result["language_version"] = LanguageVersion;
        result["pg_syntax"] = Root.PlanProps.PgSyntax;
        result["with_effects"] = Root.PlanProps.WithEffects;
        result["with_returning"] = Root.PlanProps.WithReturning;
        const auto& graph = Root.PlanProps.StageGraph;
        bool stageGraphPresent = !graph.Stages().empty();
        result["stage_graph"] = StageGraph();
        auto subplans = JsonArray();
        for (const auto& [binding, entry] : Root.PlanProps.Subplans) {
            Charge();
            auto item = JsonMap();
            item["binding"] = ToString(binding);
            item["root"] = OperatorId(entry.Plan.Get());
            item["kind"] = static_cast<ui32>(entry.Type);
            if (entry.Type == ESubplanType::IN_SUBPLAN) {
                item["optional_result"] = entry.OptionalResult;
            }
            item["tuple"] = Ids(entry.Tuple.Items());
            item["dependencies"] = Ids(entry.DependentIUs);
            item["result"] = entry.ResultIU
                ? NJson::TJsonValue(ToString(*entry.ResultIU))
                : NJson::TJsonValue(NJson::JSON_NULL);
            subplans.AppendValue(std::move(item));
        }
        result["subplans"] = std::move(subplans);

        auto registry = JsonArray();
        if (Root.PlanProps.InfoUnitRegistry.Size() > MaxNodes) {
            Unsupported("Native structure registry budget exceeded");
        }
        for (TInfoUnitId id = 0; id < Root.PlanProps.InfoUnitRegistry.Size(); ++id) {
            Charge();
            const auto& source = Root.PlanProps.InfoUnitRegistry.Get(id);
            auto item = JsonMap();
            item["id"] = ToString(id);
            item["alias_hex"] = Hex(source.GetAlias());
            item["column_hex"] = Hex(source.GetColumnName());
            registry.AppendValue(std::move(item));
        }
        result["registry"] = std::move(registry);

        bool complete = result["catalog_complete"].GetBoolean() &&
            !stageGraphPresent &&
            !Root.PlanProps.PgSyntax && !Root.PlanProps.WithEffects && !Root.PlanProps.WithReturning;
        auto operators = JsonArray();
        for (size_t i = 0; i < Operators.size(); ++i) {
            auto item = Operator(*Operators[i]);
            if (Operators[i]->Kind == EOperator::Join && Operators[i]->Props.JoinAlgo &&
                !Operators[i]->Props.StageId && Context.Config && !result.Has("join_settings"))
            {
                auto settings = JsonMap();
                settings["use_block_hash_join"] = Context.Config->GetUseBlockHashJoin();
                result["join_settings"] = std::move(settings);
            }
            stageGraphPresent = stageGraphPresent || Operators[i]->Props.StageId.has_value();
            complete = complete && item["complete"].GetBoolean();
            operators.AppendValue(std::move(item));
        }
        result["operators"] = std::move(operators);
        result["stage_graph_present"] = stageGraphPresent;
        if (stageGraphPresent && result["catalog_complete"].GetBoolean() &&
            Root.PlanProps.Subplans.Empty() && !Root.PlanProps.PgSyntax &&
            !Root.PlanProps.WithEffects && !Root.PlanProps.WithReturning)
        {
            try {
                result["execution"] = Execution();
            } catch (const std::exception& error) {
                result["execution_error"] = error.what();
            }
        }
        auto expressions = JsonArray();
        for (size_t i = 0; i < Expressions.size(); ++i) {
            expressions.AppendValue(Expression(*Expressions[i]));
        }
        result["expressions"] = std::move(expressions);
        result["logical_complete"] = complete;
        NJsonWriter::TBuf writer;
        writer.WriteJsonValue(&result, true, PREC_NDIGITS, 17);
        if (writer.Str().size() > MaxBytes * 4) {
            Unsupported("Native structure serialized byte budget exceeded");
        }
        return writer.Str();
    }

private:
    NJson::TJsonValue Execution() {
        // Use the physical exporter's routing and read audits independently of
        // its scalar and aggregate handlers. The offline adapter checks those
        // handlers against the captured typed operators.
        TSnapshotOperatorViewScope viewScope;
        ValidateSnapshotTopology(Root);
        TPlanExporter reads(Root, *Catalog, Context.Cluster, true);
        TVector<IOperator*> order;
        THashMap<const IOperator*, TIntegralAverageOrderingColumns> averages;
        const THashMap<const IOperator*, TDecimalAverageCarrierTypes> carriers;
        auto storage = JsonMap();
        THashSet<const IOperator*> visited;
        VisitOperators(Root.GetInput(), visited, [&](IOperator& op) {
            CheckSnapshotProperties(op, true);
            if (op.GetKind() == EOperator::Source) {
                const auto& id = OperatorIds.at(&op);
                storage[id] = reads.ExportStorageRead(static_cast<TOpRead&>(op), id);
            }
            order.push_back(&op);
            // Double ordering needs a separately established physical contract.
            averages.emplace(&op, TIntegralAverageOrderingColumns{});
        });
        CheckSnapshotProperties(Root, false);
        order.push_back(&Root);
        averages.emplace(&Root, TIntegralAverageOrderingColumns{});
        // Native Double order uses the runtime binary64 comparator, including
        // completed integral AVG. The offline reader checks its scalar producer.
        TStageGraphExporter stages(Root, *Catalog, Context.Cluster, OperatorIds, order, averages,
            carriers, OperatorIds.at(&Root), true);
        auto execution = JsonMap();
        execution["graph"] = stages.Export();
        execution["reads"] = std::move(storage);
        return execution;
    }

    static constexpr size_t MaxNodes = 65536;
    static constexpr size_t MaxBytes = 16 * 1024 * 1024;

    void Charge(size_t count = 1) {
        if (count > MaxNodes * 8 - Items) { Unsupported("Native structure item budget exceeded"); }
        Items += count;
    }

    void CountBytes(TStringBuf bytes) {
        if (bytes.size() > MaxBytes - Bytes) { Unsupported("Native structure content byte budget exceeded"); }
        Bytes += bytes.size();
    }

    void CheckCatalogBudget(const TSemanticSnapshotCatalogV1& catalog) {
        for (const auto& table : catalog.Tables) {
            Charge(); CountBytes(table.Name);
            for (const auto& column : table.Columns) {
                Charge(); CountBytes(column.Name); CountBytes(column.Type);
            }
            for (const auto& key : table.UniqueKeys) {
                Charge();
                for (const auto& name : key.Columns) { Charge(); CountBytes(name); }
            }
            if (table.PrimaryKey) {
                for (const auto& name : *table.PrimaryKey) { Charge(); CountBytes(name); }
            }
            for (const auto& name : table.UniformColumnShardKeys) { Charge(); CountBytes(name); }
            if (table.ModuloColumnShards) {
                Charge();
                for (const auto& name : table.ModuloColumnShards->Keys) { Charge(); CountBytes(name); }
            }
            if (table.DerivedFrom) { CountBytes(*table.DerivedFrom); }
        }
    }

    class TBoundedText final : public IOutputStream {
    public:
        explicit TBoundedText(size_t& bytes) : Bytes(bytes) {}
        const TString& Str() const { return Buffer; }
    private:
        void DoWrite(const void* data, size_t size) override {
            if (size > MaxBytes - Bytes) { Unsupported("Native structure printed text budget exceeded"); }
            Bytes += size;
            Buffer.append(static_cast<const char*>(data), size);
        }
        size_t& Bytes;
        TString Buffer;
    };

    class TTypeBudgetVisitor final : public TDefaultTypeAnnotationVisitor {
    public:
        explicit TTypeBudgetVisitor(size_t& work) : Work(work) {}
#define NATIVE_STRUCTURE_VISIT_TYPE(Name, Value) \
        void Visit(const T##Name##ExprType& type) override { \
            if (++Depth > 64 || ++Work > MaxNodes * 8) { \
                Unsupported("Native structure type rendering depth/work budget exceeded"); \
            } \
            TDefaultTypeAnnotationVisitor::Visit(type); \
            --Depth; \
        }
        YQL_TYPE_ANN_KIND_MAP(NATIVE_STRUCTURE_VISIT_TYPE)
#undef NATIVE_STRUCTURE_VISIT_TYPE
    private:
        size_t& Work;
        size_t Depth = 0;
    };

    TString Hex(TStringBuf bytes) {
        CountBytes(bytes);
        static constexpr char Digits[] = "0123456789abcdef";
        TString result;
        result.reserve(bytes.size() * 2);
        for (const unsigned char byte : bytes) {
            result.push_back(Digits[byte >> 4]);
            result.push_back(Digits[byte & 15]);
        }
        return result;
    }

    template <typename T>
    NJson::TJsonValue Ids(const T& values) {
        auto result = JsonArray();
        for (const auto id : values) { Charge(); result.AppendValue(ToString(id)); }
        return result;
    }

    NJson::TJsonValue Type(const TTypeAnnotationNode* type, size_t depth = 0) {
        if (!type) { return NJson::TJsonValue(NJson::JSON_NULL); }
        Charge();
        if (depth > 64 || ++TypeNodes > MaxNodes * 8) {
            Unsupported("Native structure type depth/node budget exceeded");
        }
        auto result = JsonMap();
        // Bound expansion before invoking the generic formatter, including
        // recursive kinds that this version keeps as diagnostic text only.
        TTypeBudgetVisitor visitor(TypeRenderWork);
        type->Accept(visitor);
        TBoundedText text(Bytes);
        text << FormatType(type);
        result["kind"] = static_cast<ui32>(type->GetKind());
        result["text"] = text.Str();
        result["flags"] = type->GetFlags();
        if (type->GetKind() == ETypeAnnotationKind::Optional) {
            result["item"] = Type(type->Cast<TOptionalExprType>()->GetItemType(), depth + 1);
        } else if (type->GetKind() == ETypeAnnotationKind::List) {
            result["item"] = Type(type->Cast<TListExprType>()->GetItemType(), depth + 1);
        } else if (type->GetKind() == ETypeAnnotationKind::Struct) {
            auto items = JsonArray();
            for (const auto* item : type->Cast<TStructExprType>()->GetItems()) {
                auto value = JsonMap();
                value["name_hex"] = Hex(item->GetName());
                value["type"] = Type(item->GetItemType(), depth + 1);
                items.AppendValue(std::move(value));
            }
            result["items"] = std::move(items);
        }
        return result;
    }

    TString OperatorId(const IOperator* op) {
        Charge();
        if (++References > MaxNodes * 8) { Unsupported("Native structure reference budget exceeded"); }
        if (!op) { Unsupported("Native structure contains a null operator"); }
        if (const auto* found = OperatorIds.FindPtr(op)) { return *found; }
        if (Operators.size() >= MaxNodes) { Unsupported("Native structure operator budget exceeded"); }
        const TString id = TStringBuilder() << "o" << Operators.size();
        Operators.push_back(op);
        OperatorIds.emplace(op, id);
        return id;
    }

    NJson::TJsonValue ExpressionId(const TExprNode* expression) {
        Charge();
        if (++References > MaxNodes * 8) { Unsupported("Native structure reference budget exceeded"); }
        if (!expression) { return NJson::TJsonValue(NJson::JSON_NULL); }
        if (const auto* found = ExpressionIds.FindPtr(expression)) { return NJson::TJsonValue(*found); }
        if (Expressions.size() >= MaxNodes) { Unsupported("Native structure expression budget exceeded"); }
        const TString id = TStringBuilder() << "e" << Expressions.size();
        Expressions.push_back(expression);
        ExpressionIds.emplace(expression, id);
        return NJson::TJsonValue(id);
    }

    NJson::TJsonValue Expression(const TExprNode& source) {
        auto result = JsonMap();
        result["id"] = ExpressionIds.at(&source);
        TString kind;
        switch (source.Type()) {
            case TExprNode::List: kind = "List"; break;
            case TExprNode::Atom: kind = "Atom"; break;
            case TExprNode::Callable: kind = "Callable"; break;
            case TExprNode::Lambda: kind = "Lambda"; break;
            case TExprNode::Argument: kind = "Argument"; break;
            case TExprNode::Arguments: kind = "Arguments"; break;
            case TExprNode::World: kind = "World"; break;
            default: Unsupported("Native structure expression kind is unknown");
        }
        result["kind"] = kind;
        result["content_hex"] = Hex(source.Content());
        result["flags"] = source.Flags();
        result["state"] = static_cast<ui32>(source.GetState());
        result["type"] = Type(source.GetTypeAnn());
        result["has_result"] = source.HasResult();
        result["result"] = source.HasResult() ? ExpressionId(&source.GetResult())
            : NJson::TJsonValue(NJson::JSON_NULL);
        result["position_aware"] = source.IsPosAware();
        result["has_side_effects"] = source.HasSideEffects();
        result["cse_safe"] = source.IsCseeSafe();
        result["unordered_children"] = (source.IsCallable() || source.IsList()) && source.UnorderedChildren();
        auto children = JsonArray();
        for (const auto& child : source.Children()) { children.AppendValue(ExpressionId(child.Get())); }
        result["children"] = std::move(children);
        result["dependency_scope"] = NJson::TJsonValue(NJson::JSON_NULL);
        if (const auto scope = source.GetDependencyScope()) {
            auto value = JsonMap();
            value["outer"] = ExpressionId(scope->first);
            value["inner"] = ExpressionId(scope->second);
            result["dependency_scope"] = std::move(value);
        }
        if (source.IsArgument()) {
            result["argument_index"] = source.GetArgIndex();
            result["used_in_depends_on"] = source.IsUsedInDependsOn();
        }
        auto constraints = JsonArray();
        const bool constraintsAvailable = source.GetState() >= TExprNode::EState::ConstrComplete;
        result["constraints_available"] = constraintsAvailable;
        if (constraintsAvailable) {
            for (const auto* constraint : source.GetAllConstraints()) {
                Charge();
                TBoundedText stream(Bytes);
                constraint->Out(stream);
                constraints.AppendValue(Hex(stream.Str()));
            }
        }
        result["constraints_text_hex"] = std::move(constraints);
        return result;
    }

    void AddExpression(NJson::TJsonValue& target, TStringBuf role, const TExprNode* expression) {
        Charge();
        auto item = JsonMap();
        item["role"] = TString(role);
        item["root"] = ExpressionId(expression);
        target.AppendValue(std::move(item));
    }

    NJson::TJsonValue SortOrder(const TSortIUs& keys) {
        auto items = JsonArray();
        for (const auto& [id, order] : keys.Items()) {
            Charge();
            auto item = JsonMap();
            item["column"] = ToString(id);
            item["ascending"] = order.Ascending;
            item["nulls_first"] = order.NullsFirst;
            items.AppendValue(std::move(item));
        }
        return items;
    }

    NJson::TJsonValue Bindings(const TMappedIUs<TInfoUnitId>& bindings) {
        auto items = JsonArray();
        for (const auto& [id, value] : bindings.Items()) {
            Charge();
            auto item = JsonMap();
            item["id"] = ToString(id);
            item["value"] = ToString(value);
            items.AppendValue(std::move(item));
        }
        return items;
    }

    NJson::TJsonValue Names(const TVector<TString>& names) {
        auto result = JsonArray();
        for (const auto& name : names) { Charge(); result.AppendValue(Hex(name)); }
        return result;
    }

    NJson::TJsonValue PointPrefixes(const TVector<TOpRead::TPointPrefix>& prefixes) {
        auto result = JsonArray();
        for (const auto& prefix : prefixes) {
            Charge();
            auto item = JsonMap();
            item["table_hex"] = Hex(prefix.Table);
            // Capturing a plan must never run the lazy range extractor.
            // Keep its input, even when no points were requested by the optimizer.
            if (prefix.Lazy || prefix.Predicate) {
                item["lazy"] = static_cast<bool>(prefix.Lazy);
                item["predicate"] = ExpressionId(prefix.Predicate.Get());
            }
            item["points"] = ExpressionId(prefix.Points.Get());
            item["points_item_type"] = Type(prefix.PointsItemType);
            item["expected_max_points"] = prefix.ExpectedMaxPoints ? NJson::TJsonValue(*prefix.ExpectedMaxPoints)
                : NJson::TJsonValue(NJson::JSON_NULL);
            item["columns_hex"] = Names(prefix.Columns);
            result.AppendValue(std::move(item));
        }
        return result;
    }

    NJson::TJsonValue LookupKeys(const TOpTableLookup::TLookupKeys& keys) {
        auto result = JsonArray();
        for (const auto& [id, column] : keys.Items()) {
            Charge();
            auto item = JsonMap();
            item["input"] = ToString(id);
            item["column_hex"] = Hex(column);
            result.AppendValue(std::move(item));
        }
        return result;
    }

    NJson::TJsonValue JoinKeys(const TJoinIUs& keys) {
        auto result = JsonArray();
        for (const auto& key : keys.Items()) {
            Charge();
            auto item = JsonMap();
            item["left"] = ToString(key.first);
            item["right"] = ToString(key.second);
            item["equal_nulls"] = key.EqualNulls;
            result.AppendValue(std::move(item));
        }
        return result;
    }

    NJson::TJsonValue UnstagedProperties(const TPhysicalOpProps& props, const TOpJoin* join) {
        auto result = JsonMap();
        if (props.Algorithm) {
            result["algorithm_hex"] = Hex(*props.Algorithm);
        }
        if (props.JoinAlgo) {
            result["join_algo"] = static_cast<ui32>(*props.JoinAlgo);
        }
        if (props.UseBlockHashJoin) {
            result["use_block_hash_join"] = *props.UseBlockHashJoin;
        }
        if (props.OrderEnforcer) {
            auto enforcer = JsonMap();
            enforcer["action"] = static_cast<ui32>(props.OrderEnforcer->Action);
            enforcer["reason"] = static_cast<ui32>(props.OrderEnforcer->Reason);
            enforcer["order"] = SortOrder(props.OrderEnforcer->SortElements);
            result["order_enforcer"] = std::move(enforcer);
        }
        if (join && join->LeftShuffleBy) {
            result["left_shuffle_by"] = Ids(join->LeftShuffleBy->Items());
        }
        if (join && join->RightShuffleBy) {
            result["right_shuffle_by"] = Ids(join->RightShuffleBy->Items());
        }
        if (!props.StageInputEdges.empty()) {
            auto edges = JsonArray();
            for (const auto& edge : props.StageInputEdges) {
                Charge();
                edges.AppendValue(edge ? NJson::TJsonValue(static_cast<ui32>(*edge)) : NJson::TJsonValue(NJson::JSON_NULL));
            }
            result["stage_input_edges"] = std::move(edges);
        }
        return result;
    }

    NJson::TJsonValue Operator(const IOperator& source) {
        auto result = JsonMap();
        result["id"] = OperatorIds.at(&source);
        result["kind"] = source.GetExplainName();
        result["native_kind"] = static_cast<ui32>(source.Kind);
        result["type"] = Type(source.Type);
        result["stage_id"] = source.Props.StageId ? NJson::TJsonValue(*source.Props.StageId)
            : NJson::TJsonValue(NJson::JSON_NULL);
        auto children = JsonArray();
        for (size_t i = 0; i < source.GetChildCount(); ++i) {
            children.AppendValue(OperatorId(source.GetChild(i).Get()));
        }
        result["children"] = std::move(children);
        auto expressions = JsonArray();
        auto fields = JsonMap();
        const auto* joinOp = source.Kind == EOperator::Join ? &static_cast<const TOpJoin&>(source) : nullptr;
        const bool physical = source.Props.StageId || source.Props.Algorithm || source.Props.OrderEnforcer ||
            source.Props.JoinAlgo || source.Props.UseBlockHashJoin ||
            (joinOp && joinOp->HasShuffleRequests()) || !source.Props.StageInputEdges.empty();
        result["physical_properties_present"] = physical;
        if (physical && !source.Props.StageId) {
            result["unstaged_properties"] = UnstagedProperties(source.Props, joinOp);
        }
        bool complete = !physical;
        switch (source.Kind) {
            case EOperator::EmptySource: {
                const auto& empty = static_cast<const TOpEmptySource&>(source);
                AddExpression(expressions, "input", empty.Input.Get());
                complete = complete && !empty.Input;
                break;
            }
            case EOperator::Root: {
                result["kind"] = "Root";
                const auto& root = static_cast<const TOpRoot&>(source);
                auto columns = JsonArray();
                for (const auto& [id, label] : root.GetColumns().Items()) {
                    Charge();
                    auto column = JsonMap();
                    column["id"] = ToString(id);
                    column["label_hex"] = Hex(label);
                    columns.AppendValue(std::move(column));
                }
                fields["columns"] = std::move(columns);
                auto hints = JsonArray();
                for (const auto& hint : root.GetQueryColumns()) { Charge(); hints.AppendValue(Hex(hint)); }
                fields["query_columns_hex"] = std::move(hints);
                AddExpression(expressions, "source_root", root.Node.Get());
                break;
            }
            case EOperator::Source: {
                result["kind"] = "Read";
                const auto& read = static_cast<const TOpRead&>(source);
                fields["storage_type"] = static_cast<ui32>(read.StorageType);
                fields["sort_direction"] = static_cast<ui32>(read.SortDir);
                if (read.ForcePrimary) {
                    fields["force_primary"] = true;
                }
                if (!read.ForceIndex.empty()) {
                    fields["force_index_hex"] = Hex(read.ForceIndex);
                }
                if (read.RequireSortedRead) {
                    fields["require_sorted_read"] = true;
                }
                fields["table_identity"] = NJson::TJsonValue(NJson::JSON_NULL);
                try { fields["table_identity"] = TableReference(read, Context.Cluster).Identity; }
                catch (const std::exception& error) { fields["table_error"] = error.what(); complete = false; }
                auto columns = JsonArray();
                for (const auto id : read.GetColumns()) {
                    Charge();
                    auto column = JsonMap();
                    column["id"] = ToString(id);
                    column["column_hex"] = Hex(Root.PlanProps.InfoUnitRegistry.Get(id).GetColumnName());
                    columns.AppendValue(std::move(column));
                }
                fields["columns"] = std::move(columns);
                AddExpression(expressions, "table", read.TableCallable.Get());
                AddExpression(expressions, "olap_filter", read.OlapFilterLambda.Get());
                AddExpression(expressions, "limit", read.Limit.Get());
                AddExpression(expressions, "original_predicate", read.OriginalPredicate ? read.OriginalPredicate->Node.Get() : nullptr);
                AddExpression(expressions, "ranges", read.GetRanges().Get());
                AddExpression(expressions, "literal_range", read.GetLiteralRange().Get());
                fields["has_range_info"] = read.RangeInfo.has_value();
                if (read.RangeInfo) {
                    fields["range_used_prefix_len"] = read.RangeInfo->UsedPrefixLen;
                    fields["range_point_prefix_len"] = read.RangeInfo->PointPrefixLen;
                    fields["range_expected_max_ranges"] = read.RangeInfo->ExpectedMaxRanges
                        ? NJson::TJsonValue(*read.RangeInfo->ExpectedMaxRanges)
                        : NJson::TJsonValue(NJson::JSON_NULL);
                    fields["range_main_table_hex"] = Hex(read.RangeInfo->MainTable);
                    fields["range_key_columns_hex"] = Names(read.RangeInfo->KeyColumns);
                    fields["range_point_prefixes"] = PointPrefixes(read.RangeInfo->PointPrefixes);
                }
                complete = complete && !read.OlapFilterLambda && !read.Limit && !read.OriginalPredicate &&
                    !read.RangeInfo && read.SortDir == ESortDir::None && !read.RequireSortedRead &&
                    (read.StorageType == NYql::EStorageType::RowStorage ||
                     read.StorageType == NYql::EStorageType::ColumnStorage);
                break;
            }
            case EOperator::Filter: {
                const auto& filter = static_cast<const TOpFilter&>(source);
                fields["partially_pushed_down"] = filter.PartiallyPushedDown;
                AddExpression(expressions, "predicate", filter.GetFilterExpression().Node.Get());
                break;
            }
            case EOperator::Map: {
                const auto& map = static_cast<const TOpMap&>(source);
                auto definitions = JsonArray();
                for (const auto& [output, element] : map.GetMapElements().Items()) {
                    Charge();
                    auto definition = JsonMap();
                    definition["output"] = ToString(output);
                    definition["expression"] = ExpressionId(element.GetExpression().Node.Get());
                    definitions.AppendValue(std::move(definition));
                }
                fields["definitions"] = std::move(definitions);
                fields["need_to_push"] = map.NeedToPush;
                break;
            }
            case EOperator::Limit: {
                const auto& limit = static_cast<const TOpLimit&>(source);
                fields["phase"] = ToStringPhase(limit.GetLimitPhase());
                AddExpression(expressions, "count", limit.GetLimitCond().Node.Get());
                AddExpression(expressions, "offset", limit.HasOffset() ? limit.GetOffsetCond()->Node.Get() : nullptr);
                break;
            }
            case EOperator::Sort: {
                const auto& sort = static_cast<const TOpSort&>(source);
                fields["order"] = SortOrder(sort.GetSortElements());
                fields["phase"] = ToStringPhase(sort.GetSortPhase());
                if (sort.InputOrdered) {
                    fields["input_ordered"] = true;
                }
                AddExpression(expressions, "limit", sort.LimitCond ? sort.LimitCond->Node.Get() : nullptr);
                break;
            }
            case EOperator::Aggregate: {
                const auto& aggregate = static_cast<const TOpAggregate&>(source);
                fields["keys"] = Ids(aggregate.GetKeyColumns().Items());
                fields["phase"] = ToStringPhase(aggregate.GetAggregationPhase());
                fields["distinct_all"] = aggregate.IsDistinctAll();
                fields["pushed_to_olap"] = aggregate.IsPushedToOlap();
                auto traits = JsonArray();
                for (const auto& [output, trait] : aggregate.GetAggregationTraits().Items()) {
                    Charge();
                    CountBytes(trait.AggFunction);
                    auto item = JsonMap();
                    item["output"] = ToString(output);
                    item["input"] = ToString(trait.Input);
                    item["function"] = trait.AggFunction;
                    item["distinct"] = trait.Distinct;
                    item["unwrap"] = trait.Unwrap;
                    traits.AppendValue(std::move(item));
                }
                fields["traits"] = std::move(traits);
                break;
            }
            case EOperator::Window: {
                const auto& window = static_cast<const TOpWindow&>(source);
                fields["partition"] = Ids(window.GetPartitionKeys().Items());
                fields["order"] = SortOrder(window.GetSortElements());
                const auto& frame = window.GetFrame();
                auto bounds = JsonMap();
                bounds["type"] = ToStringWindowFrameType(frame.Type);
                bounds["begin"] = ToStringWindowFrameBound(frame.BeginKind);
                bounds["begin_value"] = frame.BeginValue;
                bounds["end"] = ToStringWindowFrameBound(frame.EndKind);
                bounds["end_value"] = frame.EndValue;
                fields["frame"] = std::move(bounds);
                auto functions = JsonArray();
                for (const auto& [output, function] : window.GetWindowFuncs().Items()) {
                    Charge();
                    CountBytes(function.Function);
                    auto item = JsonMap();
                    item["output"] = ToString(output);
                    item["function"] = function.Function;
                    item["kind"] = ToStringWindowFuncKind(function.Kind);
                    item["arguments"] = Ids(function.Arguments.Items());
                    functions.AppendValue(std::move(item));
                }
                fields["functions"] = std::move(functions);
                break;
            }
            case EOperator::Replicate: {
                const auto& port = static_cast<const TOpReplicate&>(source);
                fields["index"] = port.GetIndex();
                if (port.GetReplicate().Mode != TReplicate::EMode::Channels) {
                    fields["mode"] = static_cast<ui32>(port.GetReplicate().Mode);
                }
                fields["rebindings"] = Bindings(port.GetMaterializedRebindings());
                break;
            }
            case EOperator::GroupingSets: {
                const auto& grouping = static_cast<const TOpGroupingSets&>(source);
                fields["columns"] = Bindings(grouping.GetColumns());
                fields["indicators"] = Bindings(grouping.GetGroupingIndicators());
                auto sets = JsonArray();
                for (const auto& set : grouping.GetGroupingSets()) {
                    Charge();
                    sets.AppendValue(Ids(set));
                }
                fields["sets"] = std::move(sets);
                break;
            }
            case EOperator::CBOTree: {
                const auto& tree = static_cast<const TOpCBOTree&>(source);
                fields["tree_root"] = OperatorId(tree.TreeRoot.Get());
                auto nodes = JsonArray();
                for (const auto& op : tree.TreeNodes) {
                    nodes.AppendValue(OperatorId(op.Get()));
                }
                fields["tree_nodes"] = std::move(nodes);
                break;
            }
            case EOperator::DependentJoin: {
                const auto& join = static_cast<const TOpDependentJoin&>(source);
                auto dependencies = JsonArray();
                for (const auto outer : join.Dependencies) {
                    Charge();
                    auto item = JsonMap();
                    item["outer"] = ToString(outer);
                    item["domain"] = ToString(join.GetDomainColumn(outer));
                    dependencies.AppendValue(std::move(item));
                }
                fields["dependencies"] = std::move(dependencies);
                break;
            }
            case EOperator::TableLookup: {
                const auto& lookup = static_cast<const TOpTableLookup&>(source);
                AddExpression(expressions, "table", lookup.Table.Get());
                fields["table_identity"] = TableReference(lookup.Table, Context.Cluster).Identity;
                fields["sys_view_hex"] = Hex(TKqpTable(lookup.Table).SysView().StringValue());
                fields["strategy"] = static_cast<ui32>(lookup.Strategy);
                fields["allow_null_keys"] = lookup.AllowNullKeys;
                fields["keys_from_input_lookup"] = lookup.KeysFromInputLookup;
                if (lookup.KeepRowsOrder) {
                    fields["keep_rows_order"] = true;
                }
                if (lookup.MaxRowsProcessing) {
                    fields["max_rows_processing"] = *lookup.MaxRowsProcessing;
                }
                fields["columns"] = Ids(lookup.GetColumns());
                fields["keys"] = LookupKeys(lookup.LookupKeys);
                CountBytes(lookup.JoinKind);
                fields["join_kind"] = lookup.JoinKind;
                fields["residual_keys"] = JoinKeys(lookup.ResidualJoinKeys);
                AddExpression(expressions, "filter", lookup.FetchedRowFilter ? lookup.FetchedRowFilter->Node.Get() : nullptr);
                fields["prefix"] = NJson::TJsonValue(NJson::JSON_NULL);
                if (lookup.Prefix) {
                    auto prefix = JsonMap();
                    prefix["points"] = ExpressionId(lookup.Prefix->Points.Get());
                    prefix["points_item_type"] = Type(lookup.Prefix->PointsItemType);
                    prefix["columns_hex"] = Names(lookup.Prefix->Columns);
                    if (lookup.Prefix->ExpectedMaxPoints) {
                        prefix["expected_max_points"] = *lookup.Prefix->ExpectedMaxPoints;
                    }
                    prefix["equalities"] = LookupKeys(lookup.Prefix->Equalities);
                    fields["prefix"] = std::move(prefix);
                }
                fields["source_read"] = NJson::TJsonValue(NJson::JSON_NULL);
                if (lookup.SourceRead) {
                    auto read = JsonMap();
                    read["predicate"] = ExpressionId(lookup.SourceRead->Predicate.Node.Get());
                    read["point_prefixes"] = PointPrefixes(lookup.SourceRead->PointPrefixes);
                    if (!lookup.SourceRead->ForceIndex.empty()) {
                        read["force_index_hex"] = Hex(lookup.SourceRead->ForceIndex);
                    }
                    fields["source_read"] = std::move(read);
                }
                break;
            }
            case EOperator::IndexLookupJoin: {
                const auto& join = static_cast<const TOpIndexLookupJoin&>(source);
                CountBytes(join.JoinKind);
                fields["join_kind"] = join.JoinKind;
                fields["keys"] = JoinKeys(join.JoinKeys);
                break;
            }
            case EOperator::AddDependencies: {
                const auto& bind = static_cast<const TOpAddDependencies&>(source);
                auto dependencies = JsonArray();
                for (const auto& [local, capture] : bind.GetDependencies().Items()) {
                    Charge();
                    auto item = JsonMap();
                    item["local"] = ToString(local);
                    item["outer"] = ToString(capture.Outer);
                    item["type"] = Type(capture.Type);
                    dependencies.AppendValue(std::move(item));
                }
                fields["dependencies"] = std::move(dependencies);
                break;
            }
            case EOperator::UnionAll: {
                const auto& unionAll = static_cast<const TOpUnionAll&>(source);
                fields["ordered"] = unionAll.Ordered;
                auto columns = JsonArray();
                for (const auto& [id, sources] : unionAll.GetColumns().Items()) {
                    Charge();
                    auto column = JsonMap();
                    column["output"] = ToString(id);
                    column["inputs"] = Ids(sources.Inputs);
                    columns.AppendValue(std::move(column));
                }
                fields["columns"] = std::move(columns);
                break;
            }
            case EOperator::Join: {
                const auto& join = static_cast<const TOpJoin&>(source);
                fields["join_kind"] = join.JoinKind;
                // Keep the v1 field for older captures. Current RBO joins
                // have no right-before-left execution marker.
                fields["preserve_input_order"] = false;
                if (join.MarkOutput || !join.MarkKeys.Items().empty()) {
                    fields["mark_keys"] = JoinKeys(join.MarkKeys);
                    fields["mark_output"] = join.MarkOutput
                        ? NJson::TJsonValue(ToString(*join.MarkOutput)) : NJson::TJsonValue(NJson::JSON_NULL);
                }
                if (join.Props.UseBlockHashJoin.has_value()) {
                    fields["use_block_hash_join"] = *join.Props.UseBlockHashJoin;
                }
                fields["keys"] = JoinKeys(join.JoinKeys);
                auto predicates = JsonArray();
                for (const auto& predicate : join.JoinFilters) { predicates.AppendValue(ExpressionId(predicate.Node.Get())); }
                fields["predicates"] = std::move(predicates);
                break;
            }
            default: {
                // GetExpressions is useful evidence, not a complete contract:
                // some native operators also store expressions elsewhere.
                complete = false;
                size_t i = 0;
                for (const auto& expression : source.GetExpressions()) {
                    AddExpression(expressions, TStringBuilder() << "generic_" << i++, expression.get().Node.Get());
                }
                break;
            }
        }
        result["fields"] = std::move(fields);
        result["expressions"] = std::move(expressions);
        result["complete"] = complete;
        return result;
    }

    NJson::TJsonValue StageGraph() {
        // Preserve routing descriptors for future reviewed Python adapters.
        // This diagnostic schema deliberately does not promise enough evidence
        // to reinterpret physical programs; logical_complete rejects them.
        auto result = JsonMap();
        result["complete"] = false;
        auto ids = JsonArray();
        for (const auto* stage : Root.PlanProps.StageGraph.Stages()) { Charge(); ids.AppendValue(stage->Id()); }
        result["stage_ids"] = std::move(ids);
        auto connections = JsonArray();
        for (const auto* edge : std::as_const(Root.PlanProps.StageGraph).Edges()) {
            Charge();
            const auto* connection = &edge->Connection();
            auto item = JsonMap();
            item["from"] = edge->Producer().Id();
            item["to"] = edge->Consumer().Id();
            item["kind"] = connection->Type;
            item["output_index"] = connection->OutputIndex;
            item["used_ids"] = Ids(connection->GetUsedIUs());
            if (const auto* shuffle = dynamic_cast<const TShuffleConnection*>(connection)) {
                item["keys"] = Ids(shuffle->Keys.Items());
                item["hash_function"] = shuffle->HashFuncType
                    ? NJson::TJsonValue(static_cast<ui32>(*shuffle->HashFuncType))
                    : NJson::TJsonValue(NJson::JSON_NULL);
                item["use_spilling"] = shuffle->UseSpilling;
            }
            if (const auto* lookup = dynamic_cast<const TStreamLookupConnection*>(connection)) {
                item["table"] = ExpressionId(lookup->Table.Get());
                if (lookup->MaterializeKeys) {
                    item["materialize_keys"] = true;
                }
                item["columns"] = ExpressionId(lookup->Columns.Get());
                item["input_type"] = ExpressionId(lookup->InputType.Get());
                item["settings"] = ExpressionId(lookup->Settings.Get());
            }
            connections.AppendValue(std::move(item));
        }
        result["connections"] = std::move(connections);
        return result;
    }

    TOpRoot& Root;
    const NOpt::TKqpOptimizeContext& Context;
    const TSemanticSnapshotCatalogV1* Catalog;
    const ui32 LanguageVersion;
    size_t Bytes = 0;
    size_t References = 0;
    size_t TypeNodes = 0;
    size_t TypeRenderWork = 0;
    size_t Items = 0;
    THashMap<const IOperator*, TString> OperatorIds;
    TVector<const IOperator*> Operators;
    THashMap<const TExprNode*, TString> ExpressionIds;
    TVector<const TExprNode*> Expressions;
};
