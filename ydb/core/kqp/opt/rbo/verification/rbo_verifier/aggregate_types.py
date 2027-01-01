"""Aggregate result types, nullability and hidden transition states.

Check one operator here. Dataflow validation separately checks that the
state observed by a final reduction has the required producer.
"""

from __future__ import annotations

from dataclasses import replace
from typing import TYPE_CHECKING, Mapping

from . import decimal, products
from .types import (
    DOUBLE, FLOAT_TYPES, INTEGER_TYPES, OPAQUE_INPUT_TYPES, VOID, integer_bounds, is_exact_group_type, sum_result_type,
)
from .model import (
    AGGREGATE_FUNCTIONS, AGGREGATE_STATES,
    Aggregate, AggregateTrait, AverageStateType, BINARY64_SEMANTIC_MODE, Column, INTEGRAL_DOUBLE_AVERAGE_STATE,
    PlanNode, UnionAll, VarianceStateType, _bool, _fail, _string, _unique, binary64_average_state,
)

if TYPE_CHECKING:
    from .snapshot import Snapshot


def validate_aggregate_options(node: Aggregate, path: str) -> None:
    """A structural proof and the row evaluator admit exactly the same functions."""
    _bool(node.distinct_all, f"{path}.distinct_all")
    for index, trait in enumerate(node.aggregates):
        location = f"{path}.aggregates[{index}]"
        function = _string(trait.function, f"{location}.function")
        if function not in AGGREGATE_FUNCTIONS:
            _fail(location, f"aggregate function is not modeled: {function}")
        _bool(trait.distinct, f"{location}.distinct")
        _bool(trait.unwrap, f"{location}.unwrap")
        _bool(trait.output_nullable, f"{location}.nullable")
        descriptor = AGGREGATE_STATES.get(function)
        if descriptor is None:
            if trait.state is not None:
                _fail(location, f"{function} cannot consume aggregate state")
        elif not isinstance(trait.state, descriptor):
            _fail(location, f"{function} requires a {descriptor.__name__} descriptor")
        else:
            _bool(trait.state.nullable, f"{location}.state.nullable")


def order_independent_reduction(function: str, output_type: str) -> bool:
    """For the same multiset of typed arguments every visit order agrees.

    Counts and integer sums use modular addition. Exact extrema cannot
    observe a different payload from an equally ranked occurrence.
    """
    return (function == "count" and output_type == "Uint64"
            or function in {"min", "max"} and is_exact_group_type(output_type)
            or function == "sum" and output_type in INTEGER_TYPES)


def stable_companion(trait: AggregateTrait) -> bool:
    """A plain lane that can accompany a separate representative choice."""
    return (not trait.distinct and not trait.unwrap and trait.state is None
            and order_independent_reduction(trait.function, trait.output_type))


def infer_aggregate_schema(
    node: Aggregate,
    input_schema: Mapping[str, Column],
    nodes: Mapping[str, PlanNode],
    snapshot: Snapshot,
) -> dict[str, Column]:
    """Check grouping and combinations of reductions before each individual result."""
    binary64_mode = snapshot.semantic_mode == BINARY64_SEMANTIC_MODE
    _unique(node.keys, f"node {node.id!r}.keys")
    # Keep one representative choice for the entire tuple of zeros or
    # NaNs. Other reduction lanes must not depend on which one won.
    logical_group = snapshot.stage_graph is None and node.phase == "undefined"
    # DistinctAll returns aliases of the chosen tuple, validated below.
    staged_keys = (snapshot.stage_graph is not None and node.phase in {"intermediate", "final"}
                   and (node.distinct_all or all(map(stable_companion, node.aggregates))))
    floating_keys = binary64_mode and (logical_group or staged_keys)
    for key in node.keys:
        if key not in input_schema:
            _fail(f"node {node.id!r}.keys", f"column {key!r} is not available")
        key_type = input_schema[key].type
        if key_type in OPAQUE_INPUT_TYPES or key_type in FLOAT_TYPES and not floating_keys:
            _fail(f"node {node.id!r}.keys", f"aggregate keys may not consume {key_type}")
    if not node.aggregates:
        if node.distinct_all:
            _fail(f"node {node.id!r}.aggregates", "empty traits require distinct_all:false")
        # GROUPING SETS can expand () to a single zero-column row.
        # Only the logical case has this unconditional cardinality.
        if not node.keys and (node.phase != "undefined" or snapshot.stage_graph is not None):
            _fail(f"node {node.id!r}.aggregates", "resultless scalar aggregate must be logical and unstaged")
    if node.distinct_all and (
        not node.keys or {trait.input for trait in node.aggregates} != set(node.keys)
    ):
        _fail(
            f"node {node.id!r}",
            "DistinctAll requires aliases covering exactly its nonempty grouping keys",
        )
    if sum(trait.distinct for trait in node.aggregates) > 2:
        _fail(
            f"node {node.id!r}.aggregates",
            "at most two direct distinct aggregate traits are modeled",
        )

    if any(t.function == "some" for t in node.aggregates):
        # All SOME arguments share one visit order. These companions
        # give the same result under every such order. The staged case
        # also checks each partial against its actual final consumer.
        for t in node.aggregates:
            if t.function == "some":
                continue
            if not stable_companion(t):
                _fail(f"node {node.id!r}.aggregates", "unsupported reduction alongside some")

    output_names = (() if node.distinct_all else node.keys) + tuple(
        trait.output for trait in node.aggregates
    )
    _unique(output_names, f"node {node.id!r} output")
    result = (
        {}
        if node.distinct_all
        else {key: input_schema[key] for key in node.keys}
    )
    for index, trait in enumerate(node.aggregates):
        trait_path = f"node {node.id!r}.aggregates[{index}]"
        input_column = input_schema.get(trait.input)
        if input_column is None:
            _fail(trait_path, f"input column {trait.input!r} is not available")
        result[trait.output] = _result_column(
            node, nodes, trait, input_column, trait_path,
            binary64_mode=binary64_mode, staged=snapshot.stage_graph is not None,
        )
    return result


def _result_column(
    node: Aggregate,
    nodes: Mapping[str, PlanNode],
    trait: AggregateTrait,
    input_column: Column,
    trait_path: str,
    *,
    binary64_mode: bool,
    staged: bool,
) -> Column:
    """Check one reduction's input, state and output contract."""
    logical_float = binary64_mode and not staged and node.phase == "undefined"
    integral_average = trait.integral_average
    # MIN and MAX select an original payload at either width. The
    # scheduled SUM and AVG accumulator stores a Double.
    if trait.floating_reduction and (not binary64_mode or (staged and node.phase not in {"intermediate", "final"})
                                     or trait.unwrap or node.distinct_all):
        _fail(trait_path, f"{trait.output_type} {trait.function} requires binary64 mode and a checked reduction phase")
    variance = trait.function == "stddev_samp"
    if variance and not binary64_mode:
        _fail(trait_path, "stddev_samp requires explicit binary64 semantics")
    floating_count = (binary64_mode and trait.function == "count"
                      and not trait.unwrap and trait.state is None and node.phase != "final")
    # SOME copies the chosen bits, even for NaNs and signed zeros.
    # It uses the group's shared visit order without any arithmetic.
    floating_some = (trait.function == "some" and input_column.type in FLOAT_TYPES and binary64_mode
                     and (logical_float or staged and node.phase in {"intermediate", "final"}))
    if input_column.type in FLOAT_TYPES and not (
        (integral_average and node.phase == "final") or trait.floating_reduction or variance or floating_count
        or floating_some or node.distinct_all and trait.function == "distinct"
    ):
        _fail(trait_path, f"aggregate inputs may not consume {input_column.type}")
    if trait.output_type in FLOAT_TYPES and not (
            integral_average or trait.floating_reduction or variance or floating_some or node.distinct_all):
        _fail(trait_path, f"aggregates may not produce {trait.output_type}")
    if input_column.type == VOID and (
        node.distinct_all
        or trait.input in node.keys
        or trait.function != "count"
        or trait.distinct
        or trait.unwrap
    ):
        _fail(
            trait_path,
            "void may only flow transparently to a canonical count aggregate",
        )
    exact_scalar_uint64_unwrap = _is_exact_scalar_uint64_unwrap(
        node,
        trait,
        input_column,
    )
    if trait.unwrap and not exact_scalar_uint64_unwrap:
        _fail(
            trait_path,
            "unwrap is modeled only for a keyless final "
            "sum(Optional<Uint64>) with a raw Optional<Uint64> output",
        )
    # The row evaluator masks repeated non-NULL (group, value)
    # occurrences per argument. This is exact for integer values.
    # A partial reduction would need a cross-task set union.
    integer_distinct = (
        node.phase == "undefined" and input_column.type in INTEGER_TYPES
        and trait.function in {"sum", "min", "max"} and not trait.unwrap
        and trait.state is None
    )
    distinct_average = (
        trait.function == "avg" and node.phase == "undefined" and not trait.unwrap
        and (input_column.type in INTEGER_TYPES or decimal.is_type(input_column.type))
    )
    # Deduplicate the original integers before Welford conversion.
    # A mixed reduction would need independent visitation choices.
    distinct_deviation = (
        variance and input_column.type in INTEGER_TYPES and not trait.unwrap
        and node.phase == "undefined" and not staged
        and len(node.aggregates) == 1
    )
    # The representatives of a floating equivalence class can
    # differ in bits. COUNT ignores this choice. Other direct
    # reductions need their own visit of the surviving values.
    floating_distinct = (
        input_column.type in FLOAT_TYPES and logical_float and not trait.unwrap
        and (floating_count or trait.floating_reduction or len(node.aggregates) == 1 and variance)
    )
    if (
        trait.distinct
        and not node.distinct_all
        and not floating_distinct
        and not integer_distinct
        and not distinct_average
        and not distinct_deviation
        and not _is_exact_count_distinct(node, trait, input_column)
    ):
        _fail(
            trait_path,
            "direct distinct is modeled only for a "
            "phase-undefined count of a fixed-width "
            "integer, String/Utf8 or nullable canonical Decimal with non-null "
            "Uint64 output, or a phase-undefined sum, min or max of fixed-width integers "
            "or avg of integers or Decimal, a single logical stddev_samp of integers, "
            "or a logical count, min, max of Float or Double, sum, avg or single stddev_samp of Double",
        )

    if node.distinct_all:
        if trait.function != "distinct":
            _fail(trait_path, "DistinctAll traits must use distinct")
        if (
            trait.input not in node.keys
            or trait.distinct
            or trait.unwrap
        ):
            _fail(
                trait_path,
                "DistinctAll traits must be plain distinct aliases "
                "of grouping keys",
            )
        if (
            trait.output_type != input_column.type
            or trait.output_nullable != input_column.nullable
        ):
            _fail(
                trait_path,
                "DistinctAll output type and nullability must "
                "match its input key",
            )
    elif trait.function == "distinct":
        _fail(trait_path, "distinct aggregate requires DistinctAll")
    elif trait.function == "count":
        if trait.output_type != "Uint64" or trait.output_nullable:
            _fail(trait_path, "count output must be non-nullable Uint64")
    elif trait.floating_reduction:
        dtype = trait.output_type
        source = trait.state.source_type if trait.binary64_average else dtype
        if trait.binary64_average and dtype != DOUBLE:
            _fail(trait_path, "binary64 avg requires a Double result")
        if (trait.binary64_average and source != DOUBLE
                and (staged or not isinstance(source, str) or source not in INTEGER_TYPES)):
            _fail(trait_path, "only an unstaged integer AVG can convert visits to Double")
        expected = dtype if node.phase == "final" else source
        if input_column.type != expected:
            _fail(trait_path, f"{dtype} {trait.function} requires {expected} input and {dtype} output")
        if trait.output_nullable != (input_column.nullable or not node.keys and node.phase != "intermediate"):
            _fail(trait_path, f"{dtype} {trait.function} output must match its input and group nullability")
        if trait.binary64_average:
            # Padding in a UNION ALL may make the final argument
            # optional even for a required source. Dataflow below
            # still checks the exact state at its unique producer.
            padded = node.phase == "final" and input_column.nullable
            if (type(trait.state.nullable) is not bool
                    or trait.state != binary64_average_state(trait.state.nullable, source_type=source)
                    or not padded and trait.state.nullable != input_column.nullable):
                _fail(trait_path, f"Double avg state must match its {source} input and nullability")
        elif trait.state is not None:
            _fail(trait_path, f"Double {trait.function} cannot consume aggregate state")
    elif trait.function == "sum" and input_column.type == "Interval":
        phases = {"intermediate", "final"} if staged else {"undefined"}
        if (node.phase not in phases or trait.distinct or trait.unwrap or trait.state is not None
                or trait.output_type != "Interval" or not trait.output_nullable):
            _fail(trait_path, "Interval SUM requires a checked Optional<Interval> reduction")
    elif trait.function == "sum":
        expected_type = sum_result_type(input_column.type)
        if expected_type is None:
            _fail(trait_path, f"sum does not support {input_column.type!r}")
        if trait.output_type != expected_type:
            _fail(
                trait_path,
                f"sum output type must be {expected_type!r}, got {trait.output_type!r}",
            )
        expected_nullable = input_column.nullable
        if (
            not node.keys
            and node.phase != "intermediate"
            and not _is_final_count_sum(node, nodes, trait.input)
        ):
            expected_nullable = True
        if trait.output_nullable != expected_nullable:
            _fail(
                trait_path,
                "sum output nullability does not match its input, phase, and keys",
            )
    elif trait.function in {"max", "min", "some"}:
        function = trait.function
        if function == "some" and node.phase != "undefined" and not staged:
            _fail(trait_path, "partial some requires a validated stage graph")
        product_some = function == "some" and products.parse_type(input_column.type)
        if not floating_some and not product_some and not is_exact_group_type(input_column.type):
            _fail(
                trait_path,
                f"{function} does not support {input_column.type!r}; "
                "only modeled ordered scalar types are supported",
            )
        if trait.output_type != input_column.type:
            _fail(
                trait_path,
                f"{function} output type must exactly match its input "
                f"{input_column.type!r}, got {trait.output_type!r}",
            )
        expected_nullable = input_column.nullable
        if not node.keys and node.phase != "intermediate":
            expected_nullable = True
        if trait.output_nullable != expected_nullable:
            _fail(
                trait_path,
                f"{function} output nullability does not match its "
                "input, phase, and keys",
            )
    elif variance:
        state = trait.state
        if not isinstance(state, VarianceStateType) or state != VarianceStateType(state.source_type, state.nullable):
            _fail(trait_path, "stddev_samp requires the exact binary64 Welford state descriptor")
        if state.source_type != DOUBLE and integer_bounds(state.source_type) is None:
            _fail(trait_path, "stddev_samp source must be an integer or Double")
        expected_input = DOUBLE if node.phase == "final" else state.source_type
        if input_column.type != expected_input or input_column.nullable != state.nullable:
            _fail(trait_path, "stddev_samp input must match its physical state source and nullability")
        expected_nullable = state.nullable or (not node.keys and node.phase != "intermediate")
        if trait.output_type != DOUBLE or trait.output_nullable != expected_nullable:
            _fail(trait_path, "stddev_samp output must be Double with exact input/phase nullability")
    elif trait.function == "avg":
        if integral_average:
            _validate_integral_double_average(
                node,
                trait,
                input_column,
                trait_path,
            )
        else:
            if not decimal.is_type(input_column.type):
                _fail(
                    trait_path,
                    f"avg does not support {input_column.type!r}; "
                    "only Decimal is modeled",
                )
            if trait.output_type != input_column.type:
                _fail(
                    trait_path,
                    "avg output type must exactly match its Decimal input "
                    f"{input_column.type!r}, got {trait.output_type!r}",
                )
            # A padded UnionAll can widen the carrier to Optional
            # without changing the producer's state descriptor.
            padded = (node.phase == "final" and input_column.nullable
                      and isinstance(nodes[node.input], UnionAll))
            expected_state = AverageStateType(
                sum_type=decimal.sum_type(input_column.type) or "",
                count_type="Uint64",
                nullable=trait.state.nullable if padded else input_column.nullable,
            )
            if trait.state != expected_state:
                _fail(
                    f"{trait_path}.state",
                    "avg state must be the exact "
                    f"({expected_state.sum_type}, Uint64) accumulator "
                    f"with nullable={str(expected_state.nullable).lower()}",
                )
            expected_nullable = input_column.nullable
            if not node.keys and node.phase != "intermediate":
                expected_nullable = True
            if trait.output_nullable != expected_nullable:
                _fail(
                    trait_path,
                    "avg output nullability does not match its input, phase, and keys",
                )

    else:
        _fail(trait_path, f"missing result type rule for {trait.function!r}")

    return Column(
        trait.output, trait.output_type,
        False if exact_scalar_uint64_unwrap else trait.output_nullable,
        integral_avg_rank=(integral_average or trait.binary64_average and trait.state.source_type in INTEGER_TYPES)
                          and node.phase != "intermediate",
    )


def _is_final_count_sum(node: Aggregate, nodes: Mapping[str, PlanNode], input_name: str) -> bool:
    child = nodes.get(node.input)
    return (
        node.phase == "final"
        and isinstance(child, Aggregate)
        and any(
            trait.output == input_name and trait.function == "count"
            for trait in child.aggregates
        )
    )


def _is_exact_scalar_uint64_unwrap(
    node: Aggregate,
    trait: AggregateTrait,
    input_column: Column,
) -> bool:
    """Recognize the scalar physical Coalesce(..., Uint64(0)) contract.

    TPhysicalAggregationBuilder lowers a scalar trait with Unwrap set through
    NeedToWrapWithCoalesce.  Keep the admitted prephysical shape deliberately
    narrower than that implementation hook: this is the reviewed scalar
    count-to-sum coalesce shape, and every other Unwrap remains closed.
    """

    return (
        not node.keys
        and node.phase == "final"
        and not node.distinct_all
        and trait.function == "sum"
        and not trait.distinct
        and trait.unwrap
        and input_column.type == "Uint64"
        and input_column.nullable
        and trait.output_type == "Uint64"
        and trait.output_nullable
    )


def _is_exact_count_distinct(
    node: Aggregate,
    trait: AggregateTrait,
    input_column: Column,
) -> bool:
    """Recognize the reviewed direct COUNT(DISTINCT) input boundary.

    The admitted forms are required or nullable bytes, fixed-width integers and
    nullable canonical Decimal values.  Decimal de-duplication uses MiniKQL's
    raw aggregate equality in the relational model.
    """

    exact_input = (
        input_column.type in INTEGER_TYPES or input_column.type in {"Utf8", "String"}
    ) or (
        decimal.is_type(input_column.type)
        and input_column.nullable
    )

    return (
        node.phase == "undefined"
        and not node.distinct_all
        and trait.function == "count"
        and trait.distinct
        and not trait.unwrap
        and exact_input
        and trait.output_type == "Uint64"
        and not trait.output_nullable
    )


def _validate_integral_double_average(
    node: Aggregate,
    trait: AggregateTrait,
    input_column: Column,
    path: str,
) -> None:
    state = trait.state
    if (
        not isinstance(state, AverageStateType)
        or state.source_type not in INTEGER_TYPES
        or type(state.nullable) is not bool
        or state != replace(INTEGRAL_DOUBLE_AVERAGE_STATE,
                            source_type=state.source_type, nullable=state.nullable)
    ):
        _fail(f"{path}.state", "integral avg requires an exact integer source, "
              "Double sum, Uint64 count, Boolean nullability and count-at-most-two contract")
    expected_input_type = DOUBLE if node.phase == "final" else state.source_type
    # A null pad is not a nullable source. The lineage check below still
    # requires the exact same state metadata at the unique producer.
    padded = node.phase == "final" and input_column.nullable
    if input_column.type != expected_input_type or (input_column.nullable != state.nullable and not padded):
        expected = f"Optional<{expected_input_type}>" if state.nullable else expected_input_type
        _fail(path, f"integral avg {node.phase} input must be {expected}")
    expected_nullable = input_column.nullable or (not node.keys and node.phase != "intermediate")
    if trait.output_type != DOUBLE or trait.output_nullable != expected_nullable:
        expected = "Optional<Double>" if expected_nullable else "Double"
        _fail(path, f"integral avg output must be {expected}, following source/phase/key nullability")
