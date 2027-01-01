"""Nullable scalar and SQL three-valued Boolean semantics."""

from __future__ import annotations

from dataclasses import dataclass, field
from types import MappingProxyType
from typing import Callable, Mapping, NamedTuple, TypeAlias, TypeVar

from . import decimal, floating, products, smt, stable_pickle, temporal, text_facts
from .arithmetic_proof import ArithmeticProof
from .ir import Expr, ValueType
from .list_parameters import LIST_TYPES, ListParameter
from .operations import Rule, bind_handlers
from .types import (
    ASCII_CASE,
    TOTAL_TEXT_PREDICATES,
    EXTENDED_TIME,
    FROM_UNITS,
    TEMPORAL_LAYOUTS,
    UNICODE_CASE,
    UNIT_MICROS,
    UTC_FORMAT_BYTES,
    UTC_START,
    microsecond_type,
    narrows_time,
    temporal_int_fits,
    comparison_slots,
    MAX_FORMATTED_INTEGER_BYTES,
    BOOL, DATE, DATE_TIME_BOUNDS, DOUBLE, FLOAT, FLOAT_FORMATS, FLOAT_TYPES, INTEGER_TYPES, MICROS_PER_UNIT, STRING_TYPES, VOID,
    ScalarKind, integer_bounds, integer_width, is_scalar_type, scalar_kind, smt_sort, supports_parameter,
)


DecimalSumState = decimal.DecimalSumState


def _in_range(value: smt.Term, bounds: tuple[int, int]) -> smt.Term:
    lower, upper = bounds
    return smt.and_(smt.not_(smt.lt(value, smt.int_value(lower))), smt.lt(value, smt.int_value(upper)))


def date_domain(value: smt.Term, scalar_type: str = DATE) -> smt.Term:
    return _in_range(value, DATE_TIME_BOUNDS[scalar_type])


def integer_domain(value: smt.Term, scalar_type: str) -> smt.Term:
    bounds = integer_bounds(scalar_type)
    if bounds is None:
        raise ValueError(f"not an integer type: {scalar_type!r}")
    return _in_range(value, bounds)


def _numeric_domain(value: smt.Term, dtype: str, kind: ScalarKind) -> smt.Term | None:
    if kind is ScalarKind.FLOAT:
        return floating.domain(floating.Binary32(value))
    if kind is ScalarKind.INTEGER:
        return integer_domain(value, dtype)
    if kind is ScalarKind.TEMPORAL:
        return date_domain(value, dtype)
    if kind is ScalarKind.DECIMAL:
        return decimal.domain(value, dtype)
    return None


def input_payload(script: smt.Script, name: str, dtype: str) -> smt.Term:
    """One exact payload domain for base cells and admitted scalar parameters.

    A source slot always has some legal representative, even under NULL.
    A function application may depend on the execution schedule and must
    use the separately guarded choice invariant in the encoder.
    """
    kind = scalar_kind(dtype)
    if not kind.stored:
        raise smt.SmtError(f"{dtype} cannot be a source input")
    value = script.fresh_constant(name, kind.sort)
    if kind is ScalarKind.TEXT:
        script.register_string_term(value)
    elif kind is ScalarKind.DOUBLE:
        script.assert_global(floating.domain(floating.Binary64(value)))
    elif (domain := _numeric_domain(value, dtype, kind)) is not None:
        script.assert_global(domain)
    elif kind not in (ScalarKind.BOOLEAN, ScalarKind.OPAQUE):
        raise smt.SmtError(f"no payload domain for {dtype}")
    return value


@dataclass(frozen=True, slots=True)
class DecimalAverageState:
    """Symbolic physical (sum, count) state with conservative proof bounds."""

    sum_type: str
    sum: smt.Term
    count: smt.Term
    finite_abs_bound: int
    count_bound: int
    # Optional recipe for the small-group encoding. Neither a wire lane
    # nor part of state identity. Recheck both lanes before using it.
    unit_inputs: tuple[tuple[smt.Term, smt.Term], ...] = field(default=(), compare=False, repr=False)


@dataclass(frozen=True, slots=True)
class IntegralAverageState:
    """Exact integer summaries of the original members of a partial AVG."""

    count: smt.Term
    minimum: smt.Term
    maximum: smt.Term
    count_bound: int
    total: smt.Term
    positive_total: smt.Term


@dataclass(frozen=True, slots=True)
class IntegralAverageCertificate:
    """For more than two members every addition below the root must be exact."""

    count: smt.Term
    exact_proper_sums: smt.Term = smt.FALSE


AverageMetadata: TypeAlias = (
    DecimalAverageState
    | IntegralAverageState
    | IntegralAverageCertificate
)


def average_metadata_terms(
    metadata: AverageMetadata,
) -> tuple[smt.Term, ...]:
    if isinstance(metadata, DecimalAverageState):
        return (metadata.sum, metadata.count)
    if isinstance(metadata, IntegralAverageState):
        return (metadata.count, metadata.minimum, metadata.maximum, metadata.total, metadata.positive_total)
    return (metadata.count, metadata.exact_proper_sums)


def decimal_sum_state_terms(
    state: DecimalSumState,
) -> tuple[smt.Term, ...]:
    return (
        state.any_non_null,
        state.has_nan,
        state.has_pos_inf,
        state.has_neg_inf,
        state.finite_total,
    )


@dataclass(frozen=True, slots=True)
class Value:
    """A YQL value keeps its identity even when another type uses the same SMT sort."""

    type: str
    is_null: smt.Term
    value: smt.Term
    # For Decimal values, a known B covers abs(coefficient) for every non-NULL
    # finite valuation. It intentionally says nothing about specials; None is
    # an unknown bound.
    decimal_finite_abs_bound: int | None = None
    # Tagged hidden intermediate state or node-local completed-AVG proof
    # metadata. Snapshot validation forbids intermediate state from ordinary
    # scalar flow; the completed certificate is consumed by a node observer.
    average_metadata: AverageMetadata | None = None
    # Proof-only summary of one validated intermediate Decimal SUM. Unlike an
    # AVG tuple, this is not physical wire state: the ordinary Decimal scalar
    # remains authoritative and is used whenever the certificate cannot be
    # transported to its one matching final aggregate.
    decimal_sum_state: DecimalSumState | None = None
    # Physical binary64 wire state in explicit floating mode, never proof hints.
    binary64_state: floating.State | None = None
    # Maximum UTF-8/byte string length for this non-NULL payload. Used only
    # to establish that a MiniKQL string operation cannot exceed ui32.
    max_text_bytes: int | None = None

    def __post_init__(self):
        if not isinstance(self.is_null, smt.Term) or self.is_null.sort != smt.BOOL:
            raise smt.SmtError("a scalar NULL flag must have Boolean sort")
        if not isinstance(self.value, smt.Term) or self.value.sort != smt_sort(self.type):
            raise smt.SmtError(f"{self.type} payload must have {smt_sort(self.type)} sort")
        if self.max_text_bytes is not None and (
                self.type not in STRING_TYPES or type(self.max_text_bytes) is not int or self.max_text_bytes < 0):
            raise smt.SmtError("a text length bound requires a text value and a nonnegative byte count")
        if self.decimal_finite_abs_bound is not None and (
                not decimal.is_type(self.type) or type(self.decimal_finite_abs_bound) is not int
                or self.decimal_finite_abs_bound < 0):
            raise smt.SmtError("a Decimal magnitude bound requires a Decimal value and a nonnegative integer")
        if self.binary64_state is not None and self.type != DOUBLE:
            raise smt.SmtError("only a Double carries binary64 physical state")


_Comparison = TypeVar("_Comparison")


def memoized_comparison(
    compare: Callable[[Value, Value], _Comparison], *, capacity: int = 4096,
) -> Callable[[Value, Value], _Comparison]:
    """Reuse a pure cell comparison within one operation.

    A join can copy a single aggregate expression to many output slots.
    Comparing every pair of rows then repeatedly walks the same two term
    graphs. Keep both cells alive and use identity alone for cache hits.
    The cap bounds auxiliary storage when no cells repeat.
    """
    pairs: dict[tuple[int, int], tuple[Value, Value, _Comparison]] = {}

    def cached(left: Value, right: Value) -> _Comparison:
        key = id(left), id(right)
        if (entry := pairs.get(key)) is not None:
            return entry[2]
        result = compare(left, right)
        if len(pairs) < capacity:
            pairs[key] = left, right, result
        return result

    return cached


def max_selected_text_bytes(values):
    bounds = [value.max_text_bytes for value in values if value.is_null != smt.TRUE]
    return None if None in bounds else max(bounds, default=0)


@dataclass(frozen=True, slots=True)
class _OpaqueFunctions:
    is_null: smt.Function | None
    value: smt.Function


@dataclass(frozen=True, slots=True)
class _OpaqueApplication:
    key: tuple[object, ...]
    sorts: tuple[str, ...]
    arguments: tuple[smt.Term, ...]


RowValues: TypeAlias = Mapping[str, Value]


class _Bindings(NamedTuple):
    """Only IfPresent extends the binding stack. Window values stay in scope."""

    windows: Mapping[Expr, Value]
    stack: tuple[Value, ...] = ()

    def bind(self, value: Value) -> _Bindings:
        return _Bindings(self.windows, (value, *self.stack))


_EMPTY_BINDINGS = _Bindings(MappingProxyType({}))


class Encoder:
    def __init__(self, script: smt.Script, *, semantic_mode: str | None = None,
                 text_size_exclusions: dict[smt.Term, None] | None = None, align_float_casts: bool = False) -> None:
        if semantic_mode not in {None, floating.SEMANTIC_MODE}:
            raise smt.SmtError(f"unknown scalar semantic mode {semantic_mode!r}")
        self.script = script
        self.arithmetic_proof = ArithmeticProof()
        self.semantic_mode = semantic_mode
        self.binary64 = floating.Kernel(script) if semantic_mode is not None else None
        self.membership_floats: set[tuple[smt.Term, str]] = set()
        self._floating_equal = floating.equal_via_float if align_float_casts else floating.equal
        self._opaque: dict[tuple[object, ...], _OpaqueFunctions] = {}
        self.text_functions: dict[str, smt.Function] = {}
        self.text_literals = text_facts.Literals()
        self.text_size_exclusions = text_size_exclusions
        self._stable_pickle = stable_pickle.Kernel(script)
        self._checked_concat_failure: dict[tuple[object, ...], smt.Function] = {}
        self._integral_average: smt.Function | None = None
        self._rounded_average: smt.Function | None = None
        # Query inputs belong to the database valuation, never to an execution
        # choice. One encoder is shared by both plans and all stage invocations.
        self.parameters: dict[str, Value] = {}
        self.list_parameters: dict[str, ListParameter] = {}
        self._parameter_types: dict[str, ValueType] = {}

    def constrain_text_inputs(self, tables) -> None:
        """Close shared text facts after evaluating every consumer of this input."""
        if self.text_functions:
            self.text_literals.constrain(self.script, self.text_functions, tables, self.parameters)

    def register_parameters(self, declarations: Mapping[str, ValueType]) -> None:
        for name, declared in declarations.items():
            if not isinstance(name, str) or len(name) < 2 or not name.startswith("$"):
                raise smt.SmtError("only external SQL parameter names beginning with '$' are modeled")
            is_list = declared.name in LIST_TYPES
            if (not (is_scalar_type(declared.name) or is_list)
                    or type(declared.nullable) is not bool or (is_list and declared.nullable)):
                raise smt.SmtError("query parameter requires an exact supported type and nullability")
            previous = self._parameter_types.get(name)
            if previous is not None:
                if previous != declared:
                    raise smt.SmtError(f"query parameter {name!r} has inconsistent declared types")
                continue
            if is_list:
                self.list_parameters[name] = ListParameter.create(self.script, name, declared.name)
                self._parameter_types[name] = declared
                continue
            if not supports_parameter(declared.name):
                raise smt.SmtError(f"{declared.name} query parameters require a separate input-domain audit")
            is_null = (
                self.script.fresh_constant(f"parameter:{name}:null", smt.BOOL)
                if declared.nullable else smt.FALSE
            )
            value = input_payload(self.script, f"parameter:{name}:value", declared.name)
            self.parameters[name] = Value(declared.name, is_null, value)
            self._parameter_types[name] = declared

    @property
    def uses_abstract_udf(self) -> bool:
        """A model may choose any of these functions, including whether Concat fails.

        Derive replay requirements from actual declarations. A fingerprint
        identifies shared applications but never fixes their interpretation.
        """
        return bool(self._opaque or self._checked_concat_failure)

    @property
    def uses_abstract_integral_average(self) -> bool:
        return self._integral_average is not None

    def integral_integer_average(
        self,
        count: smt.Term,
        minimum: smt.Term,
        maximum: smt.Term,
        source_type: str = "Int64",
        total: smt.Term | None = None,
    ) -> smt.Term:
        """Above two contributors only the root may round the integer total."""
        if self.binary64 is not None:
            lower = self.binary64.from_integer(minimum, source_type)
            upper = self.binary64.from_integer(maximum, source_type)
            pair = self.binary64.div(self.binary64.add(lower, upper), floating.literal_bits(0x4000000000000000))
            small = smt.ite(smt.eq(count, smt.ONE), lower.bits, pair.bits)
        else:
            if self._integral_average is None:
                self._integral_average = self.script.fresh_function(
                    "integral_integer_average_at_most_two", (smt.INT, smt.INT, smt.INT), smt.INT)
            small = self._integral_average(count, minimum, maximum)
        if total is None:
            return small

        # Use the same small-group carrier even when two plans have different
        # static bounds on the number of contributors.
        if self.binary64 is not None:
            numerator = self.binary64.from_integer(total, "Int64")
            denominator = self.binary64.from_integer(count, "Uint64")
            rounded = self.binary64.div(numerator, denominator).bits
        else:
            if self._rounded_average is None:
                self._rounded_average = self.script.fresh_function(
                    "rounded_integral_average", (smt.INT, smt.INT), smt.INT)
            rounded = self._rounded_average(total, count)
        return smt.ite(smt.lt(count, smt.int_value(3)), small, rounded)

    def evaluate(
        self,
        expression: Expr,
        row: RowValues,
        relational_values: Mapping[Expr, Value] | None = None,
    ) -> Value:
        bindings = _Bindings(relational_values) if relational_values else _EMPTY_BINDINGS
        return self._evaluate(expression, row, bindings)

    def _evaluate(self, expression: Expr, row: RowValues, bindings: _Bindings) -> Value:
        # The builder has checked shape, overloads and bindings already.
        # Dispatch an admitted operation through the same grammar as inference.
        try:
            handler = VALUE_HANDLERS[expression.kind]
        except KeyError as error:
            raise smt.SmtError(f"unknown expression kind {expression.kind!r}") from error
        return handler(self, expression, row, bindings)

    def _encode_input(self, expression: Expr, row: RowValues, bindings: _Bindings) -> Value:
        if expression.kind == "column":
            assert expression.column is not None
            return row[expression.column]

        if expression.kind == "parameter":
            assert expression.parameter is not None
            assert expression.result_type is not None and expression.nullable is not None
            self.register_parameters({
                expression.parameter: ValueType(expression.result_type, expression.nullable),
            })
            return self.parameters[expression.parameter]

        if expression.kind == "bound":
            assert expression.depth is not None and 0 <= expression.depth < len(bindings.stack)
            return bindings.stack[expression.depth]

        if expression.kind == "void":
            return Value(VOID, smt.FALSE, smt.FALSE)

        if expression.kind == "literal":
            assert expression.result_type is not None
            literal = self._literal(expression.result_type, expression.value)
            finite_abs_bound = None
            if decimal.is_type(expression.result_type):
                assert isinstance(expression.value, decimal.Literal)
                if expression.value.kind == decimal.FINITE:
                    assert expression.value.scaled is not None
                    finite_abs_bound = abs(expression.value.scaled)
                else:
                    finite_abs_bound = 0
            return Value(
                expression.result_type,
                smt.FALSE,
                literal,
                finite_abs_bound,
                max_text_bytes=len(expression.value.encode("utf-8")) if expression.result_type in {"String", "Utf8"} else None,
            )

        if expression.kind == "null":
            assert expression.result_type is not None
            return self.null(expression.result_type)
        raise smt.SmtError(f"unknown expression kind {expression.kind!r}")

    def _encode_logic(self, expression: Expr, row: RowValues, bindings: _Bindings) -> Value:
        if expression.kind == "not":
            argument = self._evaluate(expression.args[0], row, bindings)
            return Value(BOOL, argument.is_null, smt.not_(argument.value))

        if expression.kind == "exists":
            argument = self._evaluate(expression.args[0], row, bindings)
            return Value(BOOL, smt.FALSE, smt.not_(argument.is_null))

        if expression.kind in {"and", "or"}:
            arguments = tuple(
                self._evaluate(argument, row, bindings)
                for argument in expression.args
            )
            return self.conjunction(arguments) if expression.kind == "and" else self.disjunction(arguments)
        raise smt.SmtError(f"unknown expression kind {expression.kind!r}")

    def _encode_decimal_key_order(self, expression: Expr, row: RowValues, bindings: _Bindings) -> Value:
        left, right = (self._evaluate(arg, row, bindings) for arg in expression.args)
        if left.type != right.type or not decimal.is_type(left.type):
            raise smt.SmtError("expected Decimal operands of identical type")
        compare = decimal.column_key_less if expression.kind == "decimal_column_lt" else decimal.sort_less
        return Value(BOOL, smt.or_(left.is_null, right.is_null), compare(left.value, right.value))

    def _encode_comparison(self, expression: Expr, row: RowValues, bindings: _Bindings) -> Value:
        left = self._evaluate(expression.args[0], row, bindings)
        right = self._evaluate(expression.args[1], row, bindings)
        return self._comparison(
            expression.kind,
            left,
            right,
            null_safe=expression.kind == "eq" and expression.null_safe,
        )

    def _encode_membership(self, expression: Expr, row: RowValues, bindings: _Bindings) -> Value:
        if expression.kind == "in_parameter":
            if (expression.parameter is None or expression.parameter_type not in LIST_TYPES
                    or len(expression.args) != 1 or type(expression.ansi) is not bool):
                raise smt.SmtError("malformed IN parameter expression")
            self.register_parameters({expression.parameter: ValueType(expression.parameter_type, False)})
            lookup = self._evaluate(expression.args[0], row, bindings)
            if lookup.type != "String":
                raise smt.SmtError("IN parameter lookup must be String")
            self.script.register_string_term(lookup.value)
            parameter = self.list_parameters[expression.parameter]
            is_null, truth = parameter.contains(lookup.is_null, lookup.value, expression.ansi)
            return Value(BOOL, is_null, truth)

        if expression.kind == "in":
            lookup = self._evaluate(expression.args[0], row, bindings)
            items = tuple(
                self._evaluate(item, row, bindings)
                for item in expression.args[1:]
            )
            return self.disjunction(tuple(self.equal(lookup, item) for item in items))
        raise smt.SmtError(f"unknown expression kind {expression.kind!r}")

    def _encode_conditional(self, expression: Expr, row: RowValues, bindings: _Bindings) -> Value:
        if expression.kind == "if":
            assert expression.result_type is not None
            condition = self._evaluate(expression.args[0], row, bindings)
            then = self._evaluate(expression.args[1], row, bindings)
            otherwise = self._evaluate(expression.args[2], row, bindings)
            assert condition.type == BOOL
            assert then.type == otherwise.type == expression.result_type
            if ((isinstance(then.average_metadata, (DecimalAverageState, IntegralAverageState))
                 or isinstance(then.binary64_state, floating.AverageState)) and expression.args[0].kind == "literal"
                    and expression.args[0].value is True and expression.args[2].kind == "null"):
                return then
            if then.binary64_state is not None or otherwise.binary64_state is not None:
                raise smt.SmtError("scalar If cannot consume binary64 physical state")
            bound = (
                _selected_decimal_finite_abs_bound(then, otherwise)
                if decimal.is_type(expression.result_type)
                else None
            )
            # MiniKQL propagates a NULL optional condition without selecting a
            # branch.  Both branch terms are nevertheless safe to build because
            # the closed-world exporter admits only deterministic, total trees.
            return Value(
                expression.result_type,
                smt.or_(
                    condition.is_null,
                    smt.ite(condition.value, then.is_null, otherwise.is_null),
                ),
                smt.ite(condition.value, then.value, otherwise.value),
                bound,
                max_text_bytes=max_selected_text_bytes((then, otherwise)) if expression.result_type in {"String", "Utf8"} else None,
            )

        if expression.kind == "if_present":
            assert expression.result_type is not None
            optional = self._evaluate(expression.args[0], row, bindings)
            if optional.binary64_state is not None:
                raise smt.SmtError("scalar IfPresent cannot consume binary64 physical state")
            present_expression = expression.args[1]
            missing_expression = expression.args[2]
            if (
                expression.result_type == BOOL
                and expression.nullable is False
                and present_expression.kind == "bound"
                and present_expression.depth == 0
                and missing_expression.kind == "literal"
                and missing_expression.result_type == BOOL
                and missing_expression.nullable is False
                and type(missing_expression.value) is bool
            ):
                assert optional.type == BOOL
                value = (
                    smt.or_(optional.is_null, optional.value)
                    if missing_expression.value
                    else smt.and_(
                        smt.not_(optional.is_null),
                        optional.value,
                    )
                )
                return Value(BOOL, smt.FALSE, value)

            payload = Value(
                optional.type,
                smt.FALSE,
                optional.value,
                optional.decimal_finite_abs_bound,
                max_text_bytes=optional.max_text_bytes,
            )
            present = self._evaluate(present_expression, row, bindings.bind(payload))
            missing = self._evaluate(missing_expression, row, bindings)
            assert present.type == missing.type == expression.result_type
            if present.binary64_state is not None or missing.binary64_state is not None:
                raise smt.SmtError("scalar IfPresent cannot return binary64 physical state")
            bound = (
                _selected_decimal_finite_abs_bound(present, missing)
                if decimal.is_type(expression.result_type)
                else None
            )
            # The result is exactly one already-typed branch value.  Its domain
            # constraints and String rank therefore come from the branches;
            # registering the derived ite would only enlarge the String quotient.
            return Value(
                expression.result_type,
                smt.ite(optional.is_null, missing.is_null, present.is_null),
                smt.ite(optional.is_null, missing.value, present.value),
                bound,
                max_text_bytes=max_selected_text_bytes((present, missing)) if expression.result_type in {"String", "Utf8"} else None,
            )
        raise smt.SmtError(f"unknown expression kind {expression.kind!r}")

    def _encode_arithmetic(self, expression: Expr, row: RowValues, bindings: _Bindings) -> Value:
        assert expression.result_type is not None
        left = self._evaluate(expression.args[0], row, bindings)
        right = self._evaluate(expression.args[1], row, bindings)
        operand_is_null = smt.or_(left.is_null, right.is_null)
        if expression.result_type in MICROS_PER_UNIT:
            # MiniKQL computes in microseconds, checks the scaled result,
            # then truncates to the declared unit. A wrapped instant
            # cannot reenter the domain even at the Interval64 limits.
            output_type = expression.result_type
            lhs = smt.mul(left.value, smt.int_value(MICROS_PER_UNIT[left.type]))
            rhs = smt.mul(right.value, smt.int_value(MICROS_PER_UNIT[right.type]))
            micros = smt.add(lhs, rhs) if expression.kind == "add" else smt.sub(lhs, rhs)
            scaled_domain = microsecond_type(output_type)
            is_null = smt.or_(operand_is_null, smt.not_(date_domain(micros, scaled_domain)))
            divide = temporal.truncate if output_type in EXTENDED_TIME else smt.div
            return Value(output_type, is_null, divide(micros, MICROS_PER_UNIT[output_type]))
        if expression.result_type == DOUBLE:
            if self.binary64 is None:
                raise smt.SmtError("floating arithmetic requires explicit binary64 semantic mode")
            value = getattr(self.binary64, expression.kind)(self._binary64_value(left), self._binary64_value(right))
            return Value(DOUBLE, operand_is_null, value.bits)
        if decimal.is_type(expression.result_type):
            if expression.kind == "rem":
                result = decimal.remainder(left.value, right.value, expression.result_type, right.type)
                literal = right.value.atom if right.type in INTEGER_TYPES and right.value.operation == "int" else None
                divisor_bound = right.decimal_finite_abs_bound if right.type == expression.result_type else None
                bound = decimal.remainder_bound(expression.result_type, left.decimal_finite_abs_bound,
                                                divisor_bound, literal)
                return Value(expression.result_type, operand_is_null, result, bound)
            if expression.kind == "add":
                value = decimal.add(left.value, right.value, expression.result_type)
            elif expression.kind == "sub":
                value = decimal.subtract(left.value, right.value, expression.result_type)
            elif expression.kind == "mul":
                value = decimal.multiply(
                    left.value,
                    right.value,
                    expression.result_type,
                    right.type,
                )
            else:
                assert expression.kind == "div"
                value = self.arithmetic_proof.divide(
                    left.value,
                    right.value,
                    expression.result_type,
                    right.type,
                )
            if expression.kind in {"add", "sub"}:
                finite_abs_bound = decimal_additive_finite_abs_bound(
                    left.decimal_finite_abs_bound,
                    right.decimal_finite_abs_bound,
                    expression.result_type,
                )
            else:
                finite_abs_bound = decimal_integral_arithmetic_finite_abs_bound(
                    expression.kind,
                    left.decimal_finite_abs_bound,
                    right.type,
                    expression.result_type,
                )
            return Value(
                expression.result_type,
                operand_is_null,
                value,
                finite_abs_bound,
            )
        if expression.kind in {"div", "rem"}:
            value, arithmetic_is_null = _integer_division(
                expression.kind,
                smt.ite(left.is_null, smt.ZERO, left.value),
                smt.ite(right.is_null, smt.ZERO, right.value),
                expression.result_type,
            )
            is_null = smt.or_(operand_is_null, arithmetic_is_null)
            return Value(
                expression.result_type,
                is_null,
                smt.ite(is_null, smt.ZERO, value),
            )
        if expression.kind == "add":
            raw = smt.add(left.value, right.value)
        elif expression.kind == "sub":
            raw = smt.sub(left.value, right.value)
        elif expression.kind == "mul":
            raw = smt.mul(left.value, right.value)
        else:
            raise AssertionError(f"unknown integer arithmetic kind {expression.kind!r}")
        return Value(
            expression.result_type,
            operand_is_null,
            _wrap_integer(raw, expression.result_type),
        )

    def _encode_absolute(self, expression: Expr, row: RowValues, bindings: _Bindings) -> Value:
        argument = self._evaluate(expression.args[0], row, bindings)
        if expression.kind == "integer_abs":
            # SafeNeg preserves the minimum signed integer. Unsigned
            # arguments never enter the negative branch.
            minimum, _ = integer_bounds(argument.type)
            value = argument.value
            negate = smt.and_(smt.lt(smt.int_value(minimum), value), smt.lt(value, smt.ZERO))
            return Value(argument.type, argument.is_null, smt.ite(negate, smt.sub(smt.ZERO, value), value))

        if expression.kind == "decimal_abs":
            assert expression.result_type is not None
            assert argument.type == expression.result_type
            return Value(
                expression.result_type,
                argument.is_null,
                decimal.absolute(argument.value),
                argument.decimal_finite_abs_bound,
            )
        raise smt.SmtError(f"unknown expression kind {expression.kind!r}")

    def _encode_extremum(self, expression: Expr, row: RowValues, bindings: _Bindings) -> Value:
        left, right = (self._evaluate(arg, row, bindings) for arg in expression.args)
        return self._extremum(left, right, maximum=expression.kind == "greatest")

    def _encode_bitwise(self, expression: Expr, row: RowValues, bindings: _Bindings) -> Value:
        width = integer_width(expression.result_type)
        args = tuple(self._evaluate(arg, row, bindings) for arg in expression.args)
        operands = tuple(arg.value for arg in args)
        self.script.bit_operands.update(operands)
        payload = smt.unsigned_bits(expression.kind, width, *operands)
        return Value(expression.result_type, smt.or_(*(arg.is_null for arg in args)), payload)

    def _encode_conversion(self, expression: Expr, row: RowValues, bindings: _Bindings) -> Value:
        argument = self._evaluate(expression.args[0], row, bindings)
        if expression.kind == "cast_decimal":
            assert expression.result_type is not None
            if argument.type in INTEGER_TYPES:
                value = decimal.cast_integral(
                    argument.value,
                    argument.type,
                    expression.result_type,
                )
                finite_abs_bound = _integral_decimal_cast_finite_abs_bound(
                    argument.type,
                    expression.result_type,
                )
            else:
                value = decimal.cast_decimal(
                    argument.value,
                    argument.type,
                    expression.result_type,
                )
                finite_abs_bound = _decimal_cast_finite_abs_bound(
                    argument,
                    expression.result_type,
                )
            return Value(
                expression.result_type,
                argument.is_null,
                value,
                finite_abs_bound,
            )

        if expression.kind == "wrap_integral":
            return Value(expression.result_type, argument.is_null, _wrap_integer(argument.value, expression.result_type))

        if expression.kind in {"widen_integral", "utf8_bytes"}:
            return Value(expression.result_type, argument.is_null, argument.value, max_text_bytes=argument.max_text_bytes)

        if expression.kind == "decimal_to_int":
            dtype = decimal.parse_type(argument.type)
            # TProgramBuilder::ToIntegral first converts to zero scale, with
            # MiniKQL's ties-to-even rounding, then checks the target range.
            rounded = decimal.cast_decimal(argument.value, argument.type, f"Decimal({dtype.integral_digits},0)")
            missing = smt.or_(argument.is_null, smt.not_(integer_domain(rounded, expression.result_type)))
            return Value(expression.result_type, missing, smt.ite(missing, smt.ZERO, rounded))

        if expression.kind == "cast_integral":
            assert expression.result_type is not None and expression.nullable is True
            assert argument.type in INTEGER_TYPES
            in_range = integer_domain(argument.value, expression.result_type)
            is_null = smt.or_(argument.is_null, smt.not_(in_range))
            return Value(
                expression.result_type,
                is_null,
                smt.ite(is_null, default_payload(expression.result_type), argument.value),
            )
        raise smt.SmtError(f"unknown expression kind {expression.kind!r}")

    def _encode_product(self, expression: Expr, row: RowValues, bindings: _Bindings) -> Value:
        fields = products.parse_type(expression.result_type)
        assert fields
        values = (self._evaluate(arg, row, bindings) for arg in expression.args)
        return Value(expression.result_type, smt.FALSE, products.encode(fields, values))

    def _encode_pickle(self, expression: Expr, row: RowValues, bindings: _Bindings) -> Value:
        argument = self._evaluate(expression.args[0], row, bindings)
        if argument.type != expression.source_type:
            raise smt.SmtError("StablePickle source type disagrees with its argument")
        return Value("String", smt.FALSE, self._stable_pickle.encode(
            argument.type, argument.is_null, argument.value))

    def _encode_binary64(self, expression: Expr, row: RowValues, bindings: _Bindings) -> Value:
        if self.binary64 is None:
            raise smt.SmtError("floating scalar requires explicit binary64 semantic mode")
        if expression.kind in {"double_to_int", "float_to_int"}:
            argument = self._evaluate(expression.args[0], row, bindings)
            valid, whole = self.binary64.narrow_integer(self._floating_operand(argument), expression.result_type)
            return Value(expression.result_type, smt.or_(argument.is_null, smt.not_(valid)), whole)

        if expression.kind == "round_double":
            number, precision = [self._evaluate(a, row, bindings) for a in expression.args]
            value = self._binary64_value(number)
            shift = smt.ite(precision.is_null, smt.ZERO, precision.value)
            return Value(DOUBLE, number.is_null, self.binary64.round_decimal(value, shift).bits)

        argument = self._evaluate(expression.args[0], row, bindings)
        if expression.kind in {"cast_double", "cast_float"}:
            target = DOUBLE if expression.kind == "cast_double" else FLOAT
            if argument.type in FLOAT_TYPES:
                bits = self.binary64.convert_width(self._floating_operand(argument)).bits
            else:
                bits = self.arithmetic_proof.promote_integer(argument.value, argument.type, target)
            return Value(target, argument.is_null, bits)
        else:
            number = self._binary64_value(argument)
            if expression.kind == "is_nan_double":
                return Value(BOOL, argument.is_null, floating.is_nan(number))
            if expression.kind == "is_inf_double":
                return Value(BOOL, argument.is_null, floating.is_infinite(number))
            if expression.kind == "is_finite_double":
                return Value(BOOL, argument.is_null, floating.is_finite(number))
            if expression.kind == "negate_double":
                value = floating.negate(number)
            elif expression.kind == "abs_double":
                value = floating.absolute(number)
            elif expression.kind == "sqrt_double":
                value = self.binary64.sqrt(number)
            else:
                value = self.binary64.round_to_integer(expression.kind.removesuffix("_double"), number)
        return Value(DOUBLE, argument.is_null, value.bits)

    def _encode_temporal(self, expression: Expr, row: RowValues, bindings: _Bindings) -> Value:
        argument = self._evaluate(expression.args[0], row, bindings)
        if expression.kind in UTC_START:
            value = temporal.period_start(expression.kind, argument.type, argument.value)
            missing = smt.or_(argument.is_null, smt.lt(value, smt.ZERO))
            return Value(expression.result_type, missing, smt.ite(missing, smt.ZERO, value))
        if expression.kind == "int_to_utc":
            # SafeCast tests the original integer in the destination
            # units before any narrowing to the native storage width.
            valid = date_domain(argument.value, expression.result_type)
            missing = smt.or_(argument.is_null, smt.not_(valid))
            return Value(expression.result_type, missing, smt.ite(missing, smt.ZERO, argument.value))
        if expression.kind == "temporal_to_int":
            if temporal_int_fits(argument.type, expression.result_type):
                return Value(expression.result_type, argument.is_null, argument.value)
            missing = smt.or_(argument.is_null, smt.not_(integer_domain(argument.value, expression.result_type)))
            return Value(expression.result_type, missing, smt.ite(missing, smt.ZERO, argument.value))
        if expression.kind in FROM_UNITS:
            # DateTime2 TFromConverter checks the 64-bit product's domain.
            unit, _, result = FROM_UNITS[expression.kind]
            product = smt.mul(argument.value, smt.int_value(UNIT_MICROS[unit]))
            value = _wrap_integer(product, TEMPORAL_LAYOUTS[result])
            missing = smt.or_(argument.is_null, smt.not_(date_domain(value, result)))
            return Value(result, missing, smt.ite(missing, smt.ZERO, value))
        value = temporal.convert(expression.kind, argument.type, argument.value)
        if narrows_time(argument.type, expression.result_type):
            # Check the input instant before truncation. For example
            # Timestamp64(-1) cannot become the first ordinary Date.
            scaled = smt.mul(argument.value, smt.int_value(MICROS_PER_UNIT[argument.type]))
            valid = date_domain(scaled, microsecond_type(expression.result_type))
            return Value(expression.result_type, smt.or_(argument.is_null, smt.not_(valid)), value)
        return Value(expression.result_type, argument.is_null, value)

    def _encode_text(self, expression: Expr, row: RowValues, bindings: _Bindings) -> Value:
        # Byte content is outside the finite string-order quotient. Every
        # concrete implementation induces a shared deterministic function on
        # the observed ranks. Its unconstrained results suffice for UNSAT.
        args = [self._evaluate(arg, row, bindings) for arg in expression.args]
        name = expression.fingerprint
        terms = [arg.value for arg in args]
        max_bytes = None
        if name == "Size":
            return Value("Uint32", args[0].is_null, self._byte_length(args[0]))
        if name == "Unicode.GetLength":
            arg, = args
            count = text_facts.codepoints(self.script, self.text_functions, arg.value, arg.is_null)
            return Value("Uint64", arg.is_null, count)
        if name in {"Substring", "Unicode.Substring"}:
            text, offset, length = args
            limit = 2**64 - 1 if name == "Unicode.Substring" else 2**32 - 1
            start = smt.ite(offset.is_null, smt.ZERO, offset.value)
            size = smt.ite(length.is_null, smt.int_value(limit), length.value)
            part = text_facts.substring(self.script, self.text_functions, name, text.value, start, size, text.is_null)
            self.text_literals.record_slice(name, text.value, start, size)
            max_bytes = text.max_text_bytes
            if name == "Substring" and size.operation == "int":
                max_bytes = size.atom if max_bytes is None else min(size.atom, max_bytes)
            return Value(expression.result_type, text.is_null, part, max_text_bytes=max_bytes)
        if name == "FormatInteger":
            text = text_facts.format_integer(self.script, self.text_functions, args[0].value, args[0].is_null)
            return Value(expression.result_type, args[0].is_null, text, max_text_bytes=MAX_FORMATTED_INTEGER_BYTES)
        if name in FLOAT_FORMATS:
            text = text_facts.format_floating(self.script, self.text_functions, args[0].type, args[0].value)
            return Value(expression.result_type, args[0].is_null, text)
        if name in UTC_FORMAT_BYTES:
            arg, = args
            text = text_facts.format_utc(self.script, self.text_functions, arg.type, arg.value, arg.is_null)
            return Value(expression.result_type, arg.is_null, text, max_text_bytes=UTC_FORMAT_BYTES[name])
        if name == "ParseInteger":
            value, valid, minus = text_facts.integer_parts(self.script, self.text_functions, args[0].value)
            missing = smt.or_(args[0].is_null, smt.not_(valid), smt.not_(integer_domain(value, expression.result_type)))
            if expression.result_type.startswith("Uint"):
                missing = smt.or_(missing, minus)
            return Value(expression.result_type, missing, value)
        if name == "ValidateUtf8":
            if name not in self.text_functions:
                self.text_functions[name] = self.script.fresh_function(name, [smt.INT], smt.BOOL)
            missing = smt.or_(args[0].is_null, smt.not_(self.text_functions[name](*terms)))
            return Value("Utf8", missing, args[0].value, max_text_bytes=args[0].max_text_bytes)
        if name in ASCII_CASE or name in {"Unicode.Strip", "Unicode.ReplaceAll"}:
            max_bytes = args[0].max_text_bytes
            missing = args[0].is_null
        elif name in UNICODE_CASE:
            if args[0].is_null == smt.TRUE:
                return self.null(expression.result_type)
            # util/charset/wide.cpp maps one code point to one code point.
            # ASCII stays ASCII. Every other input uses >=2 bytes and its
            # output uses <=4 bytes. MiniKQL uses ui32 for string length.
            if args[0].max_text_bytes is None or 2 * args[0].max_text_bytes >= 2**32:
                raise smt.SmtError(f"{name} result size cannot be bounded by ui32")
            max_bytes = 2 * args[0].max_text_bytes
            missing = args[0].is_null
        elif name == "Concat":
            result, failure = self._concat(expression.result_type, *args)
            # This expression might be skipped or evaluated speculatively.
            # Only a mandatory result projection can observe its failure.
            if failure != smt.FALSE:
                if self.text_size_exclusions is None:
                    raise smt.SmtError("Concat may exceed the MiniKQL ui32 result length")
                self.text_size_exclusions[failure] = None
            return result
        elif name in {"ParseDate", "ParseTimestamp"}:
            if name == "ParseDate":
                self.text_literals.parsed_dates[terms[0]] = None
            valid = name + ":valid"
            if valid not in self.text_functions:
                self.text_functions[valid] = self.script.fresh_function(valid, [smt.INT], smt.BOOL)
            missing = smt.or_(args[0].is_null, smt.not_(self.text_functions[valid](*terms)))
        else:
            missing = smt.or_(*(a.is_null for a in args))
        if name not in self.text_functions:
            self.text_functions[name] = self.script.fresh_function(f"byte_text:{name}", [smt.INT] * len(terms),
                                                                   smt_sort(expression.result_type))
        result = self.text_functions[name](*terms)
        if len(terms) == 2:
            self.text_literals.predicates.record(name, terms[0], expression.args[1].value)
        if name in TOTAL_TEXT_PREDICATES:
            # RE2 predicates and the simple ILIKE kernels return false on NULL.
            return Value(BOOL, smt.FALSE, smt.and_(smt.not_(missing), result))
        if expression.result_type in {"String", "Utf8"}:
            self.script.register_string_term(result)
            if name in (*ASCII_CASE, *UNICODE_CASE, "Unicode.Strip", "Unicode.ReplaceAll"):
                self.text_literals.record_transform(name, terms[0], *(a.value for a in expression.args[1:]))
            if name in ASCII_CASE:
                length = text_facts.length_function(self.script, self.text_functions)
                self.script.assert_choice_invariant(smt.or_(missing, smt.eq(length(result), length(terms[0]))))
            elif name in {"Unicode.Strip", "Unicode.ReplaceAll"}:
                length = text_facts.length_function(self.script, self.text_functions)
                grows = smt.lt(length(terms[0]), length(result))
                self.script.assert_choice_invariant(smt.or_(missing, smt.not_(grows)))
                if name == "Unicode.ReplaceAll":
                    # SubstGlobal skips an empty pattern. Substituting
                    # identical bytes is also an identity on every input.
                    text, pattern, replacement = terms
                    same = smt.or_(smt.eq(pattern, self.script.string_atom("")), smt.eq(pattern, replacement))
                    self.script.assert_choice_invariant(smt.or_(missing, smt.not_(same), smt.eq(result, text)))
        elif expression.result_type in DATE_TIME_BOUNDS:
            self.script.assert_choice_invariant(smt.or_(missing, date_domain(result, expression.result_type)))
        return Value(expression.result_type, missing, result, max_text_bytes=max_bytes)

    def _encode_window(self, expression: Expr, row: RowValues, bindings: _Bindings) -> Value:
        try:
            return bindings.windows[expression]
        except KeyError as error:
            raise AssertionError(
                f"{expression.kind} requires its enclosing Project relation"
            ) from error

    def _encode_opaque(self, expression: Expr, row: RowValues, bindings: _Bindings) -> Value:
        application = self._opaque_application(expression, row, bindings)
        assert expression.fingerprint is not None
        assert expression.result_type is not None
        assert expression.nullable is not None
        functions = self._opaque.get(application.key)
        if functions is None:
            functions = _OpaqueFunctions(
                is_null=(
                    self.script.fresh_function(
                        f"opaque_null:{expression.fingerprint}",
                        application.sorts,
                        smt.BOOL,
                    )
                    if expression.nullable
                    else None
                ),
                value=self.script.fresh_function(
                    f"opaque_value:{expression.fingerprint}",
                    application.sorts,
                    smt_sort(expression.result_type),
                ),
            )
            self._opaque[application.key] = functions
        result = Value(
            expression.result_type,
            (
                functions.is_null(*application.arguments)
                if functions.is_null is not None
                else smt.FALSE
            ),
            functions.value(*application.arguments),
        )
        kind = scalar_kind(result.type)
        if kind is ScalarKind.TEXT:
            self.script.register_string_term(result.value)
        elif (domain := _numeric_domain(result.value, result.type, kind)) is not None:
            self.script.assert_choice_invariant(smt.or_(result.is_null, domain))
        elif kind is ScalarKind.DOUBLE and self.binary64 is not None:
            # Passive Double functions are identity tokens. Only explicit
            # binary64 mode constrains their results to IEEE payloads.
            self.binary64.from_bits(result.value)
        return result

    def result_concat(self, expression: Expr, row: RowValues) -> tuple[Value, smt.Term]:
        """Evaluate one directly observed Concat and return its query error."""
        assert expression.kind == "text_call" and expression.fingerprint == "Concat"
        # Demand does not propagate through argument evaluation.
        return self._concat(expression.result_type, *(self.evaluate(arg, row) for arg in expression.args))

    def _concat(self, result_type: str, left: Value, right: Value) -> tuple[Value, smt.Term]:
        missing = smt.or_(left.is_null, right.is_null)
        if missing == smt.TRUE:
            return self.null(result_type), smt.FALSE
        limit = 2**32 - 1
        maximum = sum(limit if v.max_text_bytes is None else v.max_text_bytes for v in (left, right))
        overflow = smt.FALSE
        if maximum > limit:
            # MiniKQL CheckedSum widens the operands before the addition.
            total = smt.add(self._byte_length(left), self._byte_length(right))
            overflow = smt.lt(smt.int_value(limit), total)
        result = text_facts.concat(self.script, self.text_functions, left.value, right.value,
                                   smt.or_(missing, overflow))
        value = Value(result_type, missing, result, max_text_bytes=min(maximum, limit))
        return value, smt.and_(smt.not_(missing), overflow)

    def _byte_length(self, value: Value) -> smt.Term:
        length = text_facts.length_function(self.script, self.text_functions)
        size = length(value.value)
        bound = smt.int_value(2**32 - 1 if value.max_text_bytes is None else value.max_text_bytes)
        return smt.ite(smt.lt(size, smt.ZERO), smt.ZERO, smt.ite(smt.lt(bound, size), bound, size))

    def null(self, scalar_type: str) -> Value:
        return Value(
            scalar_type,
            smt.TRUE,
            default_payload(scalar_type),
            0 if decimal.is_type(scalar_type) else None,
        )

    @staticmethod
    def is_true(value: Value) -> smt.Term:
        assert value.type == BOOL
        return smt.and_(smt.not_(value.is_null), value.value)

    def membership_equal(self, left: Value, right: Value, *, mark: bool = False, equal_nan: bool = False) -> Value:
        """IN uses scalar equality. A floating join key also matches NaN peers."""
        slots = comparison_slots(left.type, right.type)
        if slots is None or self.binary64 is None and FLOAT_TYPES.intersection(slots):
            raise smt.SmtError("unsupported IN comparison")

        def convert(value: Value, target: str) -> Value:
            if value.type in FLOAT_TYPES:
                self.membership_floats.add((value.value, value.type))
            if value.type == target:
                return value
            if target in FLOAT_TYPES:
                bits = self.arithmetic_proof.promote_integer(value.value, value.type, target)
            else:
                bits = temporal.convert(f"to_{target.lower()}", value.type, value.value)
            return Value(target, value.is_null, bits)

        a, b = convert(left, slots[0]), convert(right, slots[1])
        if mark and a.type in FLOAT_TYPES:
            matched = floating.aggregate_equal(self._floating_operand(a), self._floating_operand(b))
            return Value(BOOL, smt.or_(a.is_null, b.is_null), matched)
        return self.equal(a, b, equal_nan=equal_nan)

    def equal(self, left: Value, right: Value, *, equal_nan: bool = False, null_safe: bool = False) -> Value:
        """SQL equality, NULL-safe equality or packed Decimal key equality."""

        if equal_nan:
            assert not null_safe and decimal.is_type(left.type) and decimal.is_type(right.type)
            a, b = decimal.align(left.value, left.type, right.value, right.type)
            return Value(BOOL, smt.or_(left.is_null, right.is_null), smt.eq(a, b))
        return self._comparison("eq", left, right, null_safe=null_safe)

    def aggregate_equal(self, left: Value, right: Value) -> smt.Term:
        """Return MiniKQL aggregate equality for two non-NULL values.

        Decimal NaN has a single code. Double has many NaN payloads and
        two encodings of zero. Result comparisons still observe exact bits.
        """

        assert left.type == right.type
        if left.type in FLOAT_TYPES:
            return floating.aggregate_equal(floating.operand(left.type, left.value), floating.operand(right.type, right.value))
        if left.type in STRING_TYPES:
            known = self.script.known_string_atom_equality(left.value, right.value)
            if known is not None:
                return known
        return smt.eq(left.value, right.value)

    def same_group(self, left: Value, right: Value) -> smt.Term:
        return self.nullable_equal(left, right, self.aggregate_equal(left, right))

    @staticmethod
    def not_distinct(left: Value, right: Value) -> smt.Term:
        return Encoder.nullable_equal(left, right, smt.eq(left.value, right.value))

    @staticmethod
    def nullable_equal(left: Value, right: Value, present_equal: smt.Term) -> smt.Term:
        """Two NULLs are peers. Apply the caller's equality to present values only."""
        assert left.type == right.type
        return smt.or_(
            smt.and_(left.is_null, right.is_null),
            smt.and_(smt.not_(left.is_null), smt.not_(right.is_null), present_equal),
        )

    def checked_concat_failure(
        self,
        expression: Expr,
        row: RowValues,
    ) -> smt.Term:
        """Return the shared arbitrary failure predicate for one audited Concat."""

        assert expression.kind == "checked_concat"
        assert expression.fingerprint is not None
        assert expression.result_type in {"String", "Utf8"}
        assert expression.nullable is False
        application = self._opaque_application(expression, row, _EMPTY_BINDINGS)
        function = self._checked_concat_failure.get(application.key)
        if function is None:
            function = self.script.fresh_function(
                f"checked_concat_failure:{expression.fingerprint}",
                application.sorts,
                smt.BOOL,
            )
            self._checked_concat_failure[application.key] = function
        return function(*application.arguments)

    def _opaque_application(self, expression: Expr, row: RowValues, bindings: _Bindings) -> _OpaqueApplication:
        """Canonical shared identity and arguments for every opaque UF."""

        assert expression.fingerprint is not None
        assert expression.result_type is not None
        assert expression.nullable is not None
        arguments = tuple(
            self._evaluate(argument, row, bindings)
            for argument in expression.args
        )
        return _OpaqueApplication(
            key=(
                expression.fingerprint,
                expression.result_type,
                expression.nullable,
                tuple(argument.type for argument in arguments),
            ),
            sorts=tuple(
                sort
                for argument in arguments
                for sort in (smt.BOOL, smt_sort(argument.type))
            ),
            arguments=tuple(
                term
                for argument in arguments
                for term in (
                    argument.is_null,
                    smt.ite(
                        argument.is_null,
                        default_payload(argument.type),
                        argument.value,
                    ),
                )
            ),
        )

    def _literal(
        self,
        scalar_type: str,
        value: bool | int | str | decimal.Literal | None,
    ) -> smt.Term:
        if scalar_type == DOUBLE:
            if self.binary64 is None:
                raise smt.SmtError("Double literal requires explicit binary64 semantic mode")
            return floating.literal_bits(value).bits
        if scalar_type == FLOAT:
            if self.binary64 is None or type(value) is not int or not 0 <= value < 1 << 32:
                raise smt.SmtError("Float literal requires explicit binary64 mode and a 32-bit payload")
            return smt.int_value(value)
        if scalar_type == "Date" and len(self.text_literals.days) < 6:
            # Seed concrete parser inputs only if this comparison also
            # contains a byte-to-Date conversion.
            assert type(value) is int
            self.text_literals.days.add(value)
        if scalar_type in STRING_TYPES:
            assert isinstance(value, str)
            return self.script.string_atom(value)
        if decimal.is_type(scalar_type):
            assert isinstance(value, decimal.Literal)
            return smt.int_value(decimal.literal_code(value, scalar_type))
        return _literal(scalar_type, value)

    def _extremum(self, left: Value, right: Value, *, maximum: bool) -> Value:
        """Strict scalar Min or Max. Both operands already have the common type."""
        dtype = left.type
        x, y = left.value, right.value
        if dtype == DOUBLE:
            if self.binary64 is None:
                raise smt.SmtError("Double extrema require explicit binary64 mode")
            value = self.binary64.scalar_extremum(
                self._binary64_value(left), self._binary64_value(right), maximum=maximum).bits
        elif dtype == BOOL:
            value = smt.or_(x, y) if maximum else smt.and_(x, y)
        else:
            # Strings use their byte-order ranks. Decimal coefficients have
            # equal scales and ordered infinities. Either Min or Max prefers
            # a comparable operand over Decimal NaN.
            value = smt.ite(smt.lt(y, x) if maximum else smt.lt(x, y), x, y)
            if decimal.is_type(dtype):
                nan = smt.int_value(decimal.NAN)
                value = smt.ite(smt.eq(x, nan), y, smt.ite(smt.eq(y, nan), x, value))
        limit = max_selected_text_bytes((left, right)) if dtype in {"String", "Utf8"} else None
        return Value(dtype, smt.or_(left.is_null, right.is_null), value, max_text_bytes=limit)

    def _comparison(
        self,
        kind: str,
        left: Value,
        right: Value,
        null_safe: bool,
    ) -> Value:
        if self.binary64 is not None and left.type in FLOAT_TYPES and right.type in FLOAT_TYPES:
            lhs, rhs = self._floating_operand(left), self._floating_operand(right)
            if null_safe:
                same = smt.ite(left.is_null, right.is_null,
                               smt.and_(smt.not_(right.is_null), floating.aggregate_equal(lhs, rhs)))
                return Value(BOOL, smt.FALSE, same)
            if kind == "eq":
                compared = self._floating_equal(lhs, rhs)
            elif kind in {"lt", "lte"}:
                compared = floating.less(lhs, rhs)
            else:
                compared = floating.less(rhs, lhs)
            if kind in {"lte", "gte"}:
                compared = smt.or_(floating.equal(lhs, rhs), compared)
            return Value(BOOL, smt.or_(left.is_null, right.is_null), compared)
        if not null_safe and (fields := products.parse_type(left.type)):
            assert left.type == right.type and kind == "eq"
            unknown, value = products.equality(fields, left.value, right.value)
            return Value(BOOL, smt.or_(left.is_null, right.is_null, unknown), value)
        decimal_operands = decimal.is_type(left.type) or decimal.is_type(right.type)
        left_value, right_value = (
            decimal.align(left.value, left.type, right.value, right.type)
            if decimal_operands
            else (left.value, right.value)
        )
        known_equality = (
            self.script.known_string_atom_equality(left_value, right_value)
            if (
                kind == "eq"
                and left.type in STRING_TYPES
                and right.type in STRING_TYPES
            )
            else None
        )

        if null_safe:
            value_equality = (
                known_equality
                if known_equality is not None
                else smt.eq(left_value, right_value)
            )
            return Value(
                BOOL,
                smt.FALSE,
                smt.or_(
                    smt.and_(left.is_null, right.is_null),
                    smt.and_(
                        smt.not_(left.is_null),
                        smt.not_(right.is_null),
                        value_equality,
                    ),
                ),
            )

        if decimal_operands:
            comparison = decimal.compare(kind, left_value, right_value)
        elif kind == "eq":
            comparison = (
                known_equality
                if known_equality is not None
                else smt.eq(left_value, right_value)
            )
        else:
            assert kind in ("lt", "lte", "gt", "gte")
            less = smt.bool_lt if left.type == BOOL else smt.scalar_lt
            if kind in ("gt", "lte"):
                left_value, right_value = right_value, left_value
            comparison = less(left_value, right_value)
            if kind in ("lte", "gte"):
                comparison = smt.not_(comparison)
        return Value(BOOL, smt.or_(left.is_null, right.is_null), comparison)

    def _floating_operand(self, value: Value) -> floating.Operand:
        if value.type == FLOAT:
            return floating.Binary32(value.value)
        return self._binary64_value(value)

    def _binary64_value(self, value: Value) -> floating.Binary64:
        if self.binary64 is None or value.type != DOUBLE:
            raise smt.SmtError("binary64 operation requires Double in explicit floating mode")
        if value.binary64_state is not None or isinstance(value.average_metadata, (DecimalAverageState, IntegralAverageState)):
            raise smt.SmtError("binary64 scalar operation cannot consume physical aggregate state")
        # In this mode every admitted Double producer establishes bit bounds;
        # selection and transport preserve them. Only external opaque producers
        # need from_bits admission, not every subsequent scalar read of a DAG.
        return floating.Binary64(value.value)

    @staticmethod
    def conjunction(arguments: tuple[Value, ...]) -> Value:
        false = smt.or_(
            *(smt.and_(smt.not_(argument.is_null), smt.not_(argument.value)) for argument in arguments)
        )
        true = smt.and_(
            *(smt.and_(smt.not_(argument.is_null), argument.value) for argument in arguments)
        )
        return Value(BOOL, smt.not_(smt.or_(false, true)), true)

    @staticmethod
    def disjunction(arguments: tuple[Value, ...]) -> Value:
        true = smt.or_(
            *(smt.and_(smt.not_(argument.is_null), argument.value) for argument in arguments)
        )
        false = smt.and_(
            *(smt.and_(smt.not_(argument.is_null), smt.not_(argument.value)) for argument in arguments)
        )
        return Value(BOOL, smt.not_(smt.or_(true, false)), true)


VALUE_HANDLERS: Mapping[str, Callable[[Encoder, Expr, RowValues, _Bindings], Value]] = bind_handlers({
    Rule.INPUT: Encoder._encode_input,
    Rule.LOGIC: Encoder._encode_logic,
    Rule.COMPARISON: Encoder._encode_comparison,
    Rule.DECIMAL_KEY_ORDER: Encoder._encode_decimal_key_order,
    Rule.MEMBERSHIP: Encoder._encode_membership,
    Rule.CONDITIONAL: Encoder._encode_conditional,
    Rule.ARITHMETIC: Encoder._encode_arithmetic,
    Rule.ABSOLUTE: Encoder._encode_absolute,
    Rule.EXTREMUM: Encoder._encode_extremum,
    Rule.BITWISE: Encoder._encode_bitwise,
    Rule.CONVERSION: Encoder._encode_conversion,
    Rule.PICKLE: Encoder._encode_pickle,
    Rule.PRODUCT: Encoder._encode_product,
    Rule.BINARY64: Encoder._encode_binary64,
    Rule.TEMPORAL: Encoder._encode_temporal,
    Rule.TEXT: Encoder._encode_text,
    Rule.WINDOW: Encoder._encode_window,
    Rule.OPAQUE: Encoder._encode_opaque,
})


def _literal(scalar_type: str, value: bool | int | str | None) -> smt.Term:
    if scalar_type == BOOL:
        assert isinstance(value, bool)
        return smt.bool_value(value)
    if scalar_type in INTEGER_TYPES or scalar_type in DATE_TIME_BOUNDS:
        assert isinstance(value, int) and not isinstance(value, bool)
        return smt.int_value(value)
    raise AssertionError(f"unknown scalar type {scalar_type!r}")


def default_payload(scalar_type: str) -> smt.Term:
    return smt.FALSE if smt_sort(scalar_type) == smt.BOOL else smt.ZERO


def _selected_decimal_finite_abs_bound(
    present: Value,
    missing: Value,
) -> int | None:
    """Conservatively bound either branch when both bounds are known."""

    if (
        present.decimal_finite_abs_bound is None
        or missing.decimal_finite_abs_bound is None
    ):
        return None
    return max(
        present.decimal_finite_abs_bound,
        missing.decimal_finite_abs_bound,
    )


def decimal_additive_finite_abs_bound(
    left: int | None,
    right: int | None,
    result_type: str,
) -> int | None:
    """Bound every finite Decimal add/sub result from bounded operands."""

    if left is None or right is None:
        return None
    decimal_type = decimal.parse_type(result_type)
    assert decimal_type is not None
    return min(
        10**decimal_type.precision - 1,
        left + right,
    )


def decimal_integral_arithmetic_finite_abs_bound(
    kind: str,
    left: int | None,
    right_type: str | None,
    result_type: str,
) -> int | None:
    """Bound finite Decimal products and quotients with an integral right side."""

    if left is None or right_type not in INTEGER_TYPES:
        return None
    if kind == "div":
        # Every nonzero integral divisor has absolute value at least one.
        # Rounded division therefore cannot increase the coefficient's
        # magnitude.  A zero divisor and a special left operand produce only
        # Decimal specials, outside the finite-bound contract.
        return left

    assert kind == "mul"
    right_bounds = integer_bounds(right_type)
    decimal_type = decimal.parse_type(result_type)
    assert right_bounds is not None and decimal_type is not None
    right_lower, right_upper = right_bounds
    right_abs_bound = max(abs(right_lower), abs(right_upper - 1))
    return min(
        10**decimal_type.precision - 1,
        left * right_abs_bound,
    )


def _integral_decimal_cast_finite_abs_bound(
    source_type: str,
    result_type: str,
) -> int:
    """Return the tight finite bound for a saturating integral Decimal cast."""

    source_bounds = integer_bounds(source_type)
    decimal_type = decimal.parse_type(result_type)
    assert source_bounds is not None and decimal_type is not None
    source_lower, source_upper = source_bounds
    source_abs_bound = max(abs(source_lower), abs(source_upper - 1))
    scale = 10**decimal_type.scale
    max_finite_coefficient = 10**decimal_type.precision - 1
    max_finite_source = max_finite_coefficient // scale
    return min(source_abs_bound, max_finite_source) * scale


def _decimal_cast_finite_abs_bound(
    argument: Value,
    result_type: str,
) -> int:
    """Return the exact finite-result bound for an admitted Decimal cast."""

    source = decimal.parse_type(argument.type)
    result = decimal.parse_type(result_type)
    assert source is not None and result is not None
    source_bound = (
        argument.decimal_finite_abs_bound
        if argument.decimal_finite_abs_bound is not None
        else 10**source.precision - 1
    )
    if result.integral_digits < source.integral_digits and result.scale != source.scale:
        # Match the runtime's source-scale narrowing before any rescaling.
        precision = result.integral_digits + source.scale
        source_bound = min(source_bound, 10**precision - 1)
    if source.scale < result.scale:
        source_bound *= 10**(result.scale - source.scale)
    elif source.scale > result.scale:
        divisor = 10**(source.scale - result.scale)
        quotient, remainder = divmod(source_bound, divisor)
        source_bound = quotient + int(
            2 * remainder > divisor
            or (2 * remainder == divisor and quotient % 2 == 1)
        )
    return min(source_bound, 10**result.precision - 1)


def _wrap_integer(value: smt.Term, scalar_type: str) -> smt.Term:
    """Return the canonical value after fixed-width two's-complement wrap."""

    width = integer_width(scalar_type)
    assert width is not None
    modulus = 1 << width
    if scalar_type.startswith("Uint"):
        return smt.mod(value, modulus)
    sign = 1 << (width - 1)
    return smt.sub(
        smt.mod(smt.add(value, smt.int_value(sign)), modulus),
        smt.int_value(sign),
    )


def _integer_division(
    kind: str,
    left: smt.Term,
    right: smt.Term,
    scalar_type: str,
) -> tuple[smt.Term, smt.Term]:
    """MiniKQL fixed-width integral quotient or remainder with the same NULL guard.

    C++ and MiniKQL truncate toward zero. Divide nonnegative magnitudes and
    restore the quotient sign or the dividend sign for a remainder. Replacing an invalid
    zero denominator by one prevents SMT's totalized zero-division value from
    leaking into any observable branch. Callers canonicalize NULL payloads to
    zero; snapshot domain constraints bound every remaining present operand.
    """

    bounds = integer_bounds(scalar_type)
    assert bounds is not None
    signed = scalar_type.startswith("Int")
    right_is_zero = smt.eq(right, smt.ZERO)
    overflow = (
        smt.and_(
            smt.eq(left, smt.int_value(bounds[0])),
            smt.eq(right, smt.int_value(-1)),
        )
        if signed
        else smt.FALSE
    )

    if signed:
        left_negative = smt.lt(left, smt.ZERO)
        right_negative = smt.lt(right, smt.ZERO)
        left_magnitude = smt.ite(
            left_negative,
            smt.sub(smt.ZERO, left),
            left,
        )
        right_magnitude = smt.ite(
            right_negative,
            smt.sub(smt.ZERO, right),
            right,
        )
    else:
        left_negative = smt.FALSE
        right_negative = smt.FALSE
        left_magnitude = left
        right_magnitude = right

    safe_denominator = smt.ite(
        right_is_zero,
        smt.ONE,
        right_magnitude,
    )
    if kind == "rem":
        magnitude = smt.mod_nonnegative_by_positive(left_magnitude, safe_denominator)
        negative = left_negative
    else:
        assert kind == "div"
        magnitude = smt.div_nonnegative_by_positive(left_magnitude, safe_denominator)
        negative = smt.not_(smt.eq(left_negative, right_negative))
    result = smt.ite(negative, smt.sub(smt.ZERO, magnitude), magnitude)
    return result, smt.or_(right_is_zero, overflow)
