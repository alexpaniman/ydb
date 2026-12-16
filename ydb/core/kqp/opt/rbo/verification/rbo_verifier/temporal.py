"""Exact unit conversion for instants and durations, and ordinary UTC calendar fields."""

from . import smt
from .smt import Term, int_value as number
from .types import EXTENDED_TIME, MICROS_PER_UNIT, TEMPORAL_CASTS, TO_UNITS, UNIT_MICROS


def _calendar(days: Term, field: str) -> Term:
    """Split an epoch day in 1970..2105 using March-based four-year cycles."""
    weekday = smt.add(smt.mod(smt.add(days, number(3)), 7), smt.ONE)  # Monday = 1
    if field == "utc_weekday":
        return weekday
    if field == "utc_iso_week":
        # A week's Thursday always belongs to its ISO week-year.
        thursday = smt.add(days, smt.sub(number(4), weekday))
        ordinal = _calendar(thursday, "utc_ordinal")
        return smt.add(smt.div(smt.sub(ordinal, smt.ONE), 7), smt.ONE)

    # 1970-01-01 is day 671 from 1968-03-01. Insert the skipped leap day
    # starting on 2100-03-01, the only missing one in this range.
    shifted = smt.add(days, smt.ite(smt.lt(days, number(47541)), number(671), number(672)))
    cycle = smt.div(shifted, 1461)
    remainder = smt.mod(shifted, 1461)
    # The first three years have 365 days. The last can have a Feb 29.
    index = smt.div(smt.add(smt.mul(remainder, number(4)), number(3)), 1461)
    year = smt.add(number(1968), smt.mul(cycle, number(4)), index)
    day = smt.sub(remainder, smt.mul(index, number(365)))
    jan_feb = smt.lt(number(305), day)
    if field == "utc_year":
        return smt.ite(jan_feb, smt.add(year, smt.ONE), year)
    if field in {"utc_ordinal", "utc_week"}:
        leap = smt.and_(smt.eq(index, smt.ZERO), smt.not_(smt.eq(year, number(2100))))
        ordinal = smt.ite(jan_feb, smt.sub(day, number(305)),
                          smt.add(day, smt.ite(leap, number(61), number(60))))
        if field == "utc_ordinal":
            return ordinal
        # TDateTable starts week 1 on Jan 1 and increments each Monday.
        return smt.add(smt.div(smt.add(smt.sub(ordinal, weekday), number(6)), 7), smt.ONE)

    # March..July and August..December each span 153 days. Month m,
    # numbered from March, starts on floor((153*m+2)/5).
    month = smt.div(smt.add(smt.mul(day, number(5)), number(2)), 153)
    if field == "utc_month":
        return smt.ite(jan_feb, smt.sub(month, number(9)), smt.add(month, number(3)))
    assert field == "utc_day"
    start = smt.div(smt.add(smt.mul(month, number(153)), number(2)), 5)
    return smt.add(smt.sub(day, start), smt.ONE)


_CLOCK = {
    "utc_hour": (3_600_000_000, 24), "utc_minute": (60_000_000, 60), "utc_second": (1_000_000, 60),
    "utc_millisecond": (1000, 1000), "utc_microsecond": (1, 1_000_000),
}


def period_start(kind: str, source: str, value: Term) -> Term:
    """UTC midnight in microseconds. The first Monday can precede the epoch."""
    day = convert("to_date", source, value)
    if kind == "utc_start_day":
        start = day
    elif kind == "utc_start_week":
        start = smt.sub(day, smt.sub(_calendar(day, "utc_weekday"), smt.ONE))
    elif kind == "utc_start_month":
        start = smt.sub(day, smt.sub(_calendar(day, "utc_day"), smt.ONE))
    else:
        start = smt.sub(day, smt.sub(_calendar(day, "utc_ordinal"), smt.ONE))
        if kind == "utc_start_quarter":
            month = _calendar(day, "utc_month")
            year = _calendar(day, "utc_year")
            leap = smt.and_(smt.eq(smt.mod(year, 4), smt.ZERO), smt.not_(smt.eq(year, number(2100))))
            offset = smt.ite(smt.lt(month, number(7)), number(90),
                             smt.ite(smt.lt(month, number(10)), number(181), number(273)))
            after_march = smt.add(start, offset, smt.ite(leap, smt.ONE, smt.ZERO))
            start = smt.ite(smt.lt(month, number(4)), start, after_march)
        else:
            assert kind == "utc_start_year"
    return smt.mul(start, number(MICROS_PER_UNIT["Date"]))


def truncate(value: Term, divisor: int) -> Term:
    """Signed MiniKQL division rounds toward zero, SMT div rounds down."""
    if divisor == 1:
        return value
    return smt.ite(smt.lt(value, smt.ZERO),
                   smt.sub(smt.ZERO, smt.div(smt.sub(smt.ZERO, value), divisor)), smt.div(value, divisor))


def _rescale(value: Term, old: int, new: int) -> Term:
    if old == new:
        return value
    return smt.mul(value, number(old // new)) if old > new else smt.div(value, new // old)


def convert(kind: str, source: str, value: Term) -> Term:
    """Exact total projections. An interval's unit count truncates toward zero."""
    unit = MICROS_PER_UNIT[source]
    if kind in TEMPORAL_CASTS:
        target = MICROS_PER_UNIT[TEMPORAL_CASTS[kind]]
        if source in EXTENDED_TIME and unit < target:
            return truncate(value, target // unit)
        return _rescale(value, unit, target)
    if kind in TO_UNITS:
        divisor = UNIT_MICROS[TO_UNITS[kind]]
        if source == "Interval":
            return truncate(value, divisor)
        return _rescale(value, unit, divisor)
    if kind in _CLOCK:
        divisor, modulus = _CLOCK[kind]
        if unit >= divisor * modulus:
            return smt.ZERO
        return smt.mod(_rescale(value, unit, divisor), modulus)
    return _calendar(_rescale(value, unit, MICROS_PER_UNIT["Date"]), kind)
