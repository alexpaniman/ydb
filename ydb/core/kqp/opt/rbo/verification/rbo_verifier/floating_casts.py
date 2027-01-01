"""Bit-exact IEEE format conversions using linear integer operations.

Inputs are admitted payloads. Callers handle NULL and choose how to
represent a NaN payload when its width changes.
"""

from . import smt
from .types import FLOAT, FLOAT_WIDTHS, integer_bounds


def from_integer(value: smt.Term, source: str, target: str) -> smt.Term:
    """Round an integer directly to nearest, breaking ties to even.

    Every nonzero 64-bit integer produces a finite normal value in
    either destination. Going through binary64 first can round a
    64-bit integer twice and give the wrong binary32 low bit.
    """
    bounds = integer_bounds(source)
    if bounds is None or target not in FLOAT_WIDTHS:
        raise smt.SmtError("expected an integral source and floating destination")
    fraction, bias = (23, 127) if target == FLOAT else (52, 1023)
    negative = smt.lt(value, smt.ZERO) if bounds[0] < 0 else smt.FALSE
    magnitude = smt.ite(negative, smt.sub(smt.ZERO, value), value)
    # Normalize into [2^63, 2^64) while retaining the original exponent.
    # This six-step circuit uses only shifts by known constants.
    exponent = smt.int_value(63)
    for step in (32, 16, 8, 4, 2, 1):
        move = smt.lt(magnitude, smt.int_value(1 << (64 - step)))
        magnitude = smt.ite(move, smt.mul(magnitude, smt.int_value(1 << step)), magnitude)
        exponent = smt.ite(move, smt.sub(exponent, smt.int_value(step)), exponent)
    # The leading one contributes one exponent unit. Adding the rounded
    # significand directly also handles a carry into the next binade.
    prefix = smt.mul(smt.add(exponent, smt.int_value(bias - 1)), smt.int_value(1 << fraction))
    rounded = smt.round_divide(magnitude, 1 << (63 - fraction))
    sign = smt.ite(negative, smt.int_value(1 << (FLOAT_WIDTHS[target] - 1)), smt.ZERO)
    return smt.ite(smt.eq(value, smt.ZERO), smt.ZERO, smt.add(sign, prefix, rounded))


def narrow_magnitude(raw: smt.Term) -> smt.Term:
    """Round a nonnegative binary64 encoding through infinity to binary32."""
    # The normal ranges differ by 896 exponent codes and 29 fraction bits.
    # The boundary can round up to infinity, including at a halfway tie.
    inf = smt.int_value(0x7F800000)
    normal = smt.sub(smt.round_divide(raw, 1 << 29), smt.int_value((1023 - 127) << 23))
    normal = smt.ite(smt.lt(normal, inf), normal, inf)
    # Binary32 subnormals have unit 2^-149. Below 2^-150 the nearest
    # value is zero. In [2^-150, 2^-126) the biased exponent is 873..896.
    # Shift the significand by exponent-873 and round once at bit 53.
    exponent = smt.div(raw, 1 << 52)
    shift = smt.sub(exponent, smt.int_value(1023 - 150))
    scaled = smt.add(smt.int_value(1 << 52), smt.mod(raw, 1 << 52))
    for step in (16, 8, 4, 2, 1):
        skip = smt.lt(shift, smt.int_value(step))
        scaled = smt.ite(skip, scaled, smt.mul(scaled, smt.int_value(1 << step)))
        shift = smt.ite(skip, shift, smt.sub(shift, smt.int_value(step)))
    tiny = smt.ite(smt.lt(raw, smt.int_value((1023 - 150) << 52)),
                   smt.ZERO, smt.round_divide(scaled, 1 << 53))
    return smt.ite(smt.lt(raw, smt.int_value((1023 - 126) << 52)), tiny, normal)
