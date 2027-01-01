"""Byte-function facts shared by the SMT proof and witness replay.

An order rank between literals can stand for many different strings.
Only terms created by Script.string_atom denote known bytes.
"""

import re
from datetime import date, datetime, timedelta
from itertools import islice
from typing import Mapping

from . import floating, regexp, smt
from .types import ASCII_CASE, MAX_DATE, MAX_FORMATTED_INTEGER_BYTES, MAX_TIMESTAMP, MICROS_PER_UNIT, is_ascii_needle


# Binary tables cost at most 256 applications per function. Leaving out a
# literal gives the solver more freedom and cannot manufacture a proof.
_MAX_ATOMS = 16
_MAX_CHARS = 1024
_PREDICATES = {"StartsWith": bytes.startswith, "EndsWith": bytes.endswith, "StringContains": bytes.__contains__}
_ASCII_PREDICATES = {"StartsWithIgnoreCase": bytes.startswith, "EndsWithIgnoreCase": bytes.endswith,
                     "StringContainsIgnoreCase": bytes.__contains__, "EqualsIgnoreCase": bytes.__eq__}


def integer_literal(data: bytes) -> int | None:
    """MiniKQL NumberFromString before the destination range and unsigned sign checks."""
    if not re.fullmatch(rb"[+-]?[0-9]+", data):
        return None
    digits = data.lstrip(b"+-0")
    if len(digits) > MAX_FORMATTED_INTEGER_BYTES:
        return None
    value = int(digits or b"0")
    if data.startswith(b"-"):
        value = -value
    return value if -(2**63) <= value < 2**64 else None


def ascii_case(name: str, data: bytes) -> bytes:
    if name == "String.AsciiToLower":
        return data.lower()
    if name == "String.AsciiToUpper":
        return data.upper()
    assert name == "String.AsciiToTitle"
    # TString::to_title uppercases only the first byte, then lowercases the rest.
    return data[:1].upper() + data[1:].lower()


def integer_parts(script: smt.Script, functions: dict[str, smt.Function],
                  text: smt.Term) -> tuple[smt.Term, smt.Term, smt.Term]:
    """A shared mathematical integer, parse success and the original minus sign.

    All target widths can use the same decoder. The sign matters for -0,
    which parses as signed zero but fails every unsigned conversion.
    """
    if "Integer:value" not in functions:
        for field, sort in (("value", smt.INT), ("valid", smt.BOOL), ("minus", smt.BOOL)):
            name = "Integer:" + field
            functions[name] = script.fresh_function(name, [smt.INT], sort)
    return (functions["Integer:value"](text), functions["Integer:valid"](text), functions["Integer:minus"](text))


def format_floating(script: smt.Script, functions: dict[str, smt.Function], dtype: str, bits: smt.Term) -> smt.Term:
    """Keep distinct overloads and original bits. No general injectivity or rounding premise."""
    name = "Format" + dtype
    if name not in functions:
        render = script.fresh_function(name, [smt.INT], smt.INT)
        functions[name] = render
        # Exact spellings of a few simple inputs suffice for replay.
        # Every other bit pattern may map to any string, including a tie.
        for text in ("-2", "-1", "-0.5", "-0", "0", "0.5", "1", "2", "4"):
            sample = floating.exact_bits(float(text), dtype)
            script.assert_global(smt.eq(render(sample), script.string_atom(text)))
    result = functions[name](bits)
    script.register_string_term(result)
    return result


def format_integer(script: smt.Script, functions: dict[str, smt.Function], value: smt.Term,
                   missing: smt.Term) -> smt.Term:
    """Only assert a left inverse. Both +001 and 1 parse as the same integer."""
    if "FormatInteger" not in functions:
        functions["FormatInteger"] = script.fresh_function("FormatInteger", [smt.INT], smt.INT)
    text = functions["FormatInteger"](value)
    script.register_string_term(text)
    decoded, valid, minus = integer_parts(script, functions, text)
    facts = smt.and_(valid, smt.eq(decoded, value), smt.eq(minus, smt.lt(value, smt.ZERO)))
    script.assert_choice_invariant(smt.or_(missing, facts))
    return text


def format_utc(script: smt.Script, functions: dict[str, smt.Function], source: str, value: smt.Term,
               missing: smt.Term) -> smt.Term:
    """WriteTimestamp omits zero fractional seconds, matching WriteDatetime."""
    micros = smt.mul(value, smt.int_value(MICROS_PER_UNIT[source]))
    name = "FormatDate" if source == "Date" else "FormatTimestamp"
    inverse = name + ":micros"
    if name not in functions:
        functions[name] = script.fresh_function(name, [smt.INT], smt.INT)
        functions[inverse] = script.fresh_function(inverse, [smt.INT], smt.INT)
    text = functions[name](micros)
    script.register_string_term(text)
    width = (smt.int_value(10) if source == "Date" else
             smt.ite(smt.eq(smt.mod(micros, 1_000_000), smt.ZERO), smt.int_value(20), smt.int_value(27)))
    length = length_function(script, functions)
    facts = smt.and_(smt.eq(length(text), width), smt.eq(functions[inverse](text), micros))
    script.assert_choice_invariant(smt.or_(missing, facts))
    if micros.operation == "int" and 0 <= micros.atom < MAX_TIMESTAMP:
        instant = datetime(1970, 1, 1) + timedelta(microseconds=micros.atom)
        literal = instant.date().isoformat() if source == "Date" else instant.isoformat() + "Z"
        atom = script.string_atom(literal)
        script.assert_global(smt.eq(text, atom))
        return atom
    return text


def _integer_facts(script: smt.Script, functions: Mapping[str, smt.Function], data: bytes, term: smt.Term) -> None:
    value = integer_literal(data)
    valid = functions["Integer:valid"](term)
    if value is None:
        script.assert_global(smt.not_(valid))
        return
    script.assert_global(valid)
    script.assert_global(smt.eq(functions["Integer:minus"](term), smt.bool_value(data.startswith(b"-"))))
    script.assert_global(smt.eq(functions["Integer:value"](term), smt.int_value(value)))
    if "FormatInteger" in functions and data == str(value).encode("ascii"):
        script.assert_global(smt.eq(functions["FormatInteger"](smt.int_value(value)), term))


def length_function(script: smt.Script, functions: dict[str, smt.Function]) -> smt.Function:
    if "byte_length" not in functions:
        functions["byte_length"] = script.fresh_function("byte_length", [smt.INT], smt.INT)
    return functions["byte_length"]


def codepoints(script: smt.Script, functions: dict[str, smt.Function], text: smt.Term, missing: smt.Term) -> smt.Term:
    """Count Unicode scalar values. A present Utf8 value has one to four bytes per character."""
    name = "Unicode.GetLength"
    if name not in functions:
        functions[name] = script.fresh_function(name, [smt.INT], smt.INT)
    count = functions[name](text)
    size = length_function(script, functions)(text)
    # Every MiniKQL string has a ui32 byte length. A particular column's
    # smaller storage cap need not hold on an unselected branch.
    valid = smt.and_(smt.lt(size, smt.int_value(2**32)),
                     smt.not_(smt.lt(count, smt.ZERO)), smt.not_(smt.lt(size, count)),
                     smt.not_(smt.lt(smt.mul(count, smt.int_value(4)), size)),
                     smt.eq(smt.eq(count, smt.ZERO), smt.eq(text, script.string_atom(""))))
    script.assert_choice_invariant(smt.or_(missing, valid))
    return count


def unicode_slice(script: smt.Script, functions: dict[str, smt.Function], source: smt.Term, offset: smt.Term,
                  length: smt.Term, missing: smt.Term) -> smt.Term:
    """SubstrUTF8 skips twice. Adding offset and length in Uint64 would wrap."""
    n = codepoints(script, functions, source, missing)
    start = smt.ite(smt.lt(offset, n), offset, n)
    remaining = smt.sub(n, start)
    taken = smt.ite(smt.lt(length, remaining), length, remaining)
    name = "Unicode.Substring"
    if name not in functions:
        functions[name] = script.fresh_function(name, [smt.INT] * 3, smt.INT)
    part = functions[name](source, start, taken)
    script.register_string_term(part)
    size = length_function(script, functions)
    valid = smt.and_(smt.eq(codepoints(script, functions, part, missing), taken),
                     smt.not_(smt.lt(size(source), size(part))),
                     smt.or_(smt.lt(taken, n), smt.eq(part, source)))
    script.assert_choice_invariant(smt.or_(missing, valid))
    return part


def concat(script: smt.Script, functions: dict[str, smt.Function], left: smt.Term, right: smt.Term,
           unavailable: smt.Term) -> smt.Term:
    """Track byte length and cancellation for each successful concatenation."""
    if "Concat" not in functions:
        for name in ("Concat", "remove_prefix", "remove_suffix"):
            functions[name] = script.fresh_function(f"byte_text:{name}", (smt.INT, smt.INT), smt.INT)
    result = functions["Concat"](left, right)
    script.register_string_term(result)
    # Given the result AND one operand, the other operand is unique.
    # The result alone cannot distinguish ("ab", "c") from ("a", "bc").
    # Use one length per byte value here. A local upper bound used by
    # Size on a stored field need not apply to a dead branch's payload.
    length = length_function(script, functions)
    facts = smt.and_(
        smt.eq(length(result), smt.add(length(left), length(right))),
        smt.eq(functions["remove_prefix"](result, left), right),
        smt.eq(functions["remove_suffix"](result, right), left),
    )
    script.assert_choice_invariant(smt.or_(unavailable, facts))
    return result


def _regexp_facts(script, functions):
    """Constrain only known byte pairs and cap the total matching work."""
    calls = [(functions[name], name == "Re2.Match") for name in regexp.OPERATIONS if name in functions]
    if not calls:
        return
    patterns = []
    for text, term in islice(script.literal_atoms(), _MAX_ATOMS):
        if (pattern := regexp.parse(text)) is not None:
            patterns.append((pattern, term))
    for pattern, _ in patterns[:4]:
        # A newline outside the match distinguishes Grep from Match
        # even if a leading or trailing .* could absorb other bytes.
        example = pattern.example()
        script.string_atom(example)
        script.string_atom(example + "\n")
        script.string_atom("\n" + example)
    remaining = 1_000_000
    for text, left in islice(script.literal_atoms(), _MAX_ATOMS):
        if len(text) > _MAX_CHARS:
            continue
        data = text.encode("utf-8")
        for pattern, right in patterns:
            remaining -= (1 + len(data)) * (1 + len(pattern.atoms)) * len(calls)
            if remaining < 0:
                return
            for fn, full in calls:
                result = pattern.matches(data, full=full)
                script.assert_global(smt.eq(fn(left, right), smt.bool_value(result)))


def _like_facts(script, functions):
    """Constrain compiled LIKE and ILIKE only on known printable ASCII pairs."""
    calls = [(functions[name], name == "ILike") for name in ("Like", "ILike") if name in functions]
    if not calls:
        return
    patterns = []
    for text, term in islice(script.literal_atoms(), _MAX_ATOMS):
        pattern = regexp.parse_like(text)
        if pattern is not None:
            patterns.append((term, pattern, regexp.parse_like(text.lower())))
    examples = [pattern.example() for _, pattern, _ in patterns[:4]]
    for example in examples:
        script.string_atom(example)
        script.string_atom(example.swapcase())
    # One row may have to satisfy two predicates in a conjunction. These
    # are only literal candidates. Match each one against the actual regex.
    for i, example in enumerate(examples):
        for other in examples[:i]:
            script.string_atom(example + other)
    remaining = 1_000_000
    for text, left in islice(script.literal_atoms(), _MAX_ATOMS):
        if len(text) > _MAX_CHARS or not text.isascii() or not text.isprintable():
            continue
        data = text.encode("ascii")
        for right, exact, folded in patterns:
            remaining -= (1 + len(data)) * (1 + len(exact.atoms)) * len(calls)
            if remaining < 0:
                return
            for fn, insensitive in calls:
                result = folded.matches(data.lower(), full=True) if insensitive else exact.matches(data, full=True)
                script.assert_global(smt.eq(fn(left, right), smt.bool_value(result)))


def _date_facts(script, functions, days):
    """FromString<Date> parses canonical ISO days and rejects empty bytes.

    Do not infer the result for other spellings, timestamps or invalid
    calendar dates. Even a concrete noncanonical string stays abstract.
    """
    if "ParseDate" not in functions:
        return
    valid, value = functions["ParseDate:valid"], functions["ParseDate"]
    epoch = date(1970, 1, 1)
    script.assert_global(smt.not_(valid(script.string_atom(""))))
    for day in sorted({0, MAX_DATE - 1, *days}):
        script.string_atom((epoch + timedelta(days=day)).isoformat())
    for text, term in islice(script.literal_atoms(), _MAX_ATOMS):
        if not re.fullmatch(r"[0-9]{4}-[0-9]{2}-[0-9]{2}", text):
            continue
        try:
            index = (date.fromisoformat(text) - epoch).days
        except ValueError:
            continue
        if 0 <= index < MAX_DATE:
            script.assert_global(valid(term))
            script.assert_global(smt.eq(value(term), smt.int_value(index)))


def constrain_utf8_inputs(script: smt.Script, functions: Mapping[str, smt.Function], tables, parameters) -> None:
    """A byte string equal to a present Utf8 input must pass validation.

    An arbitrary rank can stand for invalid bytes, even though its printable
    witness representative is valid UTF-8. Only constrain the typed sources.
    """
    valid = functions.get("ValidateUtf8")
    if valid is None:
        return
    for rows in tables.values():
        for row in rows:
            for cell in row.cells.values():
                if cell.type == "Utf8":
                    script.assert_global(smt.or_(smt.not_(row.present), cell.is_null, valid(cell.value)))
    for value in parameters.values():
        if value.type == "Utf8":
            script.assert_global(smt.or_(value.is_null, valid(value.value)))


def constrain_literals(script: smt.Script, functions: Mapping[str, smt.Function], *, date_literals=()) -> None:
    """Constrain deterministic functions on a small set of exact byte arguments."""
    cases = [name for name in ASCII_CASE if name in functions]
    _regexp_facts(script, functions)
    _like_facts(script, functions)
    _date_facts(script, functions, date_literals)
    # Provide concrete witness candidates even for plans without literals.
    # Other byte values remain in the model as order representatives.
    if "Integer:value" in functions:
        # Distinguish signedness and every pair of integer widths.
        for example in ("-1", "0", "1", "+001", "128", "256", "32768", "65536", "2147483648", "4294967296"):
            script.string_atom(example)
    if cases:
        for example in ("aB", "ab", "AB", "Ab"):
            script.string_atom(example)
    ascii_predicates = [(functions[name], test) for name, test in _ASCII_PREDICATES.items() if name in functions]
    if len(ascii_predicates) > 1:
        # All four operations agree on the needle itself. Extend either
        # end to distinguish a changed anchor even for repeated letters.
        needles = (s for s, _ in script.literal_atoms() if len(s) < _MAX_CHARS and is_ascii_needle(s))
        for needle in list(islice(needles, 4)):
            marker = next(c for c in "xyz" if c not in (needle[0] + needle[-1]).lower())
            script.string_atom(marker + needle)
            script.string_atom(needle + marker)
    atoms = {}
    for text, term in script.literal_atoms():
        if len(text) <= _MAX_CHARS:
            atoms[text.encode("utf-8")] = term
            if len(atoms) == _MAX_ATOMS:
                break

    predicates = [(functions[name], test) for name, test in _PREDICATES.items() if name in functions]
    concat = functions.get("Concat")
    for data, left in atoms.items():
        if "Integer:value" in functions:
            _integer_facts(script, functions, data, left)
        for name in cases:
            if (result := atoms.get(ascii_case(name, data))) is not None:
                script.assert_global(smt.eq(functions[name](left), result))
        if "byte_length" in functions:
            script.assert_global(smt.eq(functions["byte_length"](left), smt.int_value(len(data))))
        if "Unicode.GetLength" in functions:
            count = len(data.decode("utf-8"))
            script.assert_global(smt.eq(functions["Unicode.GetLength"](left), smt.int_value(count)))
        if "ValidateUtf8" in functions:
            # Every literal was validated by string_atom, even for String.
            script.assert_global(functions["ValidateUtf8"](left))
        if not (predicates or ascii_predicates or concat):
            continue
        for suffix, right in atoms.items():
            for predicate, test in predicates:
                script.assert_global(smt.eq(predicate(left, right), smt.bool_value(test(data, suffix))))
            if ascii_predicates and is_ascii_needle(suffix):
                # Fold ASCII bytes only, even when the input column is Utf8.
                for predicate, test in ascii_predicates:
                    script.assert_global(smt.eq(predicate(left, right), smt.bool_value(test(data.lower(), suffix.lower()))))
            if concat is not None and (result := atoms.get(data + suffix)) is not None:
                # All selected pairs fit in ui32. Never guess a rank for
                # a result outside the literal set.
                script.assert_global(smt.eq(concat(left, right), result))
