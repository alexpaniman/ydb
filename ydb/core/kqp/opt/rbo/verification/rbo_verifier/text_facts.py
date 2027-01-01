"""Byte-function facts shared by the SMT proof and witness replay.

An order rank between literals can stand for many different strings.
Only terms created by Script.string_atom denote known bytes.
"""

import re
from datetime import date, datetime, timedelta
from itertools import islice
from typing import Mapping

from . import floating, smt, text_predicates
from .types import ASCII_CASE, MAX_DATE, MAX_FORMATTED_INTEGER_BYTES, MAX_TIMESTAMP, MICROS_PER_UNIT, UNICODE_CASE


# The Concat table costs at most 256 applications. Leaving out a
# literal gives the solver more freedom and cannot manufacture a proof.
_MAX_ATOMS = 16
_MAX_CHARS = 1024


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


def transform(name: str, data: bytes) -> bytes | None:
    """Exact byte operations. Unicode tables are needed outside ASCII."""
    if name not in ASCII_CASE and not data.isascii():
        return None
    if name in {"String.AsciiToLower", "Unicode.ToLower"}:
        return data.lower()
    if name in {"String.AsciiToUpper", "Unicode.ToUpper"}:
        return data.upper()
    if name == "Unicode.Strip":
        return data.strip(b"\t\n\v\f\r ")
    if name in {"String.AsciiToTitle", "Unicode.ToTitle"}:
        # Only the first character is capitalized, even after a space.
        return data[:1].upper() + data[1:].lower()
    raise ValueError(f"unrecognized text transform {name!r}")


def replace_all(text: str, pattern: str, replacement: str) -> str:
    """UTF-8 matches align on code point boundaries. SubstGlobal skips an empty pattern."""
    return text.replace(pattern, replacement) if pattern else text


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


def substring(script: smt.Script, functions: dict[str, smt.Function], name: str, source: smt.Term,
              offset: smt.Term, length: smt.Term, missing: smt.Term) -> smt.Term:
    """Clip the offset first. Adding an unsigned offset and length could wrap."""
    size = length_function(script, functions)
    unicode = name == "Unicode.Substring"
    n = codepoints(script, functions, source, missing) if unicode else size(source)
    start = smt.ite(smt.lt(offset, n), offset, n)
    remaining = smt.sub(n, start)
    taken = smt.ite(smt.lt(length, remaining), length, remaining)
    if name not in functions:
        functions[name] = script.fresh_function(name, [smt.INT] * 3, smt.INT)
    part = functions[name](source, start, taken)
    script.register_string_term(part)
    if unicode:
        valid = smt.and_(smt.eq(codepoints(script, functions, part, missing), taken),
                         smt.not_(smt.lt(size(source), size(part))))
    else:
        # The result can cut through a code point. Use byte counts only.
        empty = script.string_atom("")
        valid = smt.and_(smt.not_(smt.lt(n, smt.ZERO)), smt.lt(n, smt.int_value(2**32)),
                         smt.eq(smt.eq(n, smt.ZERO), smt.eq(source, empty)),
                         smt.eq(size(part), taken), smt.eq(smt.eq(taken, smt.ZERO), smt.eq(part, empty)))
    script.assert_choice_invariant(smt.or_(missing, valid))
    script.assert_choice_invariant(smt.or_(missing, smt.lt(taken, n), smt.eq(part, source)))
    return part


class Literals:
    """Collect a bounded sample of actual call arguments before sealing the order."""

    def __init__(self):
        self.predicates = text_predicates.Predicates()
        self.days: set[int] = set()
        self.parsed_dates: dict[smt.Term, None] = {}
        self._slices: dict[tuple[str, int, int], dict[smt.Term, None]] = {}
        self.samples: dict[smt.Term, tuple[smt.Term, ...]] = {}
        self._stored_widths: dict[smt.Term, int] = {}
        self._transforms: dict[str, dict[smt.Term, None]] = {}
        self._replacements: dict[tuple[str, str], None] = {}

    def record_storage(self, cell):
        """Keep the original payload. A later projection may be conditional."""
        width = cell.max_text_bytes
        if width is not None:
            self._stored_widths[cell.value] = min(width, self._stored_widths.get(cell.value, width))

    def record_transform(self, name: str, source: smt.Term, pattern=None, replacement=None) -> None:
        self._transforms.setdefault(name, {})[source] = None
        if (len(self._replacements) < 4 and isinstance(pattern, str) and isinstance(replacement, str)
                and len(pattern) <= _MAX_CHARS and len(replacement) <= _MAX_CHARS
                and (not pattern or len(replacement.encode()) <= len(pattern.encode()))):
            self._replacements[pattern, replacement] = None

    def _transform_facts(self, script, functions):
        names = [name for name in (*ASCII_CASE, *UNICODE_CASE, "Unicode.Strip") if name in self._transforms]
        if not names and not self._replacements:
            return
        if names:
            for example in ("aB", "ab", "AB", "Ab", " aB "):
                script.string_atom(example)
        for pattern, _ in self._replacements:
            script.string_atom(pattern + pattern)
        samples = []
        for text, source in text_predicates.sample_atoms(script):
            if len(text) > _MAX_CHARS:
                continue
            data = text.encode("utf-8")
            samples.append((data, source))
            for name in names:
                if (result := transform(name, data)) is not None:
                    # ASCII mappings cannot introduce malformed UTF-8.
                    target = script.string_atom(result.decode("utf-8"))
                    script.assert_global(smt.eq(functions[name](source), target))
            for pattern, replacement in self._replacements:
                result = replace_all(text, pattern, replacement)
                call = functions["Unicode.ReplaceAll"](source, script.string_atom(pattern),
                                                       script.string_atom(replacement))
                script.assert_global(smt.eq(call, script.string_atom(result)))
        # A newly registered result need not have an equation as an input.
        # Suggest only arguments whose images are known for this function.
        for name, sources in self._transforms.items():
            ascii_only = name in UNICODE_CASE or name == "Unicode.Strip"
            self._suggest(sources, (term for data, term in samples if not ascii_only or data.isascii()))

    def record_slice(self, name, source, offset, count):
        if offset.operation == count.operation == "int":
            key = name, offset.atom, count.atom
            if len(self._slices) < 4 or key in self._slices:
                self._slices.setdefault(key, {})[source] = None

    def _suggest(self, sources, inputs):
        """Offer examples only to direct inputs. Never restrict a proof or a replay."""
        choices = tuple(dict.fromkeys(inputs))
        if not choices:
            return
        # A join can guard an input payload with a conditional. Follow
        # only the alternatives, never columns in the join condition.
        pending, seen = list(sources), set()
        while pending and len(seen) < 1024:
            source = pending.pop()
            if source in seen:
                continue
            seen.add(source)
            if source.operation == "ite":
                pending.extend(source.arguments[1:])
            elif source.operation == "symbol":
                self.samples.setdefault(source, choices)

    def _slice_facts(self, script, functions):
        if not self._slices:
            return
        script.string_atom("ab")
        samples = list(islice(script.literal_atoms(), _MAX_ATOMS))
        for (name, offset, count), sources in self._slices.items():
            inputs = []
            for text, _ in samples:
                if len(text) > _MAX_CHARS:
                    continue
                # A WHERE clause may compare the slice with this literal.
                # Try placing it at the requested offset in an input.
                examples = (text, "x" * offset + text) if 0 < offset <= 16 else (text,)
                for example in examples:
                    atom = self._slice_pair(script, functions, name, example, offset, count)
                    if atom is not None:
                        inputs.append(atom)
            self._suggest(sources, inputs)

    @staticmethod
    def _slice_pair(script, functions, name, text, offset, count):
        value = text if name == "Unicode.Substring" else text.encode("utf-8")
        start = min(offset, len(value))
        taken = min(count, len(value) - start)
        result = value[start:start + taken]
        if isinstance(result, bytes):
            try:
                result = result.decode("utf-8")
            except UnicodeDecodeError:
                # The order universe names UTF-8 literals only.
                return
        atom = script.string_atom(text)
        # The symbolic call normalizes its indices against this length.
        # Pin that length even if the atom fell outside the unary fact table.
        length = functions["Unicode.GetLength" if name == "Unicode.Substring" else "byte_length"]
        script.assert_global(smt.eq(length(atom), smt.int_value(len(value))))
        call = functions[name](atom, smt.int_value(start), smt.int_value(taken))
        script.assert_global(smt.eq(call, script.string_atom(result)))
        return atom

    def constrain(self, script, functions, tables, parameters):
        _constrain_inputs(script, functions, tables, parameters, self._stored_widths)
        if "ParseDate" in functions:
            self._suggest(self.parsed_dates, _date_facts(script, functions, self.days))
        self._slice_facts(script, functions)
        self._transform_facts(script, functions)
        self.predicates.constrain(script, functions)
        constrain_literals(script, functions)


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


def _date_facts(script, functions, days):
    """FromString<Date> parses canonical ISO days and rejects empty bytes.

    Do not infer the result for other spellings, timestamps or invalid
    calendar dates. Even a concrete noncanonical string stays abstract.
    """
    valid, value = functions["ParseDate:valid"], functions["ParseDate"]
    epoch = date(1970, 1, 1)
    empty = script.string_atom("")
    script.assert_global(smt.not_(valid(empty)))
    literals, extra = [], [empty]
    atoms = dict(islice(script.literal_atoms(), _MAX_ATOMS))
    for day in sorted({0, MAX_DATE - 1, *days}):
        text = (epoch + timedelta(days=day)).isoformat()
        atoms[text] = script.string_atom(text)
    for text, term in atoms.items():
        if not re.fullmatch(r"[0-9]{4}-[0-9]{2}-[0-9]{2}", text):
            continue
        try:
            index = (date.fromisoformat(text) - epoch).days
        except ValueError:
            continue
        if 0 <= index < MAX_DATE:
            script.assert_global(valid(term))
            script.assert_global(smt.eq(value(term), smt.int_value(index)))
            # Try dates from the predicates before synthetic endpoints.
            (literals if index in days else extra).append(term)
    return literals + extra


def _constrain_inputs(script, functions, tables, parameters, stored_widths):
    """Only live storage cells establish facts about the shared byte functions.

    A String equal to a present Utf8 value must pass validation. In contrast,
    a printable witness representative does not establish UTF-8 validity.
    Size, byte slicing and concatenation also share the same actual length.
    """
    valid = functions.get("ValidateUtf8")
    size = functions.get("byte_length")
    if valid is None and size is None:
        return
    for rows in tables.values():
        for row in rows:
            for cell in row.cells.values():
                if valid is not None and cell.type == "Utf8":
                    script.assert_global(smt.or_(smt.not_(row.present), cell.is_null, valid(cell.value)))
                width = stored_widths.get(cell.value, cell.max_text_bytes)
                if width is not None and size is not None:
                    n = size(cell.value)
                    fits = smt.and_(smt.not_(smt.lt(n, smt.ZERO)), smt.lt(n, smt.int_value(width + 1)))
                    script.assert_global(smt.or_(smt.not_(row.present), cell.is_null, fits))
    if valid is not None:
        for value in parameters.values():
            if value.type == "Utf8":
                script.assert_global(smt.or_(value.is_null, valid(value.value)))


def constrain_literals(script: smt.Script, functions: Mapping[str, smt.Function]) -> None:
    """Constrain deterministic functions on a small set of exact byte arguments."""
    # Provide concrete witness candidates even for plans without literals.
    # Other byte values remain in the model as order representatives.
    if "Integer:value" in functions:
        # Distinguish signedness and every pair of integer widths.
        for example in ("-1", "0", "1", "+001", "128", "256", "32768", "65536", "2147483648", "4294967296"):
            script.string_atom(example)
    atoms = {}
    for text, term in script.literal_atoms():
        if len(text) <= _MAX_CHARS:
            atoms[text.encode("utf-8")] = term
            if len(atoms) == _MAX_ATOMS:
                break

    concat = functions.get("Concat")
    for data, left in atoms.items():
        if "Integer:value" in functions:
            _integer_facts(script, functions, data, left)
        if "byte_length" in functions:
            script.assert_global(smt.eq(functions["byte_length"](left), smt.int_value(len(data))))
        if "Unicode.GetLength" in functions:
            count = len(data.decode("utf-8"))
            script.assert_global(smt.eq(functions["Unicode.GetLength"](left), smt.int_value(count)))
        if "ValidateUtf8" in functions:
            # Every literal was validated by string_atom, even for String.
            script.assert_global(functions["ValidateUtf8"](left))
        if concat is None:
            continue
        for suffix, right in atoms.items():
            if (result := atoms.get(data + suffix)) is not None:
                # All selected pairs fit in ui32. Never guess a rank for
                # a result outside the literal set.
                script.assert_global(smt.eq(concat(left, right), result))
