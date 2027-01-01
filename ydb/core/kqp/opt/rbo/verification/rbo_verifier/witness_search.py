"""Optional input restrictions for witness search.

Each suggestion is just a Boolean constraint. The caller supplies the
actual mismatch and excludes unsupported executions. Replay discards
these hints, even when they happen to select a useful input.
"""

from __future__ import annotations

from typing import Iterator, Mapping

from . import column_shard, decimal, dq_hash, floating, floating_replay, smt
from .problem import Problem
from .row_samples import MAX_PAGE_SAMPLE
from .text_predicates import sample_atoms
from .types import FLOAT_TYPES, INTEGER_TYPES, STRING_TYPES, TEMPORAL_LAYOUTS, integer_bounds


def shard_samples(problem: Problem, routes: tuple[column_shard.Routes, ...]):
    """Try a conflicting pair of keys. A single key can always be relabeled."""
    for slots in dict.fromkeys(route.slots for route in routes):
        pair = column_shard.split_sample(slots)
        if pair is None:
            continue
        hints = []
        for rows in problem.witness.values():
            hints.extend(smt.not_(row.present) for row in rows[2:])
            for row, value in zip(rows, pair):
                for cell in row.cells.values():
                    if cell.type in slots:
                        hints.extend((row.present, smt.not_(cell.is_null), smt.eq(cell.value, smt.int_value(value))))
        yield smt.and_(*hints), tuple((slot, raw) for slot in slots for raw in pair)


def shuffle_sample(problem: Problem) -> tuple[smt.Term, tuple[tuple[str, dq_hash.Payload], ...]]:
    """Try small equal keys stored in different representations and split groups."""
    samples = {}
    hints = []

    def suggest(cell):
        dtype = cell.type
        if dtype not in samples:
            numbers = (1, -1, 2, 0, 3)
            if dtype in FLOAT_TYPES:
                options = tuple(floating.exact_bits(n, dtype) for n in numbers)
            elif dtype in INTEGER_TYPES or dtype in TEMPORAL_LAYOUTS:
                options = tuple(map(smt.int_value, numbers))
            elif dtype == "Bool":
                options = (smt.FALSE, smt.TRUE)
            elif dtype in STRING_TYPES and cell.is_null != smt.FALSE:
                # The hash of NULL is known without hashing any string.
                options = ()
            elif (d := decimal.parse_type(dtype)) is not None:
                options = tuple(smt.int_value(n * 10**d.scale) for n in numbers)
            else:
                return
            samples[dtype] = options
        hints.append(smt.or_(cell.is_null, *(smt.eq(cell.value, term) for term in samples[dtype])))

    for rows in problem.witness.values():
        hints.extend(smt.not_(row.present) for row in rows[2:])
        for row in rows[:2]:
            for cell in row.cells.values():
                suggest(cell)
    for cell in problem.parameters.values():
        suggest(cell)
    inputs = tuple((dtype, value) for dtype, options in samples.items()
                   for value in (*(term.atom for term in options), None))
    return smt.and_(*hints), inputs


def literal_text(problem: Problem) -> Iterator[tuple[str, smt.Term]]:
    """Try concrete short strings before arbitrary order representatives.

    An absent input slot has no pinned payload during replay. Make the
    string-bearing rows present so speculative size checks see concrete
    strings too. This is a search hint, never a premise for a verdict.
    """
    if not problem.model.abstract_text:
        return
    literals = tuple(term for _, term in sample_atoms(problem.script))
    per_input = dict(problem.model.text_samples)
    if not literals:
        return
    fields = [c.value for rows in problem.witness.values() for row in rows
              for c in row.cells.values() if c.type in STRING_TYPES]
    active = smt.referenced_symbols((problem.semantic_mismatch.predicate,), fields)
    sample, pins = [], []

    def suggest(cell):
        choices = per_input.get(cell.value, literals)
        return smt.or_(cell.is_null, *(smt.eq(cell.value, term) for term in choices))

    for rows in problem.witness.values():
        for row in rows:
            strings = [c for c in row.cells.values() if c.type in STRING_TYPES]
            if not strings:
                continue
            sample.append(row.present)
            pins.append(row.present)
            for cell in strings:
                hint = suggest(cell)
                pins.append(hint)
                if cell.value in active or cell.value in per_input or cell.value.operation != "symbol":
                    sample.append(hint)
                else:
                    # A wide table can contain many unrelated text columns.
                    # Constraints and UDF definitions can still use them.
                    # Retry with all alternatives if this sample fails.
                    sample.append(cell.is_null if cell.is_null != smt.FALSE else smt.eq(cell.value, literals[0]))
    parameters = [suggest(c) for c in problem.parameters.values() if c.type in STRING_TYPES]
    if sample != pins:
        yield "short_text_input", smt.and_(*sample, *parameters)
    if pins or parameters:
        yield "literal_input", smt.and_(*pins, *parameters)


def short_text_join(problem: Problem) -> smt.Term | None:
    """Try small join keys and unit measures alongside known text inputs.

    Two dates can feed separate totals in one group. Giving the leading
    integer column distinct values keeps two key rows possible. The other
    fields can still match across scans. This guesses neither a schema
    constraint nor a relationship between the text columns.
    """
    samples = dict(problem.model.text_samples)
    if not samples or not problem.model.abstract_text or problem.model.routes is not None:
        return None
    sizes = [len(rows) for rows in problem.witness.values()]
    if sum(sizes) > MAX_PAGE_SAMPLE or sum(n > 1 for n in sizes) < 2:
        return None
    literals = sample_atoms(problem.script)
    if not literals:
        return None
    shortest = literals[0][1]
    pins = []
    for rows in problem.witness.values():
        for i, row in enumerate(rows, 1):
            pins.append(row.present)
            first = True
            for cell in row.cells.values():
                pins.append(smt.not_(cell.is_null))
                if cell.type in INTEGER_TYPES:
                    pins.append(smt.eq(cell.value, smt.int_value(i) if first else smt.ONE))
                    first = False
                elif decimal.is_type(cell.type):
                    pins.append(smt.eq(cell.value, smt.ONE))
                elif cell.type in STRING_TYPES:
                    choices = samples.get(cell.value, (shortest,))
                    pins.append(smt.or_(*(smt.eq(cell.value, value) for value in choices)))
    return smt.and_(*pins)


def small_numeric(problem: Problem, *, include_zero: bool) -> smt.Term:
    """Search hint only. The replay query uses the decoded inputs instead."""
    # Avoid a spurious difference between two unspecified NaN payloads
    # when both operands are zero. Constants can still force zero.
    sample = tuple(x for x in floating_replay.INTEGERS if include_zero or x > 0)
    numbers = tuple(map(smt.int_value, sample))
    bits = {t: tuple(floating.exact_bits(n, t) for n in sample) for t in FLOAT_TYPES}
    # Floor, ceil and truncation agree on every integral sample.
    if any(name == "round" or name in floating_replay.ROUNDING_RESULTS for name, _ in problem.model.binary64_primitives):
        bits["Double"] += tuple(map(floating.exact_bits, floating_replay.FRACTIONS))

    def small(cell):
        domain = bits.get(cell.type, numbers if cell.type in INTEGER_TYPES else ())
        return smt.or_(*(smt.eq(cell.value, value) for value in domain)) if domain else smt.TRUE

    return smt.and_(*(small(c) for rows in problem.witness.values() for row in rows for c in row.cells.values()),
                    *(small(c) for c in problem.parameters.values()))


def _quiet_nan(dtype: str) -> smt.Term:
    return smt.int_value(0x7FC00000 if dtype == "Float" else 0x7FF8000000000000)


def separated_numeric_rows(problem: Problem) -> smt.Term | None:
    """Try distinct sort keys and distinct visible values on the same input.

    With ties, even opposite orders can have a common result. Leave all
    ordering choices free, including the ordinals required by a window.
    """
    if problem.observation_kind != "sequence" or len(problem.witness) != 1:
        return None
    rows, = problem.witness.values()
    if not 2 <= len(rows) <= MAX_PAGE_SAMPLE:
        return None
    pins = []
    for i, row in enumerate(rows):
        for key, cell in row.cells.items():
            if cell.type in FLOAT_TYPES:
                value = floating.exact_bits(i + 1, cell.type)
            elif cell.type in INTEGER_TYPES:
                # Leave the first value free to satisfy range filters.
                value = smt.add(rows[0].cells[key].value, smt.int_value(i))
            else:
                continue
            pins.extend((smt.not_(cell.is_null), smt.eq(cell.value, value)))
    return smt.and_(*pins, *(r.present for r in rows)) if pins else None


def floating_join_inputs(problem: Problem) -> Iterator[tuple[str, smt.Term]]:
    """Try a single common key before enumerating floating group choices.

    A finite match exposes a lost predicate. Two NaNs expose the difference
    between ordinary equality and peer equality, even if neither plan
    retains an explicit IN. Pin unrelated numeric columns only in discovery.
    """
    sources = problem.witness.values()
    if len(sources) != 2 or not all(sources):
        return
    keys, values = [], []
    for rows in sources:
        keys.append(rows[0].present)
        keys.extend(smt.not_(row.present) for row in rows[1:])
        for cell in rows[0].cells.values():
            if cell.type in FLOAT_TYPES:
                keys.append(smt.not_(cell.is_null))
                values.append(cell)
            elif cell.type in INTEGER_TYPES:
                keys.extend((smt.not_(cell.is_null), smt.eq(cell.value, smt.ONE)))
    if values:
        yield "finite_join", smt.and_(*keys, *(smt.eq(c.value, floating.exact_bits(1, c.type)) for c in values))
        yield "nan_join", smt.and_(*keys, *(smt.eq(c.value, _quiet_nan(c.type)) for c in values))


def nan_membership(problem: Problem) -> smt.Term | None:
    """Probe the distinction between ordinary equality and join peers."""
    active = problem.model.membership_floats
    if not active:
        return None
    samples = []
    single = []
    for rows in problem.witness.values():
        if not rows:
            continue
        single.extend((rows[0].present, *(smt.not_(row.present) for row in rows[1:])))
        for cell in rows[0].cells.values():
            if (cell.value, cell.type) in active:
                special = smt.eq(cell.value, _quiet_nan(cell.type))
                samples.append(special)
                one = smt.eq(cell.value, floating.exact_bits(1, cell.type))
                single.extend((smt.not_(cell.is_null), smt.or_(special, one)))
    return smt.and_(*single, smt.or_(*samples)) if samples else None


def precision_collisions(problem: Problem) -> Iterator[smt.Term]:
    """Try adjacent integers which round to the same floating join key.

    Both a narrowing cast on a sided join and transitive closure through
    a promoted key can lose a match here. The exact conversion and all
    rows remain in the comparison. Only discovery uses these pins.
    """
    narrowing = problem.model.floating_to_integer
    promotions = problem.model.integer_promotions
    if not narrowing and not promotions:
        return
    first = [rows[0] for rows in problem.witness.values() if rows]
    cells = [c for row in first for c in row.cells.values()]
    cells.extend(problem.parameters.values())
    slots = {c.type for c in cells}
    one_row = smt.and_(*(row.present for row in first),
                       *(smt.not_(row.present) for rows in problem.witness.values() for row in rows[1:]))

    def pin(matches):
        return smt.and_(*(smt.and_(smt.not_(cell.is_null), smt.eq(cell.value, value)) for cell, value in matches))

    alternatives = []
    for floating_type, integer in sorted(narrowing):
        if not {floating_type, integer} <= slots:
            continue
        base = 1 << (24 if floating_type == "Float" else 53)
        if integer_bounds(integer)[1] > base + 1:
            sample = {integer: smt.int_value(base + 1), floating_type: floating.exact_bits(base, floating_type)}
            alternatives.append(pin((c, sample[c.type]) for c in cells if c.type in sample))
    if alternatives:
        yield smt.and_(one_row, smt.or_(*alternatives))

    alternatives = []
    for target in sorted({t for _, _, t in promotions}):
        base = 1 << (24 if target == "Float" else 53)
        # Keep unrelated columns of the same integer type free. They
        # can carry additional equalities in a composite join.
        converted = [c for c in cells if (c.value, c.type, target) in promotions
                     and integer_bounds(c.type)[1] > base + 1]
        if len(converted) >= 2:
            matches = [(cell, smt.int_value(base + i % 2)) for i, cell in enumerate(converted)]
            matches.extend((c, floating.exact_bits(base, target)) for c in cells if c.type == target)
            alternatives.append(pin(matches))
    if alternatives:
        yield smt.and_(one_row, smt.or_(*alternatives))


def integer_precision(problem: Problem) -> smt.Term | None:
    """Try a one-row collision where binary64 stops representing every integer."""
    operations = dict(problem.model.binary64_primitives)
    types = {t for t in ("Int64", "Uint64") if "from_" + t in operations}
    if not types:
        return None
    base = floating.INTEGER_PRECISION_LIMIT
    sample = (*floating_replay.INTEGERS, base, base + 1)
    domains = {t: tuple(map(smt.int_value, sample + ((-base, -base - 1) if t == "Int64" else ())))
               for t in types}
    domains["Double"] = tuple(map(floating.exact_bits, (*floating_replay.INTEGERS, base, -base)))

    def suggest(cell):
        return smt.or_(*(smt.eq(cell.value, value) for value in domains[cell.type]))

    cells = [c for rows in problem.witness.values() for row in rows[:1] for c in row.cells.values()]
    cells.extend(problem.parameters.values())
    if not any(c.type in types for c in cells):
        return None
    return smt.and_(*(suggest(c) for c in cells if c.type in domains),
                    *(smt.not_(row.present) for rows in problem.witness.values() for row in rows[1:]))


def finite_input(problem: Problem) -> smt.Term | None:
    """Prefer finite bits if MIN or MAX could share a signed zero or NaN."""
    if problem.model.binary64_primitives:
        return None
    if any(c.type in FLOAT_TYPES for rows in problem.witness.values() for row in rows for c in row.cells.values()):
        return small_numeric(problem, include_zero=False)
    return None


def alternate(problem: Problem, values: Mapping[str, bool | int | str]) -> smt.Term:
    """An absent row or a NULL payload cannot change the decoded database."""
    visible = {cell.value: smt.and_(row.present, smt.not_(cell.is_null))
               for rows in problem.witness.values() for row in rows for cell in row.cells.values()}
    visible.update((cell.value, smt.not_(cell.is_null)) for cell in problem.parameters.values())
    return problem.script.alternate_literal_comparison(problem.semantic_mismatch.predicate, values, visible=visible)


def single_floating(problem: Problem) -> smt.Term | None:
    """Try one contribution before visits or tied extrema can mask a changed argument."""
    constraints = []
    samples = (0, 1, 2) if "from_Int64" in dict(problem.model.binary64_primitives) else (0, 1)
    for rows in problem.witness.values():
        if not rows:
            continue
        columns = [cell for cell in rows[0].cells.values() if cell.type in FLOAT_TYPES]
        if not columns:
            continue
        constraints.extend(smt.not_(row.present) for row in rows[1:])
        for cell in columns:
            constraints.append(smt.or_(*(smt.eq(cell.value, floating.exact_bits(x, cell.type)) for x in samples)))
    return smt.and_(*constraints) if constraints else None


def double_pair(problem: Problem) -> smt.Term | None:
    """Try duplicate or unequal contributions whose sums and means are sampled."""
    if len(problem.witness) != 1:
        return None
    rows, = problem.witness.values()
    if len(rows) < 2 or not any(c.type in FLOAT_TYPES for c in rows[0].cells.values()):
        return None
    # 1+1 exposes lost multiplicity. For 1+0 both the sum and the
    # mean (1/2) are covered by replay_facts. Integer keys may differ.
    hints = [smt.not_(r.present) for r in rows[2:]]
    for index, row in enumerate(rows[:2]):
        hints.append(row.present)
        for cell in row.cells.values():
            if cell.type not in FLOAT_TYPES and cell.type not in INTEGER_TYPES:
                continue
            hints.append(smt.not_(cell.is_null))
            one = smt.eq(cell.value, floating.exact_bits(1, cell.type) if cell.type in FLOAT_TYPES else smt.ONE)
            hints.append(one if index == 0 else smt.or_(one, smt.eq(cell.value, smt.ZERO)))
    return smt.and_(*hints)


def integer_mean_triple(problem: Problem, *, fixed_group=False) -> smt.Term | None:
    """Try AVG versus AVG(DISTINCT) on the first distinguishing bag size.

    The compact encoder uses from_Int64 for the final rounded total and
    from_Uint64 for the count. Keep primary keys free to vary and allow
    other columns to form a single group. These are discovery hints only.
    """
    operations = {"add", "div", "from_Uint64", "from_Int64"}
    if not operations <= dict(problem.model.binary64_primitives).keys() or len(problem.witness) != 1:
        return None
    rows, = problem.witness.values()
    if len(rows) < 3:
        return None

    def present(cells, values):
        return smt.and_(*(smt.and_(smt.not_(c.is_null), smt.eq(c.value, smt.int_value(x)))
                          for c, x in zip(cells, values, strict=True)))

    hints = [row.present for row in rows[:3]]
    hints.extend(smt.not_(row.present) for row in rows[3:])
    candidates = []
    prefix = []
    for name, first in rows[0].cells.items():
        cells = tuple(row.cells[name] for row in rows[:3])
        if fixed_group and first.type in FLOAT_TYPES:
            two = floating.exact_bits(2, first.type)
            for c in cells:
                prefix.extend((smt.not_(c.is_null), smt.eq(c.value, two)))
        if first.type not in INTEGER_TYPES:
            continue
        candidate = present(cells, (1, 1, 4))
        candidates.append(candidate)
        hints.append(smt.or_(candidate, smt.and_(*(c.is_null for c in cells)),
                             present(cells, (1, 2, 3)), present(cells, (1, 1, 1))))
        if fixed_group:
            # Unit equalities let the solver propagate the first two
            # occurrences through the grouping program immediately.
            # A required integer often carries a unique key.
            for i, c in enumerate(cells, 1):
                prefix.append(smt.not_(c.is_null))
                if first.is_null == smt.FALSE:
                    prefix.append(smt.eq(c.value, smt.int_value(i)))
                elif i <= 2:
                    prefix.append(smt.eq(c.value, smt.ONE))
    return smt.and_(*hints, smt.or_(*candidates), *prefix) if candidates else None


def double_mean_triple(problem: Problem) -> smt.Term | None:
    """Distinguish a bag mean of 2 from a distinct mean of 2.5 in every visit."""
    if len(problem.witness) != 1 or not {"add", "div", "from_Uint64"} <= dict(problem.model.binary64_primitives).keys():
        return None
    rows, = problem.witness.values()
    if len(rows) < 3 or not any(c.type == "Double" for c in rows[0].cells.values()):
        return None
    hints = [smt.not_(row.present) for row in rows[3:]]
    for row, value in zip(rows[:3], (1, 1, 4), strict=True):
        hints.append(row.present)
        for cell in row.cells.values():
            if cell.type == "Double":
                hints.extend((smt.not_(cell.is_null), smt.eq(cell.value, floating.exact_bits(value))))
    return smt.and_(*hints)


def repeated_numeric(problem: Problem) -> smt.Term | None:
    """Try equal numeric values within a group, allowing one varying integer key field."""
    hints = []
    for rows in problem.witness.values():
        if len(rows) < 2:
            continue
        left, right = rows[:2]
        integers = [(cell, right.cells[name]) for name, cell in left.cells.items() if cell.type in INTEGER_TYPES]
        doubles = [(cell, right.cells[name]) for name, cell in left.cells.items() if cell.type == "Double"]
        if not integers and not doubles:
            continue
        different = smt.add(*(smt.ite(smt.eq(a.value, b.value), smt.ZERO, smt.ONE) for a, b in integers))
        allowance = smt.ONE if len(integers) + len(doubles) > 1 else smt.ZERO
        hints.append(smt.and_(left.present, right.present, smt.not_(smt.lt(allowance, different)),
                              *(smt.eq(a.value, b.value) for a, b in doubles),
                              *(smt.not_(cell.is_null) for pair in integers + doubles for cell in pair)))
    return smt.or_(*hints) if hints else None


def _can_sample_rows(problem: Problem) -> bool:
    return (not problem.diagnostic_only
            and not problem.requires_replay and not problem.list_parameters
            and not problem.uses_structural_reduction
            and sum(map(len, problem.witness.values())) <= 256)


def _bit_masks(problem: Problem) -> Iterator[smt.Term]:
    """Try low bits and complementary masks before solving mixed Int and BV constraints."""
    if not problem.script.bit_operands or not _can_sample_rows(problem):
        return
    fields = [cell for rows in problem.witness.values() if rows for cell in rows[0].cells.values()]
    fields.extend(problem.parameters.values())
    involved = problem.script.bit_inputs(cell.value for cell in fields)
    masks = {}
    for cell in fields:
        if cell.value in involved and (bounds := integer_bounds(cell.type)) is not None:
            low, high = bounds
            masks[cell.value] = -1 if low < 0 else high - 1
    if not masks:
        return
    # Leave unrelated keys, predicates and NULL flags free.
    absent = [smt.not_(row.present) for rows in problem.witness.values() for row in rows[1:]]
    for phase in (None, 0, 1):
        pins = []
        for i, (term, mask) in enumerate(masks.items()):
            value = 1 if phase is None else (mask if i % 2 == phase else 0)
            pins.append(smt.eq(term, smt.int_value(value)))
        yield smt.and_(*absent, *pins)


def single_row(problem: Problem) -> smt.Term | None:
    """Try at most one row per table when parallel divisions make solving expensive."""
    mismatch = problem.semantic_mismatch
    if (not _can_sample_rows(problem)
            or not any(len(rows) >= 4 for rows in problem.witness.values())
            or not smt.has_parallel_divisions(mismatch.predicate)):
        return None
    absent = [smt.not_(row.present) for rows in problem.witness.values() for row in rows[1:]]
    return smt.and_(*absent)


def exact_hints(problem: Problem) -> Iterator[tuple[str, smt.Term]]:
    """Small restrictions worth trying before the full exact comparison."""
    if _can_sample_rows(problem) and (hint := separated_numeric_rows(problem)) is not None:
        yield "ordered_input", hint
    for mask in _bit_masks(problem):
        yield "bit_input", mask
    if (hint := single_row(problem)) is not None:
        yield "single_row_candidate", hint
