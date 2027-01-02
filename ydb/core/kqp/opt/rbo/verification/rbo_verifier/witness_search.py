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


def literal_text(problem: Problem, *, require_present: bool = True) -> Iterator[tuple[str, smt.Term]]:
    """Try concrete short strings before arbitrary order representatives.

    An absent input slot has no pinned payload during replay. Make the
    string-bearing rows present so speculative size checks see concrete
    strings too. A demand diagnostic can leave presence free to allow
    empty probes. This is a search hint, never a premise for a verdict.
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
    predicate_fields = problem.model.text_predicate_sources.intersection(fields)
    # A range test on another field may need values strictly between
    # the literals. Try grounding only direct predicate inputs first.
    focused = require_present and bool(predicate_fields) and not predicate_fields.issuperset(active)
    sample, pins = [], []

    def suggest(cell):
        choices = per_input.get(cell.value, literals)
        return smt.or_(cell.is_null, *(smt.eq(cell.value, term) for term in choices))

    for rows in problem.witness.values():
        for row in rows:
            strings = [c for c in row.cells.values() if c.type in STRING_TYPES]
            if not strings:
                continue
            if require_present:
                sample.append(row.present)
                pins.append(row.present)
            for cell in strings:
                hint = suggest(cell)
                pins.append(hint)
                if focused:
                    if cell.value in predicate_fields or cell.value in per_input:
                        sample.append(hint)
                elif cell.value in active or cell.value in per_input or cell.value.operation != "symbol":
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


def _visible_inputs(problem: Problem):
    fields = (c.value for rows in problem.witness.values() for r in rows for c in r.cells.values())
    return smt.referenced_symbols((problem.semantic_mismatch.predicate,), fields)


def short_text_join(problem: Problem) -> smt.Term | None:
    """Try two parsed values and either one or two matching records.

    Give the parsed rows different leading integer keys. Let each other
    table refer to either key. A row with several required integers can
    hold multiple references. Try repeating it for the first two literal
    dates so the two groups can both have a nonzero total. These are
    guesses about the data, never inferred schema constraints.
    """
    samples = dict(problem.model.text_samples)
    if not samples or not problem.model.abstract_text or problem.model.routes is not None:
        return None
    sizes = [len(rows) for rows in problem.witness.values()]
    if len(sizes) < 2 or sum(sizes) > MAX_PAGE_SAMPLE or not any(n > 1 for n in sizes):
        return None
    literals = sample_atoms(problem.script)
    if not literals:
        return None
    shortest = literals[0][1]
    visible = _visible_inputs(problem)
    tables = []
    paired = False
    for rows in problem.witness.values():
        if not rows:
            continue
        fields = [c for c in rows[0].cells.values() if c.value in visible]
        lookup = any(c.value in samples for c in fields)
        repeat = len(rows) >= 2 and sum(c.type in INTEGER_TYPES and c.is_null == smt.FALSE for c in fields) > 1
        paired |= repeat and not lookup
        tables.append((rows, lookup, repeat))
    pins = []
    for rows, lookup, repeat in tables:
        for i, row in enumerate(rows, 1):
            if i > (2 if lookup or repeat else 1):
                pins.append(smt.not_(row.present))
                continue
            pins.append(row.present)
            first = True
            for cell in row.cells.values():
                if cell.value not in visible:
                    continue
                secondary = lookup and not first and cell.type in INTEGER_TYPES
                if not secondary:
                    pins.append(smt.not_(cell.is_null))
                if cell.type in INTEGER_TYPES:
                    key = smt.eq(cell.value, smt.int_value(i) if first else smt.ONE)
                    if secondary or (first and not lookup and i == 1):
                        key = smt.or_(key, smt.eq(cell.value, smt.int_value(2)))
                    pins.append(key)
                    first = False
                elif dtype := decimal.parse_type(cell.type):
                    unit = 10**dtype.scale if dtype.integral_digits else 1
                    pins.append(smt.eq(cell.value, smt.int_value(unit)))
                elif cell.type in STRING_TYPES:
                    choices = samples.get(cell.value, (shortest,))
                    if paired and len(choices) >= 2:
                        choices = (choices[i - 1],)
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
    # Comparing the inputs of a complete terminal sort still retains all
    # rows and an exact mismatch. Exclude row-lifting and discharged proofs.
    return (not problem.diagnostic_only
            and not problem.requires_replay and not problem.list_parameters
            and problem.method is None
            and sum(map(len, problem.witness.values())) <= 256)


def _paired_amounts(tables, visible, *, separate_keys: bool) -> smt.Term | None:
    """Two distinct totals can differ from their shared mean.

    Try small positive amounts. Allow a NULL grouping column in a
    singleton table to expose a changed key when reattaching the mean.
    For several varying inputs, try 1 and 2 as the first required
    integer in each row. This can give the same join two distinct
    groups. Leave other integer payloads and hidden storage keys free.
    """
    pins = []
    amounts = False
    for table in tables:
        for i, row in enumerate(table):
            pins.append(row.present)
            first = separate_keys and len(table) == 2
            for cell in row.cells.values():
                if cell.value not in visible:
                    continue
                if first and cell.type in INTEGER_TYPES and cell.is_null == smt.FALSE:
                    first = False
                    pins.append(smt.eq(cell.value, smt.int_value(i + 1)))
                elif cell.type in INTEGER_TYPES and cell.is_null != smt.FALSE:
                    pins.append(cell.is_null if len(table) == 1 else smt.not_(cell.is_null))
                elif len(table) == 2 and (dtype := decimal.parse_type(cell.type)) and dtype.integral_digits:
                    amounts = True
                    value = smt.int_value((1 + 2 * i) * 10**dtype.scale)
                    pins.extend((smt.not_(cell.is_null), smt.eq(cell.value, value)))
    return smt.and_(*pins) if amounts else None


def restricted_schedule(problem: Problem) -> smt.Term:
    """Prefer one direction of a scheduled mismatch on a fixed database.

    The outcome comparison normally lists unmatched executions after
    the checks for empty languages. Suggest its last disjunct. The
    search still requires the complete in-domain mismatch, and a miss
    leaves every direction available for the ordinary solver.
    """
    branches = problem.mismatch_branches
    if problem.sufficient_proofs and branches and len(branches) > 1 and branches[-1].predicate != smt.FALSE:
        return branches[-1].predicate
    return smt.TRUE


def joined_group(problem: Problem) -> smt.Term | None:
    """Try one common integer key across many rows of one joined input.

    Leave storage-only fields free. A hidden key can make all input rows
    unique while every visible join key is identical. A one-row lookup
    can also supply a NULL key or an absent scalar value. In a two-row
    input, try distinct keys and a larger first amount to exceed the group mean.
    """
    if not _can_sample_rows(problem) or len(problem.witness) < 2:
        return None
    sizes = sorted(len(rows) for rows in problem.witness.values() if len(rows) > 1)
    paired = len(problem.witness) > 2 and 2 <= len(sizes) <= MAX_PAGE_SAMPLE // 2 and sizes[-1] == 2
    if not paired and (not sizes or not 3 <= sizes[-1] <= MAX_PAGE_SAMPLE or sizes[:-1] not in ([], [2])):
        return None
    visible = _visible_inputs(problem)
    if paired:
        return _paired_amounts(problem.witness.values(), visible, separate_keys=len(sizes) > 2)
    pins = [row.present for table in problem.witness.values() for row in table]
    for table in problem.witness.values():
        for i, row in enumerate(table):
            first = True
            for name, cell in row.cells.items():
                if cell.value not in visible:
                    continue
                if len(table) == 1 and cell.type in INTEGER_TYPES:
                    pins.append(smt.or_(cell.is_null, smt.eq(cell.value, smt.ONE)))
                    continue
                pins.append(smt.not_(cell.is_null))
                if cell.type in INTEGER_TYPES:
                    value = i + 1 if first and len(table) == 2 else 1
                    pins.append(smt.eq(cell.value, smt.int_value(value)))
                    first = False
                elif len(table) == 2 and (dtype := decimal.parse_type(cell.type)) and dtype.integral_digits:
                    amount = (3 if i == 0 else 1) * 10**dtype.scale
                    pins.append(smt.eq(cell.value, smt.int_value(amount)))
                elif i:
                    pins.append(smt.eq(cell.value, table[0].cells[name].value))
    return smt.and_(*pins)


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
