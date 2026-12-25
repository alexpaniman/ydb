"""Find candidate inputs and prove a mismatch survives admissible choices.

Sample predicates can produce witnesses. Their failure is never a proof.
An abstract candidate needs a second query with only the inputs fixed.
"""

from __future__ import annotations

from dataclasses import replace
from heapq import nsmallest
from pathlib import Path
from typing import Iterator, Mapping

from . import floating, smt, smt_process
from .methods import WitnessMethod
from .outcomes import MismatchBranch
from .problem import Problem
from .relation import BoundedChoice
from .smt_process import SolverBudget
from .types import DOUBLE, INTEGER_TYPES, OPAQUE_INPUT_TYPES, STRING_TYPES, integer_bounds, supports_parameter
from .witness import term_value, text_witness_error


def input_constraints(problem: Problem, values: Mapping[str, bool | int | str]) -> smt.Term:
    """Keep the decoded input possible under every interpretation of the calls."""
    pins = []
    strings = []

    def flag(term):
        enabled = term_value(term, values)
        pins.append(term if enabled else smt.not_(term))
        return enabled

    def pin(cell):
        if flag(cell.is_null):
            return
        if cell.type == "Bool":
            flag(cell.value)
        elif cell.type in STRING_TYPES:
            strings.append((cell.value, term_value(cell.value, values)))
        else:
            pins.append(smt.eq(cell.value, smt.int_value(term_value(cell.value, values))))

    for rows in problem.witness.values():
        for row in rows:
            if flag(row.present):
                for cell in row.cells.values():
                    pin(cell)
    for parameter in problem.parameters.values():
        pin(parameter)
    if strings:
        pins.append(problem.script.preserve_input_order(strings))
    return smt.and_(*pins)


def _literal_text_candidate(problem: Problem) -> smt.Term | None:
    """Try concrete short strings before arbitrary order representatives.

    An absent input slot has no pinned payload during replay. Make the
    string-bearing rows present so speculative size checks see concrete
    strings too. This is a search hint, never a premise for a verdict.
    """
    if not problem.abstract_text:
        return None
    literals = nsmallest(16, problem.script.literal_atoms(), key=lambda pair: len(pair[0]))
    if not literals:
        return None
    pins = []

    def suggest(cell):
        return smt.or_(cell.is_null, *(smt.eq(cell.value, term) for _, term in literals))

    for rows in problem.witness.values():
        for row in rows:
            fields = [suggest(c) for c in row.cells.values() if c.type in STRING_TYPES]
            if fields:
                pins.append(row.present)
                pins.extend(fields)
    pins.extend(suggest(c) for c in problem.parameters.values() if c.type in STRING_TYPES)
    return smt.and_(*pins) if pins else None


def _small_numeric_candidate(problem: Problem, *, include_zero: bool) -> smt.Term:
    """Search hint only. The replay query uses the decoded inputs instead."""
    # Avoid a spurious difference between two unspecified NaN payloads
    # when both operands are zero. Constants can still force zero.
    sample = tuple(x for x in floating.REPLAY_INTEGERS if include_zero or x > 0)
    numbers = tuple(map(smt.int_value, sample))
    bits = tuple(map(floating.exact_bits, sample))
    # Floor, ceil and truncation agree on every integral sample.
    if any(name == "round" or name in floating.ROUNDING_RESULTS for name, _ in problem.binary64_primitives):
        bits += tuple(map(floating.exact_bits, floating.REPLAY_FRACTIONS))

    def small(cell):
        domain = bits if cell.type == "Double" else numbers if cell.type in INTEGER_TYPES else ()
        return smt.or_(*(smt.eq(cell.value, value) for value in domain)) if domain else smt.TRUE

    return smt.and_(*(small(c) for rows in problem.witness.values() for row in rows for c in row.cells.values()),
                    *(small(c) for c in problem.parameters.values()))


def single_double_candidate(problem: Problem) -> smt.Term | None:
    """Try one contribution before a change of addition order can mask a changed argument."""
    constraints = []
    for rows in problem.witness.values():
        if not rows:
            continue
        columns = [cell for cell in rows[0].cells.values() if cell.type == "Double"]
        if not columns:
            continue
        constraints.extend(smt.not_(row.present) for row in rows[1:])
        for cell in columns:
            constraints.append(smt.or_(smt.eq(cell.value, floating.ZERO.bits), smt.eq(cell.value, floating.ONE.bits)))
    return smt.and_(*constraints) if constraints else None


def _double_pair_candidate(problem: Problem) -> smt.Term | None:
    """Try duplicate or unequal contributions whose sums and means are sampled."""
    if len(problem.witness) != 1:
        return None
    rows, = problem.witness.values()
    if len(rows) < 2 or not any(c.type == "Double" for c in rows[0].cells.values()):
        return None
    # 1+1 exposes lost multiplicity. For 1+0 both the sum and the
    # mean (1/2) are covered by replay_facts. Integer keys may differ.
    hints = [smt.not_(r.present) for r in rows[2:]]
    for index, row in enumerate(rows[:2]):
        hints.append(row.present)
        for cell in row.cells.values():
            if cell.type != "Double" and cell.type not in INTEGER_TYPES:
                continue
            hints.append(smt.not_(cell.is_null))
            one = smt.eq(cell.value, floating.ONE.bits if cell.type == "Double" else smt.ONE)
            hints.append(one if index == 0 else smt.or_(one, smt.eq(cell.value, smt.ZERO)))
    return smt.and_(*hints)


def _repeated_numeric_candidate(problem: Problem) -> smt.Term | None:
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


def _disjoint_replay_impossible(problem: Problem, solver: str | Path, budget: SolverBudget) -> bool:
    """Test a necessary condition for a disjoint witness.

    A replay must rule out the blocker for *every* choice assignment.
    In particular it must do so with every free choice set to zero.
    The blocker still checks the enabled guards, so an illegal schedule
    cannot manufacture agreement. Leave all inputs and operations free.
    Even a proof of overlap says nothing about the other outcomes.
    """
    blocker = problem.disjointness_blocker
    if blocker is None or not problem.can_check_disjointness:
        return False
    probe = budget.share(4, 2000)
    if probe is None:
        return False
    choices = problem.script.quantified_choice_dependencies((blocker,))
    if not choices:
        return False
    predicate = smt.and_(smt.not_(blocker), *(smt.eq(c, smt.ZERO) for c in choices))
    branch = MismatchBranch("possible_disjoint_input", predicate)
    query = smt_process.query_obligation(problem.probe(branch), solver, (), probe, branch)
    return query.status == "unsat"


def _language_agreement(script: smt.Script, mismatch: smt.Term) -> smt.Term:
    """Negate the existence of an unmatched execution, not one assignment.

    The ordinary mismatch leaves the source choices free for SAT and
    binds the responding choices locally. On replay a function can make
    the languages equal only if no source choices witness a mismatch.
    Keep the response quantifiers and all enabledness conditions intact.
    """
    choices = script.quantified_choice_dependencies((mismatch,))
    if not choices:
        return smt.not_(mismatch)
    ranges = (test for c in choices for test in BoundedChoice(c, script.quantified_choice_bound(c)).range_constraints())
    return smt.not_(smt.exists(choices, smt.and_(mismatch, *ranges)))


def forced_on_input(problem, solver, budget, fixed_input, claim, limit_ms=None):
    """Require UNSAT for every way to refute the claim on this input."""
    alternative = MismatchBranch("refute_on_input", smt.and_(fixed_input, smt.not_(claim)))
    check = smt_process.query_obligation(problem.probe(alternative), solver, (), budget,
                              alternative, check_limit_ms=limit_ms)
    return check.status == "unsat"


def _replayed_error_side(problem, solver, budget, fixed_input):
    """Classify an established mismatch only if its direction is forced.

    The candidate model can pick a favorable function interpretation.
    Try to refute each error-only versus success-only claim afresh,
    retaining just the same input and independently established facts.
    """
    flags = problem.witness_errors
    if not flags or not smt.model_flags(flags):
        return None
    for side, status in zip(("before", "after"), flags, strict=True):
        if status == smt.FALSE:
            continue
        if forced_on_input(problem, solver, budget, fixed_input, status, limit_ms=250):
            return side
    return None


def confirm_witness(problem, solver, requested, budget, *, ground_hint=None):
    """Prove a concrete input distinguishes the plans for every interpretation.

    An abstract model only suggests the input. Leave every admissible
    function graph possible on the second check. Preserve comparisons
    without pinning nonliteral input ranks relative to function results.
    """
    binary64 = problem.can_check_disjointness
    if not (problem.abstract_udf or problem.abstract_text or binary64):
        return None
    if (problem.semantic_mismatch is None or problem.omitted_text_error or problem.abstract_integral_average
            or problem.list_parameters
            or problem.semantic_proof or callable(requested)):
        return None
    if not binary64 and (problem.semantic_mode is not None or problem.disjointness_blocker is not None):
        return None

    def concrete(cell):
        return supports_parameter(cell.type) or (binary64 and cell.type == DOUBLE)

    if not all(concrete(p) for p in problem.parameters.values()):
        return None
    # An opaque atom has no decoding to a database value. NULL does.
    # Restrict only candidate discovery. input_constraints pins each
    # null flag on replay and leaves the hidden payload unconstrained.
    nulls = []
    for rows in problem.witness.values():
        for row in rows:
            for cell in row.cells.values():
                if cell.type in OPAQUE_INPUT_TYPES and cell.is_null != smt.FALSE:
                    nulls.append(cell.is_null)
                elif not concrete(cell):
                    return None
    # A trace may ask to observe intermediate values in the candidate model.
    # Only input_constraints below decides which values can cross into replay.
    observations = tuple(dict.fromkeys((*problem.witness_values(), *requested)))
    mismatch = problem.semantic_mismatch
    # In binary64 mode the negation of the universal difference is too
    # weak for replay. It can miss an agreeing pair among other outcomes.
    blocker = problem.disjointness_blocker if binary64 else _language_agreement(problem.script, mismatch.predicate)
    guard = problem.soundness_exclusion.predicate if problem.soundness_exclusion is not None else smt.FALSE
    search = MismatchBranch("candidate_input", smt.and_(mismatch.predicate, smt.not_(guard), *nulls))
    if search.predicate == smt.FALSE:
        return None

    def find_input(probe):
        return smt_process.query_obligation(problem.probe(probe), solver, observations, budget, probe)

    def candidates():
        if ground_hint is not None:
            facts = floating.replay_facts(problem.binary64_primitives)
            probe = MismatchBranch("single_double_input", smt.and_(search.predicate, facts, ground_hint))
            candidate = find_input(probe)
            if candidate.status == "sat":
                yield candidate, facts
            return
        hint = _literal_text_candidate(problem)
        if hint is not None:
            candidate = find_input(MismatchBranch("literal_input", smt.and_(search.predicate, hint)))
            if candidate.status == "sat":
                yield candidate, smt.TRUE
        if binary64 and (pair := _double_pair_candidate(problem)) is not None:
            facts = floating.replay_facts(problem.binary64_primitives)
            # Try one simple schedule for discovery only. Zero selects
            # the unswapped visit, a single flush epoch and left folds.
            # All guards still apply and replay frees every choice.
            choices = problem.script.quantified_choice_dependencies((search.predicate,))
            probe = smt.and_(search.predicate, facts, pair, *(smt.eq(c, smt.ZERO) for c in choices))
            candidate = find_input(MismatchBranch("double_pair_input", probe))
            if candidate.status == "sat":
                yield candidate, facts
        # A SAT mismatch may just reflect two different schedules. Check
        # whether any input can pass replay before sampling more models.
        if _disjoint_replay_impossible(problem, solver, budget):
            return
        # MIN and MAX can disagree on signed-zero or NaN payloads while
        # sharing a possible outcome. Prefer small finite inputs for pure
        # bit comparisons before looking for an arbitrary mismatch.
        if binary64 and not problem.binary64_primitives and any(
                c.type == "Double" for rows in problem.witness.values() for row in rows for c in row.cells.values()):
            small = _small_numeric_candidate(problem, include_zero=False)
            candidate = find_input(MismatchBranch("finite_input", smt.and_(search.predicate, small)))
            if candidate.status == "sat":
                yield candidate, smt.TRUE
        candidate = find_input(search)
        if candidate.status != "sat":
            return
        yield candidate, smt.TRUE
        # A change in the payload of a NULL or an absent row does not
        # change the database. Require the chosen payload to be observable
        # in this search only. Replay still pins just the decoded input.
        visible = {cell.value: smt.and_(row.present, smt.not_(cell.is_null))
                   for rows in problem.witness.values() for row in rows for cell in row.cells.values()}
        visible.update((cell.value, smt.not_(cell.is_null)) for cell in problem.parameters.values())
        change = problem.script.alternate_literal_comparison(mismatch.predicate, candidate.values, visible=visible)
        if change != smt.FALSE:
            candidate = find_input(MismatchBranch("alternate_input", smt.and_(search.predicate, change)))
            if candidate.status == "sat":
                yield candidate, smt.TRUE
        if binary64 and problem.binary64_primitives:
            facts = floating.replay_facts(problem.binary64_primitives)
            probe = smt.and_(search.predicate, facts)
            # Welford reduces two copies to zero but one copy to NaN.
            # Independent orders of different values can give a spurious
            # first candidate. Try duplicates without constraining replay.
            if {"div", "sqrt"} <= dict(problem.binary64_primitives).keys():
                repeated = _repeated_numeric_candidate(problem)
                if repeated is not None:
                    small = _small_numeric_candidate(problem, include_zero=False)
                    candidate = find_input(MismatchBranch("repeated_input", smt.and_(probe, small, repeated)))
                    if candidate.status == "sat":
                        yield candidate, facts
            # Zero can separate predicates such as x+y > 0 and x*y > 0.
            # Bound inputs can also require keys outside the sample.
            for include_zero in (False, True):
                hint = _small_numeric_candidate(problem, include_zero=include_zero)
                candidate = find_input(MismatchBranch("binary64_input", smt.and_(probe, hint)))
                if candidate.status != "unsat" or hint == smt.TRUE:
                    break
            else:
                candidate = find_input(MismatchBranch("binary64_input", probe))
            if candidate.status == "sat":
                yield candidate, facts

    for candidate, facts in candidates():
        if text_witness_error(problem, candidate.values):
            continue
        # Retain only the input and independently established primitive
        # facts. Never copy a function result or schedule from the model.
        fixed_input = smt.and_(facts, input_constraints(problem, candidate.values))
        agreement = MismatchBranch("agreement_on_candidate", smt.and_(fixed_input, smt.or_(guard, blocker)))
        check = smt_process.query_obligation(problem.probe(agreement), solver, (), budget, agreement)
        if check.status == "unsat":
            side = _replayed_error_side(problem, solver, budget, fixed_input)
            evidence = WitnessMethod.DISJOINT_OUTCOMES if binary64 else WitnessMethod.FUNCTION_INDEPENDENT
            if facts != smt.TRUE:
                evidence = WitnessMethod.BINARY64_GROUND
            return replace(candidate, evidence=evidence, witness_error_side=side)
        if check.status != "sat":
            break
    return None


def _can_sample_rows(problem: Problem) -> bool:
    return (problem.semantic_mismatch is not None and bool(problem.mismatch_branches)
            and not problem.requires_replay and not problem.list_parameters
            and not problem.uses_structural_reduction
            and sum(map(len, problem.witness.values())) <= 256)


def bit_candidates(problem: Problem) -> Iterator[MismatchBranch]:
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
    # Leave unrelated keys, predicates and NULL flags free. Each probe
    # retains the original mismatch and only restricts its inputs.
    absent = [smt.not_(row.present) for rows in problem.witness.values() for row in rows[1:]]
    for phase in (None, 0, 1):
        pins = []
        for i, (term, mask) in enumerate(masks.items()):
            value = 1 if phase is None else (mask if i % 2 == phase else 0)
            pins.append(smt.eq(term, smt.int_value(value)))
        yield MismatchBranch("bit_input", smt.and_(problem.semantic_mismatch.predicate, *absent, *pins))


def single_row_candidate(problem: Problem) -> MismatchBranch | None:
    """Restrict the original mismatch to at most one row in each table.

    Keep the complete model, including its choices, keys and parameters.
    SAT is a witness at the requested bound. UNSAT says nothing about
    databases with more rows and must never discharge an obligation.
    """
    mismatch = problem.semantic_mismatch
    if (not _can_sample_rows(problem)
            or not any(len(rows) >= 4 for rows in problem.witness.values())
            or not smt.has_parallel_divisions(mismatch.predicate)):
        return None
    absent = [smt.not_(row.present) for rows in problem.witness.values() for row in rows[1:]]
    return MismatchBranch("single_row_candidate", smt.and_(mismatch.predicate, *absent))
