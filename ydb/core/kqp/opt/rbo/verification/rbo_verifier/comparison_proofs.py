"""Build solver obligations for two normalized collections of executions.

The canonical predicate always compares the two outcome languages.
A preferred decomposition must cover exactly that predicate. A sufficient
proof can be stronger, so failure of such a proof cannot give a witness.
"""

from __future__ import annotations

from dataclasses import dataclass, replace
from typing import TYPE_CHECKING, Mapping

from . import ordinal_proof, small_result, smt
from .observation import live_row_indices, outcome_equal_matrix, same_observation
from .outcomes import FamilyMismatch, MismatchBranch, language_mismatch

if TYPE_CHECKING:
    from .rows import Outcome, Relation, RelationFamily
    from .scalar import Encoder as ScalarEncoder


# Preferred keyed comparison is a solver-shape optimization, so keep both its
# branch fan-out and the row-pair cell work independently auditable.  Falling
# back to the ordinary exact decomposition preserves semantics at either cap.
MAX_PREFERRED_KEYED_MISMATCH_BRANCHES = 64
MAX_PREFERRED_KEYED_MISMATCH_COMPARISONS = 256
MIN_GROUPED_PHYSICAL_OUTCOMES = 16
GROUPED_MISMATCH_BRANCH_WIDTH = 4


@dataclass(frozen=True, slots=True)
class FamilyComparison:
    """The exact normalized outcome pairs used by family equivalence."""

    left: RelationFamily
    right: RelationFamily
    ordered: bool
    pair_equal: tuple[tuple[smt.Term, ...], ...]
    mismatch: FamilyMismatch


def compare_normalized(
    left: RelationFamily,
    right: RelationFamily,
    scalar: ScalarEncoder,
    ordered: bool,
) -> FamilyComparison:
    """Bind the proof and the diagnostic matrix to the same executions."""
    equal = outcome_equal_matrix(left, right, scalar, ordered)
    mismatch = _family_mismatch(left, right, scalar, ordered, equal)
    return FamilyComparison(left, right, ordered, equal, mismatch)


def _count_hint(left: Outcome, right: Outcome) -> smt.Term | None:
    """A search suggestion for expensive tie orders or wide join payloads.

    Counts can depend on choices or belong to a failing execution. The
    solver must check the actual mismatch on any proposed input.
    """
    slots = max(len(left.relation.rows), len(right.relation.rows))
    choices = max(len(left.choices), len(right.choices))
    if slots > 36 or (slots < 4 and choices < 3):
        return None

    def size(o: Outcome) -> smt.Term:
        return smt.add(*(smt.ite(row.present, smt.ONE, smt.ZERO) for row in o.relation.rows))

    # A window can change row presence before even an unordered result.
    # Invalid positions can suggest inputs that no execution can use.
    hint = smt.and_(left.enabled, right.enabled, smt.not_(smt.eq(size(left), size(right))))
    return None if hint == smt.FALSE else hint


def aligned_observation(left: Outcome, right: Outcome) -> smt.Term | None:
    """Optional strengthening for a bijection of two choice vectors."""
    if not left.choices or not right.choices or any(c.candidate is None for c in left.choices):
        return None
    same = ordinal_proof.aligned_sequences(left.relation, right.relation)
    return None if same is None else same_observation(left, right, same)


def _family_mismatch(
    left: RelationFamily,
    right: RelationFamily,
    scalar: ScalarEncoder,
    ordered: bool,
    left_to_right_equal: tuple[tuple[smt.Term, ...], ...],
) -> FamilyMismatch:
    universal = scalar.binary64 is not None
    aligned = None
    single = None
    if ordered and not universal and len(left.outcomes) == len(right.outcomes) == 1:
        a, b = left.outcomes[0], right.outcomes[0]
        single = small_result.single_row_comparison(a, b, scalar)
        aligned = aligned_observation(a, b)
    mismatch = language_mismatch(
        left.outcomes, right.outcomes, left_to_right_equal, universal=universal, aligned_observation=aligned,
    )
    if len(left.outcomes) == len(right.outcomes) == 1:
        a, b = left.outcomes[0], right.outcomes[0]
        proof = single or small_result.empty_results(a, b, scalar)
        if proof is not None:
            mismatch = replace(mismatch, sufficient_proofs=(proof, *mismatch.sufficient_proofs))
        elif (hint := _count_hint(a, b)) is not None:
            mismatch = replace(mismatch, input_hint=hint)
    if universal or mismatch.preferred_branches:
        return mismatch
    preferred = _preferred_keyed_mismatch_branches(left, right, scalar, ordered)
    if preferred is None:
        # A canonical P-or-P probe followed by P restarts the same proof with
        # less time. Select the one complete predicate before solver timing.
        preferred = _preferred_singleton_mismatch_branches(mismatch)
        if preferred is not None:
            a, b = left.outcomes[0], right.outcomes[0]
            if (a.error != b.error and a.enabled == b.enabled == smt.TRUE
                    and not (a.choices or b.choices or a.decisions or b.decisions)):
                # A status difference needs no comparison of result payloads.
                # Both errors agree. On joint success retain the full original
                # mismatch, including duplicate counts and observable ordering.
                success = smt.and_(smt.not_(a.error), smt.not_(b.error), preferred[0].predicate)
                preferred = _error_only_branches(a, b) + (MismatchBranch("successful_results_differ", success),)
    if preferred is None and len(left.outcomes) == 1 and len(right.outcomes) >= MIN_GROUPED_PHYSICAL_OUTCOMES:
        # One logical outcome against many physical schedules benefits from
        # small exact disjunctions. Every original branch, including the two
        # language-nonemptiness checks and the final short group, is retained.
        # Multiple logical outcomes keep the canonical-first strategy.
        width = GROUPED_MISMATCH_BRANCH_WIDTH
        preferred = tuple(
            MismatchBranch(f"outcome_group_{index // width}", smt.or_(
                *(branch.predicate for branch in mismatch.branches[index:index + width])
            ))
            for index in range(0, len(mismatch.branches), width)
        )
    return replace(mismatch, preferred_branches=preferred)


def _error_only_branches(left: Outcome, right: Outcome) -> tuple[MismatchBranch, ...]:
    """Directional failures for two singleton languages without execution choices."""
    enabled = smt.and_(left.enabled, right.enabled)
    branches = (
        MismatchBranch("preferred_left_error_only", smt.and_(enabled, left.error, smt.not_(right.error)),
                       witness_error_side="before"),
        MismatchBranch("preferred_right_error_only", smt.and_(enabled, smt.not_(left.error), right.error),
                       witness_error_side="after"),
    )
    return tuple(b for b in branches if b.predicate != smt.FALSE)


def _preferred_keyed_mismatch_branches(
    left: RelationFamily,
    right: RelationFamily,
    scalar: ScalarEncoder,
    ordered: bool,
) -> tuple[MismatchBranch, ...] | None:
    """Return an exact small portfolio for two certified total sequences.

    A shared positional NULL-safe key contained in an identical positional
    order makes each side's sequence tie-free.  Equality then reduces to
    bidirectional key inclusion and equality of the non-key payload at each
    matching key.  Every other shape deliberately retains the general family
    comparison.
    """

    if not ordered or len(left.outcomes) != 1 or len(right.outcomes) != 1:
        return None
    left_outcome = left.outcomes[0]
    right_outcome = right.outcomes[0]
    if (
        left_outcome.choices
        or right_outcome.choices
        or left_outcome.decisions
        or right_outcome.decisions
    ):
        return None
    left_relation = left_outcome.relation
    right_relation = right_outcome.relation
    if not left_relation.sequence or not right_relation.sequence:
        return None
    if len(left_relation.columns) != len(right_relation.columns):
        return None
    if any(
        (
            left_column.type,
            left_column.nullable,
            left_column.integral_avg_rank,
        )
        != (
            right_column.type,
            right_column.nullable,
            right_column.integral_avg_rank,
        )
        for left_column, right_column in zip(
            left_relation.columns,
            right_relation.columns,
        )
    ):
        return None

    def column_positions(relation: Relation) -> dict[str, int] | None:
        positions = {
            column.name: index
            for index, column in enumerate(relation.columns)
        }
        return positions if len(positions) == len(relation.columns) else None

    left_positions = column_positions(left_relation)
    right_positions = column_positions(right_relation)
    if left_positions is None or right_positions is None:
        return None
    left_key = left_relation.null_safe_unique_key
    right_key = right_relation.null_safe_unique_key
    if left_key is None or right_key is None:
        return None
    if any(name not in left_positions for name in left_key) or any(
        name not in right_positions for name in right_key
    ):
        return None
    left_key_positions = frozenset(left_positions[name] for name in left_key)
    right_key_positions = frozenset(right_positions[name] for name in right_key)
    if not left_key_positions or left_key_positions != right_key_positions:
        return None

    def order_signature(
        relation: Relation,
        positions: Mapping[str, int],
    ) -> tuple[tuple[int, bool, bool, str | None], ...] | None:
        if relation.order is None:
            return None
        if any(item.column not in positions for item in relation.order):
            return None
        return tuple(
            (
                positions[item.column],
                item.ascending,
                item.nulls_first,
                item.comparison,
            )
            for item in relation.order
        )

    left_order = order_signature(left_relation, left_positions)
    right_order = order_signature(right_relation, right_positions)
    if left_order is None or left_order != right_order:
        return None
    ordered_positions = frozenset(item[0] for item in left_order)
    if not left_key_positions <= ordered_positions:
        return None

    left_live = live_row_indices(left_relation.rows)
    right_live = live_row_indices(right_relation.rows)
    payload_positions = tuple(
        index
        for index in range(len(left_relation.columns))
        if index not in left_key_positions
    )
    smaller_count = min(len(left_live), len(right_live))
    branch_count = (
        4
        + len(left_live)
        + len(right_live)
        + smaller_count * len(payload_positions)
    )
    comparison_count = len(left_live) * len(right_live) * (
        2 * len(left_key_positions)
        + len(payload_positions) * (len(left_key_positions) + 1)
    )
    if (
        branch_count > MAX_PREFERRED_KEYED_MISMATCH_BRANCHES
        or comparison_count > MAX_PREFERRED_KEYED_MISMATCH_COMPARISONS
    ):
        return None

    key_positions = tuple(sorted(left_key_positions))

    def key_equal(left_index: int, right_index: int) -> smt.Term:
        left_row = left_relation.rows[left_index]
        right_row = right_relation.rows[right_index]
        return smt.and_(
            *(
                scalar.not_distinct(
                    left_row.values[left_relation.columns[position].name],
                    right_row.values[right_relation.columns[position].name],
                )
                for position in key_positions
            )
        )

    key_equalities = {
        (left_index, right_index): key_equal(left_index, right_index)
        for left_index in left_live
        for right_index in right_live
    }
    both_enabled = smt.and_(left_outcome.enabled, right_outcome.enabled)
    both_successful = smt.and_(
        both_enabled,
        smt.not_(left_outcome.error),
        smt.not_(right_outcome.error),
    )
    branches: list[MismatchBranch] = []

    def append(name: str, predicate: smt.Term) -> None:
        if predicate != smt.FALSE:
            branches.append(MismatchBranch(name, predicate))

    append(
        "preferred_left_language_empty",
        smt.not_(left_outcome.enabled),
    )
    append(
        "preferred_right_language_empty",
        smt.not_(right_outcome.enabled),
    )
    branches.extend(_error_only_branches(left_outcome, right_outcome))
    for left_index in left_live:
        left_row = left_relation.rows[left_index]
        append(
            f"preferred_left_row_{left_index}_key_missing",
            smt.and_(
                both_successful,
                left_row.present,
                smt.not_(smt.or_(
                    *(
                        smt.and_(
                            right_relation.rows[right_index].present,
                            key_equalities[left_index, right_index],
                        )
                        for right_index in right_live
                    )
                )),
            ),
        )
    for right_index in right_live:
        right_row = right_relation.rows[right_index]
        append(
            f"preferred_right_row_{right_index}_key_missing",
            smt.and_(
                both_successful,
                right_row.present,
                smt.not_(smt.or_(
                    *(
                        smt.and_(
                            left_relation.rows[left_index].present,
                            key_equalities[left_index, right_index],
                        )
                        for left_index in left_live
                    )
                )),
            ),
        )

    payload_on_left = len(left_live) <= len(right_live)
    source_relation = left_relation if payload_on_left else right_relation
    target_relation = right_relation if payload_on_left else left_relation
    source_live = left_live if payload_on_left else right_live
    target_live = right_live if payload_on_left else left_live
    side = "left" if payload_on_left else "right"
    for source_index in source_live:
        source_row = source_relation.rows[source_index]
        for position in payload_positions:
            source_name = source_relation.columns[position].name
            target_name = target_relation.columns[position].name

            def matching_payload_differs(target_index: int) -> smt.Term:
                pair = (
                    (source_index, target_index)
                    if payload_on_left
                    else (target_index, source_index)
                )
                return smt.and_(
                    target_relation.rows[target_index].present,
                    key_equalities[pair],
                    smt.not_(scalar.not_distinct(
                        source_row.values[source_name],
                        target_relation.rows[target_index].values[target_name],
                    )),
                )

            append(
                f"preferred_{side}_row_{source_index}_column_{position}_payload_mismatch",
                smt.and_(
                    both_successful,
                    source_row.present,
                    smt.or_(
                        *(matching_payload_differs(index) for index in target_live)
                    ),
                ),
            )
    return tuple(branches) or None


def _preferred_singleton_mismatch_branches(
    mismatch: FamilyMismatch,
) -> tuple[MismatchBranch, ...] | None:
    """Keep one exact obligation for two total singleton languages.

    Compare complete predicates, including guards and quantifier binders. Equal
    payloads alone do not establish equality of the two inclusion directions.
    The caller retains the canonical formula and all model-domain exclusions.
    """
    if len(mismatch.branches) != 4:
        return None
    left_empty, right_empty, left_unmatched, right_unmatched = mismatch.branches
    if left_empty.predicate != smt.FALSE or right_empty.predicate != smt.FALSE:
        return None
    if left_unmatched.predicate != right_unmatched.predicate:
        return None
    return (left_unmatched,)
