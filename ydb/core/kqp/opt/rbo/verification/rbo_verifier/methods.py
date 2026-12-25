"""Named reductions accepted by the plan checker.

A method describes the checked step. It cannot confer a verdict. The Problem
also carries the actual mismatch and every outstanding domain obligation.
The public codes are stable across renames of checkers and Python symbols.
"""

from enum import Enum, unique


@unique
class Method(Enum):

    # Bag and sequence equality
    BAG = (
        "logical_bag_congruence", "logical_proofs",
        "Match relational inputs, output multiplicities and any required order, including observable errors.",
    )
    PROJECTION = (
        "logical_projection_congruence", "projection_congruence",
        "Trace result fields through projections and check that dropping fields preserves demand and ordering.",
    )
    SORT_LIMIT = (
        "logical_sort_limit_congruence", "projection_congruence",
        "Match ordering and the returned interval after expanding the top sort.",
    )
    UNION = (
        "logical_union_reassociation", "projection_congruence",
        "Reassociate UNION ALL inputs while preserving duplicate rows and the observed layout.",
    )
    SHARED_SUBTREE = (
        "logical_shared_subtree_congruence", "shared_subtrees",
        "Compare shared subplans in their enclosing contexts, preserving correlated choices.",
    )

    # Scalar demand and subqueries
    DOMAIN = (
        "logical_domain_congruence", "dependent_domain",
        "Check when a dependent lookup domain can be removed without changing results.",
    )
    CHECKED_FILTER = (
        "logical_checked_filter_congruence", "subquery_congruence",
        "Pair scalar checks with their filter gates and the rows demanded by the enclosing limit.",
    )
    MEMBERSHIP = (
        "logical_membership_scalar_congruence", "physical_congruence",
        "Match membership tests and which failing scalar lookups reach them.",
    )
    KEYED_SCALAR = (
        "logical_keyed_scalar_congruence", "keyed_scalar",
        "Match correlated lookups per key, including empty and multiple matches.",
    )
    GLOBAL_SCALAR = (
        "logical_global_scalar_congruence", "global_scalar",
        "Match uncorrelated scalar values and when their cardinality errors are visible.",
    )
    RETURNED_SCALARS = (
        "logical_returned_scalars", "returned_scalars",
        "Preserve scalar lookups demanded by returned rows, including pages.",
    )
    SUBQUERY_GROUP = (
        "logical_subquery_group_congruence", "subquery_congruence",
        "Compare Boolean subqueries with grouped forms, including empty groups and NULLs.",
    )
    GUARDED = (
        "logical_guarded_congruence", "logical_proofs",
        "Match results inside the modeled domain. The solver must still rule out every reachable exclusion.",
    )

    # Aggregates and partial expressions
    SCAN_REDUCTION = (
        "logical_scan_reduction", "logical_congruence",
        "Match Decimal reductions on the same scan inputs under the declared bounds.",
    )
    REDUCTION_PROJECTION = (
        "logical_reduction_projection", "reduction_projection",
        "Prove every observed field independently while preserving the joint result and required order.",
    )
    LOOKUP_REDUCTION = (
        "logical_lookup_reduction", "lookup_reduction",
        "Check a lookup transformation against the rows contributing to each reduction.",
    )
    KEY_AVERAGE = (
        "logical_key_average", "key_average",
        "Check the identity for an average whose argument is fixed by the group key.",
    )
    PRODUCT_REDUCTION = (
        "logical_product_reduction", "product_reduction",
        "Match aggregate inputs and multiplicities across product rewrites.",
    )
    SPLIT_AGGREGATE = (
        "logical_split_aggregate_congruence", "split_aggregate",
        "Match direct and split reductions, checking the state, grouping and allowed schedules.",
    )
    CHECKED_CONCAT = (
        "logical_checked_concat_congruence", "logical_proofs",
        "Match checked concatenations and prove that the rewrite preserves observable failures.",
    )

    # Native structure and window programs
    ARCHIVE_IDENTITY = (
        "native_archive_identity", "../native_adapter/constant_context",
        "Match the retained native programs including implementation choices.",
    )
    NATIVE_EXPRESSION = (
        "native_expression_congruence", "../native_adapter/constant_context",
        "Match the native contexts after checked expression simplifications.",
    )
    GROUPED_JOIN = (
        "native_grouped_join_congruence", "grouped_join",
        "Match a grouped join with its retained native implementation under the input bounds.",
    )
    WINDOW = (
        "native_window_congruence", "window_proof",
        "Match all window steps and the original ordered result interface.",
    )
    WINDOW_COUNT_ORDER = (
        "native_window_count_order", "window_proof",
        "Match the window count pipeline after checking assignment and the Uint64 count bound.",
    )
    PARTITION = (
        "native_partition_expansion", "window_proof",
        "Check partition keys, kernels and accumulator bounds for the expanded window.",
    )
    SCALAR_PRODUCT = (
        "native_scalar_product_pruning", "window_proof",
        "Check the remaining partition reductions after pruning a scalar product.",
    )

    # Physical and buffered results
    PHYSICAL = (
        "physical_plan_congruence", "physical_congruence",
        "Match a staged endpoint to its logical plan, checking routing, local limits and ordering.",
    )
    BUFFERED_SCALAR = (
        "buffered_scalar_cardinality", "bundle",
        "Use a common scalar failure to mask all buffered slots outside a tighter table cap.",
    )

    # SMT with a lifting argument
    SINGLE_ROW_BAG = (
        "single_row_bag_smt", "row_lifting",
        "Compare a singleton by SMT after proving that bag equality lifts to the requested bound.",
    )
    SINGLE_ROW_ORDERED = (
        "single_row_ordered_smt", "row_lifting",
        "Compare a singleton by SMT after checking the common order, slice and row-local computation.",
    )

    def __init__(self, code: str, checker: str, claim: str):
        self.code = code
        self.checker = checker
        self.claim = claim

    @property
    def needs_singleton_check(self) -> bool:
        return self in (Method.SINGLE_ROW_BAG, Method.SINGLE_ROW_ORDERED)
