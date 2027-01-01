# Verifier reference

Start with [the proof path](../ARCHITECTURE.md) and [the theorem](THEOREM.md). These tables describe the semantic IR. The [native adapter](../native_adapter/README.md) checks which captured YQL programs can be lowered to it.

Look up a name with `python3 -m rbo_verifier --explain NAME`. Each method code links to the argument for the rule. Its lookup prints a command to run one test of the rule or a required premise.

Regenerate this file from the verification directory with `python3 -m rbo_verifier.reference > contracts/CATALOG.md`.

## Verdicts

A row bound caps each base table. Read all table and value restrictions, assumptions and the observation.

| Status | Interpretation |
| --- | --- |
| `VERIFIED_BOUNDED` | All admitted inputs in the reported domain satisfy the comparison. |
| `COUNTEREXAMPLE` | A difference exists in the model. Check the witness or the reason it could not be decoded. |
| `UNKNOWN` | The check is inconclusive. A smaller proof, projection or inclusion has only its stated scope. |
| `SCHEMA_MISMATCH` | The observable output interfaces differ. No solver witness is needed. |
| `UNSUPPORTED` | The plan, type or observation lies outside the accepted model. |
| `INVALID_ARGUMENT` | Correct the request before checking the plans. |
| `SOLVER_ERROR` | The solver process or its protocol failed. No conclusion follows. |
| `FORMULA_EMITTED` | The requested SMT obligation was written without deciding it. |
| `WITNESS_NOT_REPRODUCED` | The fixed input failed to reproduce the difference. Other inputs remain unchecked. |
| `VERIFIED_BOUNDED_CONDITIONAL` | The reported extra premises are required for equality. |
| `COUNTEREXAMPLE_CONDITIONAL` | The reported extra premises are required for this difference. |
| `NO_CANDIDATE` | The targeted diagnostic found no candidate. Overall equivalence remains open. |
| `VERIFIED_BOUNDED_FOR_SOURCE_CSV` | The proof covers the supplied source tables under the reported checks. |
| `VERIFIED_BOUNDED_FOR_SOURCE_SUBSETS` | The proof covers subsets of those sources up to the stated row limits. |
| `VERIFIED_BOUNDED_FOR_CSV_SIZE_LIMITS` | The proof uses the reported size limits derived from the CSV inputs. |
| `VERIFIED_BOUNDED_FOR_CSV_SIZE_AND_ROW_LIMITS` | The proof uses both CSV size limits and smaller row limits. |

## Proof origin

Use --explain-proof to see the checked inputs, reductions and residual solver obligations. The enclosing status decides whether those obligations were discharged. See [rbo_verifier/evidence.py](../rbo_verifier/evidence.py) and [rbo_verifier/bound_reports.py](../rbo_verifier/bound_reports.py).

| proof_origin | Interpretation |
| --- | --- |
| `structural` | A checked reduction discharges the comparison with no remaining exclusions. |
| `symbolic_rows` | Compare the complete plans on the requested symbolic input domain. |
| `reduction_and_smt` | SMT checks remaining mismatch or domain obligations after a reduction. |
| `chain` | Compose adjacent proofs with matching archives, observations, bounds and premises. |
| `inherited` | Restrict a proof at implied_by_row_bound to a smaller input domain. |

## Checked reductions

A reduction may leave SMT or domain obligations. Only the enclosing verdict establishes its scope.

| Code | Source | What it checks |
| --- | --- | --- |
| [`logical_bag_congruence`](../TRUSTED_CORE.md#logical-bag-signatures) | [rbo_verifier/logical_proofs.py](../rbo_verifier/logical_proofs.py) [test](../ut/test_logical_congruence.py) | Match relational inputs, output multiplicities and any required order, including observable errors. |
| [`logical_projection_congruence`](../TRUSTED_CORE.md#auditing-predicate-and-lookup-proofs) | [rbo_verifier/projection_congruence.py](../rbo_verifier/projection_congruence.py) [test](../ut/test_projection_congruence.py) | Trace result fields through projections and check that dropping fields preserves demand and ordering. |
| [`logical_sort_limit_congruence`](../TRUSTED_CORE.md#expanding-a-top-sort) | [rbo_verifier/projection_congruence.py](../rbo_verifier/projection_congruence.py) [test](../ut/test_projection_congruence.py) | Match ordering and the returned interval after expanding the top sort. |
| [`logical_union_reassociation`](../TRUSTED_CORE.md#reassociating-logical-union-all) | [rbo_verifier/projection_congruence.py](../rbo_verifier/projection_congruence.py) [test](../ut/test_projection_congruence.py) | Reassociate UNION ALL inputs while preserving duplicate rows and the observed layout. |
| [`logical_shared_subtree_congruence`](../TRUSTED_CORE.md#replaying-shared-subtrees) | [rbo_verifier/shared_subtrees.py](../rbo_verifier/shared_subtrees.py) [test](../ut/test_shared_subtrees.py) | Compare shared subplans in their enclosing contexts, preserving correlated choices. |
| [`logical_domain_congruence`](../TRUSTED_CORE.md#removing-a-distinct-lookup-domain) | [rbo_verifier/dependent_domain.py](../rbo_verifier/dependent_domain.py) [test](../ut/test_dependent_domain.py) | Check when a dependent lookup domain can be removed without changing results. |
| [`logical_checked_filter_congruence`](../TRUSTED_CORE.md#checking-join-order-under-a-scalar-filter) | [rbo_verifier/subquery_congruence.py](../rbo_verifier/subquery_congruence.py) [test](../native_adapter/tests/test_scalar_demand.py) | Pair scalar checks with their filter gates and the rows demanded by the enclosing limit. |
| [`logical_membership_scalar_congruence`](../TRUSTED_CORE.md#matching-scalar-errors-inside-membership-tests) | [rbo_verifier/physical_congruence.py](../rbo_verifier/physical_congruence.py) [test](../ut/test_physical_congruence.py) | Match membership tests and which failing scalar lookups reach them. |
| [`logical_keyed_scalar_congruence`](../TRUSTED_CORE.md#unread-groups-in-a-correlated-scalar) | [rbo_verifier/keyed_scalar.py](../rbo_verifier/keyed_scalar.py) [test](../native_adapter/tests/test_keyed_scalar.py) | Match correlated lookups per key, including empty and multiple matches. |
| [`logical_global_scalar_congruence`](../TRUSTED_CORE.md#bounding-the-rows-needed-for-an-unread-global-scalar) | [rbo_verifier/global_scalar.py](../rbo_verifier/global_scalar.py) [test](../native_adapter/tests/test_scalar_demand.py) | Match uncorrelated scalar values and when their cardinality errors are visible. |
| [`logical_returned_scalars`](../TRUSTED_CORE.md#several-scalars-in-one-result-row) | [rbo_verifier/returned_scalars.py](../rbo_verifier/returned_scalars.py) [test](../native_adapter/tests/test_returned_scalars.py) | Preserve scalar lookups demanded by returned rows, including pages. |
| [`logical_subquery_group_congruence`](../TRUSTED_CORE.md#correlated-aggregate-and-existence-predicates) | [rbo_verifier/subquery_congruence.py](../rbo_verifier/subquery_congruence.py) [test](../ut/test_logical_congruence.py) | Compare Boolean subqueries with grouped forms, including empty groups and NULLs. |
| [`logical_guarded_congruence`](../TRUSTED_CORE.md#keeping-every-unresolved-scalar-guard) | [rbo_verifier/logical_proofs.py](../rbo_verifier/logical_proofs.py) [test](../ut/test_physical_congruence.py) | Match results inside the modeled domain. The solver must still rule out every reachable exclusion. |
| [`logical_scan_reduction`](../TRUSTED_CORE.md#matching-one-scan) | [rbo_verifier/logical_congruence.py](../rbo_verifier/logical_congruence.py) [test](../native_adapter/tests/test_group_csv.py) | Match Decimal reductions on the same scan inputs under the declared bounds. |
| [`logical_reduction_projection`](../TRUSTED_CORE.md#outputs-independent-of-rounding) | [rbo_verifier/reduction_projection.py](../rbo_verifier/reduction_projection.py) [test](../ut/test_logical_congruence.py) | Prove the joint result and required order of the indicated fields without matching reduction schedules. |
| [`logical_lookup_reduction`](../TRUSTED_CORE.md#matching-visits-through-logical-lookups) | [rbo_verifier/lookup_reduction.py](../rbo_verifier/lookup_reduction.py) [test](../ut/test_lookup_reduction.py) | Check a lookup transformation against the rows contributing to each reduction. |
| [`logical_key_average`](../TRUSTED_CORE.md#averaging-a-grouping-key) | [rbo_verifier/key_average.py](../rbo_verifier/key_average.py) [test](../ut/test_key_average.py) | Check the identity for an average whose argument is fixed by the group key. |
| [`logical_product_reduction`](../TRUSTED_CORE.md#filtered-products-feeding-logical-aggregates) | [rbo_verifier/product_reduction.py](../rbo_verifier/product_reduction.py) [test](../ut/test_product_reduction.py) | Match aggregate inputs and multiplicities across product rewrites. |
| [`logical_distinct_reduction`](../TRUSTED_CORE.md#operation-traces-for-a-private-distinct) | [rbo_verifier/double_reductions.py](../rbo_verifier/double_reductions.py) [test](../ut/test_double_distinct.py) | Match representatives, visits and arithmetic operations of a single private DISTINCT expansion. |
| [`logical_split_aggregate_congruence`](../TRUSTED_CORE.md#logical-aggregates-split-across-union-all) | [rbo_verifier/split_aggregate.py](../rbo_verifier/split_aggregate.py) [test](../ut/test_logical_congruence.py) | Match direct and split reductions, checking the state, grouping and allowed schedules. |
| [`logical_split_reduction_visits`](../TRUSTED_CORE.md#independent-reduction-trees-across-a-logical-split) | [rbo_verifier/split_aggregate.py](../rbo_verifier/split_aggregate.py) [test](../ut/test_double_split.py) | Match each independent arithmetic tree across private partial aggregates and their final merge. |
| [`logical_checked_concat_congruence`](../TRUSTED_CORE.md#concatenation-in-a-logical-result) | [rbo_verifier/logical_proofs.py](../rbo_verifier/logical_proofs.py) [test](../ut/test_checked_concat.py) | Match checked concatenations and prove that the rewrite preserves observable failures. |
| [`native_archive_identity`](../TRUSTED_CORE.md#native-archive-evidence) | [native_adapter/constant_context.py](../native_adapter/constant_context.py) [test](../ut/test_row_lifting.py) | Match the retained native programs including implementation choices. |
| [`native_expression_congruence`](../TRUSTED_CORE.md#native-archive-evidence) | [native_adapter/constant_context.py](../native_adapter/constant_context.py) [test](../native_adapter/tests/test_adapter.py) | Match the native contexts after checked expression simplifications. |
| [`native_grouped_join_congruence`](../TRUSTED_CORE.md#unstaged-cbo-joins) | [rbo_verifier/grouped_join.py](../rbo_verifier/grouped_join.py) [test](../native_adapter/tests/test_window_context.py) | Match a grouped join with its retained native implementation under the input bounds. |
| [`native_window_congruence`](../TRUSTED_CORE.md#identical-logical-window-operations) | [rbo_verifier/window_proof.py](../rbo_verifier/window_proof.py) [test](../native_adapter/tests/test_window_context.py) | Match all window steps and the original ordered result interface. |
| [`native_window_count_order`](../TRUSTED_CORE.md#counting-ordered-window-rows) | [rbo_verifier/window_proof.py](../rbo_verifier/window_proof.py) [test](../native_adapter/tests/test_window_context.py) | Match the window count pipeline after checking assignment and the Uint64 count bound. |
| [`native_partition_expansion`](../TRUSTED_CORE.md#whole-partition-expansion) | [rbo_verifier/window_proof.py](../rbo_verifier/window_proof.py) [test](../native_adapter/tests/test_window_context.py) | Check partition keys, kernels and accumulator bounds for the expanded window. |
| [`native_scalar_product_pruning`](../TRUSTED_CORE.md#whole-partition-expansion) | [rbo_verifier/window_proof.py](../rbo_verifier/window_proof.py) [test](../native_adapter/tests/test_window_context.py) | Check the remaining partition reductions after pruning a scalar product. |
| [`physical_plan_congruence`](../TRUSTED_CORE.md#routed-native-aggregate-endpoints) | [rbo_verifier/physical_congruence.py](../rbo_verifier/physical_congruence.py) [test](../ut/test_logical_reductions.py) | Match a staged endpoint to its logical plan, checking routing, local limits and ordering. |
| [`buffered_scalar_cardinality`](../TRUSTED_CORE.md#using-a-common-failure-across-buffered-results) | [rbo_verifier/bundle.py](../rbo_verifier/bundle.py) [test](../ut/test_physical_congruence.py) | Use a common scalar failure to mask all buffered slots outside a tighter table cap. |
| [`single_row_bag_smt`](../TRUSTED_CORE.md#one-row-smt-for-distinct-and-limit) | [rbo_verifier/row_lifting.py](../rbo_verifier/row_lifting.py) [test](../ut/test_row_lifting.py) | Compare a singleton by SMT after proving that bag equality lifts to the requested bound. |
| [`single_row_ordered_smt`](../TRUSTED_CORE.md#one-row-smt-for-distinct-and-limit) | [rbo_verifier/row_lifting.py](../rbo_verifier/row_lifting.py) [test](../ut/test_row_lifting.py) | Compare a singleton by SMT after checking the common order, slice and row-local computation. |
| [`logical_join_support_smt`](../TRUSTED_CORE.md#two-rows-per-table-for-logical-joins) | [rbo_verifier/join_lifting.py](../rbo_verifier/join_lifting.py) [test](../ut/test_join_lifting.py) | Check up to two rows per table by SMT. Pair contributions and per-probe answers fix every multiplicity. |

## Solver, composition and diagnostics

Read the enclosing status, conditions and output positions. A diagnostic can establish only part of the claim.

| Code | Source | What it checks |
| --- | --- | --- |
| [`smt`](../TRUSTED_CORE.md#following-an-explicit-comparison) | [rbo_verifier/solver.py](../rbo_verifier/solver.py) [test](../ut/test_proof_contract.py) | Exclude a mismatch by SMT. An in-domain result still leaves the reported exclusions open. |
| [`native_pair_chain`](../TRUSTED_CORE.md#composing-a-proof-chain) | [rbo_verifier/cli.py](../rbo_verifier/cli.py) [test](../ut/test_cli_budget.py) | Compose verified adjacent pairs with the same observation, bounds and assumptions. |
| [`logical_group_input_congruence`](../TRUSTED_CORE.md#matching-logical-reduction-schedules) | [rbo_verifier/conditional_proofs.py](../rbo_verifier/conditional_proofs.py) [test](../native_adapter/tests/test_group_csv.py) | Match the complete input bags of visible groups whose AVG arguments are grouping keys. |
| [`joint_reduction_congruence`](../TRUSTED_CORE.md#matching-logical-reduction-schedules) | [rbo_verifier/conditional_proofs.py](../rbo_verifier/conditional_proofs.py) [test](../native_adapter/tests/test_group_csv.py) | Match aggregate inputs assuming the same joint choices of reduction schedules on both sides. |
| [`logical_shared_input_replay`](../TRUSTED_CORE.md#replaying-shared-subtrees) | [rbo_verifier/shared_subtrees.py](../rbo_verifier/shared_subtrees.py) [test](../ut/test_shared_subtrees.py) | Replay a shared input at every copy. This proves inclusion only in the reported direction. |
| [`physical_reduction_projection`](../TRUSTED_CORE.md#outputs-independent-of-rounding) | [rbo_verifier/conditional_proofs.py](../rbo_verifier/conditional_proofs.py) [test](../ut/test_endpoint_probe.py) | Prove the reported output positions after checking the physical fold. Other positions remain open. |
| [`keyed_scalar_demand_congruence`](../TRUSTED_CORE.md#comparing-scalar-timing-hypotheses) | [native_adapter/scalar_timing.py](../native_adapter/scalar_timing.py) [test](../native_adapter/tests/test_keyed_scalar.py) | Match per-key scalar demand under the reported error timing assumption. |
| [`scalar_demand_congruence`](../TRUSTED_CORE.md#comparing-scalar-timing-hypotheses) | [native_adapter/scalar_timing.py](../native_adapter/scalar_timing.py) [test](../native_adapter/tests/test_scalar_demand.py) | Match scalar demand under the reported error timing assumption. |
| [`scalar_timing_smt`](../TRUSTED_CORE.md#comparing-scalar-timing-hypotheses) | [native_adapter/scalar_timing.py](../native_adapter/scalar_timing.py) [test](../native_adapter/tests/test_scalar_demand.py) | Use SMT to rule out mismatches under the reported error timing assumption. |
| [`scalar_guard_cardinality`](../TRUSTED_CORE.md#searching-for-a-scalar-failure) | [rbo_verifier/physical_congruence.py](../rbo_verifier/physical_congruence.py) [test](../native_adapter/tests/test_scalar_demand.py) | Rule out a scalar error candidate by bounding lookup multiplicity. Other differences remain possible. |
| [`scalar_guard_matches_initial_error`](../TRUSTED_CORE.md#searching-for-a-scalar-failure) | [rbo_verifier/physical_congruence.py](../rbo_verifier/physical_congruence.py) [test](../ut/test_physical_congruence.py) | Match scalar guards to initial errors. This only rules out this family of candidates. |

## Witness replay

Replay fixes the decoded inputs and leaves the remaining admissible choices free.

| Code | Source | What it checks |
| --- | --- | --- |
| [`function_independent`](../TRUSTED_CORE.md#checking-a-witness-with-abstract-functions) | [rbo_verifier/replay.py](../rbo_verifier/replay.py) [test](../ut/test_string_proof.py) | Rule out agreement and domain exclusions for every admitted function interpretation on the same input. |
| [`scalar_guard_separation`](../TRUSTED_CORE.md#separating-results-with-an-optional-scalar-error) | [rbo_verifier/replay.py](../rbo_verifier/replay.py) [test](../native_adapter/tests/test_scalar_demand.py) | Show that just one result may fail a scalar count check and that even ignoring the check cannot give agreement. |
| [`disjoint_outcomes`](../TRUSTED_CORE.md#checking-a-witness-with-abstract-functions) | [rbo_verifier/replay.py](../rbo_verifier/replay.py) [test](../ut/test_schedule_proofs.py) | Rule out any common outcome and domain exclusions on this input with binary64 operations left abstract. |
| [`binary64_ground_replay`](../TRUSTED_CORE.md#checking-a-witness-with-abstract-functions) | [rbo_verifier/replay.py](../rbo_verifier/replay.py) [test](../ut/test_schedule_proofs.py) | Rule out agreement and exclusions using independently evaluated binary64 operations on concrete arguments. |

## Conditional comparisons

Run these commands with python3 -m native_adapter. A pair needs the original observation. A capture covers every result slot. Read the status before using any conditional conclusion. See [rbo_verifier/conditions.py](../rbo_verifier/conditions.py), [rbo_verifier/conditional_proofs.py](../rbo_verifier/conditional_proofs.py) and [rbo_verifier/bundle.py](../rbo_verifier/bundle.py).

| Command | Pair field | Capture field | Contracts | Extra premise |
| --- | --- | --- | --- | --- |
| `verify-group-bound` | before_aggregates | initial_aggregates | - | Each reported input group has at most --max-group-rows rows. |
| `verify-scalar-lookups` | - | initial_scalar_lookups | - | Each reported Initial scalar lookup returns at most one row. |
| `verify-avg-inputs` | before_average_inputs | initial_average_inputs | integral_avg_final_mean_v2 | Each reported integral AVG group satisfies the input check for an order-independent final mean. |
| `verify-moment-inputs` | before_moment_inputs | initial_moment_inputs | integral_avg_final_mean_v2, integral_sample_deviation_v1 | Each reported integral AVG and sample standard deviation group passes its stability check. |
| `verify-concat-inputs` | before_concat_inputs | initial_concat_inputs | concat_row_bytes_v1 | Each reported Concat input row fits the byte limit including literals and repeated arguments. |
| `verify-reduction-schedules` | matched_reductions | - | joint_reduction_schedules_v1, joint_double_reduction_schedules_v1 | Both plans admit the same joint choices for all matched reductions and uses. |

## When a model establishes a counterexample

A model suggesting a difference must satisfy the input domain. Missing replay evidence leaves the comparison inconclusive. See [rbo_verifier/witness_policy.py](../rbo_verifier/witness_policy.py) and [rbo_verifier/replay.py](../rbo_verifier/replay.py).

| Code | Accepted evidence | Required check |
| --- | --- | --- |
| `DIRECT` | Direct SAT | Decode the exact input and check any remaining text limits. |
| `FUNCTIONS` | function_independent | Fix the input and rule out agreement under every allowed function interpretation. |
| `OPTIONAL_COUNT` | scalar_guard_separation | On a fixed input with deterministic logical results, exactly one side may fail a count check. Even ignoring it must give different results under every allowed interpretation. |
| `DISJOINT` | disjoint_outcomes or binary64_ground_replay | Fix the input and rule out empty languages or any shared outcome across schedules. |
| `UNAVAILABLE` | None | The model can suggest a difference. A witness needs evidence outside this comparison. |

## Routing evidence for staged counterexamples

Read witness_routing alongside the witness method. These checks never establish equivalence. See [rbo_verifier/dq_hash.py](../rbo_verifier/dq_hash.py) and [rbo_verifier/replay.py](../rbo_verifier/replay.py).

| witness_routing | What it establishes |
| --- | --- |
| `symbolic_tasks` | One permitted task assignment exposes a difference. Check the actual partitioner. |
| `routing_independent` | The difference survives every permitted task assignment on this input. |
| `dq_hash_v2_two_tasks` | Two-output DQ HashV2 equations suffice. Unobserved calls and source placement remain free. |
| `column_shard_two_tasks` | Two MODULO_N shards have distinct reader tasks. Even independent task numbering for the scan and ColumnShardHashV1 cannot recover agreement. |

## Scalar types

NULL uses a separate Boolean flag. Sort means ordinary ORDER BY. Float and Double storage require explicit binary64 semantics and Double ordering needs a checked comparison tag. Opaque values support transport only.

| Type | Meaning | SMT | Stored | Parameter | Sort | NULL-equal join | StablePickle |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `Bool` | Boolean | Bool | yes | yes | yes | yes | yes |
| `Double` | Double | Int | yes | no | no | no | no |
| `Float` | Float | Int | yes | no | no | no | no |
| `String` | byte string | Int | yes | yes | yes | yes | yes |
| `Utf8` | byte string | Int | yes | yes | yes | yes | yes |
| `Date` | date, time or interval | Int | yes | yes | yes | yes | yes |
| `Date32` | date, time or interval | Int | yes | yes | yes | yes | no |
| `Datetime` | date, time or interval | Int | yes | yes | yes | yes | yes |
| `Datetime64` | date, time or interval | Int | yes | yes | yes | yes | no |
| `Interval` | date, time or interval | Int | yes | yes | yes | yes | no |
| `Interval64` | date, time or interval | Int | yes | yes | yes | yes | no |
| `Timestamp` | date, time or interval | Int | yes | yes | yes | yes | yes |
| `Timestamp64` | date, time or interval | Int | yes | yes | yes | yes | no |
| `TzTimestamp` | derived UTC timestamp | Int | no | no | no | no | no |
| `Int16` | fixed-width integer | Int | yes | yes | yes | yes | yes |
| `Int32` | fixed-width integer | Int | yes | yes | yes | yes | yes |
| `Int64` | fixed-width integer | Int | yes | yes | yes | yes | yes |
| `Int8` | fixed-width integer | Int | yes | yes | yes | yes | yes |
| `Uint16` | fixed-width integer | Int | yes | yes | yes | yes | yes |
| `Uint32` | fixed-width integer | Int | yes | yes | yes | yes | yes |
| `Uint64` | fixed-width integer | Int | yes | yes | yes | yes | yes |
| `Uint8` | fixed-width integer | Int | yes | yes | yes | yes | yes |
| `DyNumber` | opaque input | Int | yes | no | no | no | no |
| `JsonDocument` | opaque input | Int | yes | no | no | no | no |
| `Decimal(p,s)` | scaled Decimal | Int | yes | yes | yes | yes | yes |
| `Tuple, Struct, inner Optional` | derived product | Int | no | no | no | yes | no |
| `Void` | unit marker | Bool | no | no | no | no | no |

## Other input rules

Type identity matters even when two payloads have the same SMT sort.

| Form | Scope |
| --- | --- |
| `Decimal(p,s)` | 1 <= p <= 35, 0 <= s <= p. Scaled integer or a special value (nan, neg_inf, pos_inf). |
| `Products` | Derived values with 1..32 integer or Bool fields. A missing field and a missing product differ. Physical key packing is unsupported. |
| `List<Optional<String>>, List<String>` | External IN membership only. A list is never a stored scalar. |
| `Double` | Derived passive carrier in default mode. Explicit binary64 mode checks its own arithmetic contract. |
| `Float` | 32-bit IEEE storage in explicit binary64 mode. Extrema choose an original peer payload. |
| `String, Utf8` | Integer ranks encode byte order. Some operations also track lengths or abstract functions. |

## Canonical expression kinds

121 kinds. Arity counts expression children. Window inputs are named columns. The type checker verifies operand overloads, scopes and nullability. See [rbo_verifier/operations.py](../rbo_verifier/operations.py).

| Group | Rule | Arity | Result | Kinds |
| --- | --- | --- | --- | --- |
| `References` | input | 0 | inferred | bound, column |
| `Values` | input | 0 | declared | literal, null, parameter, void |
| `Boolean folds` | logic | 1..1023 | inferred | and, or |
| `Boolean tests` | logic | 1 | inferred | exists, not |
| `Comparisons` | comparison | 2 | inferred | eq, gt, gte, lt, lte |
| `Decimal storage order` | decimal_key_order | 2 | inferred | decimal_column_lt, decimal_row_lt |
| `Static membership` | membership | 2..513 | inferred | in |
| `List membership` | membership | 1 | declared | in_parameter |
| `Branches` | conditional | 3 | declared | if, if_present |
| `Arithmetic` | arithmetic | 2 | declared | add, div, mul, rem, sub |
| `Absolute values` | absolute | 1 | declared | decimal_abs, integer_abs |
| `Extrema` | extremum | 2 | declared | greatest, least |
| `Bit operations` | bitwise | 2 | declared | bit_and, bit_or, bit_xor, rotate_left, rotate_right, shift_left, shift_right |
| `Bit complement` | bitwise | 1 | declared | bit_not |
| `Conversions` | conversion | 1 | declared | cast_decimal, cast_integral, decimal_to_int, utf8_bytes, widen_integral, wrap_integral |
| `Stable serialization` | pickle | 1 | declared | stable_pickle |
| `Product constructor` | product | 1..32 | declared | product |
| `Floating conversions` | binary64 | 1 | declared | cast_double, cast_float, double_to_int, float_to_int |
| `Double operations` | binary64 | 1 | declared | abs_double, ceil_double, floor_double, is_finite_double, is_inf_double, is_nan_double, negate_double, sqrt_double, trunc_double |
| `Double rounding` | binary64 | 2 | declared | round_double |
| `Time operations` | temporal | 1 | declared | int_to_utc, interval_from_days, interval_from_hours, interval_from_microseconds, interval_from_milliseconds, interval_from_minutes, interval_from_seconds, temporal_to_int, timestamp_from_microseconds, timestamp_from_milliseconds, timestamp_from_seconds, to_date, to_date32, to_datetime, to_datetime64, to_days, to_hours, to_interval, to_interval64, to_microseconds, to_milliseconds, to_minutes, to_seconds, to_timestamp, to_timestamp64, utc_day, utc_hour, utc_iso_week, utc_microsecond, utc_millisecond, utc_minute, utc_month, utc_ordinal, utc_second, utc_start_day, utc_start_month, utc_start_quarter, utc_start_week, utc_start_year, utc_week, utc_weekday, utc_year |
| `Text calls` | text | 1..3 | declared | text_call |
| `Partition windows` | window | 0 | declared | window_avg, window_count, window_max, window_min, window_sum |
| `Framed windows` | window | 0 | declared | window_frame_avg, window_frame_count, window_frame_max, window_frame_min, window_frame_sum |
| `Running windows` | window | 0 | declared | window_rows_max, window_rows_sum |
| `Ranking` | window | 0 | declared | window_dense_rank, window_rank, window_row_number |
| `Opaque function` | opaque | 0..1023 | declared | opaque |
| `Passive Double` | opaque | 3 | declared | opaque_double |
| `Checked concatenation` | opaque | 1..2 | declared | checked_concat |

## Scalar rules

Each rule checks an expression before symbolic execution. A window value comes from the enclosing projection. See [rbo_verifier/expression_types.py](../rbo_verifier/expression_types.py) and [rbo_verifier/scalar.py](../rbo_verifier/scalar.py).

| Rule | Type checker | SMT encoder |
| --- | --- | --- |
| `input` | `_Scope._check_input` | `Encoder._encode_input` |
| `logic` | `_Scope._check_logic` | `Encoder._encode_logic` |
| `comparison` | `_Scope._check_comparison` | `Encoder._encode_comparison` |
| `decimal_key_order` | `_Scope._check_decimal_key_order` | `Encoder._encode_decimal_key_order` |
| `membership` | `_Scope._check_membership` | `Encoder._encode_membership` |
| `conditional` | `_Scope._check_conditional` | `Encoder._encode_conditional` |
| `arithmetic` | `_Scope._check_arithmetic` | `Encoder._encode_arithmetic` |
| `absolute` | `_Scope._check_absolute` | `Encoder._encode_absolute` |
| `extremum` | `_Scope._check_extremum` | `Encoder._encode_extremum` |
| `bitwise` | `_Scope._check_bitwise` | `Encoder._encode_bitwise` |
| `conversion` | `_Scope._check_conversion` | `Encoder._encode_conversion` |
| `pickle` | `_Scope._check_pickle` | `Encoder._encode_pickle` |
| `product` | `_Scope._check_product` | `Encoder._encode_product` |
| `binary64` | `_Scope._check_binary64` | `Encoder._encode_binary64` |
| `temporal` | `_Scope._check_temporal` | `Encoder._encode_temporal` |
| `text` | `_Scope._check_text` | `Encoder._encode_text` |
| `window` | `_Scope._check_window` | `Encoder._encode_window` |
| `opaque` | `_Scope._check_opaque` | `Encoder._encode_opaque` |

## Named text calls

34 operations use text_call. A recognized name alone cannot authorize an arbitrary signature. See [rbo_verifier/operations.py](../rbo_verifier/operations.py) and [rbo_verifier/scalar.py](../rbo_verifier/scalar.py).

| Arity | Names |
| --- | --- |
| `1` | FormatDate, FormatDatetime, FormatDouble, FormatFloat, FormatInteger, FormatTimestamp, ParseDate, ParseInteger, ParseTimestamp, Size, String.AsciiToLower, String.AsciiToTitle, String.AsciiToUpper, Unicode.GetLength, Unicode.Strip, Unicode.ToLower, Unicode.ToTitle, Unicode.ToUpper, ValidateUtf8 |
| `2` | Concat, EndsWith, EndsWithIgnoreCase, EqualsIgnoreCase, ILike, Like, Re2.Grep, Re2.Match, StartsWith, StartsWithIgnoreCase, StringContains, StringContainsIgnoreCase |
| `3` | Substring, Unicode.ReplaceAll, Unicode.Substring |

## Expression effects

Read each row after type checking. Effects describe a single operation. Reusing a probe requires every operand to pass, including both branches. A declined probe can still be compared in its original evaluation context. A structural term preserves argument identity and does not authorize changing evaluation. Projections, aggregates and scans carry separate error checks. See [rbo_verifier/effects.py](../rbo_verifier/effects.py).

| Evaluation | NULL | Error check | Repeatability | Probe | Structural term | Operations |
| --- | --- | --- | --- | --- | --- | --- |
| `row expression` | required | no local error | same inputs | admit | yes | exists, product |
| `binding or value` | input declaration | no local error | same inputs | admit | no | column |
| `binding or value` | input declaration | no local error | same inputs | admit | yes | bound, literal, null, parameter, void |
| `three-valued fold` | three-valued logic | no local error | same inputs | admit | yes | and, or |
| `row expression` | propagate | no local error | same inputs | admit | yes | cast_decimal, cast_double, cast_float, in, not, utf8_bytes |
| `row expression` | required | no local error | same inputs | admit | no | decimal_column_lt, decimal_row_lt |
| `row expression` | required if null-safe | no local error | same inputs | admit | yes | eq, gt, gte, lt, lte |
| `row expression` | lookup and list mode | no local error | same inputs | decline | no | in_parameter |
| `selected branch` | branch and condition | no local error | same inputs | admit | yes | if |
| `selected branch` | branch result | no local error | same inputs | admit | yes | if_present |
| `row expression` | type-specific | no local error | same inputs | integer or enabled Decimal | yes | add, div, mul, rem, sub |
| `row expression` | propagate | no local error | same inputs | integer result | yes | widen_integral, wrap_integral |
| `row expression` | may return NULL | no local error | same inputs | integer result | yes | cast_integral, decimal_to_int, double_to_int, float_to_int, temporal_to_int |
| `row expression` | may return NULL | no local error | same inputs | UTC result | yes | int_to_utc |
| `row expression` | type-specific | no local error | same inputs | admit | yes | to_date, to_date32, to_datetime, to_datetime64, to_interval, to_interval64, to_timestamp, to_timestamp64 |
| `row expression` | type-specific | no local error | same inputs | decline | yes | bit_and, bit_not, bit_or, bit_xor, greatest, interval_from_days, interval_from_hours, interval_from_microseconds, interval_from_milliseconds, interval_from_minutes, interval_from_seconds, least, rotate_left, rotate_right, round_double, shift_left, shift_right, timestamp_from_microseconds, timestamp_from_milliseconds, timestamp_from_seconds, to_days, to_hours, to_microseconds, to_milliseconds, to_minutes, to_seconds, utc_day, utc_hour, utc_iso_week, utc_microsecond, utc_millisecond, utc_minute, utc_month, utc_ordinal, utc_second, utc_start_day, utc_start_month, utc_start_quarter, utc_start_week, utc_start_year, utc_week, utc_weekday, utc_year |
| `row expression` | propagate | no local error | same inputs | decline | yes | abs_double, ceil_double, decimal_abs, floor_double, integer_abs, is_finite_double, is_inf_double, is_nan_double, negate_double, sqrt_double, trunc_double |
| `row expression` | required | byte bound | same inputs | decline | yes | stable_pickle |
| `typed call` | call signature | see named call | same inputs | see named call | no | text_call |
| `partition and order` | type-specific | window checks | same partition and schedule | decline | no | window_avg, window_count, window_dense_rank, window_frame_avg, window_frame_count, window_frame_max, window_frame_min, window_frame_sum, window_max, window_min, window_rank, window_row_number, window_rows_max, window_rows_sum, window_sum |
| `typed call` | call signature | call contract | same function and inputs | reviewed total UDF | no | opaque |
| `typed call` | call signature | call contract | same function and inputs | decline | yes | opaque_double |
| `typed call` | call signature | byte bound | preserve evaluation site | decline | no | checked_concat |
| `typed call` | propagate | no local error | same inputs | admit | no | EndsWith, FormatDate, FormatDatetime, FormatDouble, FormatFloat, FormatInteger, FormatTimestamp, StartsWith, String.AsciiToLower, String.AsciiToTitle, String.AsciiToUpper, StringContains, Unicode.GetLength, Unicode.ReplaceAll, Unicode.Strip, Unicode.Substring |
| `typed call` | required | no local error | same inputs | admit | no | EndsWithIgnoreCase, EqualsIgnoreCase, ILike, Like, Re2.Grep, Re2.Match, StartsWithIgnoreCase, StringContainsIgnoreCase |
| `typed call` | may return NULL | no local error | same inputs | admit | no | ParseDate, ParseInteger, ParseTimestamp |
| `typed call` | may return NULL | no local error | same inputs | decline | no | ValidateUtf8 |
| `typed call` | type-specific | no local error | same inputs | decline | no | Size, Substring |
| `typed call` | propagate | byte bound | same inputs | decline | no | Concat, Unicode.ToLower, Unicode.ToTitle, Unicode.ToUpper |

## Relational nodes

Logical windows are projects with window expressions. Column order and output names are observable.

| IR class | Source | Fields | Interpretation |
| --- | --- | --- | --- |
| `EmptySource` | [rbo_verifier/relation.py](../rbo_verifier/relation.py) | id | Emit one row with no columns. This lets a scalar query run without a table. |
| `Scan` | [rbo_verifier/relation.py](../rbo_verifier/relation.py) | id, table, columns, predicate, pushed_limit, predicate_columns, storage, open_error, error_on_nonempty | Check range errors on open and filter initialization on the first input row. Filter shared rows and expose the requested columns. |
| `PointLookup` | [rbo_verifier/relation.py](../rbo_verifier/relation.py) | id, input, table, keys, columns | Match each probe on the complete physical key. Two NULL key parts match. |
| `Project` | [rbo_verifier/project_evaluation.py](../rbo_verifier/project_evaluation.py) | id, input, columns, ordered, logical_window | Evaluate output columns and errors per row. Windows may require the whole input. |
| `Filter` | [rbo_verifier/relation.py](../rbo_verifier/relation.py) | id, input, predicate | Keep each occurrence whose predicate is TRUE. Both FALSE and NULL discard it. |
| `OuterBind` | [rbo_verifier/relation.py](../rbo_verifier/relation.py) | id, input, dependency, type, nullable, output | Attach a captured outer value to every row of one invocation. |
| `LateralApply` | [rbo_verifier/relation.py](../rbo_verifier/relation.py) | id, left, right, bindings | Invoke the right input once per present left row with its own local choices. |
| `Limit` | [rbo_verifier/limit.py](../rbo_verifier/limit.py) | id, input, count, offset, phase, ensure_at_most_one | Select a slice. An optional scalar guard checks for a second row. |
| `Sort` | [rbo_verifier/sorting.py](../rbo_verifier/sorting.py) | id, input, order, limit, phase | Order by the declared keys and NULL policy. Ties can have multiple legal orders. |
| `Aggregate` | [rbo_verifier/aggregate_evaluation.py](../rbo_verifier/aggregate_evaluation.py) | id, input, keys, aggregates, phase, distinct_all | Group matching keys, including NULL peers. Apply reductions or combine states. |
| `Join` | [rbo_verifier/join.py](../rbo_verifier/join.py) | id, left, right, kind, keys, predicate | Use the join kind to emit matching pairs and individual occurrences from each input. |
| `MarkJoin` | [rbo_verifier/relation.py](../rbo_verifier/relation.py) | id, left, right, keys, mark_keys, output | Keep each left row and attach its three-valued IN or EXISTS result within the matching group. |
| `UnionAll` | [rbo_verifier/relation.py](../rbo_verifier/relation.py) | id, inputs, output, ordered | Append all occurrences with the declared column mapping. Preserve duplicates. |

## Logical subplans

Consumers bind a value to an outer row. Eliminate all subplans before the physical stage graph.

| IR class | Source | Fields | Interpretation |
| --- | --- | --- | --- |
| `ScalarSubplan` | [rbo_verifier/subplan_evaluation.py](../rbo_verifier/subplan_evaluation.py) | binding, root, output, consumers, dependencies | Return NULL for no rows. A demanded second row raises a cardinality error. |
| `ExistsSubplan` | [rbo_verifier/subplan_evaluation.py](../rbo_verifier/subplan_evaluation.py) | binding, root, predicate, dependencies, consumers, bound_body | Test for a present matching row. The result is a non-nullable Boolean. |
| `InSubplan` | [rbo_verifier/subplan_evaluation.py](../rbo_verifier/subplan_evaluation.py) | binding, root, lookup, output, consumers, nullable, dependencies, predicate, element, bound_body | Test membership. A match wins over any unknown comparison. |

## Join rows

A pair needs two present rows and a TRUE condition. Each side can also emit its own row once, according to whether any pair matched. NULL extension changes the opposite side's columns. See [rbo_verifier/join.py](../rbo_verifier/join.py) and [rbo_verifier/plan_schema.py](../rbo_verifier/plan_schema.py).

| Kind | Pairs | Left alone | Right alone | Left output | Right output |
| --- | --- | --- | --- | --- | --- |
| `cross` | yes | - | - | original columns | original columns |
| `inner` | yes | - | - | original columns | original columns |
| `left` | yes | unmatched | - | original columns | nullable columns |
| `right` | yes | - | unmatched | nullable columns | original columns |
| `full` | yes | unmatched | unmatched | nullable columns | nullable columns |
| `left_semi` | no | matched | - | original columns | no columns |
| `right_semi` | no | - | matched | no columns | original columns |
| `left_anti` | no | unmatched | - | original columns | no columns |
| `right_anti` | no | - | unmatched | no columns | original columns |
| `exclusion` | no | unmatched | unmatched | nullable columns | nullable columns |

## Aggregate functions

The state column names the required IR descriptor. Admission checks input types, nullability, distinctness, phases and state flow separately. See [rbo_verifier/aggregate_types.py](../rbo_verifier/aggregate_types.py) and [rbo_verifier/aggregate.py](../rbo_verifier/aggregate.py).

| Function | State | Interpretation |
| --- | --- | --- |
| `avg` | AverageStateType | Check the sum, count and final division under the selected numeric semantics. |
| `count` | - | Count contributing rows. COUNT(*) also includes rows with NULL fields. |
| `distinct` | - | Return a grouping-key alias from DistinctAll. |
| `max` | - | Select the greatest contributing value. |
| `min` | - | Select the least contributing value. |
| `some` | - | Take the first non-NULL input in the common visitation order. |
| `stddev_samp` | VarianceStateType | Use the binary64 sample deviation state with mean, count and squared deviations. |
| `sum` | - | Reduce contributing values with the selected type and overflow rules. |

## Operator settings

Only applicable settings are legal on each operator.

| Setting | Names |
| --- | --- |
| `Phase` | final, intermediate, undefined |
| `Hash function` | ColumnShardHashV1, HashV1, HashV2 |

## Stage connections

At most 2 tasks per stage. Every stream occurrence has a producer port and a consumer slot. See [rbo_verifier/stage_validation.py](../rbo_verifier/stage_validation.py) and [rbo_verifier/stages.py](../rbo_verifier/stages.py).

| Kind | Required settings | Routing |
| --- | --- | --- |
| `map` | - | Pass each partition to the corresponding task. |
| `stream_lookup` | - | Pass each probe partition to the corresponding lookup task. |
| `broadcast` | - | Give every consumer task the gathered producer rows. |
| `hash_shuffle` | hash_function, keys, use_spilling | Route each row to one task using its declared hash keys. |
| `union_all` | parallel | Gather to one task or assign producer partitions to parallel consumers. |
| `merge` | order | Merge ordered streams into one sequence, preserving each input order. |

## Input restrictions

Every restriction narrows the claim. Each option can be repeated. Check the resolved report fields before reusing a result. See [rbo_verifier/input_options.py](../rbo_verifier/input_options.py) and [rbo_verifier/bounds.py](../rbo_verifier/bounds.py).

| Option | Report field | Premise |
| --- | --- | --- |
| `--table-rows TABLE=N` | table_row_bounds | Cap one base table by catalog identity or absolute path. |
| `--not-null TABLE.COLUMN` | not_null_columns | Every stored row has a non-NULL value here. Outer joins may still introduce NULLs. |
| `--integer-range TABLE.COLUMN=MIN..MAX` | integer_ranges | Each present non-NULL integer in this column lies in the inclusive range. |
| `--max-key-rows TABLE:COLUMN[,COLUMN...]=N` | key_row_bounds | At most N rows share a key tuple in a base table. NULLs group together. |
| `--max-text-bytes TABLE.COLUMN=BYTES` | max_text_bytes | Each present non-NULL String or Utf8 value fits in this many bytes. |
| `--max-decimal-abs-sum TABLE.COLUMN=N` | max_decimal_abs_sum | Non-NULL Decimal inputs are finite and their absolute scaled integers sum to at most N. |
| `--determines TABLE:KEY[,KEY...]=COLUMN` | functional_dependencies | Matching non-NULL integer keys determine one nullable integer value. |

## Model and admission limits

Selected restrictions on accepted plans. Shape, type and dataflow checks still apply.

| Scope | Restriction |
| --- | --- |
| `Stage` | At most 2 tasks. |
| `Snapshot expression` | At most 1024 nodes and depth 128. |
| `Static IN` | At most 512 entries. |
| `Decimal` | Maximum precision 35. |
| `Ranking` | At most 2 per Project and 6 per snapshot. |
| `Whole partitions` | At most 3 window leaves. |
| `TPC-DS Q51 ROWS` | Exactly 4 leaves in 3 Projects in this specialized encoding. |

## Explicit construction budgets

These limits bound the work of individual encodings. A structural proof can cover a larger database. Reaching a budget requires another method or an inconclusive result. It never shrinks the reported domain. See [rbo_verifier/construction.py](../rbo_verifier/construction.py).

| Resource | Limit |
| --- | --- |
| `Candidate rows` | 4096 |
| `Candidate row pairs` | 16384 |
| `Execution alternatives` | 256 |
| `Enumerated sequence rows` | 3 |
| `Sorting network comparators` | 32768 |
| `Sorting network key columns` | 64 |
| `Sorting network payload cells` | 131072 |
