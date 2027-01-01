# How the RBO verifier reaches a verdict

**Does replacing the before-plan by the after-plan preserve what the query can return?**
For every database and parameter assignment in the reported domain, compare
the possible observable results. A result can be an error, a bag with duplicates
or an ordered sequence. Two errors agree. A success and an error differ.
[The theorem](contracts/THEOREM.md) gives the exact observation and binary64 variants.

## Check a captured rewrite

Work in `ydb/core/kqp/opt/rbo/verification`. Set `pair` to a saved case directory
and `RBO_Z3` to an existing Z3 executable. After capture, this path needs only
the Python source, the three archives and Z3.

```bash
python3 -m native_adapter verify "$pair/before.json" "$pair/after.json" \
  --observation "$pair/observation.json" --rows 2 --solver "$RBO_Z3"
```

The observation archive is the original logical Initial plan. For an ordinal
capture or a complete physical query, see [the runbook](README.md#check-a-captured-rule-change).
To check how a decision was reached, use the [generated reference](contracts/CATALOG.md)
or look up a name locally. These commands do not start a solver.

```bash
python3 -m rbo_verifier --explain logical_bag_congruence
python3 -m rbo_verifier --explain witnesses
python3 -m rbo_verifier --explain integral_avg_final_mean_v2
python3 -m rbo_verifier --explain 'Decimal(7,2)'
python3 -m rbo_verifier --explain if_present
python3 -m rbo_verifier --explain expressions
```

A method lookup gives the source file, the section of
[the proof guide](TRUSTED_CORE.md) that explains the argument, and a
command to run a focused regression test. The test illustrates a rule
or a premise. To check a particular rewrite, compare the original plans.

For example, the ClickBench Q1 early-pruning pair at two rows reports
`VERIFIED_BOUNDED`, `bag` and `logical_bag_congruence`. Adding `--explicit-rows`
to the same command proves the same observation by `smt`. This checks the
shortcut against the row evaluator. Both checks still rely on the same
adapter, type rules and scalar semantics.

## Use the verifier from Python

The [Observatory examples](../verification_explorer/demo/README.md) include
semantic JSON snapshots. Try the TPC-H Q12 example in this directory with
`RBO_Z3` set. For native archives use the adapter command above.

```python
import os
from pathlib import Path
from rbo_verifier import load_snapshot, verify

demo = Path("../verification_explorer/demo")
before = load_snapshot(demo / "tpch12.before.json")
after = load_snapshot(demo / "tpch12.after.json")
problem = verify.build_problem(before, after, row_bound=2, use_physical_congruence=True)
result = verify.solve(problem, os.environ["RBO_Z3"], timeout_ms=10000)
print(result.to_json())
print(problem.proof_method)
problem.evidence.require(((before, after),), 2)
print(problem.evidence.to_json())
```

This example reports `VERIFIED_BOUNDED` and `physical_plan_congruence`.
The method identifies the reduction. Only the result establishes that the
remaining checks passed.

| What to check | Entry point |
| --- | --- |
| Initial and routed Final | [verify.build_problem](rbo_verifier/verify.py) |
| Two logical plans under the original query's ordering | [verify.build_transformation_pair_problem](rbo_verifier/verify.py) with `observation_snapshot=initial` |
| All buffered results together | [bundle.build_bundle_problem](rbo_verifier/bundle.py) on a tuple of Initial and Final pairs |
| One saved counterexample | [verify.replay_input](rbo_verifier/solver.py) with a fresh problem, solver, tables and any parameters |
| Extra assumptions on input rows | [conditional_proofs.verify_logical_inputs](rbo_verifier/conditional_proofs.py) or [bundle.verify_inputs](rbo_verifier/bundle.py) with a [Condition](rbo_verifier/conditions.py). Keep all reported premises and check every result slot. |

Build a new problem whenever the plans, bounds or restrictions change.
The builders own the proof fields of `Problem`. A `structural_only=True`
request can return `None` if no structural rule applies. That outcome makes
no claim about equality.

## Read a derivation

Read the outer `status`, bounds and `assumptions` first. The comparison
commands add `proof_origin` when they prove the claim. With
`--explain-proof`, `proof_evidence` describes the obligation as built.
A counterexample or an inconclusive solver response can also have a
derivation. Its presence says nothing about whether the solver discharged
the residual obligations.

| Origin | Where the result comes from |
| --- | --- |
| `structural` | Checked rules discharged the mismatch and no domain exclusions remain. |
| `symbolic_rows` | The solver checked the complete plans on the requested input domain. |
| `reduction_and_smt` | A checked reduction left solver work. Inspect `solver_row_bound`, the reduced inputs and any domain exclusions. |
| `chain` | Follow each entry in `proof_chain` in order. The links keep their own origins and optional evidence. |
| `inherited` | The proof ran at `implied_by_row_bound`. Its evidence retains that bound. The smaller input set is included in it. |

The [comparison builders](rbo_verifier/verify.py) retain the original
inputs before normalization. The [evidence](rbo_verifier/evidence.py)
binds the ordered pair or entire buffered tuple, the separate observation
when supplied, all input restrictions and the immutable solver scope.
For a logical rewrite, pass the original observation as the third
argument to `require`. A rebuilt plan with identical fields still needs
a fresh check. Diagnostic probes drop the record. Lowered IR fingerprints
help compare reports, while the native archive hashes identify the source
bytes. The solver has no path for importing a JSON derivation as a proof.

Two common child checks describe equality at a particular part of the plan.

* `equal_result_signatures` compares the complete [logical result](rbo_verifier/logical_terms.py)
  under one symbol table. It reports the strategy that succeeded and the
  number of row factors, predicates, output terms and scalar errors at
  that level. For example, `reject_outer_join_padding` means the checked
  filters or inner joins exclude the relevant NULL-extended rows. The comparison uses
  the terms themselves, including output position, ordering and the slice.
  The reported counts alone could never establish equality.
  The optional [filter checks](TRUSTED_CORE.md#repeated-having-tests-on-the-same-keys)
  give a separate signature strategy for selection on UNION ALL inputs
  and for repeated HAVING conditions on a deterministic grouped input.
* `equal_consumer_signatures` compares the [operator sites](rbo_verifier/projection_congruence.py),
  streams, output values and observable join traversals after resolving
  projections. It also says whether the column layout changed and whether
  the matcher expanded a TopSort into separate ordering and selection.
  A `required_join_keys` child identifies each NULL-safe key reduced to
  SQL equality and the input field that excludes a pair of NULLs.
  A `rejected_null_pairs` child names the strict parent comparison that
  discards all the extra pairs of a private inner join. The original
  operator graphs still have to match under these local facts.

A child proving bag equality can feed a `common_order_and_slice` step.
Its sort keys use zero-based result positions. The interval starts at
`start` and stops before `exclusive_end`, or continues to the end of the
result for `unbounded`. Both sides must have the same ordering, NULL
placement and slice. A different comparator cannot inherit this proof.

A physical proof first checks [stage placement](rbo_verifier/physical_folding.py).
For a `distributed_join_ownership` step, check how the tasks divide the output.

* With a broadcast, the task holding the `owner` row has all matching rows
  from `broadcast_input`. Changing which side is copied can invalidate an
  outer, semi, anti or mark join.
* With a hash, read `left_keys`, `right_keys` and `key_types` position by
  position. Each pair must come from a join equality and use compatible
  hashes before join conversion. For example, HashV2 needs the same
  Decimal scale. A `map` can carry an earlier placement. Reusing the
  storage layout requires a verified `uniform_shard_stage` and its
  `uniform_shard_keys`. [The MODULO_N example](HISTORICAL_MUTATIONS.md#inject-before-native-lowering)
  shows why a shared column name alone cannot establish co-location.

For `merge_order`, the columns, directions and NULL placements describe
the source sort after tracing any aliases through projections.

In a [buffered result](rbo_verifier/bundle.py) some slots can be checked
structurally while others need rows. A certified slot that can fail may
still appear in `symbolic_slots` because its error hides the other results.
A common scalar error can also justify a smaller cap on named tables.

The verifier, inspector and replay tools read [strict JSON](rbo_verifier/json_input.py).
For example, two conflicting `root` fields would let different readers
compare different plans. The decoder rejects both identical and conflicting
repetitions, including escaped spellings of the same key. If a saved trace
predates a change to the [normalized plan](inspector/plan.py), regenerate
the trace on the original witness before replaying it. Compare the source
archives separately using their raw byte hashes.

Normally the Python builders need only typed snapshots. Some native
rewrites retain choices visible only to the adapter. For those checks
the driver binds a [NativeContextCheck](rbo_verifier/native_context.py)
to the two loaded snapshots. A trusted adapter returns an `ArchiveProof`
with both hashes in comparison order, or `None` if it cannot prove the
rewrite. Returning a method name or reusing a check for another pair
is an error. See the [native proof rules](TRUSTED_CORE.md#native-archive-evidence).

## Follow one comparison

```text
native archives -> native adapter ----+
semantic JSON ---> snapshot reader ---+--> typed IR and validation
Python builders ----------------------+         |
                                                v
                                  admitted pair, bounds and observation
                                                |
                           +--------------------+--------------------+
                           v                                         v
                checked structural rule                    symbolic evaluation
                (may finish directly)                (full rows or proved reduction)
                           |                                         |
                           +--------------------+--------------------+
                                                v
                                 Problem with outstanding obligations
                                                |
                                    domain check and comparison
                                                |
                                witness replay when required
                                                |
                                          Result -> JSON
```

For one command, start at [cli.run](rbo_verifier/cli.py). It selects the
requested bounds and optional links through intermediate plans.
[driver.check](rbo_verifier/driver.py) is the entry point for one direct
comparison. [Native retries](rbo_verifier/native_pair.py) check archive
identity before trying another decoding. [Explanations](rbo_verifier/explanations.py)
can describe a weaker or conditional result inside an inconclusive verdict.

For native inputs, [Lowerer.operator](native_adapter/lower.py) checks the
operator tag and arity before visiting the children. It inherits the
children's aggregate state types and pending bindings, interprets the
operator, then checks its result against the [native annotations](native_adapter/annotations.py).
Only then does it cache the output. A packed CBO tree must pass on the
checked bindings of its internal root. For [reads](native_adapter/reads.py),
logical inputs resolve columns against the catalog and staged inputs also
check the execution record, pushed limits, order and predicate coverage.

`driver._prepare` makes the strength of each attempt explicit. Only a
`Problem` for the requested domain reaches `_finish` and can prove the
direct comparison. A `_WitnessSearch` uses fewer rows and can supply only
a decoded counterexample. A `_Probe` can explain why a premise failed or
fall back to the full comparison. An `_Inconclusive` report must carry
`UNKNOWN`. A separate chain proof requires a proof of every link.

For a buffered result, [slot_status](rbo_verifier/conditions.py) requires a
decision for every slot at its original ordinal. An empty set of required
inputs on a proved slot can mean the slot is unconditional. A missing slot
can never establish anything about the complete query.

The [native condition commands](native_adapter/endpoints.py) first check
the plans. A separate CSV pass can then establish specific input premises
on the supplied exports. For example, a group size measurement leaves an
explicit integer range conditional. It also cannot establish any assumption
about matching reduction schedules.

| Step | Where to read | What a reviewer should check |
| --- | --- | --- |
| Decode | [Native adapter](native_adapter/lower.py), [JSON reader](rbo_verifier/snapshot_reader.py) | The exporter preserves a typed program. Lowering must justify the interpretation of each callable, binding, state and operator. |
| Represent | [model](rbo_verifier/model.py), [public IR](rbo_verifier/ir.py) | Immutable terms, operators and local invariants live in the model. The adapter and offline tools use the public IR. Validation passes import the model directly so they can be used without the proof engine. |
| Validate | [validate_snapshot](rbo_verifier/snapshot.py), [plan schemas](rbo_verifier/plan_schema.py) | Check table constraints, names, types, nullability and inputs before comparing even identical trees. [Subplans](rbo_verifier/subplan_validation.py), [state flow](rbo_verifier/dataflow.py), [windows](rbo_verifier/window_admission.py), [staged SOME](rbo_verifier/some_selection.py) and [stages](rbo_verifier/stage_validation.py) have additional checks. |
| Fix the claim | [Admission](rbo_verifier/admission.py), [bounds](rbo_verifier/bounds.py), [analysis](rbo_verifier/analysis.py) | The two inputs must share compatible catalogs, parameter declarations and result interfaces. Initial decides whether order matters. Facts about Initial's intermediate rows cannot constrain either side. |
| Choose a proof | [Pair construction](rbo_verifier/verify.py), [logical rules](rbo_verifier/logical_proofs.py), [physical rules](rbo_verifier/physical_congruence.py) | A rule must establish every premise. An unmatched rule can fall through to explicit rows. A failed terminal reduction retries the original roots on a fresh script. |
| Evaluate | [Shared evaluation](rbo_verifier/evaluation.py), [logical operators](rbo_verifier/relation.py), [stages](rbo_verifier/stages.py), [bundles](rbo_verifier/bundle.py) | Both plans read the same inputs. Preserve correlated choices within a plan, independent executions across plans and the effect of an error on all buffered results. |
| Compare | [Families](rbo_verifier/family_comparison.py), [observation](rbo_verifier/observation.py), [outcomes](rbo_verifier/outcomes.py), [problem](rbo_verifier/problem.py) | Check missing executions, success versus error, multiplicity and any required ordering. Keep failures of model assumptions separate from query errors. |
| Render | [Typed terms](rbo_verifier/smt.py), [SMT-LIB renderer](rbo_verifier/smt_render.py) | Each quantifier starts a new scope. Local names must avoid every captured symbol. The solver deadline covers rendering. An interrupted formula supplies no evidence. |
| Decide | [Solver](rbo_verifier/solver.py), [Z3 protocol](rbo_verifier/smt_process.py), [replay](rbo_verifier/replay.py), [witness decoding](rbo_verifier/witness.py) | Exclude unsupported executions first. Cover the whole difference for a proof. A witness needs only one real difference within the domain. |

### Which modules can call one another

The [dependency test](offline/tests/test_reference.py) checks the core
for cycles, including imports inside functions. It also checks that the
[shared source list](verifier_sources.inc) packages every library module.
The adapter interprets native archives and supplies the typed plans. The
core has no dependency on the adapter or on the offline experiment runner.

The following examples show how the verifier separates a proof from its premises.

* [Scalar inputs](rbo_verifier/scalar_inputs.py) recognize a closed lookup,
  the MIN and COUNT guard and blocking limits. [Logical scalar rules](rbo_verifier/logical_scalar.py)
  trace which consumers use the value. [Coverage](rbo_verifier/scalar_coverage.py)
  checks whether a failing group has a probe on the same input and key.
  The [global](rbo_verifier/global_scalar.py)
  and [keyed](rbo_verifier/keyed_scalar.py) rules check their respective
  rewrites. Only [the demand check on evaluated rows](rbo_verifier/scalar_failures.py)
  turns a possible producer failure into a mandatory error on a particular
  input. If a probe can skip that lookup, the unresolved exclusion stays.
* [Boolean lookups](rbo_verifier/boolean_lookup.py) construct candidate
  plans for `EXISTS` and `IN`. They distinguish parameter identity, a
  matching element and evidence for a NULL result. [Shared rules](rbo_verifier/subquery_rules.py)
  check whether the surrounding operators can observe order, multiplicity
  or a missing key. [Subquery congruence](rbo_verifier/subquery_congruence.py)
  requires a validated match of the entire result before issuing a proof.
* [Aggregate reconstruction](rbo_verifier/split_aggregate_inputs.py) can
  recover an input or show that an UNWRAP receives a value. The
  [split proof](rbo_verifier/split_aggregate.py) still has to check the
  arithmetic and compare complete results. A projection check may use
  the presence fact without assuming that two reduction orders agree.
* [Window checks](rbo_verifier/window_proof.py) can decline a bound.
  The [diagnostic](rbo_verifier/restricted_proof.py) can then try a
  smaller one. Only a fresh comparison at that bound can support the
  restricted claim. It cannot change the original verdict.

## Follow an expression through both checks

The [grammar](rbo_verifier/operations.py) assigns each operation an arity,
a result declaration policy and a rule. The [type checker](rbo_verifier/expression_types.py)
and [encoder](rbo_verifier/scalar.py) each register one implementation per
rule. Missing rules prevent registration. Each operation and named text call
also has an [effect rule](rbo_verifier/effects.py). The
[reference](contracts/CATALOG.md#expression-effects) displays its evaluation
scope, NULL behavior, possible failure, repeatability and proof permissions.
Run `python3 -m rbo_verifier --explain if_present` for one operation.
Reusing a closed probe checks all descendants. A matched structural term alone
cannot justify dropping an evaluation that may fail.

For example, consider `IfPresent(x, v -> v, 0)` for a nullable Int64 column.
The [conditional rule](contracts/CATALOG.md#scalar-rules) checks that the
first input is optional. It introduces a required Int64 binding for `v`
only in the present branch. That branch and the missing branch must have
the declared result type and nullability.

The encoder follows the same scope change with symbolic values. It keeps
the payload of `x` and clears its NULL flag for the bound value. The original
flag selects the branch, so the hidden payload of a NULL input cannot
affect the result. Row and window inputs stay in scope throughout.

## How a logical proof avoids allocating rows

[Logical congruence](rbo_verifier/logical_congruence.py) compares two complete
signatures. Consider a filter `x > 5` moved into a scan of `T`. Both sides
can describe one occurrence of `T`, the same predicate on that occurrence
and the same returned fields. A self-join needs two independent occurrences
of `T`. Substituting one occurrence for both would lose pairs of different
rows. [Scan matching](rbo_verifier/scan_matching.py) can propose a renaming,
then compares the complete signatures under that renaming.

| What the checker produces | Where to check it | What it can justify |
| --- | --- | --- |
| A result signature | [Traversal](rbo_verifier/logical_algebra.py), [terms](rbo_verifier/logical_terms.py) | Equality requires matching row factors, predicates, output positions, scalar errors, ordering and the final slice. The two plans share term identities. Each derives its own facts. |
| A row bound | [Cardinality](rbo_verifier/row_cardinality.py) | A bound can apply to the whole bag, one grouping tuple or the prefix needed to observe checked arguments. A filter on a consumer cannot shrink a producer used elsewhere. |
| An arithmetic summary | [Reduction checks](rbo_verifier/logical_reductions.py), [arithmetic](rbo_verifier/aggregate_stability.py) | A summary identifies outputs that may depend on evaluation order. Only a proof of the full consumer path may rely on a later `HAVING` rejecting those outputs. |
| An explicit input assumption | [Conditional premises](rbo_verifier/logical_premises.py) | Initial records the eligible bag and keys. The candidate must match them to use a group bound. An arithmetic premise also requires the same argument, function, input type and `DISTINCT` policy. |

For example, equal input bags alone cannot justify reordering a floating
average. A proof can establish independence from the visitation order, or
it can match the permitted schedules on both sides when the observation
allows this. A separate [conditional check](rbo_verifier/conditional_proofs.py)
can report a premise about inputs or schedules. A proof about a projection
covers only the reported columns together, in the requested observation.
[The proof contract tests](ut/test_proof_contract.py) exercise
these boundaries.

## What symbolic rows mean

[Database](rbo_verifier/database.py) allocates candidate input slots once.
For two rows per table, the two presence predicates permit zero, one or
two live rows. Equal payloads on two live rows count twice. A NULL flag
hides its payload. Indexes project the same base slots.

[Row, Relation, Outcome and RelationFamily](rbo_verifier/rows.py) describe
successively larger parts of the computation. A relation has a schema and
a bag or sequence of slots. An outcome adds an enabling condition, a query
error and the choices made along one execution. A family collects the
alternatives. A reused producer must make the same choice at each consumer.

For a concrete example, run `python3 -m rbo_verifier --explain full`.
With one left row and two right rows, a full join has five candidate slots.
Two represent potential pairs and three represent unmatched rows. At most
three can be live at once. If all rows miss, there are three outputs,
even when all three display the same NULLs. The [join rules](rbo_verifier/join.py)
drive the reference evaluator, [column nullability](rbo_verifier/plan_schema.py),
[key propagation](rbo_verifier/keys.py) and the upper bound used by proofs.
The [bag tests](ut/test_join.py) and [match matrices](ut/test_row_cardinality.py)
check multiplicity and bounds separately.

[Operator dispatch](rbo_verifier/relation.py) uses the evaluated inputs
of each node. For a [projection](rbo_verifier/project_evaluation.py),
[analysis](rbo_verifier/analysis.py) records which guarded columns need
an independent proof on the actual input. For example, a count above
one triggers a scalar error if the value is certainly demanded. If demand
is uncertain, the [observer](rbo_verifier/evaluation.py) checks whether
the guard can fail. The verifier cannot assume the count is small.

A [grouped reduction](rbo_verifier/aggregate_evaluation.py)
chooses membership and visitation before applying the [aggregate
kernels](rbo_verifier/aggregate.py). A [window](rbo_verifier/window_evaluation.py)
keeps the input rows and attaches the computed values, legality predicate
and schedule choices. Its internal sorting order stays private.

[Subplans](rbo_verifier/subplan_evaluation.py) use the same execution
product as joins and unions. A scalar subquery on a closed input gives
NULL for no rows. Two rows cause a cardinality error if a consumer row
exists, even if a branch skips the value. Errors inherited from the closed
input remain eager. For a correlated body, each invocation and its errors
depend on the presence of that particular outer row.

[Order comparisons](rbo_verifier/ordering.py) underlie [sort and merge](rbo_verifier/sorting.py)
and [slicing](rbo_verifier/limit.py). A tie may select different rows at
a LIMIT. The [sorting network](rbo_verifier/sort_network_rows.py) moves
a complete row together, including NULL flags and aggregate state.
[Construction limits](rbo_verifier/construction.py) bound this work.
Exhausting one can change the strategy or leave a check inconclusive.
It cannot reduce the claimed input size.

## What can justify a decision

[Method](rbo_verifier/methods.py) names a checked reduction. Its checker and
side conditions are part of the trusted code. Method names, hashes and SMT
transcripts alone cannot reconstruct a proof. Review the checker and the
[external assumptions](contracts/EXTERNAL_ASSUMPTIONS.md) together.

| Evidence | What follows |
| --- | --- |
| A structural rule covers the requested domain | No input rows need to be allocated. A bound of 10¹⁸ can be a number in an arithmetic side condition. |
| A reduction leaves a smaller SMT problem | Prove the lifting argument and discharge the remaining obligations. A smaller failing database can refute the original claim. A smaller proof alone covers only its own domain. |
| A modeled operation can leave its valid domain | Rule out each such case before returning a proof. A reachable exclusion can leave `UNKNOWN` even with `in_domain_proof_method`. |
| A search probe returns UNSAT | The probe failed to find a difference. A proof needs the full mismatch or a checked cover of every branch. |
| A mismatch depends on an abstract function | Use the model to propose input rows and parameters. Replay leaves interpretations free except for independently established facts. Without confirmation the result stays `UNKNOWN`. |
| A fixed input gives no difference | `replay_input` returns `WITNESS_NOT_REPRODUCED`. A constrained comparison cannot establish a claim about all inputs. |

[Search hints](rbo_verifier/witness_search.py) suggest inputs, such as a
pair of equal numbers. [Problem.candidate_predicate](rbo_verifier/problem.py)
always conjoins the hint with the real mismatch and the domain checks.
Dropping a hint can cost time. Adding a bad one can miss a witness on that
attempt. Neither change alters the claim that a successful search must satisfy.

For a known logical witness, the [input binder](rbo_verifier/input_binding.py)
passes direct assignments to the row evaluator before it builds joins.
The same assignments remain constraints on the original database.
This can remove impossible pairs before sorting or grouping. The
[replay contract](contracts/THEOREM.md) allows a difference on this
input. Agreement on it has no implication for any other database.

[Bound reports](rbo_verifier/bound_reports.py) handle reuse between checks.
A proof for ten rows also holds for two under the same assumptions. A
two-row witness works at ten only if the decoded rows fit every table
cap and the other [input restrictions](rbo_verifier/input_options.py)
still match. Sweeps also match the archive hashes, including the original
observation. A timeout before admission supplies no such identity.

For a SAT result, start with the [witness requirements](rbo_verifier/witness_policy.py).
The evaluator records the abstractions used by this particular comparison.
The [solver](rbo_verifier/solver.py) and [replay](rbo_verifier/replay.py)
read the same requirement. For example, an uninterpreted function can
return different model values on two different arguments. To report a
counterexample, replay must show that changing the function cannot make the
plans agree on the decoded input. If an omitted result could mask the
difference with an error, even that check is insufficient.

A partial projection, an inclusion in one direction or a proof under an extra
schedule assumption can appear inside an inconclusive report. Read the
**outer status**, the row and task bounds, the input restrictions and the
observation. In binary64 mode, also check whether the theorem matches sets of
outcomes or requires every enabled pair of schedules to agree.

## Extend one layer at a time

- **Scalar type** — Start in [types.py](rbo_verifier/types.py). Specify the
  payload sort, valid values, stored and parameter roles, ordering, equality
  and NULL rules. Keep [encoding](rbo_verifier/scalar.py) and
  [decoding](rbo_verifier/witness.py) consistent at the boundaries.
- **Expression** — Register its shape and rule in [operations.py](rbo_verifier/operations.py).
  Declare evaluation and proof permissions in [effects.py](rbo_verifier/effects.py).
  Check both [type inference](rbo_verifier/expression_types.py) and
  [symbolic evaluation](rbo_verifier/scalar.py). Justify the native lowering
  and error behavior. An unfamiliar function needs an
  explicit contract for purity, totality and inputs before it can be abstracted.
- **Operator or aggregate** — Check inputs, output schema and
  [aggregate states](rbo_verifier/aggregate_types.py). Define row behavior
  before adding shortcuts. Test absent rows, duplicates, NULLs, order ties,
  hidden errors and choices shared by multiple consumers.
- **Proof rule** — Give the checked fact a code and a source in
  [methods.py](rbo_verifier/methods.py). Add a positive case and a mutation
  violating each premise. Cross-check small instances with explicit rows and
  an independent concrete oracle where possible. Keep diagnostics separate.

Run the [contract tests](ut/test_proof_contract.py) with
`python3 dev.py --suite core --require-solver`. Regenerate the catalog after
a registry change and run the complete offline suite.

```bash
python3 -m rbo_verifier.reference > contracts/CATALOG.md
python3 dev.py --suite all --require-solver
```

See the [audit map](TRUSTED_CORE.md) for rule-specific arguments, known
restrictions, concrete tests and runtime evidence.
