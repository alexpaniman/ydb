# Bounded theorem

The [architecture guide](../ARCHITECTURE.md) follows this theorem through one check.
The [generated catalog](CATALOG.md) lists every method code and its checker.

By default (no `semantic_mode`), for a strictly accepted initial snapshot `I`,
final snapshot `F`, and row bound `N`, the verifier constructs:

```text
catalog constraints
and one shared symbolic database with at most N present rows per table
and not Equal(Eval(I), Eval(F))
```

`Equal` compares the complete modeled result languages. It distinguishes
success from query error, compares successful unordered results as bags,
preserves observable order, correlates choices created by shared DAG nodes, and
allows independent choices where executions are independent. Root names,
column order, types, and nullability are checked before the formula is built.
The [expression rules](CATALOG.md#scalar-rules) assign the type checker and
encoder for each operation. Explicit annotations on a Python expression
must agree with the inferred result, including nullability.

The Python plan builders bind the input domain, proof method, lifting
argument, exact mismatch, model exclusions and witness inputs to one SMT
script. Every comparison has a bound. Copying a `Problem` can add report
metadata. To change the proof, build a new comparison. Use
`solve(problem, solver, timeout_ms=...)` to inherit it. Passing an explicit
bound checks that it matches, including table and key caps, value ranges,
byte and absolute sum limits, and functional dependencies. A witness found
in a smaller domain also works in the larger one. A proof in a smaller
domain needs a separate lifting argument to cover the larger one.

The CLI and Python builders [check each restriction](../rbo_verifier/bounds.py)
against the base tables before applying cardinality arguments. The CLI
resolves names first. Python callers use exact table IDs. A buffered query
uses the union of the columns read by all its slots. A rule for one slot
can rely on a key limit or dependency only if it can identify every field
in that fact. The input database enforces all the declared restrictions.

Use `replay_input(problem, solver, tables, parameters, timeout_ms=...)`
on a fresh comparison to recheck one proposed counterexample. It binds
all base rows and scalar parameters. Function interpretations and local
choices stay free. A successful replay returns `COUNTEREXAMPLE`.
`WITNESS_NOT_REPRODUCED` means the mismatch was unsatisfiable on this
input, which can also happen for an infeasible input. An unresolved
check returns `UNKNOWN`. Replay never issues a bounded proof.

For two logical plans, `replay_transformation_input` can bind the
database earlier. The [input binder](../rbo_verifier/input_binding.py)
checks each row against the original symbolic catalog. One assignment
list supplies both the constants seen by the row evaluator and the
equations asserted on the original input symbols. It can replace
presence, NULL flags and direct numeric or Boolean payloads. Missing
payloads, text ranks and parameters keep their original terms. Both
plans and all index views receive the same substitutions. Thus each
substitution is an equality on every admitted valuation of the pinned
input, including for self-joins. Key, storage and range constraints
still apply to the original symbols. A duplicate key can make replay
infeasible even if the two specialized operators would differ.

Only the explicit evaluator can use these substitutions. The binder
asserts the equations after the comparison is marked, so the script
is restricted even for an empty database. [The replay tests](../ut/test_proof_contract.py)
compare early and late binding and require the ordinary proof entry
point to reject the restricted script.

The [script](../rbo_verifier/smt.py) records when a caller adds constraints
after the [builder](../rbo_verifier/problem.py) marks the comparison.
`solve` rejects that script. `query_solver` still answers the restricted
question with a raw solver status. Trace aliases and List membership
observations use `define-fun` over earlier declarations. They add no
assertions. A forward reference fails to parse instead of creating a
cycle of constraints.
Sealing the string universe only realizes the already registered domains.
Text limits become constraints when the string ranks are assigned. A late
limit, literal or quantified choice changes the scope. A structural proof
can omit the table slots entirely. Its `Problem.formula()` transcript
uses the currently allocated symbols without sealing the live input
domain. A later inspection can still allocate the original bounded inputs
and assign ranks to all of them together.
See the [contract regressions](../ut/test_proof_contract.py).

Native snapshots use numeric plan-local IDs for internal bindings and an explicit
ordered result projection. Its output names include the result position and
client label; repeated bindings and labels therefore retain distinct tuple
positions.

Both row and column source stages have one scan and no incoming edges.
The [physical builder](../../physical_conversion/kqp_rbo_physical_query_builder.cpp)
feeds the row reader into the stage program. The [stage evaluator](../rbo_verifier/stages.py)
partitions the scan first and evaluates the remaining operators on each
task's own rows. For example, an intermediate COUNT sees only its local
partition. Scan-internal predicates and limits retain their separate
storage-specific checks. A filter above the reader is a stage operator.

Native Sort and Merge ordering is exported from their reviewed physical
lowering: ascending keys put NULL first and descending keys put it last.
Sort/WideSort and DqCnMerge receive the direction alone, so the source
`TSortOrder::NullsFirst` flag does not change their emitted comparison. Native
fixtures check this against the production optional-value comparator and
require a counterexample after reversing the exported NULL placement. If the
lowering starts honoring a separate NULL-order flag, this export rule must be
reviewed with it.

A stage may also end in passive output ports of one shared local producer.
Every port is a complete, ordered column bijection with no computation or error
marker; each must be exported and connected exactly once. The producer is
evaluated once per task, preserving its shared choices and errors across ports.
Native export
checks the reachable port set and the physical output indices, including
compaction after a port disappears. Nested native replication and work appended
to ports inside their producer stage remain excluded.

If the pinned solver returns `UNSAT`, `VERIFIED_BOUNDED` means:

> For every database represented by the declared row bound and catalog
> constraints, both modeled execution languages are nonempty and contain the
> same observable outcomes within the fixed task semantics.

This is mutual language equality, not equality of every pair of executions:
two independent legal choices may produce different results in the same language.

A v1 `buffered_tuple_or_error` result bundle applies this comparison to the
**joint** ordered tuple of result slots, not to separate marginal proofs. All
slots share one database, routing and scalar-function identities; root-local
choices have independent scopes. Each successful slot retains its own bag or
sequence semantics, while an error in any slot produces one query error and
suppresses the whole tuple. Complete execution pairs compare their slots directly,
before the language quantifiers bind the whole joint choice vector. Streaming partial results, effects and
cross-result relational bindings are outside this manifest contract.

### Reading a binary64 verdict

The binary64 input mode selects how the verifier interprets values.
It also admits [binary32 inputs](../TRUSTED_CORE.md#mixed-floating-predicates).
Stored `Float` and `Double` values retain all 32 and 64 bits respectively.
Mixed comparisons widen the numeric value without exposing the widened
NaN payload. The observation of an original value uses its original bits.
The proof obligation depends on whether the proof uses a structural
correspondence or compares executions directly.

A structural proof may establish equality of the possible outcomes by
matching choices. For example, an unchanged AVG can admit two different
rounded means. Each execution has a matching execution of the other
plan, even though independently chosen orders can disagree. A common
terminal sort can match peer choices in the same way. Such proofs
report `proof_obligation: "outcome_language_equality"` and record the
input mode in `input_semantic_mode`. A proof chain inherits this claim
if any link needs it. Every other link must establish at least equality
over the same inputs and observation. The structural argument must
justify the correspondence itself. Equality of two over-approximated
sets of results would be insufficient.

For the explicit row comparison, `semantic_mode: "binary64_uf_universal_v1"`
selects a stronger sufficient obligation. Both languages must be nonempty
and **every enabled initial/final schedule pair must agree**.
Binary64 arithmetic uses shared primitive
uninterpreted functions with explicit state transitions, and visitation/flush
schedules conservatively include runtime executions. This stronger check avoids
mistaking equality of two enlarged abstract languages for runtime equivalence.
It can be inconclusive even for equivalent plans. If any snapshot requests this
mode, both sides and every result slot use it; verdicts record the mode.

In this mode, `UNSAT` proves bounded agreement under the
[primitive and scheduling assumptions](EXTERNAL_ASSUMPTIONS.md).
Semantic `SAT` alone is inconclusive. Two schedules of the same plan can
produce different results. A separate [witness check](../TRUSTED_CORE.md#checking-a-witness-with-abstract-functions)
may establish a counterexample to outcome language equality. On the fixed
input, for every allowed interpretation of the primitives, both languages
must be nonempty and their intersection must be empty. Every model-domain
exclusion must also be impossible on this input, including the integral-AVG
arithmetic exclusion below. This verdict records `input_semantic_mode`.
The method `disjoint_outcomes` allows arbitrary shared arithmetic
functions. The method `binary64_ground_replay` requires agreement with
[the sampled values](../TRUSTED_CORE.md#checking-a-witness-with-abstract-functions)
and leaves all other calls unconstrained. Both methods check disjointness
over every allowed interpretation. [Search hints](../rbo_verifier/witness_search.py)
can select a function result or a schedule during discovery. Only the
decoded input and, when requested, independently computed
[primitive facts](../rbo_verifier/floating.py) and
[HashV2 calls](../rbo_verifier/dq_hash.py) enter [replay](../rbo_verifier/replay.py).
For staged witnesses, [`witness_routing`](../TRUSTED_CORE.md#comparing-shuffle-keys)
records which task choices were left free. A direct `symbolic_tasks`
witness may depend on a placement the runtime never uses.
An unconfirmed abstract mismatch stays `UNKNOWN`.
Omitting the mode preserves the default comparison and
its existing admission rules.

The [witness policy](../rbo_verifier/witness_policy.py) chooses the evidence
required by this model. Missing an overlap test or the binary64 semantics
prevents disjointness replay. The ordinary function check would be too weak.
An unresolved integral average or an omitted result with a possible common
text error can also prevent confirmation. List inputs support direct
decoding. Replay of a mismatch under arbitrary functions does not yet
bind a complete list.

The separate logical command [verify-reduction-schedules](../native_adapter/README.md#comparing-possible-rounded-results)
checks a conditional statement for integral moments and logical DISTINCT
expansions in binary64 mode and for Decimal SUM and AVG in the default
mode. For expansions with Double arguments or an integer AVG,
`joint_double_reduction_schedules_v1`
includes representative selection and tied extrema, the ordered operations
inside partial states and correlations across groups and traits.
For each bounded input, assume that the same joint schedules are possible
under the correspondence of group inputs established by the verifier.
Then every result of the before plan is also possible after the rewrite
and conversely. This quantifies over complete results with all aggregate
values observed together. The command records an explicit arithmetic mode
as `input_semantic_mode` and reports at most `VERIFIED_BOUNDED_CONDITIONAL`.
The [schedule premise](../TRUSTED_CORE.md#matching-logical-reduction-schedules)
requires separate justification for a particular runtime. To check
independent schedules on a captured binary64 pair, use
[`verify --explicit-rows`](../README.md#cross-check-a-structural-proof-with-z3).

For a private logical aggregate split, ordinary `verify` can establish
the [visit correspondence](../TRUSTED_CORE.md#independent-reduction-trees-across-a-logical-split)
by composing the actual partial and final operations in both directions.
It checks count headroom and the joint use of every result. An integer
DISTINCT is applied before conversion. This proof may match possible
rounded values even when the independent row check cannot establish a
single order-independent value.

For Decimal SUM and AVG over one unchanged logical scan, ordinary `verify` can
establish the correspondence directly. The [scan proof](../TRUSTED_CORE.md#matching-one-scan)
compares the complete input tuple at every visit. This yields equality of
possible outcomes even where different visit orders can cause overflow.
For Decimal AVG each group must have fewer than 2⁶⁴ contributors.

An optional [`schedule_independent_projection`](../TRUSTED_CORE.md#outputs-independent-of-rounding)
in a logical rewrite, schedule or single-result physical endpoint report
establishes equality of possible results projected to the listed positions
under the original bounds without the joint schedule premise. This preserves
row multiplicities and the original bag or sequence observation. It says
nothing about values in omitted positions. A full
`logical_reduction_projection` proof requires every position to survive.
The physical diagnostic leaves the complete endpoint verdict unchanged.

After ruling out model-domain exclusions, the ordinary row model may
first try a sufficient proof for one symbolic outcome on each side.
It can require agreement of every enabled pair or prove a bijection of
choice assignments preserving enabledness and complete observations.
Both execution sets must be nonempty. An explicit candidate for
nonemptiness must satisfy the original guards and bounds. See
[checking a proposed ordering](../TRUSTED_CORE.md#checking-a-proposed-ordering).
Only UNSAT on every check of one complete proof establishes equivalence.
If the proposed matching fails, independent pairs can still agree on
every result. Failed proofs cannot supply a witness. All attempts share
at most half the remaining solver budget, capped at 30 seconds, before
the exact checks resume. Without a deadline the attempts share ten seconds.

For two choice-independent observations with at most one present row
each, the [single-row check](../TRUSTED_CORE.md#when-a-sort-can-return-at-most-one-row)
proves the cardinality bounds and execution feasibility before comparing
status, presence and payload. The comparison is then exact. Its optional
arithmetic abstraction can only establish equality. An abstract mismatch
or timeout resumes the exact comparison with the remaining budget.

The canonical formula is retained as one grouped mismatch assertion. The
ordinary solver schedule first gives that check at most three quarters of the
one global deadline. If it returns `UNKNOWN`, the verifier replaces only that
assertion with an exact distributive cover. In default mode this is: no enabled
left language, no enabled right language, then one guarded unmatched-result
predicate for each normalized left and right outcome. The explicit binary64
mode instead uses the two language-absence branches and one differing enabled
schedule-pair branch per normalized pair.
In explicit binary64 mode the solver can discharge language absence by
proving one proposed execution legal on each side for every input. It
still checks every original pair of schedules independently.

Default mode can start with an exact cover. When both result families are
ordered singletons with no decisions or choices, have position-compatible
schemas, carry the same nonempty positional null-safe unique key, and publish
the same positional order covering that key, [comparison_proofs.py](../rbo_verifier/comparison_proofs.py) may attach a
preferred keyed cover. It contains the possible language-absence and
asymmetric-error cases, bidirectional per-live-row key absence, and non-key
payload mismatch from the side with fewer live slots. Under the trusted
uniqueness certificate, bidirectional key inclusion gives the same set with
one row per key; one complete payload direction and the shared total order therefore
give exact sequence equality.

Two singleton families also admit a simpler cover when both absence
predicates reduce to false and the two unmatched predicates are identical.
The verifier can check one copy of the complete predicate. When both
outcomes are always enabled, carry no choices or decisions and have distinct
error terms, it checks each direction of asymmetric failure first. On joint
success it checks the original unmatched predicate, including duplicate
counts and any observable order. Two errors agree. For one logical outcome
against many physical schedules, the solver can instead check small
disjunctions covering all original branches, including both absence checks.

On either exact path, `VERIFIED_BOUNDED` requires the canonical assertion to be
`UNSAT` or every selected exact branch to be `UNSAT` before the same deadline.
Any exact branch returning `SAT` settles satisfiability immediately. The mode-specific rules
still determine whether it is a candidate or `UNKNOWN`. An unresolved or
untried branch prevents a proof. Where model extraction is allowed, it reruns
the exact winning assertion without resetting the deadline. Mandatory
proof-domain exclusions run before both schedules.
The first branch `UNKNOWN` is retained if the remaining deadline later
expires; a deadline message is synthesized only when no earlier unknown exists.

The critical construction invariant is:

```text
canonical mismatch = OR(general exact solver branches)
preferred admission premises =>
    canonical mismatch = OR(preferred keyed solver branches)
```

These equalities concern the selected mode's obligation.
[FamilyMismatch](../rbo_verifier/outcomes.py) derives both forms from one
immutable list of alternatives. For a common guard `G` and two differences
`A` and `B`, the canonical term keeps `G AND (A OR B)` together. The
general branches test `G AND A` and `G AND B` separately. Empty languages
remain independent alternatives. [Contract tests](../ut/test_proof_contract.py)
check this distribution and reject domain exclusions as semantic differences.
The preferred equivalence additionally relies on the admitted
null-safe uniqueness and key-covering total order. Solver-backed representative
regressions prove both equalities, including sparse nullable composite keys,
and pin branch order. A future edit to either representation requires reviewing
the construction itself, not merely rerunning one workload. `--emit-smt`
deliberately writes the canonical monolithic formula for stable inspection. It
is the selected proof obligation, not a transcript of the internal portfolio, so solving
that one file can have different performance or return `UNKNOWN` where the
portfolio succeeds.

Private `DecimalSumState` composition changes the construction cost of one
directly linked split Decimal SUM, not the theorem. An admitted intermediate
state records original-input presence, the three Decimal-special predicates,
the exact finite total, and its proven finite bound beside the authoritative
materialized scalar. Combining guarded states is exactly equivalent to
flattening their guarded original input bags: presence and special predicates
compose by disjunction and finite totals by addition. Finishing then applies
the existing NaN/opposing-infinity/single-infinity/finite precedence once.
The combined finite bound must stay strictly below the maximum-precision
accumulator limit. When only the last addition in a task can overflow,
its scalar includes that saturation and the task emits no private state.
The final reduction can apply the same last-addition check to the
materialized scalars. Missing or invalid certificates, unmatched lineage
or insufficient headroom for state composition all require the scalar
path to establish its own safety. No ghost state enters result equality
or the snapshot wire.

Some admitted operations require separate model-domain proofs. The raw
assertion is their disjunction with the semantic mismatch:

```text
semantic mismatch
or any reachable model-domain exclusion
```

The solver checks the exclusion disjunct first. A bounded proof requires
this disjunct to be `UNSAT`. A timeout leaves the comparison `UNKNOWN`.
If an exclusion is reachable, the exact model can still search for a
semantic mismatch on a database outside **all** exclusions. A witness
there establishes a counterexample. An `UNSAT` result for that restricted
search establishes agreement only on those inputs. The overall verdict
remains `UNKNOWN`. Standalone `SAT` of the raw disjunction does not identify
which disjunct fired and cannot establish a counterexample.

For two deterministic logical results with only producer COUNT checks,
a separate [witness theorem](../TRUSTED_CORE.md#separating-results-with-an-optional-scalar-error)
can show that one side must succeed while the other can only fail or
return a different result. Replay requires both the unchecked difference
and exactly one side with a failing count for every admitted function
interpretation. This never changes the domain of an equivalence proof.

For a checked `Unwrap` projection marked `require_total`, the default exclusion
is an enabled, successful input execution containing a present row whose source
column is NULL. It is observed at the actual Project input, including stage-edge
overrides, and existentially binds all carried choices. Discharging it makes
eager evaluation harmless regardless of downstream demand. The unmarked form
retains its existing physical-storage and result-root/private-keyed-LeftSemi
error-demand contract. Neither form is admitted inside a relational subplan.

If a complete scan must evaluate every checked column as a returned
[value or DISTINCT key](../TRUSTED_CORE.md#checked-distinct-keys), the NULL failure
is observable directly. The row evaluator compares those errors. A
structural proof must establish equal failure sets as well as equality
of all successful results. No input is assumed to be free of NULLs.

A projection marked `require_at_most_one` carries the name of a physical,
non-null `Uint64` input column. Its value is a direct physical input column.
The exporter admits only the exact native shape
`Ensure(value, count <= Uint64(1), literal-String-message)`, with matching value
and result types. The separate exclusion asks whether any enabled, successful,
routed input contains a present row with count greater than one. It binds all
carried choices and is checked before result equality, even when a downstream
operator discards that row. The value-only projection is sound on databases
where this exclusion is false. A [guarded bag proof](../TRUSTED_CORE.md)
can discharge the semantic part on that domain while leaving the original
exclusion intact. A separate logical proof, `logical_checked_filter_congruence`,
keeps the checked producers and compares demand at their uses. A leading
comparison must see the same probe rows. A single comparison can
move from a filter on a private cross join into the join predicate if
the same guarded producer supplies the right row and the comparison
is the sole use of the checked value. For a lower and upper range
test, a split may skip the upper test on UNKNOWN only when both checks
have equal counts. Then a successful lower check rules out a new failure
at the upper test. The proof also compares the ordinary returned bags
independently of row visitation. It cannot remove a check or insert one
on a previously unchecked path. The marker is not allowed inside a relational subplan
or combined with another error marker. It adds no unbounded cardinality premise
and does not model the general error behavior of `Ensure`.

The explicit evaluator checks integral `AVG` at each producer. For up to
two non-NULL inputs, count and extrema identify the entire multiset.
For larger groups the [proper subtotal check](../TRUSTED_CORE.md#required-and-nullable-integer-avg)
must prove that every addition below the root and every integer input
conversion is exact. The root can then round the integer total once
before division. Reachable groups outside this condition trigger the
model-domain exclusion. Default mode uses shared uninterpreted functions
of `(count,min,max)` for the small case and `(total,count)` otherwise.
Distinct summaries can still produce equal binary64 results. Semantic `SAT` is
`UNKNOWN` pending exact binary64 replay. Only model-domain `UNSAT` followed by
semantic `UNSAT` can produce `VERIFIED_BOUNDED`. This extra abstraction rule
applies when the passive AVG function is used, not merely because another
operation has a totality obligation.

The command-line default is two row slots per table. Stage execution has a
fixed bound of two tasks; a modeled stage may use one or two. Explicit type,
value, expression, relation, choice, and construction ceilings are also part of
the accepted subset. Crossing a ceiling returns `UNSUPPORTED`; it does not
silently weaken the formula.

This is not unbounded SQL equivalence. It does not cover unsupported semantics,
inputs with more than `N` rows per table, execution with more than two tasks,
`ConvertToPhysical`, the execution engine, optimizer optimality, or error
codes/text beyond the modeled success/error distinction. `FORMULA_EMITTED` and
`UNKNOWN` are not proofs.

An opaque fingerprint says which calls share a function. It gives the solver
no particular implementation of that function. This applies to semantic
snapshots as well as native plans, including passive Double functions and
the possible failure of checked concatenation. A satisfiable mismatch can
therefore depend on a behavior the actual implementation never exhibits.

For `function_independent` evidence, [replay](../rbo_verifier/replay.py)
fixes the decoded input, leaves function interpretations free, and checks
whether any of them permits agreement or a model exclusion. Only UNSAT
confirms a difference. For example, changing the result of a NULL branch can
force a mismatch even when both non-NULL branches use opaque functions.
A candidate that cannot be confirmed gives `UNKNOWN`. Raw diagnostic SAT
remains available to test the encoding.

Native whole-partition Window operators may export the existing Decimal SUM/AVG
leaf in a projection when they have one direct aggregate argument, no order
keys, a complete-partition frame, and the existing nullable grouping-key and
grouped-SUM types. The ordinary window dataflow admission remains mandatory;
this representation does not widen the modeled window corridor.
