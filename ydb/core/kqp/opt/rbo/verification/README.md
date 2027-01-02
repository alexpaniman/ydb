# New RBO equivalence verifier

This offline checker compares two captured RBO plans over the same bounded
database. Check a single logical rewrite, compare Initial with the last
logical plan, or check Initial against the routed Final StageGraph. A proof
covers every input within the stated bounds and model assumptions. The
exporter and every encoding strategy are part of the trusted path.

Start with [one comparison from capture to verdict](ARCHITECTURE.md).
The [verifier reference](contracts/CATALOG.md) lists result codes, proof
methods and their checkers, scalar types, expression forms and plan nodes.
To look up a report field from a checkout, run these from the repository root.
The lookups need only Python.

```bash
v=ydb/core/kqp/opt/rbo/verification
PYTHONPATH="$v" python3 -m rbo_verifier --explain
PYTHONPATH="$v" python3 -m rbo_verifier --explain proof_origin
PYTHONPATH="$v" python3 -m rbo_verifier --explain logical_keyed_scalar_congruence
PYTHONPATH="$v" python3 -m rbo_verifier --explain witnesses
PYTHONPATH="$v" python3 -m rbo_verifier --explain conditions
PYTHONPATH="$v" python3 -m rbo_verifier --explain types
PYTHONPATH="$v" python3 -m rbo_verifier --explain if_present
PYTHONPATH="$v" python3 -m rbo_verifier --explain full
PYTHONPATH="$v" python3 -m rbo_verifier --explain limits
```

A method lookup points to the checker, the reasoning in
[the proof guide](TRUSTED_CORE.md) and a command to run one regression test
from the verification directory with `RBO_Z3` set.
An expression lookup names the functions that check its type and encode
its value. See [the IfPresent example](ARCHITECTURE.md#follow-an-expression-through-both-checks).
Use `--explain nodes` to see which rows and columns each join kind emits,
which aggregates require a state descriptor, and how stage connections
route rows. Look up one operator with `--explain Project`, `--explain avg`
or `--explain hash_shuffle`. The construction budgets in `--explain limits`
apply to individual encodings. A structural proof can cover a larger database.

Add `--explain-proof` to a comparison for a record of the checks that
actually ran. This example uses the two included TPC-H Q12 snapshots.

```bash
v=ydb/core/kqp/opt/rbo/verification
demo="$v/../verification_explorer/demo"
PYTHONPATH="$v" python3 -m rbo_verifier "$demo/tpch12.before.json" "$demo/tpch12.after.json" \
  --rows 1000000000000000000 --explain-proof --solver "$RBO_Z3"
```

In `proof_evidence.derivation`, the stage checks include the two partial
sums and their final merge by `l_shipmode`. The logical check then proves
sequence equality. The empty `residual_obligations` list means this
derivation discharged the whole comparison. To test the same plans using
symbolic rows, change the bound to `--rows 2` and add `--explicit-rows`.
See [how to read the proof](ARCHITECTURE.md#read-a-derivation) for the other
origins and the meaning of residual obligations.

When a logical comparison proves two empty results, check the
`total_empty_results` step before trusting the bound for a changed rule.
For example, `required_ranks: 3` with `maximum_peer_groups: 2` means
the join cannot return a row at that bound. Try a larger one to test
the rewrite on nonempty results.

The default checks equality of the sets of possible outcomes. For binary64
arithmetic, look at the fields in a successful verdict.

| Verdict field | What the proof establishes |
|---|---|
| `proof_obligation: "outcome_language_equality"` | Both plans allow the same outcomes. A structural proof may match visit orders or sort peers. `input_semantic_mode` records the arithmetic model. |
| `semantic_mode: "binary64_uf_universal_v1"` | Every enabled pair of independent schedules agrees under the shared primitive floating-point abstractions. |

Use [explicit rows](#cross-check-a-structural-proof-with-z3) to request
the second check on a binary64 pair. A satisfiable abstract mismatch
can suggest an input. A separate [witness check](TRUSTED_CORE.md#checking-a-witness-with-abstract-functions)
returns `COUNTEREXAMPLE` only when both plans can execute and no possible
outcomes agree on that input. The `witness_method` field distinguishes
`disjoint_outcomes`, which leaves arithmetic functions free, from
`binary64_ground_replay`, which also uses a small table of exact results.
An unconfirmed mismatch stays `UNKNOWN`. See the [theorem](contracts/THEOREM.md) and the
[assumptions card](contracts/EXTERNAL_ASSUMPTIONS.md) for the precise boundary.

For a code review, start with [how a verdict is justified](TRUSTED_CORE.md#review-a-logical-proof).
For details, see [the semantic contract](PLAN.md), [the audit map](TRUSTED_CORE.md),
[the findings and regression ledger](FINDINGS.md), or
[the benchmark runbook](BENCHMARK_COVERAGE.md). The
[historical archive](history/README.md) preserves previous results and milestone journals.

For a local visual walkthrough, open the standalone
[RBO Observatory](../verification_explorer/README.md): saved plan graphs,
operator inspection and counterexample traces, outside the proof-producing code.

## Check a captured rule change

With an ordinal capture, run this from the repository root. Set
`captures` to the [subqueries capture directory](offline/README.md#prepare-a-rule-corpus-once)
and `solver` to the Z3 executable. The example checks the second event
of Decorrelation 01. Replay runs offline.

```bash
PYTHONPATH=ydb/core/kqp/opt/rbo/verification \
python3 -m native_adapter verify --prefix "$captures/step-02/Decorrelation-01.sql" \
  --previous "$captures/step-01/Decorrelation-01.sql" --rows 2 --solver "$solver"
```

Both options take a query directory or its `attempt.json`. For the first
event omit `--previous`. For later events supply the immediately preceding
capture on the same root. Check `rewrite.event` for the stage, name and
ordinal. A rule application checks one rewrite. An atomic commit checks
the entire stage. The command reports the bound, verdict and hashes of
the three plans it used. It rejects missing or inconsistent evidence.

To find what changed between two optimizer builds, use the
[revision comparison workflow](offline/README.md#compare-optimizer-revisions).
It also runs on saved captures. The [fresh main replay](BENCHMARK_COVERAGE.md#fresh-main-replay)
reports results for 403 queries. The [frozen corpus](BENCHMARK_COVERAGE.md#current-offline-results)
keeps the original 886 comparisons stable across optimizer revisions.
The [mutation results](BENCHMARK_COVERAGE.md#stress-test-on-the-captured-logical-plans)
separate detected edits from equivalent edits and unresolved checks.
See the [confirmed examples and replay commands](FINDINGS.md#main-32979253d20)
for cases where the plans diverge.

For logical plans reading [`AS_TABLE($rows)`](native_adapter/README.md#row-list-parameters),
`--rows` also bounds the length of each row list. To set a smaller
limit on just that list, add `--table-rows 'AS_TABLE($rows)=1'`.
Counterexamples give the list elements under `witness["AS_TABLE($rows)"]`.

To check a whole rule across queries in one run, use an
[imported corpus](offline/README.md#prepare-a-rule-corpus-once).

```bash
v=ydb/core/kqp/opt/rbo/verification
PYTHONPATH="$v" python3 "$v/bin" --native-corpus "$corpora/subqueries" \
  --rule 'Push filter into join' --rows 2 --solver "$solver" --workers 8
```

The [batch command](offline/README.md#quick-batch-check) prints a JSON
summary and the individual verdicts. For isolated processes, saved receipts
and a report by cause, use the [offline rule workflow](offline/README.md#check-a-rule-across-queries).
The same captures can be used to
[test the verifier with deliberate mistakes](offline/README.md#test-the-verifier-with-deliberate-mistakes).
See the [UDF contract](native_adapter/README.md#check-a-new-pure-udf)
when a rewrite transports an unfamiliar scalar function. Using
`--assume-total-udfs` makes every proof or counterexample in that run
conditional. The status has a `_CONDITIONAL` suffix and `assumptions`
contains the exact contract. For an unconditional gate require
`status == "VERIFIED_BOUNDED"` on the intended domain.

For a manual comparison, supply the two native structures for the same
result slot and its original Initial archive. The Initial plan determines
whether the client observes a bag or a sequence. For the first rewrite
on root zero, use it as `before.json` too. For the first event on a later
root, use [the input recorded after earlier roots finished](BENCHMARK_COVERAGE.md#first-event-on-a-later-root)
as `before.json`. Earlier roots can change shared nodes.

```bash
PYTHONPATH=ydb/core/kqp/opt/rbo/verification \
python3 -m native_adapter verify before.json after.json --observation initial.json \
  --rows 2 --solver /path/to/z3 --search-scalar-witness
```

The standalone verifier accepts the same native captures. Build once
from the repository root, then run the binary wherever the plans and Z3
are available on a compatible host.

```bash
v=ydb/core/kqp/opt/rbo/verification
balance ./ya make --build relwithdebinfo "$v/bin"
"$v/bin/kqp_rbo_verify" --native --prefix "$captures/step-02/Decorrelation-01.sql" \
  --previous "$captures/step-01/Decorrelation-01.sql" --rows 2 --solver "$solver"
```

Put `--native` first for a rewrite, or use `--native-endpoint --capture
attempt.json` for [physical endpoints](native_adapter/README.md).
With two archives, use `--native-endpoint initial.json final.json
--row-bounds 1 2 1000000000000000000 --solver /path/to/z3`.
The [Decimal join example](offline/README.md#check-decimal-joins) shows
how routing can change a result after the logical checks pass.
The [key range example](offline/README.md#check-key-ranges) shows how
to check an empty interval and reproduce a one-row counterexample.
The default mode still reads semantic snapshots. The source command
above picks up Python edits immediately. Rebuild the binary to include
those edits.

The JSON verdict identifies the compared archives and the row cap per base
table. `VERIFIED_BOUNDED` reports a `proof_method`. For `smt` the solver ruled
out a mismatch in the bounded model. Other methods name the structural
argument or reduction used. `COUNTEREXAMPLE` reports input rows in `witness`
when the solver supplies a model. `SCHEMA_MISMATCH` identifies an incompatible
output contract, including a change in nullability.
`UNKNOWN` and `UNSUPPORTED` give a reason and leave the rewrite open.
Check the semantic mode and any input restrictions
before applying a result. A comparison covers the change between its two
snapshots, which may contain several rule applications. A counterexample at
one stage can disappear in a later rewrite. To check the whole logical
result, pass the Initial archive as both the first input and the observation,
and the last logical plan as the second input.

For scalar subqueries, the [native endpoint](TRUSTED_CORE.md#scalar-timing-and-complete-results)
can show when a join must read a checked value even on an empty probe.
The proof ends at the captured plan. For a literal zero limit, native
verdicts include a `LIMIT_ZERO_ITERATOR` entry in `runtime_warnings`.
It identifies the result slot and affected sides. Later MiniKQL execution
can still hit the [LIMIT 0 iterator failures](FINDINGS.md#a-single-empty-column-table-reproduces-the-limit-0-execution-errors).
If a lookup might return several rows, check
`restricted_proofs.scalar_lookups.replay_bounds` for a tested restriction.
The original verdict stays open.

When a logical pair outgrows the explicit row model, the verifier can
still look for a witness on up to two rows per table. It also tries the
row evaluator when two logical window programs fail to match. A report
with `witness_row_bound: 2` and `row_bound: 1000000000000000000` means
the reported database fits both bounds. Agreement on that smaller
domain cannot prove the original comparison. If a direct pair sweep
already includes two rows, the verifier reuses that check.

For logical joins with at least three reads, the verifier can first
try one row per table and two for tables read more than once.
`witness_table_row_bounds` records these caps. They keep all declared
input restrictions. An unsuccessful search falls back to the full
comparison. Use `--explicit-rows` to skip this search and plan proofs.

For `UNKNOWN` on an aggregate rewrite, look for
[`schedule_independent_projection`](native_adapter/README.md#comparing-possible-rounded-results).
It lists columns proved equal **together at the requested bound**, including
row multiplicities and any visible ordering. The other columns remain open.
If `conditional_proof.proof_method` is `joint_reduction_congruence`, read
`conditional_proof.assumption` for the extra scheduling guarantee needed
to cover the full result. A join rewrite can preserve every aggregate
input and still change the order in which the aggregate receives them.

Also look for `restricted_proofs`. Each entry gives a checked
set of input limits under which the full comparison succeeds. Pick one
entry and use its [`replay_bounds` arguments](native_adapter/README.md#replaying-a-restricted-proof)
in place of **all** the original row and data limits. Keep the same plans,
observation and solver. Check that the limits hold for the inputs you
care about before relying on the proof.

For example, a plan can evaluate `Unwrap(d)` before another plan's LIMIT
has discarded a row. If `restricted_proofs.not_null_columns` appears,
the comparison succeeds with the listed stored columns constrained to
be non-NULL. Repeat it with the supplied `--not-null /Root/t1.d` or the
corresponding names from the report. An outer join may still introduce NULLs.

If an output changed from optional to required, inspect
`after_optional_lift` when present. This second check wraps the required
values in `Just` and compares rows, errors and ordering against the original
observation. It reports the adapted columns and its own verdict. The main
verdict and exit code still report the schema problem. A later pair may
agree with each other and disagree with Initial. That pair stays
`UNSUPPORTED` even if the second check proves row equivalence. See the
[outer join example](FINDINGS.md#outer-join-output-nullability).

An `UNKNOWN` with `in_domain_proof_method` proves agreement only on inputs
where the reported model exclusions are unreachable. A scalar cardinality
check can leave this gap even when every successful result agrees.
Look in `guard_example.witness` for a small input and
`guard_example.failed_guards` for the side and node of each failing check.
Those counts can exceed one even when the query never reads the value.
The `scalar_lookups` entry can give a sufficient restriction on the lookup table.
With `--search-scalar-witness`, also look for `scalar_timing_example`.
It usually tries two rows per table. When a failing check needs more,
the search can use up to four rows to explain a self-join.
Its `outcomes` show success or error under two assumptions about when
to check the count. If `conflict` is `every_fixed_placement`, compare
the results for `candidate` and `lookup_only`. Each fixed choice of
check timing fails on one of those inputs. The ordinary verdict stays
inconclusive because the capture leaves actual check timing open.
Look for `scalar_timing_proof` even without a conflict. It covers errors
and successful results at its own bound. If one timing fails, the
verifier checks the other. With `timing: independent` each check on
each side can use either rule. All these proofs remain conditional.
For example, short-circuit evaluation can skip a check that the
modeled consumer would run.

Use [`find-scalar-input`](native_adapter/README.md#checking-when-a-logical-rewrite-demands-a-scalar)
on the same pair. It looks for a small input where the point of evaluation
changes whether the two plans agree on success or error.
Add `--paired` to look for two databases with identical scalar lookup
rows where no fixed choice of checking each COUNT at its producer or
consumer preserves success and error on both. See the
[four-row Q14 example](BENCHMARK_COVERAGE.md#paired-scalar-inputs).
For an integral AVG, `UNKNOWN` can include a
[`rounding_example`](native_adapter/README.md#understanding-an-avg-rounding-example).
It gives the input rows and two ways to sum one group's values that
produce different means. Look for `restricted_proofs.integer_ranges`
or `restricted_proofs.key_rows` to see which bounds suffice for a proof.
The [Q17 replay](native_adapter/README.md#understanding-an-avg-rounding-example)
shows how to check the original pair with those bounds.
For a Decimal SUM, check
[`restricted_proofs`](native_adapter/README.md#bounding-decimal-sums-across-joins).
Each entry proves the same comparison under its own row or value bounds
and any listed functional dependencies. The original verdict stays open.

On a physical endpoint, a large comparison can also return a
[`conditional_proof`](native_adapter/README.md#checking-a-large-physical-plan).
Look for `initial_rounding_example` to see which input values make an
AVG or sample deviation sensitive to order. A `restricted_proofs.key_rows`
entry can keep the requested table bound while limiting only the rows
with the same key.
The `conditional_proof.command` field names the check to run with `--native-condition`. For example,
to check an AVG premise against a table export, use the same capture
and bound as the original comparison.

```bash
"$v/bin/kqp_rbo_verify" --native-condition verify-avg-inputs \
  --capture attempt.json --rows 1000000000000000000 \
  --source-utf8-csv /Root/hits hits.csv
```

Only a complete export of the required fields can establish the premise
for that table. Without a file, the command checks the implication and
lists the input groups it depends on.

To try several caps on one pair, replace `--rows 2` with
`--row-bounds 2 3 10`. A proof at a larger cap covers every smaller cap.
A concrete witness at a smaller cap also fits every larger cap for the
same input domain. The verifier records when it uses either implication.
For large caps, structural proofs can compare operators without allocating
a symbolic row for every possible input row. Checks that need the explicit
row model can hit size or time limits. The [offline runner](offline/README.md)
adds memory and wall-time guards for batch runs.

See the [frozen stage replay](BENCHMARK_COVERAGE.md#offline-stage-release)
for the reference inputs and expected results, and the
[native adapter](native_adapter/README.md) for whole-query captures and
multiple row bounds.

### Cross-check a structural proof with Z3

For review, run the same pair at a small bound with `--explicit-rows`.
Keep the original observation and any input restrictions. This example
also writes the canonical SMT obligation for inspection.

```bash
PYTHONPATH=ydb/core/kqp/opt/rbo/verification \
python3 -m native_adapter verify before.json after.json --observation initial.json \
  --explicit-rows --rows 2 --solver /path/to/z3 --timeout-ms 60000 \
  --emit-smt check.smt2
```

To audit a physical rewrite, pass the Initial and routed Final archives
or the complete capture. Both commands use the captured connections and
model two tasks with [symbolic routing](TRUSTED_CORE.md#comparing-shuffle-keys).
For a staged counterexample, check `witness_routing`.

| Value | What the input shows |
|---|---|
| `routing_independent` | The plans differ under every allowed task assignment. |
| `dq_hash_v2_two_tasks` | The difference survives with the two-output DQ HashV2 results on sampled keys. Other assignments remain free. |
| `symbolic_tasks` | One modeled assignment exposes a difference. Verify that the runtime can make that assignment. |

Use `--explain witnesses` for the separate requirements on arithmetic
and other abstract functions. None of the routing labels implies an
execution on a cluster.

```bash
v=ydb/core/kqp/opt/rbo/verification
PYTHONPATH="$v" python3 "$v/bin" --native-endpoint initial.json final.json \
  --explicit-rows --rows 2 --solver /path/to/z3 --timeout-ms 60000
PYTHONPATH="$v" python3 "$v/bin" --native-endpoint --capture attempt.json \
  --explicit-rows --row-bounds 1 2 --solver /path/to/z3 --timeout-ms 60000
```

Look for `"explicit_rows": true` and, on success, `"proof_method": "smt"`.
This mode evaluates both original plans, including their sorts, without
the structural proof or a reduced row bound. It can expose a mistake in
a proof rule. Both paths share the adapter and scalar interpretation,
and agreement at two rows only checks that bound. A solver timeout leaves
the cross-check open. The [cross-check results](BENCHMARK_COVERAGE.md#offline-refactor-cross-check)
separate successful rechecks from unknowns and context-only cases.

For example, the [window expansion walkthrough](offline/README.md#check-window-expansion)
checks integer AVG over grouped sums. At three rows a singleton range
on a nullable grouping column lets the verifier rule out regrouping errors.
To check every saved example of a rule, add `--explicit-rows` to
`python3 -m offline run` with the same `--rule` selection.

For ordered results, Z3 may first check a
[proposed ordering](TRUSTED_CORE.md#checking-a-proposed-ordering). One
legal ordering shows that the plan can execute. A separate check must
cover every allowed ordering. For a large sort, Z3 can also prove
that [at most one row is present](TRUSTED_CORE.md#when-a-sort-can-return-at-most-one-row)
on each side and compare that row directly. The emitted file always contains the
canonical comparison, including the original quantifiers, so running
Z3 on the file alone can take longer than the verifier.

For a separate obligation at each bound, omit `--emit-smt` and replace
`--rows 2` with `--row-bounds 2 3`. Use a direct pair without `--via` or
`--search-scalar-witness`. A boundary that requires native context alone
has no complete row interpretation and returns `UNSUPPORTED`.

## Develop from exports

The [historical mutation study](HISTORICAL_MUTATIONS.md) maps public
optimizer reports and the older repair inventory to executable test cases.
Run `python3 -m offline history --solver "$RBO_Z3" --output /tmp/history.json`
to check the deliberately broken plans, their controls and the fixed inputs.
Use [the SQL fixture](HISTORICAL_MUTATIONS.md#inject-before-native-lowering)
and `--native-captures` to change copies of actual optimizer exports before
lowering. The [six regression cases](HISTORICAL_MUTATIONS.md#seven-historical-optimizer-fixes)
cover join reordering, implicit Double comparisons, key conversion and
partitioning through lookups and FULL joins. The same SQL has a separate
[paired engine replay](runtime_ut/README.md#historical-optimizer-queries).
The [optimizer team audit](OPTIMIZER_AUDIT.md) shows when to compare
against an independent initial plan or run an engine check.

The normal development loop uses saved exports and source Python. It does not
build native code or start YDB. Use the [offline corpus workflow](offline/README.md)
to import immutable initial/final snapshots, replay selected cases, and compare
proofs and timings across Python changes. The corpus preserves exact input bytes,
capture provenance, result-bundle order and diagnostic observation anchors.
Store real captures and runs in a persistent directory, outside temporary caches.

From the repository root, run focused tests with an existing solver:

```bash
python3 ydb/core/kqp/opt/rbo/verification/dev.py --suite core \
  --solver /existing/path/z3 --require-solver

python3 ydb/core/kqp/opt/rbo/verification/dev.py --suite workflow \
  --solver /existing/path/z3 --require-solver
```

`dev.py` uses the lowest numbered CPU in its affinity mask and the offline
runner's allocation, address-space, process-tree RSS and wall-time limits.
`--filter '*Name*'` narrows the test selection. `--artifacts NEW_DIRECTORY`
retains logs and a process receipt. If you run multiple filtered suites at
once, give each a different available CPU with `taskset -c`. Otherwise the
suites share one CPU and can exhaust solver deadlines. Check the `cpu`
field in each `test-process.json` receipt.

`--suite tools` runs the inspector, trace replay, confirmation and rewrite
localization tests. `--suite all` covers these, the full semantic suite and
the offline workflow. The default wall limits are 120 seconds for core or
tools, 600 for workflow and 1200 for all. Use `--wall-seconds` to override
the limit for the test process. Without an explicit solver
or `RBO_Z3`, the runner skips solver-dependent tests. This command never
invokes `ya` or downloads dependencies.

For structures rejected by the native semantic exporter, the optional
`--native-structure` capture sidecar preserves typed expression DAGs independently
of semantic admission. The [Python native adapter](native_adapter/README.md)
can compare two saved logical archives directly. It reconstructs joins, grouping
sets, supported windows, shared inputs, packed join trees and typed subplan
bindings. The adapter checks each inferred schema and reports unsupported
operations before invoking the solver. Complete semantic endpoints use the
ordinary verifier, including its physical stage checks.

Native builds are needed when changing capture fields, production optimizer
code, or the captured main revision. Batch those changes and recapture affected
cases once; Python encoding and solver iteration should reuse existing exports.

## Build and test

For a verifier-only change, start with [the offline tests](#develop-from-exports).
The full Python suite uses saved fixtures and an existing Z3 executable.
Run this at the repository root with `RBO_Z3` set.

```bash
python3 ydb/core/kqp/opt/rbo/verification/dev.py --suite all --require-solver
```

For native builds and tests, run `balance ./ya make` in the worktree root.
Keep `balance` for filtered tests and retries too. These can compile and
link dependencies even when the test itself is small.

For the full verifier suite on a busy Linux worker, use the following
command. The Flake8 estimate schedules the larger Python test files in
smaller batches. All checks still run with the usual one-minute lint limit.
The optimizer test target `ydb/core/kqp/ut/rbo` also includes the
verifier's Python unit tests, so use the same estimate there.

```bash
set -o pipefail
balance ./ya make --build relwithdebinfo --auto-clean=no \
  -DRBO_LOW_MEMORY_LINK=yes -DFLAKE8_FILE_PROCESSING_TIME=15 \
  --keep-going -tA ydb/core/kqp/opt/rbo/verification 2>&1 | tail -40
```

On memory-constrained Linux hosts [the local build guard](tools/run_limited.py)
can also cap the local process tree. With `RBO_BUILD_CPUS=1` it pins that
tree to one CPU, sets an 8 GiB data limit and a 64 GiB address-space limit
per process, and samples memory usage. It stops the tree if aggregate RSS
exceeds 16 GiB or host available memory drops below 16 GiB. Sampling can
miss short spikes. The scheduler still controls compiler and linker admission.

For `native_cpp_ut` and the server-sized `integration_ut`, `benchmark_ut`, `prefix_capture/bin`, and `ydb/core/kqp/ut/rbo`
executables on Linux, add `-DRBO_LOW_MEMORY_LINK=yes`. This opt-in setting strips
debug sections only when linking these executables and disables their GDB
index. It reuses the `relwithdebinfo` objects; the resulting executables have
no source-level debug information. Normal builds retain their debug information.
The build guard also kills tracked descendants when the build driver exits, including children
that ignore termination. Its small process-lifecycle checks need no compiler or
large allocation:

```bash
python3 -m unittest ydb.core.kqp.opt.rbo.verification.tools.test_run_limited
```

When checking only the structural export fixtures, build the executable
once and run the selected fixture directly. This avoids compiling the
full native suite's Z3 and verifier dependencies.

```bash
set -o pipefail
RBO_BUILD_CPUS=1 YA_BUILD_THREADS=1 python3 ydb/core/kqp/opt/rbo/verification/tools/run_limited.py \
  balance ./ya make --build relwithdebinfo --threads=1 --link-threads=1 \
  --test-threads=1 --dist-store-threads=1 --memory-limit=48GB \
  -DRBO_LOW_MEMORY_LINK=yes \
  ydb/core/kqp/opt/rbo/verification/native_cpp_ut 2>&1 | tail -n 100

repository_root="$PWD"
mkdir -p /var/tmp/rbo-native-fixtures/testing_out_stuff
(
  cd /var/tmp/rbo-native-fixtures
  RBO_BUILD_CPUS=1 python3 "$repository_root/ydb/core/kqp/opt/rbo/verification/tools/run_limited.py" \
    "$repository_root/ydb/core/kqp/opt/rbo/verification/native_cpp_ut/ydb-core-kqp-opt-rbo-verification-native_cpp_ut" \
    TNativeSemanticSnapshot::NativeStructurePersistsTypedLogicalConformanceFixtures 2>&1 | tail -n 100
)
```

The conformance fixture writes filtered, unfiltered and analytical native and semantic JSON pairs
to `testing_out_stuff/native-structure-conformance-*.{native,semantic}.json`.
Keep these exports and their native source/binary identities for subsequent
Python adapter checks. The remaining native tests may require additional test
data, verifier executables and Z3; the structural-only filter does not run them.

Tests include the build. Add `-F '*test-filter*'` for a focused run.
Both `cpp_ut` and `native_cpp_ut` use the current operator API and numeric
column IDs. The first checks exporter contracts and limit rewrites. The second
also compares native operator fixtures with the offline model, including
window frames, grouping sets and stage routing.
The recursive verification target also includes inspector, replay, confirmation,
localization, prefix-capture, and benchmark tests. The intentionally failing
[Decimal runtime diagnostic](runtime_ut/README.md) is manual and not recursed.
Pure coverage-policy checks also have a lightweight
[benchmark_policy/ut](benchmark_policy/ut) target without the real KQP host or Z3.
Use `set -o pipefail` when the shell must retain the build/test exit status.

The Python kernel has no package dependencies. Hermetic `ya` tests use the
pinned `contrib/tools/z3` executable, not an ambient solver. Lightweight
`python3 -m unittest discover -s ydb/core/kqp/opt/rbo/verification/ut`
skips solver cases unless `RBO_Z3` names a compatible executable.

## Verify and inspect

```bash
PYTHONPATH=ydb/core/kqp/opt/rbo/verification \
python3 -m rbo_verifier initial.json final.json \
  --rows 2 --timeout-ms 10000 --construction-timeout-ms 120000 --solver /path/to/z3 \
  --emit-smt obligation.smt2
```

`--construction-timeout-ms` separately limits snapshot loading, model construction,
and canonical rendering requested by `--emit-smt`. It requires POSIX interval
timers on the main thread and never replaces an existing timer. Expiry returns
`UNKNOWN` with `phase: construction`, before writing a formula or starting a
solver. The benchmark uses a fixed 120-second construction deadline in addition
to its solver budget and records it in each corpus report. This resource limit
does not change the required query lists or proof bounds.

The verdict includes the row bound and fixed task bound of two. Without
`--solver`, successful construction returns `FORMULA_EMITTED`, not a proof.
`--emit-smt` writes the canonical obligation, not the actual internal solver
portfolio. See the [theorem and solver protocol](contracts/THEOREM.md), especially
the mandatory model-domain exclusions for checked-String totality, exact native
scalar cardinality guards, and integral AVG: standalone `SAT` of the raw
disjunction is not a counterexample. A scalar guard is projected away only after
proving its physical count cannot exceed one on any reachable input at the bound.

For multiple buffered results, pass `--bundle bundle.json` instead of the two
snapshot paths. Its strict manifest lists result slots in client-visible order:

```json
{"format":"ydb-rbo-result-bundle","version":1,
 "observation":"buffered_tuple_or_error",
 "results":[{"before":"r0.initial.json","after":"r0.final.json"},
            {"before":"r1.initial.json","after":"r1.final.json"}]}
```

Paths are relative to the manifest. The checker compares the joint result tuple
over one shared database, not independent per-result proofs; any slot error is
one buffered query error. Streaming prefixes and effects are excluded. If any
root requests binary64 mode, it applies to every slot and both sides and is
recorded in the verdict. Bundle proofs do not enable multi-result runtime replay.

### Check whether a bound exercises nonempty results

Add `--diagnose-nonempty-output --diagnostic-timeout-ms 10000` to a solver
invocation. After verification, a separate diagnostic asks whether each side can
produce a successful nonempty result at the same bound. Its own shared deadline,
errors and `SAT`/`UNSAT`/`UNKNOWN` answers never change the equivalence verdict.

`SAT` means modeled reachability, not a runtime witness: opaque or floating
abstractions may admit extra behaviors. `UNSAT` means no successful nonempty
execution; it does not distinguish empty results from unavoidable errors.
Model-domain exclusions must first be ruled out. For bundles, all result slots
must succeed and at least one must contain a row; before and after may use
different databases. This checks neither every branch nor mutation sensitivity.

A passing proof can therefore have two `UNSAT` diagnostics. For example, TPCDS
q8's `HAVING COUNT(*) > 10` cannot produce a group at two rows per table.
Use targeted larger bounds or small semantic mutation checks to exercise such
behavior; do not weaken the original query or count reachability as a proof.

### Inspect a candidate

```bash
ydb/core/kqp/opt/rbo/verification/inspect_bin/kqp_rbo_inspect plan final.json

ydb/core/kqp/opt/rbo/verification/inspect_bin/kqp_rbo_inspect \
  witness initial.json final.json --query exact-query.yql \
  --verifier-verdict saved-verdict.json --rows 2 --solver /path/to/z3
```

The saved verdict pins the exact candidate database; the inspector may solve
routing and bounded choices but cannot silently substitute another database.
Trace digests bind normalized snapshots and the exact query. They are
producer-revision-specific, not a promise of cross-revision renderer stability.

## Confirm a candidate

Every coverage `COUNTEREXAMPLE` requires explicit confirmation on isolated YDB
targets; this is separate from recursive tests because replay creates and
retains namespaces on those targets.

```bash
ydb/core/kqp/opt/rbo/verification/confirm_bin/kqp_rbo_confirm \
  /path/to/tpcds_coverage.json \
  --inspector /path/to/kqp_rbo_inspect --solver /path/to/z3 \
  --replay /path/to/kqp_rbo_replay --ydb /path/to/ydb \
  --artifacts /new/path/confirmation \
  --baseline-endpoint grpc://baseline-host:2136 --baseline-database /Root/baseline \
  --candidate-endpoint grpc://candidate-host:2136 --candidate-database /Root/candidate
```

Use matching configurations except for legacy versus new RBO, with new-RBO
fallback disabled. Supply the exact captured query, including benchmark
compatibility definitions. Confirmation validates SHA-bound inputs and processes
every candidate. Missing evidence, nondeterminism, multi-result queries, or child
protocol failures produce `UNRESOLVED`, never a proof.

`REAL_RESULT_DIVERGENCE` means real executions differed; `NOT_REPRODUCED`
does not prove equivalence. Replay records `trace_plan_reproduced:false`:
the reduced catalog and external CLI do not establish that the exact supplied
StageGraph ran. Replay never deletes existing or generated YDB objects.
Detailed replay mechanics and the retained original invocation are in the
[archived replay section](history/pre-audit-refactor/README.md#real-ydb-counterexample-replay).

## Localize and preserve findings

The [transformation localizer](tools/README.md) checks both halves of each
captured interval, then descends to every adjacent step. Equivalent endpoints
do not prune an interval: transformations can cancel. Its explicit
`OPTIMIZER_TRANSFORMATION_PAIR` scope is diagnostic, not a normal Initial/Final
proof. The optional sequential strategy retains the earlier first-prefix scan.

For exhaustive audits, `--strategy adjacent --all-steps` checks the initial/final
pair and every adjacent boundary, including the final suffix. It omits coarse
interval proofs while retaining the same per-step coverage and snapshot guards.
For N nonzero events this requires N+2 proof calls, compared with 2N+1 for the
default midpoint schedule. Export failures and solver timeouts remain coverage
gaps; neither schedule attributes them to optimizer bugs.

Preserve the exact query, snapshots, raw verdict, formula, inspector trace,
confirmation streams, and relevant prefix captures. A model error and a runtime
divergence can coexist; retain a regression for each established cause.
Keep verifier/model changes separate from optimizer fixes; land an optimizer
fix with its focused regression. Change measured coverage claims only after
the corresponding complete rerun. No intentionally failing commit is needed
solely to preserve a finding.
