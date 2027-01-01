# Offline verifier development

Use saved snapshots with the current Python source. Offline replay needs
an existing Z3 executable and runs without starting YDB. Preparing new
captures uses the native exporter as described below.

From the repository root:

```bash
export PYTHONPATH="$PWD/ydb/core/kqp/opt/rbo/verification"
export PYTHONDONTWRITEBYTECODE=1
python3 -m offline --help
```

## Check a rule across queries

To check just one application directly from the exporter, use
[`verify --prefix`](../README.md#check-a-captured-rule-change).
It shares the importer's checks for adjacent events.

Use an imported rule corpus to check every application of a specific rewrite.
For example, set `solver` to an existing Z3 executable and run the following
from the repository root with the environment above.

```bash
python3 -m offline run "$corpora/subqueries" --rule 'Rewrite right join' \
  --rows 2 --solver "$solver" --output right-check
python3 -m offline report "$corpora/subqueries" right-check
```

`--stage` selects a complete optimizer stage. Combine it with `--rule` or
`--changed-only` for narrower checks. Changed means the native file bytes
differ, which includes changes to metadata. A rule application identifies
one event. An atomic commit identifies the entire stage. Inspect the
receipt linked in `non_proofs` for the bound, witness or blocker. The report
counts a rejected typed scalar signature once per comparison and separates
operators blocked by an operand. For a manually reviewed overload see
[new pure UDFs](../native_adapter/README.md#check-a-new-pure-udf).

Supplying `--assume-total-udfs FILE` acknowledges the contract for that
run only. Receipts and summaries distinguish `VERIFIED_BOUNDED_CONDITIONAL`
and `COUNTEREXAMPLE_CONDITIONAL` from unconditional results. On import
the runner checks the status against the recorded contract, its digest and
the `assumptions` list. A receipt that drops the conditional marker fails
validation. An ordinary batch gate still requires `VERIFIED_BOUNDED`.

Use `--shard 0/2` and `--shard 1/2` in separate runs to split the selected
IDs. Give both output directories to `report`. Shards must be disjoint and
agree on verifier, solver, Python, assumptions and budgets. Check `not_run`
when interpreting a partial report.

### Quick batch check

For repeated checks during development, use a previously imported
`native-pair` corpus. These two commands run the same comparison.
The standalone binary also works outside the checkout.

```bash
v=ydb/core/kqp/opt/rbo/verification
"$v/bin/kqp_rbo_verify" --native-corpus "$corpora/subqueries" \
  --rule 'Push filter into join' --rows 2 --solver "$solver" --workers 8
PYTHONPATH="$v" python3 -m native_adapter verify-corpus "$corpora/subqueries" \
  --rule 'Push filter into join' --rows 2 --solver "$solver" --workers 8
```

Omit the rule to check the whole corpus. You can combine `--rule`,
`--stage`, `--changed-only` and repeated `--case ID` filters. The stage
can also come from the frozen benchmark provenance. Use
`--search-scalar-witness` for the extra small-input search. Use
`--explicit-rows` separately to cross-check a small bound with all
structural shortcuts and intermediate proof chains disabled.

Add `--explain-proof` to keep the derivation for each check in a batch.
For a proof by a chain of rewrites, inspect `proof_chain` for the
evidence on each link. A smaller bound can inherit a proof. In that case
`proof_origin` says `inherited` and the evidence keeps the checked bound.

Read `counts` first. Each element of `results` contains `case_id`,
`case_sha256` and the same `verdict` as a single rewrite check. Results
follow manifest order. The exit code is the largest individual exit code.
Zero means all proved. One indicates a counterexample or schema mismatch.
Two means at least one check was inconclusive or an error occurred, so
also check for counterexamples in the report. An invalid corpus or an
empty selection fails without a results list.

Use `--row-bounds` in place of `--rows` to check several bounds together.

```bash
"$v/bin/kqp_rbo_verify" --native-corpus "$corpora/grouping" \
  --row-bounds 2 1000000000000000000 --solver "$solver" --workers 8
```

Read `counts_by_bound` for the totals at each bound. The `row_bounds`
list keeps the first occurrence of each requested bound. Each case's
`verdict.results` follows that order. A proof for a larger input cap
can establish a smaller one (`implied_by_row_bound`). Conversely a
concrete witness also refutes larger caps (`witness_row_bound`). Transfer
requires the same admitted archives and compatible input restrictions.
If a direct logical pair exceeds the row budget, the verifier can retry
with two rows per table. The optional scalar search can also restrict
individual tables (`witness_table_row_bounds`). The offline runner checks
the reported rows against both the search caps and the requested bound.
`--explicit-rows` constructs the row obligations independently at every
bound. Use small bounds for that mode.

The command validates every file, including those outside the selection.
With multiple workers it checks hashes in parallel, then closes the
validation threads before starting proof workers with POSIX fork.
The default is one worker.

Cases sharing the original observation run together. Within each group,
the worker follows matching plan digests so the output of one rewrite
can serve as the next input. Each worker keeps at most four decoded
plans for its current group. It rechecks each file digest on reuse and
keeps different decoding modes separate. Within a group it also reuses
[type checks](../TRUSTED_CORE.md#reading-repeated-type-annotations)
on identical struct member arrays at the same nesting depth. Each
archive still gets its own objects and type budget. When the original observation
and before plan have identical bytes, the single-pair verifier uses
the complete before plan as its observation. Batch replay checks both
files and decodes that plan once. Branches, cycles and repeated
cases each retain their own comparisons. Every comparison constructs
its own proof. Solver and construction timeouts apply per check. For per-case
memory limits, process isolation and persistent receipts, use
[`offline run`](#check-a-rule-across-queries).

### Prepare a rule corpus once

This step needs a native build and starts the local YDB preparation harness.
Replay uses only the saved files. Use the actual revision of the exporter.
Each capture and import needs a new directory.

The [input generator](../tools/regression_inputs.py) reads live optimizer
tests and the [regression SQL](../tools/fixtures) kept with the verifier.
In a fixture, the initial statements create the tables. Each line such
as `-- Grouping-01` starts a query and gives it a stable file name.
This keeps multi-statement queries intact. The generated `inputs.json`
records the source and SHA-256 for each query.

```bash
v=ydb/core/kqp/opt/rbo/verification
balance ./ya make --build relwithdebinfo -DRBO_LOW_MEMORY_LINK=yes "$v/prefix_capture/bin"
revision=$(git rev-parse HEAD)
work=$(mktemp -d)
corpora="$work/corpora"
for suite in subqueries joins aggregation functions; do
  inputs="$work/inputs/$suite"
  captures="$work/captures/$suite"
  python3 "$v/tools/regression_inputs.py" "$inputs" --suite "$suite"
  python3 "$v/tools/capture_rules.py" --input "$inputs" --output "$captures" \
    --capture "$v/prefix_capture/bin/kqp_rbo_prefix_capture" --source-revision "$revision"
  python3 -m offline import-rules --captures "$captures" --queries "$inputs/queries" \
    --suite "$suite" --corpus "$corpora/$suite" --provenance "$captures/provenance.json"
done
```

The driver prepares complete histories, then captures each required prefix
before stage assignment. It selects roots separately on multi-result queries.
The importer checks SQL and schema hashes, event histories, adjacent ordinals,
root and result indices, and identical Initial bytes. For the first event
on a later root, the exporter saves a separate input after earlier roots
finish. The importer checks its SHA-256 digest and retains Initial as the
observation. Older captures without this input report a gap in `import.json`.
Recapture the affected SQL to check the event. Import exits 1 for gaps and
retains valid comparisons. Exit 2 indicates a failed import.
Queries that never produce a plan do not count as proofs.

### Check grouping sets

Use `for suite in grouping` in the [preparation loop](#prepare-a-rule-corpus-once).
The seven source queries exercise grouping masks, nested reductions
and correlated HAVING. Another 18 vary the selected keys and measures
for ROLLUP, CUBE and repeated empty sets. With the exporter at
`b90a391da19`, `Grouping-03.sql` stopped before Initial at HAVING GROUPING
with an invalid filter count. Import reports this gap and keeps 24 queries.

```bash
"$v/bin/kqp_rbo_verify" --native-corpus "$corpora/grouping" \
  --rule 'Expand distinct aggregation rule' --solver "$solver" --rows 2
```

The three primary-key controls prove. The other three cases reproduce
[overcounted totals](../FINDINGS.md#count-distinct-can-overcount-a-grand-total).
Use the unfiltered command to check all adjacent events.

### Check key ranges

Use `for suite in decimal-ranges-row decimal-ranges-column exclusive-ranges`
in the [preparation loop](#prepare-a-rule-corpus-once). The two Decimal
suites each cover [14 literal predicates and six symbolic comparisons](../tools/regression_inputs.py).
The integer suite covers 32 distinct queries using separate tables
for each key width and layout. Its parameters
range over the declared type, including equal and reversed endpoints.

```bash
python3 -m offline sweep "$corpora/decimal-ranges-row" "$corpora/decimal-ranges-column" \
  "$corpora/exclusive-ranges" --solver "$solver" --rows 2 --output "$work/ranges-two" --workers 8

plans="$work/captures/exclusive-ranges/history/ExclusiveRangeInt32-05.sql"
"$v/bin/kqp_rbo_verify" --native-endpoint \
  "$plans/native-structure-0.json" "$plans/native-structure-1.json" \
  --solver "$solver" --row-bounds 2 1000000000000000000
```

The second command checks `k > $p AND k < $p`. The result must be empty
for every parameter. For a negative control keep the Initial archive
from case 05 and use the Final archive from case 06, which includes
both endpoints. One row with `k = $p` distinguishes the plans.

### Check Decimal sums across joins

Use `decimal-sums` in the [preparation loop](#prepare-a-rule-corpus-once).
The 15 generated queries include a cross product worth +1 per pair and
a separate input worth −1 per row. Case 02 returns the same SUM twice.
Case 03 computes the SUM separately in each arm of a UNION ALL.
Compare their Initial plans with the first plan's output contract.

```bash
history="$work/captures/decimal-sums/history"
shared="$history/GeneratedSharedSum-02.sql/native-structure-0.json"
copied="$history/GeneratedSharedSum-03.sql/native-structure-0.json"
"$v/bin/kqp_rbo_verify" --native "$shared" "$copied" --observation "$shared" \
  --solver "$solver" --rows 1000000000000000000 --table-rows /Root/c=1 \
  --table-rows /Root/b=100000000000000000
```

Expect `UNKNOWN` and a proof at a smaller bound. The product can supply
exactly 10³⁵ positive terms. Adding −1 last can leave positive infinity.
Adding it before the last +1 leaves a finite sum. These orders explain
the [arithmetic restriction](../native_adapter/README.md#bounding-decimal-sums-across-joins).
Proving a plan difference would also require evidence about which orders
each plan permits. Change the cap on `/Root/b` to `99999999999999999`
and the original comparison proves.

For a two-row control compare the Initial plan of `GeneratedOuterSum-01`
with cases 07 and 03. Case 07 swaps LEFT to RIGHT while exchanging inputs.
Case 03 exchanges only the inputs, so unmatched rows can change the sum.

```bash
before="$history/GeneratedOuterSum-01.sql/native-structure-0.json"
for id in 07 03; do
  after="$history/GeneratedOuterSum-$id.sql/native-structure-0.json"
  "$v/bin/kqp_rbo_verify" --native "$before" "$after" --observation "$before" \
    --solver "$solver" --rows 2 --explicit-rows
done
```

The second check should return a counterexample. Both checks use Z3
on the saved plans with structural shortcuts disabled.

### Check Decimal joins

Use `decimal-joins` as the suite in the [preparation loop](#prepare-a-rule-corpus-once).
The generator takes seven table definitions from
[the Decimal join schema](../tools/fixtures/decimal-joins.sql)
and constructs 41 queries with the grace and map pragmas. Each table uses
column storage. The rows are symbolic, including those of `DecimalEmptyRight`.

Check both the individual rule steps and the final task routing. The 566
adjacent pairs end before stage assignment, so they cannot detect the
[mixed-scale routing issue](../FINDINGS.md#equal-decimal-values-can-reach-different-tasks-before-a-semi-join).

```bash
python3 -m offline sweep "$corpora/decimal-joins" --solver "$solver" \
  --rows 2 --output "$work/decimal-two" --workers 8

plans="$work/captures/decimal-joins/history/DecimalJoin-17.sql"
"$v/bin/kqp_rbo_verify" --native-endpoint \
  "$plans/native-structure-0.json" "$plans/native-structure-1.json" \
  --solver "$solver" --row-bounds 1 1000000000000000000
```

The second command should exit 1 with a counterexample for each cap.
The one-row witness also refutes the large bound. Decimal values in the
JSON witness are stored coefficients. For 1 and 1.0, look for 1 at scale
zero and 10 at scale one. Repeat with `DecimalJoin-36.sql` for the
corresponding broadcast plan, which should verify at both caps.

### Check set operations

Use `sets` as the suite in the preparation loop to run the 19
[by-name alignment and NULL equality cases](../tools/fixtures/sets.sql).
The queries keep the fixture's `YqlSelect` pragma. The table uses column
storage and its rows are symbolic. The comparisons exercise aliases,
missing columns, numeric casts, NULLs and packed Decimal NaNs.

```bash
python3 -m offline sweep "$corpora/sets" --solver "$solver" \
  --rows 2 --output "$work/sets-two" --workers 8
```

For a direct SMT check of the CBO decision on NaN keys, use the
standalone verifier built in the [quick start](../README.md#check-a-captured-rule-change).

```bash
pair="$corpora/sets/cases/sets.SetOperations-08.sql.r0.e011"
"$v/bin/kqp_rbo_verify" --native "$pair/before.json" "$pair/after.json" \
  --observation "$pair/observation.json" --solver "$solver" --rows 2 --explicit-rows
```

### Check grouped DISTINCT

Use `grouped-distinct` in the preparation loop to check
[the grouped DISTINCT fixtures](../tools/fixtures/grouped-distinct.sql),
including computed expressions, repeated aliases, hidden keys, scalar
subqueries and the three ORDER BY variants. The input table uses column
storage. Empty and populated executions share a symbolic database.

```bash
python3 -m offline sweep "$corpora/grouped-distinct" --solver "$solver" \
  --rows 2 --output "$work/grouped-distinct-two" --workers 8
```

### Check window expansion

Use `windows` as the suite in the preparation loop above to capture the
window examples from the RBO aggregation tests. With those files saved,
recheck the rule offline from the repository root.

```bash
python3 -m offline run "$corpora/windows" --rule 'Expand whole partition window rule' \
  --rows 2 --solver "$solver" --output "$work/window-expansion"
```

To audit all 23 expansions with Z3, select the same rule and request
explicit rows. This run reads the same captured bytes and skips structural
proofs. It needs no new export or database.

```bash
python3 -m offline run "$corpora/windows" --rule 'Expand whole partition window rule' \
  --rows 2 --solver "$solver" --explicit-rows --solver-ms 45000 --wall-seconds 240 \
  --output "$work/window-rows"
```

In the frozen window corpus the summary gives 23 bounded proofs.
Each case's `receipt.json` records `"explicit_rows": true` and
`"proof_method": "smt"` in the verdict. Add `--emit-smt` to retain
`obligation.smt2` alongside each receipt.

To inspect a moving frame, use Window 09. It computes SUM and MAX over
the preceding, current and following rows within each partition. This
command checks the first pruning step and saves the SMT query.

```bash
python3 -m offline run "$corpora/windows" --case windows.Window-09.sql.r0.e001 \
  --rows 2 --solver "$solver" --explicit-rows --emit-smt --output "$work/moving-sum"
```

The [window results](../BENCHMARK_COVERAGE.md#window-rewrites) separate
logical rewrites from subsequent join planning. To include every event,
run the sweep below with `"$corpora/windows"` as the corpus argument.

The checker first uses integer restrictions already in the SQL.
For example, with primary key `a`, the filter `a >= 0 AND a < 2`
allows at most two contributors to any partition, even if the table
can have 10¹⁸ rows. These facts apply only after the filter.

To check a large table with a small partition, add an explicit key limit.
For example, the following condition allows at most two occurrences of
each `b`, including NULL. Compare with the same command without
`--max-key-rows` to see which proof needs the condition.

```bash
p="$corpora/windows/cases/windows.Window-72.sql.r0.e002"
python3 -m native_adapter verify "$p/before.json" "$p/after.json" \
  --observation "$p/observation.json" --solver "$solver" \
  --rows 1000000000000000000 --max-key-rows /Root/t1:b=2
```

Omit `--max-key-rows` to ask the checker to find a sufficient cap.
For an arithmetic limit during partition expansion, look for
`restricted_proofs.key_rows.replay_bounds` in the `UNKNOWN` report.
For a global partition, look under `restricted_proofs.table_rows`.
Use that array to replace the original row and value restrictions.
The cap applies to the input table before filtering. The original
comparison stays open unless your data satisfies the extra condition.

For the same pair a value bound permits much larger groups. The following
check allows up to 8,589,934,593 rows per key. Every proper partial sum
of `e` then has magnitude at most 2⁵³, so integer AVG can only round the
common total in its last addition. Both restrictions appear in the verdict.

```bash
python3 -m native_adapter verify "$p/before.json" "$p/after.json" \
  --observation "$p/observation.json" --solver "$solver" \
  --rows 1000000000000000000 --integer-range /Root/t1.e=-1048576..1048576 \
  --max-key-rows /Root/t1:b=8589934593
```

For AVG of grouped sums, the number of groups can be much smaller
than the number of rows. Window 03 groups by `(b, c)` before averaging
the sums within each `b`. This example allows `c` to be either 7 or
NULL, so there are at most two sums per partition.

```bash
p="$corpora/windows/cases/windows.Window-03.sql.r0.e002"
python3 -m native_adapter verify "$p/before.json" "$p/after.json" \
  --observation "$p/observation.json" --solver "$solver" \
  --rows 1000000000000000000 --integer-range /Root/t1.c=7..7
```

Changing the range to `7..8` allows three groups because `c` is nullable.
The [window results](../BENCHMARK_COVERAGE.md#window-rewrites) describe
other sufficient bounds for this comparison.

To cross-check the same expansion with symbolic rows, keep the input
restriction and use a small table. This exercises the partition membership,
grouping and join in the original plans.

```bash
python3 -m native_adapter verify "$p/before.json" "$p/after.json" \
  --observation "$p/observation.json" --solver "$solver" \
  --explicit-rows --rows 3 --integer-range /Root/t1.c=7..7
```

Look for `VERIFIED_BOUNDED` and `"proof_method": "smt"`. Removing the range
at three rows gives `UNKNOWN` because regrouping the AVG inputs can affect
rounding. At two rows the explicit check needs no range.

### Recheck all captured events

```bash
python3 -m offline sweep "$corpora"/{subqueries,joins,aggregation,functions} \
  --solver "$solver" --output "$work/two" --workers 8
```

Each worker runs the serial guard below. The default is one worker.
Sweeps of at least eight cases prepare a private Python bytecode cache
once across all workers. The [same import checks](#iterate-without-native-builds)
apply to serial batches.

`sweep.json` records every suite and the combined counts. Per-suite
`report.json` files link to the individual receipts. By default the sweep
checks two rows with a 60-second construction budget, a 45-second solver
budget, a 240-second wall limit and scalar witness search.
Use `--rows 1000000000000000000` and a fresh output directory to try the
large bound. Structural proofs can discharge a large bound without expanding
every row. Explicit row construction has a separate limit.

The default coverage target is 95% proofs for all captured logical events
and for the subset with changed bytes. `UNKNOWN` and `UNSUPPORTED` stay in
both denominators. CBO and physical events after the logical boundary are
reported separately. The command exits 1 on a coverage miss, any capture
gap, a mismatch or an infrastructure error. Check `meets_coverage` separately
from `passed`. The latter requires a complete capture with no such failures.

## Compare optimizer revisions

Run from the verifier directory with `PYTHONPATH=$PWD`, a fresh workspace
in `$work` and an existing Z3 executable in `$solver`. Use a new directory
for every output. Inputs are
`schema.sql` and a flat `queries/` directory of read-only SQL or YQL files.
Supply two native exporters built from the stated commits. In each clean
checkout build once from its repository root with the following command.

```bash
balance ./ya make --build relwithdebinfo -DRBO_LOW_MEMORY_LINK=yes \
  ydb/core/kqp/opt/rbo/verification/prefix_capture/bin
```

Set `base` and `candidate` to the absolute checkout paths. The exporter
must support the same stage and capture protocol in both checkouts. The
first command below is optional and creates the 2,304 generated inputs.

```bash
python3 -m tools.generate_rules "$work/inputs"
exporter=ydb/core/kqp/opt/rbo/verification/prefix_capture/bin/kqp_rbo_prefix_capture
python3 -m tools.compare_revisions --input "$work/inputs" --output "$work/diff" \
  --base-exporter "$base/$exporter" --base-revision "$(git -C "$base" rev-parse HEAD)" \
  --candidate-exporter "$candidate/$exporter" --candidate-revision "$(git -C "$candidate" rev-parse HEAD)" \
  --capture-workers 4 --workers 8 --solver "$solver" --rows 2
```

The exporter prepares each query once per revision for the initial scan.
Default mode is `generic` through `Inline duplicated definitions`. Set
`--mode` and `--stage` explicitly for another logical boundary. Each stage
campaign pins the SQL, schema, binary, revision, attempts and structure
bytes. The revision is supplied by the caller. A changed root, result
mapping, event history or final plan selects the query. A different
Initial or incompatible result mapping leaves a gap in the cross-revision
comparison. The candidate can still be checked against its own Initial.

By default the command then captures adjacent events only for selected
queries on the candidate. A temporary change can leave identical event
names and final bytes. Add **`--all-events`** to detect this. It captures
every prefix on both revisions, validates each chain against its stage
and compares intermediate hashes. This costs a preparation per ordinal
for each active query. Missing prefixes remain visible in the import
reports. The command checks all selected candidate rewrites through the
stage in this mode.

* `stages/import.json` lists selected and unchanged queries, both histories,
  capture gaps and exporter failures. Unchanged queries add no proofs.
* `verified/stages/report.json` separates candidate Initial versus candidate
  stage (`stage`) from base stage versus candidate stage (`revision`).
* `verified/rules/report.json` records adjacent checks by rule and phase.
  Each non-proof links to a receipt. The two-row default uses a 10-second
  solver budget per comparison. The sweep requires every logical check to
  prove, including a nonempty changed subset. Check the stage import for
  missing inputs even if the sweep passes. When no case is selected there
  is no sweep.

### Replay saved revisions or check one query set

Use `--base-archive "$work/diff/base"` and
`--candidate-archive "$work/diff/candidate"` in place of each exporter
and its revision to repeat stage selection and verification offline. For
a full offline trace comparison add `--all-events`,
`--base-events "$work/diff/base-events"` and
`--candidate-events "$work/diff/candidate-events"` from an earlier
full capture. The default stage replay uses no adjacent exports. Recheck
an existing candidate rule corpus with `python3 -m offline sweep`.

Omit the base to check every candidate Initial against the logical stage.
For example, after generating the inputs above, capture once and then
repeat only the second command on verifier changes.

```bash
python3 -m tools.capture_stage --capture "$candidate/$exporter" \
  --source-revision "$(git -C "$candidate" rev-parse HEAD)" --workers 8 \
  --input "$work/inputs" --output "$work/stage"
python3 -m tools.compare_revisions --input "$work/inputs" \
  --candidate-archive "$work/stage" --output "$work/replay" --workers 8 --solver "$solver"
```

## Test the verifier with deliberate mistakes

For named historical regressions, use the [issue and fix crosswalk](../HISTORICAL_MUTATIONS.md).
Check an individual failure or omit `--case` for the whole suite.

```bash
python3 -m offline history --solver "$solver" --output history.json --case missing-hyperedge
```

For generated changes, use the mutation sampler.

```bash
python3 -m offline mutate --solver "$solver" --output mutation-check.json \
  --corpus "$corpora/subqueries" --per-kind 5
```

Omit `--corpus` to check only 26 known broken rewrites and four equivalent
controls. Changes cover comparisons, filter removal, joins, NULL equality,
DISTINCT, grouping and the position of a filter relative to a scalar row
check. The controls have direct Python checks for each concrete mismatch.
The optional captured sample mutates one typed plan node at a time and
preserves the output schema. It samples at most one case per query and
mutation kind. Some edits preserve results under the captured constraints.

The normal verifier and explicit bounded row model share the scalar encoder.
The runner pins the first available witness to a fresh row model for replay.
It binds scalar parameters from the same verdict, including NULLs and
literal strings. Missing, extra or mistyped parameters invalidate replay.
List parameters still require a separate replay model. A
[`function_independent` witness](../native_adapter/README.md#read-a-function-independent-witness)
must rule out agreement again with the same input and fresh function graphs.
For [`scalar_guard_separation`](../TRUSTED_CORE.md#separating-results-with-an-optional-scalar-error),
replay also checks that only one plan can fail its count check and that
skipping the check would still leave different results.
If the solver finds a difference but times out returning the rows, the runner
can use the explicit check's witness. The report records `replay_source`.
A missing witness on both checks or a failed replay leaves the difference
`UNCONFIRMED`. A proof contradicted
by explicit SMT, a missed or unconfirmed witness, or a failed control makes
the command fail. Inconclusive samples are counted separately. Findings here
refer to deliberately changed plans and cannot establish a bug in YDB.

### Replay one input

Use the verdict object containing `witness` and optional `parameters`.
For a multi-bound run, select one verdict from `results`. The command
checks the supplied rows in a fresh explicit comparison of the saved
logical pair. It ignores any verdict, proof or bound in the input file.
The row counts of the supplied tables determine the replay bounds.

```bash
python3 -m offline replay "$corpora/logical" --solver "$solver" \
  --case tpch-q2-s0 --input witness.json
```

With `--edit KIND NODE` the comparison instead uses the optimized
plan and one typed edit of it. Use `--change` with the exact text
from the mutation record if the kind and node are ambiguous. A
confirmed edit demonstrates a test of the verifier. It gives no
evidence of an optimizer bug.

```bash
python3 -m offline replay "$corpora/logical" --solver "$solver" \
  --case clickbench-q29-s0 --edit remove_filter o5 --copies 100001 > replay.json
python3 -m offline replay "$corpora/logical" --solver "$solver" \
  --case clickbench-q29-s0 --edit remove_filter o5 --input replay.json
```

`--copies N` searches for a difference in **presence** after a keyed
`COUNT` without allocating `N` rows. The [compact check](../TRUSTED_CORE.md#repeating-one-input-row-for-a-count-threshold)
requires one table and a repeatable, total row pipeline. To expand
`repeated_witness`, copy `row` exactly `copies` times, setting
`sequence_column` to the zero-based row index when it is present.
The ClickBench example varies `WatchID` and keeps `Referer` empty.
The original returns no group. Removing the predicate returns one.

Either form accepts its saved successful JSON report with `--input`.
The case digest and selected edit must match. Exit code 0 confirms
a difference, 1 leaves it unconfirmed and 2 reports an invalid or
unsupported request. This command never certifies equivalence.

### Audit a corpus of logical results

The wider modes keep every selected result slot, including identical
captures from different queries. Supply `--case ID` one or more times to
repeat individual checks. Each command compares a captured optimized
plan with one edit of that plan under the original result observation.
An existing difference from the initial plan cannot count as a detection.

```bash
python3 -m offline mutate --solver "$solver" --corpus "$corpora/logical" \
  --per-case --rows 2 --workers 2 --output edits.json
python3 -m offline mutate --solver "$solver" --corpus "$corpora/logical" \
  --all-edits allow_null null_equality --rows 2 --workers 2 --progress --output null-keys.json
python3 -m offline mutate --solver "$solver" --corpus "$corpora/logical" \
  --audit-proofs-at 1000000000000000000 --rows 2 --workers 2 --progress --output proofs.json
```

* `--progress` writes one JSON line to stderr as each audit case
  finishes. The report keeps corpus order. Only the final report
  includes the completed integrity checks and witness replays.
* `--per-case` chooses one type-preserving edit before seeing a verdict.
  It prefers filter removal, a dropped join key, removing DISTINCT,
  reversing a sort key, switching an extremum and then rejecting a scan.
  Other applicable edits follow in plan order. After checking for a
  structural proof at the requested bound, it may try one row per table
  and a smaller input selected from repeated reads, union branches or
  a `COUNT` threshold of up to 16. Only a difference ends the
  search early. Each verdict records the actual bound, including any
  table caps. `EQUIVALENT` requires agreement at the requested bound.
* `--all-edits` runs that same check at **every** eligible site. Supply
  a space-separated list of categories to narrow the run. For example,
  `allow_null` enables NULL matches on an ordinary join key and
  `null_equality` turns them off. Other categories are `drop_key`,
  `drop_mark`, `residual`, `join_kind`, `remove_filter`, `comparison`,
  `empty_scan`, `error_timing`, `order`, `group_key`, `distinct`,
  `dedup` and `extremum`. Each comparison changes only one site.
  A scan with no join belongs in `without_candidate` on a join-only run.
  A requested category with no eligible site anywhere appears in
  `missing_kinds` and fails the audit.
* `--audit-proofs-at N` tries every supported single edit, including
  individual join keys and NULL policies. It rechecks each successful
  structural proof at `N` with explicit rows at `--rows`. A smaller
  counterexample contradicts the proof. `AGREES_AT_BOUND` means both
  checks succeeded. The explicit test alone establishes nothing at a
  larger bound. See `captured.skipped` for invalid edits, changes to
  output types and cases without a structural proof.

For binary64, a structural proof may match executions while the
explicit test requires agreement across every pair of independent
schedules. On an inconclusive cross-check, `abstract_outcome_check`
compares the sets of modeled results at `--rows`. It checks all domain
exclusions and requires both plans to admit an execution. For instance,
two sorts can allow the same ties but return different row orders in
independent runs. `ABSTRACT_OUTCOMES_EQUAL` explains this kind of gap.
The model may admit additional floating-point schedules, so equality
of these sets alone cannot prove the two real programs equivalent.
The diagnostic leaves the verdicts, counts and exit status unchanged.

An inconclusive NULL policy edit can also get a `join_key_check`.
An `arbitrary_key_pair` compares the two match conditions on one
unconstrained row per input using the actual key types. If those can
differ, `join_inputs` compares an inner join on the edited key alone,
retaining the captured input subtrees at `--rows`. A local difference
can be hidden downstream. A local agreement leaves the full explicit
verdict, `INCONCLUSIVE` count and audit exit status unchanged.

An inconclusive cross-check, an empty set of checks or a missing seed
fails the audit. The `--per-case` and `--audit-proofs-at` modes also
require an eligible edit on every selected result. Check
`captured.results` for the edited node, operation, input digests and
verdict pair. The two paths share scalar semantics. The audit can expose
regressions in proof shortcuts. A passing run cannot certify every
expression against the database.

### Replay typed join mutations

The [join matrix](../tools/join_matrix.py) uses 35 ordered type pairs,
ordinary and NULL-safe equality, and six shapes. It captures INNER,
LEFT, RIGHT and FULL JOIN, EXISTS and NOT EXISTS. These are nullable
keys separate from the primary key. Use a fresh directory outside the
source tree. Only the second command runs the existing YDB exporter.
Set `revision` to the full commit ID of the optimizer in that binary.

```bash
python3 -m tools.join_matrix generate "$work/inputs"
python3 -m tools.capture_stage --capture "$capture" --source-revision "$revision" \
  --input "$work/inputs" --output "$work/stage" --mode generic
python3 -m tools.join_matrix check "$work/stage" --solver "$solver" \
  --output "$work/join-report.json" --workers 3
```

The last command checks the SQL, schema, stage, attempt and plan
identities. It compares each Initial to the last logical plan. It then
uses the unchanged **optimized** plan as the control for two separate
comparisons. One substitutes the optimized plan for the companion query
with opposite NULL semantics. The other rejects matching pairs in the
typed IR. This isolates both changes from any existing optimizer error.

Each comparison runs at 10¹⁸ rows and again with two explicit slots per
table. Both use the same scalar interpreter. Every detected difference
must also reproduce on a fresh two-row problem with the large-bound
witness fixed. The summary lists the original query differences
separately. Exit 0 means every original proved and every fault was
detected. Exit 1 means original differences were found. Exit 2 flags
an incomplete check, a missed fault or an invalid input.

## Import once

Choose a persistent corpus directory. An import copies the exact snapshot
bytes, attachments and explicit provenance into it. Unsupported snapshot
operators are preserved without invoking the current semantic parser, allowing
new Python support to consume the same export later. Each artifact and case
manifest is hashed. Reusing a case ID or overwriting a run is rejected.

Write `provenance.json` with the origin of the actual files, for example:

```json
{
  "export_kind": "unknown",
  "description": "Saved pair; original native source/binary identity unavailable"
}
```

Use `export_kind: "synthetic"` for hand-written or mutated fixtures. A `native`
origin requires a full 40-character `source_revision` and a 64-character
`capture_binary_sha256`. Record query settings, schema identity and any adapter
source/receipt hashes alongside them. These are caller-supplied provenance,
not attestations generated by this package. The current Git HEAD is never
substituted for a missing capture revision.

```bash
python3 -m offline import --corpus /persistent/rbo-corpus --id tpch-q3 \
  --before /captures/q3.initial.json --after /captures/q3.final.json \
  --provenance provenance.json \
  --attachment query=/captures/q3.yql --attachment schema=/captures/schema.yql

python3 -m offline check /persistent/rbo-corpus
```

The default `--scope endpoint` compares logical Initial with pre-physical Final.
Use `--scope prefix` for Initial versus a transformation prefix. Comparing two
transformation boundaries requires `--scope pair --observation initial.json`;
that original snapshot anchors bag/sequence observability. A diagnostic pair is
not relabeled as a whole-query optimizer proof.

Use `--scope native-pair` for two typed native archives and pass the initial
archive as `--observation`. Add repeatable `--via PLAN` arguments at import
to save intermediate logical archives in order. The runner invokes the Python
native adapter and verifies the archive digests in each bounded verdict,
including the full sequence of links in a composed proof. With `--explicit-rows` or `--emit-smt`
it requests the direct obligation for the pair. For a benchmark directory
captured with `--rbo-stop-after-stage`, import all its roots together:

```bash
python3 -m offline import-stage --corpus /persistent/rbo-corpus \
  --captures /captures/tpch --queries ydb/core/kqp/ut/rbo/data/yql-tpch \
  --suite TPCH --stage 'Pruning I' --provenance provenance.json
```

For TPCH and TPCDS, the importer expects numbered queries 1–22 and 1–99 respectively and skips ancillary files such as `include.yql`. Other suite names use the SQL and YQL files present in the query directory. The command records
each root with its capture attempt, reports missing queries and exits nonzero
for incomplete coverage. Repeating the import checks existing case identities
and picks up newly captured queries. Each replay verdict covers one root at
the requested stage.

For multiple buffered results, pass `--scope bundle --bundle bundle.json`
instead of `--before/--after`. The import preserves the original manifest,
copies each referenced snapshot and writes a portable manifest retaining client
slot order. Only a joint bundle proof counts; it does not sum independent
per-result successes. Bundle source paths must be relative, confined to their
directory, nonsymlink files. Imported artifact paths are also confined.

Inputs are limited to 64 MiB per file; the corpus manifest is limited to 16 MiB.
Malformed JSON, duplicate keys, missing files, path escapes and changed hashes
are rejected. `check` establishes byte integrity, not semantic support or proof.

## Iterate without native builds

```bash
python3 -m offline run /persistent/rbo-corpus \
  --output /persistent/rbo-runs/baseline --solver /existing/path/z3 \
  --case tpch-q3

# Edit Python encodings or admission, then run against exactly the same exports.
python3 -m offline run /persistent/rbo-corpus \
  --output /persistent/rbo-runs/candidate --solver /existing/path/z3 \
  --case tpch-q3

python3 -m offline compare \
  /persistent/rbo-runs/baseline /persistent/rbo-runs/candidate
```

Omit `--case` to run all cases, or repeat it for a selected set. To compare two
checkouts, use `--verifier-root /checkout/ydb/core/kqp/opt/rbo/verification`.
Add `--search-scalar-witness` for one additional counterexample probe on
inconclusive native pairs. The run records this setting in its comparison
identity and validates each recovered witness against its search caps.
An unresolved scalar comparison can also include a
[`scalar_timing_example`](../native_adapter/README.md#checking-when-a-logical-rewrite-demands-a-scalar).
These conditional examples do not count as ordinary counterexamples.
Use `--explicit-rows` for direct pairs, endpoints or bundles. This mode
excludes prefix checks and `--search-scalar-witness`. The runner checks
the mode on every child verdict and accepts a proof only with method
`smt`. Use the same mode for every shard of a report and on both sides
of `offline compare`.
The child runs the appropriate native or semantic verifier directly from that source root. The
identity hashes all Python source in `rbo_verifier`, `native_adapter` and this
offline package, including dirty edits, and records the Python and solver
identities. Native-to-semantic conversions should also retain their conversion
receipt in the imported provenance or attachments: replay cannot reconstruct
information missing from the export.

The runner is Linux-only and strictly serial. Default per-case limits are:

- one CPU, one verifier process and its solver descendants;
- 1 GiB per-process data allocation, 2 GiB address space;
- 2 GiB aggregate process-tree RSS cutoff, sampled every 50 ms;
- 16 GiB host available-memory reserve;
- 120 seconds construction, 10 seconds solver, 150 seconds total wall time;
- 64 MiB per output file and 1 MiB for the JSON verdict protocol.

Inherited tighter process limits are retained and recorded. The runner also
samples the verifier's Linux `VmData` every 50 ms. It stops with `UNKNOWN`
and reason `verifier_data_limit` when the remaining data allowance reaches
the smaller of 4 MiB and 1% of the effective limit. This leaves room for
Python to handle allocation failures. A single allocation can still exceed
the limit between samples. If the verifier catches a `MemoryError` during
construction or solving, it returns `UNKNOWN` with `phase` set to `memory`.
Unrecognized crashes remain infrastructure errors.

No memory setting may exceed 4 GiB. `--emit-smt` optionally retains the canonical formula;
it costs construction time and disk and is off by default. Use `--help` for
individual limits. Raising row bounds is an explicit experiment, not the normal
loop. Interruptions kill the owned process tree and leave no completion marker.

Each case retains stdout, stderr, command and `receipt.json`, including input
hashes, scope, source/solver identity, bounds, requested/effective limits, verdict,
elapsed time and sampled peak tree RSS. Snapshots, source files and solver are
rechecked around execution. A mutation invalidates the result. Unexpected exits
or protocol mismatches become `INFRA_ERROR`; guard cutoffs become `UNKNOWN`.
`UNSUPPORTED`, `UNKNOWN`, errors and candidates never count as proofs.

`summary.json` is written only after every selected case has a receipt. Compare
requires complete runs with identical case identities, bounds, requested
resource budgets, formula-emission setting, solver and Python identity. Source
code may differ, which is the purpose of the comparison. It reports changed
verdicts and timings and separately identifies host/effective-limit differences;
single measurements do not establish a stable speedup. Native runtime replay
and fresh-main attribution remain separate validation steps.

Each case starts a fresh interpreter with `-B` and an isolated bytecode
directory. A serial `run` of eight or more selected cases from this
checkout prepares one [checked-hash cache](cached_native.py). A sweep
shares that cache across its shards. Every import checks the source
hash, so even an edit that preserves file size and modification time
invalidates the compiled module. Children cannot update the cache.
Smaller runs and other source trees use empty per-case directories.

The cache holds compiled Python modules only. Each case retains its own
resource limits, solver invocation when needed, input checks and verdict.
The runner rechecks the input hashes, manifest, solver and verifier sources
before and after each process. It removes the cache when the batch ends.
Commands saved in `command.json` still work from source after cleanup.

For a small repeatable timing check, use a fresh output directory for
each run on the [set operations corpus](#check-set-operations).

```bash
time python3 -m offline run "$corpora/sets" --rule 'Fold constant expressions' \
  --rows 2 --solver "$solver" --output "$work/sets-fold"
```

## Fast tests

The workflow tests exercise import integrity, joint-result packaging, strict
subprocess verdicts, source changes and comparison contracts. They use tiny,
explicitly synthetic verifier processes and need no solver or native binary:

```bash
python3 -m unittest discover \
  -s ydb/core/kqp/opt/rbo/verification/offline/tests -v 2>&1 | tail -n 60
```

The existing semantic unit tests remain the place to test actual operator
behavior. A saved JSON pair is reusable only for information it contains; new
native operator fields still require a capture/export change and later native
validation.
