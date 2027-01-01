# Which historical optimizer faults can this verifier find?

The [optimizer team audit](OPTIMIZER_AUDIT.md) checks unedited captures,
including faults already present at Initial and failures during execution.

Of [29 named report items](#public-issue-sample), 15 have a matching
semantic counterexample and one has a schema difference. There are three
separate ways to check the evidence.

* [Typed plan mutations](#run-it) isolate a particular error offline.
* [Native archive mutations](#inject-before-native-lowering) also exercise
  the interpreter on real optimizer output.
* [Database runs](runtime_ut/README.md#historical-optimizer-queries) execute
  the unchanged SQL with each optimizer. These can expose execution failures
  for which the verifier lacks a complete model.

On the main fixture, 46 of 46 injected archive changes produced replayed
differences. The 46 unchanged controls passed. Separately, seven of the
37 unmodified database inputs differed from the SQL expectation in New RBO.
Five had semantic counterexamples, one had a schema mismatch and one
exposed an evaluation timing gap. These experiments overlap the report sample.

The unit of testing is a **change to a pair of typed plans**. A case starts
with a reference plan and changes a specific join, predicate, evaluation site,
grouping, ordering or stage connection. It runs offline. No production C++
source is reverted. A detection shows what would happen if the bad plan reached
this comparison boundary. It does not imply that the current optimizer still
emits that plan.

## Run it

From the verification directory, choose a new report path and use Z3.

```bash
python3 -m offline history --solver "$RBO_Z3" --output /tmp/history.json
python3 -m offline history --solver "$RBO_Z3" --output /tmp/one.json --case missing-hyperedge
```

The [runner](offline/history/runner.py) also supports repeated `--case` and a
per-operation `--timeout-ms`. A zero exit means all expectations matched,
including the explicitly listed gaps. The report retains the solver and
verifier digests, controls, both statuses, the discovered input and
[hand-written inputs](offline/history/inputs.py). Tests also check the
applicable [conditional entry points](offline/tests/test_history.py).

## Typed plan results

On 2027-01-01 with Z3 4.16.0, one or two rows per table and up to two
tasks, 56 cases had these outcomes. All 56 controls passed in both modes.
Eighteen use a corrected plan, the other 38 compare the original to itself.

| Outcome | Cases | Evidence |
| --- | ---: | --- |
| `DETECTED` | 44 | Normal and explicit evaluation both found a difference. A fresh explicit model confirmed the normal witness. Another confirmed a separately chosen input. |
| `SCHEMA_MISMATCH` | 2 | The public result type changed. |
| `REJECTED` | 5 | A missing field, unresolved binding or duplicate name failed the expected admission check. |
| `TIMING_HAZARD` | 2 | Both modes report the same Unwrap exclusion. A fixed input distinguishes early evaluation from checking returned rows. |
| `EQUIVALENT` | 3 | Surplus work or changed estimates preserve the modeled outcomes. |

A timeout, missing decoded witness, unconfirmed difference, disagreement
or unexpected rejection fails the run. The two evaluation modes share IR
validation and scalar encoding. Explicit rows bypass structural proofs.
The [HashV2 split cases](offline/history/outcome.py) require
`dq_hash_v2_two_tasks` on both counterexamples, on the fresh replay of
the first witness and on the independently chosen input. This covers
seven typed changes and five edits of native archives. The
[Decimal routing test](routing_ut/decimal_shuffle_ut.cpp) checks that
the coefficients of `1` and `1.0` reach different tasks. For FULL JOIN,
integer keys `1` and `3` split, while `1` and `2` reach the same task.
The `storage-shuffle` case requires `column_shard_two_tasks` on all four
checks. With two reader tasks, Int32 keys `2` and `4` occupy separate
MODULO_N shards. ColumnShardHashV1 sends their partners to the same task,
so only one can match. The control explicitly shuffles both sides.
Cases that rely on the placement of a source scan or a private shard
mapping can still report [`symbolic_tasks`](TRUSTED_CORE.md#comparing-shuffle-keys).

Two [optimizer team cases](OPTIMIZER_AUDIT.md) also have typed controls.

* `narrow-null-key` (#65348) narrows a nullable Int64 before NULL-safe
  matching. At `x = NULL` and `y = -2147483649` the new NULL creates a
  match. The control widens the Int32 key to Int64.
* `distinct-hidden-key` (#63065) adds a hidden group key to DISTINCT on
  a struct and a computed value. The control reorders the visible keys.

## Inject before native lowering

The [36 SQL queries](tools/fixtures/optimizer-history.sql) include alternatives
for sharding, key conversion and large limits. Use an existing capture binary
to prepare them once. Run these commands from the verification directory.
The capture process writes temporary files, so run it in the new directory.

```bash
work=$(mktemp -d)
capture="$PWD/prefix_capture/bin/kqp_rbo_prefix_capture"
python3 tools/regression_inputs.py "$work" --suite optimizer-history
capture_history_stage() (
  cd "$work" || exit 1
  output=$1
  shift
  "$capture" --schema "$work/schema.sql" --query-dir "$work/queries" \
    --query-mode generic --native-structure \
    --rbo-transformation-prefix-output "$work/$output" "$@"
)
capture_history_stage logical --rbo-stop-after-stage 'Inline duplicated definitions'
capture_history_stage cbo --rbo-stop-after-stage 'Invoke CBO'
capture_history_stage final --rbo-final
```

The next two commands use only the saved inputs and Z3.

```bash
python3 -m offline history --native-captures "$work" --solver "$RBO_Z3" \
  --output "$work/native-results.json"
python3 -m offline history --native-captures "$work" --solver "$RBO_Z3" \
  --case drop-yz --output "$work/one.json"
```

The [runner](offline/history/native.py) checks the selected stage, root,
result slot and file identities. Initial must be identical across the
compared stages. Each [edit](offline/history/native_edits.py) runs on a
copy of the candidate. Both native lowering modes must agree on every
admitted plan. Each injected case compares Initial with the unchanged
candidate first. Both evaluation modes must prove that control. A detection
then needs the same two independent input checks as the typed cases.

On the main `32979253d20` fixture, all **46 edits and 46 controls** passed.
This tests 23 scenarios at up to three stages. Repeated stage checks of
one fault do not count as additional bugs.

| Injected change | Logical | CBO | Final |
| --- | ---: | ---: | ---: |
| Compute a left-side expression after FULL JOIN padding | | 1 | |
| Lose a residual equality above a reordered LEFT | | 1 | |
| Omit either of two equalities above LEFT | 2 | 2 | 2 |
| Turn a NULL-preserving LEFT into INNER | 1 | 1 | 1 |
| Cross two key pairs | 1 | 1 | 1 |
| Use the same Top direction in both arms | 1 | 1 | |
| Drop a DISTINCT grouping | 1 | 1 | |
| Swap semi and anti join | 1 | 1 | 1 |
| Lose a range predicate on LEFT or semi join | 2 | 2 | 2 |
| Negate a range predicate inside anti join | 1 | 1 | 1 |
| Omit the equality on a grouped input | 1 | 1 | 1 |
| Infer exact integer equality through Double | 1 | 1 | 1 |
| Add an exact key across implicit Double comparisons | | 1 | 1 |
| Return just the left copy of a merged FULL JOIN key | 1 | | |
| Remove regrouping after FULL JOIN | | | 1 |
| Reverse the keys of one exchange | | | 1 |
| Lose the probe's storage hash through one or two StreamLookups | | | 2 |
| Shuffle before converting an implicit or explicit integer key | | | 2 |
| Shuffle before aligning Decimal scales | | | 1 |
| Total | 13 | 15 | 18 |

The [experiment definitions](offline/history/native_cases.py) give the row
bounds and restrict the cast tests to finite values. The late-cast mutations
move a projection to the receiving side. They keep the SQL equality and
change which representation determines task placement. The verifier
models possible routing. It does not execute this fabricated plan in YDB.

In `lookup-hash` the scan feeds a row-table lookup. Its output stays on
the probe task. The next join receives a Map from that lookup and a
ColumnShardHashV1 exchange from the other input. The edit changes only
the hash algorithm to HashV2 in both descriptions of that exchange.
`lookup-chain` repeats the test through two lookups. The second probe
combines two equalities using a [conditional key](native_adapter/lookup.py).
The [engine replay](runtime_ut/README.md#historical-optimizer-queries)
checks actual routing on the same SQL.

There are **fourteen more comparisons with no edits**. Five found semantic
differences on the original endpoints (scalar demand, ROLLUP, Decimal NaN,
empty correlated SUM and storage shuffle). One found changed right-key nullability.
Seven proved equivalent at two rows. These cover three wide limits, two
safe distributions, the optional scalar COUNT and filtering NULL before Top.

The `storage-shuffle` capture records the keys and count of active MODULO_N
shards. Both solvers discovered the split on keys 2 and 4 and confirmed
the database example with right-hand rows `(1,2)` and `(2,4)`. An older
capture lacks the layout and records a specific co-partitioning error.
Only that refusal with missing evidence remains `OUTSIDE`.

The remaining case, `unwrap-top`, reaches both solvers. Both prove
equivalence inside the modeled domain and report `UNKNOWN` because a
required UNWRAP may see NULL. The suite records `DOMAIN_EXCLUSION` only
for this diagnostic. The unrestricted query can fail while processing
a discarded row.

Every confirmed difference also tests the structural prover at three
and 10¹⁸ rows per table. Both domains contain the counterexample. An
equivalence proof at either bound would contradict it. All 95 pairs
(44 typed and 51 native) declined a direct proof at both bounds. The
35 staged pairs also declined the separate bundle proof at both bounds.
The report keeps these checks in `structural_checks` and fails the run
on a contradiction or an incomplete check. No large table is instantiated.

### Seven historical optimizer fixes

The verifier detects a representative failure for **six of seven** selected
fixes by alexpaniman. These are targeted regressions. The starting points are
fresh captures of the fixed optimizer. A small archive edit recreates the
effect of a bad rewrite. The verifier sees no PR numbers or expected answers.
This measures whether the failure is visible at a captured boundary. It
does not estimate the probability of discovering an arbitrary optimizer bug.

| Fix | Native case | Observable effect of the injection |
| --- | --- | --- |
| [#55420](https://github.com/ydb-platform/ydb/pull/55420) | `pull-up-map` | On a right-only row, computing after NULL extension returns 7 in place of NULL. This exercises the outer-join guard in the fix. |
| [#59855](https://github.com/ydb-platform/ydb/pull/59855) | `lost-residual` | Removing the Filter on `b.c = c.b` after join reordering admits a row. |
| [#62928](https://github.com/ydb-platform/ydb/pull/62928) | `implicit-closure` | Inferring exact integer equality through Double loses a matching pair at CBO and Final. |
| [#63241](https://github.com/ydb-platform/ydb/pull/63241) | `late-key-cast` | Shuffling the Int64 before converting it to Decimal can separate equal keys. |
| [#63577](https://github.com/ydb-platform/ydb/pull/63577) | `lookup-hash` | Changing the opposite exchange after a lookup can separate equal keys. |
| [#63583](https://github.com/ydb-platform/ydb/pull/63583) | `full-null-group` | Skipping the exchange after FULL can produce two counts for the same NULL group. |
| [#58206](https://github.com/ydb-platform/ydb/pull/58206) | Outside capture | The FULL JOIN filter can survive Final and be dropped while generating the physical program. Deleting it from Final by hand would test a different failure. |

Use the captures above to reproduce the six checks offline. The seven
comparisons include both CBO and Final for `implicit-closure`.

```bash
python3 -m offline history --native-captures "$work" --solver "$RBO_Z3" \
  --case pull-up-map --case lost-residual --case implicit-closure \
  --case late-key-cast --case lookup-hash --case full-null-group \
  --output "$work/six.json"
```

### Reading the CBO experiments

* In `grouped-equality`, the result depends on `MIN(b.c) = c.id`.
  The saved logical plan carries it in a join key. CBO joins A and C
  first, then restores this test in a Filter above LEFT. The Final plan
  carries it in a key again. A test that examines only join keys would
  miss the intermediate guard. Deleting the guard admits a row where
  the grouped value is 9 and the requested id is 5. This is a related
  test for [#64256](https://github.com/ydb-platform/ydb/pull/64256).
  The SQL translator rejects `JOIN ANY` in forced YqlSelect. MIN supplies
  one representative and the witness has a single row in that group.
  The test makes no claim about selecting among multiple ANY candidates.
* In `lossy-closure`, both `a.k` and `c.id` compare equal to
  `CAST(b.k AS Double)`. The edit substitutes `c.id = a.k` for the
  second comparison. The input bound is one row per table.
* In `implicit-closure` the query compares two Int64 columns to the
  same stored Double. CBO joins A and C on id first. The edit adds
  `a.k = c.k` there and retains **both** comparisons to `b.k`.
  The input bound is two rows per table. Both closure experiments use
  the full Int64 range. Witness search tries the adjacent integers at
  ±2⁵³ that round to the same binary64 value. This suggestion never
  limits a proof. [Ground replay](TRUSTED_CORE.md#checking-a-witness-with-abstract-functions)
  checks the conversions on the chosen input.
* `anti-negated-filter` tests the sign error from [#38462](https://github.com/ydb-platform/ydb/pull/38462).
  With the same equal keys and a false range test, `left-residual`
  and `semi-residual` check two other ways of mishandling a join filter.
  `full-using-coalesce` uses an explicit COALESCE to exercise the effect
  of [#62267](https://github.com/ydb-platform/ydb/pull/62267). Its injection
  is logical only. YqlSelect rejects USING with star projection.
  These experiments overlap the [fix history](#more-faults-from-fix-history).

## Cross-check the witnesses with SQL

The normal and explicit modes share their scalar encoding. An optional
[SQLite check](runtime_ut/check_history_sql.py) runs each original query
and a hand-written faulty variant on three databases from the full native
report. It reads both solver witnesses and the independently chosen input.
For that last input the original SQL must also return the expected rows
from the [YDB check](runtime_ut/replay_history.py).

```bash
PYTHONPATH=. python3 runtime_ut/check_history_sql.py "$work/native-results.json"
```

Add `--details` for the two result sets on each input. With SQLite 3.51.2,
all **117 comparisons** differed as bags (39 edits across 16 faults, three
inputs per edit). The script removes YDB pragmas and makes both integer
promotions to Double explicit in the two closure cases. This checks
that the inputs distinguish the intended SQL semantics. It cannot validate
the translation of an edited plan into verifier IR. The seven changes to
distributed routing are excluded.

## Applying generic changes to benchmark plans

For comparison, the general mutation command samples distinct queries
per change kind from an imported native pair corpus. It edits **lowered**
plans and keeps the original query observation. For the 897 adjacent
comparisons on the same main revision, I used the following settings.

```bash
python3 -m offline mutate --solver "$RBO_Z3" --corpus "$stages" \
  --rows 2 --per-kind 9 --timeout-ms 30000 --output /tmp/sampled.json
```

| Change | Found and replayed | Equivalent at two rows | Inconclusive |
| --- | ---: | ---: | ---: |
| Remove a filter | 8 | 0 | 1 |
| Change a comparison | 4 | 4 | 1 |
| Remove DISTINCT | 9 | 0 | 0 |
| Drop a group key | 2 | 7 | 0 |
| Change the join kind | 5 | 1 | 3 |
| Replace NULL-safe equality with ordinary equality | 3 | 5 | 1 |
| Total | 31 | 17 | 6 |

A generic edit can be unobservable. Both modes must prove equivalence
to count it in the middle column. A detection in this command requires
a normal counterexample and fresh explicit replay. The full explicit
search may still time out. The six remaining edits involve abstract text
functions (ClickBench Q21 and TPC-DS Q24), solver budgets (TPC-DS Q11 and
Q14), integral AVG rounding (Q17) and scalar cardinality (Q6).

## Public issue sample

I screened 201 distinct public issue records from searches in
[ydb-platform/ydb](https://github.com/ydb-platform/ydb/issues). The searches
covered issues by `alexpaniman`, RBO in titles, New RBO, NewRBO, new
optimizer and CBO in titles or bodies, and join titles mentioning wrong
results. I also reviewed linked compatibility reports, fixes and local
history. A search hit can be a feature, a muted test, an estimate, a crash,
an old optimizer issue or a duplicate. There is no complete registry of
optimizer bugs. The sample below is deliberately named and finite.

For [#62957](https://github.com/ydb-platform/ydb/issues/62957) each of its
15 sections counts once. Q6, Q14 and Q54 share one section. The remaining
rows count one report each. The 29 units include seven other `alexpaniman`
issues and seven other reporters' issues chosen for concrete result or
plan symptoms. This preserves preparation failures and legacy-only examples
in the multi-bug report. The issue author is the **reporter**. Commit
authors and people who introduced a line are not used to infer discovery.

| Reporter | Units | Replayed change matching the reported semantics | Original captures only | Related mutation only | Schema difference | Invalid-plan example | Timing hazard | Outside or no plan |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| alexpaniman | 22 | 11 | 1 | 0 | 1 | 3 | 1 | 5 |
| Other reporters | 7 | 3 | 0 | 3 | 0 | 1 | 0 | 0 |
| Total | 29 | 14 | 1 | 3 | 1 | 4 | 1 | 5 |

**Fifteen units have a matching semantic counterexample** including the
original TPC-DS captures. A sixteenth is an output schema defect. The three
related examples reproduce possible effects of an implementation error but
do not establish its cause. Rejection of a hand-built invalid plan cannot
detect an optimizer that aborts before exporting anything.

### alexpaniman

The section numbers below follow [#62957](https://github.com/ydb-platform/ydb/issues/62957)
in order. All reductions use the model of the relevant operation. For
example, `rollup-grand-total` isolates just the changed total arm. Other
ROLLUP arms are identical. The archived full queries were also checked.

| Report | Test | Result |
| --- | --- | --- |
| 1. TPC-DS with empty sales | Q6, Q14, Q54 saved endpoints | All three original inputs replayed. Final raises scalar cardinality. |
| 2. Scalar over an empty consumer | `empty-consumer` | Two distinct inner rows. The new eager check raises even with no outer rows. |
| 3. ROLLUP | `rollup-grand-total` | Two keys share one distinct value. Counting pairs gives two. |
| 4. FULL JOIN | `full-null-group` | Two right-only rows can produce two NULL groups. |
| 5. Mixed Decimal scales | `different-scales` | A finite `1` and `1.0` comparison can lose a match. |
| 6. Eager Unwrap under Top | `discarded-unwrap` | Timing hazard. Only the changed plan sees the discarded NULL under eager evaluation. |
| 7. LEFT output type | `required-right-output` | Schema mismatch. A nullable output becomes required. |
| 8. HAVING TRUE | No after plan | Preparation failure. |
| 9. Null-safe LEFT | No after plan | Preparation failure. |
| 10. LIMIT 0 | No encoded fault | Wide-flow runtime failure, even on empty input. |
| 11. Decimal NaN | `nan-packed` | Stored key equality incorrectly admits NaN against NaN. |
| 12. Empty correlated SUM | `empty-sum` | An unmatched group returns NULL instead of the COALESCE default. |
| 13. LIMIT 4294967297 | `column-limit-width` | Inject the old 32-bit truncation. [#63627](https://github.com/ydb-platform/ydb/pull/63627) fixed the reader. |
| 14. Signed zero | Legacy-only symptom | The report says New RBO returned the expected single group. |
| 15. Nonzero deviation | Numeric quality | Comparing two plans cannot establish a mathematical reference answer they both miss. |
| [#60166](https://github.com/ydb-platform/ydb/issues/60166) | `missing-hyperedge` | A CBO reorder omits an equality above LEFT. The repaired residual passes. |
| [#60176](https://github.com/ydb-platform/ydb/issues/60176) | `null-safe-outer-reorder` | Null extension can match a NULL. Uses the regression shape from [#59855](https://github.com/ydb-platform/ydb/pull/59855). |
| [#63075](https://github.com/ydb-platform/ydb/issues/63075) | `late-key-cast` | Int64 and Decimal are shuffled before conversion. Conversion on the sender passes. |
| [#64058](https://github.com/ydb-platform/ydb/issues/64058) | `storage-shuffle` | With two MODULO_N shards, the range hash loses a match. The same keys reproduced the loss on YDB. |
| [#26611](https://github.com/ydb-platform/ydb/issues/26611) | `missing-join-key` | An unresolved key is rejected. A separate well-typed `wrong-key-pair` produces a difference, but the original failure was key arity. Counted once as invalid. |
| [#45700](https://github.com/ydb-platform/ydb/issues/45700) | `stale-correlated-name` | Reject a stale outer variable after renaming. |
| [#46623](https://github.com/ydb-platform/ydb/issues/46623) | `dead-shuffle-key` | Reject a column pruned while still referenced by an edge. |

### Other reporters

| Report | Reporter | Test and limit |
| --- | --- | --- |
| [#58678](https://github.com/ydb-platform/ydb/issues/58678) | pavelvelikhov | `opposite-top` reproduces the duplicate extrema using two descending branches. |
| [#63176](https://github.com/ydb-platform/ydb/issues/63176) | denis0x0D | `distinct-group-expression` drops DISTINCT on `b + SUM(c)` after EXISTS. Two groups evaluate to 1. |
| [#7072](https://github.com/ydb-platform/ydb/issues/7072) | aakulaga-ydb | `lost-any` drops key deduplication. With only a key observed this is the ANY multiplicity change. |
| [#29638](https://github.com/ydb-platform/ydb/issues/29638) | pavelvelikhov | `outer-on-to-where` is a related predicate placement error. The issue covers several problems. |
| [#55758](https://github.com/ydb-platform/ydb/issues/55758) | lll-phill-lll | `lost-equal-nulls` reproduces the missing equality flag. It cannot test block tuple flattening. |
| [#54814](https://github.com/ydb-platform/ydb/issues/54814) | yizenov | `sort-ordinal` changes field order. The original bundle has several query differences and ordering ties. |
| [#31462](https://github.com/ydb-platform/ydb/issues/31462) | pavelvelikhov | `pruned-correlation` rejects a missing predicate field. |

Important omissions include [.sys results #53620](https://github.com/ydb-platform/ydb/issues/53620),
[GraceJoin #6990](https://github.com/ydb-platform/ydb/issues/6990),
[spilling #58095](https://github.com/ydb-platform/ydb/issues/58095),
[PG plan failure #6371](https://github.com/ydb-platform/ydb/issues/6371),
[annotation #6019](https://github.com/ydb-platform/ydb/issues/6019),
[annotation #6986](https://github.com/ydb-platform/ydb/issues/6986),
[wide channels #35021](https://github.com/ydb-platform/ydb/issues/35021) and
[fallback #53617](https://github.com/ydb-platform/ydb/issues/53617).
These lack a reproducible semantic plan pair here. Plan equality also cannot
measure cost or liveness. The negative controls
[duplicate-filter #45932](https://github.com/ydb-platform/ydb/issues/45932) and
[fused-estimate #55470](https://github.com/ydb-platform/ydb/issues/55470)
both preserve the modeled answer.

## More faults from fix history

Ten changes below replayed with distinct results. An eleventh changed the
result type. This is a separate list of changes from
pull requests. It overlaps the issue sample and does not establish who
discovered a bug. The reductions exercise the visible effect of the fix.
In particular, `wrong-inherited-key` models a downstream bad exchange and
`keyless-left` substitutes a cross join for a left join. They do not execute
the original property propagation or compilation failure.

| Code | Source | Lost guarantee |
| --- | --- | --- |
| `anti-associativity` | [#9974](https://github.com/ydb-platform/ydb/pull/9974) | LEFT and anti join cannot always associate. |
| `map-join-inheritance` | [#16662](https://github.com/ydb-platform/ydb/pull/16662) | A broadcast side cannot determine the join's task distribution. |
| `reversed-shuffle` | [#35609](https://github.com/ydb-platform/ydb/pull/35609) | Composite hash order matters. |
| `wrong-inherited-key` | [#35857](https://github.com/ydb-platform/ydb/pull/35857) | A reversed join must preserve the correct key metadata. |
| `anti-negated-filter` | [#38462](https://github.com/ydb-platform/ydb/pull/38462) | Negating the anti join's residual reverses inclusion. |
| `full-using-coalesce` | [#62267](https://github.com/ydb-platform/ydb/pull/62267) | Right-only rows need the right copy of a merged key. |
| `lossy-closure`, `implicit-closure` | [#62928](https://github.com/ydb-platform/ydb/pull/62928) | Two distinct integers can equal the same Double. |
| `keyless-left` | [#63251](https://github.com/ydb-platform/ydb/pull/63251) | LEFT ON TRUE must retain rows when the right side is empty. |
| `lookup-hash` | [#63577](https://github.com/ydb-platform/ydb/pull/63577) | A StreamLookup preserves the probe task for subsequent shuffles. |
| `exclusion-null-group` | [#63583](https://github.com/ydb-platform/ydb/pull/63583) | EXCLUSION also needs regrouping on the extended NULL key. |
| `required-scalar-count` | [#64094](https://github.com/ydb-platform/ydb/pull/64094) | Inlining a global count must keep the optional scalar result type. The checked repair restores that wrapper. |

## Crosswalk to the older repair inventory

The [42 repair groups](FIX_INVENTORY.csv) include legacy code, runtime,
metadata, performance and preparation work. The `Introducer` field records
source history. Group counts below are **another view
of overlapping cases**.

| Groups | Tests or scope |
| --- | --- |
| R1, R4, R5, R7 | `nan-range`, `nan-decorrelation`, `nan-packed`, `empty-sum` |
| R8, R10, R11 | `exclusive-point`, `full-null-group`, `distinct-group-expression` |
| H1, H2, H6, H8 | `leaking-negation`, `silent-first`, `empty-consumer`, `empty-count` |
| H12, H13, H16 | `split-window`, `local-rank`, `shared-limit` |
| R13, R14, R16, R20 | Possible downstream errors in `unique-after-extension`, `union-by-name`, `unique-prefix`, `nan-presence` |
| H7, H9 | Related effects in `masked-scalar-error` and `semi-duplicates` |
| R6 | `repeated-alias` is rejected on duplicate output names. |
| H10, H11 | `discarded-unwrap` and `filtered-unwrap` expose an error under eager evaluation only. |
| H17 | `redundant-required-check` preserves the result. |
| R2, R12, R15, R17, R23, R24, H3, H4, H5, H14 | Preparation, typing, metadata or export. No matching semantic injection here. |
| R3, R9, H15 | Optimization opportunity, missing event or termination. |
| R18, R19, R21, R22 | Runtime parser or allocation behavior. |
| R25 | Legacy optimizer. |

Fourteen groups have matching replayed changes. Six have a related
downstream mutation only. Two have conditional timing examples.
The remaining 20 lack a demonstrated semantic detection. No counts
in this document can be added across inventories.

## Original native captures

I separately checked the saved YDB main `32979253d20` capture set. Input
file identities were checked against the archive verdicts. For differences,
I bound the saved data in fresh row models with exactly the required slots
per table. A result on that one input cannot establish equivalence.

| Scope | Differences replayed | Equivalent checks repeated |
| --- | ---: | ---: |
| TPC-DS Q6, Q14, Q54 | 3 | 0 |
| TPC-H Q2, Q15 | 2 | 0 |
| ROLLUP, CUBE and repeated grouping sets | 3 | 0 |
| Decimal joins | 2 | 0 |
| Row and column Decimal ranges | 21 | 19 |
| Exclusive bounds | 6 | 26 |
| Interval overflow | 2 | 2 |
| Filter initialization | 4 | 2 |
| Total | 43 | 49 |

These are 92 **checks**, including multiple row bounds for some queries.
They cover the five original benchmark differences and all 81 diagnostic
captures. All 92 agreed with their saved outcomes. The run did not start
YDB. See [FINDINGS.md](FINDINGS.md) for separate engine investigations.
