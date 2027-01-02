# Current TPCH/TPC-DS coverage runbook

Formula construction measures which queries can reach the solver. Preparation success,
exact capture, verifier entry, formula construction, and bounded proof are
different facts. [coverage_policy.json](benchmark_ut/coverage_policy.json) is
the authoritative checked-in floor; the table below is generated from it, not
a newly measured corpus run.

<!-- coverage-policy:start -->
| Suite | Corpus | Prepare | Exact pair | Explicit entry | Formula | Proof |
|---|---:|---:|---:|---:|---:|---:|
| TPCH_YQL | 22 | 22 | 22 | 3 | 22 | 20 |
| TPCDS_YQL | 99 | 99 | 99 | 8 | 99 | 95 |
| Total | 121 | 121 | 121 | 11 | 121 | 115 |
<!-- coverage-policy:end -->

The exact-pair floor is the union of supplemental pair, verifier-entry, and
formula requirements. Proof requirements are a subset of formula requirements.
Preparation is orthogonal: an exact pre-physical pair can remain auditable after
later physical preparation fails. Supplemental pair lists are currently empty.
The explicit entry column is not the total number of formula/proof queries
that necessarily pass through the verifier.

Render the replacement table with `python3 benchmark_ut/render_policy.py` from
this directory. Use `--check` to check this document without writing it.

The dashboard constructs the full two-row SMT formula for every query
with `--emit-smt`. The proof run checks each required result with the normal
native endpoint driver, which can also certify physical operators directly.
Reports include the method and the native capture used for replay. To force
the separate formula-and-solver experiment, set `RBO_COVERAGE_USE_SOLVER=1`.
A shared producer that needs channel spilling gets a second preparation in
`generic-spilling` mode. The report retains the original error and the mode
used. An explicitly requested query mode disables this retry.

Dedicated tests require counterexamples on TPC-H Q2 and Q15 (Decimal NaN)
and TPC-DS Q6, Q14 and Q54 (scalar errors). TPC-DS Q17 remains open
because of integral AVG rounding. All six stay in the formula and preparation
checks. The proof floor includes Q49 and Q51. Their proofs track non-null inputs
through inner joins and preserve independent Window tie choices.

## Fresh main replay

### Logical results on 2027-01-02

Verifier `f26de5f5d23` replayed the saved captures from optimizer
`32979253d20`. The 403 queries produced 406 result slots. Each
whole-plan check compares Initial with the last logical plan before
Physical rewrites I. The separate rewrite corpus compares neighboring logical
snapshots. Neither comparison checks SQL translation or physical
execution.

| Comparison | Rows per table | Proved | Counterexample | Unknown | Total |
|---|---:|---:|---:|---:|---:|
| Whole logical results | 2 | 401 | 2 | 3 | 406 |
| Whole logical results | 10¹⁸ | 389 | 2 | 15 | 406 |
| Logical rewrites | 2 | 887 | 5 | 5 | 897 |
| Logical rewrites | 10¹⁸ | 882 | 5 | 10 | 897 |

* **TPC-H Q2 and Q15** expose Decimal NaN equality in Logical
  rewrites I and in the whole logical result. An earlier verifier
  treated the join as scalar equality and missed both differences.
* **TPC-DS Q6, Q14 and Q54** expose scalar cardinality errors at
  filter pushdown before inlining. The whole logical comparison stays
  open because the capture leaves evaluation timing unresolved. The
  [runtime findings](FINDINGS.md#main-32979253d20) are separate evidence.
* At 10¹⁸ rows the twelve additional whole-plan gaps involve possible
  Decimal SUM overflow in SSB Q7–Q13 and TPC-DS Q77, integer AVG
  rounding in TPC-DS Q22, Q27 and Q35, and the concatenation size
  limit in TPC-DS Q84. The five additional local gaps are the same
  TPC-DS cases. The local corpus excludes SSB.

Run from the verification directory with Z3 4.16.0 and the saved
corpora. Set `corpora` to their parent and `output` to a fresh
directory outside the checkout. Each report contains the digest of each
plan pair. Exit code 2 is expected while there are unresolved comparisons.

```bash
mkdir -p "$output"
for suite in logical stages; do
  python3 -m native_adapter verify-corpus "$corpora/$suite" --solver "$RBO_Z3" \
    --row-bounds 2 1000000000000000000 --workers 2 --search-scalar-witness \
    --timeout-ms 20000 --construction-timeout-ms 40000 > "$output/$suite.json"
done
```

### Stress test on the captured logical plans

The [mutation audit](offline/README.md#audit-a-corpus-of-logical-results)
compares the last logical plan with one edit under the original result
contract. It produced 16,409 eligible edits of 13 kinds. Validation
excluded 845 invalid edits and 52 that changed the output type.

| Rows per table | Replayed counterexample | Bounded proof | Explicit row limit | Unknown | Decided |
|---|---:|---:|---:|---:|---:|
| 2 | 8,944 | 7,356 | 0 | 109 | 16,300 |
| 10¹⁸ | 9,305 | 6,606 | 414 | 84 | 15,911 |

These are cumulative primary verdicts across verifier revisions
`c0c138c8732` through `f26de5f5d23` on the same captured pairs. They
combine the two-row search, structural proof audit and targeted retries.
A replayed input refutes the comparison at any larger compatible bound.
A proof at two rows alone does not count at 10¹⁸. Several edits can
expose one issue. An edit may also preserve the result.

At two rows, 106 edits on TPC-DS Q6, Q14 and Q54 encounter scalar
cardinality checks. Three on Q17 involve AVG rounding. At 10¹⁸ rows,
414 comparisons exceeded the 4,096-row construction limit after
the proof and small-input searches failed to settle them. Of the 84
unknowns, 76 concern aggregate arithmetic and eight involve a scalar
cardinality check.

The stricter two-row audit at `dd08e533205` used `--all-edits` and
an 18-second budget per operation. It recorded 8,942 detections and
7,106 agreements with explicit rows. Of 360 inconclusive checks, 234
had a primary proof and an inconclusive explicit check. Both checks
were inconclusive for the remaining 126. One further edit on Q64
timed out while extracting a model. The explicit witness replayed and
a retry found the difference. Targeted Q58 retries added 16 proofs
and one detection. No proof conflicted with an explicit counterexample.
The strict audit still exits with a failure when checks are inconclusive.

For example, TPC-DS Q95 has 78 edits. At two rows there are 37
proofs and 41 detections. At four rows and at 10¹⁸ there are 35
proofs and 43 detections. Removing the link to a return can require
two orders, each shipped from two warehouses. A return for just
one order distinguishes the plans. Both additional witnesses replayed
on the same four sales rows.

### Earlier endpoint replay

The verifier at `74cb0cda681` checks the optimizer from YDB main
`32979253d20`. All 403 SQL inputs produced native plans, entered
verification and emitted two-row SMT formulas. The inputs comprise
22 TPC-H, 99 TPC-DS, 43 ClickBench, 113 JOB, 113 IMDB and 13 SSB queries.
TPC-DS Q14, Q39, Q44, Q47, Q57 and Q70 used `generic-spilling`.
Q24 prepared in both modes and counts once. The capture records bind
the input SQL and the native plan by digest.

| Comparison | Rows per table | Proved | Counterexample | Unknown | Total |
|---|---:|---:|---:|---:|---:|
| Logical rewrites | 2 | 889 | 3 | 5 | 897 |
| Logical rewrites | 10¹⁸ | 883 | 3 | 11 | 897 |
| Whole logical results | 2 | 403 | 0 | 3 | 406 |
| Whole logical results | 10¹⁸ | 384 | 0 | 22 | 406 |
| Initial to physical Final | 2 | 397 | 5 | 1 | 403 |
| Initial to physical Final | 10¹⁸ | 365 | 5 | 33 | 403 |

The rewrite checks cover 117 TPC-H, 648 TPC-DS and 132 ClickBench
comparisons. Whole logical checks count each result slot separately.
Physical checks compare each query's buffered results together at a
two-task bound. The replay used Z3 4.16.0 with 60 seconds each for
formula construction and solving. Logical checks enabled
`--search-scalar-witness`. Large bounds use structural proofs when
possible. An unknown leaves an obligation open.

* Three of the [five physical counterexamples](FINDINGS.md#main-32979253d20)
  are TPC-DS Q6, Q14 and Q54. The same queries yield the three local
  counterexamples in filter pushdown before inlining. The earlier
  side of that local pair raises the error. In the complete query
  the physical Final raises it.
* TPC-H Q2 and Q15 return an extra row when a staged join matches two
  Decimal NaNs. Both were incorrectly certified by earlier verifier
  revisions. The [runtime checks](runtime_ut/README.md#decimal-joins)
  reproduce the mismatch with at most one row per table. Q15 can also
  reach NaN by overflowing an expression on finite values.
* At two rows the five open rewrites involve scalar cardinality in
  Q6, Q14 and Q54. At 10¹⁸ there are six more, involving AVG rounding
  in ClickBench Q10 and TPC-DS Q22, Q27 and Q35, Decimal SUM in
  TPC-DS Q77 and concatenation length in Q84.
* TPC-DS Q17 is the only undecided two-row physical query. Its
  integral average can depend on rounding order. At 10¹⁸ the 33
  physical gaps comprise 17 rounding checks, 15 Decimal SUM checks
  and one concatenation length check.

The frozen run below uses older plan boundaries and a smaller input
set. A main update can add or remove stages. Use the same frozen
inputs to measure a verifier change.

### Additional SQL checks on main

The [regression inputs](tools/regression_inputs.py) produced 5,272 cases
in 75 suites. Main prepared 5,255, including twelve Decimal AVG cases
on retry with spilling. All 5,255 enter the two-row physical check and
emit a two-row SMT formula with the structural shortcuts disabled.
With a 20-second solver budget per case, the physical comparisons gave
the following results for the same queries at both bounds.

| Rows per table | Proved | Counterexample | Unknown | Explicit row limit | Total |
|---|---:|---:|---:|---:|---:|
| 2 | 3,742 | 164 | 1,349 | 0 | 5,255 |
| 10¹⁸ | 2,433 | 166 | 1,276 | 1,380 | 5,255 |

Two additional counterexamples at the larger bound use three rows to
expose [Interval SUM overflow](runtime_ut/README.md#interval-sum-overflow).
The 1,380 comparisons that need more than 4,096 explicit rows have no
applicable structural proof. They remain open. The 17 preparation
failures are listed separately.

| Suite | Cases | Preparation failure |
|---|---|---|
| Grouping | 03 | HAVING filter count |
| SetOperations | 01, 02, 09, 10, 12, 13, 15, 17, 19 | Missing members or mismatched schemas before capture |
| SetOperations | 14 | UNION extends streams of optional Int64 and Int32 |
| Window | 66, 67 | Duplicate sort index when partition and order keys coincide |
| Window | 69, 70 | Null child while building an unordered ranking window |
| GeneratedWindow | 10, 11 | Null child while building an unordered ranking window |

Separately, [generated rule cases](tools/generate_rules.py) gave 2,406
logical inputs. Main rejected 64 at physical preparation with duplicate
sort indices. Of the 2,342 prepared queries, 2,097 proved at two rows,
126 gave witnesses, 64 had an output schema mismatch and 55 were
inconclusive. All 2,278 cases with matching schemas emitted two-row
SMT formulas. These counts include variations of the same rewrite.

## Current offline results

All 160 frozen queries enter verification. The verifier decides 882 of
886 rewrites at two rows and 876 at 10¹⁸ rows per table. Both totals
include the same three counterexamples. These are the
first unresolved obligations reported by the ordinary logical checks.
One comparison can require more than one condition.

| Comparison | Rows per table | Integral AVG or deviation | Scalar error | Decimal SUM | Concat | Total unknown |
|---|---:|---:|---:|---:|---:|---:|
| Rewrite | 2 | 0 | 4 | 0 | 0 | 4 |
| Rewrite | 10¹⁸ | 4 | 4 | 1 | 1 | 10 |
| Whole logical result | 2 | 0 | 3 | 0 | 0 | 3 |
| Whole logical result | 10¹⁸ | 4 | 3 | 1 | 1 | 9 |

Every unknown in this table also has at least one verified result under
an additional input restriction. The unrestricted verdict stays unknown.
At both bounds, the four [scalar checks](#diagnosing-scalar-cardinality-gaps)
and three corresponding whole logical results prove under calendar
dependencies. For Q6 and Q54 it suffices that
the month and year determine the month sequence. For both Q14 checks
it suffices that the day, month and year determine the date key.
At 10¹⁸, Q22, Q27 and Q35 also have [per-key AVG proofs](#per-key-limits-for-joined-averages)
that leave all table limits intact.
The [timing experiment](#scalar-timing-comparisons) shows why the
unrestricted question is harder. When the scalar returns multiple
rows, checking it at the producer or at the consumer can give different
answers for the same rewrite.

Counting by query, all captured stages prove for 157 of the 160
benchmarks at two rows and 151 at 10¹⁸. The only queries with open
stages at two rows are the three with confirmed counterexamples.
These counts describe individual rewrites.
The [physical endpoint check](#physical-endpoint-results)
compares the Initial and routed Final results directly.

[Q54 scalar inlining and the whole logical comparison](#q54-range-comparisons)
now preserve the input to SUM through 10¹⁸. The remaining Decimal SUM
rewrite gap is Q77 shared subtree expansion. It proves up to
70,710,681,654,187 rows per table. At 10¹⁸, [alternative proofs](native_adapter/README.md#bounding-decimal-sums-across-joins)
limit the catalog sales table, the two call center keys or four absolute
monetary totals. The table of unrestricted results assumes none of these
conditions.

The [filtered product proof](TRUSTED_CORE.md#filtered-products-feeding-logical-aggregates)
closes filter pushdown in TPC-DS Q7, Q13, Q17, Q22, Q25, Q26, Q27,
Q35, Q39, Q77 and Q85. Q17 and Q25 allow repeated catalog purchases by the
same customer for the same item. Both plans feed the same sequence
of matching rows to the aggregates. No restriction on quantities,
order counts or monetary totals is required. At two rows the verifier
proves 386 of 389 whole logical result slots and at 10¹⁸ it proves
380. It follows proof chains for Q7, Q13, Q17, Q25, Q26 and Q85 and
compares both Q39 results directly. Q22, Q27 and Q77 advance to
[shared subtree expansion](#ordered-averages-in-tpc-ds-q22).
The physical checks still need separate reasoning about shuffles.

| Rows per table | Stage proofs | Counterexamples | Inconclusive |
|---|---:|---:|---:|
| 2 | 879 | 3 | 4 |
| 3 | 877 | 3 | 6 |
| 10 | 876 | 3 | 7 |
| 1,000,000 | 875 | 3 | 8 |
| 10¹⁸ | 873 | 3 | 10 |

Compared with `755ea8ec76a`, the Q77 search raised the uniform bound
from 50,000,002,500,000 to 70,710,681,654,187 rows and the call center
limit from 2,500,000,250 to 5,000,000,498 groups per side.
All four alternatives replayed as
bounded proofs in both directions for the rewrite and whole logical pair
and in the original direction for the physical endpoint. Only these
three sets of restrictions changed across 15,188 logical reports and
386 physical captures at three bounds. All 2,305 verifier tests and
61 inspector tests passed.

The Q77 search tried seven domains instead of eleven. Four alternating
runs per binary on one CPU at 10¹⁸ rows took a mean of 3.87 seconds
before and 3.30 after for the rewrite, and 4.62 and 3.79 for the whole
logical result. These are CPU times including startup.

With [struct validation shared across captures](TRUSTED_CORE.md#reading-repeated-type-annotations),
the standalone two-row batch of 886 rewrites used 220.30 CPU seconds
on average, down from 244.60 at `670e1ccf838`. Median elapsed time went
from 19.90 to 17.59 seconds. Four runs per binary used the same 18 CPUs,
18 workers, `--search-scalar-witness` and 60-second solver and construction
limits. The older binary ran first in two pairs and second in two.
Concurrent work varied. For individual Q17, Q35 and Q66 filter pushdowns
the mean CPU times went from 1.06, 1.26 and 2.39 seconds to 1.05, 1.25
and 2.20 seconds. Mean peak resident memory on Q66 rose from 83.6 to
86.9 MiB. The individual timings include startup on one CPU per query.

Cached and ordinary decoding agreed on all 8,399 distinct native archives
in the logical and physical replays, including 13,196,294 type visits.
All 15,188 logical reports and 386 physical captures at three bounds
matched field for field. All 2,313 verifier and 61 inspector tests passed.

Compared with `024ca5a0aaf`, the [native reader](TRUSTED_CORE.md#reading-repeated-type-annotations)
and [batch verifier](offline/README.md#quick-batch-check) produced the
same typed plans and digests for 7,782 distinct archives. All 15,188
logical reports matched field for field, as did 386 physical captures
at three bounds. All 2,289 verifier tests and 61 inspector tests passed.

The standalone two-row checks used 60-second solver and construction
limits. Each comparison used the same CPUs for both binaries, with
the order reversed on the second run of each pair. The rewrite batch
included `--search-scalar-witness`. Host load varied.

| Batch | Workers | Runs per binary | Mean CPU seconds before / after | Median elapsed seconds before / after |
|---|---:|---:|---:|---:|
| 886 rewrites | 18 | 4 | 285.90 / 261.34 | 19.75 / 19.55 |
| 389 whole logical results | 12 | 2 | 134.91 / 114.58 | 15.75 / 14.70 |

The adapter releases the native archive when lowering finishes, without
waiting for cyclic garbage collection. For the individual Q17, Q35 and
Q66 filter pushdowns, mean peak resident memory fell from 54.7, 70.1
and 91.2 MiB to 51.3, 66.4 and 84.1 MiB respectively. These measurements
include startup in two fresh processes per binary on one CPU.

[Q84 filter pushdown](#tpc-ds-q84-and-evaluation-of-discarded-names)
now proves through 10¹⁸ rows without a byte cap. The later TopSort
rewrite remains open at both large bounds. Compared with `a067ff5bedb`,
six of 15,188 logical reports changed. The two large bounds gained a
proof, three smaller bounds reused it and the whole Q84 comparison
advanced from link 2 to link 5. All 386 physical reports matched at
three bounds. All 2,285 verifier tests and 61 inspector tests passed.

Compared with `805504d55a0`, Q77 now proves two rewrites at 10¹⁸
without restricting call center keys. Filter pushdown preserves all
six streams feeding the subtotals. [Flattening UNION ALL](TRUSTED_CORE.md#reassociating-logical-union-all)
preserves the visits to the three rollups. Shared subtree expansion
has a one-way proof. Each execution of the shared input can be replayed
at all three copies. Independent copies may allow additional outcomes.

Twelve of 15,188 logical reports changed. Two gained proofs, eight
smaller bounds reuse those proofs, and one gained the one-way result.
The whole Q77 proof chain advances from link 3 to link 9. All 386
physical reports matched at three bounds. All 2,269 verifier tests and
61 inspector tests passed. The [input constraints](#sufficient-conditions-for-the-open-logical-comparisons)
match the reported replay options for every open rewrite and whole
logical result at 10¹⁸.

On the same CPU, two alternating runs per binary took a mean of
6.59 seconds before and 2.64 seconds after for filter pushdown.
Logical rewrites I took 4.57 and 1.95 seconds respectively.
Shared subtree expansion took 6.01 and 6.24 seconds. These are CPU
times including startup. The structural checks declined 616 altered
Q77 comparisons across the three stages, testing both directions with
changed predicates, column maps and arm order.

Compared with `55e02dd2a70`, the [Q35 filter pushdown](#five-identical-inputs-to-avg-in-tpc-ds-q35)
now proves at 10, 10⁶ and 10¹⁸ rows without restrictions on the
demographic columns. The next stage replaces EXISTS with joins.
It still blocks the whole logical proof at the largest bound.
Seven of 15,188 logical reports changed. Four gained proofs, including
a separate ten-row check. Two smaller bounds reuse the 10¹⁸ proof.
The whole Q35 proof chain advances from link 2 to link 3. All 386
physical reports matched at three bounds. All 2,264 verifier tests
and 61 inspector tests passed.

Compared with `ceed1379dff`, the repeated-match proof covers Q17 at
all five bounds and Q25 at 10¹⁸. The [offline example](native_adapter/README.md#comparing-possible-rounded-results)
checks Q17 directly. The proof covers all 15 result columns. Matching
logical outcomes allows two independent executions to round differently.
The [physical endpoint](#physical-endpoint-results) for Q17 remains
open even at two rows.

On one CPU the Q17 rewrite took 1.68 seconds at two rows and 1.57
at 10¹⁸, down from 3.12 and 3.54 on `ceed1379dff`. Q25 at 10¹⁸ took
1.33 seconds, down from 1.76. Each figure is the mean CPU time of
two standalone runs in opposite binary orders, including startup.

Z3 compared live sequences for 32 generated joins under four
combinations of factoring and key compaction. All 14 admitted pairs
matched in all four settings. Changing the predicate exposed a
difference in all 64 negative checks. Two more pairs with a possible
left lookup differed when compaction was enabled. The proof rejected
both, along with 68 mutations of Q17 and Q25.

Of 15,188 logical reports, 12 gained proofs, including repeated checks
of the same rewrites. Four smaller Q25 results now reuse the 10¹⁸ proof.
All other reports matched, including the three counterexamples and
386 physical plans at three bounds. All 2,262 verifier tests and
61 inspector tests passed.

Both Q39 results use a self-join of one grouped input. Matching the
input stream and every use of that group closes both stages at 10,
10⁶ and 10¹⁸ rows. At 10¹⁸ the two stage checks together used 2.21 CPU
seconds, down from 3.04 at `cc2e8c94cf2`. Each command ran twice per
binary in opposite orders on one CPU. The explicit two-row model
verified six small variants and found counterexamples to all six
corresponding changes to the join predicate. The structural check
declined 56 mutations of the Q39 stages and 60 of the whole plans.

The rerun against `cc2e8c94cf2` covered 15,188 logical checks. Ten
reports gained proofs, including two repeated checks at ten rows.
Four earlier proofs now follow from the larger bound. Fourteen
inconclusive reports gained a one-way proof, including event 8 of
Aggregation 10 and 62. All other fields matched. All 386 physical
reports matched at three bounds. All 2,257 verifier tests and 61
inspector tests passed.

Between `09a3465fd62` and `cc2e8c94cf2`, 40 of 15,188 logical reports changed from
`UNKNOWN` to `VERIFIED_BOUNDED`. This includes the six rewrites at four
bounds, the separate three- and ten-row replays, and four whole results.
Six two-row results now reuse larger proofs and two whole results stop
at a later link. All other reports matched, including all 386 physical
captures at three bounds. The verifier declined all 150 comparisons
with changed predicates or missing keys. All 2,253 verifier tests and
61 inspector tests passed.

For the six newly proved rewrites at 10¹⁸, combined CPU time fell from
11.50 to 6.56 seconds. Each comparison ran twice per standalone binary
on the same CPU, in opposite orders. These totals sum the mean CPU time
per comparison, including startup and solver work.

With [shared type annotations](TRUSTED_CORE.md#reading-repeated-type-annotations),
the [batch verifier](offline/README.md#quick-batch-check) averaged 20.26
seconds for 886 rewrites at two rows, down from 25.19 seconds at
`60d39074f2f`. The two pairs took 25.79 and 20.38 seconds with the old
binary first, then 20.14 and 24.60 with the new binary first. Mean elapsed
time fell 19.6% and mean CPU time fell 24.7%. All four runs used the
same 18 CPUs, 18 workers, `--search-scalar-witness` and 60-second solver
and construction limits. Other checks ran on separate CPUs.

The old and new readers agreed on the decoded contents, SHA-256 and
type node counts of 7,782 distinct archives. In fresh Python processes,
peak resident memory while reading each of the three largest frozen
rewrite inputs fell from 81–88 MiB to 44–51 MiB. This measures the
reader alone. The standalone verifier reproduced all 15,188 verdicts
in 15 batches field for field. All 2,051 verifier tests and 61 inspector
tests passed.

At `0e4e0272ff1` the [batch verifier](offline/README.md#quick-batch-check)
reproduced the previous reports for the 886 rewrites at all five bounds.
Across the broader regression set all 13,302 verdicts matched field for
field. With Z3 4.16.0 all 2,008 verifier tests and 61 inspector tests
passed without skips. The offline source SHA-256 was
`adb478b986fff298a0c34ae942473ad3acd846716e92679195c8a59117decdb1`.

Two paired runs of the standalone two-row batch averaged 28.96 seconds,
down from 37.32 seconds at `504ac281a07`. Running the new binary first
gave 32.23 versus 38.37 seconds. Reversing the order gave 36.28 seconds
for the old binary and 25.70 for the new one. All four runs used the
same 18 CPUs, 18 workers, `--search-scalar-witness` and 60-second solver
and construction limits. Other test suites used separate CPUs on the
same host. These times include validation. Host load varied.

At `80c4430c629` the verifier added [joint column proofs](#joint-column-proofs-on-open-queries)
to 50 reports. The other fields in all 13,302 reports stayed identical.
The standalone batch took 40.07 seconds for two rows and 41 seconds for
five bounds with 18 workers. With Z3 4.16.0 all 2,005 verifier tests
and 61 inspector tests passed without skips. The offline source SHA-256 was
`07133d03a05d9ea9a3b2c5adf55bd158a159cb31f1aa0d7bac19d07982950a01`.

At `77ead8d37fe`, 13,299 of 13,302 prior reports matched field for field.
The three changes all concern [Q84](#tpc-ds-q84-and-evaluation-of-discarded-names)
at Logical Rewrites II. At two rows the proof method changed from
`logical_sort_limit_congruence` to `logical_checked_concat_congruence`.
At one million and 10¹⁸ rows the old layout proof skipped a check on
discarded names. Both unrestricted checks now return `UNKNOWN`.
With Z3 4.16.0 all 2,002 verifier tests and 61 inspector tests passed
without skips. The standalone two-row batch took 42.31 seconds with 18
workers alongside other suites. The offline source SHA-256 was
`e15dba4fab64d66f3ecc4ce3ed1e910b6f3a17f728d44647e4d3c89535d71a47`.

At `aa84dd9cdb7` all 13,302 prior verdicts matched field for field.
All 1,997 verifier tests and 61 inspector tests passed with Z3 4.16.0
and no skips. With 18 workers the two-row rewrite batch took 42.63
seconds alongside the other checks. The [Decimal AVG checks](#decimal-averages-at-the-precision-limit)
add 504 comparisons outside that baseline. The offline source SHA-256 was
`5df2aeb3ff810d01a747a11f86d334c2cc14a5cfbabd77301e85f43e32c2686a`.

At `b4cf1c88274` all 13,302 prior verdicts matched field for field.
All 1,996 verifier tests and 61 inspector tests passed with Z3 4.16.0
and no skips. The standalone two-row rewrite batch took 55.09 seconds
alongside the other suites and 34.02 seconds in a separate run, both
with 18 workers. Two [scalar mutation variants](#discarding-duplicate-lookup-rows)
now each confirm 80 previously inconclusive differences. The offline
source SHA-256 was
`74a25ffea71070e16c76286cb50df8a1c6c64b4115e7c72cccc8391b25b77a89`.

At `57590640ad1` all 13,302 prior verdicts matched field for field.
All 1,993 verifier tests and 61 inspector tests passed with Z3 4.16.0
and no skips. The standalone two-row rewrite batch took 36.25 seconds
with 18 workers. The [repeated-value checks](#three-row-deviations-after-a-lookup)
add 36 generated queries outside that baseline. The offline source
SHA-256 was
`f1800faef446f6ca2bcc26ffcad84924832e4d217fc24706caa4d8ec5a1755c5`.

At `84934c333c1` all 13,302 prior verdicts matched. All 1,989 verifier
tests and 61 inspector tests passed with Z3 4.16.0 and no skips. The
standalone two-row rewrite batch took 36.36 seconds with 18 workers
while other checks ran. Outside that baseline, literal byte facts
closed 44 [suffix checks](#checking-witnesses-across-function-interpretations)
and confirmed 144 [changed separators](#combined-byte-limits).
The offline source SHA-256 was
`69b4b7f6e9e1ca6d854684cc58006c04f103a1bbe64ff777be5929479a68e569`.

At `ddf6b4247b7` all 13,302 prior verdicts matched field for field.
The [many-to-many joins](#aggregate-presence-after-a-many-to-many-join)
add 36 queries outside that baseline. All 1,985 verifier tests and
61 inspector tests passed with Z3 4.16.0 and no skips. In consecutive
standalone runs with 18 workers the two-row batch took 31.78 seconds
at this revision and 33.62 seconds at `c477e15a03e`. These are single
measurements. The offline source SHA-256 was
`971508e699ab4806d8597b13e2926ddc2ac6472c176d23b589183a8cd30dae48`.

At `c477e15a03e` all 13,302 prior verdicts matched field for field.
The [byte checks](#combined-byte-limits) add 36 queries outside that
baseline. All 1,981 verifier tests and 61 inspector tests passed with
Z3 4.16.0 and no skips. The standalone two-row rewrite batch took
37.78 seconds with 18 workers while other checks ran. The offline source
SHA-256 was
`4ee8e5e313211cc9174e040d259ecaba423d9ba6397f7f815a22abaa2181be95`.

At `b757d3befe4` all 13,302 prior verdicts matched field for field.
The [joined scalar checks](#joined-scalar-lookups) add 44 queries
outside that baseline. All 1,979 verifier tests and 61 inspector tests
passed with Z3 4.16.0 and no skips. The standalone two-row rewrite
batch took 40.58 seconds with 18 workers while other checks ran.
The offline source SHA-256 was
`fc5cd83661d2330d051ca793ee3fc7702ddbe11c6b346753975515486bc3bbf9`.

At `54482d6ed8c` all 13,302 prior verdicts matched field for field.
The [Decimal schedule checks](#decimal-sums-under-matching-schedules)
give conditional results for Q25, Q77 and one Q54 stage at 10¹⁸.
All 1,976 verifier tests and 61 inspector tests passed with Z3 4.16.0
and no skips. The standalone two-row rewrite batch took 38.44 seconds
with 18 workers while other checks ran. The offline source SHA-256 was
`0d3cfa128f17e37570dec1fb75ef002a427d5ed7f480a8262bffee3ed2418af3`.

At `831dfd9f0b0` all 13,302 prior verdicts matched field for field.
The [DISTINCT scalar checks](#distinct-scalar-lookups) add 46 queries
outside that baseline. All 1,973 verifier tests and 61 inspector tests
passed with Z3 4.16.0 and no skips. The standalone two-row rewrite batch
took 31.27 seconds with 18 workers while other checks ran. The offline
source SHA-256 was
`561cd3f3a64363326b3a24093d40d66ace68e106d9187ebba767d3b20a86a642`.

At `24d8e8813e2` all 13,302 prior verdicts matched field for field.
All 1,970 verifier tests and 61 inspector tests passed with Z3 4.16.0
and no skips. The standalone two-row rewrite batch took 36.46 seconds
with 18 workers while other checks ran. The offline source SHA-256 was
`32087321b931b857ee5fc88ef41ab85245d45387e9137262f4a22413c9ccd3c7`.

The separate set of 2,304 generated pairs gave 2,144 proofs, 96
unresolved scalar checks and 64 output type mismatches at two rows.
For all 64, widening the required output to the original optional
type restored value equivalence. The ordinary verdict retains the
schema difference. The [mixed aggregate mutations](#mixed-integral-aggregates)
also exercise the new [binary64 witness check](TRUSTED_CORE.md#checking-a-witness-with-abstract-functions).

At `94a592e065d` all 13,302 prior verdicts matched field for field.
The [mixed integral aggregates](#mixed-integral-aggregates) add 36
queries outside the baseline. All 1,964 verifier tests and 61 inspector
tests passed with Z3 4.16.0 and no skips. The two-row rewrite batch
took 37.31 seconds with 18 workers while other checks ran. The offline
source SHA-256 was
`d4ff5a1edd21887dd56b4415a5e343a514ac89476366f3d4e64973c7f4da8ae0`.

At `22ef07c48fb` all 13,302 prior verdicts matched field for field.
The [filtered scalar checks](#filtered-global-scalars) added 24
large-bound proofs on 12 new queries outside that baseline. All 1,961
verifier tests and 61 inspector tests passed with Z3 4.16.0 and no skips.
The offline source SHA-256 was
`f51cfb4217ac7043c8294f829239342bd5e514fbc8cd81978e1b4b8890670094`.

Two consecutive runs of the 886 two-row checks took 32.81 seconds
for the previous binary and 37.27 seconds for the new one. Reversing
the order gave 34.35 seconds for the new binary and 31.49 seconds for
the previous one. All four runs used 18 workers on the same CPUs. The
new binary was slower in both comparisons. The cutoff runs only above
two rows, and these timings do not identify the cause of the difference.

At `2e28a9beba4` all 13,302 prior verdicts matched field for field.
The [explicit integer average checks](#three-row-integer-averages)
add 18 generated queries outside that baseline. All 1,957 verifier
tests and 61 inspector tests passed with Z3 4.16.0 and no skips.
The two-row batch took 36.83 seconds with 18 workers while other
regressions ran. The offline source SHA-256 was
`63003064229e5f89d9a24927001eace736cf9efe4d420ebd5ac10a56a0030b07`.

At `e39e1641b7d` all 13,302 prior verdicts matched field for field.
All 1,955 Python tests passed with Z3 4.16.0 and no skips. The explicit
SMT check now proves all 24 [split Decimal sums](#decimal-precision-boundaries)
at two rows. The offline source SHA-256 was
`055afc3e7012d4c85aa3ca9b4baa436c016aa60815f9e90d337a0f6ab100715d`.

The standalone two-row rewrite batch took 36.51 and 36.94 seconds
with 18 workers. The previous binary took 31.61 and 31.13 seconds
on the same CPUs, running first and last. With both binaries running
concurrently on separate CPU sets and swapping sets for the second
run, the new binary took 38.69 and 38.86 seconds versus 39.47 and
36.73 seconds previously. A traced source replay produced identical
verdicts without entering any of the changed split SUM or gather paths.
These measurements leave the serial timing difference unexplained.

At `d92a45f3c22` all 13,302 prior verdicts matched field for field.
The [Decimal boundary checks](#decimal-precision-boundaries) exercise
48 additional comparisons. All 1,952 Python tests passed with Z3 4.16.0
and no skips. In consecutive runs of the two-row batch with 18 workers
on the same CPUs, the previous binary took 33.77 seconds and the new
one took 32.14 seconds. A single run per version cannot establish a
speedup. The offline source SHA-256 was
`4c898364aadfc4f17c2d6ca114d40d77280a5f4b2bfaf4b497cfc4faa62e2b5a`.

At `fec1805f277` all 13,302 prior verdicts matched field for field.
The [global scalar replay](#returning-a-scalar-or-comparing-it-with-a-nullable-operand)
adds 88 comparisons and 44 deliberately changed plans. The two-row
rewrite batch took 42.37 seconds with 18 workers during concurrent
regression runs. All 1,947 Python tests passed with Z3 4.16.0 and
no skips. The offline source SHA-256 was
`ae9430c86e2b47ba8453e8b42ace3153459c7243f5fb6bc11c704c22d46337e7`.

At `1db0b5a10da` the new ordered singleton check and JSON adapter
reproduced the previous 13,302 verdicts field for field. The independent
[JSON projection run](#checking-json-storage-projections) adds ten inputs
outside that baseline. The frozen two-row rewrite batch took 36.87 seconds
with 18 workers while other checks ran. All 1,943 Python tests passed with
Z3 4.16.0 and no skips. All 148 native snapshot tests passed.
The offline source SHA-256 was
`5001066178101abe6ddc26201899408b87745bba178b4bc13779032c79977af7`.

At `a8d2e034e75` all 13,302 statuses, proofs and witnesses matched the
previous run. The reason and the guard condition changed on 96 generated
lookups. Their remaining uncertainty concerns groups that no result or
comparison must read. See the [duplicate removal audit](#discarding-duplicate-lookup-rows).
The standalone batch of 886 rewrites took 36.88 seconds with 18 workers
during concurrent regression runs. All 1,935 Python tests passed with
Z3 4.16.0 and no skips. The offline source SHA-256 was
`7072b4209f3d4f03f6d1c7c5c8232b2c2ce2ae2b7d0500ff8ecf60d7997b0807`.

The [schedule check](native_adapter/README.md#comparing-possible-rounded-results)
proves six of Q17's fifteen columns together without a scheduling premise
for both filter pushdown and the whole logical result. At `5e06f1cc973`
the proof reached 10¹⁸ rows per table. In both directions at 2, 2³²−1,
2³² and 10¹⁸ rows, observing just positions 0, 1, 2, 3, 7 and 11 gave
a complete proof. Swapping the store sales and returns count values
while keeping their labels blocked the proof. Adding back any one of
the nine remaining outputs also blocked it. The standalone and Python
schedule reports agree at 10¹⁸. The full unrestricted results stay
unknown.

At `a8d5d9124ae` the full replay matched all 13,302 previous verdicts
field for field. The standalone two-row rewrite batch took 44.58 seconds
with 18 workers while other suites ran. All 1,931 Python tests passed
with Z3 4.16.0 and no skips. The offline source SHA-256 was
`40a713bd0ed1bcde8e7d8edfa850c2865a67f13237f7ad3d21bae3ff3bcbd368`.

The [batch bound sweep](offline/README.md#quick-batch-check) at
`f92266a1272` checked 886 frozen rewrites at three bounds in one
invocation. It reproduced all 2,658 statuses. The sweep reused larger
proofs for 1,720 smaller obligations. It retained the two-row witnesses
for Q6, Q14 result 2 and Q54 at both larger bounds. As a result,
62 proof method labels and six witness choices differed from running
the two-row batch and the two large bounds separately.

| Rows per table | Proved | Counterexample | Unknown |
|---|---:|---:|---:|
| 2 | 878 | 3 | 5 |
| 1,000,000 | 863 | 3 | 20 |
| 10¹⁸ | 857 | 3 | 26 |

The standalone sweep took 52 seconds with 18 workers, Z3 4.16.0,
60-second solver and construction budgets and `--search-scalar-witness`.
The separate two-row batch took 49 seconds under concurrent regression
load. Replaying all 13,302 records using the original commands matched
the baseline field for field. All 1,926 Python tests passed with the
solver enabled. The native exporter suite passed 148 tests at the
row-stage change. The offline source SHA-256 for that replay was
`140672e770a247bbc07c6702555aad8f3efd45eada9741d61a3ce3bbbc411bb8`.

The grouping changes at `77bef682894` reproduced all 13,302 verdicts
below field for field and passed 1,923 solver-enabled tests with no
skips. The frozen two-row batch took 37.77 seconds while other batches
ran concurrently. The offline source SHA-256 for this rerun was
`a89d011cb69073e970fd9ff718a1e3a2c04e0cf8372214abe1d40a782d3d09b0`.

The additional [grouping suite](offline/README.md#check-grouping-sets)
is separate from those baselines. The exporter at `b90a391da19` captured
24 of 25 inputs. `Grouping-03.sql` failed during preparation before Initial.
Z3 4.16.0 and the standalone verifier gave the following results.

| Comparison | Bound per table | Proved | Counterexample | Unsupported |
|---|---:|---:|---:|---:|
| Adjacent events, bound sweep | 2 and 10¹⁸ each | 364 | 3 | 0 |
| Initial to last logical plan, bound sweep | 2 and 10¹⁸ each | 21 | 3 | 0 |
| Initial to physical endpoint, bound sweep with row-stage support | 2 and 10¹⁸ each | 21 | 3 | 0 |

The three [COUNT DISTINCT witnesses](FINDINGS.md#count-distinct-can-overcount-a-grand-total)
also refute the large bound. Rechecking event 2 of `GeneratedGroups-16`
through `18` with `--row-bounds 2 1000000000000000000` carries each
two-row witness forward. Using only `--rows 1000000000000000000` hits
the explicit row limit on these three comparisons. The [grouped lookup
checks](rbo_verifier/subquery_rules.py) at `07827a7bdab` prove both
previously open large-bound comparisons in `Scope-02`. Event 7 pushes a
dependent join through an aggregate and event 9 removes the dependent
join domain.

The original physical exporter rejected the row-storage source stages
in `Grouping-01`, `Grouping-02`, `GeneratedGroups-03`, `08`, `13` and
`Scope-02`. After recapturing with the [row-stage program](contracts/THEOREM.md)
enabled at `6801c2f5470`, all six proved by physical congruence at both bounds and
independently with `--explicit-rows --rows 2`. The other 18 endpoint
verdicts matched the original run at each bound.

The [batch command](offline/README.md#quick-batch-check) follows matching
input and output digests within each observation group. In a source
replay of the 886 two-row comparisons, changing only the traversal
order reduced calls to `load_for_verification` from 1,687 to 1,288.
The files decoded by those calls totaled 1,832,964,112 bytes in
manifest order and 1,352,940,926 bytes in chain order. These figures
exclude the separate integrity checks, which still read every file.
Both traversals matched all prior case reports. The
[scheduling tests](native_adapter/tests/test_verify_corpus.py)
also check every ordered sequence of four edges on three plan
identities, including branches, repeated edges and cycles.

The [batch command](offline/README.md#quick-batch-check) at `a19a392782b`
reproduced all 886 frozen two-row JSON verdicts. The standalone binary
ran outside the source tree with `PYTHONPATH` unset. Five batches took
34.45–36.09 seconds, with a median of 35.03 seconds. One run launching
the same binary separately for each pair took 62.20 seconds. Both
used the same 18 CPUs, 18 workers, Z3 4.16.0, 60-second solver and
construction limits and `--search-scalar-witness`. Host load varied.
The batch includes corpus validation. The separate launches used the
recorded commands directly. Of the 886 comparisons, 878 proved,
three gave counterexamples and five were unknown.
The full 4,302-comparison replay gave 4,153 proofs, 15 counterexample
results and 134 unknowns. All 134 have at least one
[replayable proof under explicit input limits](#replaying-the-open-comparisons).
The three stage counterexamples appear at three bounds. The six other
results cover the [physical endpoints](#physical-endpoint-results) of
the same three queries at two bounds.
The [release check](#offline-stage-release) replayed the two-row
witnesses against both root outcomes. Z3 required an error before
filter pushdown and success afterward for TPC-DS Q6, Q14 result 2 and Q54.
Of the 36 physical comparisons that formerly hit the construction limit,
six now have witnesses and 30 have proofs under checked conditions.
Including the 3,348 comparisons in the four suites below at both bounds
and 2,304 generated checks at two rows gives 13,302 verdicts.
All 13,302 matched `5764cca1198` field for field. The standalone batch
checked 10,758 cases, including all 778 whole logical comparisons.
The source command checked the other 2,544 results in sweeps at one
million and 10¹⁸ rows, including the physical endpoints. On the
subqueries corpus the example rule `Push filter into join` selected
41 cases. All 41 proved and matched their full-corpus results.
The offline verifier source SHA-256 for this replay was
`1132e327d78404fcb213d320ec4b0111014e0fd30e06d7d9545a1179e9bf4316`.
The [function checks](#checking-witnesses-across-function-interpretations)
also tested deliberately broken plans and cases where the calls can mask
a difference. A [separate Decimal AVG check](#explicit-decimal-averages)
measures solver performance on the original plans.

All 1,919 tests across 75 modules passed with Z3 enabled and no skips.
The [test runner](README.md#develop-from-exports) used 16 groups with
distinct CPUs for 1,918 tests. After adding the
[two DISTINCT averages regression](ut/test_logical_congruence.py)
in `3e42099e9c5`, all 150 tests in its module passed again.
At `8a944a266c7` a split Decimal AVG test had returned
`UNKNOWN` once during overlapping runs. The [split AVG comparison](#split-decimal-avg-and-small-counterexamples)
below measures the change on the original test plans at seven bounds.

For earlier timing comparisons we assigned each frozen case to one of 36 CPUs,
ran both standalone binaries on that CPU and alternated which went first.
All 886 JSON verdicts matched on both binaries. The speedup for split
Decimal AVG applies to the explicit row test. All 878 proofs in this
frozen run use structural rules.

| Revision | Median CPU seconds | 95th percentile | Total CPU seconds |
|---|---:|---:|---:|
| `8a944a266c7` | 1.125 | 3.462 | 1,292.61 |
| `f70ae7a0a50` | 1.109 | 3.533 | 1,291.52 |

In a separate paired run of the same 886 captures, the global scalar rule
changed total CPU time by +0.56%. The medians agreed to three decimal
places. Compare the revisions within each run because machine load varied.

| Revision | Median CPU seconds | 95th percentile | Total CPU seconds |
|---|---:|---:|---:|
| `f70ae7a0a50` | 1.238 | 3.751 | 1,421.08 |
| `4b60eea1bb3` | 1.238 | 3.842 | 1,429.04 |

Of the 250 `UNKNOWN` results across all suites, 248 have replayable
restricted proofs and two JsonValueDistinct 01 results have a
[conditional counterexample](#checking-json-storage-projections).
The [reverse comparisons](#checking-both-rewrite-directions)
exercise the same proof rules with the plans exchanged. Both bounds for Decorrelation 68
events 7 and 14 retain
the [weaker sufficient restriction](#diagnosing-scalar-cardinality-gaps)
added in `7ee59341a29`.

The [single-rewrite command](README.md#check-a-captured-rule-change)
at `3f34a2f57ee` checked 3,348 ordinal captures in 106 seconds with
18 workers. All verdicts matched the manual archive comparisons after
removing the added `rewrite` metadata. The query, root, result slot and
event matched each capture. Median wall time per command was 0.560 s
and the 95th percentile was 0.690 s. The command rejected all 13
deliberately damaged captures, including divergent histories, a repeated
JSON key, a stale input digest and a missing preceding event.

To isolate the cost of the archive reader, we sorted the 1,023 previously
proved changed logical pairs by the total bytes in their three inputs
and sampled 32 evenly spaced cases including the extremes. Each case
ran twice per command in rotating order, then reverse order. All 192
verdicts agreed on the same inputs. The table shows CPU time per case,
averaged over the two runs, including solver time.

| Packaged command | Median CPU time | Sum over 32 cases |
|---|---:|---:|
| `--prefix` at `e7404d04210` | 1.117 s | 36.87 s |
| `--prefix` at `3f34a2f57ee` | 0.558 s | 17.63 s |
| Three explicit archives at `3f34a2f57ee` | 0.555 s | 17.73 s |

All 32 cases used less CPU with the new reader. The total fell by 52%.
The reader checks the file size against the 64 MiB limit, requests that
size plus one byte and rejects a different length. The previous reader
requested the full limit plus one byte even on small files. The prefix
command also checks the selected digests again at decoding.

In an earlier timing check, 18 workers each ran both standalone binaries
on the same capture before taking the next one. We alternated which
binary ran first. All 886 pairs matched. Median CPU time per comparison
including the solver was 1.202 s at `7ee59341a29` and 1.205 s at
`63ea0bf277f`. Total CPU time increased by 0.7% in this run.

The exporter now records the [first event on a later root](#first-event-on-a-later-root)
for all five previously missing comparisons. Compared with `5f154ae09a4`,
the verifier added
[proofs under scalar lookup restrictions](#diagnosing-scalar-cardinality-gaps)
to 134 reports and replay arguments to 27 more. All 161 still report
`UNKNOWN` on the original inputs. The standalone command verified all
277 [sets of replay arguments](native_adapter/README.md#replaying-a-restricted-proof)
against the same plan hashes. On 39 physical replays the standalone
replay omitted the per-result summaries. Rechecking those summaries
directly with the endpoint verifier matched all 41 result slots.
These conditional proofs leave the original verdicts unchanged.

The [Decimal sums across joins](#decimal-sums-across-joins) suite
adds 207 adjacent checks outside these totals. The standalone binary
reproduced 207 proofs at two rows and 203 at 10¹⁸ rows. It also proved
all 207 with two explicit rows and all six restricted alternatives.
The [additional physical endpoints](#additional-physical-endpoints)
include cases where a captured join determines when a scalar must run.

The separate [window suite](#window-rewrites) at `96191f54d00` retained 1,041 proofs at
two rows and 1,031 at 10¹⁸. Using `--explicit-rows` at two rows raised
the number of direct SMT proofs from 422 to 1,023. The remaining 18
comparisons have tied outputs in Window 05.

The [rule-wide explicit row check](offline/README.md#check-window-expansion)
at source SHA-256
`1abec856aa8f0d38cce6e05b0eae2a2cc759ef15f52e2e364fa8cb09da88b7e4`
matched all 23 two-row expansion verdicts from the standalone verifier.
The runner also reproduced all 886 frozen verdicts in the ordinary mode.

The [archive reader](native_adapter/archive.py) at `5f154ae09a4`
validates opaque hex without materializing unused bytes and reuses
the expected field sets for type annotations. It still checks every
occurrence and rejects repeated JSON keys. A paired test ran the
standalone binaries from `05c83d81f14` and `5f154ae09a4` six times
per case, alternating which ran first. All 72 verdicts matched the
reference. These are changes in median CPU time for the complete
command under concurrent load. They apply to the sampled plans.

| Two-row comparison | Change in median CPU time |
|---|---:|
| TPC-DS Q66 early pruning | −21.7% |
| ClickBench Q30 early pruning | −18.4% |
| TPC-DS Q17 early pruning | −13.6% |
| TPC-H Q22 early pruning | −6.4% |
| TPC-DS Q6 push filters before inlining | −5.3% |
| TPC-H Q6 early pruning | +1.8% |

On `1c095d8800a` against `a70f308cafd`, only JsonValueDistinct 01 event 8 changed in
the four suites below. It now identifies the missing equality between
two functions at both bounds. All 2,304 generated comparisons matched
at both bounds. All 2,082 [window](#window-rewrites), 538
[grouped DISTINCT](#grouped-distinct), 530 [set operations](#set-operations)
and 1,132 [Decimal join](#decimal-joins) verdicts matched the previous run.
The [key range suites](#key-ranges) reproduced all 1,728 proofs across
both bounds. Their 72 queries are tracked separately so the earlier
denominators stay fixed.

The [standalone program](README.md#check-a-captured-rule-change) built at
`65e11987419` reproduced the JSON verdicts for all 886 frozen two-row
comparisons, all 2,082 window comparisons across both bounds and all 44
conditional window checks below. The frozen run used a copy of the
executable outside the source tree, with `PYTHONPATH` unset. Its 18
workers finished in 58 seconds. The semantic snapshot interface also
reproduced 32 explicit row results, and `--native-endpoint` matched the
source command on the ClickBench 39 physical capture.

The [offline rule sweep](offline/README.md#check-a-rule-across-queries) at
`3f34a2f57ee` used Z3 4.16.0. We recaptured all 88 subquery suite inputs
with the exporter at `b90a391da19` and reused the [v2 captures](#offline-rule-coverage)
for aggregation, joins and digest calls. The new exporter binary SHA-256 was
`e2d12a60e4eaeaa5e465d6b97eb208b792c2dd3f48718c63bd6fe8ed4adfaa53`.
Across 1,896 capture attempts, the 4,184 original Initial, Prefix and Final
archives matched byte for byte. The exporter added five root inputs.
Each adjacent comparison had a 45-second solver budget. These counts
include unchanged stages. The changed subset counts different archive
bytes, including metadata. Bounds apply per base table. Proof counts
refer to equivalence of possible observations. For binary64 inputs,
see [which obligation a verdict establishes](contracts/THEOREM.md#reading-a-binary64-verdict).

| Captured logical comparisons | All proved at 2 rows (inputs) | Proofs at 2 rows | Changed proofs at 2 rows | Proofs at 10¹⁸ rows | Changed proofs at 10¹⁸ rows |
|---|---:|---:|---:|---:|---:|
| Subqueries, constant folding and JSON | 84 / 88 | 1,131 / 1,135 | 715 / 719 | 1,131 / 1,135 | 715 / 719 |
| Aggregation | 71 / 71 | 553 / 553 | 198 / 198 | 549 / 553 | 194 / 198 |
| Joins | 10 / 10 | 79 / 79 | 29 / 29 | 79 / 79 | 29 / 29 |
| Generated digest calls | 44 / 44 | 330 / 330 | 83 / 83 | 330 / 330 | 83 / 83 |
| **Combined** | **209 / 213** | **2,093 / 2,097** | **1,025 / 1,029** | **2,089 / 2,097** | **1,021 / 1,029** |

All 213 inputs reached the verifier. At two rows every captured logical
comparison either proved or returned a scalar domain exclusion. These
four exclusions are Decorrelation 66 event 2, 67 event 5, and
68 and 69 event 7. A scalar cardinality check may run for an unused
group. Each `UNKNOWN` result includes a `guard_example` and an
`in_domain_proof_method`. See [how to review a proof](TRUSTED_CORE.md#review-a-logical-proof).
Including post-logical events gives **3,340 / 3,348** proofs at two rows
with eight unknowns and no unsupported comparisons. At 10¹⁸ rows the
combined result is **3,336 / 3,348** with twelve unknowns and no unsupported comparisons.

Both sweeps passed the 95% targets for all logical comparisons and for
changed logical comparisons, with zero capture gaps. At 10¹⁸ rows every
logical comparison proved for 207 of the 213 inputs. The eight open
logical comparisons all returned `UNKNOWN`.

Of the 58 additional large-bound proofs on the original captures since
`8bc356a3674`, 57 cover 14
lookups with a redundant key domain, 11 grouped lateral invocations,
15 checks of existence, slices or row numbering, three outer joins
and one dependent join over UNION ALL, five scalar rewrites over
the probe's own keys and eight nested joins in Decorrelation 13 and 65.
For the last 13, Z3 verified the rows below matching terminal sorts
at two and three rows with the algebraic bag proofs disabled. Changing
a predicate in each produced 13 counterexamples at two rows.

The remaining proof covers Decorrelation 66 event 7. A filter over a
cross join became an inner join with the same comparison. Both sides
keep the scalar count check and visit the same pairs. Separate SMT
checks below the terminal sort found no difference in failures or
successful results at two, three and four rows, under both producer
and consumer timing. Reversing the inequality gave a counterexample
in all six checks. Event 2 still changes where the scalar is checked.
The [structural proofs](TRUSTED_CORE.md#review-a-logical-proof) reason
about whole operators without constructing 10¹⁸ rows.

### Checking rounded aggregates over one scan

The [scan proof](TRUSTED_CORE.md#matching-one-scan) can match each visit
to a complete tuple of grouping keys and arguments. For example, take
`AVG(v), STDDEV_SAMP(v)` grouped by `k` over nullable Int64 inputs.
Splitting `k > 0 AND v > 0` into two filters went from unknown to proved
at three rows and 10¹⁸ rows per table in `a66da53d34c`.

The same check can now replace both uses of `v` by `w` under
`v = w AND v > 0`. The standalone binary proved both directions at three
and 10¹⁸ rows. With `--explicit-rows`, Z3 proved both at one row and
returned unknown at two under the stronger independent-schedule check.
Replacing AND with OR prevented the structural proof. That control gave
unknown at three rows and exceeded the explicit row construction limit
at 10¹⁸.

Run the [finite reference check](native_adapter/tests/check_scan_reductions.py)
from this directory with `python3 -m native_adapter.tests.check_scan_reductions`.
It builds 96 plans and computes which rows survive and which values each
accumulator receives for 300 input tuples. On 9,120 ordered pairs the
scan check matched all 528 pairs with identical selections and arguments
and declined the other 8,592. This tests the input correspondence. It
does not check the runtime implementation of the arithmetic.

The same command checks 48 Decimal SUM plans on 243 input tuples,
including NULLs, the largest finite coefficients, infinities and NaN.
The scan proof matched the 80 ordered pairs with equal selections and
arguments and declined the other 2,176. The [unit tests](native_adapter/tests/test_group_csv.py)
also check that splitting a filter over a scan can preserve all outcomes
even at a bound where the sum depends on the visit order.

### Checking direct scalar comparisons

Decorrelation 66 event 2 compares a required value from `t1` with
a scalar from `t2`. Both sides must report an error for two lookup
rows when a probe reaches the comparison. With no probes a checked
producer might still fail. The [global scalar rule](rbo_verifier/global_scalar.py)
retains this case as `unprobed_group`.

We inserted duplicate elimination just before COUNT/MIN in a copy of
the second plan. The 56 checks used two and three rows, both argument
orders, ordinary and explicit evaluation and the original ORDER BY.
All 16 counterexamples to the altered plan had a nonempty `t1` and at
least two `t2` rows with the same `c`. With at most one lookup row, all
16 comparisons proved. The eight checks of the original rewrite and
16 checks of the altered plan with no probes remained inconclusive.
This deliberate change is separate from the optimizer findings.

Run the [independent finite check](native_adapter/tests/check_global_scalar.py)
from the verification directory with `RBO_Z3` set to the solver executable.

```bash
python3 -m native_adapter.tests.check_global_scalar
```

Each input table has ten possible bags of up to two integers from
−1 through 1. The check enumerates all 100 combinations for each of
1,440 plan pairs, including changed predicates and duplicate elimination.
Python computes both error timings and successful rows, including a full
sort or its first row. Both ordinary and explicit SMT checks agreed with
312 proofs, 840 counterexamples and 288 inconclusive results. Each
counterexample also had to reproduce a mismatch under both timings on
the reported database.

### Returning a scalar or comparing it with a nullable operand

The [global scalar examples](tools/regression_inputs.py) use a required
primary key and a nullable value. They return a scalar alone or alongside
a scan, or compare it against a literal or a nullable column. Each
multirow form also has a sorted version and a sorted first-row version.
The 44 inputs produce 88 comparisons against Initial across two stages.
These are supplemental inputs outside the frozen 886.

| Reason | Comparisons | Ordinary verdict at 2 and 10¹⁸ rows |
|---|---:|---|
| A multirow scalar always reaches an output or required comparison | 28 | Proved |
| The independent outer table may be empty | 48 | Unknown |
| All comparisons against the same table may have a NULL operand | 12 | Unknown |

All 88 were inconclusive before the [demand proof](rbo_verifier/global_scalar.py)
was extended. Explicit two-row SMT agreed with the new results. At two
rows, assuming a cardinality check on every consumer input proved all 88.
Checking at the producer instead yielded 48 conditional counterexamples
with an empty outer table and two lookup rows. The other 40 proved under
that assumption. The ordinary check also allows a NULL operand to
suppress a read when evaluating the comparison.

In copies of the 44 plans selecting the nullable field, inserting
duplicate elimination before COUNT/MIN hides a cardinality error. The
[replay](native_adapter/tests/check_global_results.py) checks for equal
lookup values, a required read and the correct error side. All 176
checks found the difference across both argument orders and both
ordinary and explicit evaluation.

Capture from the repository root with a local test cluster. The final
command runs offline and can be repeated after changing the verifier.

```bash
v=ydb/core/kqp/opt/rbo/verification
balance ./ya make --build relwithdebinfo -DRBO_LOW_MEMORY_LINK=yes "$v/prefix_capture/bin"
work=$(mktemp -d)
python3 "$v/tools/regression_inputs.py" "$work" --suite global-scalars
capture=("$v/prefix_capture/bin/kqp_rbo_prefix_capture" --schema "$work/schema.sql"
         --query-dir "$work/queries" --query-mode generic --native-structure)
"${capture[@]}" --rbo-stop-after-stage 'Inline scalar subplans' --rbo-transformation-prefix-output "$work/inline"
"${capture[@]}" --rbo-stop-after-stage 'Inline duplicated definitions' --rbo-transformation-prefix-output "$work/stages"
PYTHONPATH="$v" python3 -m native_adapter.tests.check_global_results "$work/inline" "$work/stages" --solver "$RBO_Z3"
```

### Filtered global scalars

These 27 additional queries use the same table for the probe and the
lookup. They produce 54 comparisons across the two stages above. In
the previous binary, 24 comparisons proved at two rows and exceeded
the construction limit at 10¹⁸. The other 30 were inconclusive.

| Probe or lookup condition | Comparisons | Ordinary verdict at 10¹⁸ |
|---|---:|---|
| Return the scalar except on one primary key | 12 | Proved |
| Compare x with a scalar whose lookup requires a present x | 12 | Proved |
| Skip two keys or filter out all probes with NULL x | 24 | Unknown |
| Compare x with a scalar whose lookup checks only id | 6 | Unknown |

The [cutoff](TRUSTED_CORE.md#bounding-the-rows-needed-for-an-unread-global-scalar)
lets the solver check unread failures with two input rows. The
[replay](native_adapter/tests/check_global_results.py) checks both
directions and compares the large-bound result with explicit SMT at
two and three rows. All 324 results agreed with the expected verdicts.
The installed Z3 also returned UNSAT on the emitted formula for case
01 and SAT on case 04, where two keys can be hidden.

From the repository root, reuse the prefix capture binary from the
preceding example.

```bash
v=ydb/core/kqp/opt/rbo/verification
work=$(mktemp -d)
python3 "$v/tools/regression_inputs.py" "$work" --suite filtered-scalars
capture=("$v/prefix_capture/bin/kqp_rbo_prefix_capture" --schema "$work/schema.sql"
         --query-dir "$work/queries" --query-mode generic --native-structure)
"${capture[@]}" --rbo-stop-after-stage 'Inline scalar subplans' --rbo-transformation-prefix-output "$work/inline"
"${capture[@]}" --rbo-stop-after-stage 'Inline duplicated definitions' --rbo-transformation-prefix-output "$work/stages"
PYTHONPATH="$v" python3 -m native_adapter.tests.check_global_results "$work/inline" "$work/stages" --filtered --solver "$RBO_Z3"
```

### DISTINCT scalar lookups

The [generator](tools/regression_inputs.py) varies the selected field,
the filter on the probe or lookup, ordering, limits and a second DISTINCT
on the result. Each of 46 queries compares Initial to two captured stages.
The standalone binary gave the same verdicts at two and 10¹⁸ rows per table.

| Verdict at 10¹⁸ rows | Previous binary | Current binary |
|---|---:|---:|
| Proved | 6 | 56 |
| Unknown | 44 | 36 |
| Exceeded the explicit row construction limit | 42 | 0 |

For example, consider `SELECT DISTINCT x` as a scalar lookup over the
same table as the probe. If the probe skips NULLs, a failing lookup
forces at least one read. Two distinct values cannot both be NULL.
If the probe instead requires `x != 7`, the values NULL and 7 together
can fail the lookup without a read. Adding `OR x IS NULL` restores the
proof. With a lookup of distinct primary keys, two rows with different
keys can both have x equal to 7, so this last argument no longer works.

The [replay](native_adapter/tests/check_global_results.py) checks both
directions at 10¹⁸ and runs explicit SMT at two and three rows. All
552 checks agreed with a separate enumeration of the SQL predicate
cases. For each of the 36 unknowns it also decoded an input reaching
the guard and verified that the scalar can go unread. At four rows,
the 68 captures without ordering gave 44 explicit proofs and 24
reachable guards in the forward direction.

Removing the lookup DISTINCT in 40 captures gave 160 counterexamples
across both directions and both proof modes at two rows. In every
case the input had two equal qualifying values and a probe that read
the scalar. The plan counting both rows failed. The plan counting
distinct values succeeded.

Use the [filtered scalar commands](#filtered-global-scalars) in a fresh
directory, changing `--suite filtered-scalars` to `--suite distinct-scalars`
and `--filtered` to `--distinct`. For an individual capture, case 38
skips NULLs, case 42 uses `x != 7` and case 46 adds `OR x IS NULL`.

### Joined scalar lookups

The 44 [generated queries](tools/regression_inputs.py) use a join
inside a global scalar, a join in the probe, or a UNION ALL in the
scalar. The standalone binary checked each query against Initial at
two stages. All 48 large-bound unknowns include an input on which the
lookup returns multiple rows but no probe has to read the result.

| Rows per table | Revision | Proved | Unknown | Above construction limit |
|---|---|---:|---:|---:|
| 2 | `54482d6ed8c` | 16 | 72 | 0 |
| 2 | `b757d3befe4` | 46 | 42 | 0 |
| 10¹⁸ | `54482d6ed8c` | 0 | 12 | 76 |
| 10¹⁸ | `b757d3befe4` | 40 | 48 | 0 |

Case 33 joins two copies of the same table and selects distinct
positive keys. The probe reads only rows with key zero.

```sql
SELECT id AS k,
       (SELECT DISTINCT b.id FROM `/Root/rhs` AS a
        INNER JOIN `/Root/rhs` AS b ON a.x = b.id
        WHERE a.id < 0l AND b.id > 0l) AS v
FROM `/Root/rhs` WHERE id = 0l;
```

Two different positive keys require two negative rows pointing at
them. The check proves equivalence through three rows. Four rows such
as `(id, x) = (-2, 2), (-1, 1), (1, NULL), (2, NULL)` can leave a
failing count unread. In contrast, case 42 reads a single row from
both arms of a UNION ALL. Two lookup occurrences can come from just
one base row.

The [replay](native_adapter/tests/check_joined_scalars.py) runs the
lookup and the probe separately in SQLite on representative small
inputs. It checks both rewrite directions with explicit SMT at one
through four rows and with the reduced proof at 10¹⁸. All 880 checks
agreed. This finite search checks examples independently. The general
proof uses the [source row bound](TRUSTED_CORE.md#bounding-the-rows-needed-for-an-unread-global-scalar).
Deleting DISTINCT in 24 captures produced 96 counterexamples across
both directions and both proof modes at four rows. SQLite confirmed
that a probe read the scalar, the original lookup had one value and
the changed lookup produced multiple copies.

Use the [filtered scalar capture commands](#filtered-global-scalars)
with `--suite joined-scalars` in a fresh directory. Run this final
command from the repository root.

```bash
PYTHONPATH="$v" python3 -m native_adapter.tests.check_joined_scalars "$work/inline" "$work/stages" --solver "$RBO_Z3"
```

### Correlated scalar lookups on a shared table

The [generator](tools/regression_inputs.py) adds 44 queries outside
the frozen corpus. Compare Initial with `Inline duplicated definitions`.
The 42 simple cases vary the probe predicate, lookup table, correlation
keys and use of the scalar. Case 05 reads

```sql
SELECT s.a FROM `/Root/t1` AS s
WHERE s.a > 1l AND s.c > (
    SELECT r.e FROM `/Root/t1` AS r WHERE r.b = s.b AND r.a > 0l
)
ORDER BY s.a;
```

The primary key is `a`. In a failing group at least two rows have
positive keys. At most one can have key 1, so a probe must read a
failing group. Case 06 changes the outer cutoff to 2. Two rows with
keys 1 and 2 and a shared `b` can now produce an unread failure.

| Per direction | Proved | Unknown | Construction limit |
|---|---:|---:|---:|
| At 10¹⁸ before the [keyed rule](TRUSTED_CORE.md#unread-groups-in-a-correlated-scalar) | 0 | 12 | 32 |
| At two or three rows | 32 | 12 | 0 |
| At four, ten or 10¹⁸ rows | 31 | 13 | 0 |

Cases 43 and 44 join a negative key with a positive key. Each row
points back to its partner. A failing group requires four rows.
Case 43 probes every row. Case 44 probes only key 0, so the two
pairs (−1, 1) and (−2, 2) with the same group key on the negative
rows can leave the failure unread. The 13 unknowns at 10¹⁸ all
include examples. They leave the timing of the scalar check open.

Both directions agreed with explicit SMT at two, three and four
rows. Z3 returned UNSAT on the emitted guard formulas for 05 and
43 and SAT for 06 and 44. As negative controls, reversing the
comparison or returning `r.d` in place of `r.e` produced a
counterexample for every query at three rows. SQLite reproduced
all 348 differing results across both directions and both proof
modes at two and three rows. Each probe in those examples had at
most one match. Case 44 needs three rows to change a result.

From the repository root, capture the inputs once and use the
standalone binary for subsequent checks. Replace `05` with `44`
to inspect the four-row example.

```bash
v=ydb/core/kqp/opt/rbo/verification
work=$(mktemp -d)
python3 "$v/tools/regression_inputs.py" "$work" --suite keyed-self-scalars
"$v/prefix_capture/bin/kqp_rbo_prefix_capture" --schema "$work/schema.sql" \
  --query-dir "$work/queries" --query-mode generic --native-structure \
  --rbo-stop-after-stage 'Inline duplicated definitions' --rbo-transformation-prefix-output "$work/stages"
p="$work/stages/GeneratedKeyed-05.sql"
"$v/bin/kqp_rbo_verify" --native "$p/native-structure-0.json" "$p/native-structure-1.json" \
  --observation "$p/native-structure-0.json" --rows 1000000000000000000 --solver "$RBO_Z3"
```

### Scalar filters below a sorted limit

For Decorrelation 67, 68 and 69, append `ASC` or `DESC` and `LIMIT 1`,
`LIMIT 5` or `LIMIT 0` to the outer `ORDER BY t1.a`. Compare the initial
capture to `Inline scalar subplans` with the initial observation. These
18 variants are separate from the benchmark counts. For example, case
67 with an ascending prefix reads

```sql
SELECT t1.a FROM `/Root/t1` AS t1
WHERE t1.c > (SELECT t2.c FROM `/Root/t2` AS t2 WHERE t2.b = t1.b)
ORDER BY t1.a ASC LIMIT 1;
```

At `10cd5b74344`, explicit two-row SMT left all 18 comparisons unknown.
The verifier now proves the 12 positive limits in both directions with
explicit two-row SMT and with `logical_keyed_scalar_congruence` at 10¹⁸
rows. This covers inlining while the lookup still uses the probe domain.
Removing that domain later can introduce an error for an unrequested key.

Adding `OFFSET 1` to each of the six `LIMIT 1` queries also proves at
both bounds. The six zero limits can skip the input. They remain
`UNKNOWN` at two rows and return `UNSUPPORTED` at 10¹⁸ because explicit
row construction exceeds its cap. Replacing `t1.c` with nullable `t1.e`
or moving the scalar to the SELECT list in the six `LIMIT 1` queries
leaves all twelve comparisons `UNKNOWN` at both bounds.

### Nullable operands of scalar comparisons

On Decorrelation 67, 68 and 69, use nullable `t1.e` as the left operand
of the outer comparison. Keep the three original lookup shapes and
compare the initial plans with `Inline scalar subplans`. Each variant
was captured without ordering and with `ORDER BY t1.a` returning all
rows, the first row or the second row.

| Lookup filter | Proved at two rows with explicit SMT | Proved at 10¹⁸ rows |
|---|---:|---:|
| `t2.b = t1.e` | 12 / 12 | 12 / 12 |
| `t2.b = t1.b AND t1.e IS NOT NULL` | 12 / 12 | 12 / 12 |
| `t2.e IS NOT DISTINCT FROM t1.e` | 0 / 12 | 0 / 12 |
| `t2.b = t1.b` | 0 / 12 | 0 / 12 |

Both directions agreed. At `15f4c8587d0` the first 24 reached the
construction limit at 10¹⁸ rows. Their filters imply that a nonempty
lookup has a present operand. For case 68 the verifier also bounds the
number of distinct payloads per parameter tuple by the number of lookup
rows. In the last 24 cases NULL can hide a failing lookup. Each large
comparison now reports `UNKNOWN` with a concrete guard example.

The [replay](native_adapter/tests/check_nullable_scalars.py) also
inserts a FALSE filter before the scalar COUNT/MIN on a copy of each
proved after-plan. It fixes one probe and two matching
rows with different payloads. The original fails even when the page
would be empty. All 48 directed mutations yielded counterexamples with
the correct error side. These are deliberate changes to test the verifier.

### Predicates on checked scalars

The `scalar-predicates` suite varies the predicate, the nullability of
the selected field and the lookup shape. It uses a correlated lookup
by a nonnullable key or an uncorrelated lookup on the probe table itself.
Both directions gave the same results at two rows with explicit SMT and
at 10¹⁸ rows with structural proofs.

| Outer predicate | Keyed proofs | Global proofs |
|---|---:|---:|
| Inequality, negated equality and comparisons with a literal | 8 / 8 | 8 / 8 |
| IS NULL or IS NOT NULL | 2 / 4 | 4 / 4 |
| IS DISTINCT FROM or IS NOT DISTINCT FROM with nullable t1.e | 2 / 4 | 4 / 4 |
| Nullable inequality, guarded inequality or an unused IF branch | 0 / 6 | 0 / 6 |

The total rose from 8 to 28 of 44 compared with `b210d8add80`. In the
remaining 16 cases the consumer may skip the check. For instance, a
matched nonnullable payload can be recognized by the join match flag.
All 16 return `UNKNOWN` at both bounds. At the large bound each now
includes an example of a reachable cardinality check. Six previously
exceeded the row construction limit. For those six the verifier proves
equivalence only on inputs where every producer count is at most one.

The replay also compares each checked plan with a copy that discards
all lookup rows. With two matching rows and NULL in every nullable
field, each of the 28 proved cases yields a counterexample in both
directions. The other 16 remain inconclusive on this input.

### Types of correlated scalar keys and values

The `scalar-types` suite uses Bool, Utf8, Date and Decimal(12,2).
The first two groups of tests select a nullable value by an integer
key. The last two select a nullable integer by a key of each tested
type. Keys are tested with both ordinary and NULL-safe equality.

| Use | Explicit SMT at two rows | Structural proof at 10¹⁸ rows |
|---|---:|---:|
| IS NULL or IS NOT DISTINCT FROM on the returned value | 8 / 8 | 8 / 8 |
| Ordinary comparison with a nullable probe | 0 / 4 | 0 / 4 |
| Nullable lookup key | 16 / 16 | 16 / 16 |
| Required lookup key | 16 / 16 | 16 / 16 |

Both directions agree. The four remaining comparisons have concrete
guard examples. The replay removes lookup rows and checks for a lost
cardinality error in all 40 proved cases. All 80 directed mutations
yield counterexamples. The other eight mutations remain inconclusive.

For NULL-safe comparisons inside the lookup, a second mutation changes
only the join that reattaches the result to the probe. With one lookup
row, a NULL key or a Decimal NaN must recover the value 7. Ordinary
equality instead loses the match and returns NULL. All 24 directed
checks produce result differences without cardinality errors.

### Global scalars on a sorted page

The `global-pages` suite compares Initial with Inline scalar subplans
on 63 SQL queries. Each uses LIMIT 1 with an offset of zero, one or
two. The lookup selects a required key, a nullable value or the
distinct nullable values. At `e9b8ab18b32` the standalone verifier
reported 45 unknowns and 18 unsupported comparisons at 10¹⁸ rows.

| How the query uses the scalar | Proved at both 2 and 10¹⁸ rows | Unknown at both bounds |
|---|---:|---:|
| Return it on the lookup table, with or without a filter inside the lookup | 12 | 6 |
| Return it after the probe skips one primary key | 3 | 6 |
| Return it on an independent table | 0 | 9 |
| Compare it to a required key before sorting | 9 | 0 |
| Compare it to a nullable field or guard the comparison with IS NOT NULL | 6 | 12 |

Both directions agreed with explicit row SMT at two rows. All 33
open cases include an input on which the checked value may go unread.
The [replay](native_adapter/tests/check_nullable_scalars.py) also deletes
the input of COUNT/MIN. With two fixed lookup rows, all 60 directed
mutations of proved cases exposed the missing error on the correct side.
The remaining 66 stayed inconclusive on inputs that can hide the error.

Run `python3 -m native_adapter.tests.check_global_scalar --pages`
with `RBO_Z3` set for a separate finite check. A Python model enumerates
100 databases for each of 984 comparisons. It checks full evaluation
of predicates before sorting and early or delayed evaluation of a
returned scalar. Ordinary and explicit row verification agreed with
323 proofs, 372 counterexamples and 289 inconclusive results.

### Scalar pages after the optimizer bounds the sort

Compare Initial with `Inline duplicated definitions`. The outer LIMIT
and OFFSET can survive above a sort that now has its own row limit.
On the same captures, `28322469267` returned `UNKNOWN` for all 111
comparisons at both two and 10¹⁸ rows per table.

| SQL suite | Queries | Proved at 2 | Proved at 3 | Proved at 4 | Proved at 10¹⁸ |
|---|---:|---:|---:|---:|---:|
| `keyed-pages` | 48 | 36 | 30 | 24 | 24 |
| `global-pages` | 63 | 30 | — | — | 30 |

Every remaining comparison returned `UNKNOWN` with a guard example.
The [page check](TRUSTED_CORE.md#scalar-timing-and-complete-results)
keeps enough earlier probes to preserve the position of a failing group.
For example, the sixth keyed query reads

```sql
SELECT s.a, (SELECT r.e FROM `/Root/t1` AS r
             WHERE r.b=s.b AND r.a > 0l AND r.a < 3l) AS v
FROM `/Root/t1` AS s WHERE s.a > -2l ORDER BY s.a ASC LIMIT 1 OFFSET 1;
```

Only primary keys 1 and 2 can produce two matches. With three rows,
the second position must contain one of them whenever the lookup fails.
With four rows, keys −1 and 0 can precede both. Give key 0 a different
`b` and the page skips the failure. A producer may still check it.

The two directions agreed with explicit row SMT at two, three and four
rows for the keyed queries and at two for the global queries. Both
directions also agreed at 10¹⁸. A separate mutation grouped duplicate
key and payload pairs before counting them. At two rows, 144 of 192
directed checks across the two proof modes detected a lost error. The
other 48 stayed open. Every witness had the two matching keys, equal
payloads and a failing lookup on the returned row.

To reproduce either suite, use the [correlated lookup commands](#correlated-scalar-lookups-on-a-shared-table)
with `--suite keyed-pages` or `--suite global-pages` and
`p="$work/stages/GeneratedPage-06.sql"`.

### Global scalar comparisons under filters

The `global-gates` suite has 48 queries. Compare Initial with each of
`Inline scalar subplans` and `Inline duplicated definitions`. For example,

```sql
SELECT id AS k FROM `/Root/rhs`
WHERE id > (SELECT x FROM `/Root/rhs` WHERE id > 0l) AND id > 1l
ORDER BY k LIMIT 1 OFFSET 2;
```

Two positive integer primary keys force at least one key above 1.
The sort consumes every qualifying row even when the offset skips them
all. Raising the threshold to 2 lets keys 1 and 2 hide the failure.
Other cases use nullable operands, multiple conditions and reversed
conjuncts.

At each stage, 24 queries prove and 24 stay open at both 2 and 10¹⁸
rows per table. Explicit two-row SMT agrees in both directions. At
`313e512f0c7`, all 48 inline comparisons were unknown at both bounds.
For the later stage, 24 proved at two rows and all 48 exceeded the
construction limit at 10¹⁸.

The [mutation check](native_adapter/tests/check_nullable_scalars.py)
empties the lookup feeding COUNT/MIN. At each stage it detects the lost
error on every required read and leaves all potentially masked reads
open, in both comparison directions.

### Correlated scalar comparisons under filters

The `keyed-gates` suite repeats the check with correlated lookups.
For example, the following filter requires a comparison for at least
one probe in each failing group. The two positive primary keys with
the same `b` cannot both equal 1.

```sql
SELECT s.a AS k FROM `/Root/t1` AS s
WHERE s.a > (SELECT r.e FROM `/Root/t1` AS r
             WHERE r.b = s.b AND r.a > 0l)
  AND s.a > 1l ORDER BY k LIMIT 1 OFFSET 2;
```

Changing the threshold to 2 can hide a failure for keys 1 and 2 even
when another group has a probe above 2. At `90d9142a97d` none of the
48 inline comparisons proved at two or 10¹⁸ rows per table. At both
bounds, 24 now prove and 24 retain an unused-count exclusion. These
results match the later stage after filter pushdown. The
[three-row check](TRUSTED_CORE.md#unread-groups-in-a-correlated-scalar)
shares the parameter tuple between two lookup matches. Four of the
48 inline comparisons use a direct structural proof. The other 44
use at most three rows per table in SMT at the large bound.

For the inline stage, explicit three-row SMT agreed on all 48 queries.
Across both stages and comparison directions, removing the lookup rows
feeding COUNT/MIN gave 96 error witnesses on the required reads and
96 inconclusive results on potentially masked reads. The two-row
checks used keys 1 and 2, both in the same group.

Six paired runs compared the three-row check with keeping both complete
derivations at 10¹⁸. All 48 verdicts agreed in every run. The median
total of Python CPU time and solver user time fell from 6.48 to 4.35
seconds. The five workers alternated the order of the checks by query
and trial. The measurement excludes loading the archives.

### Scalar comparisons inside OR

The separate `scalar-branches` suite tests 48 global and 48 correlated
lookups. It varies the order of the OR branches, nested AND, NOT, NULL
tests and a sorted page with an offset. For example, take a table with
primary key `a` and required key `b`.

```sql
SELECT s.a AS k FROM `/Root/t1` AS s
WHERE s.a = 1l OR s.a > (SELECT r.e FROM `/Root/t1` AS r
                          WHERE r.b = s.b AND r.a > 0l);
```

If two positive keys supply the same lookup group, at most one can
equal 1. The other row must read the checked result. Changing the first
branch to `s.a <= 2l` lets keys 1 and 2 bypass that comparison. The
[read test](TRUSTED_CORE.md#scalar-timing-and-complete-results) checks
all the conditions on one probe at a time.

Comparing Initial with each of `Inline scalar subplans` and
`Inline duplicated definitions` gives 192 comparisons. At `d0e92f1992f`
all 192 were inconclusive. The standalone verifier now proves 48 at
each stage and leaves 48 open at each stage. This split holds at 2,
3, 4 and 10¹⁸ rows per table. Every open report includes a two-row
input with a failing count and no proven read. These additional cases
leave the [original generated suite](#diagnosing-scalar-cardinality-gaps)
and frozen benchmark totals unchanged.

Explicit two-row SMT agreed in both directions. The
[mutation check](native_adapter/tests/check_nullable_scalars.py)
removed the lookup inputs on the checked side. It found 192 missing
errors on required reads and left 192 potentially masked errors open.
As a separate control, negating the final predicate on captures without
a page gave 384 counterexamples across both stages, both directions
and ordinary and explicit evaluation. SQLite reproduced the differing
rows in all 384 cases without encountering a multirow lookup.

### Scalar comparisons inside conditional expressions

The separate `scalar-choices` suite has 96 queries. It covers IF, CASE,
COALESCE and nullable arithmetic with global and correlated lookups,
with and without an ordered page. For example, take primary key `a`
and required column `b`.

```sql
SELECT s.a AS k FROM `/Root/t1` AS s
WHERE IF(s.a > 1l, s.a > (SELECT r.e FROM `/Root/t1` AS r
                           WHERE r.b = s.b AND r.a > 0l), s.b = 2l);
```

If a lookup matches two positive keys, at least one key exceeds 1.
That row must select the comparison and read the failing lookup.
Changing the threshold to 2 lets keys 1 and 2 bypass it together.
The [read test](TRUSTED_CORE.md#scalar-timing-and-complete-results)
requires both branch selection and operand presence on the same row.

At `f062cd7ecff` all 192 comparisons with Initial were inconclusive.
At each of `Inline scalar subplans` and `Inline duplicated definitions`,
48 now prove and 48 remain open at 2, 3, 4 and 10¹⁸ rows per table.
Each open report includes a sample input. These comparisons are
outside the frozen benchmarks.

Explicit two-row SMT agreed in both directions. Removing lookup inputs
on the checked side gave 192 error witnesses and 192 inconclusive
results where a branch or NULL could hide the error. Negating the final
predicate on captures without a page gave 384 counterexamples across
both stages, both directions and ordinary and explicit evaluation.
SQLite reproduced all 384 row differences with single-row or empty
lookups. A separate SQLite check varied the scalar between the two
Int64 extremes on 2,519,040 small input and query combinations. It
found examples where no failing probe changed its predicate for
exactly the 48 open queries. This check tests predicate sensitivity.
It makes no assumption about when YDB raises a cardinality error.

### Boolean scalar filters

The `scalar-booleans` suite has 80 queries with required and nullable
Boolean payloads, global and correlated lookups, and filters using
NOT, AND, OR, COALESCE and IF. For example, take primary key `a` and
required grouping column `b`.

```sql
SELECT s.a AS k FROM `/Root/t1` AS s
WHERE (SELECT r.d FROM `/Root/t1` AS r WHERE r.b = s.b AND r.a > 0l)
   OR s.a = 1l;
```

If a group has two positive keys, at least one key differs from 1.
The corresponding probe must read the checked Boolean. Replacing
`s.a = 1l` with `s.a > 0l` lets both probes skip that read.
The [read check](TRUSTED_CORE.md#scalar-timing-and-complete-results)
also distinguishes a branch returning NULL from one returning TRUE.

At `62e9b640b03` all 160 comparisons with Initial were inconclusive.
At each of `Inline scalar subplans` and `Inline duplicated definitions`,
44 now prove and 36 remain open at 2, 3, 4 and 10¹⁸ rows per table.
At 10¹⁸ the two stages together have 24 structural proofs and 64
proofs using SMT with two or three row slots per table. These queries
are separate from the frozen benchmark corpus.

Explicit two-row SMT agreed in both directions. Removing lookup inputs
on the checked side gave 176 error witnesses and 144 inconclusive results.
Negating the original filter gave 640 counterexamples across both stages,
directions and ordinary and explicit evaluation. SQLite reproduced all
640 row differences. An independent check compared filter acceptance
for TRUE and FALSE on 36,720 databases with two or three rows. Across
2,937,600 database and query combinations it found inputs where every
failing group could go unread for exactly the 36 open queries. The same
check confirmed all 288 reported guard examples. This tests the filter
decision without assuming when the engine enforces scalar cardinality.

For queries 1, 6, 17, 18, 41, 46, 57 and 58 at both stages, checking
all 16 pairs at 10¹⁸ took a mean of 10.65 CPU seconds before and 10.74
after. Two runs per binary on one CPU reversed the binary order on
the second run and included startup for each pair.

Compared with `62e9b640b03`, 15,188 logical reports and 386 physical
captures at three bounds matched field for field. All 2,308 verifier
tests and 61 inspector tests passed.

### Integer scalar filters

The `scalar-integers` suite has 112 queries outside the frozen
benchmarks. It combines global and correlated lookups, required and
nullable integers, 14 predicates and two probe filters. The predicates
cover arithmetic, casts, IN, BETWEEN and IF. For example,

```sql
SELECT s.a AS k FROM `/Root/t1` AS s
WHERE ((SELECT r.e FROM `/Root/t1` AS r
        WHERE r.b = s.b AND r.a > 0l) BETWEEN 8l AND 23l)
  AND s.a != 1l;
```

Two matches have distinct positive primary keys, so at least one of
them passes `s.a != 1l` and must read the scalar. Replacing that filter
with `s.a < 3l` lets keys 3 and 4 skip the read. The
[read check](TRUSTED_CORE.md#scalar-timing-and-complete-results)
also handles a BETWEEN pushed into the lookup before a keyed inner join.

At `c1477ddf65c` none of the 224 comparisons with Initial proved. Four
were unsupported at 10¹⁸. At each of `Inline scalar subplans` and
`Inline duplicated definitions`, 56 now prove and 56 remain open at
2, 3, 4 and 10¹⁸ rows per table. At 10¹⁸ the two stages together have
84 proofs using two SMT row slots per table and 28 using three.
All 448 guard examples have failing groups whose probes can skip the read.

Explicit two-row SMT agreed in both directions. Removing lookup inputs
gave 224 error witnesses and 224 inconclusive checks. Negating the
original predicate on a single row `(a,b,c,d,e) = (2,1,3,0,3)` gave
896 counterexamples across both stages, directions and ordinary and
explicit evaluation. SQLite confirmed the output differences. A separate
SQLite check varied the integer payload on 36,720 small databases. Across
4,112,640 query and database combinations it found examples where every
failing group could go unread for exactly the 56 open queries.

Checking queries 1, 6, 9, 12, 25, 26, 97 and 98 at both stages at 10¹⁸
took a mean of 9.58 CPU seconds before and 10.10 after. Two runs per binary
on one CPU reversed the order on the second run and included startup for
each pair. All 15,188 existing logical reports and 386 physical captures
at three bounds matched the previous commit field for field. All 2,311
verifier tests and 61 inspector tests passed.

### Scalar casts inside filters

The `scalar-cast-reads` suite combines 16 predicates with global and
correlated lookups, required and nullable payloads and two outer
filters. For example,

```sql
SELECT s.a AS k FROM `/Root/t1` AS s
WHERE CAST((SELECT r.f FROM `/Root/t1` AS r
            WHERE r.b = s.b AND r.a > 0l) AS Int32) = 7
  AND s.a != 1l;
```

Two matches have distinct positive primary keys, so at least one must
test the parsed value. With `s.a < 3l` instead, keys 3 and 4 can both
skip the read. The [filter proof](TRUSTED_CORE.md#scalar-timing-and-complete-results)
tests whether changing a typed input can change acceptance. A separate
native query evaluated the 16 predicates on both nullable and required
columns over six rows. All 32 variants both accepted and rejected rows.

Against Initial at each of `Inline scalar subplans` and
`Inline duplicated definitions`, 64 of 128 comparisons proved at
2, 3, 4 and 10¹⁸ rows per table, up from 12 at `c1f337e902d`. Across
both stages, 96 of the large proofs used two SMT row slots and 32 used
three. Every other comparison returned `UNKNOWN`. All 512 guard
examples had a duplicate lookup and no required read of the failing
group. At 10¹⁸ the previous executable rejected 96 comparisons.

Explicit two-row SMT agreed in both directions. Emptying the lookup
before COUNT/MIN produced 256 counterexamples with the expected error
side. The other 256 mutations remained inconclusive when the probe
could skip the read. These generated examples are outside the 886
frozen comparisons.

On one CPU, checking queries 1, 6, 9, 12, 23, 26, 93 and 96 at both
stages at 10¹⁸ took a mean of 11.67 CPU seconds before and 11.93 after.
Two runs per executable reversed the order and included startup for
each pair. All 15,188 earlier logical reports and 386 physical captures
at three bounds matched `c1f337e902d` field for field. All 2,320 verifier
tests and 61 inspector tests passed.

### Several scalar lookups in a SELECT list

The `returned-scalars` suite combines two global or correlated lookups,
an optional repeated call, nullable and required payloads, and an outer
filter. The [proof](TRUSTED_CORE.md#several-scalars-in-one-result-row)
keeps the probe key in each comparison. These 32 generated queries
are separate from the 886 frozen comparisons.

| Initial against captured stage | Proved | Unknown |
|---|---:|---:|
| Inline scalar subplans | 24 | 8 |
| Inline duplicated definitions | 16 | 16 |

Both directions gave these counts at 2, 3, 4 and 10¹⁸ rows per table.
At `875913c0e3f`, all 64 comparisons were inconclusive at two rows.
At 10¹⁸, 48 exceeded the construction limit and 16 were inconclusive.
The new standalone check at 10¹⁸ used structural proofs on 24 pairs,
two SMT slots per table on 12 and three slots on four. Each unresolved
comparison included two rows and the exact unused checks.

In query 11, only rows with `a < 1` request either scalar. The first
lookup reads positive keys with the same `b`. At inlining the lookup
groups come from the surviving outer keys. At the later stage, the
lookup groups all matching inner rows. The [native replay](FINDINGS.md#multiple-scalar-lookups-on-the-probe-table)
checks what happens when two inner rows share a key absent from the probe.

Explicit two-row SMT agreed in both directions. Emptying the checked
lookups gave 80 counterexamples with the expected error side and 48
inconclusive comparisons where the failure could be hidden. All 15,188
previous logical reports and 386 physical captures at three bounds
matched the earlier executable. All 2,329 verifier tests and 61 inspector
tests passed.

For queries 1, 4, 9, 12, 17, 20, 25 and 28 at both stages, checking
the 16 pairs at two rows took a mean of 11.14 CPU seconds before and
10.95 after. Two runs per binary on one CPU reversed the order and
included startup for each pair.

#### Initial to routed Final

The [physical check](TRUSTED_CORE.md#multiple-returned-scalars-in-a-physical-plan)
decided all 32 queries at 2, 3 and 10¹⁸ rows per table. All 16 queries
without an outer filter proved. The other 16 gave counterexamples on
the Final side. Each large-bound witness used two rows and reproduced
the [same scalar cardinality error](FINDINGS.md#multiple-scalar-lookups-on-the-probe-table)
in local execution. These are additional generated cases, outside the
386 frozen physical captures.

Explicit two-row SMT agreed with all 16 structural proofs. Changing
40 predicates, 20 join keys and 16 output expressions produced 76
counterexamples. Removing evidence for one block join in each of 40
controls gave `UNKNOWN`. Eight cases require a fresh capture because
the earlier exporter stopped at a projection above a partitioned group.
All 15,188 logical reports and 386 physical captures at three bounds
matched `a7a2ef5d7f1`. All 2,333 verifier tests and 61 inspector tests
passed.

### Replaying the scalar suites

From the repository root with `RBO_Z3` set, choose `nullable-scalars`,
`scalar-predicates`, `scalar-types`, `global-pages`, `global-gates`, `keyed-gates`,
`scalar-branches`, `scalar-booleans`, `scalar-integers`, `scalar-cast-reads`, `returned-scalars`
or `scalar-choices`.
For the later stage replace `Inline scalar subplans` with
`Inline duplicated definitions` when capturing a filter suite or `returned-scalars`.

```bash
v=ydb/core/kqp/opt/rbo/verification
balance ./ya make --build relwithdebinfo -DRBO_LOW_MEMORY_LINK=yes "$v/prefix_capture/bin"
suite=scalar-types
work=$(mktemp -d)
python3 "$v/tools/regression_inputs.py" "$work" --suite "$suite"
"$v/prefix_capture/bin/kqp_rbo_prefix_capture" --schema "$work/schema.sql" \
  --query-dir "$work/queries" --query-mode generic --native-structure \
  --rbo-stop-after-stage 'Inline scalar subplans' --rbo-transformation-prefix-output "$work/inline"
PYTHONPATH="$v" python3 -m native_adapter.tests.check_nullable_scalars "$work/inline" --solver "$RBO_Z3" --suite "$suite"
```

For `suite=returned-scalars`, capture the routed results and check
query 11 offline with the standalone verifier.

```bash
balance ./ya make --build relwithdebinfo "$v/bin"
"$v/prefix_capture/bin/kqp_rbo_prefix_capture" --schema "$work/schema.sql" \
  --query-dir "$work/queries" --query-mode generic --native-structure \
  --rbo-final --rbo-transformation-prefix-output "$work/final"
"$v/bin/kqp_rbo_verify" --native-endpoint \
  --capture "$work/final/GeneratedReturned-11.sql/attempt.json" \
  --row-bounds 2 3 1000000000000000000 --solver "$RBO_Z3"
```

### Remaining logical inputs

| Open logical inputs at 10¹⁸ rows | Event ordinals | What remains to check |
|---|---|---|
| Aggregation 10 and 62 | 2, 8 each | Three distinct integers admit two rounded means. Each verdict includes the input rows and both reductions. |
| Decorrelation 66 | 2 | The scalar count check can fail even with an empty probe. |
| Decorrelation 67, 68 and 69 | 5 for 67, 7 each for 68 and 69 | Removing the domain can create a failing group for an unrequested key. |

All four AVG comparisons proved at two rows with the explicit row model.
At 10¹⁸ rows the [rounding examples](native_adapter/README.md#understanding-an-avg-rounding-example)
use 1, 5 and 2⁵³. All four prove under either of two extra conditions.
Use `verify-avg-inputs` to see the required stable means, or add
`--integer-range /Root/t1.a=0..100000000` and the same restriction on
`/Root/t1.b` for query 10 or `/Root/t1.c` for query 62. These conditions
are absent from the unrestricted totals.

**After logical optimization.** Compared with `962c7cb109b`, fifteen
additional comparisons proved at both bounds. Ten are full-or-empty
column ranges in UdfConstantFold 01 and 05, events 8–12. Two cover
packing and assigning a join beneath SUM in Aggregation 17, events
8–9. Three check a scalar guard after selecting one ROW_NUMBER in
Decorrelation 63 event 15 and 64 events 20–21.

Another thirteen comparisons moved from explicit SMT at two rows to
a structural proof at both bounds. Eleven digest queries (variant 03,
event 8) compare identical required calls. Decorrelation 49 event 10
complements an integer comparison. SubqueryInProjection 06 event 42
prunes a global count whose outputs are unused. This case also passed
explicit three-row SMT. All 28 new large-bound proofs passed
`--explicit-rows` at two rows. In separate copies, flipping the range
test, changing SUM to MIN, selecting zero positions, grouping the count
or shifting a filter threshold gave 28 two-row counterexamples. These deliberate edits are
separate from the mutation suite below.

| Open post-logical comparison | Events | Remaining issue |
|---|---|---|
| Decorrelation 67, 68, 69 | 12, 14, 14 respectively | Multiple rows per key can trigger the scalar COUNT guard. All three prove at one row. |
| JsonValueDistinct 01 | 8 | The [native replay](FINDINGS.md#json_value-can-change-distinct-results-on-columnshard-subcolumns) finds different strings on subcolumns. The capture leaves the storage accessor unspecified. |

### Checking JSON storage projections

The `json-reads` suite contains seven existing RBO queries and three
generated controls. At two and 10¹⁸ rows per table, all ten initial
comparisons through Inline duplicated definitions proved equivalent.
The query returning the original document kept scalar extraction throughout
and proved equivalent through Physical rewrites I and Final at both bounds.
For the other nine queries, both later comparisons reached SMT and returned
`UNKNOWN` at both bounds. The two extractors remain independent.

The [focused test](native_adapter/tests/check_json_reads.py) disables
structural reductions and uses two row slots with exactly one present.
The row has `a=1`, `b=11`, `timestamp=3000001` in microseconds, one
document with a numeric member equal to 10000000001 and a NULL second
document. The selected field is `jsonDoc1` for the two [cast queries](FINDINGS.md#the-difference-can-survive-a-cast-to-double)
and `jsonDoc` for the other seven. The test binds only the selected
member extraction and any corresponding Double conversion to measured
results. Across the 18 logical and physical comparisons, Z3 admitted
disagreement and ruled out agreement with the subcolumn values. Using
the scalar value on both sides allowed agreement in all 18 controls.
The separate live-document query passed both explicit checks.

Capture once from the repository root. The helper uses a local test cluster
for plan capture only. Set `RBO_Z3` to the absolute path of the solver.

```bash
v=ydb/core/kqp/opt/rbo/verification
balance ./ya make --build relwithdebinfo -DRBO_LOW_MEMORY_LINK=yes "$v/prefix_capture/bin" "$v/json_replay"
work=$(mktemp -d)
python3 "$v/tools/regression_inputs.py" "$work" --suite json-reads
capture=("$v/prefix_capture/bin/kqp_rbo_prefix_capture" --schema "$work/schema.sql"
         --query-dir "$work/queries" --query-mode generic --native-structure)
"${capture[@]}" --rbo-stop-after-stage 'Inline duplicated definitions' --rbo-transformation-prefix-output "$work/stages"
"${capture[@]}" --rbo-stop-after-stage 'Physical rewrites I' --rbo-transformation-prefix-output "$work/push"
"${capture[@]}" --rbo-final --rbo-transformation-prefix-output "$work/final"
```

Repeat the focused check offline. The optional output directory contains
54 standalone SMT files. Only `subcolumn-agreement.smt2` should be UNSAT.

```bash
PYTHONPATH="$v" python3 -m native_adapter.tests.check_json_reads "$work/push" "$work/final" \
  --solver "$RBO_Z3" --replay "$v/json_replay/kqp_rbo_json_replay" --emit-directory "$work/formulas"
```

JsonValueDistinct 01 event 8 returns `UNKNOWN` at both bounds.
The [one-row check](TRUSTED_CORE.md#one-row-smt-for-distinct-and-limit)
gets past the previous construction limit at 10¹⁸ rows. The native
adapter now returns concrete rows under the explicit assumption that
the storage projection uses the subcolumn accessor. The original
capture does not identify which accessor handles the data.

On 40 static member paths the standalone command checked both rewrite
directions at zero, one, two and 10¹⁸ rows, both directions with two
explicit rows and a control with a different path. The 440 results
included 80 empty-input proofs and 240 conditional examples. Both
subcolumn formats matched the predicted strings in all 80 native
one- and two-row batches. The YQL parser rejected `$._`, which the old
verifier had accepted. Both tools accept the quoted version `$."_"`.

We also built the complete SMT comparison with structural reductions
disabled for each direction, member and batch size. We pinned the
input rows and constrained both function applications to their measured
results. All 160 comparisons admitted a mismatch and ruled out agreement.
With the scalar results on both sides, all 160 admitted agreement and
ruled out a mismatch. This checks both plan roots under the two hypotheses.

An independent enumeration tested the example generator on 9,216
combinations of column types, nullability, unique keys, integer ranges,
functional dependencies, per-key limits and table caps. It checked the
returned values directly. There were 1,096 two-row and 3,512 one-row
examples. The other 4,608 cases excluded every input row.

### Additional one-row checks and open scalar comparisons

The 144 integer filter pairs used six combinations of
projection, grouping, DISTINCT and LIMIT. At 10¹⁸ rows the reduction
proved 72 and found 72 single-row counterexamples. Explicit SMT at two
and three rows agreed in every case. Seven digest mutations also have
one-row witnesses now. The explicit two-row check detected all seven.

The three post-logical Decorrelation cases now return `UNKNOWN` at both
bounds. Each example has an empty outer table and two lookup rows for
the same key. Both plans agree when no unused group can fail the check.
They also agree under each [fixed timing assumption](native_adapter/README.md#checking-when-a-logical-rewrite-demands-a-scalar).
Whether join assignment preserves the time of the check remains open.

Explicit SMT compared errors and successful bags below the matching
terminal sorts at two, three and four rows. All 18 comparisons passed
across the three queries and two timings. Changing the attachment key
from `t1.b` to `t1.c` gave 18 counterexamples. Under producer timing
both plans succeeded with different results. At both two and 10¹⁸ rows
the conditional command found a counterexample for each changed join
under each timing. These diagnostic results are separate from the totals
above.

With `--max-key-rows /Root/t2:b=1`, all three ordinary comparisons proved
at both bounds. Explicit two-row SMT confirmed all three. Restricting
`t2.c` instead left all three unknown at both bounds.

The [terminal sort argument](TRUSTED_CORE.md#unstaged-cbo-joins) closed
four post-logical comparisons at both bounds without per-key row caps.
Aggregation 67 event 11 takes the first 100 rows ordered by `t1.b`.
SubqueryInProjection 02 events 17, 18 and 21 sort by `t1.c`.
Different visible rows can tie. On both sides a separate sort can
produce every legal peer order from the same bag of joined results.

Explicit two-row SMT confirmed all four proofs. Reversing the sort in
each after-plan or changing a join key gave eight counterexamples in
both the ordinary and explicit checks. For the reversed Aggregation 67
sort, [comparing the two order predicates](TRUSTED_CORE.md#comparing-different-sort-keys)
took 1.19 seconds and the full sort evaluation took 24.78 seconds in
one parallel run. These times describe this input and machine.
All 28 results for the originals and altered plans matched the standalone
binary. The deliberate changes are separate from the totals above.

An additional 100 generated comparisons used a left semi join, five
orderings on two fields including a nullable payload, and either a full
sort or a prefix of zero, one or two rows. At two rows the ordinary
and explicit paths both proved 40 cases and found 60 counterexamples.
The zero prefix hid all order differences. The standalone executable
matched the source command on all 200 JSON verdicts.

The [generated query set](#generated-query-checks) used 20 workers at
two rows. A separate pass with nine workers checked the same pairs at 10¹⁸ rows.
Both used a 10-second solver deadline. Each family has 384 inputs.

| Generated logical results | Proofs at 2 rows | Proofs at 10¹⁸ rows | New large-bound proofs since `734fa37c5fd` |
|---|---:|---:|---:|
| Correlated aggregate | 384 | 384 | 0 |
| Grouped aggregate | 384 | 384 | 216 |
| Membership | 384 | 384 | 120 |
| Outer join | 352 | 352 | 200 |
| Scalar subquery | 288 | 288 | 256 |
| Ordered limit | 352 | 352 | 100 |
| **Combined** | **2,144** | **2,144** | **892** |

Each of the 892 new structural proofs also passed the explicit two-row
SMT comparison with structural proofs disabled. The two checks share
the native adapter and scalar model. A small-bound cross-check can
expose an incorrect rewrite but cannot establish the large-bound result.
See the [proof obligations](TRUSTED_CORE.md#auditing-predicate-and-lookup-proofs).

The other 160 pairs retain their original contract. The 96 scalar
lookups return `UNKNOWN` at both bounds. Each result includes a
two-row input that triggers the guard. The [conditional checks](#diagnosing-scalar-cardinality-gaps)
describe how to test the missing uniqueness premise. The remaining 64
pairs narrow an optional ID to required, 32 in outer joins and 32 in
ordered limits. The primary verdict stays `SCHEMA_MISMATCH`, so the
comparison command exits 1. All 64 have a separate proof at both bounds
after restoring the optional wrapper. A [native replay](FINDINGS.md#outer-join-output-nullability)
confirmed that result metadata can change even on an empty answer.

The [stage release](#offline-stage-release) reproduced the verdicts, proof
methods and witnesses of all 4,302 checks at `4db038f5c37`. Only the
`guard_example` field changed, on 24 records across bounds. At two rows
878/886 intermediate comparisons
proved and the TPC-DS Q6, Q14 result 2 and Q54 success-versus-error
witnesses matched the previous run. Five checks remained unknown. Four involve scalar
cardinality in those same three queries. Q17 reaches the integral AVG
rounding exclusion. Whole logical results gave
385/389 proofs at two rows and 372/389 at 10¹⁸. These counts cover the
captured plans and the [stated model](contracts/THEOREM.md). Queries
that stopped before new RBO are outside this workload.

The 886 comparisons cover 160 distinct query IDs. A query counts as
fully proved here only when **every captured intermediate comparison**
proved at two rows. A counterexample is a decision against equivalence.

| Frozen workload | Queries fully proved | Comparisons proved | Counterexamples | Unknown |
|---|---:|---:|---:|---:|
| TPC-H | 22 / 22 | 120 / 120 | 0 | 0 |
| TPC-DS | 95 / 99 | 641 / 649 | 3 | 5 |
| ClickBench | 39 / 39 | 117 / 117 | 0 | 0 |
| **Combined** | **156 / 160** | **878 / 886** | **3** | **5** |

The [mutation check](offline/README.md#test-the-verifier-with-deliberate-mistakes)
ran separately on each adjacent suite with `--per-kind 5 --timeout-ms 90000`.
All 26 known broken cases produced replayable witnesses and the four
equivalent controls proved. On 56 deliberate edits to captured plans,
37 witnesses replayed and 19 edits proved equivalent at two rows. The
explicit row cross-check uses the same scalar encoder, so these checks
cannot detect a scalar semantics error common to both paths.

| Recorded time per logical comparison | Workers | Median | 95th percentile |
|---|---:|---:|---:|
| Adjacent, 2 rows | 20 | 0.415 s | 0.698 s |
| Adjacent, 10¹⁸ rows | 20 | 0.414 s | 0.655 s |
| Generated, 2 rows | 20 | 0.521 s | 0.701 s |

The sweeps ran alongside other tests and compilation. The process times
include Python startup and exclude capture, one-time cache preparation
and reporting. A separate serial check alternated
`734fa37c5fd` and `189bd1c75f8` on 30 of the newly proved large-bound
pairs, measuring both at **two rows**. It took five evenly spaced cases
from each of six groups sorted by capture ID. The groups were grouped
aggregate, scalar, membership, ordered limit, FULL JOIN and other outer
joins. All 30 changed from SMT to structural proofs. Median time fell
from 0.806 s to 0.613 s and total time from 26.03 s to 21.09 s.
This sample measures cases affected by the new rules. Timings depend
on the machine and concurrent work.

To check the [separation of observation equality from solver shortcuts](TRUSTED_CORE.md#following-an-explicit-comparison),
the same inputs ran at `dd74a11ee0a` and `5e060ad6b8b`. All 15,596 JSON
verdicts matched field by field, including the examples and witnesses.
This covers 4,302 release records, 3,343 adjacent comparisons at two
bounds and 2,304 generated pairs at two bounds. The extra assumption
checks and mutation runs also matched.

### Checking both rewrite directions

The verifier can now match an expansion on either side of a logical
comparison. The [admission check](TRUSTED_CORE.md#where-to-add-a-structural-proof)
keeps the original query's observation fixed. To repeat a reverse check,
exchange only the two plan files.

```bash
bin/kqp_rbo_verify --native after.json before.json --observation initial.json \
  --row-bounds 2 1000000000000000000 --solver "$solver" --search-scalar-witness
```

At `3f34a2f57ee`, 1,064 logical pairs with a structural proof at two rows
lost that proof when reversed. Some still proved through row evaluation.
The table counts **only those pairs**. These checks are separate from the
forward regression totals. The explicit column disables plan shortcuts
with `--explicit-rows --rows 2`.

| Reversed pairs | Pairs | Proved at 2 | Proved at 10¹⁸ | Explicit SMT proofs at 2 |
|---|---:|---:|---:|---:|
| Frozen rewrites | 23 | 23 | 22 | 15 |
| Whole logical plans | 10 | 10 | 10 | 5 |
| Additional regression suites | 71 | 71 | 71 | 70 |
| Generated cases | 960 | 960 | 960 | 960 |
| **Total** | **1,064** | **1,064** | **1,063** | **1,050** |

With 4.5 seconds of solver time the explicit check confirmed 1,040
proofs. Retrying all 24 open cases at 45 seconds added ten proofs.
Nine ran out of solver time and five reached a scalar cardinality guard.
There were no conflicting witnesses. Both paths share the scalar encoder.
In eight separate controls the five open frozen comparisons stayed open
and the three error witnesses now identified the failure on the second
side, as expected.

The sole large-bound gap above is TPC-DS Q54 Logical Rewrites I, where
Decimal SUM order independence is unproved. In the separate Q54 scalar
inlining control, only the unexpanded plan exposes the calendar lookup.
Either plan can now suggest a sufficient restriction. All four suggestions
across the two bounds replayed on the reversed pair. The unrestricted
verdict stayed `UNKNOWN`.

For the first two rows of the table, five workers ran the two standalone
binaries once each per pair, alternating which ran first. Each command
checked both bounds and included solver CPU time. The previous binary
proved 29 of 33 at two rows and none at 10¹⁸. The new one proved 33 and
32. Median CPU time fell from 4.657 to 0.980 seconds and total CPU time
from 195.74 to 37.57 seconds. All 33 used less CPU. This sample selects
cases that previously missed a structural proof.

### Observed logical expressions

The 886 frozen, 389 whole-plan, 2,097 logical regression and 2,304
generated comparisons contained 7,371 distinct before or after archives
by SHA-256. At `6798b77d8c0` the adapter lowered every archive. The
[expression inventory](native_adapter/inventory.py) saw 15 operator
kinds and 84 callable names. Counting each name with its argument and
result annotations gives 9,237 signatures, including 39 with missing
annotations. The inventory excludes the original translation and table
declarations.

* The scalar dispatcher interpreted 9,107 signatures at least once.
* It represented 14 as opaque calls, covering Digest functions,
  JsonValue and SafeCast.
* The remaining 116 had no separate scalar dispatch. These include type
  descriptors and calls consumed by larger patterns.

These counts measure translation of the captured plans. They leave open
the behavior of unfamiliar overloads, failure modes and new plan shapes.
See the [pure UDF contract](native_adapter/README.md#check-a-new-pure-udf)
before making assumptions about a new call.

### Logical AS_TABLE queries

Run `python3 tools/regression_inputs.py "$inputs" --suite table-parameters`
and capture through `Inline duplicated definitions` in generic mode.
The three [AsTable queries](../../../ut/rbo/basic/kqp_rbo_yql_basic_ut.cpp)
and 97 generated inputs include repeated and independent parameters,
joins with a stored table, grouped and windowed aggregates, filters,
unions and 19 scalar field types. They use the existing native archives.
The old C++ snapshot rejection for parameter sources can still appear
in `attempt.json`. Use the native structures for the offline check.

All 100 Initial-to-stage pairs proved in both directions at two and
10¹⁸ rows per input. The [row list bound](native_adapter/README.md#row-list-parameters)
is independent of the number of times a parameter is used.
At two explicit rows, SMT also proved all 200 directed comparisons
without a text cap. The three queries appending `"!"` can exceed the
string size limit. On each present row the row evaluator checks whether
the [required result](TRUSTED_CORE.md#concatenation-in-a-logical-result)
would overflow. Both plans fail on the same inputs. The ordinary
structural proof keeps the same concatenation at the same point in both plans.

For 32 pairs of different queries, checking both directions in ordinary
and explicit mode gave 92 counterexamples, 20 proofs and 16 schema
mismatches. The schema checks distinguish `id` from `p.id`. Matching
the output aliases exposed changes in self-join multiplicity. Replaying
all 43 distinct query and input combinations from the 92 counterexamples
as typed parameters in `kqprun` with new RBO enabled and optimizer fallback disabled
confirmed the differing result bags. These are deliberate controls.

For one reproducible control, set `captures` to the capture directory
for this suite and compare `SELECT id` with `SELECT DISTINCT id`.
The verifier proves equivalence for one list element. At two elements
it returns a list with two equal IDs under `witness["AS_TABLE($param)"]`.

```bash
before="$captures/GeneratedTableParameter-17.sql/native-structure-1.json"
after="$captures/GeneratedTableParameter-10.sql/native-structure-1.json"
bin/kqp_rbo_verify --native "$before" "$after" --observation "$before" \
  --row-bounds 1 2 --solver "$solver"
```

### Unicode and string predicates

The [OLAP test](../../../ut/rbo/olap/kqp_rbo_olap_ut.cpp) uses
`Unicode::GetLength`, `Unicode::Substring`, `Unicode::ReplaceAll` and
`String::Contains` in a filter below DISTINCT. The [generator](tools/regression_inputs.py)
also projects 24 expressions on a required and an optional column.
These 49 queries are separate from the frozen benchmark counts.

At `c00c38032ea`, two queries proved and 47 failed to load. After
adding [Unicode support](TRUSTED_CORE.md#unicode-text), all 49 proved
in both directions at 1, 2, 10 and 10¹⁸ rows per table. Explicit SMT
agreed at one and two rows. All 196 deliberate changes across both
directions and both small bounds gave counterexamples.

For the OLAP control, change `END IN ('c')` to `END IN ('s')`. On the
one-row input `(D, S, V) = ('l', 'm', 'm')` the original returns
`'m'` and the changed query returns no rows. KQP reproduced all four
examples with OLAP pushdown disabled because the test ColumnShard
lacked the Unicode module. This checks logical evaluation only.
For the generated cases, add one to the length, negate a predicate
or invert the filter on D. Evaluating the expressions and filters
in KQP on each distinct witness row reproduced all 192 differences
after applying the original ordering.

From the repository root, capture the plans once and replay a pair
offline. Add `--rows 2 --explicit-rows` in place of `--row-bounds ...`
to check the small bounds independently.

```bash
v=ydb/core/kqp/opt/rbo/verification
work=$(mktemp -d)
python3 "$v/tools/regression_inputs.py" "$work" --suite unicode
"$v/prefix_capture/bin/kqp_rbo_prefix_capture" --schema "$work/schema.sql" \
  --query-dir "$work/queries" --query-mode generic --native-structure \
  --rbo-stop-after-stage 'Inline duplicated definitions' --rbo-transformation-prefix-output "$work/stages"
p="$work/stages/OlapFilterPeephole-01.sql"
"$v/bin/kqp_rbo_verify" --native "$p/native-structure-0.json" "$p/native-structure-1.json" \
  --observation "$p/native-structure-0.json" --solver "$RBO_Z3" --row-bounds 1 2 10 1000000000000000000
```

### OLAP predicate pushdown

The [fixture generator](tools/regression_inputs.py) takes all 93 active
predicates from the new RBO [PredicatePushdown test](../../../ut/rbo/olap/kqp_rbo_olap_ut.cpp).
It uses the column types and primary key from [THelper](../../../../testlib/cs_helper.h)
on an ordinary column table partitioned by timestamp. The original C++
fixture uses a table store, sparse columns and custom sharding. This run
uses generic query capture and the default optimizer settings apart from
the pushdown pragma. It is separate from the 160 frozen queries.

Before the [adapter changes](TRUSTED_CORE.md#tuple-comparisons-and-columnshard-filters)
62 initial plans and 31 pushed plans loaded. All 93 now prove at 1, 2,
10 and 10¹⁸ rows per table. Checks cover Initial through Physical rewrites I,
the same stage with pushdown disabled versus enabled, and Initial through
Final. Explicit SMT agreed at one and two rows.

```bash
v=ydb/core/kqp/opt/rbo/verification
work=$(mktemp -d)
python3 "$v/tools/regression_inputs.py" "$work" --suite olap-predicates
"$v/prefix_capture/bin/kqp_rbo_prefix_capture" --schema "$work/schema.sql" \
  --query-dir "$work/queries" --query-mode generic --native-structure \
  --rbo-stop-after-stage 'Physical rewrites I' --rbo-transformation-prefix-output "$work/stages"
p="$work/stages/PredicatePushdown-19.sql"
"$v/bin/kqp_rbo_verify" --native "$p/native-structure-0.json" "$p/native-structure-1.json" \
  --observation "$p/native-structure-0.json" --solver "$RBO_Z3" --row-bounds 1 2 10 1000000000000000000
```

For controls use `olap-predicates-off` and `olap-predicates-not` in fresh
directories. The latter negates each predicate. Comparing the original
and negated initial plans in both directions at one and two rows gave
372 witnesses. KQP reproduced all 372 differences. The replay combined
witness rows using distinct timestamps while preserving the timestamp
comparison. It also tried NULLs, embedded NULs, Unicode, Int32 extremes
and 16,777,217, the first positive integer beyond the consecutive
binary32 range. Pushdown on and off agreed on 33,168 row checks.

Eight deliberate changes to storage expressions tested tuple boundary
and NULL handling, addition, absolute value, XOR, timestamp inclusion,
Float subtraction and case sensitivity. The standalone verifier found
a one-row witness for each. KQP reproduced all eight differences on
the corresponding SQL predicates with pushdown both enabled and disabled.
For example, `level = 0` distinguishes `level - 2.f >= 1.` from
`level + 2.f >= 1.`, and `uid = 'uid002'` distinguishes
`LIKE 'UID%002'` from `ILIKE 'UID%002'`.

KQP also agreed with the [compiled pattern](TRUSTED_CORE.md#compiled-like-and-ilike)
and [Float](TRUSTED_CORE.md#mixed-floating-predicates) rules on 16,256
row checks across 127 inputs, 48 pattern predicates and 16 arithmetic
predicates in both pushdown modes. These controls are separate from
the optimizer findings.

### OLAP date and time predicates

The [date fixture](../../../ut/rbo/olap/kqp_rbo_olap_ut.cpp) contains
28 general predicates and 36 block predicates in
`PredicatePushdown_Datetime_QS`. Three occur in both groups. The
[generator](tools/regression_inputs.py) preserves the 64 positions.
Its additional 146 queries mix ordinary and extended instants, compare
instants at different resolutions, subtract them and shift them by
ordinary and extended durations.

```bash
v=ydb/core/kqp/opt/rbo/verification
work=$(mktemp -d)
for suite in olap-datetime olap-datetime-off olap-datetime-not olap-datetime-generated
do
  python3 "$v/tools/regression_inputs.py" "$work/$suite" --suite "$suite"
done
```

Use the [predicate pushdown commands](#olap-predicate-pushdown) above
with each suite directory. Use `--rbo-final` in place of
`--rbo-stop-after-stage 'Physical rewrites I'` for routed final plans.
All 64 fixture cases and 146 generated queries proved from Initial
through Physical rewrites I and from Initial through Final at 1, 2, 10
and 10¹⁸ rows per table. Explicit SMT agreed at one and two rows.

Negating the predicate distinguished 62 of 64 fixture cases.
Cases 25 and 26 compare a tuple against a date-only string cast to
`Datetime` or `Datetime64`. Both parsers require a time component.
The first tuple comparison is unknown, so both filters reject every
row. The verifier proved these two equivalences. KQP reproduced all
496 differences across both comparison directions, two explicit bounds
and both Initial and pushed negated plans. Replay assigned distinct
keys while preserving the comparison with 3. Both pushdown settings
gave the same answers.

With 96 generated rows including NULLs, instants around the epoch,
minimum and maximum instants and both extreme durations, KQP agreed
with the [model](TRUSTED_CORE.md#extended-dates-and-durations) on
52,608 row checks. The runtime queries selected IDs for each original,
negated and generated predicate with pushdown enabled and disabled.
These checks are separate from the frozen benchmark corpus.

### Regular expressions

The [regexp suite](tools/regression_inputs.py) includes 12 valid queries
and one invalid pattern from [PredicatePushdown_Regexp](../../../ut/rbo/olap/kqp_rbo_olap_ut.cpp).
It also generates 68 queries from 17 patterns, two column types and
two matching modes. These checks are outside the frozen benchmark totals.

All 80 valid cases proved in both directions through `Physical rewrites I`.
Each initial plan also proved against its final execution plan. The bounds
were 1, 2, 10 and 10¹⁸ rows per table. Explicit SMT agreed at one and two
rows. The original run left the [invalid pattern](FINDINGS.md#regexp-pushdown-can-hide-a-compilation-error)
unsupported. On main `32979253d20` it proves on the empty table and gives
a counterexample from one row with the [default kernel settings](TRUSTED_CORE.md#filter-initialization-and-yql-versions).

Capture once, then run the verifier offline. For the endpoint check,
replace `--rbo-stop-after-stage 'Physical rewrites I'` with `--rbo-final`,
use a fresh output directory and pass `--native-endpoint` without
`--observation`.

```bash
v=ydb/core/kqp/opt/rbo/verification
work=$(mktemp -d)
python3 "$v/tools/regression_inputs.py" "$work" --suite regexp
"$v/prefix_capture/bin/kqp_rbo_prefix_capture" --schema "$work/schema.sql" \
  --query-dir "$work/queries" --query-mode generic --native-structure \
  --rbo-stop-after-stage 'Physical rewrites I' --rbo-transformation-prefix-output "$work/stages"
p="$work/stages/PredicatePushdown_Regexp-01.sql"
"$v/bin/kqp_rbo_verify" --native "$p/native-structure-0.json" "$p/native-structure-1.json" \
  --observation "$p/native-structure-0.json" --solver "$RBO_Z3" --row-bounds 1 2 10 1000000000000000000
```

For negative controls, negate each valid filter or switch between
substring search and full match on the generated cases. Check both
directions with explicit SMT at one and two rows. Negation produced
320 witnesses. Switching modes produced 120 witnesses and 16 proofs
for patterns anchored at both ends. KQP on `262f96a9c21` reproduced all
440 differences by executing both filters on the witness rows and
comparing the returned IDs. See the [proof rules](TRUSTED_CORE.md#regular-expressions).

### Simple ASCII ILIKE

Two [fixture suites](tools/regression_inputs.py) exercise 46 new RBO
queries outside the frozen counts. `ilike` takes 18 predicates from
[PredicatePushdown_SimpleAsciiILike](../../../ut/rbo/olap/kqp_rbo_olap_ut.cpp).
`ilike-indexed` takes 28 queries from
[SimpleILikeSameAsOldOptimizer](../../../ut/rbo/olap/olap_json_ilike_ut.cpp),
including the fast containment kernel. Before [ASCII predicate support](TRUSTED_CORE.md#simple-ascii-ilike)
all 46 failed to load.

All 46 proved through `Inline duplicated definitions` and `Physical rewrites I`
in both directions. Each initial plan also proved against its final execution
plan. The bounds were 1, 2, 10 and 10¹⁸ rows per table. Explicit SMT agreed
at one and two rows.

Generate and capture once, then run the last command offline. For the other
suite use `ilike` and `PredicatePushdown_SimpleAsciiILike-01.sql`.

```bash
v=ydb/core/kqp/opt/rbo/verification
work=$(mktemp -d)
python3 "$v/tools/regression_inputs.py" "$work" --suite ilike-indexed
"$v/prefix_capture/bin/kqp_rbo_prefix_capture" --schema "$work/schema.sql" \
  --query-dir "$work/queries" --query-mode generic --native-structure \
  --rbo-final --rbo-transformation-prefix-output "$work/final"
p="$work/final/SimpleILikeSameAsOldOptimizer-01.sql"
"$v/bin/kqp_rbo_verify" --native-endpoint "$p/native-structure-0.json" "$p/native-structure-1.json" \
  --solver "$RBO_Z3" --row-bounds 1 2 10 1000000000000000000
```

In the first control, toggle `NOT` on each predicate. All 184 comparisons
at one and two rows in both directions produced witnesses. KQP reproduced
the different results on the concrete tables. In particular, a NULL input
matches `NOT ILIKE '%foo%'` under this YQL optimization.

In the second control, switch a prefix to a suffix, a suffix or substring
to a prefix, and equality to a substring. Keep the text and negation.
Without additional literal examples all 184 comparisons stayed unknown.
With them all produced counterexamples. KQP confirmed the differences by
running both filters over the combined witness rows and comparing the IDs
for each witness. The filters never inspect the reassigned IDs.

### UTC and interval expressions

Generate the two suites in separate empty directories. Capture through
`Logical rewrites II` in generic mode. From this directory use

```bash
python3 tools/regression_inputs.py "$inputs/utc" --suite temporal
python3 tools/regression_inputs.py "$inputs/periods" --suite temporal-periods
```

The [UTC model](TRUSTED_CORE.md#utc-dates-and-intervals) covers all 186
calendar, clock, cast and interval examples and 30 period boundaries.
Each generated query projects the tested expression over a filtered
column table. These counts are separate from the frozen benchmarks.

| Standalone comparison in both directions | Proofs | Counterexamples |
|---|---:|---:|
| Automatic at 1, 2, 3, 10 and 10¹⁸ rows | 2,160 | 0 |
| Explicit SMT at 1 and 2 rows | 864 | 0 |
| 90 deliberate expression changes at 1 row | 0 | 180 |

With the capture directory in `periods`, compare the first two
projections to reproduce one control. They return the start of the
year and the start of the quarter for a nullable Date.
For example, the solver chose 2103-07-01 on one run. The two
projections returned midnight GMT on 2103-01-01 and 2103-07-01.

```bash
before="$periods/GeneratedPeriod-01.sql/native-structure-0.json"
after="$periods/GeneratedPeriod-02.sql/native-structure-1.json"
bin/kqp_rbo_verify --native "$before" "$after" --observation "$before" \
  --explicit-rows --rows 1 --solver "$solver"
```

All 180 witness inputs distinguished the two expressions in KQP with
new RBO enabled and optimizer fallback disabled. Separately, 201
expressions on 141 rows matched all 28,341 native results, including
NULL, overflow, subsecond precision and the GMT zone. For each of the
49,673 valid UTC dates we compared seven fields and five period
boundaries with Python's Gregorian calendar, including its ISO week
calculation. All 596,076 values agreed.

### Scalar cast matrix

Run `python3 tools/regression_inputs.py "$inputs" --suite scalar-casts`
and capture through `Logical rewrites II` in generic mode. From this
directory, pass the directory containing the `GeneratedCast-*.sql`
capture directories to the [replay](native_adapter/tests/check_scalar_casts.py).

```bash
PYTHONPATH=. python3 native_adapter/tests/check_scalar_casts.py "$captures" --solver "$RBO_Z3"
```

The initial survey tried 140 nonidentity source and destination pairs.
SQL translation rejected 28 before new RBO. For each of the 112 accepted
pairs the generator projects a nullable column, projects a required
column and tests for NULL in a filter. The standalone verifier at
`0315d276d5e` proved 192 of 336 pairs. With the
[cast contracts](TRUSTED_CORE.md#scalar-cast-contracts) all 336 proved
at 10¹⁸ rows by projection congruence and independently at two rows
with explicit SMT. These are additional checks outside the 886 rewrites.

Forcing each filter to reject every row produced 336 two-row
counterexamples. Replacing the nullable input of each computed
projection with NULL produced 92 counterexamples and 20 inconclusive
results. No edited pair received a structural proof. The
[native boundary check](runtime_ut/README.md#scalar-cast-boundaries)
also matched all 441 expected results. The 15,188 existing logical
reports and 386 physical captures at three bounds were unchanged.

### Double casts and decimal rounding

Run `python3 tools/regression_inputs.py "$inputs" --suite double-casts`
and capture through `Logical rewrites II` in generic mode. These 62
additional queries exercise [Double to integer casts](TRUSTED_CORE.md#binary64-scalar-expressions)
and `Math::Round` with omitted, literal, named or column precision.

| Standalone check in both directions | Proofs | Counterexamples | Unknown |
|---|---:|---:|---:|
| Projection congruence at 1, 2, 3, 10 and 10¹⁸ rows, per bound | 124 | 0 | 0 |
| Explicit SMT at one and two rows, per bound | 124 | 0 | 0 |
| Omitted precision versus zero | 4 | 0 | 0 |
| Change rounding, precision or signedness in a NULL test | 0 | 68 | 0 |

KQP reproduced all 68 differing output bags on the verifier inputs.
Reading back both Double columns preserved their exact bits. The verifier
established disjoint outcomes directly in 16 cases and used sampled
primitive values for replay in 52. Separately, 664 cast results on 83
boundary inputs and 63 rounding results matched native execution.

Inputs 01 and 02 illustrate why adding a round before a cast can change
the result. With `id = 4`, `k = 1` and `x = 0.5`, `CAST(x AS Int8)`
returns 0 while `CAST(Math::Round(x) AS Int8)` returns 1.

### Shared-order SOME

Generate `python3 tools/regression_inputs.py "$inputs" --suite some`
and capture through `Logical rewrites II` in generic mode. These 204
additional queries exercise [SOME](TRUSTED_CORE.md#shared-visit-order-for-some)
on 17 scalar types with required and optional arguments, global and
keyed groups, multiple selections, COUNT and integer MIN.

| Standalone check in both directions | Proofs | Counterexamples | Unknown |
|---|---:|---:|---:|
| Projection congruence at 1, 2, 3, 10 and 10¹⁸ rows, per bound | 408 | 0 | 0 |
| Explicit SMT at one row | 408 | 0 | 0 |
| Explicit SMT at two rows | 384 | 0 | 24 |
| Change SOME(x) to SOME(y) at two rows | 0 | 68 | 0 |

All 24 inconclusive comparisons involved Double. The explicit binary64
check compares independent schedules, which can return different rows.
Projection congruence matches the shared visit order on both sides.
Enumerating both possible visit orders on the control witnesses gave
disjoint output sets in all 68 cases.

In a separate KQP run, three rows per group supplied all 512 patterns
of NULLs in three optional columns. Each group returned six SOME
results and a count. All 512 tuples agreed with a single shared order
within their group, including selections of Bool, text and Double values.

### Integer casts and ASCII case

Run `python3 tools/regression_inputs.py "$inputs" --suite integer-text`
and capture through `Logical rewrites II` in generic mode. These 89 extra
queries cover signed and unsigned 8-, 16-, 32- and 64-bit conversions,
both text carriers, round trips, NULL tests and the three ASCII case UDFs.

| Standalone check in both directions | Proofs | Counterexamples | Unknown |
|---|---:|---:|---:|
| Logical bag congruence at 1, 2, 3, 10 and 10¹⁸ rows, per bound | 178 | 0 | 0 |
| Explicit SMT at one and two rows, per bound | 178 | 0 | 0 |
| Changed expressions or filters at two rows | 0 | 178 | 0 |

The controls change the source column, cast width or ASCII operation.
Both default and explicit checks found all 178 differences. KQP evaluated
the original SQL expressions and predicates on all 356 witness rows.
The output bags differed in all 178 comparisons. A separate KQP run over
61 inputs matched all 3,294 scalar results, including malformed numbers,
overflow, NULLs, non-ASCII text and signed zero.

For example, inputs 05 and 25 filter on `CAST(s AS Int8) IS NULL` and
`CAST(s AS Int16) IS NULL`. With `k = 1` and `s = "256"`, only the first
query returns that row. To reproduce, set `captures` to this suite's
capture directory and run

```bash
before="$captures/GeneratedIntText-05.sql/native-structure-0.json"
after="$captures/GeneratedIntText-25.sql/native-structure-1.json"
bin/kqp_rbo_verify --native "$before" "$after" --observation "$before" \
  --rows 2 --explicit-rows --solver "$solver"
```

### Scalar extrema

Run `python3 tools/regression_inputs.py "$inputs" --suite extrema`
and capture through `Logical rewrites II` in generic mode. These 180
queries cover [scalar minimum and maximum](TRUSTED_CORE.md#scalar-minimum-and-maximum)
in projections and filters over 18 type combinations. They exercise
nullable operands, common-type conversions and calls with two to four
arguments. They are additional to the frozen corpus.

The standalone binary proved all 360 directed comparisons at 1, 2, 3,
10 and 10¹⁸ rows per table. Four Double inputs had byte-identical native
snapshots. Explicit SMT checks proved all 360 comparisons at both one
and two rows.

| Two-row control | Proofs | Counterexamples | Unknown |
|---|---:|---:|---:|
| Change GREATEST to LEAST and compare in both directions | 0 | 180 | 0 |
| Swap two operands and compare in both directions | 68 | 0 | 4 |

An independent evaluation of the output bags confirmed all 180 witnesses.
The four open comparisons involve Double operands. Swapping the inputs
can affect NaN payloads or the selected zero sign. Separate local KQP
checks covered 1,656 results for integers, Decimal, Utf8, Bool and Double.
All 1,523 exact predictions agreed. The remaining 133 involved an
abstract floating-point result.

For example, compare `GREATEST(x, y)` with `LEAST(x, y)` on Int64 inputs.
Both plans retain rows with `k > 0 AND id > 3`.

```bash
before="$captures/GeneratedExtrema03-01.sql/native-structure-0.json"
after="$captures/GeneratedExtrema03-06.sql/native-structure-1.json"
bin/kqp_rbo_verify --native "$before" "$after" --observation "$before" \
  --rows 2 --explicit-rows --solver "$solver"
```

### Bitwise expressions

Run `python3 tools/regression_inputs.py "$inputs" --suite bitwise`
and capture through `Logical rewrites II` in generic mode. The [integer
bit operations](TRUSTED_CORE.md#integer-bit-operations) suite adds 212
queries outside the frozen comparisons. Every input produced two
snapshots. The standalone verifier proved all 424 directed comparisons
at 1, 2, 3, 10 and 10¹⁸ rows per table. Explicit row checks proved all
424 at one row and all 424 at two. A further 56 directed comparisons
at two explicit rows checked differently written identities, including
undoing a rotation or applying the same required XOR mask twice.

For example, compare `u64 << 0` with `(u64 |<< n) >>| n` for every
Uint8 count using the captured plans.

```bash
before="$captures/GeneratedBits-160.sql/native-structure-0.json"
after="$captures/GeneratedBits-205.sql/native-structure-1.json"
bin/kqp_rbo_verify --native "$before" "$after" --observation "$before" \
  --rows 2 --explicit-rows --solver "$solver"
```

Changing an operator in each second snapshot and checking both directions
at two explicit rows gave 136 proofs and 288 single-row counterexamples.
Swapping directions preserves shifts by zero or the full width and
rotations by either count. Rotating a word also preserves its equality
to zero. Every other mutation changed the result for at least one input.
An independent integer evaluation checked the output bags on all 288
witnesses. Local KQP execution of the original and changed expressions
confirmed each difference. The mutations test the verifier.

### Unary arithmetic and nullable predicates

Run `python3 tools/regression_inputs.py "$inputs" --suite unary` and
capture through `Logical rewrites II` in generic mode. This adds 71
projections and 71 filters outside the frozen corpus. They cover signed
and unsigned integers at all four widths, Decimal, nullable Boolean XOR,
[Double sign, classification, comparison and rounding](TRUSTED_CORE.md#binary64-scalar-expressions).

All 142 queries produced two native snapshots. The standalone verifier
proved all 284 directed comparisons at 1, 2, 3, 10 and 10¹⁸ rows per table.
With `--explicit-rows` it also proved all 284 at one row and all 284 at two.
Use snapshot 0 for `--observation` in both directions.

At two explicit rows, 28 deliberately changed projections produced 56
counterexamples in the two directions. The mutations exchanged minus
for plus, XOR for OR, IsNaN for IsFinite, DISTINCT for NOT DISTINCT,
one IN constant for another, floor for ceiling and truncation for floor.
Of the 56 witnesses, 48 held for every allowed primitive implementation.
The eight rounding witnesses used `binary64_ground_replay`. Evaluating
both expressions on the relevant input values in local KQP confirmed
one differing output row for each witness.

For example, compare the two captures below. The filter can retain
`id = 4, k = 4, x = 0.5`. Floor returns 0 and ceiling returns 1.

```bash
before="$captures/GeneratedUnary-41.sql/native-structure-0.json"
after="$captures/GeneratedUnary-42.sql/native-structure-1.json"
bin/kqp_rbo_verify --native "$before" "$after" --observation "$before" \
  --rows 2 --explicit-rows --solver "$solver"
```

### Integer remainder in projections, filters and grouping keys

Run `python3 tools/regression_inputs.py "$inputs" --suite remainders`
to prepare the SQL and schema. Capture through `Inline duplicated definitions`.
Five queries come from [TestReplicateBranchPushdown](../../../ut/rbo/physical/kqp_rbo_yql_physical_ut.cpp)
and use `COALESCE(a % 2, 0)`. Another 51 use 17 expressions in projections,
filters and grouping keys. These comparisons are additional to the 886
frozen rewrites.

At `9371b7f6007` all 56 pairs stopped at the unsupported callable `%`.
With [integer remainder](TRUSTED_CORE.md#integer-promotion-division-and-remainder),
all 56 proved in both directions at two and 10¹⁸ rows per table.
At two rows `--explicit-rows` also proved all 112 directed comparisons.
Replacing `%` with `/` in one plan gave 104 counterexamples. An independent
calculation over the SQL inputs confirmed each witness. The other eight
directed checks proved equivalent. Three queries always used a zero
divisor and one counted rows without reading the changed value.
These changes were deliberate tests of the verifier.

A [separate native query](runtime_ut/replay_integer_arithmetic.py)
evaluated 196 rows of boundary values and NULLs for all 64 ordered
integer type pairs. The verifier agreed with YDB on the result type
and all 62,720 values across `+`, `-`, `*`, `/` and `%`. To repeat this
check with a built `kqprun`, run the following from the verification
directory. It saves the generated input, native plan and result rows.

```bash
work=$(mktemp -d)
PYTHONPATH=. python3 runtime_ut/replay_integer_arithmetic.py --work "$work/integers"
```

### Decimal and Double remainder

Generate the two suites in separate directories. Capture through
`Inline duplicated definitions` as above. The last command independently
compares 980 Decimal results with a built `kqprun`, including NULLs,
special values and both sides of the integer cutoff.

```bash
work=$(mktemp -d)
python3 tools/regression_inputs.py "$work/numeric" --suite numeric-remainders
python3 tools/regression_inputs.py "$work/wide" --suite decimal-reductions
PYTHONPATH=. python3 runtime_ut/replay_decimal_remainder.py --work "$work/native"
```

The 66 projection, filter and count queries and 18 grouped SUM and AVG
queries are separate from the frozen corpus. All 84 captured pairs
proved in both directions at two and 10¹⁸ rows per table. For example,
`Decimal(35,2)` modulo `10^15` has finite coefficient magnitude at most
`10^17 - 1`. Even 10¹⁸ such contributions fit below `10^35`. Increasing
the divisor by one loses that guarantee. For that divisor and the two
variable divisors, the projection proof preserved the same reduction
and its inputs without claiming that all reduction orders agree.

At two explicit rows all 132 directed checks of the first suite proved.
Replacing the Decimal and Double remainders with division on one side
gave 62 counterexamples, 50 proofs and 20 inconclusive checks at
`19a410f01e6`. The [sampled Double replay](TRUSTED_CORE.md#checking-a-witness-with-abstract-functions)
confirmed the remaining 20 counterexamples. Native execution confirmed
the different projections or filter decisions on all 82 inputs. The 50
proofs cover 44 counts and six comparisons involving NaN or infinity.
The replacements were deliberate tests of the verifier.

For a separate check, substitute each ordered pair of distinct operators
from `+`, `-`, `*`, `/` and `%` for the Double operation in the three
`f % g` examples. The positive sample alone missed six filters. For
example, `f + g > 0` and `f * g > 0` agree for positive samples and differ
when `f = 0` and `g = 1`. Including zero found all 20 projection and
20 filter counterexamples, with 20 proofs for COUNT. All 40 witnesses
matched the results from the native arithmetic query below.

The [binary64 check](runtime_ut/replay_binary64.py) checks 221 native
results on stored columns. Z3 checks that the 116 distinct facts
are consistent and imply the returned values, allowing any NaN payload.
With `kqprun`, `libmath_udf.so` and Z3 available, run this command from
the verification directory.

```bash
work=$(mktemp -d)
PYTHONPATH=. python3 runtime_ut/replay_binary64.py --work "$work/double" --solver "$solver"
```

### Checking witnesses across function interpretations

The [agreement check](TRUSTED_CORE.md#checking-a-witness-with-abstract-functions)
tries to rule out every interpretation under which the candidate input
would give equal results. We tested this on the first captured event of
each of the 44 generated digest queries. The changes below are synthetic.
They test the verifier and make no claim about an optimizer rule.

| Edit to the lowered plan | Comparisons | Result at two rows |
|---|---:|---|
| Remove a filter | 44 | 44 counterexamples |
| Include the endpoint of a strict comparison | 22 | 22 counterexamples |
| Negate a shared suffix test | 44 | 44 counterexamples |
| Negate a suffix test with a different suffix | 44 | 44 proofs |
| Keep both tests the same | 44 | 44 proofs |

For the last three groups, conjoin the original filter with
`$text = "café" AND EndsWith($text, "é")`. On the other side keep the
equality and replace the suffix test with its negation, with
`NOT EndsWith($text, "a")`, or with itself. On the only admitted string,
the original test and the negated test for `"a"` are both true. Before
the [literal byte checks](rbo_verifier/text_facts.py) these 44 comparisons
were inconclusive. All 198 verdicts matched between the normal
and explicit evaluators. All 110 witnesses replayed in fresh models with
the input rows and scalar parameters bound.

Separately, bypassing the Filter node in copies of the 44 native archives
gave 44 counterexamples in each standalone mode. Directly checking the
original bucket predicate on the witness rows confirmed all 88 differences.
On the DISTINCT cases the original output was empty, so digest collisions
could not conceal the added row.

An exhaustive small check used all 256 truth tables on three bits. One
bit was a Boolean parameter or the equality of a string parameter with
a literal. The other two were arbitrary function answers on distinct
arguments. For each of the 512 cases we enumerated all answers on both
input classes. A valid witness must force the mismatch on one input class
for all four answer pairs. The verifier returned 62 such witnesses and
proved the two identically false mismatch predicates. The other 448 stayed
inconclusive. With a single candidate the verifier missed nine string
witnesses. The [smaller regression test](ut/test_verify.py) checks all
16 truth tables with one arbitrary answer.

### Key ranges

The [range workflow](offline/README.md#check-key-ranges) used the exporter
from `c97c4be1473` for Decimal and `fe7fba3946e` for integers. The checks
used Z3 4.16.0 and verifier `fe7fba3946e`, offline source SHA-256
`acf0b69b950c7653bd52324d92600c8a6d099ba2b932ec94d0d56d9e3e546c2d`.
All 72 queries reached new RBO. No adjacent captures were missing.
Each proof count below holds at both two and 10¹⁸ rows per table.

| Suite | Queries | Logical proofs | Later proofs before stage assignment | Initial to Final |
|---|---:|---:|---:|---:|
| Decimal row storage | 20 | 140 / 140 | 100 / 100 | 20 / 20 |
| Decimal column storage | 20 | 140 / 140 | 100 / 100 | 20 / 20 |
| Integer row storage | 32 | 224 / 224 | 160 / 160 | 32 / 32 |

Of these 864 pairs, 76 logical and 72 later pairs had different archive
bytes. The range rewrite occurs at event 8, after logical optimization.
All 864 adjacent checks also
passed with explicit two-row SMT. The packaged and source commands agreed
on all 216 endpoint verdicts at 1, 2 and 10¹⁸ rows. Each endpoint proof
used physical plan congruence. Disabling it and expanding two rows
confirmed all 72 results.

Changing only the executed `RangeFor` operator produced 40 Decimal
counterexamples with the recorded SQL predicate intact. Pairing each
integer Initial plan with a different Final interval produced 32
counterexamples. These controls check that the verifier observes storage
membership, including empty intervals and prefix reads. The checks use
captured plans and symbolic data. See the [range argument](TRUSTED_CORE.md#row-and-column-key-ranges)
for the compiler behavior they assume.

### Decimal joins

The [Decimal join workflow](offline/README.md#check-decimal-joins)
used exporter `64756bfd1d63`, verifier `2f382db0368` and Z3 4.16.0.
The offline verifier source SHA-256 was
`ba91d19d2d852072954d6ae282a04f0fa30bad30dd933aed8b6349397199ccb2`.
All 41 queries reached new RBO. There were no missing adjacent captures.
The adjacent checks used a 45-second solver budget and no extra input caps.

| Rows per table | Logical proofs | Changed logical proofs | Later proofs before stage assignment | Initial to Final |
|---|---:|---:|---:|---|
| 2 | 334 / 334 | 129 / 129 | 232 / 232 | 37 proofs, 4 counterexamples |
| 10¹⁸ | 334 / 334 | 129 / 129 | 232 / 232 | 37 proofs, 4 smaller witnesses |

The two-row proof count rose from 474 to 566. The new cases include
null-equal Decimal keys and COUNT over complete partitions. A required
Decimal parameter can be NaN. The domain lookup for correlated inequality
must preserve this group even when ordinary equality would lose it.
The explicit SMT check confirmed all 205 changed comparisons at two
rows, comprising 129 logical and 76 later comparisons. The mutation
run detected ten differences and found two equivalent mutations.

The packaged and source commands agreed on all 123 endpoint results at
1, 2 and 10¹⁸ rows per table. Explicit routed SMT at two rows confirmed
all 41 results with physical congruence disabled. The endpoint sweep
reuses the two-row witnesses at the largest cap. A single high-cap check
cannot expand those four plans into rows.

Cases 17–20 expose [one routing defect](FINDINGS.md#equal-decimal-values-can-reach-different-tasks-before-a-semi-join)
across EXISTS, NOT EXISTS and both input directions. All four corresponding
broadcast plans verified. With one fixed row per table and the routing
decisions pinned, 40 explicit checks gave 12 mismatches and 28 equal
results as predicted. The production two-output partitioner confirmed
the differing routes independently. These results concern a two-task
plan and do not establish how many tasks a cluster will actually schedule.

### Mixed integral aggregates

The [generated SQL](tools/regression_inputs.py) combines AVG of an
Int16 value with AVG or sample deviation of a nullable Int64 value.
Each fact row matches at most one dimension row. The 36 inputs include
visible numeric fields, NULL tests, unused results, filters after the
group, full sorts and top K. Each comparison starts at Initial. The
two captured stages gave the same counts.

| Rows per table | Previous proofs per stage | Current proofs per stage | Unknown per stage |
|---|---:|---:|---:|
| 3 | 15 | 30 | 6 |
| 10⁹ | 0 | 30 | 6 |
| 274,877,906,945 | 0 | 30 | 6 |
| 274,877,906,946 | 0 | 12 | 24 |
| 10¹⁸ | 0 | 12 | 24 |

With at most 2³⁸ + 1 contributors, every proper subtotal of Int16
values has magnitude at most 2⁵³. At the next bound this argument
expires. The 12 proofs remaining at 10¹⁸ need only counts or presence
tests. The six cases returning the wide numeric aggregate itself stay
inconclusive from three rows onwards.

The [replay](native_adapter/tests/check_mixed_moments.py) checks both
directions at all five bounds. Across the two stages, explicit SMT
proved all 72 pairs at one row and 66 at two rows. The six inconclusive
two-row comparisons expose a sample deviation. The abstract floating
operations can distinguish reversed updates. The structural proof
uses the squared difference of the two integers after conversion.

Reversing the presence checks produced 48 changed pairs. No changed
pair got a structural proof. The verifier found a counterexample for
each pair in both directions at one and two rows. All 192 reported
databases replayed in fresh explicit models. Z3 confirmed feasibility
and ruled out exclusions, empty execution languages and shared outcomes
without fixing the arithmetic functions or execution orders.

As a separate check, for each pair the explicit model fixed
one fact row and one matching dimension row, first with a NULL argument
and then with the value 3. Z3 confirmed feasibility, ruled out every
exclusion and ruled out equality on both inputs.

From the repository root, capture the stages and replay offline.

```bash
v=ydb/core/kqp/opt/rbo/verification
balance ./ya make --build relwithdebinfo -DRBO_LOW_MEMORY_LINK=yes "$v/prefix_capture/bin"
work=$(mktemp -d)
python3 "$v/tools/regression_inputs.py" "$work" --suite mixed-moments
capture=("$v/prefix_capture/bin/kqp_rbo_prefix_capture" --schema "$work/schema.sql"
         --query-dir "$work/queries" --query-mode generic --native-structure)
"${capture[@]}" --rbo-stop-after-stage 'Push filters before inlining' --rbo-transformation-prefix-output "$work/push"
"${capture[@]}" --rbo-stop-after-stage 'Inline duplicated definitions' --rbo-transformation-prefix-output "$work/stages"
PYTHONPATH="$v" python3 -m native_adapter.tests.check_mixed_moments "$work/push" "$work/stages" --solver "$RBO_Z3"
```

### Filtered aggregate rewrites

The [filtered-aggregates generator](tools/regression_inputs.py) combines
COUNT(*) with eight other reductions on a filtered column table. Each
has a global version and a grouped version taking the five groups with
lowest counts. Comparing Initial with `Inline duplicated definitions`
gave the following results in each direction.

| Rows | Proofs at `1607f7eefb2` | Proofs now | Open with a checked range |
|---|---:|---:|---:|
| 2 | 12 / 16 | 16 / 16 | 0 |
| 10¹⁸ | 8 / 16 | 14 / 16 | 2 |

The additional proofs cover SOME next to COUNT, AVG of an integer
converted to Double and, at the larger bound, copied filters below
SUM(DISTINCT a). The AVG(DISTINCT a) cases prove with
`--integer-range=/Root/q.a=-134217727..134217727`. Without that range,
the verifier proves the count and any group key together.

Explicit SMT proved all 16 comparisons at one row and 12 at two rows.
For the grouped AVG cases, SMT also proved the complete bags below the
common sort and limit. For both STDDEV cases, SMT proved equality of
group keys and argument bags with multiplicities. The structural check
uses the [two-input variance bound](TRUSTED_CORE.md#three-contributors-with-a-repeated-value)
and preserves the choices for ties. These extra checks ran in both
directions.

On the frozen corpus the verifier can now compare the initial and final
logical plans of TPC-DS Q28 directly with
`logical_split_aggregate_congruence`. Previously the proof used a chain
of intermediate rewrites. Both methods prove the query at two and 10¹⁸
rows.

### Detecting a changed predicate

For each of the 16 filtered aggregates and 16 [filtered windows](#window-rewrites),
change the predicate `b > 0` to `b >= 0` in the second archive alone.
Compare the two plans in each direction using the original observation.
Each witness must contain a row with `b = 0`. That row changes the
projected IDs for the windows or the count for the aggregates.

| Rows | Counterexamples at `1607f7eefb2` | Counterexamples now |
|---|---:|---:|
| 1 | 34 / 64 | 64 / 64 |
| 2 | 34 / 64 | 64 / 64 |
| 10¹⁸ | 2 / 64 | 64 / 64 |

These are deliberately altered plans. The 192 checks count directions
and bounds separately. The standalone verifier found witnesses both
with individual checks and with a single sweep per direction.

### Aggregate presence after a many-to-many join

The [queries](tools/regression_inputs.py) join two nullable keys and
group by the matching key. Every row on either side can have key 1.
With 2³² rows on each side, one group can have 2⁶⁴ contributors.
The [projection proof](TRUSTED_CORE.md#outputs-independent-of-rounding)
separates the value of an aggregate from its NULL flag and from the
other results in the group.

| Rows per table | Proofs before `5e06f1cc973` | Proofs now | Unknown now |
|---|---:|---:|---:|
| 2 | 30 | 30 | 6 |
| 2³²−1 | 30 | 30 | 6 |
| 2³² | 0 | 18 | 18 |
| 10¹⁸ | 0 | 18 | 18 |

The six queries that expose a rounded value remain open. At the two
highest bounds another twelve depend on the presence of AVG after a
possible Uint64 wrap. The 18 proofs cover six unused reductions and
twelve NULL tests on sample deviation. All 36 rewritten plans reached
the verifier at both high bounds. Previously three were unsupported.

The [replay](native_adapter/tests/check_joined_moments.py) checks both
directions and changes every COUNT argument to the group key. It also
reverses each of 24 NULL tests. All 60 changes gave one-row witnesses
with disjoint outcomes in both directions. For the 30 queries hiding
the numeric value, explicit SMT also checked two matching rows on each
side. It tested both four NULLs and four copies of 3, including cases
where a filter discards the group and masks the changed count.

For `GeneratedMany-27.sql` on four NULLs, a separate timing check
alternated three runs on the same CPU with and without the
[permutation existence check](TRUSTED_CORE.md#checking-a-proposed-ordering).
The quantified checks all reached the ten-second timeout. The optimized
checks proved agreement in 0.68, 0.73 and 1.02 seconds, including
construction and the feasibility check. This measures a fixed input.

To reproduce the generated cases with the same capture tool and solver
as above, run from the repository root

```bash
v=ydb/core/kqp/opt/rbo/verification
work=$(mktemp -d)
python3 "$v/tools/regression_inputs.py" "$work" --suite joined-moments
"$v/prefix_capture/bin/kqp_rbo_prefix_capture" --schema "$work/schema.sql" \
  --query-dir "$work/queries" --query-mode generic --native-structure \
  --rbo-stop-after-stage 'Push filters before inlining' --rbo-transformation-prefix-output "$work/push"
PYTHONPATH="$v" python3 -m native_adapter.tests.check_joined_moments "$work/push" --solver "$RBO_Z3"
```

### Three-row integer averages

The [generator](tools/regression_inputs.py) varies signed and unsigned
inputs, grouping and predicates. A primary key can limit one very large
value to a single row. The [proper subtotal check](TRUSTED_CORE.md#required-and-nullable-integer-avg)
uses each selected value, including its sign. The table gives proofs
out of 18 comparisons per row at three rows per table.

| Initial compared with | Mode | Before | At `2e28a9beba4` |
|---|---|---:|---:|
| Expand aggregation | Ordinary | 18 | 18 |
| Expand aggregation | Explicit SMT | 0 | 12 |
| Routed Final | Ordinary | 4 | 12 |
| Routed Final | Explicit SMT | 0 | 12 |

The logical stage retains the original aggregation. A structural
comparison can match its visits. Final splits the work across tasks.
Explicit checks of both pairs require agreement across independent
schedules. At two rows all 36 explicit checks proved. Source and
standalone commands agreed on all 108 verdicts across both bounds.

The [fixed-input replay](native_adapter/tests/check_integer_averages.py)
binds three rows per physical comparison. It checks feasibility, that
the rows reach one group of three on both sides and that the arithmetic
exclusion agrees with an independent enumeration of the six orders.
For example, the inputs $2^{53}-2$, 2 and 1 produce an exact subtotal
for every pair. Only the last addition rounds. With $2^{53}$, 1 and 1
the two small terms can disappear separately or contribute two together.
All six open physical pairs have an example with two means. This alone
cannot show that a particular physical plan permits both orders.

Run the following from the repository root with `RBO_Z3` pointing to Z3.
The last command needs only the captured files and the offline tools.

```bash
v=ydb/core/kqp/opt/rbo/verification
balance ./ya make --build relwithdebinfo -DRBO_LOW_MEMORY_LINK=yes "$v/prefix_capture/bin"
work=$(mktemp -d)
python3 "$v/tools/regression_inputs.py" "$work" --suite integer-averages
capture=("$v/prefix_capture/bin/kqp_rbo_prefix_capture" --schema "$work/schema.sql"
         --query-dir "$work/queries" --query-mode generic --native-structure)
"${capture[@]}" --rbo-stop-after-stage 'Expand aggregation' --rbo-transformation-prefix-output "$work/expansion"
"${capture[@]}" --rbo-final --rbo-transformation-prefix-output "$work/endpoints"
PYTHONPATH="$v" python3 -m native_adapter.tests.check_integer_averages "$work/endpoints" --solver "$RBO_Z3"
```

### Decimal precision boundaries

These [24 generated queries](tools/regression_inputs.py) use
`Decimal(34,2)` and `Decimal(35,2)`. Each sums `v`, `v + v` or
`ABS(v)`, globally or by key. Half return two copies of a shared
result. We compared Initial with two prefixes per query. These 48
comparisons are separate from the frozen workloads. The standalone
binary and source matched field for field on all 288 checks.

| Rows per table | Mode | Proofs before | Proofs now | Unknown now |
|---|---|---:|---:|---:|
| 2 | Explicit SMT | 16 | 48 | 0 |
| 2 | Ordinary | 36 | 48 | 0 |
| 3 | Ordinary | 36 | 44 | 4 |
| 11 | Ordinary | 32 | 44 | 4 |
| 12 | Ordinary | 32 | 40 | 8 |
| 10¹⁸ | Ordinary | 32 | 40 | 8 |

All 82 previously unsupported checks now reach a proof or a specific
overflow condition. The open cases expand a shared signed SUM. Each
copy might visit its rows in a different order. For example, with
precision 35, adding scaled coefficients $10^{35}-1$, $1$, then $-1$
yields positive infinity. Adding the negative term first keeps the
result finite. This arithmetic example alone cannot establish that a
specific plan admits either order. The checker replays the original
pair and proves a smaller bound of 2 rows for precision 35 and 11 for
precision 34. An absolute value allows the one-sign proof at either
precision. See the [Decimal SUM argument](TRUSTED_CORE.md#finite-key-domains-and-decimal-totals-across-joins).

The [mutation check](native_adapter/tests/check_decimal_boundaries.py)
changes `k > 0` to `k > 1` in the later plan. Both directions and
both modes yielded 192 two-row counterexamples in total. Independent
integer evaluation of the two SQL expressions confirmed all 192.

We also captured Initial and routed Final for the same 24 queries.
The ordinary two-row check proved all 24 before and after the change.
Explicit SMT went from 12 to 24 proofs. Six global sums needed saturation
at the task boundary. Six grouped sums also needed the proof that the
two task copies of each input cannot both contribute. Tightening the
filter in Initial produced 48 independently checked counterexamples
across both modes. At three rows explicit SMT still rejects all twelve
precision-35 plans, while the ordinary check proves the four that use
`ABS`. At 10¹⁸ rows the ordinary check proves all eight `ABS` cases.
The source and standalone commands agreed on all 120 endpoint verdicts.

From the repository root, capture the plans once, then rerun the last
two commands offline with `RBO_Z3` set to the solver path.

```bash
v=ydb/core/kqp/opt/rbo/verification
balance ./ya make --build relwithdebinfo -DRBO_LOW_MEMORY_LINK=yes "$v/prefix_capture/bin"
work=$(mktemp -d)
python3 "$v/tools/regression_inputs.py" "$work" --suite decimal-boundaries
capture=("$v/prefix_capture/bin/kqp_rbo_prefix_capture" --schema "$work/schema.sql"
         --query-dir "$work/queries" --query-mode generic --native-structure)
"${capture[@]}" --rbo-stop-after-stage 'Push filters before inlining' --rbo-transformation-prefix-output "$work/push"
"${capture[@]}" --rbo-stop-after-stage 'Expand shared subtrees' --rbo-transformation-prefix-output "$work/share"
"${capture[@]}" --rbo-final --rbo-transformation-prefix-output "$work/endpoints"
PYTHONPATH="$v" python3 -m native_adapter.tests.check_decimal_boundaries "$work/push" "$work/share" --solver "$RBO_Z3"
PYTHONPATH="$v" python3 -m native_adapter.tests.check_decimal_boundaries "$work/endpoints" --endpoints --solver "$RBO_Z3"
```

### Decimal averages at the precision limit

The [generator](tools/regression_inputs.py) produces 24 queries over
`Decimal(34,2)` and `Decimal(35,2)`. Each averages `v`, `v + v` or
`ABS(v)`, globally or by key. Half return the result twice through a
shared aggregate. For each query we compared Initial with two logical
prefixes. All 24 also produced physical endpoints with channel spilling.
With spilling disabled only the twelve unshared queries produced a
Final plan. [Stage assignment](../rules/assign_stages.cpp) requires
channel spilling for a shared producer.

Each pair ran with explicit rows at two rows per table and in ordinary
mode at 2, 3, 11, 12 and 10¹⁸. The table counts standalone checks,
including multiple bounds on the same pair.

| Comparison | Checks | Proofs at `9892f741685` | Proofs at `aa84dd9cdb7` | Unknown now |
|---|---:|---:|---:|---:|
| Initial to filter pushdown | 144 | 132 | 144 | 0 |
| Initial to shared subtree expansion | 144 | 132 | 144 | 0 |
| Initial to Final with spilling | 144 | 36 | 96 | 48 |
| Initial to Final without spilling | 72 | 18 | 48 | 24 |
| Total | 504 | 318 | 432 | 72 |

At two rows, every check proved. The [arithmetic check](TRUSTED_CORE.md)
allows saturation on the last addition before division. With three
full-precision inputs, the scaled values $10^{35}-1$, $1$, $-1$ can
produce either a finite average or positive infinity. Adding the first
two values saturates the sum. Adding the last two first avoids saturation.
Order sensitivity alone does not establish a difference between the plans.

Each unknown has two rechecked alternatives. The uniform row limit is
two for precision 35 and eleven for precision 34. At the original row
bound, require finite inputs and cap the sum of absolute scaled values at
$10^{35}-1$ for `v` or half that amount rounded down for `v + v`.
All 144 suggested commands proved on replay. The `ABS(v)` cases proved
at every tested bound.

The [mutation test](native_adapter/tests/check_decimal_boundaries.py)
changes `k > 0` to `k > 1` on one side at two rows. Both logical
directions and both verification modes yielded 192 counterexamples.
The spilling endpoints yielded 48 more. Independent integer arithmetic
and ties-to-even rational rounding confirmed every witness. The
[task placement test](ut/test_verify.py) checked 1,440 assignments
including NULL, absent rows, infinities, NaN and both saturation signs.

From the repository root, capture the plans once. The last two
commands run offline with `RBO_Z3` set to the solver path.

```bash
v=ydb/core/kqp/opt/rbo/verification
balance ./ya make --build relwithdebinfo -DRBO_LOW_MEMORY_LINK=yes "$v/prefix_capture/bin" "$v/bin"
work=$(mktemp -d)
python3 "$v/tools/regression_inputs.py" "$work" --suite decimal-averages
capture=("$v/prefix_capture/bin/kqp_rbo_prefix_capture" --schema "$work/schema.sql"
         --query-dir "$work/queries" --native-structure)
"${capture[@]}" --query-mode generic --rbo-stop-after-stage 'Push filters before inlining' --rbo-transformation-prefix-output "$work/push"
"${capture[@]}" --query-mode generic --rbo-stop-after-stage 'Expand shared subtrees' --rbo-transformation-prefix-output "$work/share"
"${capture[@]}" --query-mode generic-spilling --rbo-final --rbo-transformation-prefix-output "$work/spill"
PYTHONPATH="$v" python3 -m native_adapter.tests.check_decimal_boundaries "$work/push" "$work/share" --function AVG --solver "$RBO_Z3"
PYTHONPATH="$v" python3 -m native_adapter.tests.check_decimal_boundaries "$work/spill" --function AVG --solver "$RBO_Z3" --endpoints --replay-avg-limits "$v/bin/kqp_rbo_verify"
```

### Decimal sums across joins

The [Decimal SUM workflow](offline/README.md#check-decimal-sums-across-joins)
used exporter `5448b2a426a`, verifier `05c83d81f14` and Z3 4.16.0.
All 15 generated queries reached new RBO. No adjacent captures were
missing. The Initial and Final archives matched the earlier captures
byte for byte. These comparisons are separate from the frozen workload.

| Rows per table | Logical proofs | Changed logical proofs | Later proofs before stage assignment | Initial to Final |
|---|---:|---:|---:|---:|
| 2 | 113 / 113 | 41 / 41 | 94 / 94 | 15 / 15 |
| 10¹⁸ | 109 / 113 | 37 / 41 | 94 / 94 | 6 / 15 |

The standalone binary matched all 414 adjacent verdicts from source.
With structural proofs disabled, Z3 confirmed all 207 two-row results.
Ten later checks pass through a packed join that exports no columns.
Each match still contributes one row to a subsequent SUM. Removing one
side of a synthetic self-join gave a two-row counterexample in both modes.
Of five mutations of the captured plans, three changed the result and
two proved equivalent.

At 10¹⁸ rows the changed logical subset fell below the default 95% target.
All four open comparisons returned `UNKNOWN`. The standalone command
reproduced each of the six suggested conditional proofs.

| Cases | Event | Sufficient restriction on the original comparison |
|---|---|---|
| GeneratedOuterSum 05 and 07 | 2, Rewrite right join | Three rows per table, or total absolute scaled value of `/Root/a.v` at most 99,999,999,999,999,999 at the original row cap |
| GeneratedSharedSum 02 and 03 | 7, Expand Replicate | 316,227,766,016,837,932 rows per table |

For the [shared versus copied SUM](TRUSTED_CORE.md#finite-key-domains-and-decimal-totals-across-joins),
a cross product can contribute 10³⁵ copies of +1 before one −1.
The old bound could lose that last row and certify order independence.
The corrected check keeps the full product and sum. Different arithmetic
outcomes alone do not establish which execution orders each plan permits.

The endpoint and control runs made 91 checks. They covered all 15
Initial-to-Final pairs at two, five and 10¹⁸ rows, plus 46 comparisons
between Initial plans. At five rows nine endpoints proved. Six stored
SUMs needed restrictions. Both normal and explicit execution detected
all six deliberate changes to unmatched rows and proved all six
corresponding valid swaps at two rows.

The 23 inconclusive checks included 50 sufficient restrictions. Replaying
all 23 uniform row limits, 18 absolute sums and nine per-table limits
proved the original comparisons under the reported conditions. Raising
the proposed limit by one left 30 inconclusive and 20 proved. These
limits can be conservative.

### Set operations

The [set operations workflow](offline/README.md#check-set-operations)
covered all 19 successful queries in `ByNameAlignmentAndNullEqualSets`.
All reached new RBO on column storage. Exporter `64756bfd1d63` captured
265 adjacent comparisons with no gaps. Five queries had errors in the
older semantic exporter. The native archives for both sides were complete.
Verifier `57e823aaa8b` used Z3 4.16.0 and a 45-second solver budget
for each adjacent comparison. Its source SHA-256 was
`2c16d406d12e026ed80d6024342342ff7f9f90ff46d9a7a8fe2667cc8ddd9b47`.

| Rows per table | Logical proofs | Changed logical proofs | Later proofs | Initial to Final |
|---|---:|---:|---:|---:|
| 2 | 137 / 137 | 26 / 26 | 128 / 128 | 19 / 19 |
| 10¹⁸ | 137 / 137 | 26 / 26 | 128 / 128 | 19 / 19 |

Inputs 03, 04, 08, 09, 15 and 16 use packed keys during join planning.
Input 08 checks whether duplicate Decimal NaNs intersect. The
[packing contract](TRUSTED_CORE.md#stablepickle-equality) preserves
their shared code. Only one row can reach the output of the final count.

The packaged verifier and the source command agreed on all 38 endpoint
verdicts. At two rows the explicit SMT model confirmed all 19 endpoints
and all 26 intermediate checks that gained a logical bag proof. Six
had previously stopped at CBO and 20 had relied on identical archives.
The mutation run detected 13 changes and found two equivalent mutations.

### Grouped DISTINCT

The [grouped DISTINCT workflow](offline/README.md#check-grouped-distinct)
prepared 23 distinct SQL inputs on column storage. All 23 reached new
RBO. The native exporter at `64756bfd1d63` captured 269 adjacent comparisons
with no capture gaps. Z3 4.16.0 and verifier `a44f45fc896` used the same
45-second solver budget as the four suites above. The source digest was
`9f48a2c9b5825e303d104512744709c6f88582ade33386f29d03cb201e3a53a3`.

| Rows per table | Logical proofs | Changed logical proofs | Later proofs | Initial to Final |
|---|---:|---:|---:|---:|
| 2 | 165 / 165 | 49 / 49 | 104 / 104 | 23 / 23 |
| 10¹⁸ | 165 / 165 | 49 / 49 | 104 / 104 | 23 / 23 |

Input 04 selects one key twice under different aliases. The two-phase
grouping uses that key once, while both result positions survive.
In 17 and 18, join planning swaps an input carrying the group key with
a scan feeding COUNT(*). Once the first input is identified, the
[scan matcher](rbo_verifier/scan_matching.py) can pair the remaining
scans even when neither scan has an output column.

At two rows the explicit SMT model confirmed all 23 Initial to Final
proofs with physical congruence disabled. It also confirmed both join
swaps with logical shortcuts disabled. The mutation checks detected
seven changes and found four equivalent mutations. The standalone
binary and source command agreed on all 46 endpoint verdicts.

### Window bounds from SQL filters

The [window-ranges generator](tools/regression_inputs.py) uses the
repository window schema and twelve filters per query shape. Each
comparison checks Initial against `Inline duplicated definitions`.
The table gives complete proofs out of twelve in each direction.

| Expression | At two rows before | At two rows now | At 10¹⁸ rows before | At 10¹⁸ rows now |
|---|---:|---:|---:|---:|
| Integer AVG | 12 | 12 | 0 | 9 |
| Decimal AVG | 12 | 12 | 0 | 9 |
| AVG of grouped integer sums | 0 | 12 | 0 | 9 |

The reference was `a3d6f91d565`. Explicit SMT proved all 36 pairs at
one and two rows in both directions. At 10¹⁸ rows the remaining nine
cases need additional limits. For example, `a >= 1 OR a < 2` accepts
every primary key, and `e = 0` leaves the Decimal argument `f` unrestricted.
Every suggested cap on rows per `b` proved in both directions. Adding
one to the cap left each comparison open.

As negative controls, compare different predicates within each family.
Number the filters from one and pair 1 with 2, 5 with 3, 6 with 7,
8 with 9, 11 with 12 and 4 with 10. The verifier found witnesses for all
18 pairs at both bounds in both directions. Evaluating the predicates
on the 72 databases independently confirmed a difference in the
returned primary keys or the grouped keys and sums.

### Window rewrites

The [filtered-windows suite](tools/regression_inputs.py) checks 16
queries with a stored predicate, a nullable partition key and a terminal
`ORDER BY id LIMIT 10`. It covers ROW_NUMBER, RANK, DENSE_RANK, SUM,
AVG, MIN, MAX and COUNT with and without a window order. For each query
compare Initial with the result of `Inline duplicated definitions`.

| Input set | Bound | Proofs at `1607f7eefb2` | Proofs now | Open with a checked cap |
|---|---:|---:|---:|---:|
| Filtered windows | 2 | 5 | 16 | 0 |
| Filtered windows | 10¹⁸ | 4 | 15 | 1 |
| Repository windows | 2 | 81 | 81 | 0 |
| Repository windows | 10¹⁸ | 72 | 72 | 9 |

These are complete logical comparisons, separate from the adjacent
events below. Explicit row SMT independently proved all 16 filtered
queries at one and two rows in both directions. At 10¹⁸ rows the
filtered AVG without an order needs a bound on rows per `k`. All ten
open comparisons now give [replay arguments](offline/README.md#check-window-expansion).
Each cap proved in both directions. Increasing it by one left the
comparison open. These caps are sufficient conditions.

The [window workflow](offline/README.md#check-window-expansion) selects the
81 SQL examples from `RunWindowFunctionsTest`. All 81 reached new RBO.
The same native exporter as the [rule corpus](#offline-rule-coverage)
captured all 1,041 adjacent events. The offline source digest was
`db81a7a2d21204fca26cb72e7a40aa9f05ec1465717613cd162a11d988f20f37`.
These runs used Z3 4.16.0 and 45 seconds per solver check, with no added
input assumptions.

| Version and rows per table | Queries with all logical steps proved | Logical proofs | Changed logical proofs | Later proofs |
|---|---:|---:|---:|---:|
| Before window replay, 2 | 9 / 81 | 194 / 655 | 90 / 263 | 107 / 386 |
| Current, 2 | 81 / 81 | 655 / 655 | 263 / 263 | 386 / 386 |
| Current, 10¹⁸ | 72 / 81 | 646 / 655 | 254 / 263 | 385 / 386 |

At two rows, 442 logical proofs at `2f382db0368` replayed a common window pipeline and
23 proved [whole-partition expansion](TRUSTED_CORE.md#whole-partition-expansion).
The remaining 190 used other methods. All 1,041 comparisons proved.
The 20 additional proofs after logical optimization include 13 checks of
join assignment, five count windows in 45 and two unused scalar product
rewrites in 74. At 10¹⁸ rows the window proof also covered four products
in 29 and 79 that exceeded the explicit row budget. An independent
mutation pass changed storage, frame, join kind, NULL matching or DISTINCT.
The verifier declined all 129 mutations.

The standalone binary reproduced all 1,041 source verdicts at each bound
with 18 workers. It took 45 seconds at two rows and 40 seconds at 10¹⁸
while other checks ran on this host. To measure the single-command
cost, an earlier serial run selected every 45th
two-row receipt in sorted path order (24 pairs) and alternated which
command ran first. Median wall time including startup and Z3 was
0.515 seconds with `kqp_rbo_verify --native` and 0.671 seconds with
`python3 -m native_adapter verify`. All 24 verdicts were identical.

Both bounds meet the 95% target on all logical comparisons and on changed
plans. At 10¹⁸ rows the [shared subtree proof](rbo_verifier/shared_subtrees.py)
preserves the input order seen by one reduction when the other copy feeds
only bag consumers. This resolves eight replication rewrites even though
the preceding expansions still have arithmetic limits.

The [grouped join check](rbo_verifier/grouped_join.py) proved 11 more
later changes. These plans retained the entire reduction before the
join. A further 164 mutations changed storage, DISTINCT, sort direction,
NULL matching, join kind, routing or rank. The verifier declined 161 and
reported incompatible schemas for three. In 75, both implementations of
Interval SUM use Decimal(35,0) for the running total. They can return
NULL on the same final cast even when that total exceeds the Interval
domain. This brings the unconditional total to 1,031 of 1,041 at 10¹⁸.

The nine remaining logical gaps are whole-partition expansions. Integer
AVG can round differently in 03, 53, 58, 59, 72, 73 and 74. Decimal
headroom limits 19 and 80. The remaining later gap is the pruning of
unused scalar inputs to AVG in 74. Each comparison proved separately
with the [conditions below](offline/README.md#check-window-expansion)
at a requested table bound of 10¹⁸. Increasing each key limit, upper
endpoint of `a` or Decimal cap by one prevented that proof. The bounds
are sufficient conditions. Other inputs may also admit a proof.

| Window inputs | Extra condition on `/Root/t1` | Comparisons proved |
|---|---|---:|
| 03, 58, 59 | `--integer-range /Root/t1.e=-1048576..1048576 --max-key-rows /Root/t1:b=8589934592` | 3 |
| 53 | `--integer-range /Root/t1.e=-1048576..1048576 --max-key-rows /Root/t1:b,d=8589934592` | 1 |
| 72 | `--integer-range /Root/t1.e=-1048576..1048576 --max-key-rows /Root/t1:b=8589934593` | 1 |
| 73, 74 | `--integer-range /Root/t1.a=0..134217727` | 3 |
| 19, 80 | `--max-decimal-abs-sum /Root/t1.f=99999999999999999999999999999999999` | 2 |

The range on unique key `a` also limits the table to 134,217,728 rows.
The Decimal cap applies to the sum of absolute scaled integer codes
and requires finite values. Alternatively, limiting the relevant
partitions to two rows for AVG or 10¹³ rows for Decimal still works.
Both checks in 74 have one global partition.

At `24fb3db67e0` the standalone verifier reproduced all 1,041 two-row
proofs and 1,031 proofs at 10¹⁸. A fresh export of all 81 SQL inputs with
the native exporter from `5448b2a426a` produced the same input hashes
for every comparison, including the observation. The ten large checks
above again proved with the listed conditions. Increasing each limiting
value by one left all ten open.

For 03, 53, 58 and 59, `--integer-range /Root/t1.c=7..7` alone also
proves the expansion at 10¹⁸. These queries group by the partition
fields and `c` before averaging the sums. Each partition has at most
two groups, one for 7 and one for NULL. The stored rows per group and
the values of `e` need no further restriction. Allowing 7 and 8,
restricting `d` instead or declaring `b` determines `c` left all four
open. A NULL `b` exempts that row from the dependency. All 24 mutations
of storage, frame, join kind, NULL matching or DISTINCT were rejected
under the new condition. See the [replay command](offline/README.md#check-window-expansion).

The standalone verifier at `a0d1973ed08` retained all 1,041 proofs at
two rows and 1,031 at 10¹⁸. Compared with `24fb3db67e0`, only the proof
method changed in 27 of the 2,082 verdicts, all in Window 75. After
expansion the adapter can now lower the grouped Interval sum directly.

With `--explicit-rows` at two rows the same binary proved **all 23
whole-partition expansions**. The previous binary proved two. Across
all window events, explicit SMT proofs rose from 331 to 422, retaining
every previous proof. These include 261 logical and 161 later comparisons.
The row interpreter declined 601 comparisons, mostly involving moving
frames. All 18 events of Window 05 remained unknown with an 11-second
solver budget. At 45 seconds, events 1 and 3 reached a possible binary64
schedule mismatch. The ordinary method proves both.

For 03, 53, 58 and 59, explicit checks at three rows proved all four
under the singleton range on `c`. With unrestricted input all four
reported a reachable AVG rounding exclusion. This cross-check uses
the actual grouping and join and bypasses the
[structural window proof](TRUSTED_CORE.md#whole-partition-expansion).
It shares the typed reduction kernels and checks only the requested bound.

Replaying the 129 mutations with explicit rows gave 33 unsupported
plans and 27 inconclusive binary64 comparisons, including every change
to NULL matching. The 69 proofs cover 46 storage changes on logical
reads, 17 left joins where each row still has a match, and six DISTINCT
changes on MAX or a unique input. One storage case needed a retry after
a solver timeout. The [integer tests](native_adapter/tests/test_window_context.py)
give concrete counterexamples for lost NULL partitions and changed
COUNT frame offsets.

At `96191f54d00`, the standalone verifier retained every ordinary proof
at both bounds. All 22 changes in the 2,082 verdicts were in Window 39.
Integer `Abs` now has row semantics. Eighteen proofs used archive identity
and four used logical projection congruence. Two of those four also
changed the recorded source of the observation.

With [explicit rows](offline/README.md#check-window-expansion), the verifier
now constructs SMT for every captured event. At two rows it proved
**1,023 of 1,041** with an 11-second solver budget. All 422 earlier
proofs held. Of the 601 newly supported comparisons, 115 had different
before and after archives.

| Phase | Explicit SMT proofs | New proofs | New proofs with changed archives |
|---|---:|---:|---:|
| Logical | 641 / 655 | 380 | 112 |
| Later | 382 / 386 | 221 | 3 |

The other 18 comparisons all belong to Window 05. The ordinary proof
matches the possible terminal tie orders. The explicit
[binary64 check](contracts/THEOREM.md#reading-a-binary64-verdict)
requires all independent orders to agree. To test that requirement,
fix `(a,b,c,e)` to `(1,1,NULL,4)` and `(2,2,NULL,3)`. For every comparison
Z3 admitted a successful execution on each side with
`(b,c,sales) = (1,NULL,4)` at the second output position and
`rank_within_parent` equal to 1 or 2. Rank 3 was impossible there.
Seven comparisons even had byte-identical plan archives. A disagreement
between such orders cannot establish an optimizer bug.

For a negative control, replace one moving aggregate frame at a time
with CURRENT ROW through CURRENT ROW in the first input plan of each
example. The ordinary proof declined all 53 changes. Explicit rows
reported 53 possible binary64 mismatches. To exercise concrete witnesses,
omit examples with AVG and replace Double with Int64 in the synthetic
inputs and type annotations. At two rows the standalone explicit check
proved all 45 self comparisons and returned a witness for each of the
45 changed frames. These are deliberately generated changes.

In a separate arithmetic check, Z3 ruled out different means for two arbitrary Int64
totals when the binary64 addition was expressed as one rounding of
the exact sum of the converted operands. The direct symbolic `fp.add`
check timed out at 20 seconds. On 3,025 concrete ordered pairs including
integer extrema and rounding boundaries, Z3's `fp.add` and division
agreed bit for bit with the exact-sum calculation. For three group
totals of 1, 1 and 2⁵³, Z3 gave means of 3002399751580330.5 and
3002399751580331.5 under two addition orders. This illustrates the
arithmetic obstacle. It leaves the plans' actual schedules open.

### First event on a later root

The optimizer records Initial for every root before optimizing any of
them. Roots can share nodes. At `b90a391da19` the native exporter
records a second input when selecting ordinal one on a later root,
after earlier roots finish. It reads the existing annotations with
the catalog frozen at Initial. The original Initial archive still
determines which output order the client observes.

The five first pruning events proved at two and 10¹⁸ rows. Explicit
two-row SMT also proved each one. The new input matched Initial in
all five cases. Pruning changed the native bytes for roots 2 and 3
of UdfConstantFold 01. The bytes were identical on roots 1 and 4 of
that query and root 1 of UdfConstantFold 05. Including root zero as
a control on both queries, all 47 pre-existing native structures
matched the earlier exporter byte for byte.

Another 18 queries referenced the same named expression in two results.
The six expressions used a read, filter, computed column, grouping, join
or membership test. Each had three pairs of consumers. The second root's
first event changed the archive in all 18 cases. All 18 proved at both
bounds and with explicit two-row SMT. Their recorded inputs also matched
Initial. A [deliberately broken rewrite](offline/tests/test_rules.py)
exercises the other case. The first event adds a filter and makes the
output identical to Initial. Comparing it with the recorded input
produces a counterexample.

To reproduce root 2 from the verifier directory, set `captures` to the
subqueries capture directory and `solver` to the Z3 executable. For older
captures missing the input, inventory reports a null event. Only the
cumulative change from Initial through the first prefix can be checked.
Recapture the query to check the individual event.

```bash
pair="$captures/root-02/step-01/UdfConstantFold-01.sql"
python3 -m native_adapter inventory "$pair"
python3 -m native_adapter verify --prefix "$pair" --solver "$solver" --row-bounds 2 1000000000000000000
python3 -m native_adapter verify --prefix "$pair" --solver "$solver" --rows 2 --explicit-rows
```

### Explicit Decimal averages

The frozen intermediate corpus has 201 pairs across 26 queries with
byte-different archives and a Decimal AVG aggregate on at least one side.
We checked the two standalone binaries in alternating order on each pair
with 16 workers, a 2 GiB address limit per process and the following options.

```bash
bin/kqp_rbo_verify --native "$pair/before.json" "$pair/after.json" \
  --observation "$pair/observation.json" --solver "$solver" \
  --rows 2 --explicit-rows --timeout-ms 10000 --construction-timeout-ms 30000
```

| Revision | Direct SMT proofs | Counterexamples | Unknown | Total CPU seconds |
|---|---:|---:|---:|---:|
| `d3c0879ab37` | 131 | 2 | 68 | 1,245 |
| `7fa1e036680` | 141 | 2 | 58 | 1,184 |

Both binaries found the TPC-DS Q6 and Q14 result 2 filter-pushdown errors.
Q14 used different witness rows. Binding each witness to the original
plans reproduced the error before pushdown and success afterward.
The new run retained every earlier proof. The 58 open comparisons include
31 unresolved solver checks, 19 scalar cardinality exclusions, five
abstract byte-string results and three construction timeouts. In the five
TPC-DS Q85 cases, a follow-up check also identified binary64 scheduling
and primitive abstraction. The model cannot attribute the mismatch to
one of these sources. These additional checks exercise the general SMT
encoding. The default verdicts remained unchanged.

We repeated each of the ten changed comparisons twice, swapping the
order of the binaries. The new binary proved all ten on both repeats.
Six stayed open in all three runs of the earlier binary. These were
TPC-DS Q27, Q32, Q47 and Q92 filter pushdown, Q44 scalar subplan
inlining and Q81 decorrelation. The earlier binary proved the other
four on both repeats, so the first-pass difference includes deadline
variation. CPU times include loading and construction, which have a
separate budget from the solver.

The [grouped lookup tests](ut/test_logical_congruence.py) isolate the cost
of rounding a Decimal AVG on each matching group. The table gives median
CPU seconds spent in `solve` over three runs with an 18-second deadline.
The three-row inputs use the same test plans with the larger row bound.

| Lookup | Two rows before | Two rows after | Three rows before | Three rows after |
|---|---:|---:|---:|---:|
| Projected scalar | 2.783 | 0.462 | Timeout | 9.677 |
| Lateral | 2.684 | 0.409 | Timeout | 1.872 |
| Lateral with NULL-safe key | 1.812 | 0.437 | Timeout | 1.729 |

Dropping a key or changing its NULL handling gave counterexamples in
every run at both bounds. The membership expansion stops at three slots.
An exploratory four-slot expansion usually timed out even at 30 seconds.
The integral AVG rounding issue in TPC-DS Q17 is separate.

### Split Decimal AVG and small counterexamples

The [native test](native_adapter/tests/test_adapter.py)
`test_split_decimal_avg_with_tuple_padding_and_alias` compares a direct
Decimal AVG with a partial AVG, an alias, a NULL-padded UNION ALL and a
final AVG. We repeated it with an extra filter `k > 10` before the
partial aggregate. This is a deliberately broken rewrite. For example,
the single row `k = 0, x = 99999.99` gives the original value on one
side and NULL on the other.

The standalone binaries at `8a944a266c7` and `f70ae7a0a50` checked each
pair three times at each of seven bounds, alternating which binary ran
first. We used `--explicit-rows`
and a 2.5-second solver deadline. Times are median wall seconds for
the whole command, including startup and timeouts. Successful results
in a cell have the indicated count out of three. All other runs returned
`UNKNOWN`. We checked every reported witness by computing the two means
with rational arithmetic and Decimal special-value rules.

| Rows | Previous proofs (s) | New proofs (s) | Previous witnesses (s) | New witnesses (s) |
|---:|---:|---:|---:|---:|
| 2 | 3 (1.036) | 3 (0.552) | 3 (1.308) | 3 (0.694) |
| 3 | 3 (1.949) | 3 (0.668) | 3 (1.403) | 3 (0.888) |
| 4 | 3 (1.515) | 3 (0.590) | 3 (1.506) | 3 (0.564) |
| 5 | 3 (1.864) | 3 (0.661) | 3 (1.495) | 3 (0.584) |
| 8 | 0 (2.976) | 3 (0.736) | 0 (3.001) | 3 (0.597) |
| 9 | 0 (3.008) | 3 (1.112) | 3 (2.102) | 3 (0.626) |
| 16 | 0 (3.022) | 3 (1.086) | 3 (1.707) | 3 (0.661) |

The [single-partial calculation](rbo_verifier/aggregate.py) in `e48f077410d`
already proved all 21 unchanged cases in a separate run. Its eight-row
filter mutation remained unresolved even at a 15-second solver deadline.
The [one-row search](TRUSTED_CORE.md#trying-one-row-per-table) found
a witness at every bound, including eight.

Two independent checks exercised the boundary of these optimizations.

* For one to four Decimal inputs, a ground evaluator checked 187,884
  combinations against arithmetic on exact fractions rounded to even.
  The cases include NULL, both infinities, NaN, signed ties, an excluded
  partial and calculation with and without the small-group hint.
* For 84 integer division comparisons we enumerated all 781 sequences of
  up to four integers from −2 through 2. Let `s` be the sum plus an offset
  of −1, 0 or 1. For each divisor `d` from 2 through 8, the verifier proved
  `floor(s/d) = floor((s+d)/d) − 1`. We also compared `floor(s/d)` with
  `floor((s+1)/d)` on sequences of at least one, two or four rows. All 63
  witnesses belonged to the enumerated differences, including 42 that
  required more than one row.

### Checking the original plans with explicit rows

#### Offline refactor cross-check

At `a3f028b1158`, the [explicit row check](README.md#cross-check-a-structural-proof-with-z3)
ran on 7,313 saved comparisons with Z3 4.16.0 and two rows per table.
The middle columns count ordinary proofs and the subset also proved by
constructing the original row obligations. No explicit witness contradicted
a proof and no explicit proof contradicted a witness.

| Saved comparisons | Cases | Ordinary proofs | Also proved by explicit SMT | Open cross-checks of proofs |
|---|---:|---:|---:|---:|
| Frozen rewrites | 886 | 879 | 751 | 128 |
| Whole logical results | 389 | 386 | 263 | 123 |
| Whole physical queries | 386 | 382 | 295 | 87 |
| Adjacent optimizer events | 3,348 | 3,340 | 3,255 | 85 |
| Generated pairs | 2,304 | 2,144 | 2,144 | 0 |
| **Total** | **7,313** | **7,131** | **6,708** | **423** |

The first pass allowed 30 seconds for construction and 10 for solving.
Selected slow or failed cases got 60 seconds for each phase, including
110 rewrites, 163 whole logical results and 139 physical queries.
Two physical checks needed isolated retries. The table counts each case
once. Of the 423 open checks, 411 returned `UNKNOWN` and 12 required
native join context unavailable to explicit rows. All 64 generated
schema mismatches agreed.

The explicit search found each of the three TPC-DS differences on logical
rewrites and two of them on physical queries. Physical Q14 timed out.
At `9c0eb45fd01` the saved inputs for Q6, Q14 and Q54 all reproduced a
difference in both logical and physical row evaluation. A pinned replay
checks only that input. Both paths share the adapter, type checker and
scalar semantics.

The same revision matched all 16,442 saved verdict records across bounds,
including witnesses and repeated cases. This covers 15,188 logical
records, 1,158 physical records and 96 generated controls. Among the
two-row comparisons above, all 637
[archive identity proofs](TRUSTED_CORE.md#native-archive-evidence) had
byte-identical before and after archives. The 31 expression proofs
rejected reversed archives when given the original ordered hashes.
With `RBO_Z3` set, `python3 dev.py --suite all --require-solver` passed
all 2,625 Python tests without skips.

#### Earlier logical cross-checks

At `962c7cb109b` the two-row audit compared every captured pair in
the three sets below. It kept the original archive hashes and used
a 10-second solver deadline. For comparison with `5ebbd6e5450` the
table includes 60-second retries on adjacent and generated inputs.
Only two adjacent checks needed that retry, and both proved. The
frozen row reports the first pass.

| Corpus | Fast proofs | Also proved with explicit rows | Inconclusive cross-checks of fast proofs | Conflicting witnesses |
|---|---:|---:|---:|---:|
| Adjacent logical | 2,087 | 2,031 | 56 | 0 |
| Generated logical | 2,144 | 2,144 | 0 | 0 |
| Frozen intermediate | 878 | 675 | 203 | 0 |

Of the 56 adjacent cross-checks left open, 28 involve abstract
binary64 operations in sample deviation, 21 involve scalar cardinality
and seven involve a required unwrap. The structural proofs can compare
identical operators or discharge a condition that the general encoding
leaves open. Of the 203 open frozen cross-checks, 143 hit the solver
deadline and five hit the 30-second construction deadline. The other
55 reached model exclusions or abstractions. The audit reproduced all
64 generated schema mismatches. Of the three known bugs, Q6 and Q54
gave witnesses on the first pass. The explicit check of Q14 result 2
timed out. At 60 seconds all three witnesses matched the earlier rows.

Repeating every frozen solver timeout with a 60-second budget added
69 proofs and the Q14 witness. Of the remaining 74 retries, 72 timed
out and two reached a binary64 abstraction limit. The other 60 open
cross-checks had already hit construction or model limits. Across the
878 fast proofs there were no conflicting witnesses or solver errors.

| Frozen explicit checks of the same 878 proofs | 10 seconds | With 60-second solver retries | Memory errors after retries |
|---|---:|---:|---:|
| `a9300133629` | 669 | 717 | 16 |
| `962c7cb109b` | 675 | **744** | **0** |

Compared by case after retries, 29 checks gained a proof and two former
proofs timed out. Both timeouts proved on a separate repeat with the
same budget, TPC-DS Q14 first result constant folding in 30.0 seconds
and TPC-H Q10 logical rewrites II in 45.6 seconds. These repeats are
outside the table. The main verifier already proved all 878.

The [single-row proof](TRUSTED_CORE.md#when-a-sort-can-return-at-most-one-row)
closed all 16 previous memory errors under the same 1,900 MiB address
space limit per process. TPC-DS Q2 (4), Q4 (7), Q31 (4) and Q64 (1)
had 64 symbolic sort positions on at least one side. Z3 proved that at
most one was present on each side and that a legal execution existed.
On a separate focused run, the largest measured solver peak was about
197 MiB of resident memory. That figure excludes Python and plan construction.

The first pass also proved filter pushdown for Q11, Q59 and Q74 with
16 positions and Decimal division, and three Q27 comparisons with
independent binary64 schedules. These six and the 16 above had all
remained open at 60 seconds. A serial timing check of the **normal**
command on those 22 inputs alternated which revision went first. With
warm Python processes, the elapsed totals for `5b1a06b522d` and
`962c7cb109b` were 15.06 and 14.75 seconds. All 22 verdicts matched.
The speed difference is small relative to timing variation.

The totals use one retry per solver timeout. A separate experiment
gave the five construction timeouts 120 seconds for construction and
60 seconds for solving. Two more Q64 checks proved. Q5 and two Q14
checks still ran out of solver time.

The audit exposed a reporting problem. An identical AVG can have the
same set of outcomes on both sides and still yield different rounded
means on independently chosen schedules. Since `1fcaaec517e`, a
structural proof on binary64 inputs names its outcome equality
obligation. Read older receipts with that distinction in mind. The
rerun updated the explanation on 318 of the 4,302 release records
and six proofs under additional input restrictions. All other verdict
fields, including the witnesses and proof methods, matched.

The [explicit row check](README.md#cross-check-a-structural-proof-with-z3)
retains the original terminal sorts. It verified all 18 comparisons
whose proof method changed since `03f0e36ad1a` at two rows. These were
Decorrelation 13 events 3–10, Decorrelation 65 events 6–11 and
Aggregation 10 and 62 events 2 and 8. The packaged verifier reproduced
all 18 proofs on lowered plans. All eight altered nested predicates
produced counterexamples. On TPC-DS Q6, Q14 result 2 and Q54 the explicit
check rediscovered the success-versus-error witnesses. Fixing those rows
and querying each outcome separately confirmed that only the before
plan could error and only the after plan could succeed.

At three rows the packaged verifier now proves all 14 Decorrelation
comparisons with `--explicit-rows`. Events 3–7 of Decorrelation 13
previously stayed `UNKNOWN` at three rows even with a 180-second
solver deadline. The table shows wall time per pair on those five
events, run serially with `--timeout-ms 60000`. Other work was running
on the host. A short deadline or high load can still change a verdict
to `UNKNOWN`.

| Rows per table | Explicit proofs | Median seconds | Slowest seconds |
|---|---:|---:|---:|
| 3 | 5 / 5 | 2.03 | 2.95 |
| 4 | 5 / 5 | 1.86 | 3.99 |
| 5 | 5 / 5 | 2.85 | 4.64 |
| 6 | 5 / 5 | 6.30 | 26.69 |

The normal verifier proves all 14 through a common terminal sort and
bag equality. The four AVG comparisons have the separate arithmetic
limitation described above.

### Diagnosing scalar cardinality gaps

The verifier now proposes an input restriction and checks the full pair
again. We audited 110 comparisons at both two and 10¹⁸ rows. These include
the 100 cases below, three later adjacent events, four frozen TPC-DS stages
and three whole logical plans. They overlap the totals above. All 220
unrestricted checks stayed `UNKNOWN`. Of these, 218 returned a
`restricted_proofs.scalar_lookups` proof. At the time of this audit,
Q54 scalar inlining and the whole Q54 plan each needed a calendar
dependency together with one of three [Decimal restrictions](#earlier-stage-measurements)
at 10¹⁸ rows. [Matching visits](#q54-range-comparisons) has since
removed the Decimal restriction for both comparisons.
All 224 alternatives verified when replayed with the standalone command.

For each of the 218 lookup proofs we changed a one-row limit to two,
or replaced a dependency with a limit of two rows per determinant tuple.
All 218 controls returned `UNKNOWN`. With the proposed restrictions,
`--explicit-rows` independently proved the 96 generated and seven
adjacent pairs at two rows.

The four open adjacent scalar comparisons and 96 generated scalar cases all
proved at both bounds when the scalar lookup could return at most one row.
To reproduce these **conditional** results, add the indicated argument
to the [single-pair command](README.md#check-a-captured-rule-change).
Use these results only where the data or schema guarantees the restriction.
The unrestricted verdicts above remain unchanged. At both bounds all
100 unrestricted cases include an example with two lookup rows and no
probe rows.

At two rows, fixing these 100 inputs and the four frozen scalar examples
in the [timing model](native_adapter/README.md#checking-when-a-logical-rewrite-demands-a-scalar)
reproduced every reported failure site. For 103 examples, checking at
the producer gives success before and error after. For the other example,
TPC-DS Q14 result 2 Logical Rewrites I, both plans error. Checking at
the consumer gives two successes on all 104 inputs. These examples show
why evaluation timing matters. They leave the unconditional verdict open.

| Case | Additional argument | Proofs at 2 rows | Proofs at 10¹⁸ rows |
|---|---|---:|---:|
| Decorrelation 66 event 2, uncorrelated scalar | `--table-rows /Root/t2=1` | 1 / 1 | 1 / 1 |
| Decorrelation 67, 68 and 69, lookup on `b` | `--max-key-rows /Root/t2:b=1` | 3 / 3 | 3 / 3 |
| Generated scalars, lookup on `k` | `--max-key-rows /Root/rhs:k=1` | 96 / 96 | 96 / 96 |

Decorrelation 68 also proves under the weaker dependency
`--determines /Root/t2:b=c`. The lookup groups by `c` before applying
the count check. It can therefore accept repeated values for the same
key. See [the grouping argument](TRUSTED_CORE.md#scalar-timing-and-complete-results).
For required `c`, fixing `--integer-range /Root/t2.c=7..7` also works.
The same dependency and range leave 67 and 69 open because those
lookups count every matching row.

As a control, restricting `t2.c` instead of `t2.b` left all three
unknown at both bounds. Restricting `rhs.v` instead of `rhs.k` left
72 unknown at both bounds. The other 24 filtered on `r.v IS NULL`.
The [per-key bound](native_adapter/README.md) counts NULL as a single
key, so it admits at most one row through that filter. Those 24 now
prove at both bounds under this alternate cap. At `c61318e6c3a` the
large-bound check reached the construction limit. The new
[row bounds](rbo_verifier/row_cardinality.py) track fixed NULL values
separately from present keys. Explicit two-row SMT confirmed all 24
proofs. Raising the cap on `rhs.v` to two restored all 24 unknowns
in the explicit check and in the ordinary check at both bounds.

The [scalar timing diagnostic](native_adapter/README.md#checking-when-a-logical-rewrite-demands-a-scalar)
at 10¹⁸ found a conditional counterexample for each of the 96 generated
queries under producer timing. Every example had two rows sharing
`rhs.k` and an empty `lhs`. Under consumer timing 48 projections and
five filters proved equivalent. The other 43 filters had a conditional
counterexample in which the original scalar was invoked before a row
was discarded. The two timing hypotheses can predict different error
sides. Neither one determines the unconditional verdict.

With `--search-scalar-witness`, the ordinary two-row check found
[`scalar_timing_example`](native_adapter/README.md#checking-when-a-logical-rewrite-demands-a-scalar)
on all 96 generated cases. The 48 projections and five filters gave
a producer conflict with an empty probe. The remaining 43 filters
gave a pair of databases ruling out every fixed choice. An independent
check evaluated the SQL predicates on the reported rows. Both right
rows must pass the inner predicate and have the same lookup key. For
each paired conflict the added left row matches that key but fails the
outer predicate. The original filter invokes the subquery on that row.
The rewritten filter discards it before the modeled consumer.

In [native replays](runtime_ut/README.md#correlated-lookup-for-a-discarded-key)
legacy returned an empty result and new RBO raised a scalar cardinality
error on all 96 empty-probe examples and all 43 additional filtered
examples. These executions compare complete optimizer modes. They
cannot identify which intermediate rewrite caused the difference.

### Discarding duplicate lookup rows

The [mutation test](native_adapter/tests/check_keyed_scalar.py) takes the
128 generated scalar queries without an inner ORDER BY. On a copy of
each captured logical result it inserts a grouping step immediately
before the COUNT/MIN lookup. Two rows with equal lookup key and payload
now count as one. This can suppress the error for a scalar subquery
returning two rows, even when both payloads are NULL. The change is
deliberate and makes no claim about an actual optimizer rewrite.

Run from the verifier directory with the [imported stage corpus](offline/README.md)
from `tools.generate_rules`. The test verifies the SQL, schema and plan
digests and modifies only the in-memory plans.

```bash
python3 -m native_adapter.tests.check_keyed_scalar "$corpus" --solver "$solver" --workers 18
```

Both ordinary verification and explicit row SMT at two rows per table
gave the following results. The test independently checked each decoded
witness against the generated SQL predicates.

| Lookup | Cases | Result |
|---|---:|---|
| Unique lookup key | 32 | Proved equivalent |
| Duplicate can reach a required comparison | 36 | Error before, success after |
| Duplicate can reach a returned scalar | 44 | Error before, success after |
| NULL can prevent a required comparison or a key match | 16 | Unknown |

At `9f55582487a` both checks left all 96 nonunique cases unknown.
At `a8d2e034e75` the [scalar demand check](TRUSTED_CORE.md#scalar-timing-and-complete-results)
established the 80 errors above. As a separate check on global scalars,
`python3 -m native_adapter.tests.check_global_scalar` with `RBO_Z3`
set agreed with an independent evaluation on 100 databases per case
for 1,440 comparisons. It found 312 proofs, 840 counterexamples and
288 unknowns.

To check a computed column alongside the existing outputs, repeat the
mutation test with each of these projections.

```bash
for projection in opaque suffix; do
  python3 -m native_adapter.tests.check_keyed_scalar "$corpus" --solver "$solver" \
    --workers 18 --projection "$projection"
done
```

The extra column is either an arbitrary total function of the probe ID
or `EndsWith($s, "b")`. At `5d4cb3f4974` each variant left all 96
nonunique cases open. At `96337425824` the [witness check](TRUSTED_CORE.md#checking-a-witness-with-abstract-functions)
confirmed 36 differences per variant where a filter reads the scalar.
At `b4cf1c88274` following direct copies next to computed columns
confirmed the other 44 where the query returns the scalar. Both variants now
give the same counts as the table above in ordinary and explicit mode.
Each witness passes the independent SQL predicate check. These are
deliberate edits to the same 128 inputs, outside the frozen results.

For the 64 queries returning a scalar, repeat the duplicate elimination
test with a result limit. The script checks the selected probe ID in
each decoded witness. An unordered limit must fail for every eligible
choice of probe.

```bash
for page in first second any; do
  python3 -m native_adapter.tests.check_keyed_scalar "$corpus" --solver "$solver" \
    --workers 12 --page "$page"
done
```

| Page | Proved | Error removed by the mutation | Unknown |
|---|---:|---:|---:|
| First by ascending ID | 16 | 44 | 4 |
| Second by descending ID | 16 | 44 | 4 |
| Any one row | 16 | 44 | 4 |

At `8dd1cbbd386` the same pages gave 16 proofs and 48 unknowns each.
Both ordinary and explicit two-row checks now reproduce the table,
including with `--projection opaque` and `--projection suffix`.
The four remaining cases filter for NULL on the probe key before
an ordinary equality lookup. An unused group can still fail at its
producer. The [page analysis](TRUSTED_CORE.md#scalar-timing-and-complete-results)
keeps that uncertainty in the verdict.

To keep both lookup implementations unchanged, add the same ordered
page to the original Initial and last logical plans in memory. The
command checks both positions above at 2, 3 and 10¹⁸ rows per table.

```bash
python3 -m native_adapter.tests.check_keyed_scalar "$corpus" --solver "$solver" \
  --workers 12 --compare-pages
```

Of the 384 comparisons, 96 prove on the lookup table's primary key.
All 288 others remain open. The command separately proves each of
them with `--max-key-rows=/Root/rhs:k=1` at its requested bound.
At `fc85b822087` the same inputs gave 96 proofs, 144 unknowns and
144 unsupported comparisons. Of the latter, 96 tried to use a matched
guard reduction for a returned prefix and 48 exceeded the explicit
row budget after an offset. The [producer check](TRUSTED_CORE.md#scalar-timing-and-complete-results)
now handles both groups.

### Scalar subqueries under outer limits

The separate 102-query suite varies the correlation key, NULL tests,
scalar projection or comparison, and result ordering and slicing. The
default 2,304 generated inputs and the frozen benchmarks are unchanged.
Run from the verification directory with a fresh work directory.

```bash
work=$(mktemp -d)
python3 tools/generate_rules.py --scalar-limits "$work/inputs"
prefix_capture/bin/kqp_rbo_prefix_capture --schema "$work/inputs/schema.sql" \
  --query-dir "$work/inputs/queries" --query-mode generic --native-structure \
  --rbo-final --rbo-transformation-prefix-output "$work/final"
p="$work/final/skip-00-13.sql"
bin/kqp_rbo_verify --native-endpoint "$p/native-structure-0.json" "$p/native-structure-1.json" \
  --row-bounds 1 2 1000000000000000000 --solver "$RBO_Z3"
```

| Result shape | Rows per table | Proved | Counterexample | Unknown | Unsupported |
|---|---:|---:|---:|---:|---:|
| Full sort or positive limit | 2 | 13 | 65 | 0 | 0 |
| Full sort or positive limit | 10¹⁸ | 13 | 65 | 0 | 0 |
| Zero limit | 2 | 4 | 0 | 20 | 0 |
| Zero limit | 10¹⁸ | 4 | 0 | 20 | 0 |

All 102 one-row checks proved. Explicit two-row SMT agreed with the
ordinary two-row verdicts. For the 78 nonzero cases a lookup on the
right primary key proves even at the larger bound. The other 65 expose
the same error timing issue. The [broadcast check](TRUSTED_CORE.md#scalar-timing-and-complete-results)
establishes that a join must read the duplicate group even with an empty
probe. On all 65 decoded databases, legacy returned zero rows and new RBO
raised a scalar cardinality error with status `PRECONDITION_FAILED`.

At `d3720f22a70`, changing the offset in 11 of the primary-key cases
and reversing the sort in nine gave 20 negative controls. The large
proof declined each change. Ordinary and explicit two-row checks found
a counterexample in every case. The standalone verifier also reproduced
all 15,188 earlier verdicts field for field.

The four zero-limit proofs use a lookup on the primary key. In each
of the 20 other cases a separate check proved the full endpoint at
both bounds with `--max-key-rows=/Root/rhs:k=1`. The unrestricted
verdict remains open. All 24 report `LIMIT_ZERO_ITERATOR` even when
the captured plans prove equivalent.

The runtime controls used empty `lhs` and one or two `rhs` rows with
distinct IDs starting at zero, `k = 0` and `v = 0` (NULL for case 01).
All 312 nonzero runs matched the expected result or scalar error.
For the 24 zero limits all legacy runs and all sorted new RBO runs
returned zero rows. The 24 unsorted new RBO runs returned zero rows
eight times, raised a scalar error once, and hit the known
[WideFetch failure](FINDINGS.md#a-single-empty-column-table-reproduces-the-limit-0-execution-errors)
15 times, including eight one-row controls. These are counts from one
run. A zero limit does not require the join to fetch a row, and the
captured plans do not model later MiniKQL iterator failures.

### Additional physical endpoints

The Initial-to-Final audit at `63ea0bf277f` used the standalone verifier,
Z3 4.16.0 and two modeled tasks. These comparisons are separate from
the frozen rule and benchmark counts. Each row bound ran independently.

| Input set | Maximum rows per table | Proved | Counterexample | Unknown | Unsupported |
|---|---:|---:|---:|---:|---:|
| Generated scalar lookups | 2 | 288 | 96 | 0 | 0 |
| Generated scalar lookups | 10¹⁸ | 288 | 96 | 0 | 0 |
| Four additional suites | 2 | 208 | 4 | 1 | 0 |
| Four additional suites | 10¹⁸ | 198 | 4 | 11 | 0 |

Compared with `7ee59341a29`, eight of 1,194 reports changed. The
[error direction](TRUSTED_CORE.md#which-plan-failed) now reads
`witness_error_side: after` for Decorrelation 66–69 at both bounds.
The saved rows stayed identical. All 100 counterexamples at each bound
now identify the failing side. To check this separately, we pinned
each saved database in a fresh explicit two-row model and asked Z3
about success and error on each side, leaving routing and legal choices
free. All 800 answers agreed. Success was possible only before the
rewrite and error only afterward. These checks use the same evaluator
as the original comparison.

The [explicit two-row audit](README.md#cross-check-a-structural-proof-with-z3)
at `5448b2a426a` used the same archive digests and checked all 597 endpoints. With a
10-second solver budget, it confirmed 492 proofs and reproduced all
100 counterexamples. No check needed a retry. There were no conflicting
verdicts.

| Input set | Matching proofs | Matching counterexamples | Inconclusive cross-checks |
|---|---:|---:|---:|
| Generated scalar lookups | 288 | 96 | 0 |
| Four additional suites | 204 | 4 | 5 |

Aggregation 06, 69, 70 and 71 needed the structural argument. The
[explicit binary64 check](TRUSTED_CORE.md#structural-proofs-and-binary64)
requires agreement for every pair of independent schedules. All four
returned an abstract mismatch within the first deadline.
JsonValueDistinct 01 remained unknown in both modes. The two paths
share the adapter, type checks and scalar model. A matching two-row
check provides no independent evidence for larger inputs.

Aggregation 25, 57 and 58 previously timed out after 60 seconds. The
[integer SUM encoding](rbo_verifier/aggregate.py) now postpones wrapping
selected partial sums until the final addition. All three proved within
the first deadline. As a control, changing the last final SUM to MAX in
copies of the translated plans for Aggregation 22, 25, 42, 44, 46, 47,
57 and 58 produced eight two-row counterexamples. For every witness,
the rows shared a group and an independent calculation confirmed that
the wrapped sum differed from the maximum of the two singleton partials.

At `8580a375b15` the same budgets left 28 explicit checks inconclusive.
The [staged lookup check](TRUSTED_CORE.md#unique-lookups-across-tasks)
reduced the Final sort in SubqueryInProjection 06 from 98 candidate
slots to two at the same two-row bound. The first unmatched-outcome
formula shrank from 9,911,794 to 18,941 bytes. SubqueryInProjection 10
keeps its six binary choices. Enumerating all 64 joint assignments
lets the solver check both unordered limits without quantifiers.

All 384 scalar queries come from the `scalar` family of
[generate_rules.py](tools/generate_rules.py). The exporter SHA-256 was
`bf606c2efb75c3fd0b9cc10fc0c7eec965cf70ac7e43286ed9963d12e6ccc80b`.
All 256 ordered lookups with LIMIT and all 32 unique-key lookups proved
at both bounds. As a control, reversing the ordering in just the physical
Window changed the two-row verdict to a counterexample in 120 of 256
copies. The other 136 had a unique key (64), only NULL payloads (48),
a comparison against NULL (18) or a NULL probe key (6).

The 96 remaining queries exhibit the [same scalar timing issue](#diagnosing-scalar-cardinality-gaps).
For each one, the logical scalar need never be called on an empty probe.
The physical block join reads the checked broadcast build and encounters
two rows for the same key. At 10¹⁸ the report records `witness_row_bound: 2`.
Evidence about the physical endpoints leaves the intermediate logical rule verdicts unchanged.

To reproduce the generated cases, set `work` to a new directory and
`solver` to an existing Z3 executable. Run once from the verifier directory.

```bash
python3 -m tools.generate_rules "$work/inputs"
mkdir "$work/scalars"
cp "$work"/inputs/queries/*-scalar-*.sql "$work/scalars/"
prefix_capture/bin/kqp_rbo_prefix_capture --schema "$work/inputs/schema.sql" \
  --query-dir "$work/scalars" --query-mode generic --native-structure \
  --rbo-final --rbo-transformation-prefix-output "$work/final"
```

Subsequent checks use the saved files offline. This example restricts
the probe to zero rows. The expected counterexample exits with status 1.

```bash
bin/kqp_rbo_verify --native-endpoint --capture "$work/final/00-scalar-13.sql/attempt.json" \
  --rows 1000000000000000000 --table-rows /Root/lhs=0 --solver "$solver"
```

The [four suites](#offline-rule-coverage) contributed 211 single-root
Initial/Final archive pairs and two complete multi-result Final captures.
Each check had a 90-second solver budget. Decorrelation 66 through 69
showed the broadcast error at both bounds. Setting `--table-rows /Root/t1=0`
reproduced all four errors with an empty probe. Without that constraint,
the witnesses for 67 through 69 used two probe rows with keys −1 and 1
and a failing lookup group for the unrequested key 0.
For [66](FINDINGS.md#uncorrelated-scalar-on-an-empty-probe), the block
join has no keys. The control `--table-rows /Root/t2=1` proved both
bounds. For 67 through 69, two rows share a key. In 68 the two
matching rows have distinct values of `t2.c`, so both survive grouping.
At two rows, `--max-key-rows /Root/t2:b=1` proved 67 through 69.
The same restriction now proves all three at 10¹⁸. The grouped lookup
in 68 previously exceeded the construction limit at that bound.

For 67 through 69, the standalone and source commands agreed on
126 comparisons of the logical rule and the Initial-to-Final pair.
Each ran at two rows, at 10¹⁸ and with two explicit rows. The seven
domains were unrestricted, one or two rows per `b`, either direction
of a dependency between `b` and `c`, and the ranges 7 through 7 or
7 through 8 for `c`. Each mode gave five physical proofs and 16
counterexamples. In every witness the lookup contained two rows
with a key absent from the probe. For 68 the two `c` values differed.
The logical rules had five proofs and 16 unknowns per mode.

All 208 proofs in the two-row replay used physical plan congruence.
Aggregation 63 now proves at both bounds. Both plans must evaluate
the [same checked DISTINCT key](TRUSTED_CORE.md#checked-distinct-keys).
The explicit SMT model confirmed the result at one and two rows.

The sole two-row unknown is JsonValueDistinct 01. At both bounds the
[one-row proof](TRUSTED_CORE.md#one-row-smt-for-distinct-and-limit)
reports the exact function equality needed for the plan comparison.
Across 12 paths the standalone endpoint checker identified that
condition on 24 pairs with matching path arguments and withheld it
on all 24 pairs with different paths. The original two-row model
also returned UNKNOWN in all 24 two-row cases. The native accessor
replay reproduced the [numeric collision](FINDINGS.md#json_value-can-change-distinct-results-on-columnshard-subcolumns)
on all 12 paths.

Nine queries that required explicit SMT at two rows on `7cd4cbfd417`
now prove structurally at both bounds. The table lists the additional
checks that let the verifier compare those plans.

| Queries | Key proof obligation |
|---|---|
| Decorrelation 12, 21, 61 | A private grouping or positive ROW_NUMBER prefix preserves every semi/anti join match. |
| Decorrelation 13, 25 | Retain a nested IN at its filter or prove a comparison rejects an empty scalar group. |
| Decorrelation 22 | Every disjunct fixes the same parameter tuple before grouping and HAVING. |
| Decorrelation 50 | Compare independent sibling membership tests before building a shared domain. |
| Decorrelation 65 | Bound the scalar inside IN to at most one row per tuple. |
| SubqueryInProjection 10 | Per-shard limits preserve the count of a gathered prefix. |

The 11 remaining cases at 10¹⁸ are as follows.

| Verdict | Cases | Reason |
|---|---|---|
| Unknown | Aggregation 05, 06, 10, 29, 30, 62, 69, 70, 71 | Integral reductions may round differently across tasks. |
| Unknown | Aggregation 07 | [Shared visit order for SOME](TRUSTED_CORE.md). A two-row table cap suffices. |
| Unknown | JsonValueDistinct 01 | The capture leaves the JSON storage accessor unspecified. |

For the nine AVG and STDDEV_SAMP cases, fresh captures matched all 18
original Initial and Final archive digests. Each report includes a checked
two-row proof and three rows for which two visit orders give different
results in the Initial group. An independent calculation reproduced both
results in each case. This explains why the arithmetic condition matters.
It does not establish a difference between the plans.

The reported `--native-condition` command with `--source-utf8-csv` left
all nine three-row examples `UNKNOWN`. With just the first two rows, all
nine returned `VERIFIED_BOUNDED_FOR_SOURCE_CSV`. Four grouped cases also
proved at the original 10¹⁸ table bound with at most two rows per key.
Use `--max-key-rows /Root/t1:b=2` for Aggregation 30, 62 and 70, or
`--max-key-rows /Root/t1:c=2` for 71. Raising only that limit to three
returned `UNKNOWN` in all four cases.

## V2.1 verifier results

The [revision comparison workflow](offline/README.md#compare-optimizer-revisions)
can check stage endpoints, adjacent candidate rules or every intermediate
plan on two revisions. Its selection tests used independent captures of the
same build and deliberately changed archives. In the transient-change test
only the second intermediate plan differed. The history and both endpoints
were identical. Full comparison selected the query and all 11 logical
checks passed on the unmodified candidate.

### Adjacent logical rewrites

The same 213 inputs and 2,092 captured logical comparisons as v2 were
replayed with Z3 4.16.0 and verifier commit `cb380d13493`. The offline
source SHA-256 was
`81c0086dbf5ebbbf581c2da81e23ac69fb6410ebee094db3c34ec236f2401ec3`.
The two-row run used 20 workers and the large run used 26. Each comparison
had a 45-second solver budget. No extra UDF or input assumptions were supplied.

| Suite | Inputs with every captured logical comparison proved at 2 rows | Logical proofs at 2 rows | Changed logical proofs at 2 rows | Logical proofs at 10¹⁸ rows |
|---|---:|---:|---:|---:|
| Subqueries, constant folding and JSON | 79 / 88 | 1,114 / 1,130 | 701 / 717 | 1,066 / 1,130 |
| Aggregation | 71 / 71 | 553 / 553 | 198 / 198 | 538 / 553 |
| Joins | 10 / 10 | 79 / 79 | 29 / 29 | 79 / 79 |
| Generated digest calls | 44 / 44 | 330 / 330 | 83 / 83 | 330 / 330 |
| **Combined** | **204 / 213** | **2,076 / 2,092** | **1,011 / 1,027** | **2,013 / 2,092** |

All 213 inputs reached the verifier with zero unsupported logical checks at
two rows. This counts only captured comparisons. The v2 captures lacked
inputs for [five initial pruning events](#first-event-on-a-later-root).
The two-row sweep met the 95% proof targets and exited 1 for these gaps.
Including post-logical events, 3,304 of 3,343 comparisons proved, with
17 unknowns and 22 unsupported. At 10¹⁸ rows, 948 of 1,027 changed logical
comparisons proved, below the 95% target. The remaining 79 logical checks
at that bound comprised 77 unsupported and two unknowns.

| Open logical inputs at 2 rows | Comparisons | Reason |
|---|---:|---|
| Decorrelation 62, 63 and 64 | 9 | Solver deadline on correlated sorts and limits. A separate 90-second retry closed 62 event 4 and 63 event 2. |
| Decorrelation 66 through 69 | 5 | A scalar producer can check a group even when no outer row needs it. Five other scalar checks now prove by modeling mandatory errors. |
| UdfConstantFold 01 and 05 | 2 | Abstract DyNumber equality can disagree with the folded Boolean. |

All 29 previous logical rejections in Aggregation 07, 10, 11 and 62
proved at two rows. Integer SOME uses shared visitation order. Distinct
integer and Decimal averages preserve the individual deduplication
masks, state producers and typed null pads.

The mutation run repeated the v2 settings on each suite. All 26 negative
controls produced replayable witnesses and all four equivalent controls
proved. Of 56 edits to captured plans, 37 produced replayed witnesses,
17 proved equivalent and two remained inconclusive in the explicit row
cross-check. This includes all ten digest mutations that were inconclusive
in v2. The verifier established that no choice of the function results
could prevent the mismatch on those inputs. These are deliberate edits.

The v1 audit reproduced all 4,302 current reference records. At two rows,
the 886 intermediate comparisons gave 878 proofs, five unknowns and the
three known success-versus-error witnesses for TPC-DS Q6, Q14 result 2
and Q54. All three witnesses replayed. Of 389 whole logical results,
385 proved. Q6, Q14 result 2 with spilling, Q17 and Q54 were unknown
at the whole-plan boundary in that audit.

### Generated query checks

`tools.generate_rules` produced 2,304 distinct read-only queries from 64
combinations of link key and left and right predicates. Each was captured
once in generic mode through `Inline duplicated definitions`. Each
comparison checks Initial against the last logical plan with two rows
per table and a 10-second solver deadline. The run used 40 workers.
These cases are additional to the 213 regression inputs.

| Family | Proofs | Unknown | Output type mismatch |
|---|---:|---:|---:|
| Outer join | 352 | 0 | 32 |
| Membership | 384 | 0 | 0 |
| Scalar subquery | 138 | 246 | 0 |
| Grouped aggregate | 384 | 0 | 0 |
| Correlated aggregate | 384 | 0 | 0 |
| Ordered limit | 164 | 188 | 32 |
| **Total** | **1,806** | **434** | **64** |

The 434 unknowns include 96 scalar domain exclusions and 338 solver
timeouts. Timing affects this split. No generated query yielded a concrete
data counterexample. Every schema mismatch narrowed an optional ID to
a required ID after a filter rejected NULL on the padded side. Replaying
adjacent events localized the first difference to `Push filter into join`
on `02-outer_join-01.sql` at event 2, `08-outer_join-02.sql` at event 3 and
`10-top-34.sql` at event 3. See the [subsequent native check](FINDINGS.md#outer-join-output-nullability).

## Offline rule coverage

The [v2 rule workflow](offline/README.md#check-a-rule-across-queries) checks
adjacent transformations on 166 SQL queries from the YDB regression tests and
47 generated queries. These inputs produced 218 optimizer roots. The original
[stage release](#offline-stage-release) remains a separate regression set.

The run used Z3 4.16.0 and the `generic` preparation mode. The exporter was
built at `64756bfd1d632e47314235cf5bcb7bac5e9debd0`. Its binary SHA-256 was
`70273ff17571e3d6f125c8588e60debc0ee698d52056d658be8c33b85fd469df`.
The verifier at `30e624dac52` had offline source digest
`4bdd2180640082f15a68a733df97ee12e46b8c448ffce6175f3dfe3ac539f283`.
No extra UDF contracts or data restrictions were supplied.

Logical coverage stops before Physical rewrites I. Each comparison uses
the same Initial observation and adjacent ordinals with matching history.
Both rule applications and atomic stage commits count. A change in archive
bytes includes metadata changes. The two-row target is 95% proofs for the
entire logical set and independently for changed logical comparisons.

| SQL suite | Inputs | Logical proofs at 2 rows | Changed logical proofs at 2 rows | Logical proofs at 10¹⁸ rows | Changed logical proofs at 10¹⁸ rows |
|---|---:|---:|---:|---:|---:|
| Subqueries, constant folding and JSON | 88 | 1,111 / 1,130 | 698 / 717 | 1,066 / 1,130 | 653 / 717 |
| Aggregation | 71 | 524 / 553 | 184 / 198 | 513 / 553 | 173 / 198 |
| Joins | 10 | 79 / 79 | 29 / 29 | 79 / 79 | 29 / 29 |
| Generated digest calls | 44 | 330 / 330 | 83 / 83 | 330 / 330 | 83 / 83 |
| **Combined** | **213** | **2,044 / 2,092** | **994 / 1,027** | **1,988 / 2,092** | **938 / 1,027** |

At two rows, 547 of the 571 individual logical rule applications proved
(95.8%). The other 1,521 logical events were atomic stage commits. Including
post-logical events, 3,260 of 3,343 comparisons proved. There were 63
unsupported comparisons and 20 unknowns. No new counterexample surfaced.
With 32 independent guards, the median recorded verifier process time was
1.38 seconds and the 95th percentile was 1.60 seconds. These timings include
Python startup and exclude native capture, corpus validation and reporting.

Of 3,348 events before stage assignment, 3,343 had reliable adjacent
captures in v2. The missing inputs were for the first pruning event on roots
1 through 4 in `UdfConstantFold-01.sql` and root 1 in `UdfConstantFold-05.sql`.
Earlier roots can modify shared expressions after Initial. The importer
reports these five gaps for the old files even when the numerical coverage
target is met. The two-row sweep exited 1 with `meets_coverage: true` and
`passed: false`. At 10¹⁸ rows the changed subset fell below 95%. The
[current exporter](#first-event-on-a-later-root) closes all five gaps.

The two-row logical gaps were concentrated in the following inputs.

| Inputs | Comparisons | Reason |
|---|---:|---|
| Aggregation 07, 10, 11 and 62 | 29 | SOME needs a model of row choice. DISTINCT AVG and the expanded partial states are outside the admitted forms. |
| Decorrelation 62 through 64 | 7 | Z3 reached the deadline on correlated sorts and limits. |
| Decorrelation 66 through 69 | 10 | Scalar cardinality exclusions were reachable. |
| UdfConstantFold 01 and 05 | 2 | Abstract DyNumber equality could disagree with the folded Boolean. |

The mutation run used `--per-kind 5 --timeout-ms 30000` separately on
each suite. All 26 negative controls produced witnesses that replayed
in explicit row SMT and passed the independent Python checks. All four
equivalent controls proved. Among 56 mutations of captured after-plans,
27 produced replayed witnesses, 17 were equivalent at two rows and 12
were inconclusive. The latter comprised ten abstract digest mismatches
and two incomplete explicit SMT checks. None contradicted a bounded proof.

The v1 audit reproduced all 4,302 reference records. These comprised 886
two-row stage pairs, 94 intermediate-bound checks, 778 whole-plan checks
and 2,544 large-bound results. The two-row stage set had 878 proofs, five
unknowns and three replayed counterexamples. On TPC-DS Q6, Q14's second
result with spilling, and Q54, the input can fail before the rewrite and
succeed after it. The audit also rechecked 66 rounding examples, 17 scalar
guard cases and 53 conditional results. These diagnostics add no unrestricted
proofs to the counts.

## Offline stage release

The **New RBO verifier v1** archives contain the frozen native stage
corpus, whole plans and per-case results. The exact exporter source
revision is unconfirmed. The release checker pins the manifest and
reference by SHA-256, including the Initial observation for every pair.
The archive checksums are recorded below in `sha256sum` format.

```text
b9680a0bba339d9522a6e8ab78861eb80a55eeb15ab4efbd7e7a5a1363b9e841  rbo-logical-stages.tar.gz
65e2df8964ffe0a482bfb4a360b322cd4594d274e9b9785179d64c1562f07f67  rbo-whole-plans.tar.gz
```

Extract `rbo-logical-stages.tar.gz` and run from the repository root on Linux
with an existing Z3 executable. Use a fresh output directory for each run.

```bash
export PYTHONPATH="$PWD/ydb/core/kqp/opt/rbo/verification"
corpus=/path/to/rbo-logical-stages
solver=/path/to/z3
python3 -m offline run "$corpus" --output stage-run --solver "$solver" \
  --rows 2 --solver-ms 60000 --construction-ms 60000 --wall-seconds 240 \
  --search-scalar-witness
python3 "$PYTHONPATH/benchmark_ut/check_stage_release.py" --baseline current \
  --replay-errors-with "$solver" "$corpus" stage-run
```

The expected exit code from `offline run` is 1 because three cases differ
and some are inconclusive. The checker returns 0 for an exact match.
Use `--baseline current` for the latest verifier. For historical replay,
the default `--baseline v1` requires all eleven original gaps to stay
inconclusive. It reports seven new proofs as differences, one each for
TPC-DS Q6, Q14, Q17 and Q54 and three for Q58.
It accepts one complete run or disjoint runs covering the full set with
the same settings, verifier, Python and solver. It checks case identities,
the original observation and both plan hashes, bounds and verdicts. Every
proof needs a method, every counterexample needs decoded rows, and every
known inconclusive result needs its recorded reason. A timeout in place
of a known model limitation counts as a difference.

The optional `--replay-errors-with` check uses the solver binary recorded
in the receipts. It evaluates both original plans again, fixing the database
to the saved rows, including NULLs and absent rows. For each of the three
counterexamples, it requires that only error is possible before filter
pushdown and only success afterward. It also checks that no model exclusion
is reachable on those inputs. The report includes all solver answers under
`error_replays` and identifies the verifier used for replay. This works
with either baseline and needs no running YDB.

### Earlier stage measurements

The two-row replay on the same 886 captures decided 881 cases. It retained
all three counterexamples. All 878 proofs used structural methods. Since
v1, three [checked filter proofs](#checked-scalar-filters) closed stages in
TPC-DS Q6, Q14 and Q54, and three membership proofs closed stages in Q58.
Q58's scalar lookups are demanded inside the IN sets even on empty sales
tables. The [membership proof](TRUSTED_CORE.md) compares when both plans
fail and separately checks successful results. The four remaining scalar
obligations are in Q6, Q14's second result and Q54. The later
[repeated-match proof](#current-offline-results) closes Q17.

| Per-table bound | Stage proofs | Counterexamples | Inconclusive |
|---|---:|---:|---:|
| 2 | 878 | 3 | 5 |
| 3 | 870 | 3 | 13 |
| 10 | 864 | 3 | 19 |
| One million | 862 | 3 | 21 |
| 10¹⁸ | 856 | 3 | 27 |

| Suite | Captured stages | Proved at two rows | Proved at one million | Proved at 10¹⁸ |
|---|---:|---:|---:|---:|
| TPC-H | 120 | 120 | 120 | 120 |
| ClickBench | 117 | 117 | 117 | 116 |
| TPC-DS | 649 | 641 | 625 | 620 |

The standalone [batch check](offline/README.md#quick-batch-check) at
`77ead8d37fe` checked all five bounds in 37 seconds with 18 workers.
It reused 3,452 larger-bound proofs across the 4,430 results.
The statuses agreed with all separate two-row and large-bound runs and
the 47 separately checked cases at each intermediate bound. Both the
construction and solver budgets were 60 seconds per case. Scalar
witness search was enabled. At three rows, nine cases reached integral AVG rounding exclusions
and four reached scalar cardinality guards. At ten rows there were fifteen
AVG exclusions and four scalar guards. Each inconclusive case at these
two bounds has a replayed example of the arithmetic or scalar condition.
All 886 comparisons now fit within the construction limits at both bounds.

Q58 also proves from Initial to the last logical plan, without a calendar
constraint or intermediate captures. Its proof covers the original
sequence observation. With the whole-plan inputs below, 385 of 389
logical slots and 382 of 386 queries prove at two rows. At 10¹⁸, 372
slots and 370 queries prove. The [routed Final proof counts](#physical-endpoint-results)
are unchanged at both large bounds.

On `dfe2227b2bc`, the two-row stage replay took a median of 1.28 seconds
per case including startup. The 95th percentile was 2.40 seconds and
the slowest case took 5.46 seconds. The run used twelve parallel
single-CPU workers. At one million rows only TPC-DS Q84 filter pushdown
exceeded the row model. At 10¹⁸, nine stages exceeded it. The other
open stages reached a scalar guard or an arithmetic exclusion.

On `2e1090887ed`, every stage at the five bounds above and every whole
logical slot at two and 10¹⁸ rows has a proof, a counterexample or an
explicit reason for an inconclusive result. The two-row stage replay
took a median of 1.38 seconds per case with startup, a 95th percentile
of 2.50 seconds and a maximum of 5.88 seconds on twelve single-CPU workers.

At 10¹⁸, six stages and three whole logical slots previously stopped at
the row construction limit. The following historical run recorded
three [restricted proofs](native_adapter/README.md#bounding-decimal-sums-across-joins)
for each. [Current results](#current-offline-results) include unrestricted
proofs for both Q25 checks, Q54 logical rewrites I and two Q77 stages.
Each row below gives two alternative row bounds. The single-table
cap leaves the other tables at 10¹⁸. The third option limits the total
absolute amounts in the input columns.

| TPC-DS comparison | Uniform rows per table | Single-table cap |
|---|---:|---|
| Q25 filter pushdown and whole logical plan | 100,000,005,000,000 | `store_sales` ≤ 10,000,001,000 |
| Q54 logical rewrites I | 100,000,005,000,000 | `store_sales` ≤ 10,000,001,000 |
| Q54 scalar inlining and whole logical plan, with the calendar dependency below | 100,000,005,000,000 | `store_sales` ≤ 10,000,001,000 |
| Q77 shared subtree expansion, logical rewrites I, filter pushdown and whole logical plan | 50,000,002,500,000 | `catalog_sales` ≤ 2,500,000,250 |

In this run Q54 scalar inlining and its whole logical result required
`--determines /Root/test/ds/date_dim:d_moy,d_year=d_month_seq` for all
three alternatives. Replaying all 27 alternatives with explicit flags
reproduced the proof methods and original plan hashes. The separately
captured Q54 filter pushdown still has a two-row counterexample.

As a separate check, we measured seven Decimal columns across local
TPC-DS exports of store and catalog sales and returns. Each column's
absolute total fit its proposed cap. The largest was 526,247,064,652
cents for `ss_ext_sales_price`. All 73,049 date rows satisfied the
calendar dependency. Using the measured totals as explicit bounds
reproduced all nine proofs offline. These measurements apply only to
those exports. The proofs cover any inputs satisfying the stated bounds.

In alternating runs against `178a9014c53`, Q58 went from 2.38 to 1.11
seconds at two rows and from 1.77 to 1.11 seconds at 10¹⁸. Each figure
is the median of four fresh processes on one CPU, including startup.
The sum of medians for seven controls changed by less than one percent
at both bounds. The controls were TPC-DS Q5, Q12, Q14's first result
with spilling, Q18 and Q20, TPC-H Q1 and ClickBench Q1.

### Physical endpoint results

The [ordinary endpoint command](native_adapter/README.md#checking-a-large-physical-plan)
checked 386 frozen Initial-to-Final captures at three bounds under
the current model of main. At every bound, TPC-DS Q6, Q14 and Q54
have success-versus-error witnesses and TPC-H Q2 and Q15 have row
differences. Earlier measurements used a different Decimal key model.
The [diagnostic](TRUSTED_CORE.md#checked-restrictions-on-a-large-physical-endpoint)
supplies checked restrictions for the remaining open comparisons.

| Rows per base table | Proved as requested | Counterexamples | UNKNOWN with a verified condition | Unsupported |
|---|---:|---:|---:|---:|
| 2 | 380 | 5 | 1 | 0 |
| 1,000,000 | 370 | 5 | 11 | 0 |
| 10¹⁸ | 362 | 5 | 19 | 0 |

The 386 captures include 113 IMDB and 113 JOB cases, all proved at all three
bounds. Restricting this table to the 160 frozen TPC-H, TPC-DS and
ClickBench queries gives 154 proofs, five counterexamples and one
open result at two rows per table. At one million the counts are
144, five and 11. At 10¹⁸ the counts are
136, five and 19 respectively. The TPC-DS counts include the seven
queries captured with spilling enabled.

For a single result, `schedule_independent_projection` can prove some
columns together at the original bounds. Compared with `4ae7be9637a`,
only this field changed in 21 physical reports. All 15,188 logical reports
matched. The [projection check](TRUSTED_CORE.md#outputs-independent-of-rounding)
keeps the original order and slice. Each complete result remains `UNKNOWN`.

| Rows per base table | Open results with a projection | Newly covered at this bound |
|---|---:|---|
| 2 | 1 of 1 | TPC-DS Q17 |
| 1,000,000 | 7 of 11 | TPC-DS Q7, Q13, Q26, Q27, Q35, Q85 |
| 10¹⁸ | 13 of 19 | TPC-DS Q25, Q77 and ClickBench Q3, Q31, Q32, Q33 |

In Q17, positions 0, 1, 2, 3, 7 and 11 agree as one ordered result.
These are the three keys and all three counts. The check declined all
135 Q17 variants across the three bounds with an empty scan, changed
count input or output, reversed leading sort key or changed limit.
Two alternating runs per binary at two rows averaged 2.59 seconds of
CPU time before and 2.64 seconds after, including process startup.

Q17 is the only open endpoint at two rows. Replaying the query's joins
on the reported database gives a group of four store quantities
`[2, 2, 9007199254740992, 9007199254740992]`. Adding them in ascending
and descending order in binary64 gives means of 4503599627370497
and 4503599627370496. Even if all three quantity columns are limited
to 1 through 100, a group of `[7, 7, 9, 9]` gives sample deviations
of 1.1547005383792515 and 1.1547005383792517 in opposite orders.
These examples challenge assumptions of the conditional proof. They
leave the endpoint comparison open.

Q6, Q14 result 2 and Q54 return an error on Final and succeed on Initial.
The [physical check](TRUSTED_CORE.md#scalar-timing-and-complete-results)
traces demand from the positive LIMIT through Merge, local TopSorts and
block joins. The checker found two calendar rows and empty sales tables
at two, one million and 10¹⁸ rows per table. Explicit SMT replay fixed
every input cell for each of these nine witnesses, including both Q14
result slots. It ruled out an Initial error and a successful Final
execution. Removing the native block join evidence brought back the
timing exclusion in all nine controls. The [findings](FINDINGS.md#tpc-ds-q6-q14-and-q54-can-raise-a-scalar-error-with-empty-sales-tables)
include simpler inputs and the earlier engine results.

Run the [fixed-input replay](native_adapter/tests/check_scalar_endpoints.py)
from this directory on the extracted whole-plan archive. The command
reconstructs the three 10¹⁸ witnesses and checks both result statuses
for every slot, then repeats the controls without join evidence.

```bash
python3 -m native_adapter.tests.check_scalar_endpoints "$plans" --solver "$solver"
```

| Capture | Condition at 10¹⁸ rows |
|---|---|
| ClickBench Q3 | At most 274,877,906,945 rows, or a stable AVG on the whole group. |
| ClickBench Q10, Q31, Q32, Q33 | At most 274,877,906,945 rows per grouping key, or stable means. |
| ClickBench Q28 | At most 4,194,305 rows per CounterID, or stable means. The AVG argument is a stored string's byte length. |
| ClickBench Q4 and TPC-DS Q7, Q13, Q22, Q26, Q27, Q35, Q85 | Stable integral AVG for each reported group. |
| TPC-DS Q17 and Q39 | Stable AVG and sample deviation for the reported input groups. |
| TPC-DS Q25 and Q77 | A bound on fan-out or absolute Decimal totals. |
| TPC-DS Q84 | The concatenated names fit the byte limit. |

At one million rows ClickBench Q3, Q10, Q28 and Q31–33 prove without
extra conditions, as do TPC-DS Q25 and Q77. Q14 and Q39 use the two-result
spilling captures. All eight earlier restricted proofs for Q6, Q14 and Q54
also replayed. Their calendar dependencies rule out the failing counts.
Q54 at 10¹⁸ also uses bounds on Decimal inputs or table sizes.

In the earlier run at `cb3ba8e9e7c`, the standalone binary matched
all 22 affected queries at both bounds.
Separate commands reproduced all 27 restricted proofs and 28 conditional
proofs, including every result slot. Those counts overlap because some
queries have several sufficient conditions. Suppressing rows at a Final
scan in each slot separately defeated the proposed proofs in all 40
altered comparisons. Increasing each of the six ClickBench table limits
and five key limits by one left all eleven checks inconclusive.

For ClickBench Q3, Q10 and Q33 the compressed Initial groups give the
[two means below](#clickbench-q10-at-the-rounding-boundary). The source
and packaged checkers accepted a synthetic three-row export for Q3, Q4,
Q10 and Q33. With UserID values 1, 5 and 2⁵³, both reported the unstable
AVG on Q4. These examples test the arithmetic premise. They leave the
physical equivalence question open.

### Replaying the open comparisons

The standalone verifier checked 163 sets of replacement
bounds on the 134 open comparisons in the 4,302-comparison run. Each
set is an independent sufficient condition. A replay proves equality
under its own bounds and leaves the original verdict open.

| Comparison | Open at requested bounds | Checked sets of replay arguments |
|---|---:|---:|
| Frozen stages at two rows | 5 | 5 |
| Selected stages at three and ten rows | 32 | 32 |
| Stages and physical endpoints at 10⁶ and 10¹⁸ rows | 76 | 98 |
| Whole logical results at two and 10¹⁸ rows | 21 | 28 |

The [ordinary command](native_adapter/README.md#replaying-a-restricted-proof)
now suggests base table limits for all 18 remaining physical AVG and
sample deviation checks. It also reports both ClickBench Q10 alternatives
in the common format and supplies a byte limit for logical Q84.
Compared with `abe56b6d15a`, 24 reports gained `restricted_proofs`.
Eight Q39 reports now allow four inventory rows per key instead of
two. Two physical Q84 reports now need a limit on just one column.

In all ten open TPC-DS Q39 checks, four inventory rows per item and
warehouse suffice. Two rows would exclude every qualifying pair of
months. For example, take four different dates in 2001, two in January
and two in February. Give one item and warehouse quantities −1 and 2
in each month. The captured signed integer column admits both values.
Each mean is 0.5 and the ratio of sample deviation to mean is about
4.24, above both thresholds. This example illustrates the admitted domain.
It makes no claim about the generated TPC-DS data.

We widened one limit at a time in 52 standalone checks. These included
five rows per key for Q39, the next larger group or table for Q10,
one more byte for Q84 and wider integer intervals or row caps on the
physical aggregates. All 52 returned `UNKNOWN`. This measures where
the current proofs stop. It gives no counterexample beyond a limit.

We timed the 34 changed reports against `abe56b6d15a`. Each command ran
twice on each standalone binary in alternating order. Summing the mean
CPU time per report including solver time gave 66.49 seconds before and
68.96 seconds after. Median CPU time went from 1.60 to 1.71 seconds.

### Sufficient conditions for the open logical comparisons

The verifier can isolate a sufficient condition for every open logical
comparison in the two-row and 10¹⁸-row runs. These are separate checks
on the same plan hashes. They leave the unrestricted results above and
the three replayed counterexamples unchanged.

At two rows, all four open rewrites and three open whole logical
results need only the calendar dependencies for Q6, Q14 or Q54.
At 10¹⁸ the following options cover the 10 open rewrites and one
open whole logical result per listed query. The extra constraints
apply only to the corresponding query. The `replay_bounds` entries
under `restricted_proofs` give sufficient options for each capture.

| Query | Stages at 10¹⁸ | Sufficient options |
|---|---:|---|
| ClickBench Q10 | 1 | `--max-key-rows /Root/hits:RegionID=274877906945` |
| TPC-DS Q6 | 1 | `--determines /Root/test/ds/date_dim:d_moy,d_year=d_month_seq` |
| TPC-DS Q14 second result | 2 | `--determines /Root/test/ds/date_dim:d_dom,d_moy,d_year=d_date_sk` |
| TPC-DS Q22 | 1 | `--table-rows /Root/test/ds/inventory=274877906945` <br> `--integer-range /Root/test/ds/inventory.inv_quantity_on_hand=-32768..32768` |
| TPC-DS Q27 | 1 | `--table-rows /Root/test/ds/store_sales=274877906945` <br> `--integer-range /Root/test/ds/store_sales.ss_quantity=-32768..32768` |
| TPC-DS Q35 | 1 | `--table-rows /Root/test/ds/customer=274877906945` <br> `--integer-range /Root/test/ds/customer_demographics.cd_dep_college_count=-32768..32768` <br> `--integer-range /Root/test/ds/customer_demographics.cd_dep_count=-32768..32768` <br> `--integer-range /Root/test/ds/customer_demographics.cd_dep_employed_count=-32768..32768` |
| TPC-DS Q54 | 1 | `--determines /Root/test/ds/date_dim:d_moy,d_year=d_month_seq` |
| TPC-DS Q77 | 1 | `--integer-range /Root/test/ds/catalog_sales.cs_call_center_sk=0..5000000496` <br> `--integer-range /Root/test/ds/catalog_returns.cr_call_center_sk=0..5000000496` |
| TPC-DS Q84 | 1 | `--max-text-bytes /Root/test/ds/customer.c_first_name=2147483646` |

Q6 scalar inlining and its whole logical result now prove through 10¹⁸
with the calendar constraint. The independent two-row SMT model confirmed
both comparisons with structural shortcuts disabled. If the month sequence
may differ from day to day, both large-bound proofs decline. In Q84,
increasing the byte cap by one leaves Logical Rewrites II and the whole logical result open.

```bash
pair="$corpus/cases/tpcds-q6-r0-s0-inline-scalar-subplans"
python3 -m native_adapter verify "$pair/before.json" "$pair/after.json" \
  --observation "$pair/observation.json" --rows 1000000000000000000 --solver "$solver" \
  --determines /Root/test/ds/date_dim:d_year,d_moy=d_month_seq
```

Alternatively, `verify-moment-inputs` reports which before-plan
groups must have stable results across reduction orders. This covers
TPC-DS Q17, Q22, Q27 and Q35.
Q17 now proves directly at all five bounds. The diagnostic below
isolates the arithmetic. A `VERIFIED_BOUNDED_CONDITIONAL`
verdict leaves the arithmetic premise to be established separately.

```bash
pair="$corpus/cases/tpcds-q17-r0-s0-push-filters-before-inlining"
python3 -m native_adapter verify-moment-inputs "$pair/before.json" "$pair/after.json" \
  --observation "$pair/observation.json" --rows 2
```

### Per-key limits for joined averages

The [per-key diagnostic](native_adapter/README.md#using-per-key-limits-for-a-rounded-avg)
keeps the integer ranges in the table above. It replaces the lower
table cap with two limits on duplicate keys. All six comparisons below
prove at 10¹⁸ rows per table **under the listed conditions**. Each
key cap includes the NULL group.

| TPC-DS rewrite and whole logical result | First key and maximum rows | Second key and maximum rows |
|---|---|---|
| Q22 shared subtree expansion | `date_dim.d_month_seq` 151,348 | `inventory.inv_date_sk` 151,349 |
| Q27 shared subtree expansion | `date_dim.d_year` 524,288 | `store_sales.ss_sold_date_sk` 524,288 |
| Q35 IN/EXISTS inlining | `customer_demographics` grouped by gender, marital status and the three dependent counts, 524,288 | `customer.c_current_cdemo_sk` 524,288 |

With magnitude at most 32,768, each proper subtotal of an integral AVG
is exact through 2³⁸ + 1 contributors. Q22 admits twelve months, so its
bound is 12 × 151,348 × 151,349. Q27 tests one year. Q35 groups by
the five demographic fields, and each eligible demographic key can
contribute at most 524,288 customers. Both bounds are 524,288².
The [checker](TRUSTED_CORE.md) reproves every group and result column
on the original pair at the proposed limits.

All six proposals replayed with the verifier from `27a0529afc5`.
Raising either cap by one left each check open. With the first cap
set by the caller to 31, 366 or 512 respectively, the new verifier
proved the same comparisons with second caps of 738,919,104,
751,032,532 and 536,870,912. All three rewrite proofs also replayed in
reverse at the original suggested limits. In Q27 the verifier now keeps
both the smaller two-row proof and the per-key result when the caller
supplies the year cap and quantity range.

The new proof adds one structural check to these diagnostics. In two
alternating runs of each standalone binary on the same CPU per pair,
the sum of mean CPU times for the three rewrites rose from 7.14 to
7.67 seconds including startup. The verifier also checked 168 generated
pairs covering one to 1,024 selected months, three magnitude bounds
and four choices of existing key cap in both directions. It declined
all 168 changed filters and all 168 increases of one row per date.

Compared with `27a0529afc5`, only six of 15,188 logical reports
changed. Each gained the per-key result. All 386 physical reports
matched at three bounds. All 2,276 verifier tests and 61 inspector
tests passed.

### TPC-DS Q84 and evaluation of discarded names

The [logical Concat proof](native_adapter/README.md#checking-concatenated-lengths-on-eligible-rows)
compares the two original roots, including their selectors. At two rows
per table this replaces a chain of five rewrite proofs with one direct
proof for the whole logical result. The whole result, filter pushdown
and Logical Rewrites II all prove through ten rows per table.

For filter pushdown the [product proof](TRUSTED_CORE.md#filtered-products-feeding-logical-aggregates)
preserves each customer and store return occurrence in order through
four unique lookups. The name projection, sort and limit are unchanged.
The verifier can match any evaluation of a discarded name even when its
length could exceed the limit. Logical Rewrites II replaces Sort and
Limit with TopSort. That rewrite and the whole logical comparison still
report a byte condition from eleven rows on.

The same comparisons prove with at most ten customers, eleven store
returns and 10¹⁸ rows in each of the other four tables. Even if the joins
produce 110 rows, the other nine customers can fill only 99 positions.
The first 100 must include every eligible customer's name. With eleven
customers and ten returns, all 100 positions can come from the other
ten customers. These cases agree with the [native evaluation traces](FINDINGS.md#a-discarded-customer-name-can-raise-an-error-in-a-generated-q84-variant).
At `77ead8d37fe` we checked customer caps 1 through 11 against return
caps 1, 5, 9, 10, 11, 12, 25, 50, 99 and 100. Across the three pairs,
213 of 330 checks proved directly and 117 required the byte condition.
Each matched the independent test `(customers − 1) × returns < 100`.

Repeating that grid in each direction now gives 252 direct proofs and
78 conditional results per direction. Filter pushdown proves in all
110 cases. The other two comparisons each prove in the same 71 cases
as before. On the captured filter rewrite the verifier declined all 50
one-sided changes to predicates, concatenation, ordering or limit and
proved all 14 matching changes, counting both directions.

At 10¹⁸ rows without table caps, the whole result reports `UNKNOWN` and
the condition on the total byte length of each eligible name. A local
100,000-row TPC-DS customer export with the captured column header
had a maximum of 24 bytes including the separator. The filter rewrite
and whole result proved for this export with arbitrary data in the other five tables
within the bound. The size-only check also sufficed. The export with
header had 13,214,443 bytes and SHA-256
`a3eb0402dee7a7a718dec98a16d63176e166189227df12adf5ba69c4c7d657c7`.

### Combined byte limits

The [generator](tools/regression_inputs.py) puts a two-byte separator
between nullable strings, then orders by key and takes five rows.
It varies the byte checks before the projection, including the integer
width of each addition. On these 36 captured filter pushdowns the
standalone verifier went from 34 to 36 proofs at two rows and from
zero to 22 at 10¹⁸. Two of the gains at each bound also needed the
deduction that `a.id = b.id AND a.id != 7` implies `b.id != 7`.

The [independent check](native_adapter/tests/check_text_sizes.py) encodes
the captured predicates on one candidate join pair in Z3. It tests that
both plans admit exactly the same pairs. It then asks whether any admitted
pair exceeds the native byte limit. The calculation uses modular integer
addition at each node and tracks NULL separately from zero length.
All 22 large-bound proofs exclude overflow. In the other 14 cases a pair
can exceed the limit in the model. This alone does not establish a
difference in observable errors. The verifier returns `UNKNOWN` for those
cases. At two rows the limit cannot discard a matching pair.

Changing the separator in one plan from comma-space to semicolon-space
creates 36 deliberately incorrect rewrites. At one and two rows in both
directions, all 144 comparisons went from `UNKNOWN` at `30195be51c2` to
confirmed counterexamples. Each witness was feasible in a fresh explicit
row model. Both agreement and overflow were impossible on the pinned rows.
An independent SQLite check also ran the two projections on the reported
rows using the generated WHERE clause, a byte-counting LENGTH and inputs
small enough to exclude integer wraparound. These mutations test the
verifier. The unrestricted Q84 result remains open.

To reproduce from the repository root with `RBO_Z3` set to the solver path,
run

```bash
v=ydb/core/kqp/opt/rbo/verification
balance ./ya make --build relwithdebinfo -DRBO_LOW_MEMORY_LINK=yes "$v/prefix_capture/bin"
work=$(mktemp -d)
python3 "$v/tools/regression_inputs.py" "$work" --suite text-sizes
"$v/prefix_capture/bin/kqp_rbo_prefix_capture" --schema "$work/schema.sql" \
  --query-dir "$work/queries" --query-mode generic --native-structure \
  --rbo-stop-after-stage 'Push filters before inlining' --rbo-transformation-prefix-output "$work/inline"
PYTHONPATH="$v" python3 -m native_adapter.tests.check_text_sizes "$work/inline" --solver "$RBO_Z3"
```

### ClickBench Q10 at the rounding boundary

At 10¹⁸ rows, expanding the shared scan now proves by
[preserving the order-sensitive arm](TRUSTED_CORE.md#logical-aggregates-split-across-union-all).
The scan supplies both a distinct count and a rounded AVG. The count
arm contributes NULL to the average, so it can read the same bag in a
different order. Both plans allow the same possible results even when
two executions can disagree. For the separate aggregate expansion and
whole logical result, both checks prove four columns together at the
full bound. The fifth column, AVG(ResolutionWidth), also matches under
the [joint schedule condition](#possible-results-under-matching-reduction-schedules).
The ordinary verdict remains `UNKNOWN` for both comparisons.

The shared scan proved in both directions at 0, 1, 2, 3, 10, 10⁶,
2³⁸ + 1, 2³⁸ + 2 and 10¹⁸ rows. At two rows the explicit all-schedules
check was inconclusive even when comparing either plan with itself.
Regions can tie on the count. Explicit SMT proved the bags below the
sort at one through four rows in both directions. Adding RegionID as
a tie-breaker to test copies proved the complete sequences at two
through four rows. The release proof keeps the original sort.

Five alternating runs of both standalone binaries on each case used
the same CPU per bound. At 10¹⁸ rows the median CPU time was 1.070 s
for an inconclusive result at `4b60eea1bb3` and 0.942 s for a proof at
`48dd40e661f`. At two rows both proved, in 0.945 s and 0.976 s respectively.

Previously all three comparisons needed conditions at 10¹⁸ rows.
For each pair, `14d4caf1a66` proved equality up to 274,877,906,945 rows per
table. It also proved the requested 10¹⁸ bound with the RegionID limit
above. Both proofs replayed independently with the original observation.

At the next group size, the [compressed input](native_adapter/README.md#reading-a-large-avg-group-without-enumerating-its-rows)
keeps RegionID constant and assigns a different UserID to each row.
The ResolutionWidth runs give two possible means, −32,768 and
−32,767.999999999993. Whether introducing partial aggregation preserves
the possible reductions remains open. The verifier also proved all three pairs conditional on a stable
AVG for each region. Checking that condition on a synthetic six-row
CSV covered two groups, including the case where the before plan
already used partial aggregation.

Across 4,302 regression checks, only these three verdicts changed from
`UNSUPPORTED` to `UNKNOWN`. The 886 two-row stage comparisons matched the
current baseline, including the three error witnesses.

### Joint column proofs on open queries

The [ordinary logical command](native_adapter/README.md#comparing-possible-rounded-results)
can return `schedule_independent_projection` alongside `UNKNOWN`.
It proves the listed columns as a tuple with the original row multiplicities,
ordering and limits. It uses the original row bound and needs no matching
schedule premise. The full results remain open.

At 10¹⁸ rows per table this covers 4 of the 10 open rewrites and 4
of the 9 open whole logical results. Each row below gives the number
of proved positions **per comparison**, including the whole result.

| Query | Rewrites | Proved positions | Remaining outputs |
|---|---:|---:|---|
| TPC-DS Q27 | 1 | 6 / 7 | First average |
| TPC-DS Q35 | 1 | 15 / 18 | Three averages |
| TPC-DS Q77 | 1 | 2 / 5 | Three monetary totals |
| ClickBench Q10 | 1 | 4 / 5 | Average resolution width |

Q85 orders by reason first. The [leading key proof](TRUSTED_CORE.md#outputs-independent-of-rounding)
establishes the complete sequence of reasons returned by `LIMIT 100`.
The original Q85 change affected five of 13,302 reports. Four filter
pushdown reports at 3, 10, 10⁶ and 10¹⁸ rows gained this projection, as
did the whole logical result at 10¹⁸. The filtered product proof now
establishes all four output columns in all five comparisons.
The [Q10 check](native_adapter/README.md#comparing-possible-rounded-results)
proves RegionID, SUM(AdvEngineID), COUNT(*) and COUNT(DISTINCT UserID)
in their original top ten. The standalone rerun against `7153fb92d13`
changed only two of 13,302 reports. The aggregation expansion and the
whole query both gained this projection at 10¹⁸ rows. All full verdicts
were unchanged. All 2,032 verifier tests and 61 inspector tests passed.

An additional 36 native captures exercised the same expansion. Each
selected COUNT(*) together with one of three pairs of aggregates.

| First aggregate | Second aggregate |
|---|---|
| COUNT(DISTINCT id) | AVG(x) |
| SUM(b) | AVG(DISTINCT x) |
| AVG(DISTINCT a) | AVG(x) |

Use an Int64 primary key `id`, a nullable Int64 group key and three
choices for `x` on a column table. Column `a` is nullable Int64, `b`
is required Int64 and `c` is required Int16. Compare a global group,
groups by key, and the top ten groups ordered by either descending count
or ascending second average. All 36 proved at two rows. At 10¹⁸ rows
the four AVG(DISTINCT c) cases proved completely. Another 24 proved
every output except the averages. The remaining eight ordered by an
unstable average, so even the selected groups remained open.

Before the repeated-match proof, Q17 had six proved positions at two
rows. Across the five rewrite bounds and the two whole-result bounds,
57 reports had a projection.
The [replay](native_adapter/tests/check_reduction_projections.py)
selected those positions on the original plans and observation. All
114 comparisons in both directions proved. Adding any one omitted
position left all 322 attempts open. Inserting a false filter before
the raw group inputs on one side blocked all 114 projected proofs.
These controls test the proof boundary. They do not establish that
the mutated plans produce different results.

From the verification directory, supply the two case directories and
the JSON reports from the corresponding standalone corpus runs.

```bash
python3 -m native_adapter.tests.check_reduction_projections "$stages/cases" "$sweep" --workers 18
python3 -m native_adapter.tests.check_reduction_projections "$logical/cases" \
  "$whole_two" "$whole_large" --whole --workers 18
```

The [scan check](native_adapter/tests/check_scan_reductions.py) also
compares Decimal AVG and SUM together. The Python reference calculated
the complete aggregate argument tuple for every surviving input row.
The mixed Decimal case tested 2,256 ordered pairs of 48 plans on 243
rows including NULL, infinities and NaN. The verifier matched 80 pairs
and declined 2,176, agreeing with the reference throughout.

### Possible results under matching reduction schedules

At 10¹⁸ rows the ordinary logical command reports a
[conditional proof](native_adapter/README.md#comparing-possible-rounded-results)
under matching schedules for 5 of 10 open rewrites (four with rounding
and one with Decimal SUM) and 5 of 9 open whole logical results.
These counts assume matching schedules. The top-level verdict stays
`UNKNOWN`, even when the report also proves a subset of columns without
that assumption.

Compared with `6f8f22f8686`, four reports gained this condition at 10¹⁸.
They cover ClickBench Q10's aggregate expansion and whole logical result,
and two generated stages of `Aggregation-10.sql`. The standalone schedule
command reproduced all four. All previous fields matched across 15,188
reports. All 386 physical captures matched at all three bounds.

Compared with `3151f6b0f42`, 97 reports gained a nested schedule proof.
All previous fields matched across 15,188 reports. The dedicated command
reproduced the new proofs on all 96 distinct pairs of capture path and
bound. All 386 physical reports matched at all three bounds.

[The schedule check](native_adapter/README.md#comparing-possible-rounded-results)
in `357a04d4b6e` covered all 66 logical comparisons with an explicit
row example across the measured bounds. At 10¹⁸ this includes 15 stages and
10 whole logical result slots. At two rows it covers Q17's filter
pushdown and its whole logical result. All 66 outcomes are conditional
on the plans admitting the same joint schedules over matched input
tuples. The ordinary proof counts above are unchanged.

On the [Q17 seed](runtime_ut/tpcds_q17_seed.yql), binding the six tables
in the row evaluator gave the same four quantity triples before and
after both comparisons. They were `(4,4,4), (4,4,5), (5,5,4), (5,5,5)`.
An independent arithmetic check tried the 24 permutations and 22 ways
per permutation to form a binary merge tree or append a singleton with
a row update. Of these 528 choices, 96 gave the lower sample deviation
on all three fields and 432 gave the higher value on all three.
These counts describe the enumerated trees. They give no probabilities
or evidence that a specific executable plan admits each tree.

### Integer averages alongside DISTINCT reductions

Generate `mixed-averages` with [the input generator](tools/regression_inputs.py)
and capture through `Logical rewrites II` in generic mode. Use the first
snapshot as the observation for both directions. The 80 inputs cover
Int16 and Int64 averages, raw Double aggregates, grouped and global
results, filters and NULL tests.

| Rows per table | Proved at `6f8f22f8686` | Proved now | Unknown now | Unsupported now |
|---|---:|---:|---:|---:|
| 2 | 32 | 62 | 18 | 0 |
| 3 | 8 | 26 | 54 | 0 |
| 10¹⁸ | 0 | 20 | 60 | 0 |

Both directions agreed on every input. Each open comparison supplied
a joint schedule condition and a separate proof with a tighter input
bound. All 266 rechecks of the reported bounds proved. Of these open
comparisons, 246 also proved a subset of columns at the original bound.

At two rows, `--explicit-rows` with Z3 reproduced all 124 proofs and
36 unknowns. The structural checks used the split proof in 84 cases
and the projection proof in 40. For negative controls, replace
`IS NULL` by `IS NOT NULL` on the second result in just the expanded
plan of each of the 40 applicable inputs. Both directions lost the
structural and conditional schedule proofs at two and 10¹⁸ rows.
At one row explicit SMT found witnesses in all 80 directions, 68 by
disjoint outcomes and 12 by binary64 ground replay.

### Filtered integer averages in mixed groups

Generate `filtered-averages` with [the input generator](tools/regression_inputs.py)
and capture through `Logical rewrites II` in generic mode. Use the first
snapshot as the observation. Each of the 72 inputs combines an integer
AVG with a Double MIN, SUM or AVG. The filters vary the integer argument
and primary key bounds. An alternative such as `v BETWEEN 1 AND 3 OR k = 1`
allows every integer when the key is 1.

Each row counts both directions of every comparison. The previous binary
used explicit SMT for the 55 three-row proofs. Both runs used a 12-second
solver budget and a 20-second construction budget per bound.

| Rows per table | Proved at `643cf9b2145` | Proved now | Unknown now |
|---|---:|---:|---:|
| 3 | 55 | 120 | 24 |
| 10¹⁸ | 0 | 68 | 76 |

All 188 current proofs use the [split aggregate certificate](TRUSTED_CORE.md#logical-aggregates-split-across-union-all).
All 100 unknowns prove the Double column independently of rounding.
Replaying the reported input restrictions proved the complete result in
all 100 cases. The unrestricted checks at two rows with `--explicit-rows`
proved all 144 comparisons. Changing only the expanded plan's Double
filter from `x = 2.0` to `x = 4.0` or from `x > 0.0` to `x < 0.0` removed
both the structural and matching schedule proofs. Explicit SMT found
a one-row counterexample in every direction.

For inputs 26, 38, 50 and 62, limit each integer value to one occurrence
within its group with `--max-key-rows /Root/t:v=1` for global groups
and `--max-key-rows /Root/t:k,v=1` for groups by k. All eight directions
prove at 10¹⁸. Allowing two copies leaves all eight open. Using (k, v)
for the global cases or (k, id) for the grouped cases also leaves them open.

For a timing sample use forward cases 1, 13, 28, 40, 57 and 69. These
cover the three aggregate combinations with and without grouping. Each
run used six separate processes sequentially on one CPU, with a four-second
solver budget and 20 seconds for construction per query. Running the
previous binary first and then reversing the order gave 23.88 and
24.30 seconds at three rows, versus 5.59 and 5.60 seconds now. The
previous binary proved three and two cases respectively. The new one
proved all six both times. At 10¹⁸ the two timings overlapped (4.77
and 6.95 seconds previously, 5.02 and 5.64 now), with the number of
proofs increasing from zero to six.

### Mixed Double reductions

Generate `mixed-double` with [the input generator](tools/regression_inputs.py)
and capture through `Logical rewrites II` in generic mode. All 320 SQL
inputs produced two native snapshots. Each combines a DISTINCT reduction
with another reduction on a different Double field. Half have a filter.
The [split proof](TRUSTED_CORE.md#logical-aggregates-split-across-union-all)
checks each branch of the unordered union and the final merge.

The standalone verifier gave the same decisions in both directions.
Each row counts SQL inputs. At three and ten rows we checked the 128
cases with a stability argument independent of the bound. The 10¹⁸
run includes the remaining cases.

| Rows per table | Checked | Proved | Unknown |
|---|---:|---:|---:|
| 1 | 320 | 320 | 0 |
| 2 | 320 | 168 | 152 |
| 3 and 10, each | 128 | 128 | 0 |
| 10¹⁸ | 320 | 128 | 192 |

At two rows all 160 filtered pairs and eight unrestricted pairs with
two counts passed. The other pairs admit different representatives or
orders in the binary64 model. Of the 160 filtered pairs, 40 use ordinary
SUM or AVG on a fixed value. The proof for these uses the two-row bound.

The [explicit SMT check](TRUSTED_CORE.md#unordered-aggregate-inputs)
independently proved all 640 directions at one row. We also checked all
336 directions with a structural proof at two rows. All 336 passed with
a ten-second solver budget. At `0794edcda37` the same standalone run
proved 312 and needed a longer timeout for the remaining 24.

As negative controls we removed DISTINCT from COUNT or SUM, replaced AVG
with SUM, or exchanged MIN and MAX in one snapshot. With two explicit
rows and a ten-second solver budget, all 40 directions gave replayed
counterexamples. At `0794edcda37` the standalone run found 17, increasing
to 21 with a sixty-second retry. Of the 40 current witnesses, 24 need
only disjoint outcomes and 16 use sampled arithmetic. For example, on
the two distinct values 1 and 0, SUM gives 1 and AVG gives 0.5. We
checked each decoded input independently. These are deliberately changed
plans. Separately, 11 original SQL inputs ran locally with new RBO and
fallback disabled. All matched an independent
calculation over nine rows with duplicates and an all-NULL group.

We also timed the Python verifier against `0794edcda37` on these two-row
comparisons. Each direction used the same CPU for both versions, alternating
which version ran first. Times include reading and lowering the captures,
building the explicit row model and solving with Z3 4.16.0. They exclude
Python startup. The means include checks that reached the ten-second
solver limit. The older code timed out on 26 of the original directions
in this run. The new code decided all 376.

| Comparison | Directions | Previous mean | New mean |
|---|---:|---:|---:|
| Original plans with a structural proof | 336 | 3.91 s | 1.20 s |
| Deliberately changed plans | 40 | 7.05 s | 1.03 s |

A subsequent comparison against `962e6bbfc38` included all 304 open
directions. The [witness check](TRUSTED_CORE.md#checking-a-witness-with-abstract-functions)
can rule out disjoint witnesses before trying more candidate inputs.
Both versions gave the same verdict on all 680 comparisons. We ran each
pair on the same CPU, alternating which version ran first across 32
workers. The two-row explicit model used Z3 4.16.0 with a ten-second
solver budget. Times include loading and lowering the captures,
construction and solving, excluding Python startup.

| Verdict | Directions | Previous mean | New mean |
|---|---:|---:|---:|
| Unknown | 304 | 8.89 s | 1.07 s |
| Bounded proof | 336 | 1.04 s | 1.04 s |
| Confirmed counterexample | 40 | 0.92 s | 0.93 s |

To reproduce a grouped pair with two DISTINCT averages, run the following
from the verification directory with `z3` set to the solver path. Each
argument is filtered to one nonzero value. The last command runs offline
and reports `logical_split_aggregate_congruence` at both bounds.

```bash
work=$(mktemp -d)
python3 tools/regression_inputs.py "$work/inputs" --suite mixed-double
mkdir "$work/selected"
name=GeneratedMixedDouble-184.sql
cp "$work/inputs/queries/$name" "$work/selected/"
prefix_capture/bin/kqp_rbo_prefix_capture --schema "$work/inputs/schema.sql" \
  --query-dir "$work/selected" --rbo-transformation-prefix-output "$work/captured" \
  --native-structure --query-mode generic --rbo-stop-after-stage "Logical rewrites II"
pair="$work/captured/$name"
before="$pair/native-structure-0.json"
bin/kqp_rbo_verify --native "$before" "$pair/native-structure-1.json" \
  --observation "$before" --row-bounds 2 1000000000000000000 --solver "$z3"
```

### Observing Double aggregate results

The [mixed suite](#mixed-double-reductions) tests what can still be
proved when a returned Double may round differently. At two rows the
verifier proves at least one output position for 104 of the 152 open
pairs. At 10¹⁸ rows the structural check proves a joint projection for
144 of 192 pairs lacking a full stability proof. The remaining 48
return only uncertain values. These counts keep the original input
bounds. Column positions are zero-based.

All 160 grouped pairs pass at 10¹⁸ rows with the additional restriction
of one row per `k`, including NULL. This constraint does not limit a
global aggregate to a single input. Separately, all 152 and 192 open
pairs pass the [conditional schedule check](TRUSTED_CORE.md#matching-logical-reduction-schedules)
at their respective bounds. Neither result upgrades the unrestricted
verdict. We checked both directions.

To see all three reports, repeat the preceding capture with
`name=GeneratedMixedDouble-69.sql`. This query groups by `k` and returns
the key, `SUM(DISTINCT v)` and `COUNT(required_v)`.

```bash
after="$pair/native-structure-1.json"
bin/kqp_rbo_verify --native "$before" "$after" --observation "$before" --rows 2 --solver "$z3"
bin/kqp_rbo_verify --native "$before" "$after" --observation "$before" \
  --rows 1000000000000000000 --max-key-rows /Root/t:k=1 --solver "$z3"
python3 -m native_adapter verify-reduction-schedules "$before" "$after" --observation "$before" --rows 2
```

The first command returns `UNKNOWN` with `schedule_independent_projection`
covering positions 0 and 2. Its `restricted_proofs.key_rows` entry covers
all three columns at one row per key. The second reports `VERIFIED_BOUNDED` and
records the extra limit. The third reports `VERIFIED_BOUNDED_CONDITIONAL`
with `joint_double_reduction_schedules_v1`.

The `double-presence` suite uses the same capture command. It adds 88
queries over nullable and required Double fields. Each row counts SQL
inputs. Forward and reverse checks agreed.

| Observation | Queries | Proved at 10¹⁸ rows |
|---|---:|---:|
| IS NULL or IS NOT NULL in the select list | 64 | 64 |
| Payload grouped by primary key | 16 | 16 |
| HAVING with IS NULL | 4 | 4 |
| HAVING with MIN or MAX above zero | 2 | 2 |
| HAVING with SUM or AVG above zero | 2 | 0 |

The explicit SMT check proved all 88 at one row and the same 86 at
two rows. SUM and AVG can depend on rounding order or on the chosen
representative. Their two value filters return `UNKNOWN` at both bounds.
At 10¹⁸ the report retains the 4,096-row construction limit and supplies
a separate proof with a limit of one row per key. The
[projection checks](TRUSTED_CORE.md#outputs-independent-of-rounding)
preserve the distinction between presence, a comparison and the raw bits.

### Replaying Double group bounds

The standalone verifier checked all 488 SQL inputs from `mixed-double`,
`double-distinct` and `double-presence`. Both directions agreed.
Each row counts inputs once. The last two columns partition the open
cases by the **additional** condition under which the full result proves.

| Rows per table | Proved | Unknown | Per-key limit | Table limit |
|---|---:|---:|---:|---:|
| 2 | 302 | 186 | 94 | 92 |
| 10¹⁸ | 262 | 226 | 114 | 112 |

We passed each report's `replay_bounds` back to the standalone command
with the same plans and observation. All 824 restricted comparisons
proved with matching capture digests and proof methods. At two rows
each limit was one. At 10¹⁸ rows the verifier could allow two rows
for 40 mixed inputs where filters constrain the ordinary reduction
to a fixed nonzero value. The other 186 needed only a one-row check.
These limits are sufficient. Some databases outside them can also
produce identical observations.

As a control we increased each suggested per-key limit at 10¹⁸ by
one, leaving the other bounds unchanged. All 228 directions returned
`UNKNOWN` and reproduced the original proof at the smaller limit.

### Logical Double grouping and DISTINCT

Generate `double-distinct` with [the input generator](tools/regression_inputs.py)
and capture through `Logical rewrites II` in generic mode. All 80 SQL
inputs produced two native snapshots. The standalone verifier checked
each pair in both directions. Each row below counts SQL inputs.

| Input | Proved at 2, 3 and 10¹⁸ rows | Unknown at 2 and 10¹⁸ rows |
|---|---:|---:|
| SELECT DISTINCT or GROUP BY with COUNT(*) | 8 | 0 |
| COUNT(DISTINCT) | 12 | 0 |
| MIN or MAX with DISTINCT | 16 | 8 |
| SUM, AVG or sample deviation with DISTINCT | 12 | 24 |
| Total | 48 | 32 |

The [proof](TRUSTED_CORE.md#logical-double-grouping-and-distinct)
checks exact grouping keys and the effect of tied payloads. A positive
filter sufficed for the extrema. Equality to 2.0 sufficed for every
reduction. The 32 open pairs allow different orders or representatives
in the row model. Each now has a [replayable group or table limit](#replaying-double-group-bounds).

The explicit SMT check proved all 160 directions at one row. We also
ran the 96 structurally proved directions with two explicit rows. SMT
proved all 80 reductions. The other 16 expose the grouping key itself
and remained open under independent choices of its payload.

As negative controls we deleted DISTINCT from COUNT, SUM and sample
deviation in the original captures. All 24 directions produced two-row
counterexamples. The decoded inputs had different primary keys, equal
group keys where applicable, and two copies of 1, 2 or 4. COUNT returned
1 versus 2, SUM returned one copy versus twice the value, and sample
deviation returned NaN versus zero. A separate local new-RBO execution
with fallback disabled confirmed all three differences for each of the
three duplicated values. These were deliberate mutations.

A separate new-RBO execution with optimizer fallback disabled used
`FromBytes(ToBytes(bits), Double)` to seed exact payloads. Reading them
back as Uint64 confirmed both zero signs and two NaNs with bits
`7ff8000000000012` and `fff8000000000042`. Each pair formed one group.
In the NaN-only group MIN(DISTINCT) returned the second payload and
SUM(DISTINCT) the first. Singleton negative zero retained its sign.

### Logical Double SUM and extrema

Generate `double-reductions` with [the input generator](tools/regression_inputs.py)
and capture through `Logical rewrites II` in generic mode. The 96 SQL inputs
combine required and optional Doubles, global and keyed groups, and
filtered and unfiltered scans. They apply SUM, MIN or MAX to a stored
column, an addition or an IF that can return NULL. Mixed groups compute
all three together with AVG and COUNT.

All 192 directed comparisons proved by projection congruence at 2, 3 and
10¹⁸ rows per table. All 192 also proved in the explicit row model with
one row. The [row tests](ut/test_double_reduction.py) cover payload ties,
the operand order of floating SUM and changes to the chosen aggregate.

For a separate control, replace SUM with MIN or MIN with MAX, over
nullable and required columns, in global and keyed groups. In another
control, change the input of SUM or MAX from `v` to `v + 1.0`.
The 24 directed comparisons proved 16 single-row identities and found
eight single-row differences. At two and three rows all 24 produced
counterexamples. With the two-row search the active arguments in all
56 witnesses were drawn from 0 and 1. We checked the groups and arithmetic
independently on the decoded inputs.

With new RBO enabled and optimizer fallback disabled, a separate local
execution checked fourteen groups and an empty input. Both orders of
1 and NaN produced minimum 1 and maximum NaN. Swapping the signs of two
zero inputs could change the returned sign of both extrema. The
[model](TRUSTED_CORE.md#logical-sum-min-and-max-of-double) allows either
tied payload. [Floating DISTINCT](#logical-double-grouping-and-distinct)
also accounts for the choice of a representative before reduction.

### Logical averages of stored and computed Doubles

Generate `double-averages` and capture through `Logical rewrites II` in
generic mode. There are 72 queries over required and nullable Doubles,
with and without filtering and grouping. Each averages `v`, `v + 1.0`
or `v * 0.5`, alone or with COUNT or sample deviation.

* All 144 directed comparisons proved by projection congruence at 2, 3
  and 10¹⁸ rows. With `--explicit-rows`, all 144 proved at one row.
* Pairing the 24 queries over unmodified fields with their two arithmetic
  variants made 96 directed negative controls. All 96 gave replayed
  counterexamples at each of 1, 2 and 3 rows. A single contributing 1
  gives means of 1, 2 and 0.5 respectively.
* A separate new-RBO execution with optimizer fallback disabled checked
  eight groups including all NULL, mixed NULL and a lone negative zero.
  The empty input produced one row with three NULL averages and count 0.

These are generated checks of the [Double model](TRUSTED_CORE.md#logical-avg-of-double).
They do not change the frozen benchmark totals.

### DISTINCT sample deviation

Generate the `distinct-deviations` suite and capture through `Expand aggregation`
in generic mode. The 96 queries cover eight signed and unsigned integer
types, nullable and required inputs, global and keyed groups, and three
domains. The direct plan uses `STDDEV_SAMPLE(DISTINCT v)`. The expanded
plan groups by the keys and `v` before computing the deviation. The
[proof](TRUSTED_CORE.md#other-aggregate-input-bounds) checks both directions.
All 192 directed comparisons also proved with one explicit row. At two
rows the ordinary proof uses the symmetry of the squared difference.
With structural proofs disabled, the four pilot queries stayed unknown
in both directions at two rows because the SMT primitives alone do not
give that identity.

| Input domain | Directed comparisons | Proved at 2 rows | Proved at 3 rows | Proved at 10¹⁸ rows |
|---|---:|---:|---:|---:|
| Full integer type | 64 | 64 | 0 | 0 |
| 1 through 3 | 64 | 64 | 64 | 64 |
| 1 through 4 | 64 | 64 | 0 | 0 |

All 256 unknowns at the larger bounds include three distinct values
in a single group. Visiting 1, 2, 4 gives `0x1.870be4c1c28b2p+0`.
Visiting 2, 4, 1 gives `0x1.870be4c1c28b1p+0`. We checked the input
keys, filters, group and both binary64 reductions independently for each
example. These are witnesses to order dependence. Equivalence of the
plans' possible outcomes remains open.

As a control, dropping DISTINCT entirely produced a two-row
counterexample for both the grouped and global queries in both
directions. Two equal non-NULL integers give zero deviation before
deduplication and NaN afterwards. A native run with new RBO enabled
and fallback disabled confirmed the difference on a repeated 7.
Two distinct integers 2⁵³ and 2⁵³+1 gave zero after DISTINCT.

### Three-row deviations after a lookup

The [generator](tools/regression_inputs.py) varies two primary key
ranges independently. The first selects up to three or four facts,
each looking up at most one dimension row. The second selects up to
two or three dimension rows with quantities from 1 to 100. The
[proof](TRUSTED_CORE.md#three-contributors-with-a-repeated-value)
covers every group with at most three members drawn from at most two
different quantities. All restrictions in this suite come from the
SQL and the captured keys.

| Rows per table | Proofs at `84934c333c1` | Proofs at `57590640ad1` | Unknown with rounding example |
|---|---:|---:|---:|
| 2 | 36 | 36 | 0 |
| 3 | 0 | 24 | 12 |
| 10¹⁸ | 0 | 12 | 24 |

The [independent check](native_adapter/tests/check_repeated_triples.py)
tests all 10,000 choices of repeated and other quantity, including equal
values. It then checks both directions on the captures. For all 72
inconclusive comparisons it recomputes the join on the reported rows
and replays two visits with different sample deviations. Three distinct
quantities can give 1, 2 and 4. Four facts can give two copies each
of 7 and 9. These examples challenge stability of the arithmetic.
They leave the comparison of the plans' possible results open.

On the [Q17 quantity restriction](native_adapter/README.md#checking-small-quantities-in-q17),
the filter pushdown and the whole logical result both prove at two rows
per table with a three-row group cap. Raising the group cap to four
leaves both open. Without a group cap the verifier found the 7 and 9
example in both comparisons at two and 10¹⁸ rows per table. An independent
join of the decoded rows confirmed the four store quantities in each
case. At two rows the previous standalone checks timed out in the solver
and took 13.92 and 14.00 seconds overall. The new diagnostics took 3.47
and 2.56 seconds on the same CPU with a 12-second solver budget. These
are single measurements. The unrestricted Q17 verdicts were unknown
in this earlier run.

To reproduce the generated cases, run from the repository root with
`RBO_Z3` set to the solver path.

```bash
v=ydb/core/kqp/opt/rbo/verification
balance ./ya make --build relwithdebinfo -DRBO_LOW_MEMORY_LINK=yes "$v/prefix_capture/bin"
work=$(mktemp -d)
python3 "$v/tools/regression_inputs.py" "$work" --suite repeated-triples
"$v/prefix_capture/bin/kqp_rbo_prefix_capture" --schema "$work/schema.sql" \
  --query-dir "$work/queries" --query-mode generic --native-structure \
  --rbo-stop-after-stage 'Push filters before inlining' --rbo-transformation-prefix-output "$work/push"
PYTHONPATH="$v" python3 -m native_adapter.tests.check_repeated_triples "$work/push" --solver "$RBO_Z3"
```

### Decimal sums under matching schedules

At 10¹⁸ rows per table, the [schedule command](native_adapter/README.md#comparing-possible-rounded-results)
established the following results under `joint_reduction_schedules_v1`.
Since this experiment the [ordinary logical checks](#current-offline-results)
have proved both Q25 comparisons and the first two Q77 rewrites without
the schedule assumption.

| TPC-DS query | Captured rewrites | Whole logical plan | Matched sites per comparison |
|---|---|---|---:|
| Q25 | Push filters before inlining | Conditional | 1 |
| Q77 | Push filters before inlining, logical rewrites I, expand shared subtrees | Conditional | 3 |

Both directions passed. For each matched site in each direction,
substituting the first sum's argument for the second made the check
decline the proof. All 28 changes were rejected. In Q77 the inner
subtotals pass the ordinary arithmetic checks even after copying.
Only the three outer groups need matched schedules.

Q54 also has checked scalar subqueries. Before the [singleton join proof](#q54-range-comparisons),
the logical rewrites I comparison proved with both the schedule condition and
`--determines /Root/test/ds/date_dim:d_moy,d_year=d_month_seq`.
The schedule condition alone left it open. Scalar inlining and the
whole Q54 plan remained open even with both conditions. The standalone
binary and the Python command returned identical reports on all 12
forward checks, including Q54 with and without the calendar dependency.

### Replaying integral AVG restrictions

At `abe56b6d15a` every comparison with a `rounding_example` also had
a replayable proof under additional input restrictions. There were 29
distinct pairs across 70 checks. Every original comparison stayed
`UNKNOWN`. See [the Q17 commands](native_adapter/README.md#understanding-an-avg-rounding-example)
for a two-row example and a large-bound replay.

| Rows per table | Checks | Proofs with additional restrictions |
|---|---:|---:|
| 2 | 2 | 2 |
| 3 | 9 | 9 |
| 10 | 15 | 15 |
| 10⁶ | 15 | 15 |
| 10¹⁸ | 29 | 29 |

Fifteen checks used limits on rows with the same key. The other 55 used
integer ranges, sometimes combined with a cap on one contributing table.
The four Aggregation 10 and 62 checks include both expansion and
subsequent copying of the DISTINCT arms. A range of −134,217,727 through
134,217,727 on each argument sufficed at 10¹⁸ rows with no additional
row cap. The sum of the positive integers in this range is below 2⁵³.
The negative subtotal has the same magnitude bound. Duplicates contribute
only once to each DISTINCT aggregate.

An independent enumeration of binary addition trees reproduced both
reported means on all 70 histograms. Each example database violated at
least one proposed restriction. Removing one replay argument at a time
gave 129 control checks. At `f8094d3bbf7` 43 controls reached a construction
limit and 86 stayed unknown. At `abe56b6d15a` all 129 returned `UNKNOWN`
and recovered the complete checked restriction. Of these, 110 included a
rounding example and 19 retained the construction limit. These experiments
establish sufficient conditions. They leave open whether the restrictions
are necessary or the intended data satisfies them.

Eight workers ran both standalone binaries on each of the 70 original
inputs, alternating which ran first. Median CPU time including the solver
was 2.548 seconds at `6798b77d8c0` and 2.639 seconds at `abe56b6d15a`.
Total CPU time rose by 2.9% from 230.59 to 237.26 seconds on this sample.

### Small examples of integral AVG rounding

The [rounding search](native_adapter/README.md#understanding-an-avg-rounding-example)
in `0d4cba2e79e` produced examples for ten stages at each of the ten-row,
million-row and 10¹⁸-row bounds. They cover TPC-DS filter pushdown in Q7,
Q13, Q17, Q22, Q26, Q27, both Q39 results and Q85, plus shared subtree
expansion in Q27. At 10¹⁸, eight whole logical result slots also have
examples. These cases now report `UNKNOWN` with a concrete reason even
when the full row model would exceed construction limits. The proof and
counterexample counts stayed the same.

The rerun yielded 48 examples across bounds and result slots, counting
the same stage at different bounds separately. For each one, a separate
offline check fixed the database to the reported rows, read the AVG
inputs from both plans and grouped the values in Python. Both sides
contained the reported histogram in every case. Adding its values in
ascending and descending order of magnitude reproduced the two means.

The following ten-row filter pushdown measurements include process
startup. Peak memory covers the verifier and solver process tree. Each
column is one offline run under the same budgets. Across all 47 pairs
checked directly at ten rows, the sum of individual elapsed times fell
from 410 to 217 seconds. The batches ran in parallel and host load can
differ between runs.

| TPC-DS case | `c21251a3430` | `0d4cba2e79e` | Earlier stopping point |
|---|---:|---:|---|
| Q17 | 59.44 s, 981 MiB | 3.53 s, 85 MiB | 1 GiB data limit |
| Q39 first result | 70.20 s, 887 MiB | 1.89 s, 84 MiB | Construction timeout |
| Q39 second result | 70.54 s, 886 MiB | 1.74 s, 79 MiB | Construction timeout |
| Q13 | 1.28 s, 41 MiB | 4.15 s, 96 MiB | Join exceeded the row limit |

Q13 takes longer because the verifier now finds and decodes a database
where the arithmetic condition fails. At two rows, Q17 yields a four-member
group with two copies of 2 and two copies of 2⁵³. The two example means
differ by one. The plans' actual reduction schedules remain unresolved.

### Five identical inputs to AVG in TPC-DS Q35

Filter pushdown, decorrelation and the first logical rewrite prove at
10¹⁸ rows per table without an AVG stability condition. Filter pushdown
retains all three EXISTS tests inside the [product proof](TRUSTED_CORE.md#filtered-products-feeding-logical-aggregates).
The [lookup proof](TRUSTED_CORE.md#matching-visits-through-logical-lookups)
checks that the later changes to store, web and catalog lookups
preserve the input visits.

IN/EXISTS inlining and the whole logical result still have open rounding
obligations at that bound. Consider customers 1 and 2, both with a
qualifying store sale. Only customer 1 has a web sale and only customer
2 has a catalog sale. Give them different dependent counts so that
the order is visible at the group input. Before inlining, the filter
keeps both customers in order. The reference left join emits the catalog match before the
unmatched customer, reversing their order. The compact lookup preserves
it. Z3 confirmed both sequences on the captured inputs. This difference
in visits alone establishes no difference in final averages.

The [key average proof](TRUSTED_CORE.md#averaging-a-grouping-key)
raises both comparisons from four to **five rows per table**. Each
customer contributes at most one row. With multiple groups, each group
has at most four rows. With one group, all six keys and every argument
repeat unchanged. The two plans can replay the same merge trees even
when those trees give different averages.

At six rows, take five copies of 3,602,879,701,896,399 and one row
from another group. Flush after two visits. Placing the other row last
splits the copies into two and three. Placing it first splits them into
one and four. The respective means are 3,602,879,701,896,398.5 and
3,602,879,701,896,399. This example leaves equality of the full sets
of outcomes open. Both comparisons prove at six rows when the three
dependent counts have absolute value at most 3,602,879,701,896,398.
Increasing that limit by one leaves both inconclusive.

The second and third runs below give separate proofs with additional
table limits. The last allows 10¹⁸ customers but fixes every grouping
key through two singleton dimensions.

```bash
pair="$corpus/cases/tpcds-q35-r0-s0-inline-in-exists-subplans"
plans=("$pair/before.json" "$pair/after.json" --observation "$pair/observation.json")
bin/kqp_rbo_verify --native "${plans[@]}" --solver "$solver" --rows 5
bin/kqp_rbo_verify --native "${plans[@]}" --solver "$solver" --rows 1000000000000000000 \
  --table-rows /Root/test/ds/customer=5
bin/kqp_rbo_verify --native "${plans[@]}" --solver "$solver" --rows 1000000000000000000 \
  --table-rows /Root/test/ds/customer_address=1 --table-rows /Root/test/ds/customer_demographics=1
```

Compared with `f2bfcc49bb8`, all three runs gained proofs for the
rewrite and whole logical result. Both directions proved. Changing a
scan, predicate, join or aggregate argument blocked the structural proof
in both directions on all 152 altered pairs. The standard 15,188 logical
reports and all 386 physical captures at three bounds were unchanged.
All 2,324 verifier tests and 61 inspector tests passed.

```bash
for stage in push-filters-before-inlining decorrelation logical-rewrites-i; do
  pair="$corpus/cases/tpcds-q35-r0-s0-$stage"
  bin/kqp_rbo_verify --native "$pair/before.json" "$pair/after.json" \
    --observation "$pair/observation.json" --rows 1000000000000000000 --solver "$solver"
done
```

For filter pushdown the standalone check at 10¹⁸ rows used 3.23 CPU
seconds, down from 4.47 at `55e02dd2a70`. At five rows it used 3.48
seconds, down from 4.55. Each figure averages two runs on one CPU in
opposite binary orders, including startup. Both directions proved at
2, 3, 4, 5, 10, 10⁶ and 10¹⁸ rows. Changing scan or join predicates,
forcing a filter or EXISTS predicate to FALSE, or dropping a condition
inside EXISTS blocked all 92 altered comparisons.

On 16 generated pairs with two membership tests the proof matched
the explicit two-row input sequences. Changing an inner comparison
to read another outer column produced 16 more pairs. The proof
declined each and Z3 found a difference in every case, with and
without key compaction.

Median elapsed times include startup in four fresh processes per binary,
alternating versions on one CPU. Each row measures the change that first
proved that stage. The last column counts individual filter or join
predicates forced to FALSE in separate copies of the captured plans.
Both original pairs proved in both directions. Every altered pair lost
the structural proof in both directions.

| Stage | Previous version | Previous median | New median | Predicates changed |
|---|---|---:|---:|---:|
| Decorrelation | `c9dad40b601` | 2.58 s | 1.20 s | 18 |
| Logical rewrites I | `24dda9bc0f5` | 1.60 s | 0.98 s | 5 |

Against `c9dad40b601`, only decorrelation changed across 15,188 logical
reports. Bounds of 10, 10⁶ and 10¹⁸ gained a proof, including a separate
ten-row replay. The sweep reused the 10¹⁸ proof at two and three rows.
The standalone two-row results and all 386 physical captures at three
bounds matched the previous reports. All 2,243 verifier and 61 inspector
tests passed.

Verifier `d319cf6b473` checks filter pushdown, IN/EXISTS inlining,
decorrelation, logical rewrites I and the whole logical result. All five
prove at four rows per table. At five rows a legal input can supply five
copies of 3,602,879,701,896,399 to the same AVG. Merging partial sums of
four and one gives a mean of 3,602,879,701,896,399. Merging three and two
gives 3,602,879,701,896,398.5. This leaves an arithmetic premise open.
It does not establish a difference between the two native plans.

All five comparisons prove at 10¹⁸ rows under the reported AVG stability
condition. They also prove at 10¹² rows with just the three integer ranges
below. The [TPC-DS generator](../../../../../library/benchmarks/gen/tpcds-dbgen/w_customer_demographics.c)
uses [modulus seven](../../../../../library/benchmarks/gen/tpcds-dbgen/w_customer_demographics.h)
for each of these columns. The wider range is an explicit assumption for
this run. The unrestricted schema admits the five-row example.

```bash
pair="$corpus/cases/tpcds-q35-r0-s0-push-filters-before-inlining"
plans=("$pair/before.json" "$pair/after.json" --observation "$pair/observation.json")
python3 -m native_adapter verify-avg-inputs "${plans[@]}" --rows 1000000000000000000
python3 -m native_adapter verify "${plans[@]}" --solver "$solver" --rows 1000000000000 \
  --integer-range /Root/test/ds/customer_demographics.cd_dep_count=0..255 \
  --integer-range /Root/test/ds/customer_demographics.cd_dep_employed_count=0..255 \
  --integer-range /Root/test/ds/customer_demographics.cd_dep_college_count=0..255
```

The four Q35 stages took 14.55 seconds in total at ten rows, down from
47.66 seconds at `5e04a9b2dc9`. These are sums of individual elapsed
times for one parallel run per revision. Q35 filter pushdown previously
hit the 16,384-pair construction limit. It now reports a rounding example.
The rerun added 13 examples across bounds and slots. Replaying all 61 AVG
examples on both original plans reproduced the reported histograms and
the two distinct means in every case.

### Ordered averages in TPC-DS Q22

In both Q22 and Q27 the verifier now proves [one direction](native_adapter/README.md#comparing-possible-rounded-results)
of shared subtree expansion without a schedule assumption. Every
original outcome can be replayed after expansion. Q22 copies input
`o22` five times and Q27 copies `o15` three times. Reversing the
comparison also reverses the direction in the report. The verifier
declined 164 comparisons with changed predicates, sort directions
or DISTINCT settings.

On the three-row examples from the reports, we placed the quantity
2⁵³ at each position among two ones. Z3 confirmed the exact input
sequence in every grouping set on both plans for each placement.
A sequential binary64 fold gives a mean of 3002399751580331.5 with
the large value last and 3002399751580330.5 otherwise. A single shared
order would couple these folds across grouping sets. The example
does not establish which combinations the executor actually permits.
The reverse inclusion remains open.

Verifier `1bac68be300` proves Initial against the last logical plan at
two rows without intermediate captures. It compares all five UNION ALL
arms below the ordered top 100. At three rows the values 1, 1 and 2⁵³
already allow two different rounded sums. The verdict is `UNKNOWN`.
The example shows why the arithmetic argument stops there. It leaves
open which reduction orders the two plans can choose.

Filter pushdown, shared subtree expansion and the whole logical result
prove at 10¹⁸ rows conditional on the five reported AVG inputs. All
three also prove at 10¹² rows under the explicit quantity range below.
The unrestricted benchmark totals above exclude these conditional runs.

```bash
pair="$corpus/cases/tpcds-q22-r0-s0-expand-shared-subtrees"
plans=("$pair/before.json" "$pair/after.json" --observation "$pair/observation.json")
python3 -m native_adapter verify-avg-inputs "${plans[@]}" --rows 1000000000000000000
python3 -m native_adapter verify "${plans[@]}" --solver "$solver" --rows 1000000000000 \
  --integer-range /Root/test/ds/inventory.inv_quantity_on_hand=0..1000
```

In one run per revision, shared subtree expansion at ten rows went
from 14.26 seconds and 199 MiB at `4faf72773d9` to 1.64 seconds and
72 MiB. The rerun added five rounding examples across bounds and slots.
All 66 examples reproduced the recorded histograms on both plans and
the two distinct means. Both structural checks declined all 72 mutations
of the final logical plan that reversed a key, changed NULL placement,
removed the leading key or lowered a limit from 100 to 99.

### Join bounds and shared inputs at 10¹⁸ rows

Verifier `25c932504ef` proves three stages each for TPC-DS Q47 and Q57
at 10¹⁸ rows per table. These are filter pushdown before inlining,
logical rewrites I and shared subtree expansion. A join to one summary
per grouping key matches at most one row, even when both keys are NULL.
The [rank proof](TRUSTED_CORE.md#native-ansi-rank) can therefore bound
the number of positions without multiplying the two input sizes. Both
whole logical queries already proved on the previous revision.

Verifier `9e88fc76e6c` also proves shared subtree expansion for Q14's
second result. The copied inputs can change the order of the rows
feeding a Decimal SUM. The verifier bounds the sum on successful
inputs and matches the original scalar checks independently. At two
rows, the SMT row model confirmed this rewrite both with the checks at
their producers and with the checks at the comparisons. Removing the
producer checks on the rewritten side yielded a counterexample.

The seven newly proved stages took 1.07 to 1.99 seconds each. The sum
of medians changed from 10.02 seconds at `92ca98a51e7` (unsupported)
to 9.77 seconds (proved). Each median used four alternating fresh
processes per revision on one CPU, including startup.

### Checked scalar filters

Verifier `584642d1498` adds [a proof for checked scalar filters](TRUSTED_CORE.md).
In logical rewrites I for Q6, the leading equality moves across a left
join that preserves every probe row. In IN/EXISTS inlining for Q14's
second result, the leading IN is two-valued. Its semijoin selects
exactly the rows reaching the checked equality. Both stages now prove
through 10¹⁸ rows per table. The different rewrites at filter pushdown
still have replayable witnesses. Whole-query verdicts stayed the same.

At two rows, independent SMT checks used two reference encodings on the
captured bags below matching terminal sorts. One raised an error on a
second lookup row at the producer. The other invoked the scalar only at
the comparison, after the leading membership test where present. Both
encodings proved both rewrites. Removing one check on the after side
gave a counterexample in all four controls.

In four alternating fresh processes per revision on one CPU, the median
two-row time changed from 0.97 to 0.92 seconds for Q6 and from 1.93 to
1.83 seconds for Q14. These times include startup. The earlier revision
`f7fbafceac8` returned UNKNOWN for both.

#### Join order across projections

The [traversal check](TRUSTED_CORE.md#comparing-join-visits-across-projections)
was exercised on 288 generated pairs. The inputs varied cross, inner,
left and right joins, uniqueness, nullable keys, the side receiving
a projection and the order of duplicate aliases. At two rows Z3 compared
the live amount sequences feeding SUM with key propagation off and on.
The structural checker proved 268 pairs in both directions at 10¹⁸.
All 268 matched in both row checks. The remaining 20 were declined.
Twelve had a sequence difference in both modes and eight only with
propagation off. A sequence difference is evidence against this proof
method. It does not by itself establish an optimizer bug.

On the frozen plans, alternate names for the same key occur in Q6
pruning and inlining and in both outer joins of Q77 inlining. At two
rows Z3 found matching join-key sequences for each of the four pairs
with and without propagation. Each pair admitted a mix of matches and
misses and distinguished a false join predicate. With propagation,
the Q6 comparisons used two candidate positions per side instead of
56 and the Q77 comparisons used two instead of six.

Relative to `214f244620c`, all 15,188 logical verdicts and all 386
physical reports at three bounds were unchanged. Only the values of
one Q14 scalar timing example differed across the logical replays.
Fixing the old and new input rows reproduced the same guards and
outcomes on both the populated and lookup-only databases.

#### Q54 range comparisons

For the [whole logical result](native_adapter/README.md#bounding-decimal-sums-across-joins),
the verifier now follows both UNION ALL arms through customer
deduplication and matches the repeated store sales and store lookups
in order. The calendar dependency alone proved both directions at 2,
3, 10, 10⁶ and 10¹⁸. Adding the day of the month to the determinant
weakens the condition. Both directions then returned `UNKNOWN` at
10¹⁸, with a pair of inputs that rules out every fixed placement of
the checks. The unrestricted comparison still has that conflict.

The [order check](TRUSTED_CORE.md#checking-join-order-under-a-scalar-filter)
also corrects an overly broad admission in `3a0b4ef2af8`. A generated
filter over a unique scan and a repeating scan could reverse the
order of the amounts after scalar inlining. The verifier now declines
that argument. Z3 reproduced both this reversal and a separate one
caused by key compaction. These are checks on the verifier's reasoning.

On the original two-row Q54 plans, there were 64 candidate positions
before and 16 after. Z3 compared the live sequences of customer keys
and amounts under both count guards, in eight consecutive blocks of
eight and two positions respectively. Each block matched with and
without key compaction. Both settings admitted multiple live rows
and exposed a difference after changing the lower bound to a strict
comparison. The structural proof declined 178 changed whole plans
and 192 changed stage comparisons, including reversed union arms,
missing predicates and changed NULL matching.

Of 15,188 logical reports, only the 10¹⁸ whole Q54 report changed
relative to `3a0b4ef2af8`. It includes a two-row guard example and
the calendar proof. All 386 physical captures matched at three bounds.
All 2,296 verifier and 61 inspector tests passed. Four alternating
standalone runs per binary on one CPU averaged 2.46 CPU seconds
before and 2.09 after for this whole-plan comparison.

For scalar inlining, the [visit proof](TRUSTED_CORE.md#matching-visits-after-scalar-inlining)
matches both global lookups at the same filter. It retains the full
stream of customer keys and sales amounts reaching SUM. The
[calendar dependency alone](native_adapter/README.md#bounding-decimal-sums-across-joins)
proved the rewrite in both directions at 2, 3, 10, 10⁶ and 10¹⁸ rows.
On unrestricted data the two date rows in the example trigger both
counts with an empty probe. The report stays `UNKNOWN`. Checking the
counts at their consumer gives a conditional proof through 10¹⁸.

Z3 compared all 16 candidate input positions at two rows per table
under the count guards, with and without key compaction. Presence,
customer and amount agreed at each live position. In both runs the solver
could produce multiple live positions and found a difference after
changing the inclusive lower bound to a strict one. The structural
proof declined 124 one-sided changes across both directions, including
swapped bounds, changed amount, missing guards and COUNT of a nullable
field.

Against `42421df41a1`, five of 15,188 logical reports changed. The new
10¹⁸ report includes both guard sites and the two conditional proofs.
Four smaller bounds reuse the large consumer timing proof. All 386
physical captures matched at three bounds. All 2,293 verifier tests
and 61 inspector tests passed. At 10¹⁸ with `--search-scalar-witness`
the mean CPU time for this rewrite fell from 4.42 to 3.84 seconds over
four alternating pairs of standalone runs on one CPU.

Q54 logical rewrites I proves at all five bounds, including 10¹⁸ rows
per table. The two range bounds select distinct
month numbers from the same dates after adding 1 and 3 respectively.
Both shifts preserve distinctness, including NULL, so both lookups have
the same row count. The lower check catches any cardinality error that
the upper comparison might skip when the filter becomes two inner joins.
The [proof](TRUSTED_CORE.md#checked-scalar-comparisons) uses the single COUNT/MIN result on each
right side to match every surviving sale in order. Even when the join
on county and state repeats a sale for many stores, both sides can
replay the same partial sums. The earlier filter pushdown still has
a success-versus-error counterexample.

```bash
pair="$corpus/cases/tpcds-q54-r0-s0-logical-rewrites-i"
bin/kqp_rbo_verify --native "$pair/before.json" "$pair/after.json" \
  --observation "$pair/observation.json" --rows 1000000000000000000 --solver "$solver"
```

In four alternating fresh processes per version on one CPU, median
time for this command fell from 1.21 seconds at `796aec6478a` to
0.78 seconds. All 35 individual changes to captured predicates, offsets
or guard checks prevented structural proof in both directions. The
[row tests](ut/test_physical_congruence.py) check the successful sum,
errors, a changed sum argument and the Uint64 count limit.

Of 15,188 logical reports, only this rewrite changed. The 10¹⁸ verdict
became `VERIFIED_BOUNDED` and the sweep reused it at four smaller bounds.
All 386 physical captures matched the previous reports at three bounds.
All 2,246 verifier tests and 61 inspector tests passed.

At `4c9dcf8138a` the full two-row SMT cross-check timed out. Splitting it at the input
to the range filter worked. Z3 verified the same bag of customer, price
and month on both sides. The key constraints bound that bag at four
rows. Z3 then verified the rest of the computation for an arbitrary bag
of up to four rows with the two-row date table, for checks at both the
producer and the comparison. Removing both checks on the rewritten
side produced a counterexample. In four alternating fresh processes per
revision on one CPU, the median Q54 stage check changed from 1.51 seconds
at `0fb6dd2d22c` (UNKNOWN) to 1.22 seconds (proved), including startup.

### Shared inputs and repeated scans

At `60909b51ac7` all 875 two-row stage proofs used structural methods.
The frozen v1 run used the general SMT row model for 34 of its 872
proofs. Z3 still checks the three error witnesses and the verifier can
fall back to the row model for new rewrites.

ClickBench Q10 expands a shared input into two scans with different
column names. The [split aggregate proof](TRUSTED_CORE.md#logical-aggregates-split-across-union-all)
in `fd1090bdc95` maps both back to stored fields. This also proves the
two-row whole logical plan directly. At 10¹⁸, expansion of the aggregate
and expansion of the shared subtree still need a stronger AVG bound.

TPC-DS Q14's first result has 107 operators before logical rewrites I.
Following each use of a shared branch produces 899 visits before alias
shortcuts. The old budget allowed 856. The new budget counts explicit
input references too, allowing 920 visits here. It still limits expansion
of nested shared branches to a linear number of visits. This comparison
now proves through 10¹⁸ rows per table. Q14's second result still has the
filter pushdown counterexample.

At two rows the median fell from 1.02 to 0.89 seconds for ClickBench
Q10 and from 3.21 to 2.04 seconds for TPC-DS Q14. Each comparison
alternated four fresh processes per revision on one CPU, including
startup. The independent row model
verified both original comparisons at two rows below matching terminal
sorts. It found counterexamples on Q14 after repeating or omitting a
UNION ALL arm or changing a filter. Filtering or limiting either Q10
scan blocked the structural proof and left the row model inconclusive.

### Correlated EXISTS under OR

Verifier `818a38129a0` proves IN/EXISTS inlining and decorrelation in
TPC-DS Q10 and Q35 by comparing the [distinct lookup keys](TRUSTED_CORE.md)
that supply a TRUE marker. All four stages moved from SMT to
`logical_bag_congruence` at two rows. At that revision only ClickBench
Q10 shared subtree expansion and TPC-DS Q14's first result in logical
rewrites I still used the general SMT row model for a two-row proof.

Both Q10 proofs cover 10¹⁸ rows per table. Q35 now proves both stages
at three rows. The joins preserve the customer row bound and every AVG
input is itself a grouping key. At most three copies of the same value
have one possible rounded sum. At ten rows the verifier still cannot
rule out different sums. At 10¹⁸ TPC-DS then had 611 stage proofs, three
counterexamples and 35 open stages. Whole-plan outcomes did not change.

Across the four stages the sum of median times fell from 11.60 seconds
on `1133c4cefaa` to 7.45 seconds. Each median covers four fresh processes
at two rows, alternating revisions on one CPU and including startup.
The explicit SMT row model independently verified all four comparisons
below the matching terminal sorts and limits. Adding FALSE to one probe's
filter blocked all four structural proofs. The row model found differences
on both altered Q10 comparisons and returned inconclusive results under
binary64 abstraction on both altered Q35 comparisons.

### Split aggregates on shared inputs

Verifier `609577ffbf6` adds [a logical proof for split aggregates](TRUSTED_CORE.md#logical-aggregates-split-across-union-all).
It changed nine two-row proofs from SMT to `logical_split_aggregate_congruence`.
All other proof methods and all 886 verdicts stayed the same. Six stages
still needed the general SMT model at that revision. All nine new proofs
hold at one million rows per table. Eight hold at 10¹⁸. ClickBench Q10
needs a stronger bound on integral AVG rounding there.

| Rewrite | Queries |
|---|---|
| Expand aggregation | TPC-DS Q16, Q28, Q94, Q95 and ClickBench Q10, Q23 |
| Push filters before inlining | TPC-DS Q16, Q94, Q95 |

At 10¹⁸ the existing intermediate captures now connect Initial to the last
logical plan for TPC-DS Q16, Q28, Q94, Q95 and ClickBench Q23. These five
new whole-query proofs use `native_pair_chain`. At that revision and bound
TPC-DS had 609 stage proofs, three counterexamples and 37 open stages.
TPC-H proved 120 of 120 and ClickBench proved 115 of 117.

At two rows, the sum of per-case median times on the nine stages fell
from 19.60 seconds on `5cfa7aa49f1` to 8.87 seconds. Four fresh processes
per revision ran in alternating order on the same CPU, including startup.
The explicit SMT row model independently proved each original input bag
comparison below matching terminal sorts and limits. Swapping two final
aggregate inputs in each case blocked all nine structural proofs. The row
model returned one counterexample on the altered Q28 plan and eight
inconclusive results under string or binary64 abstraction. These mutations
are negative controls.

### Three and ten rows before the split aggregate proof

Verifier `aa961a36af2` proved 858 stages at three rows and 851 at ten
under the same budgets. Each proof at 10¹⁸ covers all smaller inputs.
Each replayed two-row witness also fits both larger bounds. Case and
native plan hashes matched the two-row replay.

At three rows, 11 comparisons reached a possible integral AVG rounding
change and seven reached a scalar cardinality guard. Seven hit solver
deadlines. At ten rows, ten reached the AVG exclusion, five reached a
scalar guard, four hit solver deadlines, three hit construction deadlines
and ten exceeded supported model sizes.

We retried all 11 solver timeouts with 180 seconds for Z3, 120 seconds
for construction and 360 seconds wall time. These retries raised the
totals to **862 proofs at three rows** and **852 at ten**. All five
additional proofs were TPC-DS aggregate expansions. The times below
include process startup. Q28 at three rows also proved in 49.61 seconds
on a separate retry with the original budget. These timings can vary
with machine load.

| Per-table bound | Additional proofs and elapsed seconds | Still timed out |
|---|---|---|
| 3 | Q16 (129.67), Q28 (55.94), Q94 (148.67), Q95 (95.19) | Filter pushdown in Q16, Q94 and Q95 |
| 10 | Q28 (106.73) | ClickBench Q10 aggregate expansion, TPC-DS Q10 decorrelation and IN/EXISTS inlining |

To repeat the longer check for Q28, use the same corpus and solver as
in the [release command](#offline-stage-release). The current verifier
uses the structural proof for this input.

```bash
python3 -m offline run "$corpus" --solver "$solver" --output q28-ten-rows \
  --case tpcds-q28-r0-s0-expand-aggregation --rows 10 --search-scalar-witness \
  --construction-ms 120000 --solver-ms 180000 --wall-seconds 360
```

### What remains open when a scalar guard can fail

The current two-row check requires `witness_error_side: before` on all
three counterexamples. It also requires a proof of agreement on inputs
outside all model exclusions for the four open scalar comparisons.
All four use `logical_guarded_congruence`. The same restricted result
holds for the three affected whole logical result slots. These checks
leave the overall verdicts at `UNKNOWN`.
The open question is which plans must evaluate a scalar when its lookup
returns multiple rows.

| TPC-DS query | Open stages at two rows |
|---|---|
| Q6 | Inline scalar subplans |
| Q14, second result | Inline scalar subplans, Logical rewrites I |
| Q54 | Inline scalar subplans |

In `9446e912208`, Q6 scalar inlining and its whole logical result have
a structural proof on the admitted domain through 10¹⁸ rows per table.
The count guard lets the verifier represent the calendar lookup by
a global MIN. The price average uses the distinct outer category keys,
including NULL, before either scalar comparison filters the rows.

The verifier now reports a `guard_example` for all four stages and all
three corresponding whole logical results through 10¹⁸ rows.
An earlier replay fixed the original input rows in the evaluator
with structural proofs disabled. All 17 examples reached a scalar guard. Ten checks
that previously exceeded construction limits now report this condition.
The unrestricted proof and counterexample counts stayed the same.

At ten rows, Q6 scalar inlining took 1.89 seconds and 57 MiB peak process
tree memory, down from 62.91 seconds and 562 MiB with `0fcb7ab6c1a`.
The sum of elapsed times across the 47 directly checked pairs went
from 217 to 148 seconds. These are individual runs with the same limits,
including startup. The parallel batches can see different host loads.

To reproduce the timing question on a frozen stage, use the same `corpus`
and `solver` as in the [release command](#offline-stage-release).

```bash
pair="$corpus/cases/tpcds-q14-r1-s1-logical-rewrites-i"
python3 -m native_adapter find-scalar-input "$pair/before.json" "$pair/after.json" \
  --observation "$pair/observation.json" --rows 2 --solver "$solver"
```

The [timing diagnostic](native_adapter/README.md#checking-when-a-logical-rewrite-demands-a-scalar)
found a checked scalar projection in 36 of the 886 stages and five of
the 389 whole logical result slots. At two rows per table, only the four
open scalar stages and their three whole result slots gave candidates.
For each inlining stage and each whole result, two lookup rows suffice
when the probe is empty. Checking at the producer gives success before
and error after. Checking at the consumer gives success on both sides.
These are outcomes under explicit evaluation hypotheses. All seven
comparisons remain open.

For Q14 logical rewrites I, checking at the producer and checking at
the comparison give different answers in two-row SMT experiments. A
small example uses one item with key 0, one store sale for item 0 and
date key 0, and two date rows with keys −1 and 0, both for December 16,
1999 with week sequence 0. The catalog and web sales tables are empty.
The semijoin rejects the sale. With evaluation at the comparison, the
original plan skips the scalar, while the rewrite can encounter two
lookup rows before the semijoin. With evaluation at the producer,
both fail. This example depends on evaluation timing and is excluded
from the three confirmed counterexamples.

The verifier now checks for an error on just one side before comparing
successful results on eligible singleton plans. A restricted proof also
avoids a second witness search on a smaller input. These changes removed
three long waits on TPC-DS Q54 in the two-row release run.

| Q54 comparison | `636f088d7cd` | `478650a227e` | Verdict |
|---|---:|---:|---|
| Push filters before inlining | 66.73 s | 2.45 s | Counterexample |
| Inline scalar subplans | 65.04 s | 1.48 s | Unknown |
| Logical rewrites I | 61.50 s | 1.48 s | Unknown |

These are elapsed times from individual process receipts, including startup.
The runs used the same captures, Python, Z3 and 60-second solver budget
in twelve disjoint batches. Machine load can differ between runs.

### Scalar timing comparisons

On `fea7a9e25e9` the [complete timing check](native_adapter/README.md#comparing-complete-results-under-a-timing-assumption)
ran under both hypotheses on all 36 guarded stages and five guarded
whole logical result slots. At two rows per table, producer timing gave
35 conditional proofs and six conditional counterexamples. Consumer
timing gave 36 conditional proofs and five conditional counterexamples.
The 34 comparisons already proved by the ordinary verifier agreed under
both assumptions.

The other seven comparisons are below. “Error before” and “error after”
mean the opposite side succeeded on the same input. The two columns
can use different inputs.

| TPC-DS comparison | Check at producer | Check at consumer |
|---|---|---|
| Q6 scalar inlining | Error after | Equivalent |
| Q14 second result, scalar inlining | Error after | Error before |
| Q14 second result, logical rewrites I | Equivalent | Error after |
| Q54 scalar inlining | Error after | Equivalent |
| Q6 whole logical result | Error after | Error before |
| Q14 second whole logical result | Error after | Error before |
| Q54 whole logical result | Error after | Error before |

Every producer witness needed only two calendar rows. At 10¹⁸ the same
11 conditional counterexamples reproduced using at most two rows per
table. An independent replay encoded eager checks with a checked LIMIT
and delayed checks with scalar subplans at their uses. All 22 replays
confirmed both outcomes. These results leave the engine's choice of
timing open. The ordinary counterexample count stays at three.

The three conditional proofs in the table now hold through 10¹⁸.
[Q54 scalar inlining](#q54-range-comparisons) preserves the input to
the Decimal sum under consumer timing.

At two rows, direct SMT confirmed the Q6 and Q14 proofs with structural
shortcuts disabled. Direct Q54 comparison exceeded 130 seconds. Checking
its error bits and then the presence, NULL flags and values of the key
and SUM argument on all 16 candidate input rows took under one second
of solver time. The 18 operators from that aggregate through the output
matched exactly after renaming node IDs.

### Paired scalar inputs

On `7345eae1f7d`, the [paired search](native_adapter/README.md#testing-whether-any-fixed-choice-of-check-timing-works)
found four comparisons where every fixed placement of the scalar checks
disagrees on at least one of two inputs. The lookup-only database has
two dates. The second database keeps both date rows and adds probe rows.

| Comparison | Total rows with probes | Rows added to the dates |
|---|---:|---|
| TPC-DS Q6, whole logical result | 6 | One item, customer, store sale and customer address |
| Q14 second result, scalar inlining | 4 | One item and one store sale for that item |
| Q14 second result, whole logical result | 4 | One item and one store sale for another item |
| Q54, whole logical result | 8 | One item, store, customer, store sale, catalog sale and customer address |

For Q14, these four rows suffice. Leave omitted fields NULL and all
other tables empty. For the whole logical comparison change the sale's
`ss_item_sk` to 2. The schema allows two keys for the same civil day.

| Table | Columns in order | Rows |
|---|---|---|
| `date_dim` | `d_date_sk, d_date_id, d_year, d_moy, d_dom, d_week_seq` | `(1, 'D1', 1999, 12, 16, 1)` and `(2, 'D2', 1999, 12, 16, 1)` |
| `item` | `i_item_sk, i_item_id` | `(1, 'I')` |
| `store_sales` | `ss_item_sk, ss_ticket_number, ss_sold_date_sk` | `(1, 1, 2)` |

| Modeled outcome in all four comparisons | Dates only | With probes |
|---|---|---|
| Before | Success | Error |
| After, check at the producer | Error | Error |
| After, check at the consumer | Success | Success |

Each comparison has two checked projections. Independent row SMT
replay used a checked LIMIT for each eager check and an ordinary scalar
subplan at each delayed use. The four choices per comparison gave 32
replays across both databases. Each choice disagreed on exactly one
database. All four searches also found pairs at a requested bound of
10¹⁸ using at most two rows per table. Adding the corresponding
[calendar dependencies](#sufficient-conditions-for-the-open-logical-comparisons)
ruled out a failing count in each case.

To find a pair on the frozen Q14 stage, run the following command.
The solver can choose other column values.

```bash
pair="$corpus/cases/tpcds-q14-r1-s1-inline-scalar-subplans"
python3 -m native_adapter find-scalar-input "$pair/before.json" "$pair/after.json" \
  --observation "$pair/observation.json" --rows 2 --solver "$solver" --paired
```

Of the 886 stages and 389 logical result slots, 41 have checked
projections. The original single-input search still found seven
candidates. Three had no paired conflict at two rows per table.
The paired inputs constrain possible explanations of the error behavior.
They leave actual execution timing open and add no confirmed bugs.

The ordinary verifier can now include the paired input in its report.
Use the [single-pair command](README.md#check-a-captured-rule-change)
with `--search-scalar-witness`. The table shows the `conflict` field
under `scalar_timing_example`. A single-input example only establishes
a disagreement under the named timing on that input.

| TPC-DS comparison | Conflict |
|---|---|
| Q14 second result, scalar inlining | `every_fixed_placement` |
| Q6, Q14 second result and Q54 whole logical plans | `every_fixed_placement` |
| Q6 and Q54 scalar inlining | `producer` |
| Q14 second result, logical rewrites I | `consumer` |

Both directions gave the same classifications at two and 10¹⁸ rows.
One row proved in all cases. Independent row SMT used a checked LIMIT
for an early check and a scalar subplan at the use for a delayed check.
It reproduced all 76 success and error comparisons. For the four paired
cases this covered all four choices on both inputs in both directions.
For each single input it covered all-early and all-delayed checks in
both directions.

The verifier also proved equivalence under the other timing for all
three single-input cases through 10¹⁸ rows. Q6 and Q54 scalar inlining
proved with consumer checks and Q14 logical rewrites I proved with
producer checks.

Of 96 generated scalar comparisons left open at two rows, 43 had
paired conflicts and 53 had a producer conflict with a conditional
proof for consumer checks. The same split held at 10¹⁸ rows.
These diagnostics leave the ordinary verdicts unchanged.

### Correlated aggregates and filtered outer joins

Verifier `4f2e2598deb` proves 19 additional stages at both large bounds
relative to `957b2ce5753`. All 120 TPC-H stages now prove at 10¹⁸ rows
per table. ClickBench proves 114 of 117 stages. TPC-DS has 602 proofs,
three counterexamples and 44 unsupported stages at that bound. The
whole-query verdicts stayed the same.

All 19 stages previously used general SMT at two rows. The new two-row
replay reports 860 structural proofs and 15 SMT proofs, with unchanged
verdicts and successful replay of the three error witnesses.

| Additional structural proofs | Stages | Queries |
|---|---:|---|
| Inline scalar subplans | 8 | TPC-DS Q1, Q30, Q32, Q81, Q92 and TPC-H Q2, Q17, Q20 |
| Inline IN/EXISTS subplans | 1 | TPC-H Q20 |
| Decorrelation | 8 | TPC-DS Q1, Q30, Q32, Q41, Q81, Q92 and TPC-H Q17, Q20 |
| Logical rewrites I | 2 | TPC-DS Q41 and TPC-H Q2 |

The first 17 use grouped lookups. The last two use a filter that rejects
every NULL-extended row of its outer join. The [proof rules](TRUSTED_CORE.md)
retain each query's original bag or sequence observation. The explicit
row model independently proved all 19 input bag comparisons at two rows,
after peeling matching terminal sorts and limits where applicable.

As a negative check, changing one correlation comparison to `<` in
each of the first 17 cases and a strict filter comparison to `<` in
each of the last two prevented every new proof. At one row per table
the explicit model returned 13 counterexamples. Six comparisons with
abstract byte-string functions stayed inconclusive. These tests used
deliberately modified inputs and do not count as optimizer findings.

At two rows, the first 17 stages took 47.55 seconds combined on
`957b2ce5753` and 16.99 seconds on `0dac0554d89`. Each figure is the
sum of per-case medians from four fresh processes per revision. The
revisions alternated on the same CPU for each case, including startup.

### Conditional diagnostics for open logical comparisons

On verifier `1a47736c173`, 817 stages proved at 10¹⁸ rows per table.
The [logical aggregate checks](native_adapter/README.md#diagnosing-aggregates-in-a-logical-rewrite)
gave the following additional **conditional** proofs among the 66 open
stages and 22 open whole-plan result slots on that revision. The rows overlap. None of
these outcomes contributes to the unrestricted totals above.

| Condition on the before plan | Stages | Logical result slots |
|---|---:|---:|
| Stable integral AVG | 8 | 6 |
| Stable integral AVG and sample deviation | 11 | 9 |
| At most two joined rows per aggregate group | 12 | 10 |

The group cap works for TPC-DS Q7, Q13, Q17, Q25, Q26, Q27, Q35, both
Q39 results and Q85. The stage set also includes Q22 filter pushdown
and a second Q27 comparison for shared subtree expansion. Q25 needs
a bound on sums. Adding sample deviation to the AVG condition covers
Q17 and both Q39 results.

At two rows per table, Q17 filter pushdown and the whole logical result
also prove with a two-row group cap. The [four-row group](runtime_ut/tpcds_q17_seed.yql)
from the Q17 seed violates that cap. Checking the exported seed histograms
finds stable averages and two sample deviations one binary64 step apart.
Removing one catalog sale leaves two joined rows and both source checks
succeed. These diagnostics isolate a numerical obligation. The
[current proof](#current-offline-results) matches visits directly.

The two-row replay also applied all three conditions to the seven open
scalar comparisons, the three known counterexamples and the other three
open whole-plan slots. Each of these conditional checks returned
`UNKNOWN`. Use the unrestricted command for witness search.

### Frozen v1 stage results

The two-row release on verifier `0dd62fea517` and Z3 4.16.0 reproduced all
886 verdicts. Of 872 proofs, 838 used structural methods and 34 used
general SMT. The median time per case including interpreter startup was
0.97 seconds and the 95th percentile was 2.09 seconds on this run. Three
Q54 cases took 61–64 seconds each. The release used twelve disjoint
single-CPU runs. Each stage can include multiple rule applications.

| Suite | Changed stages | Proved | Counterexamples | Inconclusive |
|---|---:|---:|---:|---:|
| TPC-H | 120 | 120 | 0 | 0 |
| ClickBench | 117 | 117 | 0 | 0 |
| TPC-DS | 649 | 635 | 3 | 11 |

All three [success-versus-error witnesses](FINDINGS.md#tpc-ds-q6-q14-and-q54-can-raise-a-scalar-error-with-empty-sales-tables)
occur at `Push filters before inlining` in TPC-DS Q6, Q14's second result
and Q54. The eleven other comparisons below are separate obligations.

| TPC-DS result | Inconclusive stages | Cause |
|---|---|---|
| Q6 | Inline scalar subplans, Logical rewrites I | A scalar may return multiple rows. The checker cannot establish that both plans must evaluate it on the same inputs. |
| Q14, second result | Inline scalar subplans, Inline in/exists subplans, Logical rewrites I | Same scalar error obligation |
| Q54 | Inline scalar subplans, Logical rewrites I | Same scalar error obligation |
| Q58 | Inline scalar subplans, Inline in/exists subplans, Logical rewrites I | Same scalar error obligation |
| Q17 | Push filters before inlining | Regrouping integral AVG partial sums can change binary64 rounding. |

At one million rows per table, 825 stages proved. At 10¹⁸, 814 proved.
The three witnesses reproduced at both bounds. The remaining 58 and 69
checks respectively exceeded the supported model. The two-row release
counts only the outcomes at that bound.

### Whole-query baselines

The companion `rbo-whole-plans.tar.gz` archive contains 386 queries. For
logical comparisons each of the 389 result slots must prove for its query
to count. The physical comparison checks the buffered results together.
The logical and physical checks use their own Initial captures.

| Comparison | Two rows | One million rows | 10¹⁸ rows |
|---|---:|---:|---:|
| Initial to last logical stage, original direct baseline | 367 | — | 354 |
| Same direct comparison with a 45-second solver budget | 375 | — | 354 |
| Logical comparison with saved intermediates available | 381 | — | 364 |
| Initial to routed Final | — | 372 | 364 |

The original two-row direct comparison allowed 4.5 seconds of solver
time. With 45 seconds, TPC-DS Q12, Q20, Q27, Q28, Q53, Q63, Q89 and Q98
also proved. Providing intermediate plans for 154 slots added Q5, Q18,
Q22, Q77, Q80 and Q84 at two rows. At 10¹⁸ the ten additional logical
proofs cover Q5, Q12, Q18, Q20, Q23's second slot, Q53, Q63, Q80, Q89
and Q98. These proofs require a continuous chain of matching archive
hashes. Each link uses the same original observation and input domain.
The checker reports a counterexample for the complete comparison only
when the endpoints themselves differ.

In v1, six logical slots in five TPC-DS queries were inconclusive at two rows.
Q6, Q54, Q58 and the second result of Q14 with spilling reach a scalar
cardinality guard. The first result of that Q14 capture reached the solver
deadline. Q17 reached an integral AVG rounding exclusion in v1.

To replay Q20 through the captured intermediates, extract the companion
archive and use the same environment as above.

```bash
plans=/path/to/rbo-whole-plans
python3 -m offline run "$plans/logical" --output q20-run --case tpcds-q20-s0 \
  --rows 1000000000000000000 --solver "$solver" --solver-ms 45000 \
  --construction-ms 60000 --wall-seconds 240
```

Omit `--case` for the whole logical set. Each archive includes a replay
guide, per-case baselines and the release verdicts. The original direct
comparison is described in the [logical boundary report](FINDINGS.md#fixed-benchmark-boundary-before-physical-rewrites).

### Checking saved rewrites before endpoint SMT

On `e778b390c8d`, a direct structural proof or single-row reduction still
runs first. When a comparison needs general SMT, the verifier tries the
saved intermediates first and keeps the original problem for a direct
check if a link fails. An intermediate counterexample cannot stand in for
a counterexample on the endpoints.

The replay covered all 154 logical result slots with intermediates at
each bound. It used the release inputs, Z3 4.16.0 and the same budgets
as the Q20 command above. All 308 verdicts and observations matched.
At two rows, 14 proofs moved from endpoint SMT to a chain. All 150 proofs
and four inconclusive results were retained. At 10¹⁸ rows, 134 proved
and 20 exceeded the model.

| Per-table bound | Sum of case times | Median | 95th percentile | Largest sampled process tree |
|---|---:|---:|---:|---:|
| 2 | 606 → 290 s | 0.865 → 0.917 s | 24.0 → 4.6 s | 580.4 → 138.5 MiB |
| 10¹⁸ | 172 → 173 s | 0.917 → 0.916 s | 2.23 → 2.31 s | 105.3 → 107.1 MiB |

These are individual replay measurements, including process startup.
The sums count elapsed time for each case even when cases ran in parallel.
TPC-DS Q18 fell from 48.3 to 3.6 seconds and Q53 from 32.4 to 1.8.
Short checks can spend more time on the links than on the direct query.
Q16 rose from 3.0 to 4.6 seconds. Q54 still spent about 92 seconds
trying both paths and remained inconclusive.

### Whole-plan replay with local top K under UNION ALL

The [logical terminal proof](rbo_verifier/terminal_order.py) can now
compare full input bags when a global top K covers private branch sorts.
The first result of TPC-DS Q14 with spilling now proves directly from
the two original captures. The sequence proof takes account of all five
branch limits, the final limit of 100 and ties on the four visible keys.
The second result still reaches a scalar cardinality guard.
Reversing the second key in any one of the five local sorts prevented
the proof at 10¹⁸. All five mutations exceeded the explicit row model.
The [small-plan tests](ut/test_projection_congruence.py) also check
counterexamples for a shorter local limit, reversed direction and
changed NULL ordering.

The replay used the same release inputs and budgets as above. The only
verdict change at each bound was the first Q14 result. At two rows, Q5,
Q18, Q23's second result, Q27, Q77 and Q80 also moved from a proof chain
or general SMT to a direct structural proof. Whole-query counts stayed
the same because both Q14 results must prove together.

| Per-table bound | Proved slots | Proved queries | Sum of case times | Median | 95th percentile |
|---|---:|---:|---:|---:|---:|
| 2 | 383 → 384 of 389 | 381 of 386 | 863 → 521 s | 0.815 → 0.917 s | 3.13 → 1.68 s |
| 10¹⁸ | 365 → 366 of 389 | 364 of 386 | 372 → 393 s | 0.865 → 0.918 s | 1.58 → 1.60 s |

These times compare the release with both changes applied, including
the scheduling change above. At two rows Q14's first result took 1.73
seconds, down from a 48-second timeout. At 10¹⁸ it took 2.03 seconds.
To repeat both checks independently, run the Q20 command above using
`--case tpcds-spilling-q14-s0` and a fresh output directory per bound.

## Additional analytical corpora

`ClickBenchExploratory` runs the repository's 43 YQL adaptations of
[ClickBench](https://github.com/ClickHouse/ClickBench).
`JoinOrderBenchmarkExploratory` runs all 113 queries from the
[Join Order Benchmark distribution](https://github.com/gregrahn/join-order-benchmark),
revision `a39603662e023e449cb2121997a5034df9e02ebf`, accompanying
[How Good Are Query Optimizers, Really?](https://www.vldb.org/pvldb/vol9/p204-leis.pdf).
These suites use the same real-host initial/final captures and bounded checker.
They have no coverage floors and do not relax the TPCH/TPCDS policy.

The JOB corpus is reproducibly adapted by `benchmark_ut/adapt_job.py`.
Its `corpora/job/source.json` records original filenames, source and adapted
SHA-256 hashes, and schema changes. Projections and predicates are preserved;
table paths and the comma-join pragma are changed for YQL. Text uses YDB's UTF-8
byte ordering, and varchar length restrictions are not modeled. No IMDb data is
included. These are dialect adaptations, not benchmark performance measurements.

Use `RBO_COVERAGE_QUERIES` to select manageable batches and
`RBO_COVERAGE_USE_SOLVER=1` for proof attempts. Keep preparation, export,
construction and proof results separate in the generated reports.

The [archived measurements and findings](history/pre-audit-refactor/BENCHMARK_COVERAGE.md)
retain all earlier corpus inventories, focused solver results, artifacts,
commit references, and corrected/superseded checkpoints. They are historical
evidence, not results of the current working tree.

## Rebased corpus measurement (2026-10-19)

The SMT branch is based on fetched main `6ceb698dd99a525fc885121dfdbcad9deca11974`.
The complete formula census at `4e7f9c024ddf` and the fixed 50-query proof run
at `0e7c1886047d` give the following comparison against the rebased baseline
`2f53bf4498b0`:

| Measure | Rebased baseline | After admission and construction changes |
|---|---:|---:|
| TPCH whole-query formulas | 15/22 | 15/22 |
| TPCDS whole-query formulas | 30/99 | 48/99 |
| Total formulas | 45/121 | 63/121 |
| TPCH pinned bounded proofs | 10/16 | 10/16 |
| TPCDS pinned bounded proofs | 14/34 | 22/34 |
| Total pinned bounded proofs | 24/50 | 32/50 |

The remaining census results are one UNKNOWN, 50 UNSUPPORTED and seven
OPTIMIZER_FAILURE. The proof run has four UNKNOWN and 14 UNSUPPORTED, and
preserves every baseline proof. Its UNKNOWN cases are TPCH q15 and TPCDS
q43, q50 and q76; the construction UNKNOWN is TPCDS q17.

All 22 TPCH queries and 92/99 TPCDS queries prepare. The seven TPCDS failures
are q14, q24, q39, q44, q47, q57 and q70. The query-mode diagnostic confirms
that all seven prepare as generic queries with `_KqpEnableSpilling=true`;
both default data-query and default generic-query settings fail. The pinned
corpus configuration was retained. This diagnostic is not a wrong-result finding.

The policy gates still fail: the required 121 formulas and 50 proofs have not
been restored. Unsupported cases include GroupingSets, StablePickle,
compiled LIKE/text and Date wrappers, and additional window shapes. There
were no counterexamples in the fixed proof run. `UNKNOWN` remains unproved;
formula construction is not proof. The bounds remain two rows per table and
two tasks, with 60 seconds of solver time per query.

The eight new pinned proofs are TPCDS q15, q34, q46, q48, q68, q69, q73 and q97.
All eight re-proved in the optional nonempty-output sweep. Seven have modeled
successful nonempty executions on both boundaries; q34 is UNSAT on both at two
rows per table. Its proof therefore does not exercise nonempty output at this
bound. SAT is modeled reachability, not runtime replay or exhaustive branch
coverage. Receipts and input/tool hashes are in
`/tmp/rbo-main-audit-20261019/new-proof-nonempty-4e7f9c024dd`; peak RSS was 0.13 GiB.

The first refreshed census used a 60-second construction ceiling and emitted
60 formulas, but TPCDS q2 timed out on the same snapshots that previously
completed in about 53 seconds. The final census uses 120 seconds for construction
and rendering. q2 completed in 43.9 seconds, q4 in 80.3 seconds, and q64
in 119.2 seconds; q64 remains close to the ceiling and timing-sensitive.
Memory limits are unchanged. The proof run used the stricter
60-second construction ceiling; the subsequent change affects only the benchmark
construction allowance and its documentation, with verifier semantics and the
proof policy unchanged. The source binding is recorded in
`/tmp/rbo-main-audit-20261019/final-source-binding.json`.

Reports, input/source hashes and available verdict artifacts are archived locally:

- `/tmp/rbo-main-audit-20261019/census-4e7f9c024ddf-20261019T185443Z`
- `/tmp/rbo-main-audit-20261019/proof-floor-0e7c1886047d-20261019T184213Z`
- `/tmp/rbo-main-audit-20261019/census-0e7c1886047d-20261019T183441Z`

These are dated measurements, not replacements for the checked-in coverage policy.

## Initial complete measurement (2026-09-06)

A fresh formula-only census covered the complete corrected corpus: TPCH
22/22 and TPCDS 99/99 emitted whole-query formulas. Separately, all 47 pinned
proofs passed at two rows per table, two tasks, and 60 seconds per query.
This raised the formula floor from 102 to 121, with a proof floor of 47.

The corpus includes three approved source corrections: explicit output aliases
and a Decimal-typed comparison literal in TPCDS q47/q57, and a Decimal-typed
zero in q67's `Coalesce`. These fix type-checking errors; joins, grouping,
windows and row limits are unchanged. All three prepare and emit formulas.
q51 is the only remaining physical-preparation failure; it still emits an
auditable pre-physical formula. Formula coverage does not establish executability.

TPCH ran as one complete suite; four disjoint TPCDS batches covered exactly
1..99. Source, query and tool hashes were unchanged across the census. The local
`/tmp/rbo-complete-corpus-twrb4n/receipt.json` indexes the reports and the
companion `inputs.json` records their source/tool baseline. These are local
receipts, not checked-in artifacts. The largest construction costs were q17
at 321 seconds and q39 at 941 seconds; q39 compares both result
slots jointly, not as separate proofs. Neither timing is a proof result.

## Proof usefulness and construction audit (2026-09-06)

A complete solver census on the frozen `6abc462dc40` baseline measured
**51 `VERIFIED_BOUNDED`, 69 `UNKNOWN`, and one `COUNTEREXAMPLE` candidate**
(TPCDS q40, not runtime-confirmed), at two rows, two tasks, and 60 seconds.
The receipt selects exactly 121 artifact-complete results; 28 infrastructure-
affected captures were repaired, without selectively retrying solver outcomes.
Reports, source/tool/input hashes, and the original failed captures are retained
under `/tmp/rbo-proof-depth-1FnuVM/repaired-census-receipt.json`.

TPCH q20 and TPCDS q23/q46 also proved on source replays and are newly pinned,
raising the proof floor to 50. q23 proves its complete result bundle jointly.
All three have modeled successful nonempty executions on both sides. q91
proved in the census but timed out on repeat with identical canonical bytes;
it is measured coverage, not a new mandatory proof. These promotions record
existing capability, not newly enabled semantics. The final native gate proved
all 50 pinned queries; `/tmp/rbo-proof-depth-1FnuVM/promoted-floor-receipt.json`
binds the final source, policy, reports and checked artifact hashes.

An optional nonempty-output sweep of the previous 47 pinned pairs found modeled
successful nonempty executions on both sides for 45 queries. TPCDS q8 and q34
returned `UNSAT` on both sides: their count thresholds cannot be reached at
two rows per table. This is not exhaustive branch coverage or runtime replay.
The same source-CLI sweep re-proved 46 pairs; q50 returned `UNKNOWN` at 60
seconds despite its earlier proof. A subsequent native proof-floor run proved
all 47, including q50 in 44.920 seconds with identical canonical bytes; retain
both outcomes as evidence of proof-budget sensitivity.
Raw per-query receipts are local `/tmp/rbo-proof-depth-1FnuVM/proof-depth/`.

After the changes below, a formula-only replay on the final source again
emitted **121/121 formulas**, with 76 byte-identical and 45 changed relative to
the exact census inputs. This is not a second full solver census. Source and
input hashes are cross-bound in `/tmp/rbo-final-formula-Qkud4F/receipt.json`
and its `binding-receipt.json`. q39 still costs 702 seconds to build/render and
produces a 1.176 GB formula, slightly larger (+0.029%); scaling is not solved.

A frozen-source q17 comparison measured the following construction costs;
these are single paired measurements, not solver results or timing gates:

| Metric | Before | After |
|---|---:|---:|
| Build + render | 206.50 s | 188.83 s |
| Peak RSS | 6,691,272 KiB | 5,966,436 KiB |
| Formula size | 703,421,013 bytes | 688,647,908 bytes |

The renderer alone preserves exact formula bytes while removing redundant
alias-ordering structures. Reusing already computed aggregate membership
predicates additionally shares their DAG and changes the serialization, not
their meaning. Admission, resource ceilings, arithmetic and solver deadlines
are unchanged. Source/input hashes and isolated renderer measurements are in
`/tmp/rbo-smt-profile-gCkmtH/`; the combined receipt is
`/tmp/rbo-final-q17-GYZKss/production_probe.log`.

## Fixed workload and host

Sources are `ydb/core/kqp/ut/rbo/data/schema/tpch.sql`,
`schema/tpcds.sql`, `yql-tpch/q1.yql..q22.yql`, and
`yql-tpcds/q1.yql..q99.yql`. The exact assembled query includes:

```yql
$to_decimal = ($x) -> { return cast($x as Decimal(12, 2)); };
$to_decimal_max_precision = ($x) -> { return cast($x as Decimal(35, 2)); };
$round = ($x,$y) -> { return $x; };
```

The real KQP host creates column-store tables with minimum partition count 16,
enables new RBO, disables YQL fallback, permits OLAP data queries, enables the
maximum language version and all backports, and clears the result-row limit.
It links the production PostgreSQL translator/runtime, not the dummy provider.
Every obligation uses two row slots per referenced table and two modeled tasks.
Capture ends before `ConvertToPhysical`; successful proof does not establish
executability or correctness of later lowering/runtime behavior.

## Run from the repository root

```bash
set -o pipefail
python3 ydb/core/kqp/opt/rbo/verification/tools/run_limited.py \
  balance ./ya make --build relwithdebinfo -DRBO_LOW_MEMORY_LINK=yes --threads=2 --link-threads=1 \
  --test-threads=1 --dist-store-threads=2 --memory-limit=48GB -tA \
  ydb/core/kqp/opt/rbo/verification/benchmark_ut \
  -F '*::TPCH' --test-env=RBO_COVERAGE_USE_SOLVER=0 \
  2>&1 | tail -n 100

python3 ydb/core/kqp/opt/rbo/verification/tools/run_limited.py \
  balance ./ya make --build relwithdebinfo -DRBO_LOW_MEMORY_LINK=yes --threads=2 --link-threads=1 \
  --test-threads=1 --dist-store-threads=2 --memory-limit=48GB -tA \
  ydb/core/kqp/opt/rbo/verification/benchmark_ut \
  -F '*::TPCDS' --test-env=RBO_COVERAGE_USE_SOLVER=0 \
  2>&1 | tail -n 100

python3 ydb/core/kqp/opt/rbo/verification/tools/run_limited.py \
  balance ./ya make --build relwithdebinfo -DRBO_LOW_MEMORY_LINK=yes --threads=2 --link-threads=1 \
  --test-threads=1 --dist-store-threads=2 --memory-limit=48GB -tA \
  ydb/core/kqp/opt/rbo/verification/benchmark_ut \
  -F '*ProofFloor*' 2>&1 | tail -n 100
```

The proof floor selects exactly the policy's proof queries, uses the pinned
`contrib/tools/z3/z3` executable with 60 seconds per query, and ignores ambient
`RBO_COVERAGE_*` settings. Only `VERIFIED_BOUNDED` satisfies its proof floor.

For a non-gating experiment, use `-F '*::TPCDS'` and explicitly pass:

```text
--test-env=RBO_COVERAGE_USE_SOLVER=1
--test-env=RBO_COVERAGE_TIMEOUT_MS=60000
--test-env=RBO_COVERAGE_QUERIES=1,4-7,96
```

Absent/empty/zero solver selection means formula-only; `1` selects hermetic Z3;
other values fail closed. The positive timeout defaults to 10000 ms.
Empty query selection means the full suite. Focused runs and solver experiments
do not enforce the full formula-dashboard floors. Bare ambient variables are
not inherited by the `ya` sandbox: pass `--test-env` explicitly.

## Reports and retained evidence

Tests write `tpch_coverage.json` / `tpcds_coverage.json` or
`tpch_proof_floor.json` / `tpcds_proof_floor.json` to their test output
directories. Report format version 5 has separate `summary` and
`prepare_summary` partitions. Each row retains `prepare_status` and
`prepare_reason` independently of semantic status.

`optimizer_failure_inventory` groups all failed preparations, including
formula/proof/unsupported rows captured before the failure.
`unsupported_inventory` groups semantic admission failures.
These inventories overlap; do not sum them. Terminal `OPTIMIZER_FAILURE`
means no exact normal pair was available. `HARNESS_ERROR` means capture,
execution, or subprocess protocol failed; it is not a semantic verdict.

Counterexamples, unknowns, schema mismatches, solver/protocol failures, failed-
preparation pairs, proof-floor results, and explicit solver-experiment results
retain relevant evidence, including successful proofs and their paired inputs.
Routine successful formula dashboards do not retain every large formula.
The subprocess result is captured before decoding. Diagnostic/proof records
retain raw stdout/stderr, command arguments, exit code, timing, and any emitted
formula in `process_artifacts`, with SHA-256 digests. Malformed JSON or an
exit/status mismatch must not discard those bytes.

The normal `artifacts` map retains the exact query, both supported snapshots
(or unsupported boundary diagnostics), and the byte-exact verdict when valid.
Its existing counterexample shape is unchanged for confirmation compatibility.
The parsed report verdict deliberately omits the witness: wide Decimal
integers must not be rounded by the C++ JSON object's numeric representation.
Only the SHA-bound raw verdict is authoritative for the candidate database.

The saved SMT is the canonical formula, not a transcript of the exact internal
solver portfolio. The command record identifies the verifier invocation, not
every Z3 branch. Preserve that distinction when reproducing timing or auditing
a proof; see [the theorem](contracts/THEOREM.md).
No source/tool content hashes or full solver transcript are implied by the
current report.

Every `COUNTEREXAMPLE` requires the separate
[confirmation workflow](README.md#confirm-a-candidate) on explicit isolated
targets. A missing witness or inconsistent artifact remains unresolved.

## Literal SUM proof timing (2026-09-05)

`aggregate.wrap_sum` now omits modular wrapping only when a literal/CASE sum's
entire inferred interval fits its Int64/Uint64 result. Unknown or overflowing
intervals retain the original encoding; no domain assumption is added.

Against `77c6028e3f8`, three alternating cold-process old/new pairs per query
used identical snapshots and Z3, two rows, two tasks, and 60 seconds. All twelve
runs verified. Only `aggregate.py` differed between the measured versions.

| Query | Old median | New median | Speedup |
|---|---:|---:|---:|
| TPCDS q62 | 43.880 s | 23.556 s | 1.86× |
| TPCDS q99 | 56.192 s | 23.371 s | 2.40× |

Times include snapshot loading, construction, canonical emission, and the full
production solver portfolio; interpreter startup and receipt writes are excluded.
Rendering stayed near 0.7 seconds: the improvement is in proof search. These are
measurements, not CI timing gates or a claim about every query.
Local receipts, source/input/solver hashes, and attempted formulas are indexed
by `/tmp/rbo-sum-repeatability-yV3yki/summary.json`; they are not checked in.

The proof floor adds TPCH q10 and TPCDS q50, q68, q76, q79. Same-input old/new
replays distinguish the gains: q50 changed from `UNKNOWN` at 60 seconds to
`VERIFIED_BOUNDED` in 40.692 seconds; the other four already proved on the
baseline and are newly pinned coverage, not newly enabled semantics.

## Policy maintenance

[benchmark_policy](benchmark_policy) is a JSON-only library for strict decoding,
floor evaluation, and policy-report rendering. Its
[small unit target](benchmark_policy/ut) runs without KQP, Z3, or per-test forks:

```bash
python3 ydb/core/kqp/opt/rbo/verification/tools/run_limited.py \
  balance ./ya make --build relwithdebinfo -DRBO_LOW_MEMORY_LINK=yes --threads=2 --link-threads=1 \
  --test-threads=1 --dist-store-threads=2 --memory-limit=48GB -tA \
  ydb/core/kqp/opt/rbo/verification/benchmark_policy/ut 2>&1 | tail -n 100
```

The benchmark harness owns the host, environment, subprocesses, artifact
retention, and corpus iteration. It retains the single fixed-contract query
membership lock and host/environment/process tests. Pure tiny-policy, malformed
decoder, monotonic-depth, and floor-regression tests run in the small target;
their assertions are not deleted to reduce heavyweight test overhead.
Do not weaken the lock as an incidental refactor or infer a new floor from a
focused run. Raise measured-coverage claims only with retained complete reruns.
