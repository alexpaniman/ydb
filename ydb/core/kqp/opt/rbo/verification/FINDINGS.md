# Findings and focused regressions

This is the maintained status ledger, not a count of failing tests. A historical
counterexample, a deliberately mutated plan, and a current runtime divergence
are different evidence. The [archived finding inventory](history/pre-audit-refactor/BENCHMARK_COVERAGE.md#optimizer-correctness-findings)
retains the original observations and fix commits; do not read its milestone
statuses as fresh results.

## Main 32979253d20

The [fresh replay](BENCHMARK_COVERAGE.md#fresh-main-replay) uses the
optimizer on main, with fallback disabled. The older repair commits in
the [inventory](FIX_INVENTORY.csv) describe historical work. The
following cases were checked directly on this revision. Several queries
can expose one cause. These rows do not give a new defect count.

| Input | Observed outcome | Control |
|---|---|---|
| [TPC-DS Q6, Q14 and Q54](#tpc-ds-q6-q14-and-q54-can-raise-a-scalar-error-with-empty-sales-tables), two competing date keys and empty sales tables | New RBO raises a scalar cardinality error. | Legacy returns empty results for Q6 and Q54. Q14 returns six NULLs in one row followed by an empty result. |
| [TPC-H Q2 and Q15](runtime_ut/README.md#decimal-joins), one eligible part or supplier | New RBO returns one row when the cost or revenue is NaN. Q15 can reach that value even with finite inputs. | Legacy returns the expected empty result. Both modes agree on the NULL, finite and infinity controls. |
| [Decimal joins](runtime_ut/replay_decimal_joins.py), two NaN keys | A correlated IN yields true in new RBO. A direct inner join returns a row in both modes. | Legacy returns false for IN. Scalar equality of a NaN with itself returns false in both modes. |
| [NaN membership](runtime_ut/nan-membership.md), Decimal, Float or Double | New RBO returns NULL for `NaN IN (1)` and drops the row for `NOT IN`. Correlated IN matches two NaNs. | Legacy returns false in both IN queries. With two NaNs, uncorrelated IN returns true in both modes. |
| [Decimal scalar subqueries](runtime_ut/nan-scalar.md), nullable and required keys | New RBO accepts NaN equal to a scalar NaN looked up by ID. With equality inside the subquery, both optimizers can return extra or missing rows and raise a scalar cardinality error. | Legacy rejects the comparison against the scalar result. Direct equality returns false in both modes. |
| [Floating EXISTS and NOT EXISTS](runtime_ut/nan-exists.md), one Double NaN and one Float NaN | A scalar equality becomes a semi or anti join key. New RBO accepts the row for EXISTS and drops it for NOT EXISTS. | Legacy and the scalar equality reject the match. A direct inner join matches both NaNs in both modes. |
| [Rounded join keys](runtime_ut/rounded-join-keys.md), integers one above 2²⁴ or 2⁵³ | New RBO drops the match in EXISTS and LEFT JOIN, and adds a row in NOT EXISTS. | Scalar equality succeeds. Legacy gets both subqueries right and loses the direct inner and left matches. |
| [Repeated empty grouping sets](runtime_ut/README.md#repeated-empty-grouping-sets), unused inner count | New RBO aborted on both empty and populated tables. Another populated run returned `INTERNAL_ERROR`. | Legacy returns 2. Keeping the inner count visible via `SUM(n)` works in both modes. |
| [COUNT DISTINCT in grouping sets](#count-distinct-can-overcount-a-grand-total), two groups with a shared value | New RBO reports 2 instead of 1 in the grand total for ROLLUP, CUBE and repeated empty grouping sets. | Legacy returns 1. Both modes return 1 for the one-row controls. |
| Scalar subquery in a projection, empty outer relation | New RBO errors when the scalar has two distinct values. | Legacy returns no rows. |
| [Shuffle elimination on MODULO_N shards](runtime_ut/README.md#historical-optimizer-queries) ([#64058](https://github.com/ydb-platform/ydb/issues/64058)) | New RBO returns `(2,1)` and loses `(4,2)`. The verifier found keys 2 and 4 and confirmed a lost match with the captured two-shard layout. | Legacy, disabling shuffle elimination, and using uniform shards each return both rows. Both optimized controls verify at two rows per table. |
| [Date parser](runtime_ut/replay_kernel_versions.py) using `%z` in a column filter | New RBO reports that the format requires YQL 2025.05, even on a NULL date. | Legacy and pushdown off return the expected IDs. All modes succeed on an empty table. |
| [Interval SUM](runtime_ut/replay_interval_sum.py) over three copies of 30,000 days | Scalar and window SUM return 30,000 days in new RBO. | The widened sum overflows on conversion to Interval. Legacy returns NULL. Both return NULL for two rows. |
| [Decimal primary key ranges](runtime_ut/replay_decimal_ranges.py) | 21 of 40 queries have replayed witnesses. The new plan can change rows or return `BAD_REQUEST`. | With finite and NaN parameter bindings, 24 of 52 runs differ from the expected set. |
| [Equal exclusive row bounds](runtime_ut/replay_exclusive_ranges.py) | New RBO reads the key for `k > 42 AND k < 42`. Six of 32 cases differ. | Different parameter names bound to the same value and strict bounds on a shorter prefix still give the empty result. |
| [Ordered UNWRAP with a discarded NULL](runtime_ut/README.md#historical-optimizer-queries) | New RBO can raise with two column shards and one scan task per shard. The historical SQL fixture reproduced the error at 16 shards with the default frontend. | Legacy returned the retained string on that fixture. Forcing YqlSelect made both raise. Filtering NULL before Top restored the answer. The unrestricted verifier result stays unknown. |
| [LEFT JOIN nullability](#outer-join-output-nullability) | New RBO changes an optional output to required. | The returned values match. The client types differ. |
| Empty correlated `COALESCE(SUM(i.Payload), 0)` | Both optimizers return NULL on an unmatched key. | A grouped left join with the default applied outside the join returns zero. |
| [Malformed REGEXP](#regexp-pushdown-can-hide-a-compilation-error) | Both optimizers discard the compilation error on pushdown. | With YQL 2026.03 and pushdown off, the first input row triggers the error. |

The TPC-H inputs exercise the [packed Decimal comparison](TRUSTED_CORE.md#null-equal-join-keys)
on main. Earlier physical proofs for Q2 and Q15 incorrectly used scalar
equality. These are new examples of the Decimal matching issue, already
represented by R4 and R5 below. Each benchmark returned exactly one extra
row on replay of its solver witness. The small test databases use legal
column values outside the usual TPC-H data distribution.

The [kernel version controls](TRUSTED_CORE.md#filter-initialization-and-yql-versions)
include both one-row solver witnesses. For the date test, the original
[optimizer regression](../../../ut/rbo/basic/kqp_rbo_yql_basic_ut.cpp)
checks an empty table. No input batch reaches its parser. The populated
case exposed a false equivalence proof in the earlier verifier.

To reproduce the engine checks, start in this directory with a built
`ydb/tests/tools/kqprun/kqprun`. Each driver saves its SQL and logs in
a new directory. Offline proof replay needs only Python, Z3 and the
captured plans.

```bash
export PYTHONPATH="$PWD"
work=$(mktemp -d)
for case in q6 q14 q54 projected outer_join_schema; do
    python3 runtime_ut/replay_scalar_demand.py "$case" --work "$work/$case"
done
python3 runtime_ut/replay_decimal_joins.py --work "$work/joins"
python3 runtime_ut/replay_grouping_sets.py --work "$work/grouping"
for case in distinct_rollup distinct_cube distinct_grouping_sets; do
    python3 runtime_ut/replay_scalar_demand.py "$case" --work "$work/distinct"
done
python3 runtime_ut/replay_kernel_versions.py --work "$work/filters"
python3 runtime_ut/replay_interval_sum.py --work "$work/interval"
python3 runtime_ut/replay_decimal_ranges.py --all --work "$work/decimal"
python3 runtime_ut/replay_exclusive_ranges.py --work "$work/exclusive"
```

### TPC-DS Q95 can fail during distributed execution

The [column-store comparison](../../../ut/rbo/statistics/correctness/kqp_analyzed_correctness_ut.cpp)
ran [Q95](../../../ut/rbo/data/yql-tpcds/q95.yql) alone twice on unmodified
main `32979253d20` at scale factor 0.1. Legacy completed both times.
New RBO failed before the test could compare rows.

| Run | New RBO error |
|---|---|
| 1 | Stage 11 lost its channel to stage 12 after three unanswered discovery requests (2005). |
| 2 | The `date_dim` scan requested a snapshot 2.86 seconds older than the shard's minimum (2017). |

Both errors also occurred on the verifier branch. The worker load varied
and the fixture collects full execution statistics only for new RBO.
The cause remains open.

The separate offline Q95 capture proves at both row bounds. It uses
different preparation settings, and the semantic model excludes peer
timeouts and snapshot expiry. This execution failure is separate from
the five benchmark counterexamples.

Run the focused comparison from the repository root.

```bash
set -o pipefail
balance ./ya make --build relwithdebinfo --auto-clean=no \
  -DRBO_LOW_MEMORY_LINK=yes --keep-going -tA -P --show-slowest-tests=2 \
  -F 'KqpCorrectnessAnalyzedStatistics::TPCDS+ColumnStore' \
  --test-param=CORRECTNESS_QUERIES=95 \
  ydb/core/kqp/ut/rbo/statistics/correctness 2>&1 | tail -160
```

## Counting confirmed optimizer findings

We have confirmed **at least 18 distinct new-RBO issues** through native
reproductions over the life of the project. One further issue in the
legacy optimizer brings the combined lower bound to **19**. These are
historical findings. To count defects still present on a particular
main revision, replay the regressions there. The [December 14 main
replay](#native-main-replay-on-december-14-2026) reproduced nine of the
19 historical failure patterns.

| New-RBO evidence | Count | Observable effect |
|---|---:|---|
| [Historically fixed optimizer defects](#fixed-production-optimizer-defects) | 11 | The numbered cases include lost rows, incorrect scalar errors and failures to lower valid subqueries. |
| [Decimal correlation](#decimal-and-like-runtime-follow-up-2026-10-23-in-progress) (R4) | 1 | Removing the scalar equality changed EXISTS and NOT EXISTS for NaN. |
| [Ordinary Decimal joins](#historical-main-rebase-and-compilation-corpus-2026-10-22) (R5) | 1 | A direct LEFT JOIN matched NaN to NaN and returned `(40,400)` instead of `(40,NULL)`. |
| [Empty correlated aggregates](#production-findings) (R7) | 1 | Even with the historical COUNT repair, `COALESCE(SUM(...), 0)` returned NULL for an empty group. |
| [Full join distribution](#production-findings) (R10) | 1 | Removing a required shuffle produced 20 separate NULL groups instead of one group of 32 rows. |
| [Grouped SELECT projection](tools/fixtures/grouped-distinct.sql) (R11) | 1 | Expressions lost operands and hidden group keys prevented DISTINCT from removing duplicates. Commit `426247eb033` records four wrong-result failures, counted together here. |
| [Grouping sets](#count-distinct-can-overcount-a-grand-total) | 1 | COUNT DISTINCT returned 2 instead of 1 in the grand total. |
| [Outer join nullability](#outer-join-output-nullability) | 1 | Clients received a required column where the original query returned an optional column. |

The [fix inventory](FIX_INVENTORY.csv) gives the repair groups in
parentheses. The [legacy optimizer's empty-aggregate bug](#production-findings)
(R25) still reproduced after fixing R7. Its separate `BuildGroup` path
needed its own repair.

Separately, the frozen logical rewrite corpus has [three reproduced counterexamples](#tpc-ds-q6-q14-and-q54-can-raise-a-scalar-error-with-empty-sales-tables).
Q6, Q14 and Q54 all expose scalar error timing. The historical records
already include early scalar errors, so the lower bound does not count
these three queries as independent new causes. Beyond the original eleven,
we exclude preparation-only failures. We also exclude shared engine
issues, numerical variation, plan-only evidence and deliberate mutations.

## REGEXP pushdown can hide a compilation error

The [one-row SQL example](runtime_ut/regexp-pushdown.md) reproduced on
main `262f96a9c21` with both optimizers. The new RBO fixture
`PredicatePushdown_Regexp` expects no error for the invalid pattern
`(` when pushed. The ordinary filter raises a compilation error from
YQL 2025.03. At 2025.02 both paths returned no rows. This shared
pushdown issue is outside the optimizer-specific count above.

The version boundary matches `ValidateRegexp`. The [OLAP compiler](../../../query_compiler/kqp_olap_compiler.cpp)
constructs the [kernel builder](../../../../../../yql/essentials/core/arrow_kernels/request/request.h)
without a language version. The [program registry](../../../../tx/program/registry.cpp)
also calls [LoadKernels](../../../../../../yql/essentials/core/arrow_kernels/registry/registry.h)
without a version. Both default to `MinLangVersion`, 2025.01 on that revision.
The [RE2 factory](../../../../../../yql/essentials/udfs/common/re2/re2_udf.cpp)
uses its own builder's language version for invalid-pattern validation.
On main `32979253d20` the [offline model](TRUSTED_CORE.md#filter-initialization-and-yql-versions)
finds a one-row witness. The same [runtime controls](runtime_ut/replay_kernel_versions.py)
cover empty input, NULL and the concrete solver witness.

To reproduce, build the runtime in the checkout to test and run the
[driver](runtime_ut/check_regex.py) from the verifier directory. It saves
the SQL, configurations, plans, errors and full result sets for each run.

```bash
(cd "$checkout" && balance ./ya make --build relwithdebinfo ydb/tests/tools/kqprun)
python3 runtime_ut/check_regex.py "$checkout" "$(mktemp -d)" --controls
```

## Native main replay on December 14, 2026

The [issue-ready SQL examples](runtime_ut/optimizer-issues.md) include a
fifth run of Q6, Q14, Q54 and the standard deviation query on four identical
integers. The audit counts below cover the original four runs of those cases.

**TPC-DS Q6, Q14 and Q54 reproduced in all four two-date runs per mode.**
Expected preserves legacy error timing for these inputs. The tables that
would consume the ambiguous calendar lookup are empty.

| Query | Expected | Legacy | New RBO |
|---|---|---|---|
| Q6 | Zero rows | Zero rows | Scalar cardinality error |
| Q14 | One row with six NULLs, then zero rows | One row with six NULLs, then zero rows | Scalar cardinality error in statement 2 |
| Q54 | Zero rows | Zero rows | Scalar cardinality error |

The two qualifying calendar rows satisfy the declared keys but violate
calendar dependencies expected in generated data. The one-row controls
succeeded. Original Q58 raised the expected error in both modes.

Upstream main was [`d1f2ce9dd656`](https://github.com/ydb-platform/ydb/commit/d1f2ce9dd6563ae29fd64bae8f681a93e8d5fc51).
The clean checkout matched the remote before the build and again at 01:56 UTC.
The native `kqprun` query runner executed 185 SQL and input combinations in
both modes, then repeated 37 pairs three times for **592 executions**. Each
execution used a fresh single-node YDB with optimizer fallback disabled.
The configurations in each pair differed only in `EnableNewRBO`.

**Eight of 18 historical new-RBO findings and the one legacy finding**
reproduced. These counts follow the historical ledger. Matching symptoms
alone cannot identify a particular faulty commit.

| Historical finding | Observation on this revision |
|---|---|
| 6, scalar error with no consumer | With two scalar rows and an empty outer result, legacy returned zero rows and new RBO raised a cardinality error in all four runs. |
| 10, ordered LIMIT and UNWRAP | At 16 partitions without the YqlSelect pragma, legacy selected `present` and new RBO failed in all four runs. With forced YqlSelect, legacy also failed in three of four runs. |
| R4 and R5, Decimal NaN | Both modes matched NaN in EXISTS and ordinary joins even though the scalar equality control returned false. |
| R7 and R25, correlated aggregates | Both implementations returned NULL instead of 0 for an unmatched key in `COALESCE(SUM(...), 0)`. MIN and MAX behaved the same way. An existing all-NULL group returned 0. |
| R10, full join | For 32 right-only rows grouped by the left key, new RBO produced four NULL groups of 7, 7, 9 and 9 with shuffle elimination. Disabling it restored one group of 32 in all four runs. |
| Grouping sets | ROLLUP, CUBE and repeated GROUPING SETS counted one distinct value twice in the grand total under new RBO. |
| Outer join schema | New RBO returned required `Int64` for `b` where legacy returned `Optional<Int64>`, even with zero rows. |

Cases 1–5, 7–9, 11 and R11 did not reproduce their historical failures.
Both modes rejected a consumed two-row scalar, sometimes with different
status codes. For case 7, forced YqlSelect preserved the nested error in
both modes. Without the pragma only legacy suppressed it. All five R11
projections matched the expected bags on row and column tables.

### Additional observations on this revision

- The [mixed-scale Decimal example](#equal-decimal-values-can-reach-different-tasks-before-a-semi-join)
  also failed in native execution. For column-table cases 17–20, new RBO lost
  the EXISTS match and kept the NOT EXISTS row in both directions for 1
  versus 1.0 and 3 versus 3.0. All four runs per case agreed. A nullable
  row-table reduction with Grace join lost 1 versus 1.0. Explicitly casting
  the low-scale key to `Decimal(12,1)` before comparison restored the match.
- New RBO failed to prepare the constant and group-key HAVING examples and
  the NULL-safe left join. LIMIT 0 with UNWRAP failed even on an empty
  column table. The plain string projection succeeded on this runner.
- Both modes returned one of two rows with LIMIT 4294967297. Legacy
  DISTINCT retained both signs of zero where new RBO retained one.
  Identical integers sometimes produced nonzero sample standard deviation.
  These observations are separate from the historical count.

The Artifact **YDB optimizer recheck · main d1f2ce9dd656** includes the
SQL catalogue, results CSV and replay ZIP. The archive has the exact
settings, typed results, error excerpts, emitted programs and available
plans. The report and CSV give an expected outcome for each case and
list observed differences before matching controls. The revised ZIP's
SHA-256 is `75cbac5df55890be756f92a95eff414d339405990c9c3871aedbcbec9c6393c8`.
The five examples in its README matched the reference after extraction.

## COUNT DISTINCT can overcount a grand total

The [grouping suite](offline/README.md#check-grouping-sets) found one
wrong-result bug in three queries. The smallest example is
`GeneratedGroups-16.sql`. Give the table two rows with different values
of `a` and the same non-NULL `b`.

```sql
CREATE TABLE `/Root/GroupingKeys` (id Int64 NOT NULL, a String, b String, PRIMARY KEY (id));
UPSERT INTO `/Root/GroupingKeys` (id,a,b) VALUES (1l,'x','same'), (2l,'y','same');
```

```sql
PRAGMA YqlSelect = 'force';
SELECT a, COUNT(DISTINCT b) AS n FROM `/Root/GroupingKeys` GROUP BY ROLLUP(a);
```

| Output group | Legacy | New RBO |
|---|---:|---:|
| x | 1 | 1 |
| y | 1 | 1 |
| NULL (grand total) | 1 | 2 |

At event 2, [ExpandSingleDistinct](../rules/expand_distinct_aggregation.cpp)
deduplicates `(a,b)` below the aggregate template and changes the outer
trait to ordinary COUNT. Event 3 [expands the grouping sets](../rules/expand_grouping_sets.cpp).
The grand total drops `a` from the outer group. Its input still contains
both `(x,same)` and `(y,same)`, so it counts the same value twice.
The same expansion is safe if the retained tuple already identifies
each input row, as in the suite's `COUNT(DISTINCT id)` controls.

Z3 found two-row counterexamples at event 2 and from Initial to the
physical endpoint for ROLLUP, CUBE and repeated empty grouping sets.
The [single-node replay](runtime_ut/README.md#count-distinct-and-grouping-sets)
used printable strings and confirmed all three differences. The one-row
controls agreed. For CUBE, both the grand total and the group on `b`
overcount. With two copies of `()`, both grand totals overcount.

On main `32979253d20` we repeated the three two-row checks with the
exact SMT inputs. In each witness one `a` was NULL and the strings
contained zero bytes. All three overcounts reproduced. The examples
with printable strings and the one-row controls above also reproduced.

## Equal Decimal values can reach different tasks before a semi join

The [December 14 replay](#native-main-replay-on-december-14-2026) reproduced
the lost match in single-node YDB. The original evidence below isolates
the routing decision in a captured plan.

The captured two-task HashV2 plan loses a match. The real DQ output
partitioner confirms the routing and the explicit SMT interpreter confirms
the result difference with those tasks fixed. This is a plan-level
reproduction. A distributed cluster execution remains untested.

Generate the schema and queries with
`python3 tools/regression_inputs.py /tmp/decimal --suite decimal-joins`.
Case 17 uses the following query.

```sql
PRAGMA YqlSelect='force';
PRAGMA ydb.CostBasedOptimizationLevel='0';
PRAGMA ydb.HashJoinMode='grace';
SELECT l.Id AS id, l.K AS original_key FROM `/Root/DecimalDomainLow` AS l
WHERE EXISTS (SELECT 1 FROM `/Root/DecimalDomainHigh` AS r WHERE r.K = l.K);
```

Give each table one row with Id 1. In the low table store 1 as Decimal(10,0).
In the high table store 1.0 as Decimal(12,1). The logical query returns the
low row. The stage graph shuffles the original keys, so DQ sends coefficient
1 to task 0 and coefficient 10 to task 1. Neither task can find a pair. The
common-type conversion in `kqp_rbo_physical_join_builder.cpp` happens locally,
after the shuffle in `kqp_stage_graph.cpp`. The same issue adds an unwanted
row for NOT EXISTS and works in both input directions (cases 17–20).

Run `--native-endpoint` on the initial and final history snapshots with
`--rows 1`. Its default symbolic partition functions permit collisions and
splits. Look for [`witness_routing`](TRUSTED_CORE.md#comparing-shuffle-keys)
equal to `dq_hash_v2_two_tasks` for the finite split. A `routing_independent`
result can identify a separate comparison issue at NaN. For a concrete
check, `routing_ut/decimal_shuffle_ut.cpp` exercises
the two production output channels. `test_decimal_shuffle_precedes_join_conversion`
pins the corresponding task decisions and values in the explicit SMT model.
The control values 3 and 3.0 reach task 0 together. The broadcast plans
(cases 36–39) preserve matches for all inputs at the tested bounds.

On the December 26 build (`32979253d20`), fresh captures of cases
17–20 cast the key before the shuffle. At one row per table with
`max_decimal_abs_sum` of 99999999999 on each key, both the normal and
explicit checks prove all four comparisons. Moving that cast after the
shuffle with [`late_cast`](offline/history/native_edits.py) reproduces
all four differences under `dq_hash_v2_two_tasks`. The finite bound
isolates this failure. With special values admitted, cases 19, 20, 38
and 39 instead give routing-independent NaN differences on that build.

## JSON_VALUE can change DISTINCT results on ColumnShard subcolumns

The [offline replay](json_replay/main.cpp) calls the production
`JsonDocumentSqlValueConvertToUtf8` UDF and reads the same binary JSON
documents through the ColumnShard subcolumn accessor. It uses the quoted
member path `$."a.b.c"` from JsonValueDistinct 01, event 8. The key
`a.b.c` is a single object member. The scalar extraction maps two
different numbers to the same Utf8 string.

| Input document | Scalar UDF | BinaryJson subcolumn | Double subcolumn |
|---|---|---|---|
| `{"a.b.c":1}` | `1` | `1` | `1` |
| `{"a.b.c":2.5}` | `2.5` | `2.5` | `2.5` |
| `{"a.b.c":10000000000}` | `1e+10` | `10000000000` | `10000000000` |
| `{"a.b.c":10000000001}` | `1e+10` | `10000000001` | `10000000001` |
| `{"a.b.c":9007199254740991}` | `9.007199255e+15` | `9007199254740991` | `9007199254740991` |
| **Distinct strings** | **4** | **5** | **5** |

Both colliding integers are exactly representable in binary64.
[Json2](../../../../../../yql/essentials/udfs/common/json2/sql_value.h)
formats a Double with [`ToString(double)`](../../../../../../util/string/cast.cpp).
[TJsonValueView](../../../../formats/arrow/accessor/common/json_value_view.cpp)
converts integral numbers in the signed 64-bit range to integers before
formatting them. The replay verifies both storage types and checks the
preconditions for the `VisitValues` branch in
[TGetJsonPath](../../../../formats/arrow/program/kernel_logic.cpp).

Run the standalone replay from the repository root.

```bash
balance ./ya make --build relwithdebinfo ydb/core/kqp/opt/rbo/verification/json_replay
replay=ydb/core/kqp/opt/rbo/verification/json_replay/kqp_rbo_json_replay
"$replay" '$."a.b.c"'
"$replay" --example-rows 1 '$."a.b.c"'
"$replay" --example-rows 2 '$."a.b.c"'
```

The two short runs use exactly the documents supplied by the
[verifier diagnostic](native_adapter/json_example.py). The one-row run
shows a changed string. With two rows the scalar result collapses to one
distinct value and each subcolumn result retains two. The replay exits
with code 1 if either conversion differs from the displayed example.

The replay counts the distinct output strings locally. It does not run
a database or establish that a specific table uses subcolumns. The
[ordinary Arrow kernel](../../../../../../yql/essentials/core/arrow_kernels/request/request.cpp)
can use the same Json2 conversion as the scalar path. The captured
catalog records column storage without selecting the accessor. Keep
the two [function identities](native_adapter/contracts.py) separate.
The [one-row comparison](TRUSTED_CORE.md#one-row-smt-for-distinct-and-limit)
therefore reports `UNKNOWN` even at 10¹⁸ rows per table. Its
`equivalence_condition` identifies the two functions, the column
and the path. See `conditional_counterexample` for the required accessor,
the complete rows, both output bags and arguments to replay the functions.
Only the projection needs native code. The ordinary verifier stays offline
and independent of the production libraries.

### The difference can survive a cast to Double

The [OlapProjection queries](../../../ut/rbo/reads/kqp_rbo_yql_reads_ut.cpp)
include both a projected Double and an ORDER BY on that value.
For example, the fourth query has the following expression.

```sql
CAST(JSON_VALUE(jsonDoc1, '$."a"') AS Double)
```

Set `jsonDoc1` to `{"a":10000000001}`. The [native replay](json_replay/main.cpp)
uses the same [MiniKQL parser](../../../../../../yql/essentials/minikql/comp_nodes/mkql_fromstring.cpp)
on all three strings. Run `"$replay" --cast-example '$."a"'` with the helper above.

| Conversion | Utf8 result | Parsed Double | Unsigned binary64 bits |
|---|---|---:|---:|
| Json2 | `1e+10` | 10000000000 | 4756540486875873280 |
| BinaryJson subcolumn | `10000000001` | 10000000001 | 4756540486876397568 |
| Double subcolumn | `10000000001` | 10000000001 | 4756540486876397568 |

This is the same formatting issue as the DISTINCT example. It can change
a returned number even on a single row. The [full-plan replay](BENCHMARK_COVERAGE.md#checking-json-storage-projections)
checks each measured path against the original plans and leaves unrelated
extractions unconstrained. A change still requires a read using the tested
subcolumn path. The default verdict remains `UNKNOWN`.

## Outer join output nullability

New RBO changes the type of `b` from `Optional<Int64>` to `Int64` in
the following query. Both tables have a required `Int64` primary key
`id` and an optional `Int64` column `k`.

```sql
SELECT l.id AS a, r.id AS b
FROM lhs AS l LEFT JOIN rhs AS r ON l.id = r.k
WHERE r.id > 0 ORDER BY l.id;
```

The [native replay](runtime_ut/README.md#outer-join-output-schema)
compares the same SQL in both modes. The legacy result contains an
`optional_type` wrapper around column `b`. New RBO omits the wrapper,
even for the empty result. The filter rejects every NULL-padded row,
so changing the join to an inner join preserves the values. Clients
that inspect the schema can still distinguish the results.

For `02-outer_join-01.sql`, the first rewrite that changes the result
schema has the following shape. Column names replace capture IDs and
copy projections are combined. Both joins use `l.id = r.k AND l.v IS NOT NULL`.

| Before event 2 | After event 2 |
|---|---|
| Left join lhs and rhs | Filter rhs on `r.id > 0` |
| Filter the joined rows on `r.id > 0` | Inner join lhs and the filtered rhs |
| Return `l.id` and optional `r.id` | Return `l.id` and required `r.id` |

The generated corpus has 64 such schema changes. The first event to
narrow a column in each of three inspected traces was `Push filter into join`
(`02-outer_join-01` event 2, `08-outer_join-02` and `10-top-34` event 3).
Legacy translation rejects the extra single-table predicate in the
original `ON` clause. For the paired controls we moved that predicate
to `WHERE`, retaining the strict test on the nullable side. The test
already discards all unmatched rows. On five rows per table, both modes
ran each control and produced the same rows as the original new RBO query.
All 64 paired controls showed the expected type difference. These runtime
checks cover the fixture only. See the [bounded checks](BENCHMARK_COVERAGE.md#current-offline-results)
for the separate row and schema verdicts.

## A grouped query with HAVING TRUE fails in new RBO preparation

With two probe rows whose value is 3, the following query returns the group
`(3, 2)` under the legacy optimizer. New RBO with fallback disabled raises
`INTERNAL_ERROR` during preparation. The diagnostic points to
`ProcessAggregationsInHaving` and reports `Invalid number of filters for HAVING.`

```sql
PRAGMA YqlSelect = 'force';
SELECT p.val, COUNT(*) AS n FROM probes AS p GROUP BY p.val HAVING TRUE;
```

The same error reproduced with `HAVING p.val = 3` and three comparisons of
the grouping key to scalar lookups, including one returning MIN. Four controls
returned `(3, 2)` in both modes. They used `HAVING COUNT(*) > 0`, a MIN of
the grouping key in HAVING, a WHERE after grouping, and a WHERE before grouping.
The failing preparation produced no pair of endpoint snapshots.

## Four identical integers can have a reported sample standard deviation of 0.5

A 16-shard column table contained four copies of the exactly representable
Int64 value 6,755,399,441,055,746. A filter selected all four rows. Legacy
YDB returned count 4, identical minimum and maximum, and sample standard
deviation 0.5. Its second statement returned a group for
`HAVING STDDEV_SAMPLE(v) > 0.0`. New RBO returned zero and discarded the
group on that run. Each statement can choose its own aggregation schedule.

In a fresh replay on exactly four input rows, **both optimizers returned
0.5**. New RBO consumed three partial rows in the first statement. Its
second statement consumed two and discarded the group. In a separate
eight-row table, new RBO kept the group for the same HAVING condition
with four qualifying values and three partial rows.
Three qualifying copies, one shard, and four copies of the small integer 4
each returned zero in the controls. Other runs on the same values also
returned zero. The incorrect output depends on how partial states merge.

The Welford merge computes a count-weighted mean. With this value x,
combining one copy with two can round the mean to x + 1 in binary64, even
though the partial squared deviations are both zero. Merging one more x
then gives squared deviations totaling 0.75. Dividing by 3 and taking the
square root gives 0.5. The native verifier proves a constant integer case
through three contributors and requires an exact weighted mean for a
larger group of nonzero values. [Replay the data and inspect the plans](runtime_ut/README.md#standard-deviation-of-identical-integers)

For four equal integer inputs, the first positive value that can produce
a nonzero deviation in these reductions is **3,002,399,751,580,331**.
Every smaller positive integer has an exactly representable triple.
At this value, rounding the triple and dividing by three shifts the
partial mean down by 0.5. Combining that partial with the fourth value
gives M2 of 0.1875 and a sample deviation of **0.25**.

On 16 shards, 256 groups of four copies each produced a maximum sample
deviation of 0.25 in two runs per optimizer. A second statement with
`HAVING STDDEV_SAMPLE(v) > 0` returned 89 and 78 groups under new RBO,
and 87 and 64 under legacy. With three copies, or four copies of the
integer immediately below the boundary, every run returned zero qualifying
groups. A separate single-group layout also returned zero on all runs.
Extracting the four rows of one affected group preserved the failure.
Both optimizers returned 0.25 on that four-row seed and zero on another
execution of the same seed. The two statements schedule their aggregates
independently. [Run the four-row boundary case](runtime_ut/README.md#standard-deviation-of-identical-integers)

## A ColumnShard LIMIT of 4,294,967,297 can return just one row

**Historical, fixed by [#63627](https://github.com/ydb-platform/ydb/pull/63627).**
On main `32979253d20` both optimizers returned both rows for the
ordered query, including with a single shard. The [current reader](TRUSTED_CORE.md#columnshard-read-limits)
ignores oversized storage requests. The [fault injection](offline/history/stages.py)
deliberately restores the one-row cap in a separate plan.

On December 3, a one-shard column table held three distinct IDs. Both
optimizer modes returned one row for LIMIT 4,294,967,297, two for LIMIT
4,294,967,298, and all three for LIMIT 4,294,967,296. LIMIT 4,294,967,296
OFFSET 1 with ORDER BY returned zero rows. The expected result has two rows.
The one-row result also reproduced without ORDER BY.

The unordered query's Initial RBO tree takes a 64-bit limit over a scan.
Its Final tree also pushes that limit into the column read. The scan request
passes ItemsLimit to a constructor taking ui32. A low word of one therefore
stops that reader after one row. A zero low word disables the storage limit.
The final Take still uses the original 64-bit count.

The offline verifier originally proved the unordered pair at two rows because
it modeled the pushed count at full width. With the historical storage
conversion, Z3 found two input rows, `(id, v) = (1, 0), (0, 0)`.
The SQL admits both IDs. Replaying these exact inputs returned one ID in
both optimizer modes. Replaying only the first row returned that ID in both.
[Run the width and zero-low-word controls](runtime_ut/README.md#columnshard-scan-limit-width)

## TPC-DS Q58 and two generated error-demand variants

On the December 3 worktree the original Q58 passed the native endpoint proof
at 10¹⁸ rows per table. In paired YDB executions with empty sales tables, two
qualifying dates caused the scalar-cardinality error in both modes. This held
for equal week numbers, two NULL weeks and a NULL paired with a present week.
Zero or one qualifying date returned zero rows in both modes. With one
matching item and one sale per channel, both optimizers returned the same full
result row with one qualifying date and raised the error with two.

Adding `d_year == 1999l` to all three week membership filters changes when
the scalar is evaluated. Both qualifying dates in the seed have NULL years,
so the membership filter can discard both rows before reading the scalar.
Legacy returned zero rows. New RBO raised `PRECONDITION_FAILED`. The same
difference reproduced in a two-table query with one sale and with no sales.
An independent empty table supplying the probe also reproduced it.

A diagnostic solver query found a concrete input for the independent-table
variant below. Store sales and items were empty. The two dates had keys
−1 and 0, both had year 2000 and week 0. Replaying all decoded columns in YDB
returned zero rows under legacy and raised the scalar-cardinality error under
new RBO. Replaying just the first date returned zero rows under both. The
ordinary two-row verifier verdict is UNKNOWN because an eager guard can fail.

```sql
SELECT s.ss_ticket_number
FROM store_sales AS s
WHERE s.ss_sold_date_sk IN (
    SELECT i.i_item_sk FROM item AS i
    WHERE i.i_brand_id = (SELECT d.d_week_seq FROM date_dim AS d WHERE d.d_year = 2000)
);
```

Changing only LIMIT 100 to LIMIT 0 on full Q58 returned zero rows in both
modes on the two-date seed. In a two-table reduction with LIMIT 0 and an
empty sales table, repeated executions also exposed a MiniKQL error. With
two qualifying dates, legacy could return zero rows or raise the scalar
cardinality error. New RBO could return zero rows or fail in WideFetch.
[Replay the generated cases](runtime_ut/README.md#scalar-subquery-demand)

## An empty wide iterator can fail on a generated inner join with LIMIT 0

A two-table reduction needs no scalar subquery. The left table was empty,
and the right table contained one row. The query selected the left ID from
an inner equijoin with LIMIT 0. Legacy returned zero rows twice. Across four
new-RBO runs on four shards, three returned `PRECONDITION_FAILED` for an
unsupported WideFetch and one returned `INTERNAL_ERROR` from NarrowMap,
which expected a wide flow. With LIMIT 1 both modes returned zero rows twice.

The compiled new-RBO program emits `FromFlow(EmptyIterator(Flow<Multi<Int64>>))`
from a wide stage and uses another EmptyIterator as the input of NarrowMap.
The legacy program keeps the typed join pipeline below Take. The offline
proof verified the Initial and Final trees at two rows per table. This failure occurs during subsequent
MiniKQL lowering or execution. The replay saves both compiled programs.
With two matching pairs, four other runs reproduced the error under new RBO.
They selected one column, selected two columns, added OFFSET 1, or added
ORDER BY. Legacy returned zero rows in all four cases. A single-table
LIMIT 0 returned zero rows in both modes. LIMIT 1 OFFSET 1 on the join
returned one row in both modes. Initial-to-Final proofs cover all six of
these queries at 10¹⁸ rows per table and two modeled tasks.
[Run the reduced joins](runtime_ut/README.md#scalar-subquery-demand)

## A discarded customer name can raise an error in a generated Q84 variant

On the December 3 worktree at `5ef592bb4ca`, a three-table reduction of
Q84 returned the first customer by ID and unwrapped the selected name.
Both customers matched the same household and income band. The first
customer was named Ann and the second had a NULL name. Legacy returned
`(a, Ann)`. New RBO raised `PRECONDITION_FAILED`. Its compiled TopSort
constructed the tuple containing `Unwrap` on input. The legacy plan
applied `Unwrap` after its WideTopSort. With one customer both succeeded.
[Generated SQL and replay](runtime_ut/README.md#errors-on-rows-discarded-by-topsort)

With the six original tables and `LIMIT 100`, every customer matched every
return. Only the last customer in sort order had a NULL name. With 10
customers and 11 returns both modes raised the error. With 11 customers
and 10 returns, legacy returned 100 rows and new RBO raised it. With two
customers the first differing return count was 100. At 99 both modes
raised the error. In these tests the checked payload was `Unwrap`.
The original Q84 payload concatenates the names.

Tracing MiniKQL `ConcatStrings` on the original Q84 SELECT confirmed the
evaluation difference with short, individually labeled names. With 11
customers and ten matching returns, new RBO formed 110 complete names and
legacy formed 100. Only new RBO formed the last customer's name. This held
on both one and 16 shards. With 12 customers on 16 shards the counts were
120 and 100. With ten customers both evaluated 100 names. Both optimizers
returned the same 100 ordered rows in every pair. A length error on the
original SQL remains hypothetical. The verifier can now check the full
query under a byte bound applied to each actual joined row.
[Check the eligible names](native_adapter/README.md#checking-concatenated-lengths-on-eligible-rows)

The six complete SF1 tables held 2,365,534 rows. The joins produced 22 rows
from 21 customers, with a maximum formatted name length of 18 bytes. At
SF10 the tables held 5,553,452 rows, yielding 1,223 join rows from 661
customers with a maximum of 21 bytes. In both optimizer modes the original
SELECT matched the independent computation of all 22 and 100 returned rows,
respectively. A separate native aggregate over the query's joins verified
both row counts and maxima. These measurements discharge the offline byte
condition at the 10¹⁸-row bound on both datasets.

The documented analytical-table row limit is 8 MiB. On this build a
normal SQL UPSERT stored two Utf8 fields of 8,388,609 bytes each in the
same ColumnShard row. A subsequent SELECT read both byte lengths back.
The verifier therefore keeps the format-level Arrow offset bound for
unrestricted ColumnShard scans. Under an explicit 8 MiB bound on just
the first name, original Q84 proves through 10¹⁸ rows per table.
[Documented analytical limits](../../../../../docs/en/core/concepts/_includes/limits-ydb.md)

The checked Arrow binary builder limits a values buffer to `INT32_MAX − 1`.
The array validator accepts an endpoint offset equal to the buffer size,
and the ColumnShard scan actor can return an existing array. The verifier
uses the signed offset bound for an unrestricted scan.
[Arrow builder](../../../../../../contrib/libs/apache/arrow/cpp/src/arrow/array/builder_binary.h)
[Array validation](../../../../../../contrib/libs/apache/arrow/cpp/src/arrow/array/validate.cc)
[ColumnShard scan](../../../../tx/columnshard/engines/reader/actor/actor.cpp)

The Initial Q84 plan reads both names from a single customer row. Following
these columns back through the filter and five joins allows the verifier
to check all customers once, independently of join fanout or sales data.
The complete original output proves through 10¹⁸ rows per table using the
following customer exports and arbitrary data in the other five tables.

| Generator scale | Customer rows checked | Maximum formatted-name byte bound |
|---|---:|---:|
| SF1 | 100,000 | 24 |
| SF10 | 500,000 | 25 |
| SF100 | 2,000,000 | 26 |
| SF1000 | 12,000,000 | 26 |

These widths include both separator bytes. The earlier 18- and 21-byte
measurements used only customers surviving the joins. Each export yielded
an 11-byte first-name limit and a 13-byte last-name limit. The regular
endpoint verifier rechecked Q84 using only the 11-byte fact in under one
second on the measured host. A separate proof used only the SF1000
shard's header and its 1,623,844,269-byte length. Any complete record
conforming to that header has at most 1,623,844,271 bytes of formatted
name, even if its contents change. This endpoint check took 0.90 seconds.
The record-by-record check with SHA-256 and reusable column maxima took
74 seconds. A generated variant taking the second name
from the address table declined the customer-only check. A variant
using first name twice counted its bytes twice.
[Run the source-data proof](native_adapter/README.md#checking-concatenated-lengths-on-eligible-rows)

## DISTINCT on stored Double zeros changes cardinality

On the December 3 worktree at `5ef592bb4ca`, a four-shard column table
contained two rows, with Double values `-0.0` and `+0.0`. Both optimizers read
back both signs in primary-key order. With the same forced YqlSelect frontend,
`SELECT DISTINCT fp` returned one zero under new RBO and both signs under the
legacy optimizer. Counting the resulting rows returned 1 and 2, respectively.
Swapping the signs assigned to the primary keys preserved the difference.
It also reproduced on a single storage shard. The companion
`SELECT fp, COUNT(*) FROM inputs GROUP BY fp` returned one group of size two
in both optimizer modes on both one and four shards.

Returning the DISTINCT subquery as a scalar succeeded under new RBO and
raised a cardinality error under legacy in four paired minimal-table runs.
Two equal positive zeros or two equal negative zeros yielded a single scalar
in both modes. Both physical plans included a HashV2 shuffle between aggregate
stages. The new-RBO representative could have either sign. The verifier
now models [logical new-RBO groups](TRUSTED_CORE.md#logical-double-grouping-and-distinct).
Legacy execution and physical partitioning remain outside that proof.
Run `zero_distinct` or `zero_scalar` to reproduce
the cardinality difference. [Replay instructions](runtime_ut/README.md#scalar-subquery-demand)

## TPC-DS Q6, Q14 and Q54 can raise a scalar error with empty sales tables

On the December 3 worktree at `5ef592bb4ca`, both optimizers ran the original
SQL with `PRAGMA YqlSelect = 'force'` and fallback disabled. Each database had
two dates with different primary keys. Every other table was empty. These inputs
satisfy the declared schema. They need no sales, customer or item rows.

| Query | Two qualifying dates | Legacy optimizer | New RBO |
|---|---|---|---|
| Q6 | February 2000, different month sequences | Zero rows | Scalar cardinality error |
| Q14 | December 16, 1999, different week sequences | One row in result 1, zero in result 2 | Scalar cardinality error in statement 2 |
| Q54 | March 1999, different month sequences | Zero rows | Scalar cardinality error |
| Q58 | February 19, 1998, different week sequences | Scalar cardinality error | Scalar cardinality error |

The offline scalar diagnostic also found inputs on the unmodified Q6, Q14
and Q54 captures. Replaying all three reproduced the runtime difference.
Q14 needed only two December 16, 1998 dates with identical week sequences.
Q54 reproduced with one NULL month sequence and one non-NULL sequence. A
two-result generated query returned the values 42 and 0 under the legacy
optimizer and a scalar cardinality error in new RBO.

With one qualifying date, all four queries succeeded in both modes. Q14 used
spilling in both modes. The other three used ordinary execution.
[Reproduce the paired engine runs](runtime_ut/README.md#scalar-subquery-demand).

The [offline endpoint check](BENCHMARK_COVERAGE.md#physical-endpoint-results)
also finds witnesses on the original Q6, Q14 and Q54 captures. In each
case the Initial logical query succeeds and the routed Final query fails.
The [join demand argument](TRUSTED_CORE.md#scalar-timing-and-complete-results)
uses native implementation metadata. It leaves the evaluation timing of
the intermediate logical scalar projections open.

For a small replay, leave every other table empty. Use two `date_dim`
rows with keys 1 and 2, IDs D1 and D2, and week sequence 25. Set the
month sequences to 100 and 101. For Q6 set both dates to February 2000.
For Q14 set both to December 16, 1998. For Q54 use March 1999. With
the month sequences both set to 100, Q6 and Q54 succeed on both sides
because DISTINCT leaves one value. Q14 still fails on Final because its
scalar lookup counts rows. Removing the second date makes every
comparison succeed on both sides.

The [offline stage replay](BENCHMARK_COVERAGE.md#offline-stage-release)
compares two adjacent **new RBO** plans at `Push filters before inlining`.
On its own saved rows for Q6, Q14's second result and Q54, the plan before
pushdown errors and the plan after it succeeds. This direction applies to
that local rewrite. The table above compares complete executions of two
different optimizers on the two-date input.

A two-table reduction projects an uncorrelated `SELECT DISTINCT v` from an
empty outer table. The Initial plan binds the scalar in the outer Project.
The Final plan computes the distinct inner values, counts them and sends the
checked value from its own stage into a cross join. With two distinct inner
values, new RBO raises `Scalar subquery returned more than one row` and the
legacy optimizer returns an empty result. A scalar in a filter or a join
filter reproduced the difference. Removing the outer FROM forces the scalar
for one result row, and both optimizers then raise the error.

Generated month lookups on a separate empty probe table reproduced the
distinction between one value and one row. With two separate rows for the
same month, both carrying 3, `SELECT DISTINCT val` succeeded in both modes.
Removing DISTINCT made new RBO raise the cardinality error while legacy
still returned zero rows. With DISTINCT, two NULLs also succeeded in both
modes, while a NULL together with 3 reproduced the divergence. The legacy
physical program embeds the cardinality check in the outer filter. The new
physical program checks the scalar in its own stage.

The generated `conditional_filter` case has a populated outer table. Its only
row has ID 10 and value 7. The filter uses `IF(a.v = 0, a.v = (SELECT b.v FROM
inner_rows AS b), TRUE)`. With two inner rows, legacy returned ID 10 and new
RBO raised `PRECONDITION_FAILED`. With one inner row both returned ID 10.
The result also reproduced with a nullable Boolean flag set to false. In
controls that moved the conditional into the SELECT list or used COALESCE
there, both optimizers reported a cardinality error on the two-row input.

### Q6, Q14 and Q54 on generated calendar dimensions

The original three Initial-to-Final captures verify through `10^18` rows per
other table using the full calendar exported by YDB's TPC-DS generator at
SF1000 and SF100000. Each calendar has 73,049 rows. Q54 also uses the store
export (1,002 and 1,902 rows respectively). The proofs cover every result
slot in the two-task execution model. Each file is read and hashed once per
query, without materializing any sales joins.

| Query | Filtered SF100000 calendar input | Scalar cardinality argument |
|---|---|---|
| Q6 | 29 days in February 2000 | All have month sequence 1201. DISTINCT emits one row. |
| Q14 | December 16 in 1998 and 1999 | Each lookup finds exactly one row. The first result already proves unconditionally. |
| Q54 | 31 days in March 1999 | All have month sequence 1190. Both DISTINCT expressions, month sequence plus one and plus three, are constant. |

Paired native executions on the qualifying date rows with empty sales agreed
in all three cases. Changing a single month's sequence on one qualifying row
in Q6 or Q54 reproduced the scalar error only in new RBO. For Q14, inserting
one December 16 row with a new primary key reproduced the error even with the
same week sequence. The CSV check accepted each original input and declined
all three changed inputs. [Offline replay](native_adapter/README.md#checking-calendar-lookups)

## ClickBench Q4 returns three rounded averages on four rows

On the full ClickBench column-store schema with 16 shards, the original
`SELECT AVG(UserID) FROM hits` returned `2251799813685248`,
`2251799813685248.5` and `2251799813685249` across four new-RBO executions
of the same seed. The exact mean is `2251799813685248.75`. All four runs used
the same configuration and table contents. The final aggregate consumed two
or three partial rows from four input rows. The legacy optimizer also varied
across executions. A difference between two runs therefore does not establish
that the optimizers admit different result sets. [Four input rows](runtime_ut/clickbench_q4_seed.yql)

## ClickBench width averages have a sharp binary64 boundary

Q3, Q10, Q31, Q32 and Q33 average a signed Int16 resolution width. Their
original Initial-to-Final endpoints prove through 274,877,906,945 rows per
table. At the next row, a group can contain 2³⁸ copies of −32,768 and two
copies of −32,767. The large block sums exactly to −2⁵³. Adding the two
remaining values separately or pairing them first gives rounded means of
−32,768 and −32,767.999999999993. Both arithmetic expressions reproduced
in native YDB. For Q28, the URL-length average proves through 4,194,305 rows
using the verifier’s stored-string width bound. Restricting URLs to four MiB
raises that proof to 2,147,483,649 rows. Each following row count admits an
arithmetic example with two distinct means.

The input-group checker can also certify means on much larger tables. On
100,002 native ClickBench rows, every group in Q3, Q4, Q10, Q28, Q31, Q32
and Q33 satisfied the checker.
The Q4 group contained 100,000 zero UserIDs, one 1 and one 2⁶². Both
optimizer configurations returned 46115937865516.57.

Generated SQL that averages DISTINCT Int64 values illustrates when these
premises follow directly from the query. Restricting UserID to 0, 1, 3 and
2⁵⁴ gives every subset a unique rounded sum. The entire result proves at
10¹⁸ rows per table. Replacing 3 with 2 admits two means on the four-value
group. In a paired native replay new RBO returned 4,503,599,627,370,496 and
legacy returned 4,503,599,627,370,497. Legacy later produced the smaller
value on the same input. A second query selecting 0, 1 and ±2⁵⁴ returned
0.0 and 0.25 in the first pair and 0.0 in both configurations on a repeat.
These observations establish variation across executions. Whether either
optimizer excludes an outcome admitted by the other remains open.
[Input-group checks and commands](native_adapter/README.md#checking-the-integers-reaching-avg)

### Real ClickBench fixture widths and a 16-row Q4 rounding replay

The 100,000 records in the checked-in ClickBench fixture have URLs up to
500 bytes and ResolutionWidth in 0 through 6,607. Python and the SQLite CSV
importer independently reproduced these measurements. Under those two column
bounds, 38 of the 39 captured queries verify through a trillion rows per
table. The unrestricted count at that bound is 32. Q28 verifies through
18,014,398,509,482 rows with the URL bound alone. Q3 verifies through
1,363,281,255,448 with the resolution width range alone.

On the first 16 complete records of the same fixture, two paired executions of
the original Q4 differed by 64 (eight binary64 steps). The first pair returned
54,675,732,684,487,808 in legacy and 54,675,732,684,487,744 in new RBO. The
repeat returned 54,675,732,684,487,744 and 54,675,732,684,487,680 respectively.
Both modes varied with execution order. Each scan saw 16 rows and the final
aggregate consumed five or six partial states. A third paired replay differed by 192
(24 binary64 steps). On the first eight records, two pairs agreed and a
third differed by one binary64 step. The three-row selection and first four
records agreed in both paired comparisons.
The 32-, 64- and 1,024-row prefixes also produced differences. The offline
checker found unequal arithmetic reductions of the complete 100,000-row UserID
histogram. [Native replay](runtime_ut/README.md#clickbench-q4-on-the-checked-in-fixture)

The full-fixture native replay imported all 105 columns and all 100,000
distinct primary keys. The exact sum of UserID was −75,881,158,968,561,293,884,813
in the CSV and in both YDB tables. In ten executions per optimizer, the
original Q4 returned ten distinct binary64 averages with new RBO and
eight with legacy. The observed range across these twenty runs spanned
28,032, or 219 binary64 steps. A separate profiled execution read
100,000 rows in each mode. The final new-RBO aggregate consumed five
partial rows and the legacy aggregate consumed six. Repeating the entire
import and the ten executions gave nine distinct averages in each mode.

## Three finite Decimal values change HAVING membership

Let M be the largest finite Decimal(35,0), $10^{35}-1$. The three rows
with primary keys 1, 2 and 3 contained the values 1, M and −1 respectively.
The query counted the rows subject to `HAVING SUM(v) > M`, with M supplied
as a Decimal literal. In the first paired execution new RBO returned
one row containing 3 and legacy returned no rows. A repeat on the same
input returned no rows in either configuration. The companion SELECT of
the sum produced positive infinity or M. Each SELECT can execute its own
reduction. The paired runs establish variation in query results.

The scalar expressions (M + 1) + (−1) and M + (1 + (−1)) produced positive
infinity and M, respectively, in both native optimizers. The input's sum
of absolute values is $10^{35}+1$. At an absolute sum of exactly $10^{35}$,
a finite-input reduction reaching infinity has exhausted its nonzero
values. Both captured SELECTs prove at $10^{18}$ rows under that input
bound. [Decimal input bounds](native_adapter/README.md#bounding-decimal-sums-across-joins)

## Three ClickBench rows change HAVING membership

A generated query keeps the group when `AVG(UserID * 1099511627776l + 1l) > 0.0`.
The three UserIDs were 0, −8,193 and 8,193. The converted binary64 inputs
are 1, −A and A, where A is 8,193 × 2⁴⁰. Adding the two large values first
leaves a mean of ⅓. Either other first pair loses the 1 and leaves zero.
Across the six assignments to the same three row keys, five pairs of
shuffle-enabled and shuffle-disabled executions differed in membership.
On the retained seed, the enabled run returned no rows and the disabled
run returned one row with mean `0.33333333333333331`.
Another paired execution on this seed returned no rows in either mode.
[Query](runtime_ut/clickbench_avg_threshold.yql) and [input rows](runtime_ut/clickbench_avg_threshold_seed.yql)

For symmetric integer UserIDs −m, 0 and m, 8,193 is the smallest positive
magnitude that changes membership under binary64 addition. Through 8,191
all converted inputs and partial sums fit exactly. At 8,192 the possible
means are ⅓ and ⅔. All 12 YDB runs at this magnitude kept a row. At 8,193
the IEEE payloads for the two outcomes are `0000000000000000` and
`3fd5555555555555`. On the larger magnitude 1,048,576 seed, repeated
executions with the same configuration produced both outcomes.

Removing `+ 1` makes every AVG input a multiple of 2⁴⁰. The offline
endpoint proof then covers up to 1,073,741,825 rows per base table. With
the offset present the verifier proves through two rows and returns
`UNKNOWN` at three.

## Generated null-safe left join fails during preparation

The TPC-H column-store schema has a nullable Int64 supplier key and a nullable
Int32 region key. A left join using `IS NOT DISTINCT FROM` on these columns,
with only the order key projected from lineitem, produced an Initial plan with
a residual predicate and no equality keys. Preparation stopped in
`rules/inline_join_filters.cpp` with `No key columns when inlining join filter`
in both data and generic-spilling modes. The capture contains one Initial root
and no Final root. [Query](runtime_ut/generated_null_safe_join.yql)

Three controls prepared successfully in data mode. Each one changed a single
part of the query to ordinary equality, to an inner join, or to an additional
ordinary equality key. Projecting the complete lineitem primary key got past
join-filter inlining and prepared successfully with spilling enabled.

## TPC-DS Q39 changes result membership with shuffle elimination

On the December 2 worktree at `5ef592bb4ca`, the native new-RBO query runner
executed both statements of TPC-DS Q39 with fallback disabled and spilling
enabled. The two configurations used the same SQL, schema and rows. Enabling
shuffle elimination returned one row in each result set. Disabling it returned
two empty result sets. Three fresh runs per configuration produced those counts.

The fixture has one warehouse, one item, eight dates and eight inventory rows.
April quantities are `0, 0, 3`. May quantities are `0, 0, 26, 13, 26`.
The exact May mean and sample standard deviation are both 13. A diagnostic
run that relaxed only the coefficient filter exposed the computed May ratios
of `1.0000000000000002` and `1.0`, respectively. The original strict
`> 1` comparison explains the change in membership. Both configurations
returned the same April ratio of `1.7320508075688772`.

A second seed uses two April inventory rows and three May rows. In one pair
of native executions the original Q39 returned May coefficients
`1.1456439237389602` and `1.14564392373896`. The two result sets had one
and zero rows under both configurations. A repeat on the same seed agreed
bit-for-bit, so an individual replay can yield either outcome.
[Five-row seed](runtime_ut/tpcds_q39_five_rows_seed.yql)

The offline verifier proves both result sets together through four rows per
table. Every returned pair needs a qualifying April and May group, with at
least two inventory rows in each. Paired engine controls with two rows in
each month returned one row in the first result and zero in the second.
With one April row and three May rows, both results were empty in both modes.

Five rows also suffice to change membership in the unmodified query. Two
April quantities are 0 and 3. The May quantities 125829300, 44040255 and
415236690 have exact mean and sample standard deviation 195035415. Four of
six assignments of the May quantities to the three date keys returned one
row in one configuration and no rows in the other. The second result set
was always empty. On the linked assignment, a diagnostic that changed both
`> 1` filters to `>= 1` exposed May coefficients of `1.0000000000000002`
and `1.0`. A repeat of the original query on that same assignment returned
one row in both configurations. [Five-row membership fixture](runtime_ut/tpcds_q39_five_rows_threshold_seed.yql)

With positive inventory quantities, the exact fivefold range also has a
membership boundary. April and May each contain three 101s and one 505 for
the same item and warehouse. Each month's exact mean and sample deviation
are both 202. Native reductions can produce coefficients of 1 or
1.0000000000000002. On the first paired run, new RBO returned the item
and legacy returned an empty first result. On repeat, both returned the
item. The second result was empty in all four executions. With 64 item
keys spanning different assignments to the date keys, the first two new
RBO result sizes were 9 and 8. The legacy sizes were 12 and 17. Replacing
505 with 494 gave two empty results in both configurations. [Eight-row positive fixture](runtime_ut/tpcds_q39_positive_threshold_seed.yql)

Six inventory rows also change membership in the **second** result. Item 101
has April quantities 7, 423, 91 and 7, and May quantities 1 and 10. Its
exact April mean is 132 and its exact sample deviation is 198. Binary64
aggregation can produce April coefficients of 1.4999999999999998, 1.5 or
1.5000000000000002. Only the last passes the second statement's strict
`inv1.cov > 1.5` filter. Z3 confirmed reductions producing each value.
In a native replay, shuffle elimination enabled returned one row in both
statements. Disabled and legacy each returned one row in the first
statement and zero in the second. The first statement returned exactly
1.5 in all three runs. Each statement computes its own aggregate.
[Six-row second-result fixture](runtime_ut/tpcds_q39_second_threshold_seed.yql)

With 256 item keys at this boundary, two runs per configuration retained
26 and 21 of them with shuffle elimination enabled, 35 and 37 with it
disabled, and 48 and 34 with legacy. All runs agreed on the 64 control keys.
For nullable integer quantities from 0 to 1,000 and at most five inventory
rows, all reduction orders give the same keys in both results. A key
qualifying in both months then has two or three contributors per month.
With three, at fixed integer sum
`S` the exact sample variance increases with the integer sum of squares
`Q` as `(3Q − S²) / 6`. Checking the adjacent square sums with outward
rounding and all attainable equalities (790 triples at 1 and 20 at 1.5)
fixes both comparisons. The projected coefficients can still vary at five
rows. The six-row fixture reaches the first possible membership change in
this domain.

The manual replay saves both physical plans, result sets and engine logs. It
uses the benchmark's query and column definitions. [Replay instructions](runtime_ut/README.md#tpc-ds-shuffle-elimination)

Separate five-row runtime fixtures exposed a one-ULP integral AVG difference
in TPC-DS Q7, Q13, Q17, Q22, Q26, Q27, Q35 and Q85. Five qualifying inputs
to the observed AVG were all `4503599627370497`. With shuffle elimination
enabled, each query returned `4503599627370498` in that lane. With it disabled,
each returned `4503599627370497`. For Q35 the partial aggregation received
three rows on one task and two on the other in the enabled plan, and all five
on one task in the disabled plan. ClickBench Q4 showed the same values when
changing the hits table from sixteen shards to one. These are native runtime
comparisons. The offline verifier's bit-exact proofs remain bounded by its
audited rounding conditions.

Three qualifying AVG inputs of 1, 2⁵³ and 1 already suffice for Q7, Q13,
Q17, Q22, Q26, Q27 and Q85. At least one output row of each query returned
`3002399751580330.5` with shuffle elimination enabled and
`3002399751580331.5` with it disabled. Independent IEEE binary64 SMT
evaluation of the two addition orders followed by division by three
produced the exact payloads `4325555555555555` and `4325555555555557`
in hexadecimal. ClickBench Q4 showed the same pair on sixteen and one
physical shard, respectively. A fresh Q13 run on the three-row input
also returned identical values, consistent with variation in visitation
order. The Q13 replay uses five identical quantities. [Q13 fixture](runtime_ut/tpcds_q13_seed.yql)

A three-sale Q13 input also exposed cancellation. Ticket numbers 29, 4 and 20
carried quantities 1, 2⁶⁰ and −2⁶⁰ respectively. One run returned
`0.33333333333333331` with shuffle elimination enabled and `0` with it
disabled. Across six assignments of these quantities to those tickets, two
pairs of executions disagreed. All six assignments to tickets 29, 59 and 66
agreed across configurations. Adding `HAVING Avg(ss_quantity) > 0.0` to Q13
made the difference visible in the row count. The enabled run returned one
row and the disabled run returned zero on the same input.
[Cancellation fixture](runtime_ut/tpcds_q13_cancellation_seed.yql)

On the original Q13, one million qualifying store sales contained three
nonzero quantities, −8, 5 and 2⁵³. All other quantities were zero. New
RBO returned the binary64 mean `0x1.0c6f7a0b5ed8bp+33`; legacy returned
the adjacent `0x1.0c6f7a0b5ed8cp+33`. The two attainable rounded sums
are 2⁵³−4 and 2⁵³−3. With one more qualifying zero both sums divide to
`0x1.0c6f6873c67ebp+33`. Both native executions returned that value.
All three Decimal results were NULL. There was one matching row per
dimension, so every fact row contributed exactly once. The endpoint
proof with the measured AVG group covers every aggregate schedule on this
input. [Final-mean checks](native_adapter/README.md#checking-the-integers-reaching-avg)

Two paired runs of the HAVING variant reproduced that row-count difference.
The first profile recorded two output rows from the partial aggregation with
shuffle elimination enabled and one with it disabled.
Adding `ss_quantity >= 1l AND ss_quantity <= 100l` to its
WHERE clause instead gives a bounded proof through 90,071,992,547,410 rows
per table. The same bound holds for the signed interval from −100 to 100.
At this bound every proper partial sum is exact and the last addition
rounds the same total. The native verifier also proved variants restricted to
`ss_quantity = 7` or `ss_quantity IN (-7, 0, 7)` at one million rows per
table. A lower bound alone and the disjunction `ss_quantity >= 100 OR
ss_quantity <= 1` both left the million-row run inconclusive.

Q17 also diverged using only quantities 4 and 5. Two store sales with
matching returns joined two catalog sales for the same item and customer.
Each of the three aggregates consumed four joined rows and returned an
average of 4.5 in both plans. All three sample standard deviations changed
from `0.57735026918962573` enabled to `0.57735026918962584` disabled.
The three coefficients of variation also changed. The end-to-end verifier
proved Q17 at one row per table. This fixture reaches the next bound.
[Q17 fixture](runtime_ut/tpcds_q17_seed.yql)

A generated Q17 variant applies `HAVING STDDEV_SAMPLE(ss_quantity) >
0.57735026918962573` to the same groups. The enabled plan emitted two partial
variance states, merged them into one group and filtered it out. The disabled
plan emitted one partial state and kept item `i`. All three paired executions
gave the same row-membership difference. The verifier proved this variant at
one row per table and reached its 12-second construction deadline at two.
[Generated query](runtime_ut/tpcds_q17_threshold.yql)

### Six and seven joined quantities in Q17

When each of the three quantity columns contains only 2, 3 or NULL, the
complete Q17 result proves through six joined rows per group and up to
`10^18` rows per table. The verifier checks every permitted histogram and
every binary64 row update and partial merge. The same proof follows from
base-table limits of two store sales per item, three catalog sales per item
and billing customer, and one item per business ID.

On 128 items with six joined rows each, all 100 returned rows had the same
store-sale deviation under new RBO and legacy. Each group contained five
twos and one three. With six twos and one three, new RBO returned
0.3779644730092272 in 34 groups, 0.37796447300922725 in 57, and
0.3779644730092273 in nine. Legacy returned the lower two values in 33
and 67 groups. The counts and means agreed. All three deviations fall in
the range predicted before execution. Both optimizers exhibit order
sensitivity on this seven-row histogram.
[Histogram and endpoint checks](native_adapter/README.md#checking-sample-standard-deviation-and-avg-together)

### Bounded Q17 and Q39 replays with 4,096 item groups

Limiting the number of contributors per group proves the original Q17 and
both Q39 results through `10^18` rows per table. Q17 used at most one item
per business ID, two store sales per item and one catalog sale per item and
billing customer. Q39 used at most four inventory rows per item and
warehouse. The five-row Q39 membership witness and two-catalog-sale Q17
witness above exceed these respective limits. [Verifier commands](native_adapter/README.md#bounding-rows-per-key)

For an independent engine check, 4,096 generated groups were loaded for
each query, then executed with new RBO shuffle elimination enabled and
disabled. The full outputs matched byte-for-byte. Q17 returned 100 rows.
Q39 returned 4,096 rows in its first result and 2,048 in its second from
16,384 inventory rows. Half the groups used negative inventory quantities,
permitted by the schema, to exercise Q39's second threshold.

### Three inventory rows can change HAVING membership

A generated query groups inventory by item and warehouse and selects three
date keys. For quantities 56, 851 and 574, two native executions returned
sample standard deviations of `403.54223240366474` and
`403.5422324036647`. A strict HAVING threshold at the lower value changes
membership. Six paired executions on the three-row input produced different
membership twice, once in each direction. On 256 item keys with the same
three quantities, the enabled and disabled runs returned 169 and 183 rows.
On a repeat they returned 173 and 191. Both configurations can vary with
merge order. [Three-row reproducer](runtime_ut/inventory_variance_threshold.yql)

The two-date version verifies through `10^18` rows per table using the
inventory primary key. Fixing item and warehouse allows at most two dates
to contribute. The three-date version verifies through two rows per table.
[Offline interpreter](native_adapter/README.md)

## Scalar subquery cardinality in TPC-DS Q6, Q54 and Q58

With the original queries and all other tables empty, the native new RBO
returned an empty result for a single matching date. Two matching date
rows with distinct month sequences (Q6 and Q54) or week sequences (Q58)
raised `PRECONDITION_FAILED` with “Scalar subquery returned more than one
row”. The Q58 control with one sale per channel and one item returned a
row with one matching date and raised the same error with two. These runs
establish that the scalar error can be observable even when the sales tables
are empty. The Q58 proof now compares this failure on both endpoints. The other cases retain their model-domain exclusion.

## Current-main refresh (2026-10-26): validation pending

The verifier and all 25 dedicated fix branches now descend from fetched main
`9999a3580af1e108acf736a8bf4406d6775e5f7f`. This is 173 commits beyond the
October 23 base `87e6780e40c99cd14231bed5ef1593bd2b43ef3a`, including new
scalar-inlining and aggregation changes. All 337 verifier commits and all 29
incremental fix commits were retained, with author/message preservation checked.
Rebase resolutions retain main's new scalar metadata requirement and scalar
NULL regression alongside the existing tests. Nothing has been pushed.

**There is no completed fresh correctness census on this base yet.** The
October 23 build ended with `ERROR: Cancelled` after approximately its four-hour
deadline, before the complete validation gate finished. Its recorded peak
process-tree RSS was 2.33 GiB; the log contains no OOM report. Its cache is
retained for the guarded restart: one build/link/test worker, eight-GiB DATA
limit per process, sampled 16-GiB process-tree RSS cutoff and host-memory reserve.

The 42 inventory rows describe historical repair groups, not 42 demonstrated
bugs in current main. The source audit at `87e6780` classifies 17 older rows as
12 superseded/redundant, four requiring fresh native reproduction (H6, H7, H10,
H16), and one conservative policy difference. The preferred-alias rewrite is
absent from main and has not been restored. The inventory records the audit
base separately from the latest rebase base; the new scalar changes need fresh
runtime validation. The main-plus-instrumentation baseline also needs a fresh
build and capture-enabled/disabled controls before attributing proofs to main.

Queued campaigns are seven focused compilation-corpus queries, four native
result-limit controls, and all 22 TPCH / 99 TPCDS queries. Prepared tests and
source reviews are not passed tests. In particular, the active legacy `cpp_ut`
target contains 295 methods using the older API and has not been migrated or
validated by the explicit current-native gate. The 130 current-native methods
are not a one-for-one replacement coverage claim.

New rebase receipts and logs are under
`/var/tmp/rbo-verification-main-20261026`; the preceding audit and cancelled-build
log are under `/var/tmp/rbo-verification-main-20261023`. Older `/tmp` campaign
directories referenced below were no longer present during the refresh. Their
recorded results remain historical and cannot attest the current source/binaries.

## Historical main rebase and compilation corpus (2026-10-22)

At that checkpoint, the verification branch was based on fetched main
`e8700d379b3b9c4fbaf68f36424e6bcf08314fd2`. The complete compilation-corpus
campaign processed **6,813 files / 5,733 distinct queries**. Its distinct-query
outcomes were 1,501 VERIFIED_BOUNDED, 47 UNKNOWN, 297 PREPARATION_FAILED and
3,888 UNSUPPORTED, with no counterexamples or capture-health incidents.
All 180 earlier distinct proofs remained; 1,321 additional distinct queries
proved. These are endpoint proofs at two rows per table, two tasks, a ten-second
solver budget and a separate 120-second construction deadline, not a claim of
unbounded or runtime correctness. The frozen campaign and its complete audit
are in `/tmp/rbo-compilation-followup-20261022`; the classified coverage gaps
are in `/tmp/rbo-final-corpus-classifier-20261022/final-001`.

The subsequent verifier checkpoint passes **225 native tests and 1,205 Python
runtime tests**, plus all 52 import/style test items. An initially reused style
result was rejected by the evidence collector; the test-only `--retest` run
passed with fresh receipts. The gates are archived in
`/tmp/rbo-next-validation-20261022/run-005`. Builds use one worker and one linker,
with an eight-GiB allocation limit per process and a sampled 16-GiB process-tree
RSS guard. Source files remain fixed during each build and proof campaign.

On all 47 saved UNKNOWN endpoint pairs, the new verifier produces **nine bounded
proofs and 38 UNKNOWN**, with no counterexamples. The newly proved query IDs are
582, 584, 2370, 3260, 3763, 5163, 6229, 6532 and 6533. Bounds and deadlines are
unchanged. Total guarded process time falls from 1,257.323 to 488.032 seconds;
this includes construction, solver and transport, rather than solver time alone.
All four former construction timeouts now reach the solver in 11.971–16.272
seconds overall, with approximately 0.14–0.22 GiB peak tree RSS; their verdicts
remain UNKNOWN. This is an incremental saved-snapshot campaign, not a second
complete fresh corpus run. Evidence is in
`/tmp/rbo-unknown-rerun-results-20261022/run-001`.

Fresh captures of the populated/empty constant-aggregate cases now prove in
both language versions 202501 and 202603 after exact literal `Just` export.
The six selected-index follow-ups still have range-modeling gaps; their actual
computed range trees are preserved in
`/tmp/rbo-targeted-next-capture-v4-20261022/run-001`. Five of six exhaustively
audited corpus traces prove every adjacent step. Query 4631 proves its endpoint
but retains six unsupported comparisons around CBOTree and unassigned shuffle
hashes; see `/tmp/rbo-pilot-adjacent-batch-draft-20261022/run-001`.

A separate native investigation reproduces a spurious Decimal NaN-to-NaN match
in both forced Grace and Block LEFT JOINs. The observed row is `(40,400)` where
ordinary Decimal equality requires `(40,NULL)`. Core-selection and no-fallback
checks pass. This is below the normal semantic-snapshot boundary; the affected
physical join builder is unchanged from pinned main. The focused repair and
expanded scalar/payload regressions now pass the native investigation below. The original
two failures are preserved separately in run-005's `direct-decimal-evidence`.

Full TPCH/TPCDS coverage remains open. Prelaunch review of the fresh benchmark
runner found that capture's implicit result limit can inject `Take(1001)` before
Initial, whereas the native benchmark harness clears that limit. The prepared
runner remains unlaunched pending configuration alignment and new validation.
The later LIKE and Decimal investigations are detailed below; the complete
corpus and checkpoint totals above predate those changes.

## Decimal and LIKE runtime follow-up (2026-10-23, in progress)

The shared `Re2::PatternFromLike` implementation mishandled a pending escape
when it consumed a literal backslash. With `ESCAPE '#'`, a parameter containing
`#\%` matched only a literal backslash-percent rather than all backslash-prefixed
strings. The literal SQL equivalent behaved correctly. Both language-version
regressions reproduced the wrong bag before the two-line fix; both now pass
with `%`, `_`, changed parameter bindings and escaped-wildcard controls. This is
a shared UDF defect exposed through the new-RBO parameter path, not evidence
that an RBO rewrite created it. The first dedicated Re2 component run finished
safely (8.72 GiB peak)
with four existing controls passing, six expected skips, and two new-fixture
failures: its direct UDF call supplied arguments as run configuration. After
correcting invocation and canonical registration/format, the cached component
rerun passed all six executed checks, with six expected skips and 0.54 GiB peak
memory (`/tmp/rbo-like-component-validation-20261023/run-002`). Before/after SQL
evidence is archived in
`/tmp/rbo-native-investigations-20261022/run-002` and `run-004`.

Ordinary Decimal join key preparation now gives each ordinary occurrence a
private nullable key: NaN is unmatchable, while original payloads and retained
outer rows stay intact. Direct LEFT/INNER checks reach the expected bags in
Grace, Block and Map modes. After correcting a composite-key fixture that
selected a storage lookup instead of the requested hash join, all eight
`KqpRboDecimalJoin` methods now pass. The latest fresh investigation is archived at
`/tmp/rbo-decimal-sql-investigation-20261023-005`; its overall result is **40 GOOD,
zero FAIL**, with 15.40 GiB peak process-tree memory. Its strict receipt confirms
the exact inventory, fresh terminal results and complete chunks. This is a focused native
investigation, not the pending full native/Python proof gate.

A second confirmed wrong result occurs inside the RBO representation:
`TEliminateDependentJoinDomainRule` consumes a captured scalar equality and
retains only a presence test. A present NaN then survives correlation and
incorrectly satisfies EXISTS, while NOT EXISTS loses that row. The captured
native plans contain `Exists(K)` followed by `StablePickle(K)` and the physical
semi/anti join, with the scalar equality missing. This reproduces across all
three join backends. The integrated repair retains the original equality and
conservatively declines binding changes that would alter Decimal annotations
or PostgreSQL resolved-operator operand types.

The physical equality repair also requires generated joins to distinguish
ordinary predicates from domain, partition, left-row and set identities.
Required Decimal NaN must reconnect to itself for those identities. Additional
structural and stored-value SQL regressions cover those cases, including mixed
Decimal scales and both EXISTS directions. All 21 decorrelation methods and
the required-Decimal set fixture (36 backend/data/operation subcases) also
pass in that fresh run. These generated-identity controls are regression
prevention, not additional independently confirmed historical optimizer bugs.
Decimal StablePickle proof support is a separate next-cycle audit, and the
verifier still rejects unreviewed encodings.

The pre-existing `KqpRboSetOperations::ByNameAlignmentAndNullEqualSets`
fixture was tracked but absent from `ut/rbo/ya.make`; it was never part of the
historical 225-test receipt. Registering it exposed incomplete feature
integration on this verification branch: `UNION ALL` of `SELECT v AS a` and
`SELECT v AS b` hits the field-count assertion in `ConvertTKqpOpSetOp`.
Commit `c7aec2b4175` added by-name/common-type annotation and the fixture,
but retained the positional/equal-width importer and omitted registration.
The assertion is confirmed in this workspace; no independent main binary
has reproduced it. The original run failed on its first query; its remaining
controls were not counted as executed then. The repair now aligns names,
pads missing fields, converts to the common output type before set comparison,
and preserves the complete projection. New controls cover mixed numeric
precision, Decimal identity and all three join backends. All five registered
set-operation methods and the required-Decimal compatibility method now pass.
The mixed-common-type method includes 48 SQL executions and 48 Explain controls;
the required-Decimal method covers 36 backend/data/operation subcases.
Source review also found that alias conversion still stripped literal dots
and added a dot for empty aliases, contrary to the annotation contract, and
positional renaming followed only the left set input. The integrated follow-up
preserves complete public names and collects the full left-first/right-only
projection. Per-node memoization avoids expanding shared set DAGs repeatedly.
These additional paths are source-audited issues with new annotation/import
and SQL controls; they are not independently reproduced main-binary failures.

The 38-method investigation at
`/tmp/rbo-decimal-sql-investigation-20261023-003` was deliberately interrupted
during compilation to incorporate those corrections before linking/testing.
Its actual command exit is 130 and no tests ran. The archive rejects stale
traces from the previous run; they do not provide new validation. Sources were
unchanged through interruption and cleanup. Run-004 executed all 40 selected
methods: 39 passed, and the original set fixture failed because its negative
control expected the wrong diagnostic text. The query correctly rejected the
missing column. After matching the actual `No such column` diagnostic, run-005
passed all 40 methods, including both negative controls and both new structural
methods. No production code changed between run-004 and run-005.

A separate direct minirun check confirms NUL-escape divergence in the shared
LIKE converter (`/tmp/rbo-like-nul-direct-minirun-20261023/run-001`). The SQL
decoder produces one NUL byte; literal escaped-percent/underscore controls
are true, while the converter rejects those same literal subjects and accepts
NUL-prefixed subjects instead. The normal `#` escape control passes. Both
command exits are zero, with 0.10 GiB peak memory; the typed result records
the semantic failure. This is direct UDF evidence, not yet a stored-parameter
new-RBO reproduction. The narrow raw-NUL parsing repair now passes all eight
executed Re2 component checks, with eight expected skips and 0.58 GiB peak
memory (`/tmp/rbo-like-component-validation-20261023/run-003`). Its 18 new
Boolean controls pass in both Results and LLVM modes; ordinary escapes and
the existing unmatched-trailing-escape behavior remain covered. Both new
stored-parameter SQL regressions now pass in run-005, for language versions
202501 and 202603, with complete result bags, external parameter rebinding,
new-RBO selection and no-fallback controls. Their pre-fix evidence remains the
direct UDF minirun; no stored-parameter pre-fix replay is claimed.

The backslash fix is also extracted onto the local main-based branch
`fix/re2-like-escaped-backslash` at `d0d92850221e3177227556548aea2e09969a2e7b`.
The NUL fix follows it on `fix/re2-like-nul-escape` at
`52c2c4b61ff3523a60baf360098f67ae82769b8f`.

The set annotation/import integration and alias/projection repair are on
`fix/rbo-set-by-name-common-types` at `fd99020446e592c46428f127602bc7fa5078d2a9`,
directly based on pinned main. The two Decimal branches form an explicit chain
from that set commit: `fix/rbo-decimal-correlation-equality` at
`f196f7818c6bd2e94226b09ca64eff27cea1d47c`, followed by
`fix/rbo-decimal-join-equality` at `bfa9433fe71322a0bb353c4ea483d6292ba612c0`.
The final Decimal commit needs both predecessors so generated NaN identities
remain valid when ordinary Decimal equality stops matching NaN. Extraction
preserves main's existing scalar-COUNT restoration and excludes the unrelated
general empty-scalar fix. Source/dependency reviews and exact patch checks pass.
Evidence for these branches comes from the combined workspace; the extracted
branches have not been built independently or pushed. Receipts are in
`/tmp/rbo-reviewed-branch-helper-v2-20261023` and
`/tmp/rbo-decimal-dependent-branch-helper-20261023`.

The computed Decimal index-prefix complete-bag SQL control passes in the same
40/40 run. All six focused Python admission/ground-evaluation tests also pass
(`/tmp/rbo-decimal-index-python-focused-20261023.json`). That focused run
executes neither an SMT solver nor the native exporter. The proof extension
still awaits its fresh complete exporter/Python gates and targeted recapture.
Full TPCH/TPCDS coverage remains open. No newly prepared patch or unexecuted
fixture is included in the historical proof counts above.

The first complete validation attempt is archived at
`/tmp/rbo-next-cycle-validation-final-preparer-v2-20261023/run-001`.
The capture/verifier build passed, but its preliminary 50-method native gate
stopped with 47 GOOD and three FAIL; the full 268-native/1,211-Python gates did
not run. All 40 SQL regressions and seven capture tests passed. The three new
computed-index exporter fixtures constructed Parameter descriptors with
`ExpandType`, which returns cached, unannotated type nodes. The existing
parameter exporter correctly rejected them. The fixture now creates private,
Type-annotated Decimal descriptors, including the optional negative control,
so deliberate RangeFor descriptor corruption cannot also mutate a parameter.
Production annotation checks and all proof/mutation assertions are unchanged.
Validation of that fixture-only correction is pending; this is not a newly
confirmed optimizer defect. The separate final-source LIKE bootstrap passed
all four language-version controls, with a 15.24-GiB rebuild peak and 1.02-GiB
test-run peak (`/tmp/rbo-final-like-bootstrap-20261023-001`).

## Native representation audit (2026-10-20, in progress)

The current audit is pinned to fetched main
`28f390e18e92099a29444d74faf294cd3a2f4c00`. The baseline census below covers
all 290 selected queries at two rows per table, two tasks and a 10-second solver
budget, with a separate 120-second construction deadline. Sources stayed fixed
through all eleven batches, and each batch's snapshots, formulas, verdicts,
process diagnostics and source hashes were archived before the next batch.
Full TPCH/TPCDS coverage remains an open goal.

| Suite | Queries | Prepared | Verified bounded | Unknown | Unsupported | Preparation failed | Counterexample |
|---|---:|---:|---:|---:|---:|---:|---:|
| TPCH | 22 | 22 | 12 | 8 | 2 | 0 | 0 |
| TPCDS | 99 | 92 | 20 | 50 | 20 | 7 | 2 |
| CLICKBENCH | 43 | 39 | 29 | 1 | 9 | 4 | 0 |
| JOB | 113 | 113 | 52 | 41 | 20 | 0 | 0 |
| SSB | 13 | 13 | 6 | 7 | 0 | 0 | 0 |

The R4 TPCH census verifies **14 of 22 queries**, with eight UNKNOWN,
no unsupported queries and no counterexamples. q12 and q19 are the two newly
proved queries; all twelve baseline proofs remain. Bounds and deadlines are
unchanged. These results are from one complete run of the current R4 sources.

The targeted R3b TPCDS run verifies q16, q37, q82, q94 and q95. Ten other
selected queries reach UNKNOWN; q84 still fails the checked-Concat final-stage
lineage audit. q40 initially produced a counterexample because its initial
snapshot treated narrow Decimal zero wrappers as opaque while the final
snapshot represented them exactly. R4 admits only the audited Int32-zero cast
inside those wrappers; q40 now returns UNKNOWN at ten seconds, not a proof.
The earlier R2 exact-Boolean repair likewise moved q10 and q45 from
counterexample to UNKNOWN. No new optimizer defect is attributed to these
modeling mismatches.

Cumulative available TPCDS results are 25 verified, 66 UNKNOWN and eight
unsupported queries across the baseline and targeted reruns. This is not a
fresh 99-query run on one revision. Seven queries use generic mode with
spilling enabled; their data-mode preparation failures remain. In the full
bundle-aware spilling experiment all seven prepare, six are unsupported and
q44 returns UNKNOWN. q14 and q39 each have two result roots, both of which
must verify. The remaining exporter gaps include shared Replicate outputs,
Rank column copies, the native q51 ordered-ROWS path and the q84 checked-Concat
path. The default proof floor stays in data mode.

The localizer reports `LOCALIZATION_INCONSISTENT` if a failed endpoint or
coarse interval contradicts a complete chain of adjacent bounded proofs.
Its 28 tests plus two style/import checks pass. This is a reporting repair,
not a newly confirmed optimizer defect.

R5 admits Boolean combinations of reviewed pushed LIKE leaves and private
physical inputs of scan predicates. The latter keeps pruned columns out of
the scan output and downstream scope. The native and Python tests verify
NULL and payload-free cases against changed-predicate counterexamples and
reject leaked or colliding private bindings. All four focused SQL integration
tests pass. The initial SQL fixture incorrectly assumed a filter column was
always pruned; the corrected assertion checks its unique public/private binding
and keeps the actual pruned-key regression in the native suite.

The fresh 16-query JOB rerun moves q73 and q74 from unsupported to UNKNOWN.
The other fourteen queries now pass the private-key binding audit but encounter
unsupported read-range shapes. This produces no additional JOB proofs.

The 45 synthetic endpoint cases yield 27 bounded proofs, three final-snapshot
admission gaps and fifteen capture failures. The latter comprise three invalid
SQL fixtures, three shared-producer preparation failures, and nine initial
exporter gaps. Three shared-producer controls, including the reused LIMIT,
verify in generic mode with spilling; the data-mode preparation failure remains.
Four ClickBench alias adaptations produce no proofs. These adaptations and
synthetic cases are separate from the 290-query benchmark census.

Exhaustive adjacent audits prove all 12 transformations of `projection_aliases`
and all 13 of `left_join_unused_unique_rhs`. Six other synthetic endpoints
prove equivalent but their intermediate audits remain incomplete; two cases
fail SQL parsing. TPCH q1, q6 and q7 also retain intermediate gaps, even though
q6 proves end to end. The remaining intermediate gaps include pushed scan
predicates before stage assignment, DependentJoin and CBOTree operators,
physical join properties before stage assignment, and unassigned hash
functions. No counterexample or inconsistent proof chain was reported in
these runs. Exact case inventories and source-bound artifacts are retained in
`/tmp/rbo-broad-audit-20261020/representation-r5c-{endpoint,adjacent}-inventory.json`.

R6 addresses the logical pushed-predicate gap and the exact COUNT(*) Void
carrier rejected by the GroupingSets input-nullability audit. The final R6c
gate passes 87 native tests, 975 Python/style/import checks (941 Python tests),
31 localizer checks (29 tests), and four SQL integration tests. Its serial
build peaks at 15.11 GiB. Fresh exhaustive audits verify all 13 transformations
of `copy_chain_filter` and all 15 of TPCH q6. The two grouping-set COUNT cases
`duplicate_grouping_sets` and `grouping_sets_two_keys` also verify. Three
other cases still need zero-column UnionAll support. Capture failures retain
a bounded stderr tail and the complete stderr artifact.

The corrected `sort_copy_keys` SQL fixture reveals a real new-RBO preparation
failure: `SELECT Id, K AS a, K AS b ... ORDER BY a ASC, b DESC, Id LIMIT 2`
emits three WideTopSort key entries for a two-column wide input after aliases
collapse. The type checker rejects the stage. The physical-sort repair
keeps the first occurrence of each wide-column index; later occurrences cannot
break a tie on the same value. Runtime tests cover nullable values, both first
directions, row/column storage, full sort, LIMIT and OFFSET. All four focused
runtime tests pass. A fresh exhaustive audit of the originally failing SQL
verifies its endpoint and all 15 captured transformations, with no gaps or
findings (two rows, two tasks, ten-second solver limit). The separate branch
`fix/rbo-sort-duplicate-keys` at `df85918c7013` has pinned main as its direct
parent and contains only the physical-sort repair and runtime regressions.
Validation was performed in the combined workspace. The guarded serial build
peaked at 15.14 GiB; runtime tests peaked at 1.17 GiB. The branch is unpushed.

The zero-column UnionAll change admits empty value outputs while retaining
input-count, arity, graph and private-carrier checks. Such a union still carries
one occurrence for each input row, so a later COUNT must preserve the complete
bag multiplicity. All 946 isolated Python tests and both changed-file style
checks pass, including nested/flat, ordered/unordered and logical/staged unions
with two, three and four inputs. Replacing a branch still produces a
counterexample. The integrated gate passes all 88 native tests and 980
Python/style/import checks. The serial build peaks at 15.07 GiB, native tests
at 0.87 GiB and Python checks at 0.86 GiB. Fresh endpoints now verify for
`unused_grouping_count`, `grouping_sets_unused_keys` and
`duplicate_empty_sets_cross`. Their exhaustive adjacent audits remain incomplete
with four, ten and six admission gaps, respectively, and no counterexamples.
Remaining gaps include empty-output GroupingSets and Replicate snapshots.

R8 groups exact mismatch obligations in fours when there is one logical
outcome and at least sixteen physical outcomes, unless the existing keyed
portfolio applies. All obligations remain, including language nonemptiness
and the last incomplete group. A broader heuristic regressed TPCH q10 and
q11 and was rejected. The narrowed saved-plan experiment verifies q10, q11,
q15 and q18 within the unchanged ten-second budget; q15 takes 8.872 seconds
of solving. This is experimental saved-plan evidence, not a fresh census.
The canonical formulas are unchanged. All 953 isolated Python tests and the
three changed-file style checks pass. The integrated R8 gate passes all
88 native tests and 987 Python/style/import checks; peak memory is 0.85 and
0.87 GiB, respectively. Its incremental serial build peaks at 0.74 GiB.

The fresh R8 TPCH census verifies **15 of 22 queries**, with seven UNKNOWN,
no unsupported queries and no counterexamples. All 22 prepare. q15 is the
only status change from R4, so every previous proof is retained at the same
two-row/two-task bounds and ten-second solver budget. The complete run peaks
at 2.14 GiB. Its 178 artifacts and source binding are archived in
`/tmp/rbo-broad-audit-20261020/tpch-r8-fresh-20261020`; native/Python gates
are in the adjacent `speed-r8-gates-20261020` directory.

The solver subprocess deadline now stops at the actual global deadline,
including time spent rendering and extracting a model. The previous extra
five seconds could not yield an accepted late proof. On saved TPCH q2 this
reduces solve time from 15.064 to 10.032 seconds and total time from 46.946 to
41.569 seconds; q2 remains UNKNOWN. q3, q6 and q14 remain verified.

### Production findings

Each fix has its own branch with the pinned main as its direct parent. These
commits have not been pushed. The six metadata/template/reporting fixes pass
their focused tests on the combined SMT branch. The new-RBO scalar-domain fix also passes its runtime and focused production
regressions. The corrected legacy repair now also passes its runtime regression,
and the AVG proof-speed change passes the fresh SQL proof at the original limit.

| Finding | Evidence and consequence | Main-based fix branch |
|---|---|---|
| Outer joins retain uniqueness on NULL-extended keys | Native metadata regression plus an actual `TEliminateLeftJoinRule` transformation yields a bounded counterexample. With two table rows whose `g` is NULL, a full join of an empty input creates two NULL keys; eliminating a later null-equal left join changes four rows into two. The ordinary-equality control proves equivalent. This is a correctness defect in the new representation; an SQL/runtime producer path has not yet been demonstrated. | `fix/rbo-outer-join-unique-keys` (`8abc97cd8925`) |
| Lookup advertises part of a composite primary key as unique | Native regression fails when only one of two key columns is projected. The fix requires the complete key. Current evidence establishes invalid metadata, not a concrete SQL wrong result. | `fix/rbo-table-lookup-complete-key` (`caa8350a7d46`) |
| Full/exclusion joins retain one-sided shuffle metadata | Native regression confirms a distribution claim that unmatched rows need not preserve. Consumers can incorrectly omit an aggregation shuffle. A fresh SQL capture verifies with shuffle elimination disabled and produces an SMT counterexample when enabled: an empty left input and two distinct right-side keys need the omitted hash shuffle. Runtime replay confirms the wrong result: enabling shuffle elimination produced 20 separate NULL groups instead of one group with count 32. After the fix, both modes return `[[#;32u]]` and both SQL snapshot pairs verify at two rows/two tasks. | `fix/rbo-full-join-shuffle-metadata` (`779a2609e1d5`) |
| Grouping loses uniqueness when the input key is unknown | Native regression confirms that an empty input-key set suppresses the valid grouping-key guarantee. This loses optimization opportunities. | `fix/rbo-aggregate-key-uniqueness` (`ebdef4e6fcb2`) |
| A resultless aggregate used as a GroupingSets template is bypassed | Native before/after regression passes with the template-specific fix. Repeated empty grouping sets must retain their multiplicity. The fresh seeded SQL runtime regression passes for both empty and populated input. | `fix/rbo-grouping-sets-template` (`a2eb69efde5b`) |
| Filter fusion mutates the plan but reports no transformation | A native invocation changes the tree but records zero transformation events. Returning a fresh Filter restores the rule framework's invalidation, restart and capture path. The pre-fix native assertion fails as expected. Post-fix native and production tests pass, including transformation capture and parent-property recomputation. No SQL wrong result is attributed to this reporting defect. | `fix/rbo-filter-fusion-reporting` (`171c826f9ca6`) |
| Decorrelation loses the row of an empty scalar aggregate | Fresh SQL execution with new RBO enabled returns NULL for correlated `COALESCE(SUM(...), 0)` on an empty inner table, where zero is required. A fresh exact-lowered snapshot pair also yields a counterexample for an unmatched outer key. Domain-row restoration previously ran only for COUNT. The separate fix restores the row for all keyless aggregates while retaining COUNT's zero repair; After the fix, all six SUM/MIN/MAX empty/populated runtime cases pass, including all-NULL and unmatched groups. The SUM bounded proof and three focused production tests pass. COUNT and MiniQ41 proofs remain green. | `fix/rbo-empty-scalar-aggregate-domain` (`e7cffe6b9046`) |
| Legacy SQL grouping also restores the correlated scalar domain only for COUNT | With the new-RBO fix applied, the new-mode runtime cases pass but old-mode SUM still returns NULL on empty input. The legacy `BuildGroup` has the analogous COUNT-only condition. Its separate fix extends restoration to reviewed NULL-default aggregates while retaining existing COUNT behavior and leaving arbitrary factory defaults unchanged. The first candidate still failed: it read the YqlAggFactory wrapper instead of its function-name atom. The corrected candidate decodes that exact factory and adds COUNT controls. Its fresh runtime regression now passes all ten SUM/MIN/MAX/COUNT empty/populated cases in the combined workspace; an isolated build of that fix branch has not been run. | `fix/yql-empty-scalar-aggregate-domain` (`4b301d99eb09`) |

The runtime comparison uses explicit optimizer flags, disables fallback, and
forces YqlSelect translation in both modes. Both optimizer implementations have
an affected path; this is not a defect unique to enabling new RBO.

### Verifier coverage and validation

Native checks now cover logical GroupingSets independently of the expansion
rule, fixed-width COUNT(DISTINCT), exact required-member `Just` wrappers,
null-equal join keys, typed StablePickle keys including String/Utf8, all eight
integer AVG source types with both nullabilities, and native ANSI Rank. The
integer AVG count-at-most-two contract and abstract-result mismatch handling
remain enforced. Runtime text-packer checks include NULL versus empty strings,
embedded zero bytes, UTF-8, arbitrary String bytes and length-header boundaries.

The source-bound R4 gate passes all **83 native tests** and both focused Date
SQL integration tests. R3b passes all **968 Python/style/import checks**
(934 Python tests), **30 localizer checks**, four focused integration tests and
three benchmark configuration/bundle tests. The two earlier R2 native fixture
errors are resolved. A new Date fixture initially omitted descriptor Type
annotations; after restoring the annotations supplied by real compilation,
its complete positive/mutation matrix passes. R4 also tests Decimal zero
wrappers at precisions 7, 15 and 35 against changed-value mutations.
The R4 serial build peaked at 15.12 GiB under the 16 GiB process-tree guard;
native tests peaked at 0.91 GiB, focused SQL at 1.16 GiB and TPCH at 2.20 GiB.
R2 separately passed eight integration and four production tests, including
the corrected legacy scalar-domain runtime regression.

The R5 gate passes **85 native tests**, **975 Python/style/import checks**
(941 Python tests), and **30 localizer checks**. The corrected R5c SQL gate
passes all four focused integration tests. Its serial build peaked at
15.10 GiB; SQL tests peaked at 1.15 GiB. Builds remain restricted to one
compiler/linker with the existing 16 GiB aggregate RSS guard.

R5 also caches rendered quantifier scopes for large formulas only, with a
128 MiB/4096-entry bound and a 65,536-node activation threshold. On the saved
TPCH q2 pair, construction plus solving drops from 65.100 to 58.266 seconds,
while its verdict remains UNKNOWN at the ten-second solver limit. The q3
control keeps byte-identical SMT and verifies, with no cache entries. This
is a measured construction improvement on one large input, not an additional
proof or a corpus-wide speed claim.

An isolated exact-portfolio ordering experiment keeps the same ten-second
deadline and canonical formulas on saved TPCH q2, q5 and q15 inputs. Checking
individual obligations first changes q2's total time from 47.506 to 42.913 s
in that paired run, but both modes remain UNKNOWN. q5 and q15 also remain
UNKNOWN with no total-time improvement. q15 discharges more obligations before
the deadline but does not finish the proof. The ordering experiment is not
applied; its artifacts are in `branch-order-experiment` under the audit directory.

The new-RBO and corrected legacy scalar-domain fixes pass the empty/populated
runtime cases. COUNT, MiniQ41 and SUM bounded proofs pass. Correlated AVG now
also passes the fresh SQL proof at the original 10-second limit on CPUs 12 and
13. Its bounded-count encoding retains the saved-pair measurement of 5.06
seconds versus a previous UNKNOWN at 10 seconds, with the formula growing from
59,151 to 83,471 bytes. This is a focused query result, not a corpus-wide speed
claim. R2 artifacts, source receipts and test traces are retained locally under
`/tmp/rbo-broad-audit-20261020/coverage-gates-r2-20261020`.

The recursive gate is still incomplete: legacy `cpp_ut` fixtures have not been
migrated to the current RBO API. Native and Python results do not replace that
gate. The full fresh benchmark census is recorded above.

### Construction performance

A new bounded per-Script cache retains independently rendered quantifier bodies
and their source-name sets, under 128 MiB and 4,096 entries. It activates only
at 65,536 source DAG nodes; smaller scripts retain their original formula bytes.
On identical saved TPCH q2 inputs, total time changes from 65.10 to 58.27 s,
with the repeated solver-query/render phase changing from 23.49 to 15.06 s.
q2 remains UNKNOWN; the measured improvement is not additional proof coverage.
The final threshold preserves q3's exact original formula and its proof
(2.05 versus 2.03 s in the saved comparison). The ungated cache had slowed q3,
so it was not adopted as-is. All 938 isolated tests passed before gating;
the five cache/binding tests and all 69 existing SMT tests pass after gating.
Full tests of the combined next source state remain pending. The separate
structurally-equal-body cache was left unapplied because its four measured
cases showed no consistent end-to-end gain.


Two additional performance candidates were measured and left unapplied. On the
fresh TPCH q2 pair, keeping two rendered bodies under the same 128 MiB cap
preserved all formula bytes but took 85.73 seconds versus 83.54 seconds for the
baseline. Raising structural sharing's scope bound from 16,384 to 262,144 nodes
reduced formula bytes by about 1.1% but took 87.65 seconds. Neither improved
proof coverage. Repeated rendering of distinct obligations still consumes the
solver deadline before Z3 can attempt the semantic proof.


Retaining wide shared Boolean guards reduces repeated leaf copying. On dated,
identical Q31 snapshots, construction plus rendering CPU time drops from
42.95 to 35.11 seconds, formula bytes from 133,415,567 to 90,665,078, and peak
RSS by 16.1%. Q64 construction plus rendering CPU time drops by 5.9%.
These are construction/rendering measurements, not solver proof speedups.
All 69 focused SMT tests, including wide-guard solver equivalence checks, pass.
The earlier absent-row comparison change reduces the 23-slot checked-LIMIT
construction case from 37.45 to 0.181 seconds, with a solver equivalence check.

The later bag-count and equality-reuse changes retain 21 independent symbolic
bag-equivalence checks. On a saved wide-bag case, CPU drops from 6.52 to 0.97 s
and formula bytes from 5.92 MB to 1.21 MB. Saved TPCH q3/q6/q14 pairs verify both
before and after; solver CPU changes from 4.534/0.517/12.550 s to
2.460/0.324/7.064 s. These small saved-input measurements are not a fresh corpus
performance claim. Q64 did not improve in the controlled construction comparison.

Receipts and exact artifacts are retained under `/tmp/rbo-broad-audit-20261020/`.
`post-metadata-scalar-boundaries` contains all four latest suites (2,084 files),
source/binary hashes and the full working-tree patch. The pre-fix full-join runtime
and earlier SQL/model failures are in `corridor-and-sql-integration`.
`small-proof-performance` holds the saved-query measurements.

Large builds now use **one CPU and one build worker**, one linker, and the opt-in
low-memory links. Tests use two CPUs and one test worker. The guard keeps the
hard per-process allocation cap at 8 GiB and samples a 16 GiB process-tree RSS
cutoff; it is not a kernel cgroup limit. The latest complete build peaked at
15.14 GiB, native tests at 0.86 GiB, SQL tests at 1.94 GiB, and production tests
at 1.15 GiB. Two earlier overlapping-link attempts stopped at the guard; worker
count was reduced without raising the limit. Sources remain frozen during builds.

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

## Main-source fixes and verifier validation

Five production fixes are isolated on branches whose direct parent is fetched
main `6ceb698dd99a525fc885121dfdbcad9deca11974`. Each is also applied on the SMT
branch. These defects were confirmed by focused native regressions and source
audits, separately from the bounded corpus proofs.

| Branch / commit | Defect and validation on the standalone branch |
|---|---|
| `fix/required-key-presence-ranges` / `bd7f15e85e1` | `RangeFor(Exists/NotExists)` sent required keys through the optional/Pg-only range builder. Required `Exists` now covers every value, including NaN; `NotExists` is empty. Both `TOptimizeYqlExpr::RangeForExists*` tests passed, including unchanged optional/Pg behavior. |
| `fix/string-capacity-overflow` / `5c953edbb8e` | Four string growth paths computed spare capacity with wrapping 32-bit addition. Capacity now saturates at `UINT32_MAX`; compile-time boundary checks cover the first overflowing size and the maximum. `TMiniKQLStringUtils::MakeStringWithPad` and `SubstringWithLargeOffset` passed. Multi-gigabyte allocation tests were excluded. |
| `fix/string-padding-overflow` / `6fc6fde79ee` | `MakeStringNotFilled(size, pad)` could wrap its allocation size. The regression uses `size=1, pad=UINT32_MAX`, which takes the embedded-string path on the old code without a large allocation. Both `TMiniKQLStringUtils::MakeStringWithPad*` tests passed. |
| `fix/unordered-window-rank` / `997021ffc1e` | Native `RANK` and `DENSE_RANK` without ORDER BY passed a null condition to `If`. They now keep rank 1 for all peers. Both unordered regressions failed on main while the ordered/row-number control passed; all three tests passed after the fix. Global and partitioned SQL comparisons passed on the combined SMT branch for row and column storage. |
| `fix/window-sort-duplicate-keys` / `0b92e118b26` | A column shared by PARTITION BY and ORDER BY was emitted twice into WideSort, which rejects duplicate keys. Keeping the first occurrence preserves lexicographic order. Both native regressions failed on main and passed after the fix, covering rank/dense-rank/row-number, both directions, and a trailing distinct key. SQL comparisons passed on the combined SMT branch for row and column storage. |

The current guarded runs use two CPUs and build workers, one linker, and one
test worker. The guard enforces an 8 GiB allocation limit per process, a 64 GiB
virtual-address limit, and a sampled 16 GiB aggregate RSS cutoff; it is not a
kernel cgroup memory limit. Server test executables use the documented opt-in
`RBO_LOW_MEMORY_LINK` setting. Earlier focused tests used at most four CPUs and
workers under the same memory limits. Range/capacity/padding regressions peaked
at 4.27/2.60/2.68 GiB; the isolated window regressions at 9.30/9.28 GiB.

Both `KqpRboYql::WindowFunctions` storage variants passed SQL execution on the
combined branch, including the two new window regressions. That run passed 910
checks and peaked at 15.50 GiB. Its local evidence is
`/tmp/rbo-main-audit-20261019/window-sql-and-python-ca5768ddb64`.

The latest verifier validation passed **884 Python tests and 32 native tests**,
plus lint/import checks and the static-IN real-host integration test. Two real-host
correlated COUNT tests still fail closed at unsupported `StablePickle`, after
progressing beyond the earlier empty-aggregate-traits rejection. Their expected
verdicts were not weakened. The historical COUNT test's counterexample expectation
still needs reevaluation once the current null-safe join representation is modeled;
main already contains `RestoreEmptyGroupCounts`. The old `cpp_ut` target also
remains unmigrated (281 exporter and 14 limit-rule fixtures); the full recursive
C++ gate is not green. Latest evidence and test traces are in
`/tmp/rbo-main-audit-20261019/key-only-validation`, with peak RSS 15.36 GiB.

The rebased trusted path now admits variadic UnionAll, audited String/Utf8 static
membership, and grouping-only aggregates with nonempty keys. Validation checks
NULL groups, distributed partial/final deduplication, repeated union inputs,
String/Utf8 byte semantics, and deliberately changed branches, literals and grouping
keys that must produce counterexamples. Keyless/traitless aggregates and unbound
DistinctAll aliases remain rejected.

Other restored native coverage includes initial type annotation after FromExpr,
repeated result positions, stored-String copies, whole-partition Decimal SUM/AVG,
shared logical reads, correlated capture bindings, passive Replicate ports and
exact scalar cardinality guards. Replicate tests retain a shared LIMIT choice,
reject incorrect ports, and detect changed join/hash keys. Reachable scalar-guard
failure returns UNKNOWN through a mandatory totality check.

Native Sort/Merge export was repaired to record physical NULL placement (first
in ASC, last in DESC). Its two tests failed before the repair and passed afterward,
compare with the production optional-value comparator, and detect reversed NULL
placement. This is a verifier encoding repair, not a newly attributed SQL bug.
Evidence is in `/tmp/rbo-native-null-order-before.log` and
`/tmp/rbo-native-null-order-after.log`.

A single paired TPCDS q31 profile measured rendering at **26.25 s before / 24.60 s
after**, and model construction plus rendering at **42.35 s / 41.05 s**. The
133,415,564-byte SMT formula is byte-identical, SHA-256
`b70019449669c6a308e9fc1ac955ec5246478622bc9faccb173525b631612671`.
This is about 6% rendering and 3% combined improvement on that saved input, not
a general solver-speed claim. Receipts and package/input hashes are in
`/tmp/rbo-main-audit-20261019/renderer-comparison-17b00fd9359`.
Large newly admitted constructions still need performance work; the deadline
bounds their cost and returns UNKNOWN without claiming a proof.

## Historical runtime check (2026-09-05)

On **2026-09-05**, the manual paired diagnostics at source `b000dfaba5f` observed:

- **Open: Decimal SUM partition dependence.** Identical `Decimal(35,0)` rows
  `(M, -M, M)`, where `M = 10^35 - 1`, produced `M` with one partition and
  `inf` with two, under both new RBO and legacy optimization. The
  [partition-invariance diagnostic](runtime_ut/decimal_sum_runtime_ut.cpp),
  `DecimalSumRuntimeDiagnostic::PartitionInvariantAcrossOptimizerModes`, first
  validated physical partition counts, exact input rows, and hash routing;
  it then failed with `CONFIRMED_MISMATCH`, not `HARNESS_ASSUMPTION_FAILED`.
  This is a shared aggregation/runtime issue, not an RBO-only finding.
- **Fixed: shared-IU String IN result loss.** The paired
  [String-IN diagnostic](runtime_ut/string_in_runtime_ut.cpp),
  `StringInRuntimeDiagnostic::SharedIUSemiJoinPreservesFactJoinPredicate`, passed:
  both optimizers returned `("same", 10)` with CBO disabled.

The raw run log is local `/tmp/rbo-auditability-known-bugs-runtime.log`, not a
checked-in evidence bundle. These are dated observations; rerun the focused
diagnostic before claiming that a later revision still reproduces a failure.
See [runtime assumptions and setup](runtime_ut/README.md).

The passing `DecimalSumAccumulatorOverflowRequiresHeadroom` test in
[the C++ scalar-contract tests](cpp_ut/semantic_snapshot_exporter_ut.cpp) also
demonstrates the underlying nonassociative Decimal addition. It is not a
substitute for the distributed runtime check. The verifier rejects this unsafe
overflow domain; its bounded proofs do not certify this witness.

## Fixed production optimizer defects

The eleven historically runtime-confirmed defects are grouped by root
cause below. The table distinguishes the fixtures in this checkout from
historical test names. It does not claim that every test ran in the latest
verifier check. The production `KqpRboYql` tests now live in separate
[subquery](../../../ut/rbo/subqueries/kqp_rbo_yql_subqueries_ut.cpp) and
[join](../../../ut/rbo/joins/kqp_rbo_yql_joins_ut.cpp) suites.
The correlated-rule and stage-assignment fixtures named below predate
the native API migration. The current [exporter tests](cpp_ut)
use numeric column IDs and the [native fixtures](native_cpp_ut) cover
the corresponding Window operators.

| Historical cases | Focused regression or historical detector |
|---|---|
| 1: unrelated `NOT flag` leaked negation into a later positive `EXISTS` (`95a2afad1d3`). | `KqpRboYql::ExpressionSubquery`, the `NOT bar.flag AND EXISTS` case, checks the expected row. |
| 2–6: scalar multirow cardinality; lost subplan binding discovery; unlowered scalar projection; invalid empty optional branch; eager local cardinality error with an empty consumer (`e1e3419012c`, `52a1d7c4084`, `9e50d234264`). | `KqpRboYql::ExpressionSubquery` checks aggregate/singleton/computed projections, typed NULL, same-IU bindings, multirow errors, and empty-consumer success. [ScalarSubplanEvaluationTest](ut/test_subplans.py) separately checks model cardinality and demand. |
| 7: CBO/input order suppressed an inherited nested-scalar error when the top-level consumer was empty (`cab0dd1e89c`; model repairs `125962c87df`, `1aaf281c07a`). | `KqpRboYql::ExpressionSubquery`, `nestedMultirowScalarWithEmptyConsumer`; [limit rules](cpp_ut/limit_pushdown_rules_ut.cpp) `KeepsMarkedJoinOutsideCboWhileOptimizingBothSides` / `DoesNotConvertMarkedCrossJoinThroughFilterPushdown`; model `test_inherited_scalar_error_is_observed_without_a_consumer_input_row`. |
| 8: correlation pull-up changed empty keyless `COUNT(*)` from zero to NULL. | `KqpRboYql::Decorrelation` checks a filter comparing a correlated count to zero. [Integration](integration_ut/optimizer_snapshot_pair_ut.cpp) `RealHostVerifiesCorrelatedScalarCountOnEmptyInput` expects a bounded proof at two rows. `InlineDirectCountAddsExactOptionalZeroRepair` and `RealHostFindsCorrelatedScalarCountEmptyInputBug` are historical names. |
| 9: shared-IU equality was consumed as an invalid semi-join key, losing q56/q60 rows (`98176b0b48c`, `4f73b38aaaf`). | Paired String-IN diagnostic above; `KqpRboYql::SharedIUStringInPreservesFactJoinPredicate`; [limit rules](cpp_ut/limit_pushdown_rules_ut.cpp) `PushesSharedIUPredicateToLeftOfLeftSemiJoin`. The two workload candidates shared this one root cause. |
| 10–11: computed Map/`UNWRAP` crossed TopSort, Filter, or Join and evaluated discarded rows (`c2c66fb1d7b`, `564010e2e4e`). | [Runtime integration](integration_ut/optimizer_snapshot_pair_ut.cpp) `RealRuntimeStringUnwrapOrderLimitDemand` and [limit rules](cpp_ut/limit_pushdown_rules_ut.cpp) `DelaysPureProjectionUntilAfterTopSort` cover ordered selection. The old filter and join tests `PushAppendKeepsComputedExpressionAboveFilter`, `PushAppendKeepsComputedExpressionAboveJoin` and `RealRuntimeStringUnwrapJoinDemand` are absent in this checkout. |

## Bounded routing findings and robustness repairs

These are separate from the eleven runtime-confirmed defects. Their archived
full-query `UNKNOWN` results are neither proofs nor evidence of current bugs.

| Finding and scope | Existing focused checks |
|---|---|
| q12: hashing the full Aggregate key split a window partition. Routing repaired in `70ab3d3631c`; historical post-fix full query was `UNKNOWN`. Physical compilation rejected `YqlAggWin`, so no runtime confirmation. | [Window SUM](ut/test_window_sum.py) `test_hashing_all_aggregate_keys_can_split_a_window_partition` detects the bad routing; `test_hashing_the_window_partition_preserves_the_logical_result` checks the repair. Historical stage fixture `AggregateThenWindowHasTwoShuffleBoundaries` checked production topology. |
| q49: global ranks became task-local under `HashV2(item)`. Repair `27e3f260017` preserves dependencies and gathers serially. The historical extracted fixed-database slice distinguished serial from hash; full query/mutation remained `UNKNOWN`, and `YqlWin` prevented runtime replay. | [Window RANK](ut/test_window_rank.py) `test_global_rank_serial_gather_proves_and_hash_split_is_wrong`; Historical stage fixtures `ExactGlobalRankGathersSerially` / `GlobalRankDependenciesPreventRatioAndTraitPruning`. These deliberately bad-plan detectors do not assert that current production still chooses bad routing. |
| Robustness: source window metadata names became inconsistent during normalization (`97a03c64ab9`), causing type-annotation failure. | [Integration](integration_ut/optimizer_snapshot_pair_ut.cpp) `RealHostCapturesExactTpcdsGlobalRanks` checks both supported semantic boundaries despite later physical rejection. This is a shared capture guard, not a dedicated replay of the original annotation failure. |
| Robustness: an untracked window entered a repeated preferred-alias rewrite (`68eb64102c7`). | Historical stage fixture `UntrackedRawRankBlocksPreferredAliasRewrite` checked rejection without replacing the expression. This guarded preparation/termination, not wrong-result behavior. |

## Model corrections are not production findings

The [historical model-candidate classification](history/pre-audit-refactor/BENCHMARK_COVERAGE.md#curated-proof-floor-and-focused-results)
must remain separate from runtime attribution:

- TPCH q6/q14 were model false positives from equivalent opaque Decimal/Boolean
  wrappers. [Exporter regressions](cpp_ut/semantic_snapshot_exporter_ut.cpp)
  `LowersExactBoolCoalesceFalseThroughIfPresent` / `FoldsExactConstantDecimalJust`
  guard the correction. The same file's `FoldsDirectTextLiteralDateSafeCastsExactly`
  and `FoldsTextLiteralDateSafeCastInActualOlapFilterDialect` guard TPC-DS q5's
  false positive: opaque Date casts admitted dates outside the real predicate.
- TPC-DS q79's opaque integral cast could return NULL for an in-range value;
  q88's opaque arithmetic disagreed with constant folding. [Scalar regressions](ut/test_scalar.py)
  `IntegralSafeCastTest` / `IntegerArithmeticTest` guard those model corrections.
  Corrected q6/q14/q88 are in the [current proof floor](benchmark_ut/coverage_policy.json).
- q77's old candidate was not rediscovered after exact Date-cast modeling, but
  the corrected full and fixed-witness checks were `UNKNOWN`: neither a current
  candidate nor a confirmed false positive. No fresh q77 replay is claimed.
- The q56/q60 witnesses led to defect 9 and were invalidated after its repair;
  subsequent archived `UNKNOWN` solver runs do not reopen that bug.
- Rank's former model treated duplicate Decimal NaNs as different peers.
  The independent `KqpRboRankContract::ForcedYqlSelectDecimalPeers` runtime
  witness establishes ANSI `AggrEquals` behavior: NaNs are peers, as are NULLs.
  The generalized Rank kernel now counts only strictly preceding rows in the
  same partition. This is a model correction, not a newly found optimizer bug;
  the earlier q49 task-routing evidence remains separately scoped above.
- **TPC-DS q40, unresolved (2026-09-05).** The new census and same-input replays
  return `COUNTEREXAMPLE` on both `77c6028e3f8` and the literal-SUM optimization;
  their canonical SMT is byte-identical. Initial `Just(SafeCast(Int32(0),
  Decimal(7,2)))` and Decimal `Coalesce` wrappers are opaque, while the final
  snapshot represents their zero/default behavior exactly. This suggests a
  model-abstraction candidate, not a new optimizer regression. Exact wrapper
  modeling and replay are the next check; no runtime confirmation is claimed.
  Paired inputs and raw receipts are local
  `/tmp/rbo-frontier-promotions-QXQWHA/q40-{baseline,current}/`.
  A fresh 2026-09-06 replay still returns the candidate in 2.131 seconds, with
  canonical SMT SHA-256 `d70f09a1d5d708bbb95647c80f29bec5fbf2def04eee4d85bbe36f89b3c849ef`.
  Its raw evidence is `/tmp/rbo-totality-final-census-47MpAn/q40/`; the
  runtime attribution remains unresolved.

## Run only the evidence you need

From the repository root, reproduce the open runtime issue without external YDB
targets (the test owns its embedded instances):

```bash
set -o pipefail
python3 ydb/core/kqp/opt/rbo/verification/tools/run_limited.py \
  balance ./ya make --build relwithdebinfo --threads=2 --link-threads=1 \
  --test-threads=1 --dist-store-threads=1 --memory-limit=48GB \
  -tA --test-tag ya:manual \
  ydb/core/kqp/opt/rbo/verification/runtime_ut \
  -F '*DecimalSumRuntimeDiagnostic*' 2>&1 | tail -n 100
```

Use `-F '*StringInRuntimeDiagnostic*'` for the passing paired fix regression.
For the fixed scalar group, use target `ydb/core/kqp/ut/rbo/subqueries`
and `-F '*KqpRboYql::ExpressionSubquery'`. The correlated count filters
use `-F '*KqpRboYql::Decorrelation*'` in that target. The shared-IU test
is in `ydb/core/kqp/ut/rbo/joins`. Manual runtime tests and `KqpRboYql` are
outside the recursive verifier gate. Preserve a dated runtime result before
changing a finding's status. Formula coverage, differential tests on a
finite domain and `UNKNOWN` cannot establish runtime behavior.

## Q39 on TPC-DS SF1 inventory

The vendored YDB generator produced 405,000 inventory rows for April and
May 1998 at scale factor 1. Both executions of the original RBO benchmark
SQL used these rows, the observed date-dimension rows, all 18,000 item keys
and five warehouses, with new RBO enabled and optimizer fallback disabled.
Both returned 146 rows in the first result and seven in the second. An
independent check of the integer sample moments agreed on every returned key.
The two executions differed in 21 coefficients across 20 first-result rows. All seven
second-result rows agreed.

For warehouse 1 and item 3032, the April quantities were 88, 778, 868,
50 and 178. The returned mean was 392.4 in both modes. The coefficients
were 1.0119724077411978 with shuffle elimination enabled and
1.011972407741198 with it disabled. Both values pass the first query's
filter. Four paired replays on the nine-row seed produced the same two
coefficients each time, with their assignment to shuffle modes reversed
on the smaller input. Four executions using the same legacy optimizer
configuration also produced both values.
[Replay seed](runtime_ut/tpcds_q39_sf1_seed.yql)

Checking every reduction of each of the 90,000 observed inventory groups
fixes the exact output keys in both results. No coefficient range crosses
a membership threshold in a way that changes either join. In the first
result 99 of 146 rows can vary in a coefficient, and in the second four of
seven can vary. Every observed coefficient lies within its predicted
range. The widest range spans two binary64 ULPs.

Of the full groups, 29,752 have a unique sample deviation and 60,248 have
several. Selecting a largest subbag with a unique deviation from each
group retained 341,308 of the 405,000 input rows. The complete endpoint
proof applies to this selected dataset. The original two Q39 statements
returned 259 and seven rows. Every key, mean and coefficient matched the
independently computed result, and the two native shuffle configurations
returned byte-identical output. Selection changes the inventory and can
change which rows qualify.

## Q39 on TPC-DS SF10 inventory

The original Q39 ran against 4,590,000 inventory records for April and
May 1998, 102,000 items, ten warehouses and 61 dates from the YDB TPC-DS
generator. The native loads included each dimension column. Of the 1,020,000
monthly inventory groups, 337,935 have a unique sample deviation across
reductions. The independent computation fixes every returned key in both
statements. It bounds every projected coefficient on the full input.

| Full SF10 input | First result | Second result |
|---|---:|---:|
| Ordered keys predicted and returned in both modes | 1,673 | 42 |
| Returned rows where a coefficient can vary | 1,258 | 28 |
| Rows with different coefficients in this pair of native executions | 256 | 6 |
| Coefficients that actually differed | 272 | 6 |

Eleven observed differences spanned two binary64 ULPs and 267 spanned
one. The widest predicted range spans three ULPs. Warehouse 6 and item
63868 have April quantities 400, 34, NULL, 4 and 27. In four paired
replays of this group's nine inventory rows, both statements always
returned the item. Depending on the reduction, its April mean of 116.25
gave a coefficient of 1.6309697835838586 or 1.6309697835838588.
[Nine-row SF10 fixture](runtime_ut/tpcds_q39_sf10_seed.yql)

Selecting a largest subbag with a unique deviation per group retained
3,868,175 inventory records. The verifier then certifies the complete
output on that input. Both native runs matched all 3,033 rows in the first
result and all 125 in the second byte-for-byte. The combined result SHA-256
was `79aec3ed911424f3862c46db0d78f51ea28cbd95aefe5636a6c78bf0094ebd4c`.

## The remaining one-million-row proof obligations

After rebasing onto `733da37e48c7`, 372 of the 386 new-RBO benchmark
captures proved through one million rows per table without additional
input facts. Small native executions of 13 of the other 14 exhibited a
visible result or error difference. The verifier compares complete
buffered outputs including binary64 values and error outcomes.

| Queries | Rebased native observation |
|---|---|
| TPC-DS Q7, Q13, Q17, Q22, Q26, Q27, Q35, Q85 | Changing shuffle elimination changed returned binary64 values on each query's five-contributor fixture. |
| ClickBench Q4 | With the same three rows, configuration and 16 shards, new RBO returned both 3002399751580330.5 and 3002399751580331.5 across three executions. |
| TPC-DS Q39 | Six inventory rows put item 101 on opposite sides of the second statement's April filter in paired executions. |
| TPC-DS Q6, Q14, Q54 | With two matching date rows and empty sales, each raised a scalar-cardinality error under new RBO and completed under legacy. One matching date was a successful control in both modes. |
| TPC-DS Q84 | Both optimizers returned the same 100 rows. With 11 customers and ten matching returns, a native trace counted 110 complete names formed under new RBO and 100 under legacy. An error on the original SQL remains unconfirmed. |

These are observed execution outcomes. Floating-point variation also
occurs between executions with identical optimizer settings. The scalar
witnesses compare successful completion with a query error. All 14
captures have conditional proofs that state the required input facts.
[Native replay instructions](runtime_ut/README.md)

## Q17 on TPC-DS SF1 sales and returns

The vendored generator produced 2,880,404 store sales, 287,514 store
returns and 1,441,548 catalog sales at SF1. An independent inner join on
the original keys found 190 matching tuples across all dates. Every tuple
had a different combination of item ID, description and store state.
The RBO query filters store dates to 1998Q1 and return and catalog dates
to the first three quarters of 1998. Exactly one tuple qualified.

Both new-RBO shuffle configurations ran the original SQL on all date-eligible
facts, all 18,000 items, 12 stores and 274 eligible date rows. They
returned byte-identical results for item `AAAAAAAANCBAAAAA` in Tennessee.
Store sale, return and catalog sale counts were one each. Their means
were 56, 8 and 12 respectively. All three sample deviations and all three
coefficients were NULL. Running the independent join for 2001Q1 also
reproduced the separate YDB workload's checked-in SF1 reference row.

At a global bound of `10^18`, the native endpoint has a conditional proof
when at most two joined rows reach each Initial group. The measured SF1
maximum is one, including for any subset of its rows with the same values.
A three-row cap leaves the endpoint open. [Proof command](native_adapter/README.md#checking-a-limit-on-the-rows-reaching-a-group)

## Q17 on TPC-DS SF10 sales and returns

The generator produced 28,800,991 store sales, 2,875,432 store returns
and 14,401,261 catalog sales. Q17's date filters retained 772,070 sales,
167,552 returns and 1,592,878 catalog sales. Both shuffle configurations
read those inputs, all 102,000 items, all 102 stores and the 274 qualifying
dates on 16 column shards. The original 1998 query returned the same three
rows byte-for-byte. An independent join found one contributing tuple per
group and reproduced all quantities. The 2001 quarter used by the separate
YDB workload gave its expected empty result.

| Item ID | State | Store quantity | Return quantity | Catalog quantity |
|---|---|---:|---:|---:|
| AAAAAAAAHFHGAAAA | AL | 24 | 6 | 92 |
| AAAAAAAAKBGFAAAA | TN | NULL | 67 | 16 |
| AAAAAAAANHOMAAAA | AL | 52 | 8 | 5 |

The NULL store quantity gave a count of zero and a NULL mean. The other
counts were one. All sample deviations and coefficients were NULL. Since the
input to the aggregate uses inner joins and filters, deleting base rows
preserves the measured group-size limit. The bounded endpoint proof thus
covers every subset of this SF10 input. The reduced replay uses 23 base
rows and reproduces all 15 columns in both configurations.
[SF10 replay seed](runtime_ut/tpcds_q17_sf10_seed.yql)

## Complete TPC-DS generator exports at SF1 and SF10

The offline native verifier proved the complete buffered Initial-to-Final
results for 98 of 99 original queries at each scale. Both runs used the
two-task model and a default ceiling of 10¹⁸ rows per table. Each scale
included the complete exports of all 24 tables. The source checks
recorded every shard's row count and SHA-256 digest.

| Scale | Source rows | Proved using header and size bounds alone | Proved with measured table bounds alone | Additional proof using joined rows |
| --- | ---: | ---: | ---: | --- |
| SF1 | 19,557,335 | 87 | 97 | Q17 |
| SF10 | 191,496,628 | 87 | 97 | Q17 |

At SF1, 86 queries proved from measured row counts alone. Seven more
used measured integer ranges, Q84 used a text byte bound, and Q6, Q14
and Q54 used checked dependencies in the calendar. For Q17 the checker
traced eight scan occurrences in the Initial archive to six base tables.
It found one joined row at SF1 and three at SF10, with at most one row
in each group. Adding a second matching catalog sale in a reduced SF1
input raised the measured group maximum to two. The one-row premise
then failed and the two-row premise proved.

Q39 remains open for bit-exact results on both complete exports. Paired
native executions on the generated rows in its query window returned
different projected coefficients at both scales. The unrestricted corpus
still proves 372 of 386 queries at one million rows per table and 364 at
10¹⁸. [Q39 native observations](#q39-on-tpc-ds-sf1-inventory)

## Removing one row makes the original Q39 coefficient vary

A six-row inventory input to the original Q39 uses April quantities
`0, 1, 1, 6` and May quantities `0, 10` for one item and warehouse.
The native verifier traced the grouping keys and quantity to both
captured Initial aggregates. Every covered reduction gives the April
coefficient 1.35400640077266. All eight native runs returned that value.
Both shuffle configurations returned one row in the first result and
zero in the second.

Removing the April row with date key 2450920 leaves quantities
`0, 1, 6`. The two attainable sample-deviation extrema give April
coefficients 1.3776643944275648 and 1.377664394427565. Eight native
runs returned both values. Each run used the same five inventory rows,
with new RBO enabled and optimizer fallback disabled. The AVG stayed
2.3333333333333335. This example exercises the verifier's distinction
between a proof on a whole exported table and a proof covering deletion
from that table. [Six-row input](runtime_ut/tpcds_q39_subbag_stability_seed.yql)

## TPC-DS proofs on common SF1 and SF10 inventory selections

All 99 original TPC-DS queries proved against the same source database
at each scale. The offline verifier used the archived Initial and Final
trees and the two-task model. Each selection retains 23 complete source
tables. A bytewise multiset comparison verified that every retained
inventory record came from the original table with its original
multiplicity. The table path, the SHA-256 digest and the row count
identify each export in the proof records.

| Scale | Original rows across all tables | Rows across selected tables | Retained inventory rows | Q39 groups per result | Full endpoint proofs |
| --- | ---: | ---: | ---: | ---: | ---: |
| SF1 | 19,557,335 | 19,192,500 | 11,380,165 | 540,000 | 99 |
| SF10 | 191,496,628 | 187,364,115 | 128,977,487 | 6,120,000 | 99 |

Inventory dates outside 1998 were retained in full. Within each 1998
month, warehouse and item, the selector kept a largest subset with a
unique AVG and sample deviation. The verifier independently traced the
joins and group keys in both captured Q39 results. It checked the
actual 2,020,165 joined rows at SF1 and 22,897,487 at SF10. The full
proof succeeded at the physical inventory row count and at a default
ceiling of 10¹⁸. All 99 queries also proved for arbitrary subsets capped
at two rows per table. At one million the subset count was 98 and Q39
remained open. Both complete original databases still have 98 proofs.

Warehouse 1 and item 1111 show the deletion effect on generated SF10
data. April had quantities 103, 968, 619, 24 and May had 23, 929, NULL,
NULL. Ten native Q39 executions returned 1.0409910012710262 for April.
Dropping the April record dated 2450913 left seven inventory rows. Ten
more executions returned 1.2994960533762887 and 1.299496053376289.
Both coefficients appeared with shuffle elimination disabled. Every
run returned one row in the first result and zero in the second.
[Eight-row generated input](runtime_ut/tpcds_q39_sf10_deletion_seed.yql)

## All recognized ClickBench queries on the native fixture

All 39 archived queries ran twice in each optimizer mode after importing
all 100,000 rows and all 105 columns. Each query also had a separate
profiled execution per mode. Twenty-nine produced identical output in
all four executions. Q25, Q31, Q35 and Q36 reordered tied rows. Q12,
Q23, Q32 and Q33 selected different rows at an ORDER BY tie. Q18
selected ten of 10,421 groups with an unordered LIMIT. An independent
SQLite evaluation checked all 36 outputs of these nine queries against
the complete fixture, including the row multiplicities and ordered
top-ten keys. Q4 returned different numerical averages.

The source verifier proved 38 of the 39 queries on the original rows.
A selection of 254 unmodified rows certified by its UserID subtotals
proved all 39. In a separate generated control, each of the 100,000
UserIDs was rounded down to a multiple of 536,870,912 and repeated
40 times. All 39 proved on the resulting four-million-row domain,
including arbitrary deletions. The projection preserves one stored row
per CSV record and leaves the other schema-valid column values free.

## A single empty column table reproduces the LIMIT 0 execution errors

The column table has a signed Int64 primary key Id and a nullable String
column S. On an empty table, legacy returned zero rows for each of the
following queries. New RBO with fallback disabled produced the same
outcomes on the empty table, on two rows including one NULL, and on two
rows with both strings present.

| SELECT expression from the table | New-RBO result |
| --- | --- |
| `Id ORDER BY Id LIMIT 0` | Zero rows |
| `S ORDER BY Id LIMIT 0` | Zero rows |
| `UNWRAP(S) ORDER BY Id LIMIT 0` | MiniKQL NarrowMap expected a wide flow |
| `S LIMIT 0` | MiniKQL WideFetch unsupported |
| `UNWRAP(S) LIMIT 0` | MiniKQL WideFetch unsupported |

For `SELECT S FROM t LIMIT 0` the offline verifier proved equality of
the buffered logical results through one million rows per table. The
native data-query execution raised PRECONDITION_FAILED even on the empty
table. This narrows the earlier two-table WideFetch reproducer to one
table and no stored rows. The archives capture the logical result and
routing, and the engine error arises in the subsequent MiniKQL
execution. [Earlier behavior](#an-empty-wide-iterator-can-fail-on-a-generated-inner-join-with-limit-0)

## Shard count changes whether ordered LIMIT 1 unwraps a discarded row

The original ordered String regression also reproduces through the YDB
data-query API. Bulk-load the rows `(1, "present")` and `(2, NULL)` into
the preceding column table and run the following query. Each replay
creates a fresh table with its specified
`AUTO_PARTITIONING_MIN_PARTITIONS_COUNT`.

```sql
SELECT UNWRAP(S) AS RequiredString
FROM `/Root/RboRuntimeString`
ORDER BY Id
LIMIT 1;
```

New RBO returned `present` at one and two shards. It raised
`Failed to unwrap empty optional` at four and sixteen shards.
Legacy returned `present` at sixteen. Replacing the discarded NULL
with `other`, filtering out NULL before sorting, or projecting S
without UNWRAP made the sixteen-shard new-RBO query return `present`.
The existing integration test also failed when run in isolation.

The new plan maps the required string in the local TopSort stage
before the merge and global limit. On the non-NULL control, the
local stage read one row at one and two shards, and two rows at four
and sixteen. The archived verifier reports UNKNOWN at two rows because
its input condition requires the checked projection to be total.
[Integration reproducer](integration_ut/optimizer_snapshot_pair_ut.cpp)

## Typed expressions and proofs across individual optimizer rules

The regression inventory uses 85 SQL inputs from the decorrelation, projected
subquery, UDF folding and JSON pushdown tests, plus three generated digest
controls. On the same native captures at two rows per table and a three-second
solver timeout, the verifier at `51ff5ad1975` admitted 17 endpoint comparisons
and proved 15. With typed digest and hex-decode contracts, correlated membership
and packed join trees, it admitted 52 and proved 40. Raising the solver timeout
to 20 seconds proved one more. All 52 admitted endpoints have a proof at one
row per table, and 24 have structural proofs through 10^18 rows per table.
[Corpus generator](tools/regression_inputs.py)

The 86 single-root inputs yielded 1,727 adjacent transformations across 34
rule and stage names before physical stage assignment. At two rows per table
and a one-second solver timeout, 622 pairs proved equivalent, 48 returned
UNKNOWN and 1,057 were unsupported. Both intermediate plans translated for
1,015 pairs. In 345 of those the original query could not be translated to
establish whether output order was observable. These counts distinguish a gap
in the observation check from a gap interpreting an intermediate expression.
[Capture and inventory commands](native_adapter/README.md#inventory-typed-expressions-across-regression-captures)

Replaying the same 1,727 pairs after deriving the result observation from
terminal sorts raised two-row proofs from 622 to 964 with the same one-second
solver timeout. This includes all 622 earlier proofs. Of the 345 pairs blocked
on their original query's ordering, 306 proved equivalent, 28 reached a
scalar-subquery cardinality guard and 11 reached unsupported choices inside a
dependent join. Structural proofs covered 245 of these 345 pairs and 794 of
all 1,727 through 10^18 rows per table. Replaying all 386 benchmark endpoints
preserved their earlier results at both one million and 10^18 rows per table.
[Observation semantics](native_adapter/README.md)

Generalizing the correlated EXISTS predicate over an immutable scan and
allowing IN to select an outer column raised the two-row total to 985 of
1,727 rule comparisons. At 10^18 rows per table, 805 rule comparisons had
structural proofs. Seven more of the 88 complete regression queries admitted
both plans. At the three-second solver timeout the verifier proved 45 at two
rows per table. All 59 admitted endpoints had a one-row proof and 25 had a
structural proof through 10^18 rows per table. Decorrelation-36 compares
an outer key against another outer column contributed by qualifying inner
rows. Decorrelation-33 combines an equality across tables with a predicate
on a second outer column, and has a structural proof through 10^18 rows.

## Changed logical stage boundaries in TPC-DS, TPC-H and ClickBench

The archived data-query captures contain 19 consecutive logical stages. Each
comparison matched the original native bytes, preparation settings and root
slot across the two stage captures. Of 3,097 matched root transitions, 2,211
had byte-identical plans and 886 changed. The four ClickBench inputs that stop
in translation produced no roots. At two rows per table and a one-second solver
timeout, every changed pair translated.

| Suite | Changed pairs | Proved | UNKNOWN | Counterexample |
|---|---:|---:|---:|---:|
| TPC-DS | 649 | 563 | 85 | 1 |
| TPC-H | 120 | 115 | 5 | 0 |
| ClickBench | 117 | 116 | 1 | 0 |

Fresh captures spanning `Rewrite right joins` to `Push filters before inlining`
gave concrete two-row SMT witnesses for Q6 and the second result of Q14 with
a 45-second solver budget. For Q14 the witness had nonempty sales tables. With
all tables except `date_dim` capped at zero, that same stage pair proved
equivalent at two rows. These intermediate-plan outcomes localize a difference
within filter pushdown. The separate end-to-end native execution with empty
sales tables is documented above.
[Native scalar-error reproductions](#tpc-ds-q6-q14-and-q54-can-raise-a-scalar-error-with-empty-sales-tables)

Retrying the 51 timed-out or unresolved stage comparisons with a 12-second
solver timeout and a ten-second construction budget gave 821 proofs across
the 886 changed pairs, two counterexamples and 63 UNKNOWN. All 120 TPC-H
pairs and all 117 ClickBench pairs proved. TPC-DS accounted for 584 proofs
and both counterexamples, Q6 and the second result of Q14.

On fresh per-rule captures, the verifier isolated Q6 at optimizer event 2
and Q54 at event 5. Each event was a single application of
`Push filter into join`. Q6 events 3, 4 and 5 all proved at two rows.
For Q14's second result, the two stage boundaries enclose 15 applications
of this rule. The data-query capture reaches these stage boundaries, but
finishing its first root requires spilling a shared aggregate.

With the same Q14 SQL in generic-spilling mode, the selected-root capture
completed the first root before stopping at each requested event on the second.
The verifier checked all 15 adjacent pairs for events 2 through 16 at two rows
per table with a 25-second solver timeout. Thirteen proved equivalent.
Events 12 and 14 each had a four-row counterexample. Both move a filter into
a join. Event 12 affects the scalar lookup of the week of December 16, 1999.
Event 14 affects the corresponding lookup for 1998. Each witness contains two
qualifying dates with different week sequences, one item, and one store sale
with a NULL sold-date key. Web and catalog sales are empty. With each complete
input fixed, SMT ruled out success before and ruled out errors and nonempty
results after the event. The model-domain exclusion was unreachable in both
cases. These are verdicts for the second result on the spilling-enabled
captures. The original data-query stage witness independently has the same
error-to-empty direction with its own input.
[Selected-root capture instructions](native_adapter/README.md#inventory-typed-expressions-across-regression-captures)

The four-row inputs also work with simple keys. Give the two dates keys and
week sequences 1 and 2, the item key 1, and the store sale item key 1 and a
NULL sold-date key. Set the month and day to December 16 and both years to
1999 for event 12 or 1998 for event 14. With exactly those row presences and
only those values fixed, SMT again ruled out every successful outcome before
the rewrite and every error or nonempty result after it. All other columns
were free within the schema constraints.

To reproduce either adjacent comparison, run the following from the repository
root with `work` set to a new directory and `RBO_Z3` set to an existing Z3
executable. In these receipts the second root's Initial and Prefix archives
have indices 1 and 3. Index 2 holds the first root's Final. Each verification
command returns exit code 1 for the counterexample.

```bash
v=ydb/core/kqp/opt/rbo/verification
export PYTHONPATH="$PWD/$v"
for n in 11 12 13 14; do
    "$v/prefix_capture/bin/kqp_rbo_prefix_capture" \
        --schema ydb/core/kqp/ut/rbo/data/schema/tpcds.sql \
        --query ydb/core/kqp/ut/rbo/data/yql-tpcds/q14.yql \
        --benchmark-column-store --query-mode generic-spilling \
        --rbo-transformation-prefix-root 1 --rbo-transformation-prefix-ordinal "$n" \
        --rbo-transformation-prefix-output "$work/event-$n"
done
for n in 12 14; do
    before="$work/event-$((n - 1))"
    after="$work/event-$n"
    python3 -m native_adapter inventory "$after/attempt.json" --previous "$before/attempt.json" \
        > "$work/event-$n-inventory.json"
    python3 -m native_adapter verify "$before/native-structure-3.json" "$after/native-structure-3.json" \
        --observation "$after/native-structure-1.json" --rows 2 --solver "$RBO_Z3" \
        --timeout-ms 25000 --construction-timeout-ms 20000
done
```

The Q6 event-2 witness can be reduced to six rows. Two February 2000 dates
have distinct month sequences 1 and 2. There is one row in each of item,
customer, customer_address and store_sales. The customer key is 2 and the
sale refers to customer 1. Before event 2, the scalar filter consumes a
nonempty Cartesian product and the DISTINCT month subquery yields two rows.
After event 2, the join predicates eliminate the input to that filter.
Thus pushing a join condition changes whether the scalar-cardinality check
is demanded. Fixing the six row presences and just their join and date keys
in the SMT model ruled out success before the rule and ruled out errors and
nonempty output after it. No model-domain exclusion was reachable. This
check leaves the remaining column values free.

## Large-bound verification of row-local pushdowns

On the same 1,727 individual regression rewrites, the offline verifier proved
1,174 at two rows per table and 957 at 10^18, up from 985 and 805 on the
previous revision. Every earlier proof reproduced. At two rows 978 used
structural congruence and 196 used SMT. Forty checks were inconclusive and
513 were unsupported. Of the latter, 353 stopped at a Join with physical
properties for which the unstaged archive lacks the full decision. On the
88 complete regression queries, 62 proved at one row, 48 at two rows with
a three-second solver budget, and 26 through 10^18 rows.

The improvements cover stale, unreferenced row fields, correlated EXISTS
over grouped or ordered inputs, pure joins inside membership probes, and
unordered ColumnShard reads with a captured range or pushed filter. All 386
benchmark endpoint captures retained their prior large-bound verdicts, with
372 structural proofs through one million rows per table and 364 through
10^18.

An independent replay of all 886 changed benchmark stage pairs at two rows
per table, including retries of timeouts, proved 826 pairs and reproduced
two counterexamples. All 120 TPC-H and 117 ClickBench pairs proved. Among
649 TPC-DS pairs, 589 proved and two yielded counterexamples. Of the 58
inconclusive pairs, 30 could reach a scalar subquery cardinality guard,
six could regroup integral AVG partial sums with different rounding, and
five could exceed the text result size limit. The remaining 17 reached
solver or construction deadlines. These counts describe stage pairs;
a query can contribute several comparisons.

Sixteen additional generated SQL queries exercise primary-key points,
disjoint ranges, widened integer IN lists, comparisons crossing the Int32
storage bounds, nullable text and integer comparisons, and combined range
and OLAP filters. All sixteen changed between `Pruning I` and
`Physical rewrites I`. Each proved equivalent at two rows and at 10^18.
Recognizing the original bag observation let structural congruence discharge
all sixteen large-bound checks.

Three deliberately changed predicates produced single-row counterexamples
even at the large bound. Changing `b > 3` to `b >= 3` kept a row with
`b = 3`. Changing the fallback of `COALESCE(e > 1, FALSE)` to TRUE kept a
row with `e IS NULL`. Changing `id < 2147483648l` to `id >= 2147483648l` on
an Int32 column distinguished a row with `id = 0`. The first pair emitted
the same 1,967-byte SMT formula at bounds 2 and 10^18. A separate LIMIT 1
control agreed on every singleton and produced a real two-row mismatch.
[Row-local proof and storage semantics](native_adapter/README.md)

## Constant folding inside plans with observable errors

Of the 91 benchmark stage pairs whose native archives changed during constant
folding, 80 proved at a bound of 10^18 rows per table. Disabling the native
expression comparison on the same archives gave 48 proofs. The 32 additional
proofs cover 27 TPC-DS and five TPC-H pairs. Their surrounding operators,
consumers and binding structure match, and each substituted closed expression
has the same typed value. This preserves even a reachable error elsewhere in
the program. Ten of the remaining pairs also change operator type annotations.
The eleventh includes a binary64 division. All eleven exceeded the ordinary
row-construction limit at this bound.

The complete two-row replay of 886 changed stages, with retries of timeouts,
gave 829 proofs, two counterexamples and 55 inconclusive results. The three
new proofs are the constant folds in TPC-DS Q14 (second result), Q58 and Q84.
Q14 and Q58 contain a scalar cardinality check. Q84 contains a checked text
computation. All 120 TPC-H and 117 ClickBench pairs proved. Among the 649
TPC-DS pairs, 592 proved. The two counterexamples remain Q6 and Q14 at
`Push filters before inlining`. Of the 55 inconclusive pairs, 28 could reach
a scalar cardinality guard, six could regroup integral AVG partial sums, four
could exceed the text size limit, and 17 reached resource deadlines.

Changing the folded year 1999 to 2001 in Q14's second result produced an
SMT counterexample at two rows per table. Both individual filter pushdowns
(events 12 and 14) still produced their four-row error witnesses. Separately,
75 generated Int32 expressions tested addition, subtraction and multiplication
on pairs drawn from the two endpoints, −1, 0 and 1. The proof accepted all
75 correctly wrapped constants and rejected each of 75 off-by-one replacements.
Six of the incorrect replacements went through the full verifier at 10^18
and each yielded a concrete singleton witness.

On the separate set of 1,727 individual rule events, proofs increased from
1,174 to 1,192 at two rows per table and from 957 to 1,023 at 10^18. Every
additional proof in this set compared byte-identical before and after native
archives. The receipt identifies that case as `native_archive_identity`.
All 386 maintained whole-query endpoint captures retained their prior outcomes,
including 372 structural proofs at one million rows per table and 364 at 10^18.

## Type annotation passes and TPC-DS Q54 filter pushdown

All 91 changed constant-folding stages now prove with a bound of 10^18 rows
per table, comprising 72 TPC-DS pairs and 19 TPC-H pairs. Ten of the eleven
additional proofs compare changes to operator and lambda annotations. The
verifier checks the inferred operator outputs and the types of the fields
that each retyped row argument reads. The eleventh pair, TPC-DS Q21, folds
binary64 division of finite normal literals. All eleven reproduced through
the offline corpus runner. Changing a join field's type in each of the ten
reannotated archives caused rejection. On 20 generated filters with refreshed
annotations the verifier accepted all 20 correct integer folds and found a
singleton counterexample for each off-by-one replacement.

On those eleven plan pairs, checking bounds 2, one million and 10^18 in
three separate CLI invocations took 50.1 seconds in total on average. A
single bound sweep per pair took 16.4 seconds. Two passes alternated the
order of the two approaches on the same CPU, inputs and Z3 executable.
All verdicts and native input digests agreed.

Across all 886 changed stages, native pair sweeps and retries gave the following
results. All three mismatches were in TPC-DS at `Push filters before inlining`,
on Q6, the second result of Q14, and Q54. The 53 inconclusive results at two
rows were also in TPC-DS. At the two larger bounds every remaining pair reached
the row-construction ceiling. The original observation and both native hashes
matched across repeated checks.

| Maximum rows per table | Bounded proofs | Counterexamples | Inconclusive or above construction limit |
|---:|---:|---:|---:|
| 2 | 830 | 3 | 53 |
| 1,000,000 | 604 | 3 | 279 |
| 10^18 | 574 | 3 | 309 |

Of the 309 pairs that reached the ceiling at 10^18, 256 proved at two rows.
The 53 still inconclusive there comprised 27 with a reachable scalar
cardinality guard, six with integral AVG regrouping, four with a possible
text-size error and 16 that reached construction or solver deadlines.

On the separate 1,727 regression rule events, 1,192 proved at two rows and
1,034 proved at 10^18. All eleven additional large-bound rule proofs compared
different native archives. All 386 whole-query endpoint captures retained
their previous outcomes, including 364 structural proofs at 10^18.

### The Q54 stage witness

The `--search-scalar-witness` option found an eight-row database for Q54
using two date rows and at most one row in every other input. The following
simplified database also reproduced the mismatch. Columns omitted from the
table below were NULL when nullable. Other required numeric fields were one
and required text fields were `X`. Monetary values below use scaled integer
units, as in the SMT input.

| Table | Rows and relevant values |
|---|---|
| date_dim | Date keys 1 and 2, both March 1999, with month sequences 100 and 101 respectively |
| item | Key 1, category Jewelry, class consignment |
| customer | Key 1, current address key 1 |
| customer_address | Key 1, county B, state X |
| store | Key 1, county A, state X |
| catalog_sales | Order 1, item 1, customer 1, sold date 2 |
| store_sales | Ticket 1, item 1, customer 1, store 1, sold date 1, extended sales price 1000 |
| web_sales | Empty |

Q54 asks for the distinct month sequence plus one and plus three in scalar
subqueries over March 1999. Each subquery has two distinct results on this
database. With every cell fixed in the unrestricted two-row encoding, SMT
ruled out a successful result before pushdown, and ruled out errors and
nonempty results after pushdown. The model-domain exclusion was unreachable.

Changing only the address county to A makes the store join match. Both plans
then error. Keeping the county mismatch and giving both dates month sequence
100 makes both plans succeed with empty results. Removing the second date
and moving the catalog sale to date 1 also makes both succeed with empty
results. These checks localize the observable difference to demand for the
scalar result when the county predicate discards the join row.

The original and simplified witnesses concern the same stage pair. The
SHA-256 digests of the before, after and observation archives start with
`d9796d1edb86`, `d3373a26698f` and `79966f52c26d`, respectively.
The same small counterexample refutes equivalence at both larger bounds.
The portable corpus runner reproduced the Q54 counterexample and all eleven
new large-bound constant-folding proofs in one run at 10^18. Its receipts
record the requested uniform bound separately from the table caps used to
find the Q54 input.
[Native pair bound sweeps and witness search](native_adapter/README.md)

## Deriving the original result order without constructing rows

An adjacent rewrite uses the original query to determine whether to compare
bags or sequences. The verifier can now read that contract from a fully
lowered and validated logical plan. It follows the result through filters,
limits and projections, accounting for windows that consume an order without
publishing it. A sort, an ordered union and a bag-producing aggregate
can therefore supply the observation at the same cost for a bound of two rows
or 10^18. The two compared plans still undergo the ordinary proof or witness
checks.

| Maximum rows per table | Bounded proofs | Counterexamples | Inconclusive or above construction limit |
|---:|---:|---:|---:|
| 2 | 830 | 3 | 53 |
| 1,000,000 | 698 | 3 | 185 |
| 10^18 | 668 | 3 | 215 |

These are all 886 changed stage pairs. The 94 additional proofs at each of
the two larger bounds comprise 68 TPC-DS, 14 TPC-H and 12 ClickBench pairs.
Of the 62 previously unresolved `Inline definitions` pairs at 10^18, 35
now prove. A separate import and portable corpus run at 10^18 reproduced
every one of the 94 with the same before, after and observation digests.
Median elapsed time per case in that run was 1.51 seconds. Sparse witness
search still returned concrete databases for the TPC-DS Q6, Q14 and Q54
filter pushdowns. Replaying those concrete inputs against 30 related stage
pairs reproduced the same three mismatches. Two pairs agreed on their fixed
input and 25 were inconclusive. A separate two-row retry with 60 seconds
each for construction and solving left all 17 deadline-limited cases
inconclusive. One of those retries established that integral AVG could
leave the modeled domain.

The reference row evaluator and the new ordering analysis agreed on all
163 distinct original archives at zero rows and on all 162 that the evaluator
could construct at one row. The remaining one-row reference check reached
the TPC-DS Q84 text-size guard. On 84 generated logical plan pairs, reversing
a sort gave 18 concrete two-row witnesses under sequence observation and
66 proofs under bag observation. The inputs covered grouping, ordered and
unordered union, ranking, sorting after rank, filters, projections, limits
and offsets.

On four `Inline definitions` pairs at 128 rows (ClickBench Q1, Q3, Q7 and
TPC-H Q6), end-to-end CLI time for the four checks fell from 6.92 to 4.36
seconds. Both revisions proved all four pairs. Times are the average of two
passes alternating revisions on one CPU. An eight-pair sample at two rows
took 10.82 seconds before and 10.43 seconds after the change. On the separate
1,727 individual rule events, proofs at 10^18 increased from 1,034 to 1,035
with event 8 of GeneratedDigest-01. The 386 whole-query comparisons retained
their previous outcomes, including 372 proofs at one million and 364 at 10^18.

A profile of TPC-DS Q1 identified two costs in the native archive decoder. It was
forming temporary sets for every correctly shaped object, and formatting a
duplicate-field message even on a unique JSON key. The decoder now uses
direct key-set comparison and formats that error only on the duplicate path.
Checking 179 distinct native archives took 12.84 seconds, down from 16.88
seconds, averaged over two alternating passes on one CPU. Comparing both
decoders on the 1,049 distinct archives used across all 886 stages yielded
identical digests, decoded documents, operators and expressions.

Among the 215 remaining stage pairs at 10^18, the structural proof first
stopped at integral AVG in 48 and sample standard deviation in six. Another
29 first reached a final-phase aggregate, and 13 reached a lateral apply.
This classifies the first failed structural check on each pair. A subsequent
check may still fail if the first one is discharged. In all 27 remaining
`Inline definitions` pairs, removing projections for inspection gave the
same tree of other operator kinds, aggregate phases and functions, input
ports and shared producers. A proof for these pairs would also need to track
the actual projected expressions, demand for errors, and ordering through
the shared tree.

### Shared LIMIT branches after RANK

A generated two-row case exposed a verifier admission error. Sort two keys,
compute RANK, then take one row through each of two branches of the same
projected stream and union their outputs. Compare that with taking one row
once and using it twice. The row encoder allowed the two branches to choose
different rows after rank, even though its shared-stream contract requires
correlated choices. Before the fix it returned a counterexample with keys
1 and 2. Recovering the sort from *before* rank had incorrectly bypassed
the admission check for that correlation. The verifier now reports the
unsupported fan-out. A fresh sort after rank passes admission. The regression
exercises the ordinary transformation-pair entry point.

## Projected expressions and subquery demand across logical rewrites

The offline verifier now proves every captured change at three logical
stages through 10¹⁸ rows per table. These comprise 162 `Early pruning`,
163 `Inline definitions`, and 22 `Inline duplicated definitions` pairs.
The same proof compares which value each operator actually consumes, including
the outer parameters of scalar, EXISTS and IN subqueries and dependent joins.
A shared aggregate, window or LIMIT retains its choice of rows and order.
[Projection and subquery proof](native_adapter/README.md#logical-projection-congruence)

| Maximum rows per table | Bounded proofs | Counterexamples | Inconclusive or above construction limit |
|---:|---:|---:|---:|
| 2 | 844 | 3 | 39 |
| 1,000,000 | 757 | 3 | 126 |
| 10¹⁸ | 741 | 3 | 142 |

All 886 comparisons used the original before, after and observation archive
digests. Compared with `fb5dd8692d2`, the gains are 14, 59 and 73 proofs
at the respective bounds. At the largest bound, 64 additional pairs are
TPC-DS, six are ClickBench and three are TPC-H. The three
`Push filters before inlining` witnesses still distinguish success from error
for TPC-DS Q6, the second result of Q14, and Q54. They apply at all three
bounds. At two rows, every remaining inconclusive pair is TPC-DS.
Importing all 73 new large-bound proofs into a fresh portable corpus and
running them offline reproduced every verdict with matching archive digests.
Median elapsed time per case was 1.74 seconds, including process startup and
archive decoding.

TPC-DS Q47 and Q57 also permute composite equijoin keys. The proof checks
the paired columns and NULL-equality flags and follows every consumer up to a
fresh full sort. RANK assigns the same rank to all peers. A LIMIT before the
sort, an order-sensitive aggregate, or a second observable branch bypassing
the sort prevents the key-permutation proof.

On the separate set of 1,727 individual rule events, 1,215 proved at two
rows and 1,118 proved at 10¹⁸. The latter covers all 1,035 earlier proofs
and 83 additional events in the decorrelation and projected-subquery
regressions. Of the 609 remaining events at that bound, 353 stopped at a Join
with physical properties recorded as present and no stage ID. Those 295
distinct archives carry a presence flag for the physical properties. The
verifier would need the property values or a proof that they cannot affect
this comparison. All 386 whole-query endpoint comparisons retained the same
outcomes, including 372 proofs at one million rows and 364 at 10¹⁸.

Changing a filter predicate, sort direction, LIMIT count or join-key NULL
comparison in the 73 newly proved pairs produced 235 schema-valid
mutations. The projection certificate refused all 235. On six TPC-DS pairs
already provable at two rows, the end-to-end CLI time for the six checks
averaged 9.67 seconds at `fb5dd8692d2` and 8.92 seconds with the new proof.
The measurement used two alternating passes on one CPU, including archive
decoding and process startup.

A separate set of 120 generated comparisons covered ten join kinds with
bag, filter, grouped, union, sorted and limited outputs. The certificate
accepted all 60 field-forwarding controls and refused all 60 that selected
the wrong payload field. With the certificate disabled, SMT produced 50
proofs and 58 counterexamples at two rows per table. Ten positive controls
and two mutants exceeded the solver deadline. Rechecking those 12 at one
row gave ten proofs and two concrete counterexamples.

The 142 remaining large-bound stage comparisons all reached the row
construction ceiling. They include 29 filter pushdowns before inlining,
27 `Logical rewrites II` pairs and 18 expansions of shared subtrees. In
those 18 expansions the producer graph actually changes sharing. Duplicating
a producer that chooses among tied rows can make the choices of its two
consumers independent. A proof for such an expansion must account for the
joint outcomes of all consumers.

### Repeated definitions in the same Map

TPC-DS Q6 and both Q14 results also prove at `Pruning I`. The two sides
either evaluate the same total decimal expression twice on the same row, or
evaluate it once and forward the result. The proof checks the input fields,
result type and nullability and keeps the evaluation of neighboring guarded
values. All nine captured changes at this stage now prove.

| Maximum rows per table | Bounded proofs | Counterexamples | Inconclusive or above construction limit |
|---:|---:|---:|---:|
| 2 | 847 | 3 | 36 |
| 1,000,000 | 760 | 3 | 123 |
| 10¹⁸ | 744 | 3 | 139 |

The run at `661fb89824e` covered the same 886 archive triples. All 76
large-bound gains since `fb5dd8692d2` reproduced in the portable runner.
Median elapsed time including startup was 1.98 seconds. Mutating a filter,
sort, limit or join in those pairs gave 244 valid controls, all declined by
the projection proof. The 1,727 individual-rule verdicts at 10¹⁸ and the
386 endpoint comparisons matched the previous run. The three stage
counterexamples still arise during filter pushdown.

For all 18 remaining shared-subtree expansions, matching corresponding
operator occurrences after diagnostic expansion gave identical field uses
and operators. Nine clone only reads, filters, projections or joins. Four
also clone distinct, count or min aggregations, and five clone decimal SUM.
That comparison discards producer sharing and supplies no verdict. In
ClickBench Q10 one copy supplies deduplication and another feeds an
order-sensitive AVG. In TPC-DS Q47 and Q57 a decimal SUM is duplicated
while the rank sites stay shared.

### ROW_NUMBER in correlated LIMIT rewrites

The individual-rule corpus contained 54 checks in four decorrelation queries
that stopped at a logical Window. The optimizer builds a `ROW_NUMBER()`
partitioned by the outer domain to implement a LIMIT per domain value.
The same native archives now supply the ranking function, partition fields
and sort keys, including between optimizer type-annotation passes.

At 10¹⁸ rows per table, 35 of those 54 checks proved. Of these, 11 compared
identical archives, 18 used projection congruence and six used bag
congruence. Independent portable runs reproduced all 35 with matching input
digests in a median of 1.49 seconds per case. At two rows the initial sweep
proved 38 and a 25-second solver retry proved one more. Across all 1,727
rule events this gives 1,153 proofs at 10¹⁸ and 1,254 at two rows.
All 886 benchmark stage verdicts at the three recorded bounds and all 386
whole-query endpoint verdicts at one million and 10¹⁸ rows were retained.

Enumerating permutations of inputs with tied values, NULLs, multiple
partition keys and an absent row reproduced the SMT window positions.
Splitting two ROW_NUMBER definitions into independently executed Windows,
changing the sort direction, substituting RANK, or pushing a filter below
the Window each produced a two-row counterexample in generated controls.

### Independent choices in correlated LIMIT

Thirteen more individual-rule comparisons reached the row-level SMT solver
once each outer row could choose its own tied or unordered LIMIT result.
Six proved at two rows per table and seven reached the solver deadline.
The new proofs cover events 3 and 4 of `Decorrelation-59.sql` and
`Decorrelation-61.sql`, and event 5 of `Decorrelation-58.sql` and
`Decorrelation-60.sql`. All six reproduced offline with matching native
input digests. Median elapsed time including startup was 11.69 seconds.
Across the 1,727 individual-rule comparisons, this gives 1,260 proofs at
two rows with targeted retries and 1,153 at 10¹⁸.

A generated control replaced LIMIT 1 per outer row with a join and
ROW_NUMBER partitioned by outer key. Two outer rows with the same key
and one matching probe row expose a difference. The dependent join
returns two copies and filtering the window to position one returns one.
The captured rewrites in `Decorrelation-61.sql` through
`Decorrelation-64.sql` group the outer domain by the parameter columns.
For the control with a unique outer key and values restricted to zero and
one, SMT proved equivalence with and without ordering for domain/probe
row bounds (1, 2), (2, 1) and (2, 2).

### Join properties after cost-based optimization

Of the 1,727 individual-rule comparisons, 357 stopped at a Join carrying
an unspecified physical property. Recapturing the 421 affected boundary
positions produced 842 native archives. All optimizer event histories
matched, and removing the new property records reproduced every original
JSON object. The 689 annotated join occurrences all selected MapJoin.

| Maximum rows per table | Bounded proofs | Unsupported | Inconclusive |
|---:|---:|---:|---:|
| 2 | 1,557 | 154 | 16 |
| 10¹⁸ | 1,448 | 279 | 0 |

At 10¹⁸ the extra evidence yielded 295 proofs in the affected comparisons.
The before and after archives differed in 71 of these, covering 63 CBO
optimizations and eight pruning events. The other 224 events retained
identical archives. Of the 295 proofs, 182 used bag congruence and 113
required native archive identity. All 295 reproduced in the portable
runner with matching input digests. Median time including process startup
was 1.23 seconds. At two rows, SMT also proved `SubqueryInProjection-06.sql`
event 42. A longer SMT retry independently proved `Decorrelation-63.sql`
event 8 from its original captures. Both two-row results reproduced in
fresh portable runs.

The two-task SMT row model independently proved all four admitted join
kinds with broadcast and with each of two aligned hash functions at two
rows per table. Reversing the broadcast for a left join, misaligning hash
functions, and hashing only one side each produced a counterexample.
Mutations of the recaptured plans yielded 16 concrete sort counterexamples
and six join counterexamples. Ten other join mutations failed type validation.

Of the 62 affected comparisons still open at 10¹⁸, 43 contain null-equal
keys whose block-hash implementation has not been selected. Eleven need
additional evaluation semantics, four have duplicate native row fields,
three have unresolved sort ties, and one reaches the construction limit.
All 886 benchmark stage verdicts and all 386 whole-query endpoint verdicts
matched the previous run. The three stage counterexamples remain TPC-DS Q6,
Q14's second result and Q54 at filter pushdown.

### Null-equal keys in CBO join plans

The effective block-hash setting was enabled in all 359 archives that
contained an unstaged join algorithm. Removing that one setting reproduced
all 842 previous archive objects from 421 boundary positions across 64
queries. All transformation histories matched.

The offline verifier proved all 43 previously unresolved null-equal join
comparisons at both bounds. Each compared different native plans. Of the
43 changes, 25 were CBO optimizations and 18 were pruning events. All used
logical bag congruence. A separate portable run reproduced all 43 at
10¹⁸ rows per table with matching input, verifier and solver digests.
Median time per proof, including process startup, was 1.23 seconds.

| Maximum rows per table | Bounded proofs out of 1,727 | Unsupported | Inconclusive |
|---:|---:|---:|---:|
| 2 | 1,600 | 111 | 16 |
| 10¹⁸ | 1,491 | 236 | 0 |

The two-task SMT model proved the 12 nullable-key routing controls with
per-key NULL matching. All three broken routing controls produced
counterexamples. Disabling NULL matching on one selected join key in each
of 22 distinct native queries produced four counterexamples at two rows per
table and 18 bounded proofs. The four witnesses were in mutations of
`Decorrelation-25`, `-43`, `-44` and `-54`. Both execution tests for
`DecorrelationEqualNullsJoinKeys` passed. The 886 benchmark stage results
and 386 whole-query endpoint results matched the preceding run.

Nine additional SQL queries crossed EXISTS, NOT EXISTS and correlated MAX
with three predicates. The predicates used a coalesced nullable key and a
second equality, a nullable string under OR, and a nullable integer under
OR with an outer-dependent range. The verifier proved 178 of 184 logical
rule comparisons at two rows and 171 at 10¹⁸, including all six CBO events
at both bounds. It proved six of the nine whole queries at two rows and
two at 10¹⁸. The three MAX endpoints exposed a limitation in the verifier's
correlated scalar predicate model. Four other endpoints reached the row
construction limit at the larger bound. These generated inputs yielded no
optimizer counterexamples.

### Correlated predicates over distinct parameter tuples

The nine generated queries above all proved at 10¹⁸ rows per table using
their saved native Initial and Final plans. Fresh verifier processes
reproduced the nine proofs in a median of 0.78 seconds including startup.
The row-level SMT encoding independently proved every endpoint with one and
two rows per table. In nine negative controls the final plan stayed fixed
while the initial correlation predicate changed. The mutations switched
equality to inequality, OR to AND, or a strict range to an inclusive range.
Each produced a witness with one row in each input table.

| Comparison set | Total | Proofs at two rows | Proofs at 10¹⁸ rows |
|---|---:|---:|---:|
| Generated logical rule boundaries | 184 | 184 | 178 |
| Individual rule corpus | 1,727 | 1,606 | 1,496 |
| Benchmark stages | 886 | 847 | 745 |

The six remaining large-bound generated comparisons cover scalar subplan
inlining and pushing a dependent join through an aggregate, in the three
MAX queries. In the individual-rule corpus, 105 were unsupported and 16
inconclusive at two rows. At the large bound, 231 were unsupported.
The portable runner reproduced the 18 newly proved individual and
generated rule pairs at their largest newly proved bound with matching
input, verifier and solver digests.

TPC-DS Q45 gained a large-bound stage proof for `Inline in/exists subplans`.
Its standalone portable replay took 1.02 seconds at 10¹⁸. The three
previously reproduced TPC-DS filter-pushdown counterexamples persisted.
The 386 original whole-query endpoint results matched the previous run,
including 372 proofs at one million rows and 364 at 10¹⁸. All checks
in this comparison used saved native plans.

### Dependent joins and computed aggregate arguments

The verifier proved all 184 rule comparisons from the nine generated queries
at both two and 10¹⁸ rows per table. The six additional large-bound proofs
cover scalar inlining and pushing a dependent join through an aggregate for
each of the three MAX queries. With structural shortcuts disabled, row-level
SMT independently proved all six at one row. At two rows it proved one and
returned UNKNOWN on five with a 45-second solver budget. Changing a comparison or
Boolean operator in each of the six captured after-plans produced six
counterexamples with one row in each input table.

| Comparison set | Total | Proofs at two rows | Proofs at 10¹⁸ rows |
|---|---:|---:|---:|
| Generated logical rule boundaries | 184 | 184 | 184 |
| Individual rule corpus | 1,727 | 1,608 | 1,510 |
| Additional whole queries from the rule corpus | 88 | 54 | 34 |

Twelve individual rule comparisons gained a large-bound proof by grouping
the body of a dependent join. Two more gained proofs at both bounds by
preserving bound values in aggregate arguments. These were the first two
comparisons of `Decorrelation-04`, which computes `MAX(t2.c - t1.b)`.
Its full Initial-to-Final plan proved at 10¹⁸. Row-level SMT independently
proved the whole query at one and two rows. Replacing subtraction with
addition in the Initial produced a one-row witness. The portable runner
reproduced all 20 new large-bound rule proofs, including the generated
cases, with matching input, verifier and solver digests. Median runtime
was 0.92 seconds per pair including process startup.

Of the 88 additional whole queries, 66 proved at one row. At two rows,
22 were unsupported and 12 remained inconclusive after retries with a
45-second solver budget. No original query in that set produced a
counterexample. The 886 benchmark stages retained 847 proofs at two rows
and 745 at 10¹⁸, with the three previously recorded TPC-DS counterexamples.
The 386 original whole-query endpoints retained 372 proofs at one million
rows and 364 at 10¹⁸. All runs used the saved captures.

### Row-valued correlated scalar subqueries

Seven captured scalar subqueries (Decorrelation-23, 60, 63, 64, 67, 68
and 69) passed the first logical rule comparison at 10¹⁸ rows per table.
The row interpreter evaluates the body for each occurrence of an outer
row. An empty body produces NULL, one row supplies its value, and two
rows cause a cardinality error even when their values agree. Tests cover
independent choices between tied inner rows on duplicate outer rows and
a choice shared by two references inside a single invocation.

For Decorrelation-23 and 60, the captured key establishes at most one
match per parameter tuple. Both full Initial-to-Final comparisons proved
at 10¹⁸ in fresh verifier processes. Independent row-level tests cover
composite keys, a missing key component, and nullable keys compared with
NULL-safe equality. Seven mutations of captured inputs changed equality,
removed an offset, or changed LIMIT 1 to LIMIT 0. Each yielded a
counterexample with one row per input table.

| Saved native comparisons | Total | Proofs at two rows per table | Proofs at 10¹⁸ rows per table |
|---|---:|---:|---:|
| Individual rule comparisons | 1,727 | 1,619 | 1,528 |
| Additional whole-query Initial-to-Final comparisons | 88 | 56 | 36 |
| Initial to last logical rule, single result roots in those 88 queries | 86 | 64 | 35 |
| Generated rule comparisons | 184 | 184 | 184 |
| Generated whole queries | 9 | 9 | 9 |

At two rows, 89 individual rules remained unsupported and 19 returned
UNKNOWN. Of the 88 additional whole queries, 71 proved at one row. At two
rows, 17 were unsupported and 15 remained inconclusive after retries.
Decorrelation-63 and 64 still lack the task-local ordering contract for a
staged ROW_NUMBER in their Final plans. Among the 86 comparisons ending
at the last logical rule, 21 were unsupported at two rows and one
(Decorrelation-66) remained inconclusive with a 90-second solver budget.

The 886 benchmark stages retained 847 proofs at two rows and 745 at
10¹⁸. The same three TPC-DS filter-pushdown stages (Q6, Q14's second
result and Q54) produced counterexamples. All 386 benchmark whole-query
comparisons retained their previous verdicts and native input digests at
one million and 10¹⁸ rows. The large-bound individual rule count rose by
18, all through structural proofs. The portable runner reproduced those
18 proofs with matching input, verifier and solver digests. Median runtime
was 1.69 seconds per pair including process startup.

### Correlated IN and EXISTS over a complete logical body

The 22 individual comparisons previously blocked on correlated IN or EXISTS
now prove at both two and 10¹⁸ rows per table. They come from
Decorrelation-07, 08, 11, 22, 58, 62 and 65. Seven comparisons inline the
Boolean subquery into a semijoin over distinct outer parameter tuples.
An eighth inlines a scalar subquery inside Decorrelation-65's IN body.
That proof checks the IN consumer and compares the nested relations for
arbitrary typed outer parameters. The portable runner reproduced all 22
large-bound proofs with matching input, verifier and solver digests. The
median runtime per comparison including process startup was 1.74 seconds.

For those eight inlining rewrites, row-level SMT with structural proofs
disabled independently proved all eight at one row per table and six at
two. Decorrelation-58 and 62 returned UNKNOWN with a 25-second budget
at two rows. Changing a comparison inside the before-plan produced a
counterexample for each rewrite with at most one row per table. Eight
additional positive controls changed the same predicate on both sides.
Each proved at 10¹⁸ and independently by row-level SMT at one row.
The regression tests also compare outcome sets on duplicate outer rows
when LIMIT can choose a different inner row on each invocation.

| Saved native comparisons | Total | Proofs at two rows per table | Proofs at 10¹⁸ rows per table |
|---|---:|---:|---:|
| Individual rule comparisons | 1,727 | 1,641 | 1,550 |
| Additional whole-query Initial-to-Final comparisons | 88 | 62 | 36 |
| Initial to last logical rule, single result roots in those 88 queries | 86 | 69 | 35 |
| Generated rule comparisons | 184 | 184 | 184 |
| Generated whole queries | 9 | 9 | 9 |

At two rows, 67 individual rule comparisons remained unsupported and 19
were inconclusive. The 88 additional whole queries yielded 77 proofs at
one row. Six gained a full two-row proof. At two rows, 11 were unsupported
and 15 remained inconclusive. Decorrelation-62 still requires task-local
ordering for a staged ROW_NUMBER in its Final plan. Its individual
Boolean inlining rule proved at 10¹⁸.

The 886 benchmark stages retained 847 proofs at two rows, 761 at one
million and 745 at 10¹⁸. The three known TPC-DS filter-pushdown
counterexamples in Q6, Q14's second result and Q54 reproduced. The 386
benchmark whole queries retained their native input digests and verdicts,
including 372 proofs at one million and 364 at 10¹⁸. All checks used saved
native plans.

### Logical TopSort and local limits on UNION ALL

The native stage replay compared the same 886 pairs with the same observation
plans as the preceding run. All 12 previously inconclusive TPC-DS comparisons
in Logical rewrites II now prove at both two and 10¹⁸ rows per table. Q6,
Q14's second result, Q17, Q54, Q58 and Q84 replace a full sort followed by
LIMIT with a single TopSort. Q5, Q14's first result, Q18, Q22, Q77 and Q80
also add TopSort to three or five arms of an unordered UNION ALL.

A global top K can keep any legal order among tied rows. Restrict such an
order to each arm and every occurrence in the global prefix is among that
arm's first K. Conversely, each discarded row can follow K retained local
predecessors under the same ordering. The verifier checks this property
using the arm's positional mapping for every key, direction, NULL placement
and comparison mode. The results include Q22's binary64 comparison. Separate
consumers of an arm or its union can observe the truncation, so only private
uses qualify. The counted uses include repeated input ports of one union.

| Saved stage comparisons | Total | Proofs at two rows per table | Proofs at one million | Proofs at 10¹⁸ |
|---|---:|---:|---:|---:|
| TPC-DS | 649 | 622 (+12) | 562 (+21) | 551 (+24) |
| TPC-DS, TPC-H and ClickBench combined | 886 | 859 (+12) | 784 (+23) | 772 (+27) |

The other three new proofs at 10¹⁸ are ClickBench Q10, Q23 and Q28. All 27
reproduced in independent offline runner processes with matching native input,
verifier and solver digests. Median wall time including startup was 2.24
seconds. Direct one-row SMT comparisons with structural proofs disabled
proved six of the 12 TPC-DS comparisons. Four timed out with a 16-second
solver budget, Q84 reached a text
domain exclusion and Q14's first result exceeded the kernel's 256-outcome
construction budget.

Flipping the first key's direction in the rewritten plan made all 12
structural proofs decline. At two rows per table, the modified Q54 yielded
a counterexample. The other 11 changes were inconclusive. In six additional
positive controls the direction changed consistently in the original global
sort, the rewritten global top and every truncated arm. All six proved at
10¹⁸. Small regression plans also compare the structural result with row SMT
on nullable and tied keys, altered local limits, wrong keys and shared consumers.
An independent finite enumeration matched all 174,240 global and locally
truncated prefix languages on two bags of up to three rows each. Its
seven distinguishable payloads included tied NULLs, signed zeroes and NaNs.
It covered K of zero, one and two, ascending and descending order, both NULL
placements and local caps of K or K+1.

The three original TPC-DS success-versus-error witnesses in Push filters
before inlining reproduced. Stage proofs and witnesses describe their
specific boundaries. The 386 whole-query comparisons retained all their
verdicts, including 364 proofs at 10¹⁸. The additional 88 whole queries,
1,727 individual rule comparisons, 184 generated rule comparisons and nine
generated whole queries also retained their prior verdicts at two and 10¹⁸
rows per table. Of the 24 TPC-DS stage comparisons still inconclusive at
two rows, eight expand shared subtrees, six inline scalar or Boolean
subplans, five are in Logical rewrites I, four push filters before inlining
and one decorrelates a subquery.

### Expansion of shared logical subtrees

All eight remaining two-row TPC-DS checks at Expand shared subtrees now
prove. They are Q5, Q6, both Q14 results, Q18, Q22, Q77 and Q80.
The verifier aligns consumer ports across the two captured graphs and makes
copies from the original typed plan. It checks which computations those
copies can repeat, which callers can observe their encounter order, and
whether they match the rewritten program. A checked expression can appear
twice when each copy still sees the same rows and errors. A shared tied
LIMIT must keep its single choice across uses. A Decimal SUM needs enough
headroom for every partial sum, including in groups formed after joins.

| Saved stage comparisons | Total | Proofs at two rows per table | Proofs at one million | Proofs at 10¹⁸ |
|---|---:|---:|---:|---:|
| TPC-DS | 649 | 630 (+8) | 574 (+12) | 561 (+10) |
| TPC-DS, TPC-H and ClickBench combined | 886 | 867 (+8) | 797 (+13) | 783 (+11) |

ClickBench Q23 accounts for the additional large-bound gain. The three
original TPC-DS success-versus-error witnesses reproduced. All previously
proved stages, benchmark endpoints, individual rules and generated cases
retained their verdicts with the same native inputs. Of the 16 remaining
two-row stage checks, six inline scalar or Boolean subplans, five are in
Logical rewrites I, four push filters before inlining and one decorrelates.

At its highest successful tested bound, each of the 15 stages using the new
proof reproduced in a fresh offline runner process. Eleven proved at 10¹⁸,
two at one million and two at two rows per table. Median wall time including
startup was 3.84 seconds. For the eight formerly inconclusive stages, a
separate alternating run on one CPU compared revision `7ee90e5d1ce` with
`496a4a7323f`. With a 2.5-second solver budget and a 10-second construction
budget, the median fell from 11.45 seconds (eight UNKNOWN) to 3.08 seconds
(eight proofs). An independent one-row SMT comparison with structural
proofs disabled proved Q6, Q14's second result and Q22. The remaining five
hit solver, construction or outcome-count limits.

Changing one comparison in one executable Filter in each of the 15
expanded plans withdrew all 15 structural proofs. The row solver found
single-row-per-table witnesses for the modified Q18 and Q28, and a
two-row-per-table witness for the modified second result of Q14. These
are deliberate mutations. Changing corresponding filter comparisons on
both sides gave 15 positive controls, all of which proved at the same
bound as the original pair. The regression tests also check NULL join keys,
a throwing semi-join key, Decimal headroom, and independent choices of tied
rows against the row solver. A 40-level shared UNION ALL regression exercises
the public proof entry point on a graph with trillions of input paths.

### A membership probe inside a correlated scalar subquery

In `Decorrelation-13.sql`, each outer row asks a scalar subquery for a MAX.
An IN predicate inside that subquery looks up a column of the current
inner row. The verifier now admits a leaf IN or EXISTS in this position
when its input bag is deterministic and independent of both enclosing
rows. The lookup and the correlation predicate still use the immediate
consumer's fields. Regression tests exercise duplicate keys, NULLs,
empty inputs, per-row scalar cardinality errors and the cumulative
bound on probe work across scalar invocations.

The two previously unsupported rule comparisons now prove. Prune unused
definitions proves at 10¹⁸ rows per table. Inline scalar subplan, the
initial-to-last-logical pair and the complete buffered endpoint all prove
at two rows per table. The latter three checks still exceed construction
limits at 10¹⁸. Fresh offline receipts reproduced both rule proofs and the
last-logical proof at their respective bounds.

| Saved comparisons | Total | Proofs at two rows per table | Proofs at 10¹⁸ |
|---|---:|---:|---:|
| Individual rules | 1,727 | 1,643 (+2) | 1,551 (+1) |
| Supplementary complete endpoints | 88 | 63 (+1) | 36 |
| Supplementary initial-to-last-logical pairs | 86 | 70 (+1) | 35 |

The benchmark stage and endpoint counts and the generated-query verdicts
were unchanged. All three original TPC-DS witnesses reproduced. Changing
the nested probe's `<=` to `>` on one side of either rule comparison gave
a new **synthetic** counterexample with one row in each of the three tables.
The mutation was checked after lowering to affect exactly the probe
predicate. Both witnesses reproduced in fresh runner processes. The row
values agree in both witnesses. On the referenced fields, `t1(a,c)=(0,0)`,
`t2(a,b,c)=(0,0,-1)` and `t3(a,b)=(1,0)`. The original nested predicate
rejects the t3 row, so MAX returns NULL and the query returns no rows.
The altered comparison admits the t3 row, so MAX returns −1 and the
query returns a single 0. Applying
the same mutation on both sides proved at the original bounds through the
native CLI. With structural proofs disabled, the one-row solver proved
both original pairs. At two rows the isolated row encoding timed out for
scalar inlining on both original and matched-mutant inputs.

### Scalar inlining over distinct outer parameter tuples

The saved Inline scalar subplan rule now proves at 10¹⁸ rows per table for
`Decorrelation-{02,13,24,26,27,47,48}.sql`. The TPC-DS Q41 Inline scalar
subplans stage also proves at one million and at 10¹⁸ rows per table. Q41
was already provable at two rows. All eight large-bound proofs reproduced
in fresh offline processes. Median wall time including startup was 0.87 s.

| Captured comparisons | Total | Proofs at two rows per table | Proofs at 10¹⁸ |
|---|---:|---:|---:|
| Individual rules | 1,727 | 1,643 | 1,558 (+7) |
| TPC-DS stages | 649 | 630 | 562 (+1) |
| TPC-DS, TPC-H and ClickBench stages | 886 | 867 | 784 (+1) |

The verifier constructs a distinct domain from the original consumer's
actual input. It checks that repeated invocations on a tuple give the
same result and that each invocation returns at most one row. A left join
then preserves multiplicity, including the NULL result of a scalar with
zero rows. The comparison with the captured rewrite includes all join keys,
the scalar body, its nested probes and the operators consuming the value.

Five of the eight rewritten joins exposed an alternative outer column of
the same physical type. Changing only that join key withdrew all five
large-bound proofs. The row solver found one-row-per-table witnesses for
the deliberate mutations of Q41 and Decorrelation-02, -13 and -27.
The altered -26 still proved at two rows. Independent kernel tests cover
a missing DISTINCT, a NULL key that loses its match, and a missing scalar
row. Decimal(34,2) SUM checks pass at ten rows and withhold the certificate
at eleven. A separate verifier regression reproduces an exception on the
previous revision when examining Double-input variance in a shared subtree.
The verifier now declines that integer magnitude argument for Double.

All earlier proofs and all three TPC-DS witnesses reproduced. The sparse
two-row checks of scalar inlining for Q6, Q14's second result, Q54 and Q58
still reach a cardinality guard where the verifier cannot establish totality.
The mutation witnesses above are separate from those original captures.

### Composing checks of archived logical intermediates

The initial-to-last-logical pair for `Decorrelation-58.sql` reaches the
4,096-candidate construction ceiling at 10¹⁸ rows per table. Eleven saved
intermediates connect the same native endpoints. All twelve adjacent
comparisons prove sequence equivalence at 10¹⁸ under the original Initial
observation. Replaying all twelve through the native CLI took 0.24 s in
one invocation. A separately launched portable runner reproduced the chain.

The native pair CLI accepts repeatable `--via PLAN` arguments. It attempts
the direct proof first. When that is inconclusive, a universal proof on
every link establishes equality of the endpoint observations. The checks
pin the actual before, after and observation bytes, a common row and value
domain, and consistent query-parameter declarations across the entire path.
A failure on one link cannot supply an endpoint counterexample. In a native
negative control, changing a filter in the first intermediate produced
a concrete one-row-per-table mismatch on that edge. The 10¹⁸ endpoint
comparison through the altered plan remained inconclusive.

Of the 86 supplementary initial-to-last-logical comparisons, 35 prove
directly at 10¹⁸ and 36 prove with saved intermediates. Of the 51 direct
misses, 47 returned digests for all three native inputs. In this archive,
searching those 47 cases and testing 744 additional pairs between already
proved portions of a path found only the Decorrelation-58 composition.
The 386 complete benchmark endpoints were a separate replay, with 364
direct proofs at 10¹⁸.

For the eight scalar-inlining gains above, an alternating single-CPU run
at two rows compared revision `4411736848b` with the new prover. All 32
fresh processes proved, with two repetitions per revision and case.
Median wall time including startup was 0.81 s before and 0.76 s after.
TPC-DS Q41 went from 1.31 s to 0.81 s. In the deliberate Q41 mutation,
the changed join uses the product name to look up a count grouped by
manufacturer. The one-item witness matches the original manufacturer key
and loses its match on the altered key.

### Closed scalar demand, duplicate reductions and common output expressions

TPC-DS Q58's filter pushdown proves at 10¹⁸ rows per table even when the date
lookup can return multiple rows. For each of its three scalar calls the
verifier matches the closed lookup bag, the input bag of the filter
that invokes the scalar, and its typed predicate with conditional arms and
operand order intact. A multirow lookup raises a local error when that
filter receives a row. Its enclosing uncorrelated IN inherits the error even
when the main sales input is empty. The successful cases retain the exact
selected field, including NULL on an empty lookup. This comparison checks
the whole result and its errors. Proving an independent cardinality bound
still requires the ordinary total algebra.

TPC-DS Q17's first logical rewrite replaces duplicate AVG and STDDEV_SAMP
outputs with references to one result of each reduction. Within one logical
group the accumulators consume the same rows in the same order, including
when binary64 arithmetic rounds. Matching their inputs, types, states and
functions proves the rewrite at 10¹⁸. ClickBench Q28 also proves at that
bound after eliminating a duplicate COUNT. The test for Q17's rule pairs
the reductions structurally and separately checks their outputs with row
SMT at one row and at two rows with a constant non-NULL input domain.

TPC-DS Q84's filter pushdown computes the same formatted name after different
joins. The verifier compares the complete typed bag entering the common
rowwise Maps. At ten rows per base table, catalog keys bound the join result
at 100 rows, all of which fit the terminal LIMIT. The unrestricted string
columns are allowed to overflow on the same eligible inputs on both sides.
At eleven rows the bound can exceed 100. The native pair returns UNKNOWN
because a text result may exceed the size limit. These counts apply to the
saved logical stage pair. The separately traced endpoint has different
evaluation sites for the name.

The two-row replay retained the success-versus-error witnesses in Q6, Q14's
second result and Q54. They all occur during filter pushdown. The 184 saved
generated rule pairs and nine generated endpoints also retained their proofs
at two and 10¹⁸ rows.

For the first SQL result of Q14, revisiting shared subqueries exceeded the
bag proof's work limit. Direct column renames on an unordered input can
reuse their name mappings. Every visit to the base relation still binds
fresh row occurrences, including repeated ports of the same UNION ALL.
This proves Q14's filter pushdown, scalar inlining and IN/EXISTS inlining
stages at 10¹⁸. Q14's second SQL result retains its filter-pushdown witness.

| Saved stage comparisons | Total | Proofs at two rows per table | At one million | At 10¹⁸ |
|---|---:|---:|---:|---:|
| TPC-DS | 649 | 634 | 580 | 567 |
| TPC-DS, TPC-H and ClickBench | 886 | 871 | 803 | 790 |

The 386 whole-query comparisons retained 364 proofs at 10¹⁸. Across
1,727 supplementary individual rule applications, 1,643 proved at two
rows and 1,558 at 10¹⁸. In 20 alternating single-CPU CLI runs at two rows,
Q14's first-result filter pushdown went from UNKNOWN in 5.02 seconds to a
proof in 2.10 seconds. Q58's filter pushdown went from UNKNOWN in 3.97
seconds to a proof in 1.15 seconds. These are medians of two fresh processes
per case and revision with a 2.5-second solver budget.

Thirty generated pairs varied an outer membership filter and its nested
closed scalar call. Twelve equivalent pairs proved at 10¹⁸ and also proved
with structural certificates disabled at two rows. Twelve deliberate changes
produced a two-row-bound SMT witness. In the remaining six, reversing
conjunct order at the scalar call preserved results in the eager row model.
The shared-error certificate declined each one because native evaluation can
short circuit a predicate.

Eleven of the twelve remaining two-row benchmark stage gaps report a
reachable scalar cardinality guard. The twelfth concerns the visitation
order of integral AVG in Q17's filter pushdown. As a diagnostic, replacing
potentially multirow closed scalars with keyless MIN and removing the native
count guards made seven of the eleven pairs admit a structural proof at
10¹⁸. Those seven comparisons cover modified plans. Their original
success-versus-error obligations remain open.

### Grouped lookups over the original scalar parameter domain

The Decorrelation stage of TPC-DS Q6 proves at two, one million and
10¹⁸ rows per table. Its incoming plan computes the average item price
separately for every category supplied by the outer query. The next
plan groups items once and looks up the average by category. The verifier
retains the original outer relation and its shared date scalar, including
the cardinality check. The same SQL query still has a success-versus-error
witness at the earlier filter-pushdown stage.

The proof checks which inner key determines each bound parameter on
every arm of the filter. It retains the full predicate, checks aggregate
visitation independence even for groups no outer row requests, and
restores one result per outer row. COUNT on an empty group returns zero.
An empty AVG returns NULL. For Q6, the Decimal(7,2) inputs fit the
Decimal(35,2) accumulator throughout the stated bounds. The same proof
covers TPC-H Q2's correlated minimum supply cost at 10¹⁸.

Two-row SMT checks with the structural proofs disabled cover duplicate
outer rows and nullable two-column keys with ordinary and null-safe
equality. Dropping a lookup key, changing whether NULL matches, and
returning one for an empty count each produced a counterexample. A
separate nullable-string example checks errors in the parameter domain.
Suppressing its failing row produced a one-row-bound witness.

At 2⁶⁴−1 rows per table, the verifier still certifies the Q6 pair. At
2⁶⁴, its Decimal AVG could wrap the Uint64 count and the verifier declines
that proof. Q2's MIN still proves at the larger bound. In alternating
single-CPU runs with two rows per table, Q6 went from UNKNOWN in 1.60 s
to a proof in 1.04 s. Q2 went from a 2.13 s row-SMT proof to a 0.93 s
structural proof. Times include process startup and are medians of two
runs per case and revision.

With explicit calendar assumptions, the ten remaining scalar-guard stage
pairs all proved on the original plans at two rows per table. Q6 and Q54
used the dependency `d_year,d_moy → d_month_seq`, and Q14's second result
used `d_year,d_moy,d_dom → d_date_sk`. For Q58 this check bounded the
date table at one row. With the same restrictions and 10¹⁸ as the default
bound, all three Q14 and three Q58 stages proved, as did Q6's first
logical rewrite. Q6's scalar inlining and Q54's scalar inlining and
first logical rewrite still exceeded the explicit construction budget.
The unrestricted benchmark totals exclude all ten conditional checks.

### Moving expressions across a self-join and parsing dates in a pushed filter

TPC-DS Q47 and Q57 both move rank arithmetic onto one input of a self-join
in the **Push map elements** stage. The verifier tracks which join input
supplies each operand. A total expression can move through a join on a side
whose values the join preserves. Two ports of the same producer still denote
independently selected rows. In a two-row SMT check, moving an expression
to the wrong port changed the result. Computing a constant or a COALESCE
default on the null-extended side of an outer join also changed the result.
The original Q47 and Q57 stages now prove at 10¹⁸ rows per table, taking
1.23 and 1.19 seconds respectively in fresh single-CPU CLI processes
(median of two runs per case). Both already proved at one million rows.

The supplementary query `UdfConstantFold-03.sql` compares a Date column
with a parsed calendar date. The adapter checks the typed Parse factory
and MakeDate call in both the YQL predicate and the pushed column-store
kernel. It evaluates constant numeric year/month/day formats and represents
a symbolic input string with a shared nullable function of the format and
text. All twelve captured rule pairs, the initial-to-last-logical pair
and the initial-to-final pair now prove at 10¹⁸. Changing the original
predicate's date from 2023-10-20 to 2023-10-21 produced a concrete witness
with one input row dated 2023-10-20.

Of the 886 benchmark stages, 872 prove at two rows per table, 805 at one
million and 794 at 10¹⁸. The three unrestricted TPC-DS filter-pushdown
witnesses still reproduce. At 10¹⁸, 364 of 386 benchmark initial-to-final
captures and 36 of 86 supplementary initial-to-last-logical captures prove.
All 22 open benchmark endpoints and 36 of the 50 open supplementary logical
endpoints reach the 4,096-candidate construction limit. Ten more of the
latter stop at a cardinality guard or a window whose evaluation across an
unstaged join needs a proof. The two endpoint sets cover different queries.

### Whole-plan proofs for projected IN, EXISTS and keyed scalar lookups

A correlated IN can see a different set of values for each outer row.
The membership proof evaluates the original predicate and element on the
distinct parameter tuples that actually occur. It reattaches the result to
every original occurrence, including duplicates. A match takes precedence
over a NULL on the right. A NULL lookup in an empty set yields FALSE.
For nullable membership the proof bounds the size of the inner input so
the Uint64 counts used to distinguish NULLs and empty sets remain exact.

On the saved native pairs for SubqueryInProjection-03 and Decorrelation-18
the proof succeeds through 2⁶⁴−1 rows per table. At 2⁶⁴ it succeeds if
only the inner table is capped at 2⁶⁴−1. Without that cap the verdict is
inconclusive. Projected EXISTS in SubqueryInProjection-08 needs no count
and proves at 2⁶⁴ without a separate inner cap. For Decorrelation-23 and
Decorrelation-60, catalog keys establish that each group feeding the
scalar check contains at most one row, even across a change in join order.

| Supplementary comparisons | Through two rows per table | Through 10¹⁸ rows per table |
|---|---:|---:|
| Individual rule pairs | 1,660 / 1,727 | 1,597 / 1,727 |
| Initial to last logical, direct | 76 / 86 | 57 / 86 |
| Initial to final, direct | 73 / 88 | 57 / 88 |

Against revision `f5184b9476c`, this adds 21 direct initial-to-last-logical
proofs and 20 initial-to-final proofs at 10¹⁸. With saved intermediates,
Decorrelation-58 brings the logical total to 58 of 86. Of the 29 direct
misses, 20 hit the candidate construction limit, five need an evaluation
proof across a change of join order, three stop at a type or row annotation,
and one lacks a sort determining the visible result. Inlining IN/EXISTS
remains the first open link in nine of the 28 unfinished chains.

All 886 changed benchmark stages retained their previous verdicts. At
10¹⁸, 794 prove, three give success-versus-error witnesses and 89 remain
open. Of the 76 open TPC-DS stages, 24 push filters before inlining and
12 expand aggregation. The separate 386 benchmark initial-to-final
captures retained 364 proofs. All 184 generated rule pairs and nine
generated endpoints retained their proofs at both bounds.

With structural proofs disabled, Z3 proved 36 generated membership
comparisons through two rows per table. These varied integer and string
keys, correlations, optionality and whether the result was filtered or
returned. Changing the hit marker from TRUE to FALSE produced a witness
in every case. In a separate mutation of the actual SubqueryInProjection-03
capture, ordinary equality in place of null-safe equality on the lookup
key changed a returned NULL to FALSE with one row in each table. This was
an intentional change to the captured plan.

For SubqueryInProjection-03 at two rows per table, the median fresh CLI
time fell from 1.37 s to 0.81 s. At 10¹⁸, the previously inconclusive pair
proved in 0.85 s. Measurements include process startup with one CPU and
two runs per revision and case in alternating revision order.

### Independent Boolean subqueries and EXISTS implemented with a prefix count

Each SQL Boolean subquery at a common consumer can be inlined separately
when the sibling calls are total and their inputs repeatable. A projected
nullable IN retains its own NULL evidence. A positive IN filter can use a
semijoin even on nullable inputs. A correlated lookup matches its parameter
tuple null-safely where necessary and uses ordinary SQL equality on the
selected value. For a closed EXISTS, counting a required field in a
positive prefix tests whether the input has any row. The count itself
still depends on the prefix size. An offset or a nullable counted field
can change the result of the existence test.

At 10¹⁸ rows per table, the supplementary archive now has 1,609 of 1,727
individual rule proofs, 60 of 86 direct initial-to-last-logical proofs
and 59 of 88 initial-to-final proofs. Decorrelation-36 and
SubqueryInProjection-07 gained both whole-plan proofs.
SubqueryInProjection-10 gained a direct logical proof. With saved
intermediates the logical total is 62, including Decorrelation-50.
The 886 benchmark stages retained 794 proofs at 10¹⁸ and 872 at two
rows. TPC-DS Q6, Q14's second result and Q54 retained their three
success-versus-error witnesses. All 386 benchmark initial-to-final
captures retained their previous verdicts.

In 36 generated comparisons with two or three simultaneous IN calls,
raw row SMT proved every original. Replacing the last subquery's table
with its neighbor's yielded a counterexample in every case. The checks
covered projected and filtered results, correlated and closed calls,
nullable and required integer and string keys, with one row per table in
32 cases and two rows in four cases. In a separate intentional mutation
of SubqueryInProjection-10, adding OFFSET 1 to the first EXISTS prefix
changed (0, TRUE, FALSE) to (0, FALSE, FALSE) with t1.a = 0 and t3.a = 6.

The three new direct logical proofs took 0.73–0.86 seconds at two rows
and 0.76–0.89 seconds at 10¹⁸, including startup. At two rows the
previous row-SMT proofs took 0.81–0.88 seconds. Timings are medians of
two fresh CLI processes per revision and case, pinned to the same CPU.

### TPC-DS subquery inlining beneath split aggregation

Q16 and Q94 replace EXISTS and NOT EXISTS filters with joins. Q95 has two
IN filters. At this stage the verifier proves that the filters and joins
produce the same typed rows with the same multiplicities. Every use of
these rows feeds a scalar aggregate, including a branch that first groups
the order numbers for COUNT DISTINCT. Once each branch produces its
order-independent result, the verifier compares the shared inputs, union,
final sums, sort and limit around those results.

All three native stage pairs prove through 10²⁸ rows per table. Their
Decimal(7,2) inputs are summed in Decimal(35,2). With the uniform bound
set to floor((10³⁵−1) / (10⁷−1)), all three still prove. Adding one to
that bound makes each check inconclusive. At a default of 10²⁹ rows,
capping just catalog_sales in Q16 or web_sales in Q94 and Q95 at 10²⁸
restores the proof. These checks reason about the maximum finite sum
in each group without allocating symbolic rows up to that maximum.

Across 886 changed benchmark stages, 808 now prove at one million rows
per table and 797 at 10¹⁸. TPC-DS accounts for all three gains, reaching
573 proofs of 649 stages at 10¹⁸, plus the original three counterexamples.
The complete benchmark endpoints retained 364 of 386 proofs at 10¹⁸.
For these three stages the new two-row proofs took 1.06–1.11 seconds,
compared with 1.24–1.26 seconds for explicit row SMT. The 10¹⁸-row
proofs took 1.10–1.22 seconds. Each time is the median of two fresh CLI
processes per revision and case on one CPU.

With the structural proofs disabled, Z3 verified 24 generated inputs at
two rows per table. They varied the key type, nullability, DISTINCT and
the number of aggregate branches sharing the filter. Switching the
semijoin to an antijoin produced a witness in all 24. Adding a LIMIT
before the last branch's aggregate prevented use of the compositional
proof in all 24. In a separate intentional change to the native Q16
stage, replacing the terminal LIMIT 100 with LIMIT 0 was observable even
with every source table empty. The original aggregation returned one row
with COUNT 0 and two NULL sums. The altered plan returned zero rows.

### Whole-partition Decimal windows in TPC-DS and generated SQL

The aggregation expansion in Q12, Q20 and Q98 replaces a partition SUM
with a grouped lookup. Q47, Q53, Q57, Q63 and Q89 do the same for AVG.
All eight native stage pairs now prove through 10¹⁸ rows per table. In
these plans the three SUM proofs reach 10,000,001,000,000,100,000,010,000,001
rows per table. Each AVG proof reaches 2⁶⁴ − 1. The next row exceeds the
finite-sum or count bound used by that proof. At two rows the median
fresh-process time on one CPU fell from 1.80 to 1.08 seconds for Q12,
and from 6.41 to 2.25 seconds for Q47. Each median uses two runs.

Across 886 benchmark stages, 816 prove at one million rows per table
and 805 at 10¹⁸, eight more than the previous sweep at each bound.
TPC-DS has 581 proved stages, 65 open stages and three witnessed
success-versus-error differences at 10¹⁸. The largest open family has
24 filter-pushdown stages before subquery inlining. The complete
benchmark comparison still proves 364 of 386 initial-to-final captures
at 10¹⁸.

Independent two-row SMT proved 42 generated window expansions across
different key counts, Decimal scales and nullability. It found witnesses
for all 42 changes of aggregate argument and all 42 changes to the grouping
or join keys. In a separate intentional mutation of the native Q53 stage,
ordinary equality replaced the null-safe comparison on a nullable key.
One item with a NULL manufacturer, one store, two dates and two sales
suffice. Both shipped plans return two rows with quarterly mean 0.21 and
quarterly totals −0.01 and 0.43. The mutated plan returns zero rows.

Twelve fresh SQL queries crossed SUM and AVG, required and nullable
Decimal(9,3) arguments, and global, composite or primary-key partitions.
At 10¹⁸ all twelve expansion stages, all twelve initial-to-expansion
comparisons and all twelve initial-to-final physical plans prove offline.
At 10³⁰, all six SUMs and the two primary-key AVG queries prove. The
other four AVG queries can exceed the Uint64 count bound. These twelve
queries are separate from the 386 benchmark captures.
With the structural proofs disabled, explicit two-row SMT also verified
all twelve physical endpoints and ten expansion stages. The two
composite-key AVG stages verified at one row and timed out at two
under the 12-second solver deadline.

### A correlated scalar can fail for a key removed by a filter

A generated query joins a detail row to a gate row, requires
`detail.v = 7`, and checks whether a scalar lookup on `detail.k`
returns a present value. On the four rows below, legacy YDB returned
zero rows and new RBO raised `PRECONDITION_FAILED`. Both lookup values
are zero. Two matching rows are sufficient to raise a cardinality error.

| Table | id | k | v |
|---|---:|---:|---:|
| detail | 0 | 0 | 8 |
| gate | 0 | 0 | 3 |
| lookup | −1 | 0 | 0 |
| lookup | 0 | 0 | 0 |

With one lookup row both modes returned zero rows. With both lookup rows
and `detail.v = 7`, both modes raised the error. The divergence also
reproduced on the original six-row Z3 witness. [SQL](runtime_ut/generated_correlated_scalar_filter.yql)
[Runtime replay](runtime_ut/README.md#correlated-lookup-for-a-discarded-key)

Pinning every input column in the offline verifier distinguishes two
changes within new RBO. Before event 2, the scalar runs on the input
of the compound WHERE clause and raises an error. After **Push filter
into join**, the detail predicate discards its only row before the
scalar runs. The result is empty through event 5. At event 6,
**Eliminate dependent join domain** removes the join to the surviving
outer keys on the lookup side. Its aggregate now counts both lookup
rows for key zero and its checked projection can fail. The guard
remains reachable in the physical Final plan. The general
initial-to-final verifier reports UNKNOWN at two rows because this
guard can fail. The complete optimizer-mode comparison above comes
from the engine replay.

### Correlated scalar proofs at benchmark scale

The verifier can interpret a scalar lookup as a function of its captured
arguments and the common database. It proves that the body is
repeatable and that it returns at most one row for each argument tuple.
For a possibly multirow body it can instead compare the actual
consumer rows demanding a returned value.

At 10¹⁸ rows per table, the filter-pushdown stages in TPC-DS Q1, Q30,
Q32, Q41, Q81 and Q92 and TPC-H Q2, Q17 and Q20 now prove. Across 886
benchmark stages there are 814 proofs, 69 open comparisons and three
success-versus-error witnesses. TPC-DS accounts for 587 proofs, 59
open stages and all three witnesses. The 386 benchmark initial-to-final
captures retain 364 proofs. On one CPU the median two-row Q1 stage check
fell from 5.29 s to 1.10 s. The large-bound proof took 1.04 s. Timings
use two fresh processes per revision and case.

With structural proofs disabled, Z3 verified 36 generated comparisons
at two rows per table and found a counterexample for each change of
the captured lookup field. Cases used SUM, AVG and COUNT with nullable
and required integer, text and date arguments, including composite
correlations. On a separate set of twenty fresh SQL queries, ten
fired the filter-pushdown rule. Nine changed stages proved at 10¹⁸ and
one yielded the four-row counterexample above. Seven of the twenty
complete physical endpoints proved at 10¹⁸.

### End-to-end correlated aggregate lookups

Returning the result of a correlated COUNT, SUM or AVG now proves when
the physical plan groups by the captured keys and attaches one summary
to each original row. A filter may also compute summaries for extra
keys when that computation is total and independent of visitation
order. The proof checks the aggregate over an empty lookup, the full
key including NULLs, duplicates, the returned fields and the final sort.

In the 20-query correlated-scalar SQL corpus, nine additional whole
plans prove at 10¹⁸ rows per table. Six return the aggregate value,
over one base table or an inner join, and three filter a single outer
table. The corpus now has 16 complete proofs at both two
and 10¹⁸ rows. The four remaining queries use multirow scalar bodies.
The filter-pushdown stage still yields a counterexample on the query
with the four-row error divergence documented above. Across the maintained benchmarks, the 364 of 386
whole-plan proofs and the 814 of 886 stage proofs at 10¹⁸ are unchanged.

With the structural shortcut disabled, the full endpoint SMT encoding
proved all nine new cases at one row per table. At two rows it proved
one and returned UNKNOWN for eight within a 12-second solver budget.
The logical row encoding separately proved projected composite-key COUNT,
SUM and AVG at two rows and found a counterexample for each deleted
lookup key. On one CPU, the complete projected COUNT over one outer
table proved in 0.95 s at 10¹⁸ and the projected SUM over a join in
0.93 s. At two rows the previous verifier returned UNKNOWN in 6.67 s
and 10.72 s respectively. These are medians of two fresh CLI processes
per query, bound and revision.

### Fixed benchmark boundary before physical rewrites

The last logical stage is `Inline duplicated definitions` when channel
spilling is disabled and `Pruning I` when it is enabled. Both precede
`Physical rewrites I`. On verifier revision `d7f198586ee`, the offline
checker compared each Initial snapshot directly with that last logical
snapshot from the same prefix capture. The query set is the same 386
queries used for the physical endpoint report. A query counts when
every result slot proved under the Initial observation. The 386 queries
have 389 slots.

| Suite | Queries | All logical slots proved at 2 rows | All logical slots proved at 10¹⁸ rows |
| --- | ---: | ---: | ---: |
| JOB | 113 | 113 | 113 |
| IMDB | 113 | 113 | 113 |
| TPC-H | 22 | 22 | 22 |
| ClickBench | 39 | 39 | 37 |
| TPC-DS | 92 | 74 | 64 |
| TPC-DS with spilling | 7 | 6 | 5 |
| Total | 386 | 367 | 354 |

At 10¹⁸ rows, 355 individual result slots proved. Of the 34 remaining
slots, 14 proved at two rows and 20 returned UNKNOWN with a 4.5-second
solver budget and a 12-second construction budget. Some physical
comparisons can use specialized proofs unavailable for a pair of logical
plans. The separate physical endpoint check proves 364 queries at 10¹⁸.
For local regression checking, 872 of the 886 selected benchmark stage
comparisons proved at two rows, three produced counterexamples, and
eleven were inconclusive.

### Uncorrelated scalar on an empty probe

The offline comparison at `3b50a6245b3` found a success-versus-error
witness for Decorrelation 66. The original filter contains a scalar
subquery with no correlation key.

```sql
SELECT t1.a FROM `/Root/t1` AS t1
WHERE t1.c > (SELECT t2.c FROM `/Root/t2` AS t2)
ORDER BY t1.a;
```

Leave t1 empty. Give t2 two rows with different primary keys. The two
values of `c` may even be equal. In the Initial plan, filter `o7` has
no input row on which to demand scalar binding 11. The modeled result
is empty. In the Final plan, aggregates `o7` and `o6` count both rows
and map `o5` checks the count. The [block join](TRUSTED_CORE.md#scalar-timing-and-complete-results)
at `o3` reads this broadcast build before probing t1. The count check
fails. Ordering the final output adds no early limit.

Run from the verifier directory with `capture` pointing to the
`Decorrelation-66.sql` Initial/Final archive directory and `solver`
pointing to Z3. The first command finds a witness and exits with code 1.
The second proves equivalence for a single-row lookup and exits with code 0.

```bash
bin/kqp_rbo_verify --native-endpoint "$capture"/native-structure-{0,1}.json \
  --rows 2 --table-rows /Root/t1=0 --solver "$solver"
bin/kqp_rbo_verify --native-endpoint "$capture"/native-structure-{0,1}.json \
  --rows 2 --table-rows /Root/t2=1 --solver "$solver"
```

The unrestricted comparison also finds this witness at bounds 2 and
10¹⁸. The second command still proves with the larger default bound.
The finding concerns the captured endpoints under the verifier's scalar
demand model. Live execution and attribution to a particular rule remain
unconfirmed.

### Duplicate lookup keys outside a correlated scalar's demand

On four generated queries with a correlated scalar over a separate lookup
table, two rows with the same non-NULL lookup key sufficed for a physical
replay difference. With the outer tables empty, legacy returned an empty
result for all four and new RBO raised PRECONDITION_FAILED for all four.
With a qualifying outer row requesting a different key, legacy returned
one row for the projections and zero for the filters. New RBO again
raised the scalar-cardinality error. With just one lookup row both
optimizers succeeded. When an outer row requested the duplicated key,
both raised the error.

With `--max-key-rows /Root/lookup:k=1`, all four complete physical
endpoints prove at 10¹⁸ rows per table and the scalar diagnostic proves
the Final count guard total. The bound applies per key. The comparison
also checks the returned value and NULL matching on the actual inputs
to the join. The unrestricted guard diagnostic finds replay candidates.

The [generated logical corpus](BENCHMARK_COVERAGE.md#diagnosing-scalar-cardinality-gaps)
extends this pattern to 48 scalar projections and 48 scalar filters.
For each query the large-bound verifier returned `UNKNOWN` and supplied
a two-row example. All 96 examples matched the producer-timing witnesses
exactly. Each had an empty `lhs` and two `rhs` rows with a common key.
Replaying the SQL and those rows with the same forced YQL frontend gave
an empty legacy result and a scalar-cardinality failure under new RBO
for every query.

For 43 of the filters, the consumer-timing hypothesis also predicted
a difference on a second database. An outer row matched the duplicate
key but failed an independent conjunct. The logical model invokes the
original scalar at filter entry, before applying that conjunct. Under
consumer timing it predicted an error before the rewrite and success
after it. All 43 native replays gave the opposite direction. These
results compare whole optimizer modes, so they cannot settle the timing
of each intermediate plan. The [small replays](runtime_ut/README.md#correlated-lookup-for-a-discarded-key)
include both input shapes and one-row controls.

### Multiple scalar lookups on the probe table

The [returned scalar suite](BENCHMARK_COVERAGE.md#several-scalar-lookups-in-a-select-list)
reproduces the same unused-key failure with a single table. Query 11
returns two correlated scalars. Neither lookup is requested when every
outer row fails the WHERE clause.

```sql
CREATE TABLE `/Root/t1` (
    a Int64 NOT NULL, b Int64 NOT NULL, x Int64, y Int64 NOT NULL,
    PRIMARY KEY (a)
) WITH (STORE=COLUMN);
```

```sql
UPSERT INTO `/Root/t1` (a, b, x, y)
VALUES (3l, 1l, 11l, 7l), (4l, 1l, 11l, 8l);
```

```sql
PRAGMA YqlSelect = 'force';
SELECT s.a,
       (SELECT r.x FROM `/Root/t1` AS r WHERE r.b = s.b AND r.a > 0l) AS f,
       (SELECT r.b FROM `/Root/t1` AS r WHERE r.b = s.b AND r.a < 0l) AS g
FROM `/Root/t1` AS s
WHERE s.a < 1l;
```

| Input | Legacy | New RBO | Expected for the requested keys |
|---|---|---|---|
| Both rows | Empty | Error | Empty |
| Both plus `(0, 2, 0, 4)` | `(0, NULL, NULL)` | Error | `(0, NULL, NULL)` |
| Both plus `(0, 1, 0, 4)` | Error | Error | Error |
| First row only | Empty | Empty | Empty |

The error reports multiple rows from a scalar subquery. The equal
values of `x` still count as two rows.

Separately, the offline verifier produced a two-row `guard_example` for
each of the 16 filtered queries at Inline duplicated definitions.
Replaying the exact decoded inputs with local `kqprun`, one node,
fallback disabled and spilling off gave an empty legacy result and
a new RBO cardinality error in all 16 cases. Keeping just the first row
gave empty results in both modes for every query. These are variants of
one failure. The logical verdict remains `UNKNOWN` because these
executions compare optimizer modes and leave the timing of the
individual intermediate checks open.

For the same 16 queries the [physical endpoint check](TRUSTED_CORE.md#multiple-returned-scalars-in-a-physical-plan)
now produces a two-row `COUNTEREXAMPLE` from the saved Initial and
Final plans. Each witness permits only success before and only an
error after. Replaying these witnesses with both optimizer modes
reproduced the empty result and cardinality error in all 16 cases.
The one-row controls again returned empty results in both modes.
