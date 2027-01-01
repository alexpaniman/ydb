# Manual real-YDB runtime diagnostics

This target keeps paired legacy/new-RBO runtime diagnostics separate from the
bounded semantic verifier. Run one diagnostic by test name; running the whole
manual target still fails deliberately on the unresolved Decimal witness
described below.

## Minimal comparison cases

The following inputs ran on main `32979253d20` with optimizer fallback disabled.
Each file includes the schema, seed, SQL and separate expected, legacy and
new RBO results.

* [NaN in correlated EXISTS and NOT EXISTS](nan-exists.md)
* [Rounded integer keys in floating joins](rounded-join-keys.md)
* [NaN in IN and NOT IN](nan-membership.md)
* [Decimal NaN in scalar subqueries](nan-scalar.md)

## Text functions

Run this optional check from the verifier directory with existing binaries.
Each optimizer gets a fresh database. Use an empty working directory.

```sh
PYTHONPATH=. python3 runtime_ut/replay_text.py --work "$work" \
  --kqprun "$kqprun" --unicode-udf "$unicode_udf"
```

The [script](replay_text.py) checks 1,455 returned fields per mode.
The inputs cover every ASCII code, UTF-8 strings and NULL. The comparisons
include case, stripping, replacements, code point slices and byte slices
that split a character. Non-ASCII case and stripping rules remain outside
the finite table in the verifier. No database is needed for offline proofs.

## Historical optimizer queries

Use an existing `kqprun` and start in the verifier directory. Omit the
`--case` options to run all 37 inputs for the 36 queries. Two inputs
exercise different equalities of the same three-table query.

```bash
work=$(mktemp -d)
PYTHONPATH=. python3 runtime_ut/replay_history.py --work "$work" \
  --case storage-shuffle --case two-shuffles --case uniform \
  --case lookup-hash --case lookup-chain --case implicit-closure
```

The [script](replay_history.py) executes the [original SQL](../tools/fixtures/optimizer-history.sql)
without mutations. Each optimizer gets a fresh database and the same input.
Fallback is disabled. See `results.json` for the expected answer and both
observations, plus hashes of the executable and SQL. The per-mode directories
keep each seed, config, query, plan and response or error log. A completed
run records differences without requiring a bug to remain unfixed.

The table gives the differences observed on the main `32979253d20` build.

| Input | Legacy | New RBO | Expected |
| --- | --- | --- | --- |
| `storage-shuffle` | `(2,1) (4,2)` | `(2,1)` | `(2,1) (4,2)` |
| `empty-consumer` | No rows | Scalar cardinality error | No rows |
| `rollup-grand-total`, NULL key | 1 | 2 | 1 |
| `required-right-output`, type of b | Nullable | Required | Nullable |
| `nan-packed` | `(1)` | `(1)` | No rows |
| `empty-sum` | `(1,NULL)` | `(1,NULL)` | `(1,0)` |
| `unwrap-top`, 16 shards | `("present")` | Failed to unwrap empty optional | `("present")` |
| `implicit-closure` | No rows | `(1,1)` | `(1,1)` |

On `implicit-closure` both Int64 values, 2⁵³ and 2⁵³ + 1, match a Double
equal to 2⁵³. The December 14 binary returned no rows with either optimizer.
On December 26 New RBO returned the matching pair. Legacy still lost it.

On `lookup-hash` the December 14 binary (`d1f2ce9dd65`) used HashV2 after
StreamLookup. New RBO lost one or both matches on the input with keys 2
and 3. The December 26 binary used ColumnShardHashV1 and returned
`(2,2,2)` and `(3,3,3)`. Legacy returned both rows on both builds.
The report retains the actual exchange names.

The verifier models possible routing by independent hash functions.
The solver supplied another input with one matching row, `(2,2,2)`.
New RBO lost that row in four of five fresh databases on December 14's
build. It returned the row in all three runs on December 26's build.
For `lookup-chain` the solver input lost its only match on the older
build and returned it on the newer one. A separate run of the older
binary on the two-match input timed out. A timeout gives no row comparison.

The two UNWRAP queries leave SQL frontend selection at its default.
On this fixture the first row is `(1, "present")` and the discarded row
is `(2, NULL)`. Forcing `PRAGMA YqlSelect='force'` made **both** optimizers
raise on 16 shards. On two shards both returned `present` with either
frontend setting. The separate `filtered-top` control removes NULL before
sorting. The [verifier](../HISTORICAL_MUTATIONS.md#inject-before-native-lowering)
reports the UNWRAP exclusion on the first input and proves the control.

For [#64058](https://github.com/ydb-platform/ydb/issues/64058), `Mod` stores
keys 2 and 4 across two MODULO_N shards. The other table stores `(1,2)` and
`(2,4)`. With one exchange eliminated, the join loses key 4. Inspect the
`new_hash_exchanges` field for the actual `DqCnHashShuffle` lines. The
failing plan uses a single `ColumnShardHashV1`. The two controls return
both rows. One uses two `HashV2` exchanges and the other uses a single
`ColumnShardHashV1` with uniform shards.
The [offline experiment](../HISTORICAL_MUTATIONS.md#inject-before-native-lowering)
now checks the same input against the captured layout. The range hash
sends both partners to one task, so one match is lost under either task
numbering. The verifier proves both controls. In `nan-packed` and `empty-sum`
both engines agree on the wrong answer. This is why the verifier compares the
original logical semantics to the optimized plan.

## Decimal joins

Using an existing `kqprun`, run from the verifier directory.

```bash
PYTHONPATH=. python3 runtime_ut/replay_decimal_joins.py --work "$(mktemp -d)"
```

The [replay](replay_decimal_joins.py) stores schema, input, query, plan
and raw results for each optimizer. It prints the selected part ID for
TPC-H Q2 and supplier ID for Q15. These are small legal inputs chosen
to exercise Decimal arithmetic outside the benchmark distribution.

| Input on main `32979253d20` | Legacy | New RBO | Expected |
|---|---|---|---|
| Q2, one matching part with NaN supply cost | `[]` | `[1]` | `[]` |
| Q15, NaN extended price and zero discount | `[]` | `[1]` | `[]` |
| Q15, zero price and discount −9999999999 | `[]` | `[1]` | `[]` |
| Q2 or Q15, NULL amount | `[]` | `[]` | `[]` |
| Q2 or Q15, amount 5 or positive infinity | `[1]` | `[1]` | `[1]` |
| Scalar `x = x` on NaN | false | false | false |
| Inner join of two NaNs | `[1]` | `[1]` | `[]` |
| Correlated IN with the same keys | false | true | false |

In the finite Q15 example, `1.00 - l_discount` overflows Decimal(12,2)
to positive infinity. Zero times infinity gives NaN. Scalar comparison
with the maximum rejects that value. A staged join can match its
[packed coefficient](../TRUSTED_CORE.md#physical-decimal-keys).

## Interval SUM overflow

The [two queries](../tools/fixtures/interval-overflow.sql) add 30,000 days
per input row. Both two and three rows exceed the Interval range. The
expected total is NULL. On main `32979253d20e` the new optimizer returns
30,000 days on three rows, including on every row of the window result.
Legacy returns NULL. Both return NULL on the two-row control.

The offline capture suite is `interval-overflow`. Compare its initial and
final plans with `--row-bounds 2 3` to see the proof and the first witness.
To replay the SQL separately from the verifier, use an existing local
`kqprun` and start in the verifier directory.

```bash
PYTHONPATH=. python3 runtime_ut/replay_interval_sum.py --work "$(mktemp -d)"
```

The [replay](replay_interval_sum.py) saves each plan, request and response.
Non-NULL intervals in the response are in microseconds.

## Decimal key ranges

The replay uses the same queries as `decimal-ranges-row` and
`decimal-ranges-column`. The table has six keys in Id order, from negative
infinity through −1, 0, 1 and positive infinity to NaN. Expected rows
come from comparing the six values directly, with NaN unordered.
Run from the verifier directory with a built `kqprun`.

```bash
PYTHONPATH=. python3 runtime_ut/replay_decimal_ranges.py --work "$(mktemp -d)"
```

Add `--all` for all 40 cases. A parameterized read binds `$p` to −1.
Each run saves the schema, seed, query, configuration, physical plan and
result or error log. A rejected range is reported separately from zero rows.

## Scalar cast boundaries

With the local `kqprun` binary available, run this from the verifier
directory. Choose a new output directory.

```bash
PYTHONPATH=. python3 runtime_ut/replay_scalar_casts.py --work "$work"
```

The [replay](replay_scalar_casts.py) checks 21 conversions on 21 rows
using new RBO with fallback disabled. It compares native results against
the expected Boolean, integer and UTC values at NULL, zero, signed and
unsigned extremes, and both sides of each UTC upper limit. Timestamp
counts fit exactly in a Double. The query converts that result back to
Uint64 so JSON formatting cannot round away the last microsecond.
The [offline cast matrix](../BENCHMARK_COVERAGE.md#scalar-cast-matrix)
checks the plan rewrites separately.

## COUNT DISTINCT and grouping sets

Run the [three grouping witnesses](../FINDINGS.md#count-distinct-can-overcount-a-grand-total)
from the repository root. Each run saves the SQL, both physical plans,
and full responses for one and two input rows. The new optimizer has
fallback disabled.

```bash
balance ./ya make --build relwithdebinfo -DRBO_LOW_MEMORY_LINK=yes ydb/tests/tools/kqprun
work=$(mktemp -d)
for case in distinct_rollup distinct_cube distinct_grouping_sets; do
  python3 ydb/core/kqp/opt/rbo/verification/runtime_ut/replay_scalar_demand.py "$case" --work "$work"
done
```

Read each result as a bag. In the two-row input both rows have the same
non-NULL `b`, so **every count should be 1**. With new RBO the rows whose
first field is NULL have count 2. There is one such row for ROLLUP and
two for each other query. The one-row controls agree in both modes.

## Outer join output schema

Run this diagnostic from the repository root to inspect a client-visible
change in optionality. It uses identical SQL, data and language settings
in both optimizer modes with fallback disabled.

```bash
balance ./ya make --build relwithdebinfo ydb/tests/tools/kqprun
python3 ydb/core/kqp/opt/rbo/verification/runtime_ut/replay_scalar_demand.py \
    outer_join_schema --work "$(mktemp -d)"
```

The script prints the full JSON column types and rows. With one inner row
the result is empty. With two it contains `(1, 2)`. Compare the type of
`b` in both runs. The [finding](../FINDINGS.md#outer-join-output-nullability)
explains why this matters even if every returned value agrees.

## Repeated empty grouping sets

Each `()` contributes one group even with no input rows. The expected
result is 2. The inner count can be pruned while the number of groups
remains observable.

```sql
CREATE TABLE `/Root/RboEmptyGrouping` (Id Int64 NOT NULL, PRIMARY KEY (Id));
PRAGMA YqlSelect = 'force';
SELECT COUNT(*) AS Groups FROM (
    SELECT COUNT(*) AS n FROM `/Root/RboEmptyGrouping`
    GROUP BY GROUPING SETS ((), ())
) AS g;
```

On main `32979253d20` Early pruning replaces the aggregate template with
an empty source. Expansion can abort the process. Use the isolated
[replay driver](replay_grouping_sets.py) with a built `kqprun`. From the
verification directory, run the following command.

```bash
PYTHONPATH=. python3 runtime_ut/replay_grouping_sets.py --work "$(mktemp -d)"
```

| Input | Query | Legacy | New RBO | Expected |
|---|---|---|---|---|
| Empty | Count groups | 2 | SIGABRT | 2 |
| IDs 1 and 2 | Count groups | 2 | SIGABRT | 2 |
| Empty | Also return SUM(n) | (2, 0) | (2, 0) | (2, 0) |
| IDs 1 and 2 | Also return SUM(n) | (2, 4) | (2, 4) | (2, 4) |

Another run on the populated input returned `INTERNAL_ERROR`.
The [host test](../integration_ut/optimizer_snapshot_pair_ut.cpp) stops
the failing preparation at Early pruning. Both capture readers must
reject a missing template. The test also checks the initial plan against
two scalar aggregates combined with UNION ALL and requires a
counterexample if one arm is removed. The crash itself was observed in
the engine. See R12 in the [historical inventory](../FIX_INVENTORY.csv).

## Scalar subquery demand

The replay executes the original `q6`, `q14`, `q54` or `q58`, or a generated
`projected`, `filtered`, `joined`, `terminal`, `conditional_filter`, `zero_distinct` or `zero_scalar` query. Each case runs with one
and two inner rows against both optimizer modes using the same SQL frontend.
The output includes each result-set size or the engine's scalar-cardinality
error. Each run saves its schema, seed, SQL, config, physical plan, compiled program, log and
protobuf results in a fresh subdirectory.

```bash
balance ./ya make --build relwithdebinfo -DRBO_LOW_MEMORY_LINK=yes ydb/tests/tools/kqprun
python3 ydb/core/kqp/opt/rbo/verification/runtime_ut/replay_scalar_demand.py q6 \
  --work /tmp/tpcds-scalar-replay
```

On original Q58, two matching dates cause a scalar-cardinality error in both
modes, including when both weeks are NULL. Run `q58_filtered` to add
`d_year == 1999` to each membership filter. The seed has no rows matching
that year. With two qualifying dates, legacy returned zero rows and new RBO
raised the scalar-cardinality error.

Run `join_limit_zero` and `join_limit_one` for the two-table engine
counterexample. The left input is empty, the right input has one or two
rows, and the query returns the left ID from an inner join. Inspect
`program.yql` in the output directory. With LIMIT 0 the new-RBO compiled
program feeds a wide-typed EmptyIterator into FromFlow and NarrowMap.
Runtime reported a wide-flow error. With LIMIT 1 both modes returned zero
rows.

Run `join_sorted_zero` or `join_offset_zero` for a populated join. Each
has one or two matching pairs. The former adds ORDER BY, and the latter
adds OFFSET 1. With two pairs, both returned zero rows under legacy and
raised wide-flow errors under new RBO. The `join_offset_one` control
retains OFFSET 1 and returns one row under both optimizers on that input.

Run `membership_limit_zero` for a related two-table reduction including a
scalar. With two qualifying dates and empty sales, observed legacy outcomes
included a scalar-cardinality error and zero rows. New RBO returned zero rows
or raised a MiniKQL error about unsupported `WideFetch`.
[Generated SQL](generated_membership_limit_zero.yql)

## Correlated lookup for a discarded key

The generated cases `00-scalar-12` and `00-scalar-13` need just two rows
with the same key and payload in `rhs`. From the verification directory,
run the following controls with a built `kqprun`.

```bash
work=$(mktemp -d)
for case in unused_scalar_projection unused_scalar_filter rejected_scalar_filter
do
  python3 runtime_ut/replay_scalar_demand.py "$case" --work "$work"
done
```

The first two cases leave `lhs` empty. The third adds a row with the
matching key and a NULL value that fails the outer filter. With one
lookup row both optimizers returned an empty result in all three cases.
With two rows legacy still returned an empty result and new RBO raised
`PRECONDITION_FAILED`. Both runs use the same forced YQL frontend.
The [offline checks](../native_adapter/README.md#checking-when-a-logical-rewrite-demands-a-scalar)
take captured plans and require only the verifier and solver.

Run `replay_scalar_demand.py filtered_correlated_lookup --work /tmp/rbo-correlated-lookup`.
One detail row fails `v = 7`. Two lookup rows match its key, each carrying
the same value. With one lookup row both optimizers returned zero rows.
With two lookup rows legacy returned zero rows and new RBO raised
`PRECONDITION_FAILED`. The output directories contain the seed, plans,
result sets and logs for both modes. [Generated SQL](generated_correlated_scalar_filter.yql)

## ColumnShard scan limit width

Run `replay_scalar_demand.py column_limit_width --work /tmp/rbo-column-limit`
to execute `SELECT id FROM outer_rows LIMIT 4294967297ul` with the two
solver-decoded rows. The `column_limit_boundary` control changes only the
limit to 4,294,967,296. Each replay also includes the one-row input.
Before [#63627](https://github.com/ydb-platform/ydb/pull/63627), a 32-bit
conversion could reduce the first limit to one. The current reader
leaves both limits to the outer Take.

The `ordered_column_limit_width` and `ordered_column_limit_boundary` cases
use the same input with `ORDER BY id` and record the actual output IDs.
Both optimizers should return IDs 0 and 1 for both counts on the two-row
input.

## Errors on rows discarded by TopSort

Run `replay_scalar_demand.py top_payload --work /tmp/rbo-top-payload` with the
runner built above. This three-table reduction of Q84 sorts customers by ID
and returns one name. Customer `a` has the name `Ann`. Customer `z` has a
NULL name. With only `a` both optimizers returned `(a, Ann)`. With both rows
the legacy optimizer returned `(a, Ann)` and new RBO raised
`PRECONDITION_FAILED` while unwrapping the discarded name.
The original Q84 uses a checked concatenation. [Generated SQL](generated_top_payload.yql)

## Standard deviation of identical integers

Run the three- and four-row fixtures with the Math UDF available beside
the local `kqprun` build.

```bash
python3 ydb/core/kqp/opt/rbo/verification/runtime_ut/replay_scalar_demand.py \
  constant_variance --work /tmp/constant-variance-replay
```

Each mode reads a fresh 16-shard column table. All values are the same
Int64, and the filter includes every row. The first statement returns the
count, sample standard deviation, minimum and maximum. The second keeps
the group only when the sample standard deviation is positive. Both
fixtures should return a deviation of zero and an empty second result.
Inspect `plan.json` and `rows.txt` in each run directory. The observed
wrong result requires a particular order of partial merges and can vary
between statements or runs.

Run `constant_variance_frontier` with a fresh `--work` directory for the
smallest positive integer that can give a nonzero deviation with four
identical inputs. Its four primary keys were taken from an affected group
in a 256-group replay. Both optimizers returned 0.25 on this four-row
seed. Other executions of the same input returned zero.

## TPC-DS shuffle elimination

The replay runs the original benchmark SQL twice over the same input, toggling
shuffle elimination in the native new RBO. Build the runner and Math UDF from
the repository root. Give each replay a new directory for both physical plans,
full protobuf results and engine logs.

```bash
balance ./ya make --build relwithdebinfo -DRBO_LOW_MEMORY_LINK=yes \
  ydb/tests/tools/kqprun yql/essentials/udfs/common/math
python3 ydb/core/kqp/opt/rbo/verification/runtime_ut/replay_tpcds_shuffle.py q17 \
  /tmp/tpcds-q17-replay
```

The same runner accepts `clickbench-avg-threshold` to replay the generated
three-row ClickBench query on 16 shards. It records full plans, results and
row counts for both shuffle configurations. Repeated executions can give
different outcomes on the same input.
[Query and observed results](../FINDINGS.md#three-clickbench-rows-change-having-membership)

Choose `q13`, `q17`, `q35` or `q39`. The replay exits with status 1 when both queries
succeed and their full results differ. An execution error raises an exception.

| Query | Input | Observed difference |
|---|---|---|
| Q13 | Five identical sales quantities of 2⁵² + 1 | The returned average was `4503599627370498` with shuffle elimination enabled and `4503599627370497` with it disabled. [Input rows](tpcds_q13_seed.yql) |
| Q17 | Two rows each in store sales, store returns and catalog sales, with quantities 4 and 5 | Four joined rows gave an average of 4.5 in both runs. The sample standard deviation in each of the three quantity columns was `0.57735026918962573` enabled and `0.57735026918962584` disabled. [Input rows](tpcds_q17_seed.yql) |
| Q35 | Five customers share a demographic row with `cd_dep_count = 3602879701896399` | The average dependent count was `3602879701896398.5` with shuffle elimination enabled and `3602879701896399` with it disabled. This synthetic count fits the benchmark schema. [Input rows](tpcds_q35_seed.yql) |
| Q39 | Eight inventory rows with quantities from 0 to 26 | The two result sets contained one row each with shuffle elimination enabled and zero rows each with it disabled. The exact May standard deviation and mean are both 13. Rounding crosses the query's strict coefficient-of-variation threshold. [Input rows](tpcds_q39_seed.yql) |

Use `inventory-variance` for the generated three-date HAVING query. One
inventory group with quantities 56, 851 and 574 can either pass the filter
or disappear. Six paired executions gave opposite row counts twice, once in
each direction. Repeating the same configuration can also change the result.
[Query](inventory_variance_threshold.yql) and [input rows](inventory_variance_seed.yql)

Pass `--seed ydb/core/kqp/opt/rbo/verification/runtime_ut/tpcds_q39_five_rows_seed.yql`
with `q39` to exercise a one-ULP difference in the returned May coefficient.
Both modes returned one row in the first result and zero in the second.
Floating-point visitation order can vary between runs on the same seed.

With inventory quantities restricted to 0, 1 and 2, the verifier proves both
Q39 result sets through five rows per table. The five-row control returns one
row in each result. A sixth inventory row allows four May contributions with
quantities 0, 0, 1 and 2. Across the twelve distinct assignments of these
quantities to four dates, four paired runs differed in the last bit of the
returned May coefficient, giving 1.2765694770084506 or 1.2765694770084508.
Pass either seed to `--seed` when replaying `q39`.
[Five-row control](tpcds_q39_five_rows_narrow_seed.yql) and
[six-row witness](tpcds_q39_six_rows_narrow_seed.yql).

For a five-row membership change in the original Q39, use `q39` with
`--seed ydb/core/kqp/opt/rbo/verification/runtime_ut/tpcds_q39_five_rows_threshold_seed.yql`.
The May quantities have exact coefficient of variation 1. In one pair the
enabled configuration returned one row in the first result and the disabled
configuration returned zero. A repeat on the same seed returned one in both.

The same replay accepts `q7`, `q22`, `q26`, `q27` and `q85` with their
default seeds. Each has five qualifying integral quantities of 2⁵² + 1 in
the benchmark's AVG. A paired run returned 4503599627370498 with shuffle
elimination enabled and 4503599627370497 with it disabled. Q22 and Q27
return several groups. Look at the AVG column in the saved result files.

To exercise the second Q39 result, pass
`--seed ydb/core/kqp/opt/rbo/verification/runtime_ut/tpcds_q39_second_threshold_seed.yql`
to the same replay. Four April quantities have mean 132 and exact sample
deviation 198. The first result always includes the item. Depending on
the partial aggregation order, the second statement can compute an April
coefficient of 1.5000000000000002 and pass its strict `> 1.5` filter.

Run `q13 --seed ydb/core/kqp/opt/rbo/verification/runtime_ut/tpcds_q13_cancellation_seed.yql`
with the replay command above for three ticket quantities of 1, 2⁶⁰ and −2⁶⁰.
One pair of runs returned an average of one third and zero. The
`q13-positive` variant selects that seed automatically and adds
`HAVING Avg(ss_quantity) > 0.0`. It returned one row with shuffle
elimination enabled and zero rows with it disabled.

Pass `q17-threshold` to run a generated Q17 variant on the same small seed.
Its HAVING filter compares the sample standard deviation with
0.57735026918962573. The profile reported two partial rows with shuffle
elimination enabled and one with it disabled. In three pairs of runs, the
filter returned zero rows when enabled and item `i` when disabled.

## Shared-IU String `IN`

The minimized q56/q60 shape uses two `item` rows with the same `i_item_id` and
one matching `store_sales` row. CBO is explicitly disabled. Before the fix,
legacy execution returned `("same", 10)` while new RBO returned no rows.

`TPushFilterIntoJoinRule` had treated IU-set membership as side identity. When
an IU occurred on both `LeftSemi` inputs, the rule could turn an equality
available entirely on the left into an additional semi-join key. The
finding-only reproduction is commit `6a2c3acb29b`; the exclusive-ownership fix
and direct rule regression are commit `98176b0b48c`. The normal nonmanual
runtime regression is commit `4f73b38aaaf`.

Run the paired regression from the repository root.

```bash
set -o pipefail
balance ./ya make --build relwithdebinfo -tA --test-tag ya:manual \
  ydb/core/kqp/opt/rbo/verification/runtime_ut \
  -F '*StringInRuntimeDiagnostic*' 2>&1 | tail -n 100
```

The expected result after the fix is one passing test: both optimizers return
the same expected row.

## Decimal `SUM`

This isolated manual target checks whether `SUM(Decimal(35,0))` depends on
column-table partitioning. It puts exactly the same complete rows in one- and
two-partition tables and runs them through both the new RBO with fallback
disabled and the legacy/YQL optimizer.

Run the full manual target from the repository root.

```bash
set -o pipefail
balance ./ya make --build relwithdebinfo -tA --test-tag ya:manual \
  ydb/core/kqp/opt/rbo/verification/runtime_ut 2>&1 | tail -n 100
```

The current expected outcome is a deliberate `CONFIRMED_MISMATCH` failure. A
representative observation is:

```text
new RBO {one=M, two=inf, DqPhyHashCombine=2}
legacy  {one=M, two=inf, DqPhyHashCombine=0}
```

Here `M = 99999999999999999999999999999999999`. The harness first checks the
physical partition counts, exact raw rows, and consistency-hash routing. The
final assertion asks only for partition invariance; it does not choose a
preferred overflow policy. The result demonstrates a shared
distributed Decimal aggregation/runtime problem, not a bug attributable only
to the new RBO. The target is manual and is not recursed by the aggregate
verification test target while the witness is intentionally failing.

The bounded semantic verifier deliberately does not attempt this proof.
Decimal aggregate addition saturates and is non-associative when finite
overflow is possible, so it requires the sum of absolute finite-input bounds
to stay strictly below `10^35`. This witness exceeds that headroom; the
verifier therefore fails closed instead of certifying an unsound equivalence.

For Q39 with original SF1 inventory values, pass
`--seed ydb/core/kqp/opt/rbo/verification/runtime_ut/tpcds_q39_sf1_seed.yql`.
Warehouse 1 and item 3032 have five April rows and four May rows. In a
replay containing all SF1 inventory for those two months, the April
coefficient for this group differed between executions. The seed retains
the original keys, weekly dates, warehouse name and quantities.

For SF10 warehouse 6 and item 63868, replay `q39` with
`--seed ydb/core/kqp/opt/rbo/verification/runtime_ut/tpcds_q39_sf10_seed.yql`.
The four non-NULL April quantities have mean 116.25. Paired executions
of these nine inventory rows returned one item in both statements and
showed April coefficients of 1.6309697835838586 and 1.6309697835838588.
[Full SF10 findings](../FINDINGS.md#q39-on-tpc-ds-sf10-inventory)

To reproduce the three Q17 groups from the 1998 SF10 generator input, run
the following from the repository root. The seed retains all 23 base rows
that contribute to the output, including a NULL store-sale quantity.

```bash
python3 ydb/core/kqp/opt/rbo/verification/runtime_ut/replay_tpcds_shuffle.py q17 \
  /tmp/tpcds-q17-sf10-replay --seed ydb/core/kqp/opt/rbo/verification/runtime_ut/tpcds_q17_sf10_seed.yql
```

### ClickBench Q4 on the checked-in fixture

Run the original Q4 in both optimizer modes on the first eight and sixteen
rows of the functional ClickBench CSV. The replay preserves the complete rows,
uses a 16-shard column store, and records the hexadecimal binary64 mean, plans
and full results. A fresh work directory captures each repeat. [Observed
means](../FINDINGS.md#real-clickbench-fixture-widths-and-a-16-row-q4-rounding-replay)

```sh
python3 ydb/core/kqp/opt/rbo/verification/runtime_ut/replay_scalar_demand.py \
  clickbench_q4 --work /var/tmp/clickbench-q4-replay
```

The full-fixture replay bulk-loads all 105 fields into a fresh 16-shard
column table in each optimizer mode. It checks the stored count and the
exact Decimal sum of UserID against the CSV before running Q4. It saves
each result and a separate profiled plan. Use a fresh work directory.

```sh
python3 ydb/core/kqp/opt/rbo/verification/runtime_ut/replay_clickbench_fixture.py \
  /var/tmp/clickbench-q4-full --repeats 10
```
