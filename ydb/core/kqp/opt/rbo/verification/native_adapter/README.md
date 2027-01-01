# Python adapters for retained native structures

The native capture command's opt-in `--native-structure` preserves typed native
operator and expression graphs even when the semantic exporter rejects a query.
These files are diagnostic evidence, not semantic snapshots or proofs. They let
an adapter learn a new captured callable in Python without rebuilding or rerunning
the optimizer. Missing information still requires a producer change and recapture.

From the repository root:

```bash
export PYTHONPATH="$PWD/ydb/core/kqp/opt/rbo/verification"
python3 -m native_adapter inspect /persistent/capture/native-structure-0.json
python3 -m native_adapter lower /persistent/capture/native-structure-0.json \
  --output /persistent/converted/initial.json
```

`lower` writes a new semantic snapshot and then
`initial.json.provenance.json` as the completion marker. It never overwrites
existing files. The receipt pins the original archive, output bytes and adapter
source files; retain it alongside the original capture's revision/binary receipt.
Adaptation does not establish that an input came from a native binary.
The module entry point uses a fresh empty bytecode-cache location and disables
bytecode writes before importing the adapter/kernel, so the receipt describes
the current source rather than a stale local `.pyc`. Direct library imports use
ordinary Python import behavior; provenance-sensitive callers must likewise
use a clean interpreter/cache.

To collect original and post-rewrite trees for every root of each TPC-H query
in one schema/server session, invoke the compiled capture tool once:

```bash
data=ydb/core/kqp/ut/rbo/data
capture=ydb/core/kqp/opt/rbo/verification/prefix_capture/bin/kqp_rbo_prefix_capture
"$capture" --schema "$data/schema/tpch.sql" --query-dir "$data/yql-tpch" \
  --benchmark-column-store --rbo-stop-after-stage 'Pruning I' \
  --rbo-transformation-prefix-output /persistent/tpch-pruning-i
```

Use `schema/tpcds.sql` and `yql-tpcds` for TPC-DS. In benchmark mode, the
capture tool supplies the suite's `/Root/test/ds` table path prefix for queries
in `yql-tpcds`. Each query's `attempt.json`
records root and result ordinals, preparation issues, the completed stage and
the transformation count. A diagnostic stop ends preparation before physical
execution. Pair archives by root ordinal. Evaluate each original root against
its matching candidate under that original root's observation.

The interpreter covers reads, filters, maps, joins, limits, roots, unit sources,
[row lists](#row-list-parameters), sorts, aggregates, grouping sets,
unions, replication ports and packed CBO trees. A packed join can emit
one empty struct per match when later
operators only need the row count. The adapter preserves those occurrences
through an ordered identity projection. The validator accepts a projection
with no columns only when it preserves an empty input schema and order.

A dependent join binds each outer row in its right subtree. Deterministic
closed inputs can be shared across invocations, including a keyless aggregate
that produces a row for an empty match. Scalar, IN and EXISTS subplans retain
their consumer scope. Nullable IN bindings preserve SQL TRUE, FALSE and UNKNOWN,
including the empty-set case. The adapter checks each IN consumer against the
registry's optional-result flag. For archives predating that field it reads
the binding type from the consumer. Keyless joins retain their residual predicates. Rank, partitioned Decimal SUM/AVG and ordered running
Decimal SUM/MAX preserve the shared peer order of each logical window.

For logical pairs only, an additional [window proof](../TRUSTED_CORE.md#identical-logical-window-operations)
can replay a typed pipeline without evaluating individual frames.
`native_window_congruence` matches the operations after resolving column
origins. `native_partition_expansion` checks the rewrite into a complete
grouping and a join back to the original rows. It also checks numerical
limits at the requested bound. A later change to the join can use
`native_grouped_join_congruence` if both plans keep the same private
reduction and the adapter verifies routing and visible sort ties.
This proof preserves the reduction's possible rounded results. It
does not justify the original expansion. These proof records cannot be exported as
row snapshots. With `--explicit-rows` the adapter lowers the original
archives directly to the row interpreter. It supports whole partitions
and [moving ROWS and RANGE frames](../TRUSTED_CORE.md#moving-windows-with-explicit-rows)
with integer and Decimal SUM, MIN, MAX and AVG, Interval SUM and COUNT.
It can also compute DENSE_RANK and share an order between ROW_NUMBER
and a running aggregate. See the [window examples](../offline/README.md#check-window-expansion)
for a moving frame and a whole partition with and without a range restriction.

When a base read has a range outside the C++ predicate exporter's vocabulary,
the native archive retains its execution route and marks the read with
`native_range`. For column storage the interpreter follows the serialized `RangeFinalize`,
`RangeMultiply`, `RangeUnion`, `RangeIntersect` and `RangeFor` nodes for
bounded unions and intersections of literal intervals on a required integer
key. Integral endpoints can have a different width or signedness from the
key. A bound beyond the key type's domain describes a full or empty range
according to the comparison. For a literal IN tuple it checks the collection, the equality
producing each point, and the length test controlling range widening. It also
supports points and intervals on the first column of a required composite integer key when
both captured endpoints span every remaining column in catalog key order.
The adapter also recognizes a total Boolean test that chooses between
the full first-key range and an empty range. It validates both branches
even when the test has folded to a constant.
For a single required Date, Datetime or Timestamp key, the column range
can also compare a literal of the identical type. The reader rejects unit
changes. It combines the range predicate with any pushed OLAP filter.

On both stores a computed range can compare a required Decimal key
with a literal or external parameter of the same precision and scale.
The [source selection checks](../TRUSTED_CORE.md#row-and-column-key-ranges)
reject a Decimal literal override on row storage. A row source with a
literal range uses that range in preference to the computed expression.
For required Int32 and Int64 keys, both boundaries may share a point
prefix followed by one interval. The remaining fields are unrestricted.
Use current captures for [range checks](../offline/README.md#check-key-ranges).

The same native range program can occur before stage assignment. For an
unordered read without a pushed limit, the adapter can interpret
the range and the actual storage filter directly from an ordinal capture.
It binds a pruned primary-key column privately to the scan when the range
needs it. A storage filter can contain a scalar kernel or typed comparisons
with a Boolean coalesce. An archived original SQL predicate is provenance.
The verifier evaluates the program the physical source consumes.

For [unstaged CBO joins](../TRUSTED_CORE.md#unstaged-cbo-joins), `verify`
can use the requested row bound to prove that a scalar COUNT guard
cannot fail. It checks the input per grouping key or, for a filter
selecting one ROW_NUMBER, the capacity of the partition counter. Use
`verify` directly on the native pair in this case. Standalone `lower`
cannot export a plan whose interpretation still depends on the bound.
If an unused lookup group could fail the check, `verify` may report
`UNKNOWN` with a `guard_example` for both plans. To compare the two
choices for when to check that group, use
[`verify-scalar-timing`](#checking-when-a-logical-rewrite-demands-a-scalar).

Two different executions can return tied rows in different orders.
When the assigned join preserves the input bag of a terminal Sort, the
verifier can compare every legal peer order. A literal TopSort observes
the corresponding prefixes. This proof requires visible sort keys and
only direct result projections above the sort. It establishes equality
of the sets of possible results. See the [staged sort argument](../TRUSTED_CORE.md#unstaged-cbo-joins).

For a hidden order key or a filter above TopSort the verifier checks
whether a choice of peers can affect the result. If the verdict says
that a sort needs one row per key, try `--rows 1` to check the smallest
input first. A known uniqueness constraint such as
`--max-key-rows /Root/t1:c=1` may let the checker prove larger bounds.
This option includes rows with NULL keys. The resulting proof is
conditional on the declared constraint.

When a rewrite changes the sort keys or directions, the verifier can
compare [strict order on pairs of visible rows](../TRUSTED_CORE.md#comparing-different-sort-keys)
alongside the result bags. This SMT check requires a complete result
on each side. Use `--explicit-rows` to check the original sort programs.

For filters and projections over one base table the verifier can check one
arbitrary input row. Each expression must be total and act independently on
each row. Both plans can also apply the same DISTINCT on the visible tuple
and the same positive unordered LIMIT. These operations preserve equality
of the input bags and leave a single output row intact. See the
[proof and exclusions](../TRUSTED_CORE.md#one-row-smt-for-distinct-and-limit).

An ordered pair may instead use matching visible ORDER BY keys with
the same positive top count or no limit. This includes a local top
and merge when the physical checks establish the global prefix.
The receipt records `single_row_bag_smt` or `single_row_ordered_smt`,
the requested bound and `solver_row_bound: 1`. Use `--explicit-rows`
at small bounds to compare without this reduction.
The SMT check preserves NULLs and the declared
input restrictions. An abstract function can still give `UNKNOWN`.
When an `equivalence_condition` is present, compare the two named functions
on the reported column and literal arguments. They must return the same
value, including NULL, for every legal row.

For a total unordered join or existence test on two independent tables,
`logical_join_support_smt` can check the original plans with
`solver_row_bound: 2`. A single match can hide duplicate loss. The
[multiplicity argument](../TRUSTED_CORE.md#two-rows-per-table-for-logical-joins)
explains why checking every input up to two rows per table suffices for
these shapes. `--explicit-rows` also disables this reduction.

For example, JsonValueDistinct 01 event 8 compares scalar and storage
extraction on `payload`. The capture omits the storage accessor, so
the ordinary verdict is `UNKNOWN`. Read `conditional_counterexample`
when present. Its `condition` names the subcolumn implementation,
`witness` gives the base rows and `output_bags` gives the visible strings
before and after the rewrite. A positive LIMIT of one or a key constraint
can leave room for only the one-row example.

The `replay` array names the [offline JSON replay](../FINDINGS.md#json_value-can-change-distinct-results-on-columnshard-subcolumns)
and its arguments. The helper calls the production functions with the
same member path and documents. Pass each argument separately, including
any quotes in the path. The default verifier never runs the helper.
To apply the example to an actual execution, first establish that the
read uses the stated accessor.

<a id="logical-projection-congruence"></a>

The `logical_projection_congruence` proof checks projected expressions at
their uses. It identifies each storage field by its table, read occurrence
and source column. An unlimited logical read can omit unused fields. A map
can rename a field, or drop, copy or inline a total expression over total
inputs. The verifier retains operations that can fail at their evaluation
sites. For a direct copy of a partial value it follows demand through all
consumers and keeps the map if several live output lanes require that value.
Two identical total definitions in the same map can share their result even
when another field can fail. The proof checks the operands, result type and
nullability and keeps the original evaluation site.

The comparison preserves the input ports and sharing of joins, aggregates,
windows, unions, sorts and limits. It checks grouping and accumulator types,
NULL extension and observable row order. For an inner equijoin it can also
match the same key pairs in a different order when every path to the result
reaches a full sort through row-wise operations, joins or RANK. A selector
or an order-sensitive aggregate before that sort prevents this deduction.

The `logical_sort_limit_congruence` proof compares a logical TopSort
with the row kernel's two operations, a private full sort followed by
an ordered LIMIT. It checks every sort key, direction, NULL placement,
comparison mode and count. The comparison retains shared operators,
the position of checked computations, and the original bag or sequence
observation. It applies to undefined logical phases. For a global top K on
an unordered UNION ALL, a private arm may retain any number of rows at least
K under the same ordering. The verifier checks the union's positional column
mapping, including multi-column keys. Restricting a legal global tie order
to each arm gives local choices that retain the entire global prefix. This
deduction requires a single use of the union and each truncated arm and
currently applies to plans without subquery or lateral invocations.

For a union sorted on all visible fields, `logical_bag_congruence` can
also check completed integral AVG values in binary64 order. It checks
the full bags under matching top K operations, including the stability
of each mean. When stability is the remaining obligation,
`verify-avg-inputs` lists the groups that need it. See the
[TPC-DS Q22 example](../BENCHMARK_COVERAGE.md#ordered-averages-in-tpc-ds-q22).

The `logical_subquery_group_congruence` proof compares the full typed bag
returned by an IN/EXISTS filter with a semijoin or antijoin. It follows
every use of that bag through rowwise operations and grouping. Each path
must reach an order-independent scalar aggregate, whose presence and value
are fixed by the input bag. The verifier then compares the enclosing
operators, including all aggregate phases, shared uses, sorts and limits.

The `logical_shared_subtree_congruence` proof checks expansions of a shared
producer. It follows corresponding input ports in the two logical graphs,
rebuilds the proposed copies from the original operators and compares their
typed computations with the expanded plan. Each copied producer must return
the same rows for the same input choices. All its consumers must tolerate a
change in the visitation order of those rows. This permits copying a checked
row expression when each copy still checks the same inputs. A tied LIMIT,
window, or order-sensitive accumulation can prevent the proof. A Decimal
sum can qualify when the row and value bounds keep every finite partial sum
within the accumulator precision. Shared subqueries and stage routes need
separate proofs.

For scalar, EXISTS and IN subqueries, the proof compares the body, each
captured field and the consumer that demands the result. A dependent join
must invoke the same body for each domain row with corresponding parameters
and shared closed inputs. These checks can establish equality even when both
sides can fail for the same input. A successful receipt records the requested
bound and bag or sequence observation without constructing symbolic input rows.

A scalar subquery invoked by the main plan may itself consume an IN or
EXISTS probe over a closed, deterministic input bag. The probe reads its
lookup and predicate fields from the current row inside the scalar body.
All nested invocations share the row kernel's construction budget. The
scalar result still follows the empty, singleton and excess-row cases
independently for each demanded outer row.

For scalar inlining, the verifier can construct the domain of distinct
outer parameter tuples, run the original scalar body once per tuple, and
compare the resulting left join with the captured rewrite. Every nullable
parameter must match its own NULL group. The body must produce at most one
row per invocation and the same value for repeated parameters. An empty
body yields NULL, and repeated outer rows keep their multiplicity. For a
Decimal sum, the per-group bounds must also cover every partial sum.

For a scalar lookup that can return multiple rows, the verifier checks
whether the rewritten filter must read the value and trigger the same
cardinality error. It follows aliases, negation, direct comparisons and
NULL tests. `IS DISTINCT FROM` and `IS NOT DISTINCT FROM` return a
nonnullable Boolean, including when both inputs are NULL. Both require
matching Decimal types for Decimal inputs. Two Double operands use
MiniKQL aggregate equality for present values in binary64 mode. A nullable operand in an
ordinary comparison can still mask the error. See the
[generated examples](../BENCHMARK_COVERAGE.md#predicates-on-checked-scalars).

The `native_expression_congruence` proof compares the executable logical
programs and permits closed scalar substitutions. It matches the operator graph, output fields, subplan
consumers, expression sharing and lambda bindings. A changed value operand
must be closed and total. Both sides must have the same type, nullability,
NULL status and value under the scalar encoder. This can establish equality
even when another expression in the query can fail, because every consumer
makes the same evaluation requests. A receipt with observation kind
`bag_and_sequence` establishes both and requires no symbolic input rows.
Type annotation passes can add columns to a recorded row or fill a missing
lambda type. For these pairs the interpreter independently derives both
operator schemas and checks the types of every named member read by a
retyped row argument. The comparison retains lambda ownership, argument
order, guard evaluation and the exact native types of shared row fields.
A closed division of two finite normal Double literals can also be compared
when its correctly rounded result is normal. The check compares all 64 bits.
Changes to a consumer or to the folded value go through the ordinary pair
verifier. The separate `native_archive_identity` method compares the SHA-256
digests of already admitted before and after archives. A rule event can leave
the entire program byte-identical.

After cost-based optimization, an unstaged Join can already carry its
algorithm and shuffle keys. New captures retain those properties and the
query's effective block-hash setting. The offline adapter checks the
routes, the implementation for any null-equal keys, and whether the result
can observe join visitation. Earlier captures can still prove ordinary
equijoins from their algorithm and routes. If a checked join still depends on an
unresolved implementation choice, `verify` can compare identical native
programs or prove a closed constant fold in the same native context.
Standalone lowering requires enough evidence to evaluate the plan. Older
captures with only a physical-property presence flag report the missing
join semantics. [Proof conditions](../TRUSTED_CORE.md#unstaged-cbo-joins)

Integer and Double join keys compare after promotion to Double when the
join selects that type. The [adapter](relational.py) puts the comparison
in the ON condition and keeps both original payloads. A lossy comparison
cannot justify an exact equality or a shuffle on unconverted values.
Staged joins need BlockHashJoin evidence. For an unstaged shuffle on
promoted keys, check the Final capture with `verify-endpoint` so the
actual cast and routing are available. The [admission conditions](../TRUSTED_CORE.md#unstaged-cbo-joins)
include the treatment of NULL, NaNs and signed zeros.

On a staged join, StreamLookup preserves the probe task through a lookup.
The [routing check](../rbo_verifier/model.py) traces a uniform column-store
layout separately from the value of the join key. The capture must include
the graph and the actual hash algorithm. Older captures reporting missing
source partitioning need recapture. A second lookup may use
`OptionalIf(x = y, x)` for the two equalities `x = k AND y = k`.
The [adapter](lookup.py) checks the projected operands, the guard and
the full set of ordinary equalities before evaluating the physical key.

An ordered ColumnShard read records its direction and item limit in the
execution archive. If its only consumer sorts the complete required integer
primary key in the same direction, each shard can discard everything after
its first J qualifying rows when the task requests at most J. Every discarded
row already has J better rows in that task. The interpreter checks the
effective storage limit, the read predicate's totality, the key bindings
and the stage boundary before applying this rule.

The reader receives a 64-bit request. Only counts from 1 through
4,294,967,295 activate its local limit. Zero and larger values leave
the selection to the remaining operators. In particular,
`ORDER BY id LIMIT 4294967297ul` keeps the full count in TopSort.
See [the storage semantics](../TRUSTED_CORE.md#columnshard-read-limits).

If a private local TopSort uses only a leading part of the key, the adapter
keeps the complete storage order and its effective cap on each modeled
source partition. For example, with key `(a, b)`, `ORDER BY a LIMIT 1` may
choose either of two rows with the same `a`. A storage prefix of one in
ascending order keeps the smaller `b`. A difference between these outcome
sets records a restriction on tie choices. SQL may permit both selections.

An ordered row read retains its full 64-bit limit. Its Merge may use a
leading prefix of the primary key. A private Map can append fields between
the reader and Merge, with any error checks evaluated after the read cap.
A Merge compares the declared keys across input streams and preserves the
order of rows from the same stream.

The type of a new optimizer expression can be absent until the next type pass.
The interpreter derives member types from the bound row, constant types from
their constructors and cast destinations from their YQL descriptors. When
ComputeTypes shows a physical Decimal or integral AVG tuple, the interpreter follows its
union and projection mappings to the original intermediate AVG. The semantic
validator checks the producer, typed null padding, final consumer and result.
Each scalar cardinality guard creates an obligation on its actual input rows.

Ordinary logical [AVG of Double](../TRUSTED_CORE.md#logical-avg-of-double)
accepts stored and computed arguments. A direct cast of a retained integer
can also use the integer AVG rules. With `--explicit-rows`, two orders
can give different sums even on the same bag. The verifier then needs a
replayable difference or reports `UNKNOWN`. Physical Double AVG states
remain outside this path.

Logical [SUM, MIN and MAX of Double](../TRUSTED_CORE.md#logical-sum-min-and-max-of-double)
also accept nullable, required and computed inputs. The row check allows
different addition orders and preserves distinct tied payloads such as
`-0.0` and `+0.0`. For [unstaged split reductions](../TRUSTED_CORE.md#logical-aggregates-split-across-union-all),
the adapter checks intermediate and final SUM, MIN, MAX and AVG. AVG
carries its sum and count through the union, including typed NULL padding.

[Double grouping and DISTINCT](../TRUSTED_CORE.md#logical-double-grouping-and-distinct)
use a common class for signed zeros and a common class for NaNs.
The result can still expose either zero sign or different NaN bits.
The adapter accepts mixed COUNT, SUM, AVG, MIN and MAX with up to two
direct DISTINCT traits. DISTINCT sample deviation requires a single
trait. The `double-distinct` and [`mixed-double`](../BENCHMARK_COVERAGE.md#mixed-double-reductions)
suites in [regression_inputs.py](../tools/regression_inputs.py) include
both unrestricted and filtered arguments.

Logical [SOME](../TRUSTED_CORE.md#shared-visit-order-for-some) supports
integers, Bool, String, Utf8, Decimal, temporal values and Double. All
arguments use one row order. For example, a NULL in one column can cause
its selected value to come from a later row than the other outputs.
See the [shared-order checks](../BENCHMARK_COVERAGE.md#shared-order-some).

Scalar handlers cover booleans, fixed-width integers, String/Utf8, temporal
arithmetic and Decimal. They preserve optional values, lexical bindings,
external parameters, SQL IN collections and checked casts. Normalized DateTime2
operations validate the UDF signature and options. A literal Date cast uses
MiniKQL's numeric field widths. Binary64, symbolic byte operations and dynamic
date parsing use the kernel's abstractions. A proof must hold for every admitted
interpretation. A mismatch that could depend on an abstract value needs
[additional replay](#read-a-function-independent-witness). An unresolved
mismatch or reachable string-length exclusion returns `UNKNOWN`.

The [UTC and interval checks](../BENCHMARK_COVERAGE.md#utc-and-interval-expressions)
cover calendar and clock fields, unit conversions, period boundaries
and casts on required and optional inputs. A cast from Timestamp to
Uint64 preserves microseconds. `DateTime::ToSeconds` returns whole
seconds. The [UTC model](../TRUSTED_CORE.md#utc-dates-and-intervals)
admits derived GMT period boundaries and rejects arbitrary stored
timezones.

The [scalar cast matrix](../BENCHMARK_COVERAGE.md#scalar-cast-matrix)
covers 112 conversions in projections and filters. Integer to UTC casts
check the original value before narrowing. Integer to Bool tests for a
nonzero value. Some other conversions use [typed functions](../TRUSTED_CORE.md#scalar-cast-contracts)
so the verifier can check that a rewrite preserves a call on the same
input. A `Float` output retains its 32-bit payload for projections,
NULL tests, comparisons with `Float` or `Double`, and logical `MIN` and
`MAX`. See [floating predicates](../TRUSTED_CORE.md#mixed-floating-predicates)
for the arithmetic limits and the distinction between ordinary equality,
join peers and observable bits.

The [integer and text suite](../BENCHMARK_COVERAGE.md#integer-casts-and-ascii-case)
covers `SafeCast` between every fixed-width integer type and `String` or
`Utf8`. Integer `ToString` uses the same decimal formatting. A parse can
return NULL on malformed bytes or overflow. Converting an integer to text
and back checks the destination range. The reverse order can drop a plus
sign or leading zeros. The adapter also checks the strict block signatures
of `String::AsciiToLower`, `String::AsciiToUpper` and `String::AsciiToTitle`.

The [Unicode suite](../BENCHMARK_COVERAGE.md#unicode-and-string-predicates)
includes the new RBO `OlapFilterPeephole` query. `Unicode::GetLength`
and `Unicode::Substring` count code points. `Size` and the builtin
`Substring` use bytes. The Unicode operations also include `Strip`,
`ToLower`, `ToUpper`, `ToTitle` and non-growing `ReplaceAll` with a
literal replacement. The eight `Unicode::Is*` character predicates in
[contracts.py](contracts.py) have deterministic but otherwise abstract
results. The `String::Contains`, `String::StartsWith` and `String::EndsWith`
UDFs return false on a NULL first argument. See the [proof rules](../TRUSTED_CORE.md#unicode-text)
for the byte bounds and the limits of the abstraction.

The [OLAP predicate suite](../BENCHMARK_COVERAGE.md#olap-predicate-pushdown)
checks logical tuple comparisons, nested conditionals, integer arithmetic,
mixed floating comparisons and named text UDFs. The [storage reader](olap_predicates.py)
checks the actual filter program. See the [NULL and rounding rules](../TRUSTED_CORE.md#tuple-comparisons-and-columnshard-filters).

For [regular expressions](../BENCHMARK_COVERAGE.md#regular-expressions),
the adapter checks the same [literal pattern and default options](../TRUSTED_CORE.md#regular-expressions)
on logical calls and pushed filters. `REGEXP` searches for a substring.
`Re2::Match` requires the entire input. Once initialized, both return
false on NULL. The [filter initialization rules](../TRUSTED_CORE.md#filter-initialization-and-yql-versions)
cover a literal with unbalanced groups and a date comparison using
`DateTime::Parse` with `%z`. They distinguish the query language version
from the one used by ColumnShard and require the default invalid-pattern
failure probability of zero on older versions.

For [simple ILIKE](../BENCHMARK_COVERAGE.md#simple-ascii-ilike), the
adapter accepts whole-string, prefix, suffix and substring matches on
`String` and `Utf8`. The extracted needle must be a nonempty ASCII
literal without NUL. The [same model](../TRUSTED_CORE.md#simple-ascii-ilike)
covers the pushed String kernels and the fast containment kernel.
An absent input produces false, so `NOT ILIKE` retains the row.

Unary `+`, `-` and `Abs` preserve the input type and nullability.
Integer negation wraps at the input width. Double negation flips the sign
bit even for zero. In binary64 mode the adapter also accepts `Math::Abs`,
`Math::IsNaN`, `Math::IsInf`, `Math::IsFinite`, `Math::Sqrt`, `Math::Floor`,
`Math::Ceil`, `Math::Trunc` and `Math::Round` with their checked AutoMap
signatures. Round accepts positional or named Int32 precision. An omitted
or NULL precision means zero. Double `SafeCast` to any fixed-width integer
checks the input range before truncation and returns NULL on failure.
The [binary64 model](../TRUSTED_CORE.md#binary64-scalar-expressions)
distinguishes numeric equality, null-safe equality and exact result bits.
Static Double `IN` lists require finite Double literals.

Scalar `GREATEST` and `LEAST` require at least two inputs converted to
one common type. Any missing argument gives NULL. The adapter retains
the captured order and MiniKQL's binary evaluation tree. See the
[scalar extrema model](../TRUSTED_CORE.md#scalar-minimum-and-maximum)
for Decimal NaNs and Double ties.

The integer handlers cover `+`, `-`, `*`, `/` and `%` across all pairs of
signed and unsigned 8-, 16-, 32- and 64-bit types. For example, `-7 % 3`
is −1 and `7 % -3` is 1. Both integer division and remainder return NULL
for a zero divisor or signed minimum divided by −1. A mixed calculation
can wrap an operand before this check. See the [integer arithmetic
rules](../TRUSTED_CORE.md#integer-promotion-division-and-remainder).

Bitwise `&`, `|`, `^` and `~` accept unsigned integers. The result uses
the widest input width. Shifts `<<` and `>>` and rotations `|<<` and `>>|`
require a nonnullable Uint8 count. Signed shift inputs reach the adapter
through a same-width unsigned `Convert`. A shift by the width returns zero.
Rotating by the width preserves the input. See the [bitwise model](../TRUSTED_CORE.md#integer-bit-operations)
and [reproducible checks](../BENCHMARK_COVERAGE.md#bitwise-expressions).

`DecimalMod` accepts a matching Decimal divisor or an integer. It preserves
the dividend's scale and propagates NULL. A present zero divisor produces
Decimal NaN. In binary64 mode, Double `%` uses a deterministic function of
the input bits. This supports proofs that preserve the calculation.
Changing it can yield `UNKNOWN` when the result depends on the numerical
value of `fmod`. Ordinary `COUNT` can observe a Double's presence without
comparing its bits. See the [remainder rules](../TRUSTED_CORE.md#decimal-and-double-remainder).

At the logical pair boundary, catalog keys and grouping keys can establish that
a join has at most one matching row on one side. The verifier then allocates
one candidate per row of the other side. The verifier can also prove equivalence
before allocating intermediate rows. Its `logical_bag_congruence` method tracks
row multiplicities through products, filters, projections and unordered UNION ALL.
It recognizes eligible IN and EXISTS rewrites to semi-joins, keeps outer-join
predicates attached to the correct side, and checks the cardinality of scalar
subplans. A lookup returning zero or one ordered value can use keyless MIN.
Its one output, including NULL on empty input, preserves the outer row count. Matching sort expressions and limits then
give the same possible top-K results, including the choices among ties.

Original TPC-DS Q58 also proves with multiple qualifying dates. For each of
its three IN sets the logical week filter scans the date table that supplies
the scalar. A multi-row scalar therefore has a consumer. The physical stage
counts every matching date before emitting its checked join key. The verifier
compares these error conditions and then proves equality of successful
results using the zero-or-one scalar value.

For the logical comparison, `logical_membership_scalar_congruence` checks
this argument before and after scalar inlining, IN conversion and join
extraction. It also proves Q58 directly from Initial to the last logical
plan. The comparison needs no uniqueness assumption on the calendar.
An independent or possibly empty probe can hide a failure, so this method
requires evidence that a lookup row also reaches the equality test.

The same method recognizes COUNT DISTINCT expanded into grouping and counting,
modular integer sums, ANSI Rank and whole-partition Decimal SUM and AVG.
Bounds on group size and input magnitude establish when accumulation stays
exact across different visitation orders. A matching integral AVG over a single
scan can also preserve the original visitation order. A completed structural
proof allocates symbolic table slots only if a diagnostic requests their values.
When a rule cannot establish its premises, the verifier evaluates rows and
checks errors and model exclusions.

The column-store benchmark has 22 TPC-H queries and 99 TPC-DS queries, with
124 result roots. On main at `0f7c97f0800`, capturing all 19 logical stage
boundaries in data-query mode gives 2,356 original-to-stage comparisons. The same saved inputs can be replayed
after editing Python. Solver verdicts apply to each result root, stage and row
bound individually.
Physical stages, effects and unsupported expressions cause an explicit error.

Compare retained logical archives directly, with the original logical query
as the observation anchor:

```bash
python3 -m native_adapter verify initial.native.json candidate.native.json \
  --observation initial.native.json --rows 2 --solver /existing/z3 \
  --timeout-ms 10000 --construction-timeout-ms 120000
```

For the [standalone build](../README.md#check-a-captured-rule-change),
replace `python3 -m native_adapter verify` with `kqp_rbo_verify --native`
or `python3 -m native_adapter verify-endpoint` with
`kqp_rbo_verify --native-endpoint`. The binary packages the same loader
and proof code. Z3 remains an external executable. To check a built
binary from the verifier directory, run

```bash
RBO_VERIFY_BINARY="$PWD/bin/kqp_rbo_verify" python3 dev.py --suite workflow \
  --solver /existing/z3 --require-solver --filter '*StandaloneTest*'
```

The verdict records the archive hashes and uses the
`OPTIMIZER_TRANSFORMATION_PAIR` scope. When the initial archive is the left
input, the verifier reuses its parsed plan and ordering observation. The same
check on saved outputs from `lower` uses `python3 -m rbo_verifier` with
`--diagnostic-transformation-pair --diagnostic-observation-snapshot initial.json`.

When comparing two later boundaries, the original plan supplies the result
schema and determines whether the query observes a sequence. For a terminal
logical Sort or TopSort, the adapter can derive that interface from the typed
input to the sort and the Root, Map, Filter and Limit operators above it. A
successful receipt using this path records `observation_source=native_terminal_sort`.
Unsupported predicates and correlated subqueries below that sort can then stay
uninterpreted in the original plan. Both compared plans still undergo full
translation. The verifier checks the original catalog, output names, types,
nullability and external parameter declarations against the pair. An explicit
unordered-result flag selects bag comparison while preserving the rows selected
by LIMIT. For a fully lowered logical original, the verifier reads the same
observation from its validated result operators without allocating input rows.
Sort and ordered UnionAll produce sequences. Filters and limits retain their
input's ordering contract. A logical Window, rank or ROWS calculation drops
the public sequence even when its input is sorted. This analysis supplies only
the observation. Proving a rewrite still requires comparing the two plans.

The ordinary endpoint verifier rejects these logical-only final snapshots. An
adjacent transformation proof is not a proof of the full optimizer pipeline.
Existing fully exported semantic endpoints continue to use the offline corpus
runner directly, including physical StageGraph semantics.

For an end-to-end run, pass `--rbo-final` to the capture tool. It records
the initial and physical final boundaries for every optimizer root during
ordinary preparation. Each boundary in `attempt.json` identifies its native
archive, root ordinal, result slot and, when supported, semantic snapshot.
A rejected boundary leaves the other roots available for inspection.
For a single result use `python3 -m rbo_verifier INITIAL.json FINAL.json`
with the two semantic snapshots, `--rows` and `--solver`. For multiple
results the bundle checker also verifies the shared input and result-slot order.

A single-result capture can also be checked directly from the two native
archives. A staged archive needs the audited `execution` payload, including
the scan predicates and limits, stage membership, ports, routing and merge
ordering. When a pushed range or OLAP filter exceeds the semantic exporter's
grammar, the native capture retains the route and marks the original
expression for offline interpretation. For a scalar OLAP filter kernel the
reader binds its positional arguments to the captured read columns and checks
the YQL expression, including NULL handling. Earlier staged archives with
an execution error need a fresh capture for this path.

```bash
python3 -m native_adapter verify-endpoint native-structure-0.json native-structure-1.json \
  --rows 1000 --solver /existing/z3 --construction-timeout-ms 12000 --timeout-ms 6000
```

To check every client result slot from one saved Final capture, run

```bash
python3 -m native_adapter verify-endpoint --capture /path/to/attempt.json \
  --rows 1000 --solver /path/to/z3
```

The report pairs the Initial and Final native files by result ordinal. All slots
share the same database, parameters and routing. The verdict records the report
digest and both archive digests per slot. Missing result slots and captures with
auxiliary roots are rejected. Keyed joins use the captured routes. Residual
join predicates require the selected BlockHashJoin implementation. The reader
also checks each Replicate stage output against the producer port index.

For [staged Decimal keys](../TRUSTED_CORE.md#physical-decimal-keys)
the verifier models the stored coefficient comparison on main. In
particular, two NaNs can match where scalar equality would fail.
The endpoint checker can first search the whole result bundle with
one row per table. A mismatch carries `witness_row_bound = 1`.
A proof of this smaller case leaves larger bounds open.

Use `--row-bounds 1 2 4 10 1000000` in place of `--rows 1000` to check a
series of bounds on the same Final capture, two endpoint archives or a
transformation pair. For a rule pair, supply the original observation along
with both snapshots. The endpoint command reads both archives once and
attaches their hashes to the results. A large bound can reuse a concrete
mismatch at a smaller cap, recorded in `witness_row_bound`.
For a scalar check on the broadcast build of a native block join,
a single large `--rows` request can also produce this field. If the
requested model is too large, the verifier can retry all result slots
with up to two rows per table, retaining every input restriction.
Only a concrete counterexample carries over to the requested bound.
See the [build-side demand check](../TRUSTED_CORE.md#scalar-timing-and-complete-results).

For a positive LIMIT on a merge of local TopSorts, the checker can also
prove that a block join must consume both input streams. When one stream
carries a live scalar check, it first tries two rows per lookup source
with other tables empty. A counterexample reports these smaller caps in
`witness_table_row_bounds` and keeps the requested domain in `row_bound`
and any `table_row_bounds`. An inconclusive search or a proof for that
smaller domain leaves the full comparison to run. The [TPC-DS endpoint
checks](../BENCHMARK_COVERAGE.md#physical-endpoint-results) give examples.

Use `--explicit-rows` on a small bound to [audit the result](../README.md#cross-check-a-structural-proof-with-z3).
It evaluates all result slots with the captured routes and original sorts.
Each requested bound gets a separate SMT obligation. Structural proofs,
one-row reductions, proof reuse and witness reuse are disabled. For some
arithmetic comparisons the verifier can first
[look for a small witness](../TRUSTED_CORE.md#trying-one-row-per-table)
by requiring every slot after the first in each table to be absent.
It checks the original formula at the requested bound, so the resulting
counterexample still reports that bound. Failure to find a difference
leaves the full check to run. An explicit
request above the row construction limit returns `UNSUPPORTED`.
The default checker reports `solver_row_bound: 1` when it can justify
[one-row SMT](../TRUSTED_CORE.md#one-row-smt-for-distinct-and-limit)
for an entire bag, including a supported physical DISTINCT and LIMIT.
For a global scalar, `solver_row_bound` can describe a smaller check
after proving successful result equality at the requested bound. The
solver must rule out a scalar cardinality error that could go unread.
The [bound](../TRUSTED_CORE.md#bounding-the-rows-needed-for-an-unread-global-scalar)
counts the source rows needed to produce two lookup rows. A scan
needs at most two. A [self-join](../BENCHMARK_COVERAGE.md#joined-scalar-lookups)
can need four. An inner join of two different base tables can still
use a bound of two per table.
This also covers [DISTINCT scalar lookups](../BENCHMARK_COVERAGE.md#distinct-scalar-lookups).
For example, two distinct values of a nullable column guarantee at least
one non-NULL value. A probe of the same table that skips only NULLs
must then read a returned scalar. If the probe also skips 7, a lookup
containing only NULL and 7 can fail without a read.

A returned global scalar is shared by all rows. For example, when
both the lookup and probe read the same unfiltered table, two lookup
rows guarantee a read under `ORDER BY id LIMIT 1 OFFSET 1`. Increasing
the offset to two allows the page to be empty. A comparison below the
full sort can still require the scalar on that same input. See the
[page checks](../BENCHMARK_COVERAGE.md#global-scalars-on-a-sorted-page).

For opaque calls, `equivalence_condition` can name the function results
that still need comparison if the solver returns `UNKNOWN`.

```bash
python3 -m native_adapter verify before.json after.json --observation initial.json \
  --row-bounds 2 1000000 1000000000000000000 --solver /path/to/z3
python3 -m native_adapter verify-endpoint initial.json final.json \
  --row-bounds 1 2 1000000000000000000 --solver /path/to/z3
```

To prove through saved logical intermediates, add one `--via PLAN` per
intermediate in order. The command first tries a direct structural proof
or a single-row reduction. Before spending the general SMT budget on the
endpoints, it tries to prove each adjacent pair. If a link fails, the
checker can still solve the original endpoint problem with its full budget.
Each link gets the same row bound, input restrictions, original observation
and per-comparison timeouts. A composed result has
`proof_method: native_pair_chain`. Its `proof_chain` lists the actual plan
digests and the method and observation proved for each link. A failed
link is recorded in `chain_stopped` if the direct comparison also remains
inconclusive. Only
the direct comparison can establish that the two endpoints differ.

The command pins the admitted inputs and checks the largest bound first.
Each transformation-pair result identifies the before, after and observation
archives by digest once all three have loaded. A proof covers every database within its
bound, so smaller requested bounds can cite that result with
`implied_by_row_bound`. A decoded counterexample also refutes larger
requested bounds on the same capture. A larger unresolved check can cite it
with `witness_row_bound`, preserving the larger check's table caps. Each
direct check has its own construction and solver deadlines. The JSON array
follows the requested order.

For a decoded counterexample, `witness_error_side` names the plan that
fails. For example, `after` means all legal executions of the rewritten
plan fail and all executions of the original succeed in the witness
model. Both plans must admit an execution. For buffered results the
label applies to the whole query. A single failed slot hides all rows.

A missing label leaves the cause open. Successful results may differ,
or a plan may both succeed and fail depending on the schedule. The
verifier can also omit the label when computing the direction would
require quantified or large model expressions, or when the direction
could depend on an abstract function. See the
[direction check](../TRUSTED_CORE.md#which-plan-failed).

An `UNKNOWN` result can include `in_domain_proof_method`. This means the
plans agree on every input within the bound where all model exclusions
are false. The method is `smt` for a restricted solver proof or
`logical_guarded_congruence` for a structural proof using checked scalar
lookups. The `reason` describes what remains open. In particular, when a
scalar can return two rows, the verifier may still need to establish
whether both plans evaluate it. Count this comparison as inconclusive.

If the lookup is guaranteed to return at most one row, the verifier can
prove that its COUNT guard always passes. For example, a calendar dependency
can bound the DISTINCT month lookup in [TPC-DS Q6](../BENCHMARK_COVERAGE.md#sufficient-conditions-for-the-open-logical-comparisons).
Use `--determines` only when the data satisfies the stated dependency.

After finding an example, the verifier can trace the checked lookup
to its storage table. When a lookup groups by its values before
counting, the verifier first tries a dependency from the lookup key
to those values. Other candidates include a per-key row limit,
a dependency for a filtered DISTINCT or unique key, or a single
input row for an unkeyed lookup. If the full pair proves again, the verdict
includes `restricted_proofs.scalar_lookups`. The top-level `UNKNOWN`
still describes the original comparison.

For [Decorrelation 68](../BENCHMARK_COVERAGE.md#diagnosing-scalar-cardinality-gaps),
`--determines /Root/t2:b=c` permits repeated rows with the same `b`
and `c`. They form one group. For the ungrouped lookups in 67 and 69,
two identical values still count twice. Those lookups need the stronger
`--max-key-rows /Root/t2:b=1` condition.

For a SELECT list with several scalar subqueries, `logical_returned_scalars`
checks each scalar together with the output fields that determine its
value. The [proof](../TRUSTED_CORE.md#several-scalars-in-one-result-row)
requires every check to reach the result. A failure at any required
lookup fails the entire result. When a producer might check an unused
group, look for `guard_example.failed_guards`. The [generated examples](../BENCHMARK_COVERAGE.md#several-scalar-lookups-in-a-select-list)
include cases where decorrelation changes which groups are computed.

For an `UNKNOWN` involving `UNWRAP`, check `unwrap_timing_example`.
Its `witness` contains a NULL discarded by a filter or page. The listed
`eager_failure_sides` fail when checking every row at the indicated Map.
Both plans succeed when checking only returned rows. If both sides
are listed, timing matters even though the eager failures agree.
This is conditional evidence. See `restricted_proofs.not_null_columns`
for an independently checked proof and replay command arguments when
you know the relevant stored values are always present.

For logical pairs at two rows or more, `guard_example` can show an input on
which a scalar cardinality check can fail. The search first tries at most
two rows across all tables together. If those do not suffice, the
search can use the full sample, including several rows of a self-join.
The nested `sample_bounds`
and `witness` describe that input. Each entry in `failed_guards` gives
the plan `side`, the `node` and the failed `condition`. A `producer_count`
exceeds one. An `unprobed_group` exceeds one without a required read of
the failing value. A probe can be absent, match another key or have a
NULL comparison operand. A checked field returned directly to the
caller must be read even for a NULL payload. An `unread_page` example
shows a failing lookup that a permitted result page can omit. Check
the probe order, LIMIT and OFFSET on the original plan. The
[page proof](../TRUSTED_CORE.md#scalar-timing-and-complete-results)
can retain extra probe rows in the solver to preserve the positions
of skipped and returned rows.
For example, in
`WHERE t1.c > (SELECT t2.c FROM t2)`, two rows of `t2` cause an error
when a required `t1.c` reaches the comparison. With an empty `t1`, the
result depends on whether the producer checks the count eagerly.
The conditional proof still covers
the requested `row_bound`. The example does not establish that the plans
behave differently. To investigate when the plans demand the value, use
[`find-scalar-input`](#checking-when-a-logical-rewrite-demands-a-scalar).

For a transformation pair with a scalar subquery, add `--search-scalar-witness`
to either form. If a requested domain is inconclusive, the verifier can make
one extra attempt with at most two rows per scalar source table and one in
each other table. This leaves enough rows for a cardinality error and a
consumer that can demand the scalar. The extra check uses the same solver and
construction budgets and honors every original input restriction. Only a
decoded counterexample carries over. Its `witness_table_row_bounds` records
the search caps, while `row_bound` describes the requested domain. An
unsuccessful search leaves the original verdict in place. The verifier skips
this extra search when it has already proved agreement outside all exclusions.

If a direct pair remains inconclusive, the same flag can also return
`scalar_timing_example`. This is a replay candidate under the
[two timing hypotheses](#checking-when-a-logical-rewrite-demands-a-scalar).
Read `conflict` to see which choices the example rules out.

| Conflict | What to compare |
|---|---|
| `producer` | The plans disagree on success versus error when all checked projections check at their producers. |
| `consumer` | The plans disagree when they delay the checks to the modeled consumers. |
| `every_fixed_placement` | Each projection can choose either timing independently. Every fixed choice fails on the populated or the lookup-only database. |

Use `candidate.witness` for the populated database and, when present,
`lookup_only.candidate.witness` for the second one. The automatic search
tries the paired case with at most eight rows in total and at most one
row per table outside the checked lookups. It then tries a single input
with up to two rows per table. Both attempts use one solver budget.
For a larger search use [`find-scalar-input --paired`](#testing-whether-any-fixed-choice-of-check-timing-works).
The diagnostic never changes the ordinary exit code or verdict.

For a `producer` or `consumer` conflict, the verifier also tries to
prove equivalence under the other timing. Without a conflict it can
check each projection's timing independently. A `scalar_timing_proof`
with status `VERIFIED_BOUNDED_CONDITIONAL` covers both errors and
successful results at its own `row_bound`, including your input
restrictions. Automatic SMT checks use up to two rows. A structural
proof may cover a larger bound.
In a sweep, `implied_by_row_bound` identifies a larger proof reused
at a smaller bound. To replay the proof, run
[`verify-scalar-timing`](#checking-when-a-logical-rewrite-demands-a-scalar)
with the same plans, observation and bounds, passing the reported
`timing` to `--timing`.

### Replaying a restricted proof

Each entry in `restricted_proofs` is a separate sufficient condition.
Use **all** the bounds in one entry together. The `replay_bounds` array
replaces `--rows` or `--row-bounds` and all six input restriction options.
It includes restrictions from the original command. Keep the same plan
files, observation, solver and any UDF contract. Check the returned plan
digests against the original verdict.

For example, the generated `stage.00-scalar-13.sql.r0` pair can return
`["--rows=2", "--max-key-rows=/Root/rhs:k=1"]`. With `pair` set to the
case directory, replay it from the verifier directory.

```bash
python3 -m native_adapter verify "$pair/before.json" "$pair/after.json" \
  --observation "$pair/before.json" --solver "$z3" \
  --rows=2 --max-key-rows=/Root/rhs:k=1
```

The proof applies only if each key in `rhs` occurs at most once.
The cap groups NULLs together. A nullable UNIQUE constraint that permits
multiple NULLs may be insufficient. Raise the cap to two to recover the
original ambiguity.

Pass each array element as one argument. The verifier uses a short
table path only if it resolves unambiguously. It omits the array when
the command-line syntax cannot express the exact proved bounds.

### Choosing a smaller bound for one table

Add a repeatable table cap when one input needs a smaller bound. For example,
`--rows 1000000 --table-rows /Root/test/ds/date_dim=1` checks up to a million
rows in every other table. The `table_row_bounds` verdict field identifies
the capped base tables by their complete catalog identities. A synchronous
index inherits its base table's cap. With `--row-bounds` each table takes the
smaller of its cap and the current bound.

For a returned name built from two stored columns, the proof compares both
the concatenated value and its possible length error. It checks which rows
can reach the projection on each side. TPC-DS Q84 passes through a bound of
10 rows per table, where its joining input fits the terminal limit of 100.
Generated Q84 variants with an empty or one-byte separator, or with one name
replaced by a literal, prove at one million rows per table. In these cases
the concatenation fits the native byte limit even on the longest stored
names. Keeping the original two-byte separator and removing the SQL LIMIT
also proves at one million because the final Merge returns every sorted row.

With only `customer` on DataShard, the original Q84 proves at 10¹⁸ rows per
table. Each stored name fits in 16 MiB. On ColumnShard, a pushed byte-length
filter that restricts either name to 2,147,483,646 bytes also suffices at that
row bound. Raising the cutoff by one leaves an open case. The two longest
column-store names and the two-byte separator exceed the native unsigned
32-bit string limit by one byte.

For a plan that already filters on the combined length,
`LENGTH(x) + LENGTH(y) <= 4294967293u` leaves room for the two-byte
separator. The two stored lengths fit together in `Uint32`. Adding
`2u` *inside* the comparison against `4294967295u` can wrap to zero.
Widening to `Uint64` before that addition preserves the sum. The
[generated checks](../BENCHMARK_COVERAGE.md#combined-byte-limits)
cover these cases. Original Q84 has no such length filter.

### Checking a large physical plan

Start with the complete Final capture. The checker pairs results by
ordinal and keeps the original routing, parameters and table identities.
For example, on ClickBench Q10 run

```bash
verify=ydb/core/kqp/opt/rbo/verification/bin/kqp_rbo_verify
"$verify" --native-endpoint --capture "$q10" --solver "$z3" \
  --row-bounds 1000000 1000000000000000000
```

The smaller comparison proves. At the larger bound, regrouping integers
in AVG may change the rounded result. The command returns exit code 2
and `UNKNOWN`. Read `reason` first. The `construction_limit` field explains
why the explicit row model could not finish the comparison.

* Each entry in `restricted_proofs` proves the whole query with **all**
  restrictions in that entry. Entries are alternatives. For example, the
  `key_rows` proof permits 10¹⁸ rows per table if each RegionID occurs
  at most 274,877,906,945 times. The cap includes NULL as a key.
  For multiple integer AVG or STDDEV_SAMP results on one group, the
  verifier tries a common cap and checks the original endpoints again.
  With an unrestricted Int64 argument this can be two rows per key.
  A `uniform_rows` proof limits every table, including unrelated inputs.
  For joins, look for `integer_ranges` as well. A range can require a
  cap on the driving table in the same entry. For a query with several
  results, the verifier checks the same bounds on every result slot.
  For example, both TPC-DS Q39 results prove with at most four inventory
  rows per item and warehouse. This allows two rows in each of two months.
* A `conditional_proof` establishes equivalence if the listed Initial
  groups, lookups or strings meet the stated condition. The `results`
  array covers every slot. A `compact_rounding_example` gives two ways to
  reduce an Initial group. It leaves open which reductions the physical
  plan can realize.
* On a single result, `schedule_independent_projection` lists columns
  proved **together at the requested bounds**, including row multiplicity
  and any required ordering. Positions start at zero. For example, on
  TPC-DS Q17 the grouping keys and all three counts agree. The averages,
  deviations and their ratios remain open. The whole result stays `UNKNOWN`.
* For a direct read, `initial_rounding_example` can show three concrete
  rows, the stored grouping columns, and the two orders of the argument
  values in `reductions`. Each order has a decimal `result` and an exact
  `result_hex` for the binary64 value. For example, sample deviation of
  0, 1, 3 and of 1, 3, 0 differs by one binary64 step. This explains why
  the order-independence condition failed. A plan counterexample would
  also require proving that one plan excludes an observable result that
  the other permits.

Replay the per-key result, or use the reported `command` to check the
AVG condition against a complete export. Keep any restrictions you supplied
on the original command. For a two-archive endpoint, the restricted proof
can also be replayed with those files. The conditional source check uses
the full capture manifest.

```bash
"$verify" --native-endpoint --capture "$q10" --solver "$z3" \
  --rows 1000000000000000000 --max-key-rows /Root/hits:RegionID=274877906945
"$verify" --native-condition verify-avg-inputs --capture "$q10" \
  --rows 1000000000000000000 --source-utf8-csv /Root/hits hits.csv
```

The second command also runs as `python3 -m native_adapter verify-avg-inputs`
with the same arguments. Without the CSV it returns
`VERIFIED_BOUNDED_CONDITIONAL` when the implication holds. A source
check can give `VERIFIED_BOUNDED_FOR_SOURCE_CSV` for the supplied data.
On failure, check `reason` and the group details in `source_csv_check`.
See the [physical benchmark results](../BENCHMARK_COVERAGE.md#physical-endpoint-results)
for the other verified restrictions.

### Checking concatenated lengths on eligible rows

For a logical transformation pair, the ordinary `verify` command can
prove that every eligible name must be evaluated even if the result
limit discards some rows. Try the Q84 rewrite from Sort and Limit to TopSort.

```bash
pair="$corpus/cases/tpcds-q84-r0-s0-logical-rewrites-ii"
plans=("$pair/before.json" "$pair/after.json" --observation "$pair/observation.json")
python3 -m native_adapter verify "${plans[@]}" --solver "$z3" --rows 1000000000000000000 \
  --table-rows /Root/test/ds/customer=10 --table-rows /Root/test/ds/store_returns=11
```

The other four tables can each contain up to 10¹⁸ rows. With the two
caps above, the other nine customers contribute at most 99 rows. Every
eligible customer's name therefore occurs in every valid prefix of 100,
including ties. Exchanging the caps lets ten customers fill all 100
positions. In that case the proof needs more information about the
possible length error. If the row model exceeds its construction budget,
`verify` can report `UNKNOWN` with a `conditional_proof` identifying the
required byte limit. When the verifier can trace the arguments to stored
Utf8 fields, it also tries to prove the original comparison with explicit
byte caps. In Q84 the `restricted_proofs.max_text_bytes` replay limits
only `customer.c_first_name` to 2,147,483,646 bytes. One more byte leaves
the comparison open.

For the earlier filter pushdown, set `pair` to
`$corpus/cases/tpcds-q84-r0-s0-push-filters-before-inlining` and rerun
the commands without the two `--table-rows` options. Both plans feed
the same rows in the same order to the same name calculation, sort and
limit. That proof needs no byte cap at 10¹⁸ rows per table. The later
TopSort rewrite can change which discarded names are evaluated. For
names assembled from several scans, the verifier also checks whether
a unique lookup fixes all components before other joins duplicate the row.

Use `verify-concat-inputs` to check a logical pair directly under this
condition. The report lists the affected projections in
`before_concat_inputs`. For a whole logical plan, supply the Initial
archive as both the before plan and the observation.

```bash
python3 -m native_adapter verify-concat-inputs "${plans[@]}" --rows 1000000000000000000
python3 -m native_adapter verify-concat-inputs "${plans[@]}" --rows 1000000000000000000 \
  --source-utf8-csv /Root/test/ds/customer customer.csv
```

For a complete buffered result, use `--capture` instead. The verifier
matches the joined and filtered input and the typed expression to the
Final producer. Each JSON entry names the Initial node, input and output.
Add `literal_bytes` to the byte lengths of the listed columns on that row,
using the corresponding `if_null_bytes` for NULL. Repeated column entries
each contribute to the sum. Use arithmetic wide enough to compare the sum to
`max_bytes` without wrapping. An empty list means the result proved
unconditionally.

```sh
python3 -m native_adapter verify-concat-inputs --capture "$q84" --rows 1000000000000000000
```

For Q84 this proves both returned columns through 10¹⁸ rows per table if
every customer surviving the joins has at most 4,294,967,293 bytes of first
and last name combined, counting NULL as zero. Check all qualifying customers,
including those beyond the first 100 results. Each field can reach its
ColumnShard maximum on a different row. Customers eliminated by a join or
filter contribute no length condition.

When all operands trace to the same stored Utf8 row, the report also lists
the base table and its column names in expression order under
`source_utf8_row`. Supply a complete plain UTF-8 CSV export of that table
to discharge the byte condition without executing the joins. Each row of
the export must contain the stored text verbatim under its named header.
Standard CSV quoting, embedded newlines and repeated source fields are
supported. For a sharded export, repeat the option with the same table and
one file per shard. Use `--csv-delimiter '|'` for YDB TPC-DS generator files.

```sh
python3 -m native_adapter verify-concat-inputs --capture "$q84" \
  --rows 1000000000000000000 --source-utf8-csv /Root/test/ds/customer customer.csv
```

`VERIFIED_BOUNDED_FOR_SOURCE_CSV` covers the complete captured output when
the named table is populated from these source rows and all tables satisfy
the displayed row bounds. The other tables may contain arbitrary rows
within those bounds. The check hashes the files, counts their records and
reports the largest joint width per expression. Each occurrence of a field
contributes at least its NULL fallback width. This conservatively covers
different import NULL markers. Additional user-supplied value or key
assumptions retain the conditional verdict. Operands from opposite sides
of a join require the original joined-row condition.

For subsequent proofs on the same data, the measured per-column byte
maxima can also be supplied directly via `--max-text-bytes`. On the
12-million-customer SF1000 export, first names fit in 11 bytes and last
names in 13. The full Q84 endpoint proves with the first-name bound alone.

Add `--csv-size-only` for a proof over all valid UTF-8 exports with the
named headers and shard size limits. Every record must have all the header
fields, with no decoding or expansion beyond CSV unquoting. This mode
reads the headers and file sizes. It returns a row-count upper bound for
each shard. Distinct fields of one row occupy disjoint bytes in that
shard, and the verifier counts repeated arguments and every possible
NULL fallback. It reports `VERIFIED_BOUNDED_FOR_CSV_SIZE_LIMITS` when
these bounds suffice. Record mode reads every row and hashes the actual
files, giving tighter bounds when size alone is inconclusive.

For grouped aggregates split across a padded UNION ALL, the verifier compares
each contributing branch with the corresponding logical aggregates, including
their group keys. This establishes that each group has a value in every
required lane before the final aggregate unwraps it. The comparison also
checks the shuffle that brings equal keys together and the arithmetic bound
for an integral AVG with a Double accumulator.

The endpoint verifier can prove that a partitioned join and two-phase aggregate
implement the logical plan before it allocates table slots. It checks which
side of a join is broadcast, the hash routing of both inputs, the keys and
traits that combine partial groups, and the ordering at a merge. Unsupported
routes and arithmetic outside the proved aggregate bounds use the task evaluator.

## Check a new pure UDF

First try the original pair without additional assumptions. If the only
blocker is a UDF, review its implementation. It must return a value or SQL
NULL for every legal argument tuple, including NULLs allowed by its signature.
It must have no observable effects or hidden inputs such as a clock, random
state, locale, service, session setting or call position. Throwing functions
need an explicit error model. A CSE flag alone cannot establish this contract.

For example, after checking those properties for a hypothetical
`Example.Score`, put the following assertion in `assumptions.json`.

```json
{
  "format": "total-deterministic-udfs-v1",
  "functions": [
    {"name": "Example.Score", "args": ["Int32"], "result": "Int32?", "automap": true, "blocks": false}
  ]
}
```

```bash
python3 -m native_adapter verify before.json after.json --observation initial.json \
  --assume-total-udfs assumptions.json --rows 2 --solver "$solver"
```

`automap` describes the first parameter flag. Optional lifting still has
to appear in the captured expression. Each entry describes one normalized
overload with 1 to 16 Boolean, integer, temporal or String/Utf8 inputs and
one output. Append `?` for a single optional layer. Run configuration and
user types must be Void. Both copies of the signature, the settings,
argument expressions and result must match. A descriptor cannot replace
an existing reviewed overload. The archive cannot declare assumptions.

Every comparison using this option records the supplied entries and file
SHA-256 in `assumptions` under `kind=total_deterministic_udfs`. The
`assumed_total_udfs` field retains the same contract for older readers.
The result depends on **all** entries, even if a proof never visits a
particular call. A proof reports `VERIFIED_BOUNDED_CONDITIONAL` and a
witness reports `COUNTEREXAMPLE_CONDITIONAL`. This applies to every row
bound, including implied bounds. Exit codes remain 0 and 1 respectively
when the caller supplies the file. An inconclusive check stays `UNKNOWN`.

A shared uninterpreted function gives equal results on equal typed arguments, including
input presence. Neither injectivity nor a particular distribution follows.
If a mismatch could depend on an abstract value the result is `UNKNOWN`.
The verifier can recover a witness when it proves the same input forces
a mismatch for every implementation satisfying the contract. For example,
dropping a filter can add a row regardless of the digest in its output.
Changing a hash argument may have no effect if the two inputs collide.
Unrecognized calls still produce `UNSUPPORTED` without a matching contract.

### Row list parameters

The logical adapter accepts a direct external `List<Struct<...>>` in
`AS_TABLE`. The usual offline command works for queries such as

```sql
DECLARE $rows AS List<Struct<id:Int32,value:String?>>;
SELECT id, COUNT(value) AS n FROM AS_TABLE($rows) GROUP BY id;
```

The [input relation](../TRUSTED_CORE.md#row-list-parameters) is named
`AS_TABLE($rows)`. The `--rows` bound applies independently to each
list and stored table. Quote the name in shell arguments, for example
`--table-rows 'AS_TABLE($rows)=1'`. A counterexample includes an array
under `witness["AS_TABLE($rows)"]`. Bind that array as the value of
`$rows`, including any duplicate elements. Scalar parameters still
appear under `parameters`. Two scans of the same parameter always use
the same array. The logical comparison observes bags unless the query
asks for ordering. This support excludes arbitrary list expressions and
physical stage inputs.

A constant empty list is a separate case. The logical and staged readers
recognize a typed `List` with its row descriptor and zero items, as in a
folded `LIMIT 0`. They check the output names and types and emit zero
rows. A native `EmptySource` without any input still emits the single
empty tuple used by a query such as `SELECT 1`.

### Read a function-independent witness

When a counterexample has `"witness_method": "function_independent"`, the
verifier checked the reported rows and scalar parameters against every
allowed interpretation of the calls. You can use those inputs directly.
The witness gives no particular return value for a UDF. When
`witness_error_side` is present, a separate check proved the same plan
fails for every admitted interpretation on these inputs. The direction
can remain open even if the mismatch itself is certain.

For [`scalar_guard_separation`](../TRUSTED_CORE.md#separating-results-with-an-optional-scalar-error)
one logical result may fail a scalar count check. Even if that check
is skipped, the results differ. The report leaves `witness_error_side`
unset because proving the difference requires no choice of error timing.

For `"witness_method": "disjoint_outcomes"` the verifier also checked
every possible pair of execution orders on the supplied input. Both
plans admit executions and have no common result, even a shared error.
For example, a rewritten join can drop the NULL partition of a window
regardless of how the engine rounds its AVG. A Double input uses the
same 16 lowercase hexadecimal digits as a plan literal. For example,
`{"bits":"8000000000000000"}` preserves negative zero. The verifier
leaves the arithmetic functions free during the direction check too.

The method `binary64_ground_replay` checks the same execution and
disjointness conditions using [a few exact arithmetic results](../TRUSTED_CORE.md#checking-a-witness-with-abstract-functions).
For example, removing the filter `x % 2.0 > 0.0` changes the result on a
row with `x = 2.0` (`{"bits":"4000000000000000"}`). A mismatch that
requires choosing an arbitrary NaN payload remains `UNKNOWN`.

Suppose two filters both require `x = "café"`.
If one requires `EndsWith(x, "é")` and the other requires its negation,
one row with that value distinguishes them regardless of the answer.
If the second predicate instead negates `EndsWith(x, "a")`, both filters
accept exactly the same rows. The verifier can prove this by evaluating
the two suffix tests on the literal bytes. For arbitrary inputs, the
functions can still admit multiple interpretations.
See the [native example](tests/test_contracts.py)
and [replay checks](../TRUSTED_CORE.md#checking-a-witness-with-abstract-functions).

## Adding an API in Python

`lower.py` separates structural decoding from reviewed scalar handlers. A handler
receives typed, already-lowered operands and returns a typed semantic expression.
The adapter checks its result against the captured native annotation, then the
existing semantic IR validator checks the complete plan. Handlers are part of
the trusted semantic implementation and require independent semantic tests.

The `bool_xor` handler lowers two Bool operands to negated equality.
Either NULL makes the result NULL. The fixture test first removes `Xor` from the
registry and observes rejection, then adds the handler and lowers the identical
saved graph. No native export rule changes.
The API accepts an explicit handler mapping for experiments; the CLI uses only
the checked-in, source-pinned default mapping and never loads executable code
from an archive.

```bash
RBO_Z3=/existing/z3 python3 -m unittest discover \
  -s ydb/core/kqp/opt/rbo/verification/native_adapter/tests \
  -t ydb/core/kqp/opt/rbo/verification
```

The Python unit tests use synthetic native structures for scoped mutations.
The compiled `NativeStructurePersistsTypedLogicalConformanceFixtures` test
writes paired native and semantic exports of filtered, unfiltered and
aggregate/sort/limit plans. Compare each pair with its logical root as the
observation. Removing the filter or changing the analytical limit from 1 to 0
produces a counterexample at two rows per table. Benchmark coverage is measured
separately by importing captures from the query directories.

## Native type annotations

When the semantic exporter rejects a catalog column such as Double, native
capture can still record the Initial operator and expression types. The
capture obtains the native catalog and runs the same RBO type computation
used on a typed logical tree. The offline adapter checks the recorded types
at both endpoints. A Double storage column selects explicit binary64 mode
even if the optimizer prunes it before producing the result.

### Checking a generator's integer ranges

`--integer-range TABLE.COLUMN=MIN..MAX` restricts the present, non-NULL
integers in one base column. Both endpoints read the same restricted database.
Repeat the option for multiple columns. Each proof and counterexample records
the resolved catalog identities and inclusive bounds in `integer_ranges`.
Omitting the flag checks the full declared type. This command checks a
captured TPC-DS Q7 run.

```sh
python3 -m native_adapter verify-endpoint --capture "$capture" --solver "$z3" \
  --integer-range /Root/test/ds/store_sales.ss_quantity=1..100 \
  --row-bounds 1000000 1000000000000
```

In the original TPC-DS native captures, the following input ranges suffice
for physical endpoint proofs at one trillion rows per table.

| Queries | Restricted non-NULL inputs |
|---|---|
| Q7, Q13, Q27 | `store_sales.ss_quantity` from 1 through 100 |
| Q26 | `catalog_sales.cs_quantity` from 1 through 100 |
| Q85 | `web_sales.ws_quantity` from 1 through 100 |
| Q22 | `inventory.inv_quantity_on_hand` from 0 through 1,000 |
| Q35 | `cd_dep_count`, `cd_dep_employed_count` and `cd_dep_college_count` in `customer_demographics` from 0 through 6 |

These intervals come from the benchmark generator. The standard YDB table
schemas also allow the larger integer fixtures in the findings ledger.
[Sale quantities](../../../../../../library/benchmarks/gen/tpcds-dbgen/pricing.c),
[inventory quantities](../../../../../../library/benchmarks/gen/tpcds-dbgen/w_inventory.c),
[demographics](../../../../../../library/benchmarks/gen/tpcds-dbgen/w_customer_demographics.c).

### Checking when a logical rewrite demands a scalar

When `verify` leaves a scalar cardinality check open, try the same archives
with the following command. For a whole logical result, use its Initial
archive for both `before.json` and `--observation`.

```sh
python3 -m native_adapter find-scalar-input before.json after.json \
  --observation initial.json --solver "$z3" --rows 2
```

The diagnostic searches for one database where changing **when** to check
a scalar changes **whether the plans agree** on success versus error.
It models two ways to evaluate a checked COUNT/MIN lookup.

* `producer` checks the count when the lookup produces its result.
* `consumer` checks it when an input row reaches a filter that uses the
  value, when both inputs to an inner join that tests it have rows, or
  when a result row returns the scalar directly. A leading
  two-valued, independent `IN` can filter rows before the comparison. A
  copied value that nobody reads never triggers the check under this model.

For a global scalar, every row sees the same checked value. In
`SELECT id, (SELECT x FROM rhs) AS v FROM lhs`, an empty `lhs` and two
rows in `rhs` separate the two hypotheses. Replace `lhs` with `rhs`
and two lookup rows guarantee a returned copy, even with
`ORDER BY id LIMIT 1`. The ordinary verifier can then prove the error
behavior without a timing assumption. For comparisons such as
`WHERE x = (SELECT x FROM rhs)`, a NULL operand may suppress a read.
The ordinary verifier requires a non-NULL operand to establish demand.
The consumer hypothesis assumes evaluation on every comparison input.

For a Boolean lookup, the ordinary verifier also handles a direct
`WHERE (SELECT flag FROM rhs)`. It can prove that a probe needs the
flag by checking whether changing it from TRUE to FALSE would change
the filter's decision. A global scalar needs one such probe when its
lookup fails. A correlated scalar needs a probe of a failing group.
The [Boolean examples](../BENCHMARK_COVERAGE.md#boolean-scalar-filters)
include cases where every failing group can be skipped.

For [integer filters](../BENCHMARK_COVERAGE.md#integer-scalar-filters)
the verifier can also test several legal values on the same probe.
For example, `WHERE 2 * scalar = 6` gives different decisions at 0 and
3. This establishes that the probe must read the scalar. If none of
the tested values changes the decision, the verifier still needs a
separate reason to conclude that the read is required.

For a comparison moved from a filter into a keyless inner join,
`logical_checked_filter_congruence` can prove that a single global
COUNT/MIN result preserves the probe visits. For a range it also checks
that a skipped upper comparison cannot hide an independent scalar error.
This lets the verifier [match the input order](../TRUSTED_CORE.md#checked-scalar-comparisons)
of a following Decimal SUM in TPC-DS Q54 even when different partial
sums could overflow. The proof covers that logical rewrite only.

For a grouped lookup, the checker follows the count through a left join
to a comparison or a direct output projection. Producer timing checks
all groups. Consumer timing checks only the groups matched at that site.
For example, if the probe requests key 1 once and key 2 has two lookup
rows, checking key 1 cannot raise the error for key 2. A grouped guard
reports `has_consumer_input` for any matched group and
`failing_group_consumed` for a matched group with an excessive count.
The [replay cases](../runtime_ut/README.md#correlated-lookup-for-a-discarded-key)
include both empty and filtered probes.

Both hypotheses evaluate result expressions before a blocking terminal
sort and page, including skipped rows. The ordinary verifier leaves this
timing open. A private ORDER BY key can help prove that the pages agree.
Differences confined to such keys cannot establish a counterexample.
If a streaming LIMIT might stop early, the automatic example search can
still try empty probe tables. Look for zero caps in `table_row_bounds`.
They apply only to the example. A full-domain conditional proof checks
the requested caps again.

Both hypotheses retain other modeled errors and the original scalar
subplans. The diagnostic only considers error behavior. It makes no claim
about the values or order of successful results.

* `CANDIDATE` includes the shared input under `candidate.witness`, parameter
  values when present, and `outcomes` for both plans under both hypotheses.
  The `guards` entries identify the checked column and consumers, whether the
  count exceeded one, and whether a consumer had input. These facts come
  from the same SMT model. The candidate can guide a replay. Establishing
  the engine's behavior requires evidence of which checks it executes.
* `NO_GUARD` means neither logical plan contains a checked scalar projection.
* `NO_CANDIDATE` means cardinality bounds prevent every failure, a
  structural proof shows every failing group must be used, or a complete
  bounded search ruled out a change in agreement.
  Both plans could still disagree under **both** hypotheses.
* `UNKNOWN` gives the reason the search could not decide. For example, a
  streaming limit, a computed use of the checked value, or a solver timeout
  can leave the question open.

The search tries at most two rows per table first, then the requested
bound if needed. Within each bound, it prefers inputs of at most two or
four rows in total before searching all sizes. The `attempts` list records
the caps and solver results. All input restrictions apply throughout.
This command never changes the verdict from `verify`.

#### Comparing complete results under a timing assumption

`verify-scalar-timing` checks successful results and errors. The options
`--timing producer` and `--timing consumer` apply the same rule to every
checked COUNT/MIN projection on both sides. With `--timing independent`
each projection in each plan may use either rule. A counterexample then
shows the selected `timing` on each guard. Differing choices can even
distinguish two copies of the same plan. This measures sensitivity to
timing. It says nothing about which choice the engine made.

Original scalar subplans keep their usual consumer demand. For example,
try TPC-DS Q6 from the
[stage corpus](../BENCHMARK_COVERAGE.md#offline-stage-release).

```bash
pair="$corpus/cases/tpcds-q6-r0-s0-inline-scalar-subplans"
plans=("$pair/before.json" "$pair/after.json" --observation "$pair/observation.json")
python3 -m native_adapter verify-scalar-timing "${plans[@]}" --solver "$z3" --rows 2 --timing consumer
python3 -m native_adapter verify-scalar-timing "${plans[@]}" --solver "$z3" --rows 2 --timing producer
```

The first command proves equivalence under consumer timing. The second
finds two qualifying dates and no sales. The old filter has no input and
the new producer raises an error. For a whole logical result, use the
Initial archive as both the first argument and `--observation`.

For a generated example, use the directory for `stage.00-scalar-13.sql.r0`
under `stages/cases` as `pair`. The first file is also the Initial plan.

```bash
plans=("$pair/before.json" "$pair/after.json" --observation "$pair/before.json")
python3 -m native_adapter verify "${plans[@]}" --solver "$z3" --rows 1000000000000000000
python3 -m native_adapter find-scalar-input "${plans[@]}" --solver "$z3" --rows 2
python3 -m native_adapter verify-scalar-timing "${plans[@]}" --solver "$z3" --rows 2 --timing producer
python3 -m native_adapter verify-scalar-timing "${plans[@]}" --solver "$z3" --rows 2 --timing consumer
```

The ordinary check stays `UNKNOWN` and includes a small guard example.
The diagnostic finds an empty outer table and two inner rows with one
key. Producer timing gives a conditional counterexample. Consumer timing
proves this projection equivalent within the bound.

For an example after join assignment, use the directory
`subqueries.Decorrelation-67.sql.r0.e012` as `pair`. Keep the original
observation even though the comparison starts later in the plan.

```bash
plans=("$pair/before.json" "$pair/after.json" --observation "$pair/observation.json")
python3 -m native_adapter verify "${plans[@]}" --solver "$z3" --rows 2
for timing in producer consumer; do
  python3 -m native_adapter verify-scalar-timing "${plans[@]}" --solver "$z3" \
    --rows 1000000000000000000 --timing "$timing"
done
```

With an empty outer table, two lookup rows for the same key can fail
the check on both sides. The ordinary verdict is `UNKNOWN` (exit 2).
The conditional commands both prove equivalence because each applies
the same timing to both plans. The optimizer might change that timing.
Other unresolved requirements, such as a visible sort tie, still block
the timing check.

| Exit | Status | What to inspect |
|---:|---|---|
| 0 | `VERIFIED_BOUNDED_CONDITIONAL` | `proof_method`, `assumption`, the reported bounds and observation |
| 1 | `COUNTEREXAMPLE_CONDITIONAL` | `sample_bounds`, `witness`, `outcomes`, `guards` and `witness_error_side` (null for two different successful bags) |
| 2 | `UNKNOWN` | `reason`, including unmatched ordering or a limit that might hide a bag difference |

These are [conditional comparisons](../TRUSTED_CORE.md#scalar-timing-and-complete-results).
They cannot establish when a particular YDB execution evaluates a check.
Keep the ordinary `verify` verdict for regression baselines. The
[benchmark results](../BENCHMARK_COVERAGE.md#scalar-timing-comparisons)
show how changing timing affects the four open scalar stages.

#### Testing whether any fixed choice of check timing works

Pass `--paired` to search two databases together. This can rule out a
proposed explanation such as “always perform the check at the first
filter that reads the scalar.” Each checked projection may choose its
own timing. The choice at a given projection must stay fixed across
the two databases.

```sh
python3 -m native_adapter find-scalar-input before.json after.json \
  --observation initial.json --solver "$z3" --rows 2 --paired
```

In a `CANDIDATE`, compare `candidate`, `guards` and `outcomes` at the
top level with the same fields under `lookup_only`. The latter keeps
the query parameters and all rows in `shared_lookup_tables`. Every
other table is empty. The solver tries up to two, four, six and eight
rows in total before the full search.

On the `timing_sensitive_side`, the same checks exceed one row and no
consumer has input in either database. Each fixed choice of which
checks run at the producer gives the same outcome on those two inputs.
The opposite plan succeeds on one database and fails on the other
under every such choice. At least one database therefore distinguishes
the plans for each choice. See the [Q14 example](../BENCHMARK_COVERAGE.md#paired-scalar-inputs).

This conclusion covers only the two evaluation rules above and mixtures
of them at different projections. An engine can make evaluation depend
on data or scheduling. `NO_CANDIDATE` excludes this particular pattern
within the bound. A single input can still expose a timing difference.

### Finding inputs for a scalar cardinality error

```sh
python3 -m native_adapter find-scalar-input --capture "$capture" --solver "$z3" --rows 2
```

This command searches for one database and parameter assignment on which every
Initial result slot can succeed and a Final scalar producer can count more
than one row. It tries up to two rows in each scalar lookup's source tables
with other tables empty, then tries the full requested domain if necessary.
Table caps, integer ranges, byte limits and functional dependencies apply to
every attempt. The output records the capture hashes, both bounds and attempts.

* `CANDIDATE` includes the database under `candidate.witness` and any parameter values.
  Execute both optimizer modes on this input to establish the client-visible outcome.
  A producer can be lazy, and a query may fail first for a different reason.
  Each attempt reports its Initial filter order. The search tries the captured
  consumer first. For a comparison with an uncorrelated scalar, it can also
  try evaluating independent AND conjuncts first. This replay hypothesis lets
  an empty probe skip the scalar. Only the diagnostic uses this alternative order.
* `NO_CANDIDATE` means the diagnostic condition is unsatisfiable at the full
  requested bounds. A validated COUNT/MIN lookup can establish this directly
  if its input holds at most one row. The diagnostic can also prove that
  every failing Final guard prevents Initial success on the same database.
  Original Q58 has this property because its membership subqueries must
  read the same date table. An empty main sales table still permits the
  scalar error in both plans.
* `NO_FINAL_GUARD` means the lowered Final endpoints have no such check.
* `UNKNOWN` records the failure or budget that prevented a determination.

For an ordered `IN` query, a filtered membership scan can still demand the
scalar on every failing input. For example, suppose the scalar reads rows
with `yr = 2000 AND mo = 2` and the comparison with that scalar reads the
same table with `yr = 2000`. Any two rows causing a cardinality failure
also satisfy the comparison's year filter. The verifier checks this by
reapplying the probe predicate to the captured lookup and comparing the
complete bags, including NULLs. A probe restricted to `yr = 1999` can
skip the comparison entirely and gives a native replay candidate.

### Checking calendar lookups

`verify-scalar-lookups` checks the complete buffered result on inputs where
each reported Initial scalar lookup returns zero or one row. It compares the
lookup bag, including duplicate and NULL rows, to the input of the physical
COUNT/MIN guard. It then verifies the rest of the original endpoints under
that condition. The output identifies each lookup by result ordinal, root,
binding and value column. An empty list means the slot proved unconditionally.

```sh
python3 -m native_adapter verify-scalar-lookups --capture "$q14" --rows 1000000000000000000
```

Q6 and both Q14 results prove through `10^18` with these query-local
conditions alone. On Q14 the first slot proves unconditionally. The second
requires at most one date row for each of the two dates it looks up. On Q6,
DISTINCT makes multiple matching dates with the same month sequence safe,
including multiple NULLs. Calendar rows outside the lookup can take arbitrary
values. Q54 proves through 100,000,005,000,000 rows per table. Adding
`--table-rows /Root/test/ds/store=10000001000` extends Q54 to `10^18` for
the other tables by bounding the join feeding its Decimal sum.

A complete table export can discharge the reported lookup conditions. For
example, the following verifies the original Q54 using the generated calendar
and store dimensions. The remaining tables are arbitrary within the row bound.

```sh
python3 -m native_adapter verify-scalar-lookups --capture "$q54" --rows 1000000000000000000 \
  --source-utf8-csv /Root/test/ds/date_dim "$DATA/date_dim" \
  --source-utf8-csv /Root/test/ds/store "$DATA/store" --csv-delimiter '|'
```

Supply every shard of each named table, with a header and raw UTF-8 records.
Integer fields use signed or unsigned decimal digits with optional leading
sign and must fit their captured type. Empty fields and `\N` represent NULL
in nullable integer columns. Other columns can be omitted from this evidence
if the exported projection preserves row multiplicity. For a table used only
for its count, any column suffices. A file digest identifies each measurement.

For each matched Initial scalar the verifier follows the original scan,
projections, filters and grouping keys. Stored integer equalities, finite IN
lists and IS NULL can restrict the checked rows. Other conjuncts leave a
conservative superset. For DISTINCT, equal stored argument tuples yield equal
integer keys through addition, subtraction and multiplication. A raw lookup
counts duplicate rows, including duplicate NULL rows. Grouped lookups count
NULL as a key value. The scan shares equivalent conditions across bindings and
retains at most two key tuples per lookup across all shards.

The verifier uses the shard byte totals as initial row caps and checks those
caps against the actual counts. `VERIFIED_BOUNDED_FOR_SOURCE_CSV` covers the
whole buffered query for the supplied table exports under the captured schema
and remaining row bounds. Additional value assumptions retain a conditional
verdict. A failed upper bound yields `UNKNOWN`. For Q6 and Q14, the calendar
alone gives the source proof. Q54 also uses the store cardinality at large
bounds to control its Decimal sum.

`--determines TABLE:KEY[,KEY...]=COLUMN` declares a functional dependency on
integer columns in one base table. Present rows that agree on all key values
must agree on the result, including whether it is NULL. A NULL in any key
component exempts that row. The option permits duplicate rows with the same
result. Each verdict records the resolved table and columns in
`functional_dependencies`.

TPC-DS Q6 and Q54 use a scalar `SELECT DISTINCT` for one calendar month.
The generator assigns one month sequence to the entire month. Q14 uses a
scalar lookup without DISTINCT. Each civil day determines its primary key,
so at most one row can match. [Date generator](../../../../../../library/benchmarks/gen/tpcds-dbgen/w_datetbl.c)

```sh
python3 -m native_adapter verify-endpoint --capture "$q54" --solver "$z3" \
  --determines /Root/test/ds/date_dim:d_year,d_moy=d_month_seq \
  --row-bounds 1000000 1000000000000

python3 -m native_adapter verify-endpoint --capture "$q14" --solver "$z3" \
  --determines /Root/test/ds/date_dim:d_year,d_moy,d_dom=d_date_sk \
  --row-bounds 1000000 1000000000000
```

The original Q6 and two-result Q14 captures verify through `10^18` rows per
table with their respective calendar dependencies. Q54 verifies through
100,000,005,000,000 rows per table. At the next row bound, the current
absolute-sum estimate exceeds the Decimal accumulator's finite range.
With the integer ranges above and these two calendar dependencies, 96 of the
99 original TPC-DS captures verify at a trillion rows per table. The three
open captures are Q17, Q39 and Q84.


### Checking stored text lengths

`--max-text-bytes TABLE.COLUMN=BYTES` bounds each present non-NULL String or
Utf8 value in a base column. Utf8 uses its encoded byte length. Each verdict
records the resolved column and limit in `max_text_bytes`.

```sh
python3 -m native_adapter verify-endpoint --capture "$q84" --solver "$z3" \
  --max-text-bytes /Root/test/ds/customer.c_first_name=11 \
  --row-bounds 1000000 1000000000000 1000000000000000000
```

The TPC-DS dictionary's 5,163 first names fit in 11 bytes and its 5,000
last names fit in 13. Bounding either field proves the original Q84 capture
through `10^18` rows per table. Q84 concatenates the two fields with a
two-byte separator. With the dictionary bounds, integer ranges and calendar
dependencies above, 97 of 99 original captures verify at a trillion rows per
table. Q17 and Q39 remain open. [TPC-DS name dictionary](../../../../../../library/benchmarks/gen/tpcds-dbgen/names.dst)

### Bounding rows per key

`--max-key-rows TABLE:COLUMN[,COLUMN...]=N` limits the number of present
rows sharing each key tuple. NULLs at corresponding positions count as
equal. Each verdict lists the resolved table, columns and cap in
`key_row_bounds`. Multiple options apply together.

```sh
python3 -m native_adapter verify-endpoint --capture "$q39" --solver "$z3" \
  --max-key-rows /Root/test/ds/inventory:inv_item_sk,inv_warehouse_sk=4 \
  --row-bounds 2 1000000 1000000000000 1000000000000000000

python3 -m native_adapter verify-endpoint --capture "$q17" --solver "$z3" \
  --max-key-rows /Root/test/ds/item:i_item_id=1 \
  --max-key-rows /Root/test/ds/store_sales:ss_item_sk=2 \
  --max-key-rows /Root/test/ds/catalog_sales:cs_item_sk,cs_bill_customer_sk=1 \
  --row-bounds 2 1000000 1000000000000 1000000000000000000
```

These extra assumptions describe sparse inputs. The TPC-DS schema and
generator permit denser inputs, including replayed counterexamples for both
queries. With these caps added to the generator-derived domains above, all
99 original TPC-DS captures verify at a trillion rows per table and 89 verify
at `10^18`. Widening Q39's cap to five or allowing two matching catalog sales
in Q17 leaves the large-bound checks inconclusive.

### Applying TPC-DS scale limits

The YDB generator's 100 TB base load has at most 24 billion store tickets,
16 billion catalog orders and six billion web orders. A ticket or order
contributes at most 16, 14 and 16 lines respectively. For example, these
options suffice for the original Q7 at a global bound of `10^18` rows
per table. They imply at most 384 billion store sales. The verifier derives
that fact even if the physical read only projects other columns.
[Generator scaling](../../../../../../library/benchmarks/gen/tpcds-dbgen/scaling.dst)
and [store line generation](../../../../../../library/workload/tpcds/dg_store_sales.cpp)

```sh
python3 -m native_adapter verify-endpoint --capture "$q7" --solver "$z3" \
  --integer-range /Root/test/ds/store_sales.ss_quantity=1..100 \
  --integer-range /Root/test/ds/store_sales.ss_ticket_number=1..24000000000 \
  --max-key-rows /Root/test/ds/store_sales:ss_ticket_number=16 \
  --row-bounds 2 1000000 1000000000000 1000000000000000000
```

Q77 joins grouped sales and returns one-to-one in the store and web channels.
Its catalog branch pairs every sales call-center group with every returns
call-center group. The following limits allow all 60 generated call-center
surrogate keys, plus NULL. With these two restrictions alone the original
query verifies through `10^18` rows per table. Without them the current
certificate reaches 70,710,681,654,187 rows per table.
[Type 2 dimension scaling](../../../../../../library/benchmarks/gen/tpcds-dbgen/scaling.c)

```sh
python3 -m native_adapter verify-endpoint --capture "$q77" --solver "$z3" \
  --integer-range /Root/test/ds/catalog_sales.cs_call_center_sk=1..60 \
  --integer-range /Root/test/ds/catalog_returns.cr_call_center_sk=1..60 \
  --row-bounds 2 1000000 1000000000000 1000000000000000000
```

Across the 99 original captures, the 100 TB profile proves 97 at `10^18`
rows per table with two modeled tasks. It combines the earlier quantity,
calendar and name constraints with the ticket and order bounds above.
It limits customer, item, store and inventory warehouse surrogate keys
to 1 through 100,000,000, 502,000, 1,902 and 30 respectively, and uses
2,400,000 through 2,500,000 for the Julian inventory date keys. Inventory
item keys use the same domain as item keys. Q17 and Q39 remain open.
Applying their additional sparse-input limits proves all 99 at this bound.
[Inventory generation](../../../../../../library/benchmarks/gen/tpcds-dbgen/w_inventory.c)

Q25 needs only the key ranges for `item.i_item_sk`,
`store_sales.ss_ticket_number` and `catalog_sales.cs_order_number` from
this profile to prove through `10^18` rows. The number of possible order
numbers still bounds repeats of a fixed item key when a scan projects the
order number away. This proof accepts arbitrary line counts per order.

### Bounding Decimal sums across joins

Joins can multiply each amount many times. A mixed-sign SUM can reach
infinity in one order of addition and stay finite in another. If a
filter or an absolute value guarantees one sign per group, the verifier
can prove order independence even when a subtotal overflows.

Decimal AVG uses the same widened accumulator. If only the last addition
can overflow, it produces the same sum in every order. The verifier
then divides that sum by the count, provided the count cannot wrap.
For example, unrestricted `Decimal(35,2)` values are safe through two
rows and `Decimal(34,2)` values through eleven. With three full-precision
inputs, cancellation before the last addition can avoid overflow in
one order while another reaches infinity. See the [generated checks](../BENCHMARK_COVERAGE.md#decimal-averages-at-the-precision-limit).

When a logical pair or physical endpoint exceeds the explicit row budget
or the Decimal accumulator bound, the ordinary check with `--solver`
can return `UNKNOWN` with `restricted_proofs`. Each entry is a separate
proof on the original plans. Read the full entry, including
`functional_dependencies` when present. The bounds are sufficient and
the search makes no claim of maximality. For a computed amount without
a direct source column, the verifier can still try a smaller row bound.
The `--explicit-rows` check reports the original limitation directly.

| Entry | How to repeat the proof |
|---|---|
| `uniform_rows` | Use the entry's `row_bound` with `--rows`. |
| `table_rows` | Keep `--rows` and set `--table-rows` for the named table. |
| `decimal_abs_sums` | Keep `--rows` and pass every listed `--max-decimal-abs-sum`. |
| `not_null_columns` | Keep `--rows` and pass each listed `--not-null TABLE.COLUMN`. |
| `key_rows` | Limit repetitions of a join key with `--max-key-rows`. |
| `integer_ranges` | Limit the number of groups with the listed `--integer-range` options. |

For TPC-DS Q54 scalar inlining and the whole logical result, the verifier can
[match the visits to SUM](../TRUSTED_CORE.md#matching-visits-after-scalar-inlining).
At 10¹⁸ rows per table it suffices to assume that each year and month
determine one month sequence. The unrestricted check still reports a
possible cardinality error. To try the calendar assumption, run

```bash
pair="$corpus/cases/tpcds-q54-r0-s0-inline-scalar-subplans"
plans=("$pair/before.json" "$pair/after.json" --observation "$pair/observation.json")
python3 -m native_adapter verify "${plans[@]}" --solver "$z3" --rows 1000000000000000000 \
  --determines /Root/test/ds/date_dim:d_moy,d_year=d_month_seq
```

Set `plans_root` to the extracted whole-plan directory containing
`logical` and `physical`. To check the whole logical result, run

```bash
pair="$plans_root/logical/cases/tpcds-q54-s0"
bin/kqp_rbo_verify --native "$pair/before.json" "$pair/after.json" \
  --observation "$pair/before.json" --solver "$z3" --rows 1000000000000000000 \
  --determines /Root/test/ds/date_dim:d_moy,d_year=d_month_seq
```

The [join order check](../TRUSTED_CORE.md#checking-join-order-under-a-scalar-filter)
covers the logical plans only. The physical endpoint has a separate
arithmetic obligation after routing.

In Q77 a cross join repeats each catalog subtotal once per group on
the other side. The verifier proves shared subtree expansion, the whole
logical comparison and the physical endpoint up to 70,710,681,654,187
rows per table. At 10¹⁸ rows per table, any one of these alternatives
suffices. Use the corresponding `replay_bounds` to reproduce it.

* Cap just `catalog_sales` at 5,000,000,498 rows.
* Limit both `catalog_sales.cs_call_center_sk` and
  `catalog_returns.cr_call_center_sk` to `0..5000000496`. Each side
  then has at most 5,000,000,498 groups including NULL.
* Limit the absolute totals of the four catalog amounts below.

`--max-decimal-abs-sum TABLE.COLUMN=N` requires each non-NULL input in
that base column to be finite and the sum of its absolute scaled integers
across the whole table to be at most N. For a Decimal with scale 2, N is
in cents. Compute it from each individual amount before summing, including
duplicate values. Opposite signs cannot cancel in this measurement. NULLs
and empty tables contribute zero. The verdict records each resolved column
and its scaled bound in `max_decimal_abs_sum`.

For example, the original TPC-DS Q25 proves at a quintillion rows per table
with these three input conditions. The ticket numbers, catalog order numbers
and item keys may use their full declared domains.

```sh
python3 -m native_adapter verify-endpoint --capture "$q25" --solver "$z3" \
  --rows 1000000000000000000 \
  --max-decimal-abs-sum /Root/test/ds/store_sales.ss_net_profit=100000000000000000 \
  --max-decimal-abs-sum /Root/test/ds/store_returns.sr_net_loss=100000000000000000 \
  --max-decimal-abs-sum /Root/test/ds/catalog_sales.cs_net_profit=100000000000000000
```

For the third Q77 alternative, cap each of `catalog_sales.cs_ext_sales_price`,
`catalog_sales.cs_net_profit`, `catalog_returns.cr_return_amount` and
`catalog_returns.cr_net_loss` at 49,999,999,980,000,001 cents in absolute
total. This leaves table sizes and call center keys unrestricted within
the requested row bound.

In Q54 a bound of 100,000,000,000,000,000 cents on
`store_sales.ss_ext_sales_price` suffices together with the previously
described March month-sequence lookup condition.

The verifier also derives absolute totals from the SQL and schema. An outer
SUM of grouped subtotals can reuse the original total when each subtotal
joins to at most one matching dimension row. A join on a nonunique column
can multiply the subtotal by the number of matches.

### Diagnosing aggregates in a logical rewrite

The following diagnostics isolate arithmetic assumptions using the Q17
filter pushdown from the [stage corpus](../BENCHMARK_COVERAGE.md).
Ordinary `verify` proves this pair by matching visits directly.

```bash
pair="$corpus/cases/tpcds-q17-r0-s0-push-filters-before-inlining"
plans=("$pair/before.json" "$pair/after.json" --observation "$pair/observation.json")
python3 -m native_adapter verify-group-bound "${plans[@]}" --rows 2 --max-group-rows 2
python3 -m native_adapter verify-avg-inputs "${plans[@]}" --rows 2
python3 -m native_adapter verify-moment-inputs "${plans[@]}" --rows 2
```

The first command assumes at most two **joined rows per group**. The second
assumes stable integral AVG results and leaves Q17 inconclusive. The third
checks the rewrite assuming both integral AVG and sample deviation have
stable results under every allowed reduction. The first and third return
`VERIFIED_BOUNDED_CONDITIONAL`. These structural checks use no solver or
database. They report the archive hashes, the comparison bound and the
before-side aggregate nodes, grouping keys and any required input columns.

Use the original logical Initial archive for `--observation`. It determines
whether the query observes a bag or a sequence. Each condition applies to
the **before archive**, which can be a later optimizer boundary. For a
whole logical result use Initial as both the before archive and observation.
Use `--capture` alone for buffered Initial to routed Final checks.

To check the condition on complete table exports, add the same
[`--source-utf8-csv` arguments](#checking-actual-integral-avg-and-sample-deviation-groups)
as for buffered results. A successful check restricted to those files
reports `VERIFIED_BOUNDED_FOR_SOURCE_CSV`. Additional unmeasured input
restrictions leave the answer conditional. An inconclusive source check
returns `UNKNOWN` and includes its measurements when available.

The [Q17 seed](../runtime_ut/tpcds_q17_seed.yql) illustrates why the two
bounds differ. Two sales with matching returns join two catalog sales each.
Each quantity histogram has two fours and two fives. Its average is 4.5,
but sample deviation can round to either of two adjacent binary64 numbers.
The CSV check reports the affected aggregate and the two extrema. A
failure of this stability condition alone does not establish a difference
between the possible results of the two logical plans.

To reproduce the arithmetic check alone, pass each value and its
multiplicity. Expect exit code 2 with `admitted: false` and extrema
`0x1.279a74590331cp-1` and `0x1.279a74590331dp-1`.

```bash
printf '%s\n' '[4,2]' '[5,2]' | python3 -m native_adapter check-stddev-group --type Int64
```

### Using per-key limits for a rounded AVG

When an AVG proof requires fewer contributing rows, check
`restricted_proofs.key_rows.replay_bounds`. These arguments can leave
the original table limits intact. Use the complete list, including any
integer ranges. Each entry under `restricted_proofs` describes a separate
sufficient domain. The original comparison stays `UNKNOWN`.

For TPC-DS Q27, suppose the date dimension has at most 366 rows for
any year. Bound the sales quantities and run the rewrite check from the verifier directory.

```bash
pair="$corpus/cases/tpcds-q27-r0-s0-expand-shared-subtrees"
plans=("$pair/before.json" "$pair/after.json" --observation "$pair/observation.json")
limits=(--rows=1000000000000000000
        --integer-range=/Root/test/ds/store_sales.ss_quantity=-32768..32768
        --max-key-rows=/Root/test/ds/date_dim:d_year=366)
bin/kqp_rbo_verify --native "${plans[@]}" --solver "$solver" "${limits[@]}"
```

The first command exits with code 2. Its per-key proof also needs at
most 751,032,532 sales per date key. Run the reported domain directly.

```bash
bin/kqp_rbo_verify --native "${plans[@]}" --solver "$solver" "${limits[@]}" \
  --max-key-rows=/Root/test/ds/store_sales:ss_sold_date_sk=751032532
```

This returns `VERIFIED_BOUNDED` for the supplied restrictions. Check
that your data satisfies them before applying the result. The verifier
uses only the archives and the declared bounds.

### Comparing possible rounded results

When a logical rewrite leaves a rounded aggregate unresolved, look for
two separate fields in the ordinary `verify` report.

* `schedule_independent_projection` lists columns proved together without
  any extra scheduling assumption.
* `conditional_proof` with `proof_method: "joint_reduction_congruence"`
  compares the **set of possible results** for the full output under the
  stated `assumption`. It uses the original row bounds. The overall verdict
  remains `UNKNOWN` and the command still exits with code 2.

To run just the schedule check for the Q17 pair above, use

```bash
pair="$corpus/cases/tpcds-q17-r0-s0-push-filters-before-inlining"
python3 -m native_adapter verify-reduction-schedules "$pair/before.json" "$pair/after.json" \
  --observation "$pair/observation.json" --rows 2
```

The answer is `VERIFIED_BOUNDED_CONDITIONAL`. The two logical plans must
allow the same row visits, partial flushes and merges on matching input
tuples. One visit feeds all aggregates of a group. All consumers of a
shared aggregate see the same result. Under this condition every possible
result on either side also occurs on the other. Two runs can return
different values. A physical plan can restrict the schedules through its
partitioning or input order, so this check only accepts logical plans.

For DISTINCT expansion with Double arguments or an integer AVG look for
`joint_double_reduction_schedules_v1`. Here the condition also covers
which payload represents a DISTINCT class, which tied minimum or maximum
wins, and which arithmetic trees are possible across all the aggregates
together. Read `matched_reductions[].double_group_traits` to see how
the outputs correspond. This condition needs separate justification.

In [ClickBench Q10](../BENCHMARK_COVERAGE.md#clickbench-q10-at-the-rounding-boundary)
the integer AVG is computed next to a distinct count. At 10¹⁸ rows the
ordinary check proves four columns together. Matching the arithmetic
trees of the partial sums would also cover the average. A key limit of
2³⁸ + 1 rows per region is a separate way to prove all five columns
without assuming a common reduction order.

For example, [generated pair 69](../BENCHMARK_COVERAGE.md#observing-double-aggregate-results)
returns `k`, `SUM(DISTINCT v)` and `COUNT(required_v)`. Ordinary
verification at two rows proves positions 0 and 2 together. The sum
remains open. With the extra data constraint `--max-key-rows /Root/t:k=1`,
each sum can have only one contributor. The ordinary proof then covers
all three positions even at 10¹⁸ rows. Use that option only if the
constraint holds for every group, including NULL.

Ordinary `verify` reports a sufficient limit under `restricted_proofs.key_rows`
or, for a global group, `restricted_proofs.table_rows`. Pass the entry's
`replay_bounds` in place of the original bound arguments to repeat the
check. The entry retains prior restrictions such as integer ranges.
The [recheck](../BENCHMARK_COVERAGE.md#replaying-double-group-bounds)
uses the original snapshots, observation and all output columns.
The top-level verdict still applies to the requested domain.

For Decimal SUM and AVG, a large positive partial sum can overflow before
negative values cancel it. Run the same check on TPC-DS Q25 to compare
the possible results without assuming a smaller table or smaller amounts.

```bash
sales="$corpus/cases/tpcds-q25-r0-s0-push-filters-before-inlining"
python3 -m native_adapter verify-reduction-schedules "$sales/before.json" "$sales/after.json" \
  --observation "$sales/observation.json" --rows 1000000000000000000
```

The report lists each pair of matched aggregates in `matched_reductions`.
For Q25, ordinary `verify` establishes this premise by matching the
joined rows. For a single unchanged scan it can match visits through
filters and ordered projections. A `logical_scan_reduction` proof covers
every possible result, including overflow. Decimal AVG also requires
that each group's count fits Uint64.

For a changed lookup below a logical aggregate, `logical_lookup_reduction`
can also [match visits directly](../TRUSTED_CORE.md#matching-visits-through-logical-lookups).
For example, decorrelation in TPC-DS Q35 replaces lookups over requested
customer keys with lookups over all qualifying keys. The first logical
rewrite then changes how sales are joined to dates. The verifier checks
the three purchase lookups and proves that each stage feeds the same
customer occurrences to the averages.
The proof covers every allowed logical result. It leaves physical
partitioning and shuffle changes to the endpoint check.

`logical_key_average` covers an [AVG of a grouping key](../TRUSTED_CORE.md#averaging-a-grouping-key)
even when the join changes visit order. In TPC-DS Q35 the verifier proves
IN/EXISTS inlining at five rows per table. Either multiple groups share the
five rows and each average is stable, or the entire input supplies at most
one distinct tuple. See the [Q35 examples](../BENCHMARK_COVERAGE.md#five-identical-inputs-to-avg-in-tpc-ds-q35)
for the six-row boundary and separate table limits.

`logical_product_reduction` covers filter pushdown from a cross product
to inner joins. In TPC-DS Q7 the sales scan drives both plans.
Each sale can survive at most once, even if several sales have identical
values. The verifier [checks the surviving rows and their order](../TRUSTED_CORE.md#filtered-products-feeding-logical-aggregates)
before matching the inputs of the averages. No stable rounding assumption
is needed. The same proof covers TPC-DS Q35 with three correlated
EXISTS tests. Each customer must have a qualifying store sale and
either a web or a catalog sale. The verifier compares all three tests
on the joined customer rows. To check either captured rewrite, run

```bash
pair="$corpus/cases/tpcds-q35-r0-s0-push-filters-before-inlining"  # or q7
python3 -m native_adapter verify "$pair/before.json" "$pair/after.json" \
  --observation "$pair/observation.json" --rows 1000000000000000000 --solver "$solver"
```

TPC-DS Q77 illustrates three different results at this bound. Set
`pair="$corpus/cases/tpcds-q77-r0-s0-$stage"` and run the same command
for each stage.

| Stage | Result | What the verifier checked |
|---|---|---|
| `push-filters-before-inlining` | `VERIFIED_BOUNDED` | All six rewritten joins deliver the same rows in the same order to the subtotals. |
| `logical-rewrites-i` | `VERIFIED_BOUNDED` | [Flattening UNION ALL](../TRUSTED_CORE.md#reassociating-logical-union-all) preserves the column maps and the order of the three channels. |
| `expand-shared-subtrees` | `UNKNOWN` | Three copies can reproduce each execution of the shared input `o15`. They may also allow new combinations of results. |

The ordinary `verify` command can report `outcome_inclusion` for a
shared input that becomes several copies. Run the same command with
`pair="$corpus/cases/tpcds-q22-r0-s0-expand-shared-subtrees"`. The
report shows `from: before`, `to: after` and five copies of input
`o22`. Every result possible before the rewrite is still possible
afterwards. The expanded plan might also allow new results. Swapping
the arguments swaps the direction in the report. The top-level verdict
remains `UNKNOWN` until both directions are proved.

Both the ordinary `verify` command and the schedule check can report
`schedule_independent_projection`. Its positions refer to the original
output. They share the original input limits, even when the report
includes a separate proof with stricter limits. For example, the Q25
schedule check at 10¹⁸ isolates the two item columns and two store
columns. Ordinary `verify` also proves the three monetary totals by
matching the visits of every store sale and catalog purchase.

For ClickBench Q10 the optimizer separates the distinct count from
the other aggregates. Check the expansion with the original sort and limit.

```bash
split="$corpus/cases/clickbench-q10-r0-s0-expand-aggregation"
python3 -m native_adapter verify "$split/before.json" "$split/after.json" \
  --observation "$split/observation.json" --rows 1000000000000000000 --solver "$z3"
```

The command returns `UNKNOWN` (exit code 2). The projection at zero-based
positions `[0, 1, 2, 4]` proves RegionID, the sum, the count and the
distinct user count together under `ORDER BY c DESC LIMIT 10`. Only
`AVG(ResolutionWidth)` remains open. The smaller bounds in
`restricted_proofs` apply to the **full** result.

For Q17, run the ordinary check on the captured filter pushdown.

```bash
pair="$corpus/cases/tpcds-q17-r0-s0-push-filters-before-inlining"
python3 -m native_adapter verify "$pair/before.json" "$pair/after.json" \
  --observation "$pair/observation.json" --rows 2 --solver "$z3"
```

The full comparison returns `VERIFIED_BOUNDED` at both two and 10¹⁸
rows per table. The `logical_product_reduction` proof covers all
15 columns, including averages and sample deviations. Each sale can
match multiple catalog purchases. Either logical plan can reproduce
the other plan's rounding choices. Independent executions can still
round differently. The separate `verify-reduction-schedules` diagnostic
isolates the six fields independent of these choices at positions
`[0, 1, 2, 3, 7, 11]`.

TPC-DS Q85 orders by `reason` and then by three averages. Even at 10¹⁸
rows per table the verifier proves position `[0]`, including the exact
sequence of reasons in the first 100 rows. Rounding can affect which row
with a given reason wins a tie. The other fields therefore stay open.
Q22 orders by the uncertain average first, so this check cannot establish
which product names reach its result.

The verifier checks stability separately for each argument. For example,
if the three quantity fields really are in the range 0–100, run

```bash
python3 -m native_adapter verify-reduction-schedules "$pair/before.json" "$pair/after.json" \
  --observation "$pair/observation.json" --rows 2 \
  --integer-range /Root/test/ds/store_sales.ss_quantity=0..100 \
  --integer-range /Root/test/ds/store_returns.sr_return_quantity=0..100 \
  --integer-range /Root/test/ds/catalog_sales.cs_quantity=0..100
```

The projection then includes the three averages at positions 4, 8 and
12. The deviations and coefficients still depend on the scheduling
premise. These ranges are example restrictions on the input database.

The [projection proof](../TRUSTED_CORE.md#outputs-independent-of-rounding)
keeps every sort key when proving payload columns. If a tie-breaker
is missing, only a common prefix of exact sort keys can be proved.
The proof declines when a rounded result can change a retained field,
its multiplicity or an observable error.
Ordinary `verify` can use `logical_reduction_projection` to prove the
complete pair when every observed field survives. This includes rewrites
that prune an unused aggregate and checks that read only whether a raw
aggregate is NULL. See the [mixed aggregate cases](../BENCHMARK_COVERAGE.md#mixed-integral-aggregates).

The report names the assumption in `schedule_condition`, pairs the
aggregate node IDs in `matched_reductions` and records how often each
pair is used. A changed filter, grouping argument, result expression,
sort or sharing pattern can leave the answer `UNKNOWN`. For a whole
logical result, pass its Initial archive as both the first argument
and `--observation`. No table exports, solver or running YDB are needed.
Use `verify --explicit-rows` at a small bound for the stricter binary64
check across independent schedules. An ordinary structural proof can
establish [outcome equality](../contracts/THEOREM.md#reading-a-binary64-verdict)
by proving that the choices correspond. That proof needs no extra
schedule premise.

### Checking DISTINCT sample deviation

The logical adapter accepts a single `STDDEV_SAMPLE(DISTINCT v)` over
an integer column. It checks deduplication at the source integer width.
This keeps values that would collide after conversion to Double. The
row evaluator skips NULL arguments and preserves an all-NULL group.
Physical partial states and mixed DISTINCT reductions fall outside this
integer rule. Double arguments follow the [floating grouping rules](../TRUSTED_CORE.md#logical-double-grouping-and-distinct).

From the verification directory, try a generated two-row proof and a
larger [rounding example](../BENCHMARK_COVERAGE.md#distinct-sample-deviation).

```bash
work=$(mktemp -d)
python3 tools/regression_inputs.py "$work/inputs" --suite distinct-deviations
prefix_capture/bin/kqp_rbo_prefix_capture --schema "$work/inputs/schema.sql" \
  --query-dir "$work/inputs/queries" --rbo-transformation-prefix-output "$work/captured" \
  --native-structure --query-mode generic --rbo-stop-after-stage "Expand aggregation"
pair="$work/captured/GeneratedDeviationInt64-04.sql"
bin/kqp_rbo_verify --native "$pair/native-structure-0.json" "$pair/native-structure-1.json" \
  --observation "$pair/native-structure-0.json" --row-bounds 2 3 --solver "$z3"
```

Expect a proof at two rows and `UNKNOWN` at three rows, with exit
code 2. Change `04` to `05` to restrict the quantities to 1 through 3.
Both bounds then prove, even if the group contains duplicates.

### Understanding an AVG rounding example

An integral AVG can depend on how partial sums combine. The Q17
filter pushdown [preserves the possible outcomes](#comparing-possible-rounded-results)
even when the answer can round in two ways. For a pair that remains
open, check the `rounding_example` field of the ordinary `verify`
report when present.

In `rounding_example`, `witness` contains a small database and `group`
identifies an aggregate in the before plan. The `counts` array lists each
non-NULL argument and its multiplicity in one group. For Q17, two copies
of 2 and two copies of 2⁵³ suffice. Add the smaller numbers first and the
mean is 4,503,599,627,370,497. Add them last and each rounds away, leaving
4,503,599,627,370,496. To replay just those additions, run

```sh
printf '%s\n' '[2,2]' '[9007199254740992,2]' | \
  python3 -m native_adapter check-avg-group --type Int64 --compare-reductions
```

For `AVG(DISTINCT x)`, the group report includes `"distinct": true`.
Count each different non-NULL source integer once, before conversion
to Double. The Aggregation 10 and 62 examples use three different
integers. Grouping 1 and 5 first preserves all six units. Adding 5
and then 1 to 2⁵³ loses two units and changes the rounded mean by 0.5.

```sh
printf '%s\n' '[1,1]' '[5,1]' '[9007199254740992,1]' | \
  python3 -m native_adapter check-avg-group --type Int64 --compare-reductions
```

When the AVG argument is a grouping key, Q35 can supply five copies
of one integer. Its `four_plus_one` and `three_plus_two` examples differ
in the sizes of the two partial sums. Rounding the three-member sum first
changes the final mean by 0.5. To replay this case, run

```sh
printf '%s\n' '[3602879701896399,5]' | \
  python3 -m native_adapter check-avg-group --type Int64 --compare-reductions
```

The two entries in `reductions` are arithmetic examples. Neither one is
assigned to a particular plan. A difference leaves the all-schedules
check open. Establishing an optimizer counterexample would require
showing that the plans can return different results.

After structural proofs decline a logical pair in binary64 mode, the
verifier can check whether stable AVG and sample deviation would suffice.
If so, it searches the before plan for a small group feeding an Int64 or
Uint64 AVG or an integral sample deviation. It can skip a stable aggregate
and try another one. It uses at most five rows per table for an AVG of
a grouping key, four for a deviation with up to two scans and three
otherwise. It preserves tighter caps and other restrictions. The requested
bound stays at the top level and `sample_bounds` records the smaller
search. A miss falls back to general verification with the remaining
time budget. If explicit rows would exceed the construction budget, the
verifier can still report a checked restriction with `construction_limit`.
This diagnostic contains no claim that an actual group rounds differently.
With `--via`, a successful proof through the intermediate
plans takes priority. Formula emission and output diagnostics still
use the full verification path.

### Checking small quantities in Q17

Restrict all three quantities to 1 through 100. At two rows per table
the sums for AVG are exact. The sample deviation can still depend on
the order of four joined rows. Use the captured filter pushdown.

```bash
pair="$corpus/cases/tpcds-q17-r0-s0-push-filters-before-inlining"
plans=("$pair/before.json" "$pair/after.json" --observation "$pair/observation.json")
quantities=(--integer-range=/Root/test/ds/store_sales.ss_quantity=1..100
            --integer-range=/Root/test/ds/store_returns.sr_return_quantity=1..100
            --integer-range=/Root/test/ds/catalog_sales.cs_quantity=1..100)
python3 -m native_adapter verify "${plans[@]}" --rows 2 --solver "$z3" "${quantities[@]}"
python3 -m native_adapter verify-group-bound "${plans[@]}" --rows 2 --max-group-rows 3 "${quantities[@]}"
```

The first command returns `VERIFIED_BOUNDED` by matching visits.
The arithmetic itself can still give two answers.
With two copies each of 7 and 9, visiting the sevens
first gives 1.1547005383792515. Visiting the nines first gives
1.1547005383792517. These are arithmetic possibilities on one group.
The example does not assign either order to a plan.

The second command proves equivalence under a limit of three joined
rows per group. Only two distinct values of each quantity are possible
because each source has at most two rows. A three-member group therefore
repeats a value or has fewer than three non-NULL members. See the
[rounding argument](../TRUSTED_CORE.md#three-contributors-with-a-repeated-value).

### Reading a large AVG group without enumerating its rows

For a split AVG over a full table scan, `verify` can report a
`compact_rounding_example` for signed and unsigned 8-, 16- and 32-bit
integers. For example, try aggregate expansion in ClickBench Q10.

```bash
pair="$corpus/cases/clickbench-q10-r0-s0-expand-aggregation"
plans=("$pair/before.json" "$pair/after.json" --observation "$pair/observation.json")
python3 -m native_adapter verify "${plans[@]}" --solver "$z3" --rows 1000000000000000000
```

The top-level verdict stays `UNKNOWN` at 10¹⁸ rows. Under `restricted_proofs`,
`uniform_rows` proves agreement through 274,877,906,945 rows per table.
The `key_rows` entry covers the requested table size if each RegionID
occurs at most that many times. Both include [replay arguments](#replaying-a-restricted-proof).
The older `smaller_bound_proof` and `group_bound_proof` fields report the
same checks. To repeat the second check, add
`--max-key-rows /Root/hits:RegionID=274877906945` to the command.

The example describes one input group. Repeat each value of `argument`
according to the runs in `counts`. For every row, fill the fields in
`constants` and assign its index starting at zero to each field in
`zero_based_row_number`. This keeps the grouping keys fixed and the
table keys unique. Replay the two possible means directly from the runs.

```sh
printf '%s\n' '[-32768,274877906944]' '[-32767,2]' | \
  python3 -m native_adapter check-avg-group --type Int16 --compare-reductions
```

The group checker exits with code 2 for this unstable group. The two
means explain why the proof needs a rounding condition. They
do not establish that the plans allow different results. To check a
specific table, use `verify-avg-inputs` or `verify-moment-inputs` with
the same plans, row bound and `--source-utf8-csv /Root/hits FILE`.
When the before plan already uses partial aggregation, check the full
group across all partials for each reported key. A group can have a
stable mean even when its size exceeds the general limit.

### Checking the integers reaching AVG

`verify-avg-inputs` checks the entire Initial-to-Final buffered result under
a condition on the actual inputs of each reported integral AVG. The JSON
identifies the Initial aggregate node, its input, grouping keys, argument
column and integer type. A slot that already proves unconditionally has an
empty list. Use the joined, filtered input to the named group when checking
the condition, counting every copy of a value. Different groups and different
arguments can have different distributions.
Both commands identify the current condition as `integral_avg_final_mean_v2`.
Earlier `integral_avg_group_v1` admissions remain sufficient for this condition.

```sh
python3 -m native_adapter verify-avg-inputs --capture "$capture" --rows 1000000000000000000
python3 -m native_adapter check-avg-group --type Int64 --counts values.jsonl
```

Each line of the counts file is a JSON pair of an integer or `null` and its
nonnegative multiplicity. For example, these three lines represent a group
with a quintillion non-NULL inputs and two nonzero values.

```jsonl
[0, 999999999999999998]
[1, 1]
[4611686018427387904, 1]
```

The checker verifies Uint64 count headroom and sufficient conditions for
an order-independent binary64 mean. It rounds each distinct integer as the
engine does and tests bounds on proper partial sums, removing any common
power of two. For small histograms it can also compute the extreme rounded
sums over every reduction tree and check their final division. Repeated
values share states. NULLs drop out of AVG. Zeros still contribute to its
denominator. The condition applies to each group individually. A histogram
supplied by the caller establishes the condition for the values it contains.

With `--compare-reductions`, the histogram checker also evaluates two
explicit addition trees and reports their sums and rounded means. Repeated
doubling represents identical inputs in logarithmic space per distinct
value. Different means demonstrate arithmetic sensitivity. Whether the
optimizer endpoints can realize different client outcomes requires an
endpoint check or native replay. Agreement of the two examples alone leaves
the admission verdict unaffected.

When the histogram search finishes, `--compare-reductions` also reports
`attainable_extrema` with the minimum and maximum rounded sums and their
final means. For example, nonzero inputs −8, 5 and 2⁵³ admit sums 2⁵³−4
and 2⁵³−3. With 999,998 additional zeros the means are identical. With
999,997 zeros the two sums give different means. SQL-derived certificates
check each group the query can select, including its possible zero counts.

### Checking sample standard deviation and AVG together

`verify-moment-inputs` checks the complete buffered result under conditions
on the integer histograms that reach the reported Initial aggregates. It
matches the input bag, grouping keys, function, argument and source type
before applying a condition on the Final plan. Use the histogram of the
named argument within each joined and filtered group. Every result slot
must prove, including both statements of TPC-DS Q39.

```sh
python3 -m native_adapter verify-moment-inputs --capture "$q17" --rows 1000000000000000000
python3 -m native_adapter check-avg-group --type Int64 --counts quantities.jsonl
python3 -m native_adapter check-stddev-group --type Int64 --counts quantities.jsonl
```

For `stddev_samp`, the checker skips NULL and applies the native binary64
row update, partial-state merge, sample division and square root. Large
constant groups can prove from the partial means. For small groups it
enumerates the possible states under each update and merge. A completed
search gives the smallest and largest reported deviations in hexadecimal.
These can coincide even when intermediate means or squared deviations
differ. The search admits at most eight non-NULL inputs and 8,192
state combinations. Exceeding the search budget leaves the group open.

The ordinary endpoint check also derives finite input sets and multiplicities
from SQL filters, grouping keys and row bounds. For example, a query computing
AVG and sample deviation over DISTINCT integers from {0, 1, 7} proves through
10¹⁸ base rows. All possible subsets have one reported sample deviation.
Replacing 7 with 3 admits two deviations on the three-value group.

### Checking a limit on the rows reaching a group

The following command checks the original Q17 endpoint assuming at most two
input rows per group of each Initial aggregate. Base tables may contain up
to a quintillion rows each. The limit counts joined rows before aggregate
functions discard NULL arguments.

```sh
python3 -m native_adapter verify-group-bound --capture "$q17" \
  --rows 1000000000000000000 --max-group-rows 2
```

`VERIFIED_BOUNDED_CONDITIONAL` records the limit and the Initial nodes,
keys and capture digests to which it applies. The checker identifies the
input bag and grouping keys on both sides before transferring a limit to
the physical aggregate. A missing structural proof yields `UNKNOWN`.
Each result slot is checked. A slot without an Initial aggregate has an
empty `initial_aggregates` list and must prove on the ordinary input domain.
Supply complete exports of the referenced tables to check the group-size
premise offline. Without these files the caller must establish the premise.

```bash
sources=()
for table in date_dim store_sales store_returns catalog_sales item store; do
    sources+=(--source-utf8-csv "/Root/test/ds/$table" "$data/$table")
done
python3 -m native_adapter verify-group-bound --capture "$q17" \
  --rows 1000000000000000000 --max-group-rows 1 --csv-delimiter '|' \
  --source-query-timeout-ms 180000 "${sources[@]}"
```

The checker traces direct columns, inner joins and filters in the Initial
archive. SQLite counts an upper bound on the rows reaching each group,
preserving duplicate records and separate occurrences of the same table.
Omitting a predicate can add rows. Omitting a computed grouping key can
merge groups. Both changes preserve the upper bound. Outer joins and
other unsupported input operators leave the check open. The report
includes the SQL, bound parameters, table and column mappings, row counts
and file digests. The SQL deadline includes index creation and counting.

For SF1 Q17, the join across the three fact tables, item and store had
190 groups by item ID, description and state, each with a single input
row, even before filtering on dates. The date joins use unique dimension
keys. The original 1998 quarter retained one group. Removing rows from
any of these inputs can only remove matches, so the measured limit also
covers every row subset of this SF1 database. [Native replay](../FINDINGS.md#q17-on-tpc-ds-sf1-sales-and-returns)

At SF10, the original 1998 query had three groups, each with a single
contributor. Both physical configurations returned identical rows. The
same proof covers every row subset of this generator instance.
[SF10 results and reduced seed](../FINDINGS.md#q17-on-tpc-ds-sf10-sales-and-returns)

### Proving several captured queries from the same table exports

`verify-source-tables` counts and hashes each named table's shards once per
batch. It can also measure inclusive integer ranges, maximum UTF-8 byte
lengths, and integer functional dependencies across shard boundaries.
For example, to check both calendar lookups on complete pipe-delimited
generator exports, run the following command.

```sh
python3 -m native_adapter verify-source-tables --capture "$q6" --capture "$q14" \
  --source-utf8-csv /Root/test/ds/date_dim "$data/date_dim" --csv-delimiter '|' \
  --check-determines /Root/test/ds/date_dim:d_year,d_moy=d_month_seq \
  --check-determines /Root/test/ds/date_dim:d_year,d_moy,d_dom=d_date_sk \
  --rows 2 1000000 1000000000000000000
```

Add `--measure-integer TABLE.COLUMN` or `--measure-text-bytes TABLE.COLUMN`
for further source bounds. Repeat `--source-utf8-csv TABLE FILE` for every
shard in the intended table. Supply complete, schema-valid raw UTF-8
exports with headers. Empty fields and `\N` represent NULL in nullable
integer columns. Text byte limits include the raw spellings of potential
NULLs. A dependency covers equal non-NULL determinants, including when
their dependent values are NULL. A conflicting dependency appears as
`holds: false` and supplies no proof assumption.

The checker tries the largest requested row bound first. For each
successful query it returns the per-table caps, measured facts, proof for
every result slot, and any smaller bounds implied by that proof.
`VERIFIED_BOUNDED_FOR_SOURCE_CSV` covers the named files at the requested
bound. `VERIFIED_BOUNDED_FOR_SOURCE_SUBSETS` covers their subbags within
the cap when a full table exceeds it. An endpoint-congruence proof also
holds for other schema-valid inputs satisfying all reported bounds. Tables omitted from
the command are symbolic up to the requested row bound. `UNKNOWN` means
endpoint congruence did not establish the result within the given limits.

Add `--check-group-rows 1` to try the source group check for queries still
open after profiling. This proof uses the actual joined input of the
named files and also covers their subbags within the cap. The checker
compares the hashes and counts of the join inputs with the original
measurements. The SF1 run used this option for Q17, where eight scan
occurrences over six tables yielded one joined row.

For a fast first pass, add `--csv-size-only` and omit integer, dependency
and group checks. The command reads each header and uses the shard size.
A valid file with `k` fields per record and `B` bytes contains at most
`floor(B/k)` data rows. Each stored raw text field fits within `B` bytes.
The report gives these upper bounds. It omits widths too large to improve
the verifier's Uint32 text limit. This mode checks the class of valid
exports satisfying the reported limits. It leaves out body validation,
hashes and observed row counts. `VERIFIED_BOUNDED_FOR_CSV_SIZE_LIMITS`
covers that class. `VERIFIED_BOUNDED_FOR_CSV_SIZE_AND_ROW_LIMITS` also
requires the requested per-table row cap.

### Checking actual integral AVG and sample-deviation groups

`verify-avg-inputs` and `verify-moment-inputs` accept complete stored-row
exports for the base tables in their reported group inputs. For example,
the following command checks both buffered result slots of original
TPC-DS Q39. The four files contain the inventory and dimension records
for one database. They may include records eliminated by the query.

```bash
sources=()
for table in inventory date_dim item warehouse; do
    sources+=(--source-utf8-csv "/Root/test/ds/$table" "$data/$table")
done
python3 -m native_adapter verify-moment-inputs --capture "$q39" \
  --rows 1000000000000000000 --csv-delimiter '|' --source-text-null-marker '' \
  --source-query-timeout-ms 900000 "${sources[@]}"
```

Supply one record per stored row and all shards, preserving multiplicity.
An export may project the named fields and omit unused columns. Column
names, types and NULLs must match the captured database. Nullable
integers accept empty fields and `\N`. For text, the default NULL marker
is `\N` and an empty field is an empty string. Set
`--source-text-null-marker ''` for generator files that encode text NULLs
as empty fields. Any other text is read as verbatim UTF-8 bytes.

The checker traces every group key, aggregate argument, input predicate
and join to the Initial archive. Direct projections and exact integer
and text equalities are supported. An unsupported predicate, computed
projection or input limit leaves the histogram check open. The checker
counts each distinct argument in its actual joined group. Duplicate
dimension matches each contribute a copy. Multiple functions and result
slots sharing that input use one ordered SQL histogram stream. A small
filtered dimension can reject fact rows before indexing when the same
join restriction holds for every occurrence of the fact table. All raw
source records still count toward the table cap and digest.

The report includes the SQL, bindings, source digests and per-function
counts. A failed input condition records the first unproved group and up
to eight histogram entries. For a varying small deviation the report
gives the two attainable extrema. For an unproved average the report
can give two concrete arithmetic reductions of the complete histogram.
Each observation concerns the aggregate. `UNKNOWN` leaves equivalence of
the buffered endpoint open.

In a shared `verify-source-tables` batch, add `--check-moments` to try
this check after ordinary endpoint congruence. A successful
`exact_source_moments` result applies to the complete named exports.
Deleting a row can make a previously stable deviation take two values.
Smaller bounds that exclude any named full table require a separate
proof for their subbags. The checker returns `source_moment_subbags` when
every group certificate also covers deletion. For sample deviations of
up to eight non-NULL inputs, checking the full group already computes
the attainable states for each smaller multiset. The verifier reuses
those states to check the rounded deviations after every deletion.
Integral AVG also checks whether differing sums still round to one mean
at every attainable denominator, including retained zero-valued rows.
For example, the deviations of `[0, 0, 1, 1]` remain stable under every
deletion. The full group `[0, 1, 1, 6]` has a unique deviation, but
deleting one copy of 1 admits two results. Only the first certificate
can be reused at smaller row caps.

### Inventory typed expressions across regression captures

From the repository root, materialize the column-store decorrelation and projection
regression queries, constant-folding and JSON pushdown fixtures, and three labelled
digest controls. `inputs.json` records the originating C++ file and SQL hash.

```bash
export PYTHONPATH="$PWD/ydb/core/kqp/opt/rbo/verification"
v=ydb/core/kqp/opt/rbo/verification
capture="$v/prefix_capture/bin/kqp_rbo_prefix_capture"
python3 "$v/tools/regression_inputs.py" "$work/input"
for n in 1 2; do
    "$capture" --schema "$work/input/schema.sql" --query-dir "$work/input/queries" \
        --query-mode generic --native-structure --rbo-transformation-prefix-ordinal "$n" \
        --rbo-transformation-prefix-output "$work/rule-$n"
done
python3 -m native_adapter inventory "$work/rule-1" > "$work/first.jsonl"
python3 -m native_adapter inventory "$work/rule-2" --previous "$work/rule-1" > "$work/second.jsonl"
```

Set `work` to an output directory before running. The capture executable can exit
nonzero on an unsupported C++ semantic export while still retaining native structures
and transformation history in each query's `attempt.json`. The inventory reads those
attempts directly. A `--rbo-final` capture works with the same inventory command.
The JSONL contains one record per attempt, including a diagnostic for incomplete
captures. A rule name requires adjacent prefixes with the same Initial bytes, root,
result, preparation settings and event history, or a single first-event capture.
Initial-to-Final differences across multiple rules have no single-rule attribution.

For a multi-result query, add `--rbo-transformation-prefix-root K` to each
ordinal capture. `K` is the zero-based optimizer root. The receipt also gives
its SQL result ordinal when the compiler knows the mapping. Earlier roots finish
normally. The inventory validates their archived boundaries across runs and
returns the selected root only. The verdict describes that root's result.

Use [`verify --prefix`](../README.md#check-a-captured-rule-change) on the
selected query directory. For ordinal one on root zero, Initial is both the
input and the observation. On a later root, Initial can contain shared nodes
that earlier roots subsequently changed. The exporter saves the input again
at entry to this root as `native-root-input-K.json`. The Prefix boundary's
`native_root_input` field identifies the file and its SHA-256 digest. If an
old report lacks that field, inventory can still describe the cumulative
change from Initial. It leaves the event unset and single-event verification
rejects the capture. For ordinal two and above, supply the preceding capture
with `--previous`. Its Prefix is the input. The original Initial archive
always defines the observation.

Each expression has its callable, annotated argument and result types, subtree hash,
and before/after counts by operator, role, adjacent operator kinds and conditional
arm. Untyped nodes retain a null annotation. Differences show added or removed
shapes, changed sites, or increased/decreased site counts. Counts describe syntax
in the retained DAG. Runtime multiplicities and equivalence require the verifier.
The native scalar dispatcher reports interpreted calls, shared opaque calls, direct
rejections, and calls blocked by an operand. A call may remain undispatched when a
larger pattern consumes it or lowering stops earlier. Operator-level roots include
projections and join filters. The original source translation and table declarations
are excluded. Raw structural identity alone never grants a proof or a purity contract.

For correlated membership over a scan, the interpreter can lift a captured
Filter and its outer bindings into the membership probe. For each outer row it
evaluates the predicate, then compares the lookup with the qualifying inner
values. One equal value wins over any NULL. With zero qualifying rows the
result is FALSE even for a NULL lookup. A qualifying NULL comparison with
no match gives UNKNOWN in a nullable binding. Projections and NOT can observe
all three outcomes. If the subquery selects an outer column, each qualifying
inner row contributes that outer value. An empty inner result still contributes
zero values. Total integral expressions may also use the outer row in both
the predicate and the returned value. The bounded evaluator shares the closed
inner scan and charges the existing outer-by-inner pair budget. A structural
proof over the two input bags avoids allocating those pairs when it applies.

For EXISTS and NOT EXISTS over a closed input, the verifier evaluates a typed
Boolean predicate on each outer and inner row pair. It admits multiple outer
columns, inequalities, disjunctions, null-safe comparisons and total integral
expressions. Only TRUE makes an inner row a match. FALSE and NULL both leave
the probe looking for another row. The same semantics apply when the query
returns the Boolean as a result column. EXISTS and IN can share an immutable
inner bag built from scans, total filters and projections, inner joins and
UNION ALL. For correlated EXISTS, a positive literal LIMIT with zero offset,
an ORDER BY, and grouping by keys alone all preserve whether a qualifying
row exists. The adapter can remove these operations above the correlation
filter. LIMIT 0, a positive offset, and a global aggregate can change that
answer. A correlated IN can also observe which values a limit selects.
