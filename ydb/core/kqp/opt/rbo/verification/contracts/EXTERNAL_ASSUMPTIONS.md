# External runtime assumptions

For staged Decimal joins the model targets the
[physical join builder](../../physical_conversion/kqp_rbo_physical_join_builder.cpp)
on main `32979253d20`. A packed key compares stored coefficients after
the selected conversion. A lossless conversion preserves NaN, while a
lossy StrictCast rejects it. Scalar `=` rejects NaN even against itself.
See the [comparison table](../TRUSTED_CORE.md#null-equal-join-keys) and
[native checks](../runtime_ut/README.md#decimal-joins). A capture names
the join and its keys, but does not embed the runtime implementation.
Recheck these assumptions if that implementation changes.

In the row model, `semantic_mode: "binary64_uf_universal_v1"` selects
a sufficient proof across independent schedules. Every Double is an
unsigned IEEE-754 payload. Sign operations, classification, ordinary and
null-safe comparison and aggregate ordering are bit-defined.
Casts, arithmetic, square root, floor, ceiling and truncation use separate
shared deterministic functions with no assumed algebraic laws. Welford state
initialization, update, merge and finalization are expanded operation by operation
in `floating.py`. Ordinary traits in one aggregate arm share a visitation.
Intermediate hash-combine flushes split that visitation into shared epochs.
Final hash aggregation retains one state per group even when
spilling. Extra orders/flushes conservatively enlarge possible executions.

[Scalar Double extrema](../TRUSTED_CORE.md#scalar-minimum-and-maximum)
assume the ordinary numerical order for non-NaN operands, including
infinities and subnormals. Opposite signs of zero and inputs containing
NaNs use arbitrary shared deterministic primitives on ordered payloads.

For [logical AVG of Double](../TRUSTED_CORE.md#logical-avg-of-double),
the model assumes the YQL sum and count update and merge operations. A
common ordered tree combines the visited rows, skipping NULLs separately
for each argument. The first present value initializes a sum directly.
Each subsequent binary addition rounds to Double. Finalization divides
by the count converted to Double. Logical partials carry their sums and
counts. The final AVG adds those counts before division. There is no
assumption of associativity, commutativity, or a particular NaN payload.

For [logical Double SUM, MIN and MAX](../TRUSTED_CORE.md#logical-sum-min-and-max-of-double),
SUM uses that same tree with either operand order allowed at each
addition. Both extrema return a present input from the extreme class in
MiniKQL aggregate order. NaNs sort last and the signs of zero compare
equal. Within a class the row check admits every input payload.

For [logical Double grouping and DISTINCT](../TRUSTED_CORE.md#logical-double-grouping-and-distinct),
new RBO uses MiniKQL aggregate equality. All NaNs are peers, as are both
signs of zero. Each returned key is a tuple from its group. A direct
DISTINCT reduction consumes one representative of each non-NULL class.
Separate DISTINCT reductions may choose representatives and orders
independently, even when they read the same argument.
For one complete logical reduction the
[private DISTINCT check](../TRUSTED_CORE.md#logical-double-grouping-and-distinct)
matches the visits by inserting or removing masked duplicates. It preserves
the operations for each allowed choice and makes no stability assumption.
These assumptions do not extend to physical hash routing or legacy plans.

Only the [conditional schedule check](../TRUSTED_CORE.md#matching-logical-reduction-schedules)
can assume `joint_double_reduction_schedules_v1`. It can appear as a nested
`conditional_proof` in an ordinary `UNKNOWN` report. Its premise concerns
the entire set of choices across the result, including which representatives
and reduction orders can occur together. The overall verdict and the
reported schedule-independent columns use no such premise.

The row obligation requires **every enabled left/right schedule pair to agree**
(and both execution languages to be nonempty). Thus UNSAT proves the bounded
claim provided the runtime primitives instantiate the shared functions. SAT
alone leaves the verdict open. A [separate replay](THEOREM.md#reading-a-binary64-verdict)
can show that the plans have no common outcome on a fixed input for any
allowed implementation. Ambient allocation failure is outside this model,
as elsewhere in the verifier. Mixed result bundles use this
same mode for every root and side; receipts record it. The integral-AVG
arithmetic exclusion remains mandatory in the corresponding row checks.

Double to integer `SafeCast` follows
[`TFloatToIntegralImpl`](../../../../../../../yql/essentials/minikql/invoke_builtins/mkql_builtins_convert.cpp)
and [`MaxFloor`](../../../../../../../util/generic/ylimits.h). Both the
interpreter and generated code classify zero and subnormal inputs before
range checks. A normal input must fit before truncation toward zero.

Only `binary64_ground_replay` witnesses require the
[sampled primitive values](../TRUSTED_CORE.md#checking-a-witness-with-abstract-functions).
They assume IEEE binary64 round-to-nearest with nontrapping division
and remainder, MiniKQL [floating division](../../../../../../../yql/essentials/minikql/invoke_builtins/mkql_builtins_div.cpp)
and [fmod](../../../../../../../yql/essentials/minikql/invoke_builtins/mkql_builtins_mod.cpp).
The [sample deviation finish](../../../../../../../yql/essentials/mount/lib/yql/aggregate.yqls)
applies `Math.Sqrt` to the quotient. A square root of the NaN from
`+0 / +0` remains NaN. For the five Int64 and Uint64 cast inputs starting
at 2⁵³ and the corresponding negative Int64 inputs, halfway cases round
to the even significand. All other finite
sample results are exact.
No NaN payload is fixed. For the [Math UDFs](../../../../../../../yql/essentials/udfs/common/math/math_udf.cpp)
replay uses floor toward negative infinity, ceiling toward positive
infinity and truncation toward zero, preserving the sign of a zero result.
For `Math.Round`, the [runtime](../../../../../../../yql/essentials/udfs/common/math/math_ir.h)
defaults an omitted or NULL precision to zero. The sampled results use
[`RoundToDecimal<long double>`](../../../../../../../yql/essentials/udfs/common/math/lib/round.h)
with factor `10^precision`, followed by conversion to Double.
Bounded equivalence proofs and `disjoint_outcomes` witnesses continue to
allow every shared deterministic implementation.

A [structural proof](THEOREM.md#reading-a-binary64-verdict) can instead
match the choices of concrete operators. It must preserve every possible
observation in both directions. Its verdict names the input mode separately
and promises outcome equality. It provides no guarantee that a plan
has a single result across independent schedules.

The production optimizer claim additionally relies on facts not established by
the SMT obligation itself:

- the host invokes the initial hook after `TOpRoot` construction and parent
  computation but before the first new-RBO stage, and invokes the final hook
  after the last stage/property recomputation but before physical generation;
- the shared captured catalog and exported initial/final roots are the plans
  actually present at those boundaries, and instrumentation does not alter
  optimization;
- each accepted exporter encoding and Python semantic rule agrees with the
  corresponding YQL, RBO, KQP task-construction, and runtime behavior;
- each accepted concrete String or Utf8 literal denotes exactly its recorded
  strict-UTF-8 byte sequence, and runtime equality across those two families is
  raw byte equality without normalization;
- Date, Datetime and Timestamp use unsigned epoch counts in days, seconds and
  microseconds with exclusive upper bounds 49,673, 4,291,747,200 and
  4,291,747,200,000,000, respectively, matching `udf_data_type.h`;
- the reviewed DateTime2 calls follow `TDateTable` in
  `yql/essentials/minikql/mkql_type_ops.cpp` and the UTC paths in
  `yql/essentials/udfs/common/datetime2/datetime_udf.cpp`. Splitting a
  timezone-free input and making a zoned period boundary retains zone
  id zero. `TFromConverter` checks the product after multiplication in
  the target layout. The verifier assumes two's-complement wrap for
  signed Interval overflow as observed in the native build. Check this
  assumption when changing compilers or the converter implementation.
  UTC text uses `WriteDate`, `WriteDatetime`, `WriteTimestamp` and
  `WriteUs` in `mkql_type_ops.cpp`.
- the reviewed String/Utf8-to-Date `SafeCast` is deterministic, preserves input
  NULL, and returns NULL on parse failure. Its nullable parser function is an
  overapproximation; literal-only casts still use the runtime parser exactly;
- fixed-width integer formatting uses MiniKQL `ValueToString` in
  `yql/essentials/minikql/mkql_type_ops.cpp`. Its decimal bytes are the
  same for `String` and `Utf8`. Parsing uses `NumberFromString` and the
  base-10 integer parser in `util/string/cast.cpp`. Every unsigned target
  rejects a leading minus sign, including `-0`.
- the three strict `String.AsciiTo*` UDFs use the byte transformations
  in `util/generic/string.cpp`. They preserve byte length. Title case
  uppercases the first byte and lowercases all subsequent bytes.
- each accepted fixed-width integer, Boolean, temporal or text `StablePickle` uses
  MiniKQL's stable `TValuePacker`. Within one base type it is injective on
  present values and NULL; present Optional values have the same encoding as
  their required counterparts. The model's shared encoder and two left inverses
  express these facts without prescribing actual bytes or byte ordering.
  Different base types may collide, and all axioms apply under every registered
  bounded choice. Native packer tests cover boundary values and optional identity;
- the accepted nullable Unicode-uppercase bridge identifies the deterministic
  built-in `Unicode.ToUpper`; `SafeCast` from String to Utf8 deterministically
  returns NULL for invalid bytes and otherwise supplies that UDF with the
  decoded value, so equal raw String inputs have equal combined nullable
  results;
- each accepted compiled-LIKE program is exactly the deterministic,
  case-sensitive YQL/RE2 `PatternFromLike` plus `Match` operation represented
  by its audited pattern/options fingerprint; the generic and pushed
  `KqpOlapApply` spellings have the same NULL-to-false behavior, and pushed
  outer NOT has the explicit Boolean semantics retained in the snapshot;
- each accepted pushed Boolean coalesce evaluates its `Optional<Bool>` left
  operand once, returns its present payload, and otherwise returns the recorded
  non-null Boolean literal; the compact `is-null OR value` / `not-null AND
  value` encoding is exact for the corresponding true/false fallback;
- each accepted checked nullable-String projection returns the direct source
  payload for a present value and raises an observable query error for a
  present NULL; a main result-root Project is demanded, and the accepted
  private keyed `left_semi` RHS is evaluated as the eager/build side even when
  the left input is empty. Outside that reviewed storage/demand corridor,
  `require_total` makes absence of reachable NULL a mandatory bounded proof,
  not an assumed demand property;
- for an accepted compact ordered singleton, a `sequence` relation without an
  ordinal vector is in the exact fixed runtime row order represented by its
  tuple; each enumerated StageGraph Merge outcome establishes one fixed global
  order before `Limit`, while unordered gather does not preserve `sequence`,
  and runtime `Limit(1)` returns the first present row in that order;
- each accepted contiguous `outer_bind` chain supplies the complete typed
  dependency tuple from one outer row to one fresh correlated scalar invocation,
  with no hidden row-selection, ordering, error, or nondeterministic choice
  semantics beyond the explicitly modeled root;
- each accepted relational `EXISTS` descriptor represents one Boolean presence
  test over the recorded inner root; its ordered dependency values come from
  one outer row, its retained predicate has the strict comparison/NULL behavior
  described above, and it has no hidden row selection, ordering, error,
  coercion, correlation, or fanout beyond the admitted form;
- each accepted dynamic-`IN` descriptor represents one uncorrelated
  existential membership test over the recorded lookup/result columns; for an
  independently nullable fixed-width-integral, Date, String, or Utf8 pair, the binding occurs
  only as a direct positive top-level Filter conjunct where FALSE and UNKNOWN
  both reject the outer row; Date values obey the recorded bounded domain, and
  there is no hidden coercion, correlation, cardinality-error, or fanout
  semantics in the `IN` operator itself;
- each scalar binding consumed inside an accepted dynamic-`IN` root is exactly
  the recorded leaf scalar plan, with any dependencies taken from its immediate
  consumer row inside that root, is demanded at the recorded immediate unary
  consumer, and has no hidden dependency, invocation, choice, error, or
  cardinality semantics beyond the ordinary scalar-subplan model;
- each leaf `IN` binding consumed inside an accepted dynamic-`IN` root is
  exactly the recorded second uncorrelated membership test, has no hidden
  subplan dependency or correlation, and preserves the same NULL, Filter-truth,
  caching, error, and row-pair semantics at that nested consumer;
- each accepted nullable-annotated Date item in a raw static-`SqlIn` tuple is
  the recorded direct literal `SafeCast`, MiniKQL parsing proves the runtime
  value present, and replacing it with the emitted non-null Date literal is
  exact;
- for known UTF-8 byte literals, `Size` counts bytes, `ValidateUtf8`
  succeeds and `StartsWith`, `EndsWith` and `StringContains` compare raw
  bytes including embedded zeroes, without Unicode normalization,
  case folding or locale-dependent collation
- each accepted literal-only String `Concat` evaluates by ordered byte
  concatenation, has no hidden failure within the audited type, metadata,
  source-size, and allocation bounds, and therefore equals the emitted
  canonical literal;
- each catalog bound carried into a restricted stored-text `Concat` is a true
  runtime upper bound: Datashard enforces 16 MiB per value and validated Arrow
  `BinaryType`/`StringType` storage bounds one Olap cell by `INT32_MAX` bytes; MiniKQL concatenates
  the audited leaves in fingerprint order, returns that deterministic byte
  string when every intermediate sum fits `UINT32_MAX`, and raises an observable
  deterministic query error when a sum exceeds it, with no modeled failure
  depending on stage, task, evaluation count, or ambient allocation pressure;
  exact `String`/`Utf8` types and nullability follow catalog provenance through
  direct aliases and supported relational operators. `Concat(Utf8, Utf8)`
  returns `Utf8`; either `String` operand makes the result `String`. UTF-8
  codepoint counts never replace the byte bound. The accepted nullable leaf
  remains a stored member coalesced with an empty literal of the same type;
- every row counted by an accepted unstaged checked-Concat corridor is demanded
  when its selector is nonbinding at the declared row bound, and a checked
  Project at the staged result root is demanded for every present result row;
- in a complete logical result, a direct `Concat` returned through copies and
  full sorts is required for every row reaching its Project. A preceding
  filter discards rejected rows before the Project. With a NULL operand the
  result is NULL. Otherwise MiniKQL `ConcatStrings` checks the widened sum
  of the two byte lengths against `UINT32_MAX` for parameter and stored
  inputs alike. The model excludes failures from allocator pressure;
- each accepted `opaque_double` denotes the recorded deterministic q83
  average/deviation expression over exactly three direct nullable Int64
  arguments, its fingerprint preserves the complete reviewed callable,
  literal, type, and ordered-use identity, and transporting the result as a
  non-key payload does not inspect or alter its runtime Double value;
- each certified `ExpandMultiDistinct` physical
  `Nothing(Optional<Tuple<Decimal(35,s),Uint64>>)` pad denotes an absent
  logical Decimal AVG lane. Pure same-binding Map transport, explicit
  per-input `UnionAll` bindings (including variadic unions), and payload-only
  StageGraph transport do not inspect or alter that state. Each union maps
  its selected input state exactly once; the audited tree has one matching
  Intermediate AVG producer and one Final AVG consumer. Other traits may
  coexist in the producer but cannot inspect its hidden state. The matching
  Final AVG consumes `(sum,count)` states with count-weighted semantics.
  The same complete carrier tree denotes these intermediate states before
  physical stage assignment; logical-prefix proofs evaluate it over the
  original bag, while staged proofs retain task routing and transport;
- each accepted directly linked intermediate/final Decimal `SUM` ignores NULL
  original inputs, materializes exactly the visible intermediate scalar
  represented by the private state, and applies the same special-aware
  aggregate operation to non-NULL partial scalars at the final phase. A
  non-nullable empty intermediate materializes present zero; nullable empty
  input remains NULL. Within the verifier-checked finite headroom, flattening
  selected original bags and composing their partial states are therefore
  observationally identical;
- each accepted integral `AVG` trait denotes exactly the recorded
  fixed-width integer-to-Double runtime aggregate, preserving source optionality
  in intermediate carriers and making a completed scalar result Optional;
  intermediate and final phases add each non-NULL original contribution
  once. Conversions and additions round to nearest binary64 with ties to
  even. Finalization divides the rounded total by the converted Uint64
  count. This permits the [proper subtotal check](../TRUSTED_CORE.md#required-and-nullable-integer-avg)
  to replace the last addition by conversion of the exact integer total
  when it has established exactness for every proper subtree;
- each accepted `integral_avg_rank_v1` Sort or Merge key is the recorded
  completed integral AVG carried through only the certified direct dataflow,
  and runtime binary64 ordering of those results is a total preorder whose
  equivalence classes can be embedded in the verifier's integer rank;
- each accepted fixed-width integral, String/Utf8 or temporal `MIN`/`MAX` trait
  uses its exact signed/unsigned, raw-byte or same-unit order, ignores NULL
  inputs, and combines intermediate values with the same associative extremum
  operation. Required grouped inputs return required extrema; empty keyless
  groups and all-NULL groups preserve the runtime nullable result contract;
- the producer observer sees every successful completed integral-AVG result
  before any parent transformation, and the completed certificate has no
  runtime value or downstream transport semantics beyond constructing the
  model-domain exclusion;
- each accepted repeated-source Map rename copies the same runtime input value
  into every declared distinct output, suppresses the original source once,
  and preserves the recorded Map-element order without hidden computation;
- each accepted side-explicit JoinKey names the actual left and right runtime
  values, each admitted shared-IU semi/anti join exposes only its selected
  side, and StageGraph occurrences with equal IU spellings remain distinct
  runtime streams;
- source placement and HashShuffle routing assign every present row to exactly
  one modeled task, so opposite task facts are exhaustive and mutually
  exclusive; a Broadcast gather occurs before runtime replication, while
  HashShuffle gathers producer tasks and then routes each reconstructed
  present row once, preserving the modeled connection multiplicity;
- each accepted `YqlAggWin(sum|avg)` spelling evaluates over the rows visible
  in its current runtime task, groups the complete ordered nullable partition
  tuple with SQL `IS NOT DISTINCT FROM`, and ignores NULL Decimal inputs. SUM
  returns NULL for an all-NULL partition and otherwise uses the exact Decimal
  aggregate addition. AVG additionally carries exact widened Decimal SUM and
  `Uint64` count state, returns NULL for count zero, and for positive count uses
  runtime Decimal division with nearest/even rounding plus same-scale
  narrowing. Up to three independently private whole-partition corridors are
  admitted (at most one SUM); each retains its direct grouped-SUM lineage and
  finite accumulator headroom checks. AVG admits one to five nullable keys;
- each accepted option-free `YqlWin(rank)` is lowered with ANSI peer semantics:
  rank is one plus the number of present, strictly preceding rows in the same
  NULL-safe partition of the current task input. Supported keys are typed
  integers, String/Utf8, Date and Decimal (Bool also for partition keys), with
  lexicographic one- or two-key ordering, either direction and recorded NULL
  placement. Runtime `AggrEquals` makes
  duplicate Decimal NaNs peers, as it does NULLs; raw Decimal order is
  `-Inf < finite < +Inf < NaN`. Rank ignores its frame and peer permutations,
  hence needs no ordinal choices and publishes no output sequence. The
  independent `KqpRboRankContract::ForcedYqlSelectDecimalPeers` runtime witness
  checks repeated calls, NULL/NaN peers, both directions and a non-default frame;
- a Project containing Rank and whole-partition AVG evaluates both from the
  same source outcome. Ordinary subplans below that input are already reflected
  in its rows, errors and choices; the window Project cannot itself bind a
  subplan or belong to one. Ordered ROWS windows remain a separate capability;
- each accepted q51 `YqlAggWin(sum|max)` spelling evaluates over exactly the
  rows visible in its current task; SUM partitions required Int64 item values
  and outer MAX partitions nullable Int64 item values, both by `IS NOT DISTINCT
  FROM`; each orders nullable Date ascending with NULLs first and aggregates the
  ROWS prefix from unbounded preceding through the current row;
  each of the four leaves has an independent legal order for equal Date peers,
  SUM and MAX ignore NULL inputs, SUM uses exact Decimal addition within the
  verifier-derived finite-headroom bound, MAX uses raw Decimal order including
  specials and consumes the recorded distinct typed input columns, and no
  Project publishes the window's internal sequence;
- each accepted Decimal `Abs` propagates NULL and applies the MiniKQL Decimal
  builtin's raw signed-`TInt128` rule: `SafeNeg` exactly for a negative code,
  leaving positive infinity and the positive NaN sentinel unchanged;
- runtime HashV2 routes equal stored hash inputs, including two NULL keys,
  to the same task. Equal Decimal values at different scales can have
  different inputs. HashV1 uses row encoding when multiple HashV1 edges
  enter the same stage. Only `dq_hash_v2_two_tasks` witness replay
  assumes the numeric hash values of little-endian 64-bit YDB with its
  bundled libc++ and exactly two output channels.
  See the [shuffle contract](../TRUSTED_CORE.md#comparing-shuffle-keys).
  A nonparallel `UnionAll` consumer has one task, and no later
  physical rule erases or bypasses the explicit Aggregate-to-window stage
  boundary installed by `70ab3d3631c`;
- each exported catalog unique key denotes the runtime at-most-one constraint
  over present base rows, and an accepted direct scan plus task routing
  preserves each source cell exactly while only strengthening its presence
  guard;
- each accepted direct Uint64 `Just` is always present at runtime and the
  synthetic typed-NULL branch preserves its exact static Optional schema;
- each accepted scalar-final Uint64 `unwrap` denotes the physical builder's
  coalesce-to-zero result and therefore has a non-null effective output for
  empty, all-NULL, and populated inputs;
- each accepted scalar or grouped fixed-width integer or nullable Decimal
  count-distinct uses the runtime raw aggregate equality of its exact input
  type, including self-equality for the Decimal NaN code, ignores absent rows
  and NULL values, partitions rows by the modeled null-safe grouping-key
  equality, and returns one non-null Uint64 count without overflow within the
  declared relation-row bound;
- each accepted `yql-datetime-year-v1` shape denotes the same complete
  Date-to-Timestamp cast and deterministic, total Split/GetYear operation on
  the bound Date payload;
- each accepted Date-`Unwrap` SafeCast spelling converts Int32 zero to a
  present Date zero, exactly like the accepted `Just(Date(0))` spelling, so
  the normalized missing branch is exact and the runtime error path is
  unreachable;
- each accepted `cast_decimal` `source_type` names the actual runtime source,
  weak integral-to-Decimal `SafeCast` propagates source NULL but saturates
  present overflow to signed infinity; Decimal-to-Decimal casts first narrow
  at the source scale if integral digits shrink while scale changes, then
  scale up by multiplication or scale down by nearest/even rounding followed
  by target bounds. Same-scale widening preserves the coefficient; narrowing
  checks target bounds. Every branch preserves NULL and Decimal specials, and
  frontend-Impossible precision/scale pairs remain unsupported;
- every propagated Decimal integral-arithmetic bound covers all finite runtime
  outputs under the recorded integer type domain; NULL and Decimal specials do
  not create an additional finite result outside that bound;
- opaque fingerprints identify the same runtime function exactly when
  intended, and every admitted opaque expression is deterministic, total, and
  safe to model as an uninterpreted function;
- symbolic Merge input ordinals describe each producer's runtime sequence:
  strict ordinal order must be preserved for two present rows, while equal
  ordinals impose no relative order;
- the fixed two-task routing, hashing, connection, ordering, multiplicity, and
  error semantics agree with the runtime for the admitted StageGraph subset;
- the pinned Z3 executable correctly decides the emitted SMT-LIB formula, and
  the process and output parser return its result without corruption.

Changing a capture point, runtime semantic rule, supported operator field,
opaque positive list, hash/task rule, or solver version therefore requires a
trust-boundary review even when the Python API is unchanged.

### Native pure UDF contracts

The offline adapter admits a reviewed normalized overload only after checking
the captured callable type, cached descriptor, argument flags, options,
settings, run configuration, argument types and output type. `Digest.IntHash64`
maps a required Uint64 to a required Uint64. Its implementation uses fixed
unsigned shifts, XORs and multiplications. `String.HexDecode` maps optional
bytes to optional bytes. The native wrapper returns NULL on invalid input and
the decoded byte length cannot exceed its input length. UTF-8-representable
decoded literals lower exactly; the remaining applications use a shared typed
function. Optional AutoMap stays in the captured lambda. SAT on an evaluated
uninterpreted UDF supplies a candidate. For ordinary scalar inputs the
verifier can confirm it by ruling out agreement under every interpretation
of the functions. This also applies to the shared byte-string functions.
The [agreement check](../TRUSTED_CORE.md#checking-a-witness-with-abstract-functions)
keeps scalar parameters, row presence, NULL flags, present non-string
values and the relative order of input strings and literals. Function
results are free. The first model supplies the concrete input strings.
In explicit binary64 mode the input fixes the Double bit patterns.
Confirmation additionally rules out an empty execution language or
agreement between any two allowed schedules. Opaque storage inputs,
lists, passive Double inputs, abstract integral AVG carriers and omitted
buffered errors still preclude confirmation. See
`yql/essentials/udfs/common/digest/digest_udf.cpp`,
`yql/essentials/udfs/common/string/string_udf.cpp` and `util/string/hex.cpp`.

The [reviewed table](../native_adapter/contracts.py) also admits fixed
output CRC32C, numeric hash, MD5, SHA-1, SHA-256 and FarmHash overloads in that digest module.
These consume only the input bytes or integer. The verifier uses no arithmetic
law about their values. An explicit [caller contract](../native_adapter/README.md#check-a-new-pure-udf)
extends this trust assumption for that invocation. All overloads in the file
must be total, deterministic, effect free and independent of the evaluation
context. Invalid assumptions can make a proof unsound.

The JSON model assumes that a captured short literal SafeCast to optional
JsonDocument and a static single-member JsonValue with NULL on empty and
error are total and deterministic. A SafeCast from Utf8 to optional Double
has a separate total deterministic interpretation including NULL and the
result bits. This assumption supplies no parser or rounding identities.
The ColumnShard program can filter the stored row and then extract several
members. Every extraction sees the same original document. The adapter
checks the input and output flow types and requires the program to define
each computed field exactly once. An ordered shard prefix needs an unchanged
integer primary key and a matching local sort within the prefix.
The scalar and storage extractors have distinct function identities.
Path and document are both arguments. Stored documents
use opaque values with separate presence bits. An abstract mismatch cannot
be decoded as a concrete JSON counterexample.
The [native JSON replay](../FINDINGS.md#json_value-can-change-distinct-results-on-columnshard-subcolumns)
demonstrates why the separation matters. A numeric member can produce
different strings through the scalar UDF and the subcolumn accessor.
The optional `conditional_counterexample` assumes that ColumnShard reads
the proposed documents through the specified `VisitValues` branch.
It models only the displayed numeric inputs. The archive cannot establish
this assumption. The two functions remain independent in the proof.
The [path recognizer](../native_adapter/contracts.py) accepts a single
identifier or an unescaped, nonempty printable quoted member. In the
[YQL grammar](../../../../../../../yql/essentials/minikql/jsonpath/JsonPath.g)
a bare underscore is a separate token. Use `$."_"` for that key.

The same input and replay restrictions apply to DyNumber. A SafeCast from
a String literal of at most 4096 bytes and equality of two optional
DyNumbers are separate total deterministic functions. Their abstract
interpretation supplies no facts about parsing, numeric equality or ordering.
