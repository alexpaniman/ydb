# Current trusted core and audit map

The [architecture guide](ARCHITECTURE.md) traces one query through the checker.
The [verifier reference](contracts/CATALOG.md) links each method to its code. The full
[bounded theorem and solver protocol](contracts/THEOREM.md) and
[external runtime assumptions](contracts/EXTERNAL_ASSUMPTIONS.md) are maintained
separately so their exact restrictions remain visible without milestone history.
The [archive](history/README.md) is evidence history, not the current contract.
The [findings ledger](FINDINGS.md) separates current runtime reproductions,
fixed regressions, bounded routing findings, and model false positives.

## Review a logical proof

For a captured rewrite, start with its Initial plan, before-plan, after-plan,
row cap and any additional assumptions. Follow one result slot all the way
to the verdict. The main question at each shortcut is what happens when
its premise cannot be established.

| Review step | Where to look | What must hold |
|---|---|---|
| Identify one rewrite | [prefix selection](native_adapter/inventory.py), [native capture](semantic_snapshot.cpp) | Adjacent prefixes must agree on Initial, prior history and root identity. For the first event on a later root, read the input captured after earlier roots finished. Check the archive digests again at decoding. |
| Interpret the capture | [native adapter](native_adapter/lower.py), [IR validator](rbo_verifier/ir.py) | Bind each column to its source. Preserve its type, optionality, evaluation scope and error behavior. Unknown callables need a reviewed interpretation. |
| Choose the observation | [pair builder](rbo_verifier/verify.py), [terminal ordering](rbo_verifier/terminal_order.py) | Initial determines whether order matters. Intermediate plans must preserve the same result schema. |
| Try a structural proof | [proof selection](rbo_verifier/logical_proofs.py), [logical congruence](rbo_verifier/logical_congruence.py), [projection congruence](rbo_verifier/projection_congruence.py) | Check the side conditions for the whole matched expression or operator. A successful certificate can avoid allocating rows even at a very large bound. A failed match alone establishes nothing. |
| Construct the bounded comparison | [database](rbo_verifier/database.py), [rows](rbo_verifier/rows.py), [operators](rbo_verifier/relation.py), [scalars](rbo_verifier/scalar.py) | Both plans read the same symbolic database. Track row presence, duplicate counts, NULL flags, values, possible errors and execution choices. |
| Compare two executions | [observation](rbo_verifier/observation.py) | Errors agree with errors. Successful observations require identical multiplicities or identical ordered rows, as chosen above. |
| Compare all possible executions | [outcomes](rbo_verifier/outcomes.py), [comparison proofs](rbo_verifier/comparison_proofs.py), [solver protocol](rbo_verifier/solver.py) | Rule out domain exclusions, missing executions and unmatched results. Interpret each solver answer according to the obligation that produced it. |

### Reviewing projection equality

The [projection checker](rbo_verifier/projection_congruence.py) shares a
field interner across the two plans. Each side has its own `_FieldTerms`
for constants, join ports and values whose evaluation can fail. The
`_Signature` traversal assigns sites to producers and binds each use to
its input port. A shared producer retains a single site. Two independent
occurrences can make different choices. Removing an alias still has to
preserve the demand on every partial computation. Final checks cover
subplan bindings and any observable changes to join traversal order.

For an ordinary logical Join, a pair matches only when every key
comparison is TRUE. On two identical `REFLEXIVE_TYPES` slots, SQL and
NULL-safe equality agree on present values. With one NULL operand,
UNKNOWN and FALSE both reject the pair. A required field on either
immediate input rules out the remaining case of two NULLs. A
`required_join_keys` step records that input and key index. The
comparison uses the original input schemas after any earlier outer
join padding. It keeps both keys' value terms, the residual, join
kind, demand sites and observable traversal of the original joins.
Partial operands, mixed slots, Decimal, floating values and MarkJoin
keep their exact modes. Even where a full sort hides the visiting
order, repeated keys retain their multiplicity and mode. The
[projection tests](ut/test_projection_congruence.py) compare all
keyed join kinds to the row evaluator.

The checker first tries the exact comparison modes. If the operators
differ but the streams, outputs and visits agree, it can also use
[facts about NULL pairs](rbo_verifier/join_presence.py). For a required
operand it may trace direct copies, a grouping key, a filter or a
strict match. With OR, every accepting arm must require that field.
Facts stop at the input of an operator that can add NULLs to that
port, including a previous outer join.

Two scans of the same table can supply a [shared presence fact](rbo_verifier/join_presence.py)
when the row witnesses of an inner or semi join agree on every
column of a stored unique key. Only strict comparisons of identical
reflexive slots connect columns. These links establish presence even
for a nullable UNIQUE key permitting repeated NULLs. A strict test
of one stored field then applies to the same field of the other
scan. A second use of a shared producer introduces no link. The
[negative cases](ut/test_join_presence.py) cover two independent
uses of a scan, partial keys, a NULL-safe key component, a different
table or field, anti joins and outer joins.

The [semijoin check](rbo_verifier/semijoin_containment.py) compares
conjunctions of lookups on one fixed probe occurrence. A successful
test supplies a stored row per lookup scan. To show implication, map
each scan of the target test to a row of the same table and storage
in the source test. Keep the probe fixed. Prove every target comparison
using the source's strict equalities, inequalities and non-NULL facts.
Only identical reflexive types qualify. In particular, reusing one
stored row cannot justify `x = x` without a presence check.

Check the reverse implication separately. A semijoin keeps a probe
once on success and preserves its order even when several rows would
match. Inside its lookup, a left join with unused right fields needs
only the left row. Any reference to an omitted field blocks this step.
A strict downstream test can instead restrict the join to matches.
Require total inputs and compare all consumers outside these Boolean
tests, including other readers of a shared lookup. The [tests](ut/test_semijoin_containment.py)
check the implications on small nullable relations and compare whole
graphs with the explicit evaluator.

A separate `rejected_null_pairs` step covers two adjacent inner joins
with constant TRUE residuals. Changing a NULL-safe key to ordinary
equality discards only pairs whose compared values are both NULL.
The child has one reader. A strict key of the parent tests one of
those fields or an integer expression that must also be NULL on that
pair. Hence no removed pair could have survived, and every retained
pair has the same multiplicity. Both checks use original keys, so a
chain of NULL-safe joins cannot assume a strict neighbor. This argument
requires [closed, total inputs](rbo_verifier/effects.py) to the two
joins. A checked value on the other port could otherwise see a change
of demand. With grouped Decimal SUM this proves totality only, since
overflow is in-band. The signature must still match the grouping
inputs, accumulator state and observed visits. The separate repeatable
probe check continues to exclude such groups. The [tests](ut/test_join_presence.py)
exercise shared producers, guard demand, wrong fields and outer padding.

An unobserved, single-phase COUNT, integer SUM, exact extremum or
integer AVG may disappear. The [demand analysis](rbo_verifier/dataflow.py)
follows every direct copy through every consumer. A predicate, computed
expression, checked copy or sort key keeps its inputs live. The argument
must be total, without an unwrap, and the accumulator cannot introduce
a visitation or representative choice. The complete input and group
keys stay in the proof. Checks that explicitly pair all traits keep
even the unused accumulators.

### Reviewing an endpoint reduction

Follow [physical folding](rbo_verifier/physical_folding.py) through
`_safe_replication`, `_Placement` and `_Fold`. A local proof checks the
relevant task count, ownership, keys, state and combining operation.
The [endpoint checker](rbo_verifier/physical_congruence.py) still has
to validate the resulting candidate and match its observable behavior.
Only a successful path supplies steps to the [derivation](rbo_verifier/evidence.py).
The derivation records the trusted checks. It is not a machine-checked proof
of those Python rules. Test them with explicit rows and negative controls.
See the [Q12 example](README.md) and [fault injections](HISTORICAL_MUTATIONS.md).

### Row list parameters

The [exporter](native_structure_export_impl.h) marks an `EmptySource`
with an input as incomplete and preserves its expression. The
[adapter](native_adapter/table_parameters.py) accepts that form only
for an unstaged logical leaf with a single direct external `Parameter`.
It checks the ListType and StructType descriptors, field names, types
and nullability against the annotated list. Following
[ComputeTypes](../kqp_rbo_type_ann.cpp), the registry name of each
output ID selects the source field. Changing the order of the numbered
fields cannot swap their meanings.

The [lowerer](native_adapter/lower.py) creates one ordinary bounded
input relation per parameter name. It keeps the full declaration even
when the consumer needs only some fields or just a count. Equal names
must agree on their declarations. `AS_TABLE(` is reserved at the start
of a catalog identity so a physical table cannot supply these rows.
The relation has no unique keys, storage limits or routing metadata.
The empty list, repeated rows and NULLs in optional fields are possible.
Each list of length at most the table bound maps to the corresponding
row slots. Both plans read the same slots. The usual SQL bag or sorted
result observation applies. The [tests](native_adapter/tests/test_table_parameters.py)
exercise repeated reads, separate parameters, invalid declarations and
the difference between zero and one available element.

### Concatenation in a logical result

The [logical demand check](rbo_verifier/logical_scalar.py) traces visible
outputs through aliases and full sorts. Every row reaching the Project
must supply each visible `Concat` result. For a positive Take or TopSort
without an offset, the smallest capacity on this path must fit every
potentially present row in every input alternative. This counts the
slots after any join, including multiple matches per stored row.
The check stops at a filter above the Project, an offset, a removed
terminal page, a subplan or a stage boundary. An unused sibling or
nested call keeps its own size obligation, even when it shares the
same expression.

For each demanded occurrence the [row evaluator](rbo_verifier/relation.py)
records a query error exactly when the row is present, both arguments are
non-NULL and their byte lengths sum to more than 2³²−1. The sum uses SMT
integers. The [string facts](rbo_verifier/text_facts.py) constrain the bytes
of a successful concatenation only. Both plans failing on the same input is
an agreement. A possible mismatch still needs concrete replay because the
byte lengths and contents are abstract. The [boundary tests](ut/test_string_proof.py)
check the last fitting length and first failing length with a two-byte suffix.

### Reading repeated type annotations

The [native reader](native_adapter/archive.py) hashes the original file.
During read-only verification of large plans, byte-identical struct
member arrays can share storage within that file. The decoder looks
for the exporter's compact `"items":[{"name_hex":` spelling. It keeps
the field name and colon in place. The quote following `items` cannot
be escaped, so a valid JSON document requires a value after that colon.
Each candidate array must parse as one complete JSON value using the
same duplicate-key and constant checks as the original reader.

The decoder temporarily substitutes a number of the form `0e+N` followed
by a space. The space prevents an adjacent digit from extending the
number. If the file contains `0e+` anywhere, the reader skips substitution.
The standard JSON decoder passes each number's exact text to
`parse_float`, which restores the corresponding array before validation.
If a candidate boundary or the reduced document fails to parse, the
reader retries the original bytes. Editable archives always use the
original reader.

The validator checks each enclosing type separately. For a shared
array it can reuse a successful check at the same nesting depth. It
charges all descendant nodes again for each occurrence. The
[adapter tests](native_adapter/tests/test_adapter.py) cover depth,
node counts, malformed boundaries and distinctions such as `false`
versus `0` that Python equality alone would miss.

Between archives in the same comparison or batch group, `MemberChecks`
identifies an array by its complete JSON bytes. On first use the strict
decoder checks duplicate keys and invalid constants. A later byte match
can therefore use the standard decoder to build a fresh list. The cache
holds only the bytes and a map from depth to node count. A depth enters
that map only after every member and descendant has passed validation.
A failed type check supplies no count at that depth.

The decoder associates these counts with local list identities only
after successfully parsing the containing document with substitutions.
On fallback it discards all such associations. Each archive still checks
its own enclosing types, references and total node budget, and each file
is hashed separately. Revalidating an editable object starts with empty
counts. The cache stops admitting entries at 1,024 arrays or 2 MiB of
array bytes. Further arrays still undergo ordinary validation.

The [native adapter](native_adapter/lower.py) can reuse the last lambda
argument schema when the exact same member array appears again. It
bypasses reuse for Decimal state carriers and repeated grouping keys.
Every lambda gets a fresh copy. Binding to the actual input, checking
subplan references and rejecting reads of stale columns still happen
for every use.

The [graph validator](native_adapter/archive.py) checks every operator
and expression, including unreachable components. An active node marks
the current path, so encountering it again means a cycle. A completed
node records the longest path below it. A new parent adds one to that
height, even if the child was checked earlier as a root. The reference
budget charges each outgoing edge once, including repeated edges to
one child. Expression results and complete CBO tree roots count too.

### Following an explicit comparison

Start at `compare_normalized` once the evaluator has checked the scope
and range of every execution choice. Its `pair_equal` matrix has one
entry for each pair of executions. For example, two copies of NULL and
one zero agree as a bag with zero followed by two NULLs. They differ
as sequences. If both executions fail, their rows are immaterial.
The [concrete comparison tests](ut/test_observation.py) check every
pair of two-slot results over absent, NULL, 0 and 1 against Python
counts and tuples, including reversed ordinals and packed prefixes.
They also enumerate pairs of subsets of four successful results and
one error. Each test checks the canonical mismatch and every available
exact decomposition against the expected result sets.

`language_mismatch` uses that matrix to ask whether an execution has
no matching response, in either direction. It also checks that each
side admits an execution. The binary64 sufficient check instead
requires every pair of enabled executions to agree. A solver shortcut
in `comparison_proofs.py` must specify which contract it meets.
Preferred branches together must find exactly the same differences.
Sufficient checks may fail on equivalent plans, so a failed check
cannot justify a counterexample.

### Retrieving a candidate model

The [solver interface](rbo_verifier/smt_process.py) checks ordinary proof
queries for a clean, timely status before requesting any model. Some
diagnostic probes are used exclusively to seek a witness. When their
model projection is ready, a single solver process can issue both
`check-sat` and `get-value`. A timely SAT with all requested values passes
the same protocol checks as a separately requested model. This saves
repeating the search. Model search requires a diagnostic probe and can
never return UNSAT. An unavailable model after UNSAT or UNKNOWN conveys
no conclusion. Unexpected errors still fail the protocol. Lazy List
projections keep the separate status check.

The caller still checks what the probe asserted. A hint on the exact
in-domain mismatch may exhibit a difference. A count estimate or an
abstract comparison can only propose an input for the ordinary replay
checks. [Protocol tests](ut/test_solver.py) cover stale, incomplete and
malformed responses and reject using this mode on a proof query.

### Which plan failed?

`witness_error_side` describes a difference already established by
the exact comparison. An asymmetric error branch can supply the
direction directly. Otherwise [execution status](rbo_verifier/outcomes.py)
computes two facts per side on the same input and routing. Is there
a legal success? Is there a legal error? Each fact binds all local
choices under the original enablement and range checks. For a buffered
query, every slot needs an execution. All slots must admit success for
the tuple to succeed, and any slot can supply a query error.

The label `before` requires an error and no success on the left, and
a success and no error on the right. The reverse gives `after`.
This excludes empty execution sets and mixed success and failure.
An empty result bag counts as success.

[Model flags](rbo_verifier/smt.py) appear after `check-sat` only in
the [witness request](rbo_verifier/smt_process.py). Z3 returns them alongside
the input values in one `get-value` response. They add no assertions.
The verifier omits the flags if their shared graph exceeds 16,384
nodes. When the graph retains a quantifier, Z3 cannot reliably evaluate
it in a model. In that case the verifier can check the direction
separately if it can pin the scalar inputs.

An abstract model can also suggest a real mismatch and still get the
direction wrong. In both cases, after confirming the mismatch,
[witness replay](rbo_verifier/replay.py) tries to refute each direction
on the same input. It retains only the
decoded rows, scalar parameters and any independently established
arithmetic facts. The direction is reported only if its negation is
unsatisfiable. Each extra check has at most 250 ms within the original
deadline. An inconclusive check leaves the confirmed mismatch intact
and supplies no label.

When a [scalar guard example](rbo_verifier/guard_probe.py) depends on
abstract text operations, replay checks the conjunction of all reported
failures. A disjunction can hold for every interpretation even if no
single guard always fails. The verifier omits the example if it cannot
confirm those specific failures on the decoded input. A guard example
explains an inconclusive verdict and cannot establish a counterexample.

The [observation tests](ut/test_observation.py) enumerate concrete
execution sets. The [bundle tests](ut/test_verify.py) compare the
factored status predicates with directly enumerated successful tuples
and errors under symbolic guards. The [SMT tests](ut/test_smt.py)
check that the formula through `check-sat` stays byte-identical.

### Scalar minimum and maximum

`LEAST` and `GREATEST` lower to YQL `Min` and `Max`. The [adapter](native_adapter/scalars.py)
requires the common data type and optionality inserted by YQL. It splits
each list of arguments after the first ⌊n/2⌋ entries, following
[BuildMinMax](../../../../../../yql/essentials/minikql/mkql_program_builder.cpp).
The native archive retains child order even when YQL marks the inputs
unordered. The verifier retains that order through each binary call.

Any missing operand makes a scalar result NULL. The [encoder](rbo_verifier/scalar.py)
orders integers and the supported temporal values numerically, text by
its byte-order rank and Booleans with false first. A text result inherits
the larger of the two byte bounds when both are known. With equal-scale
Decimal operands, [Min](../../../../../../yql/essentials/minikql/invoke_builtins/mkql_builtins_min.cpp)
and [Max](../../../../../../yql/essentials/minikql/invoke_builtins/mkql_builtins_max.cpp)
prefer a comparable operand over NaN. Two Decimal NaNs return NaN.

For Double, the [kernel](rbo_verifier/floating.py) selects the exact
numeric extremum unless either operand is NaN or the two zero signs
differ. These cases use separate shared functions for scalar minimum
and maximum on the ordered pair of input payloads. This leaves the
exceptional result unconstrained for both proofs and witness replay.
Swapping the operands can therefore give `UNKNOWN` when output bits matter.
The [regression examples](BENCHMARK_COVERAGE.md#scalar-extrema) include
both swapping arguments and changing the operation itself.

### UTC dates and intervals

The [native adapter](native_adapter/udfs.py) validates each UDF name,
argument type, cached return type, user signature and setting. It follows
`DateTime2.Split` only from a Date, Datetime or Timestamp. These three UTC
types represent epoch days, seconds and microseconds. An integer cast
preserves the stored unit and checks the destination range. In contrast,
`DateTime::ToSeconds` changes the unit. Dividing a negative Interval
truncates toward zero.

The [UTC arithmetic](rbo_verifier/temporal.py) uses integer SMT terms.
On the supported dates, 1970-01-01 through 2105-12-31, March-based
four-year cycles have a single exception. Starting on 2100-03-01 the
calculation inserts the skipped leap day into the cycle count. January
and February belong to the preceding March year. Regular week 1 starts
on January 1 and the number advances each Monday. The ISO week number
comes from the ordinal of the Thursday in the same week.

For `StartOfYear`, `StartOfQuarter`, `StartOfMonth`, `StartOfWeek` and
`StartOfDay`, the adapter checks that the same split resource reaches
the boundary function and its result reaches `MakeTzTimestamp`.
The result carries timezone id zero. Its microsecond payload suffices
to compare two such values while its type stays distinct from Timestamp.
Stored zoned columns and external zoned parameters are rejected. The
first four days of January 1970 return NULL for `StartOfWeek` because
the preceding Monday lies before the epoch.

The constructors multiply by the unit size in the target's 64-bit
layout before checking the domain. This depends on the
[runtime arithmetic assumption](contracts/EXTERNAL_ASSUMPTIONS.md).
In particular, the native runner returned −1,000 microseconds for
`IntervalFromMilliseconds` applied to the largest Int64.

The [formatter](rbo_verifier/text_facts.py) emits exact literal bytes for
known instants. Symbolic dates use a shared injective function with a
10-byte result. Datetime and Timestamp share one function on microseconds.
At a whole second it has a 20-byte result ending in `Z`. The native
format adds a dot and six digits for a nonzero fraction, giving 27 bytes.
The symbolic model constrains length and injectivity. A difference that
depends on the other bytes still needs witness validation.

### Extended dates and durations

The [slot bounds](rbo_verifier/types.py) come from
[udf_data_type.h](../../../../../../yql/essentials/public/udf/udf_data_type.h).
`Date32`, `Datetime64` and `Timestamp64` store signed epoch days, seconds
and microseconds. The largest `Interval64` is the difference between the
last and first `Timestamp64` instants. The ordinary calendar UDFs above
retain their original input domains.

The [adapter](native_adapter/scalars.py) normalizes mixed comparisons
to signed microseconds. Both operands must be instants or both must be
durations. The [direct storage form](native_adapter/storage.py) uses the
captured column types and literal slots. A mapped cast can collapse to
one optional cast only when the present branch converts the bound item
and the missing branch preserves NULL. The core still rejects raw
comparisons of different slots.

Logical join keys follow the same rule. A comparison of different
temporal slots stays inside the join predicate so a failure to match
still preserves the required side of an outer join. A staged plan must
show the conversion. The original columns still determine routing.
Identical slots support null-equal keys, including extended dates and
durations. These conversions are deterministic and can return NULL
without raising an error, so a closed correlated probe can reuse them.

[MiniKQL casts](../../../../../../yql/essentials/minikql/invoke_builtins/mkql_builtins_convert.cpp)
check the nonnegative input range before narrowing an instant.
Signed [unit conversion](rbo_verifier/temporal.py) truncates toward zero.
Consequently one microsecond before the epoch casts to day zero as
`Date32` and to NULL as `Date`. Duration narrowing uses the signed
`Interval` bounds instead.

For `StrictCast` a successful range check is only the first step.
Conversion to coarser units must also preserve the instant. For example,
one microsecond before the epoch fails a strict conversion to `Date32`.
Exactly one day before the epoch succeeds.

An integer cast to Date, Datetime or Timestamp is already in days,
seconds or microseconds respectively. The [encoder](rbo_verifier/scalar.py)
checks the original integer against the half-open UTC range before any
storage conversion. Negative values and values at or above the limit
yield NULL. Both the adapter and the IR checker require an optional
result unless the entire input type fits and the input is required.
Casting a UTC value to Double uses its unsigned storage count and the
existing binary64 integer conversion model. UTC text uses the same
calendar and clock fields for String and Utf8.

[Addition](../../../../../../yql/essentials/minikql/invoke_builtins/mkql_builtins_add.cpp)
and [subtraction](../../../../../../yql/essentials/minikql/invoke_builtins/mkql_builtins_sub.cpp)
operate in microseconds, check the domain and only then return to the
result unit. A shifted instant retains the instant slot. Subtracting two
instants gives a duration. For a duration result either extended operand
selects `Interval64`. The duration kernels check overflow. For instant
shifts, wrapping a signed 64-bit intermediate cannot turn an invalid sum
into a valid instant. The widest instant range spans `MAX_INTERVAL64`
microseconds and twice that span is less than 2⁶⁴. Thus the SMT model
can use unbounded integers and the scaled domain check. Constant folding
accepts only whole-unit shifts.

### Unicode text

The [adapter](native_adapter/udfs.py) checks the function name, both
copies of the signature, argument types, AutoMap, optional argument
count and execution flags. The [runtime implementations](../../../../../../yql/essentials/udfs/common/unicode_base/lib/unicode_base_udf.h)
take valid Utf8. For each present value with `n` code points and `b`
bytes, `n ≤ b ≤ 4n` and `b < 2³²`. A count of zero identifies the
empty string. For a selected literal, the [SMT facts](rbo_verifier/text_facts.py)
use its actual code point count. Combining marks count separately.

`Unicode::Substring` [skips twice](../../../../../../util/charset/utf8.cpp).
Clip the offset to `n`, then clip the length to the remaining count.
A NULL offset means zero. A missing or NULL length takes the rest.
This avoids overflow when both arguments are large. The resulting
string has exactly the clipped count and can use at most the source
byte length. Taking all code points returns the source. Otherwise the
content can remain abstract, shared across calls with the same source
and clipped bounds.

The byte `Substring` [builtin](../../../../../../yql/essentials/minikql/invoke_builtins/mkql_builtins_substring.cpp)
uses Uint32 offsets and lengths with the same defaults. It clips against
the number of [bytes](../../../../../../yql/essentials/minikql/mkql_string_util.cpp).
Zero bytes identify the empty string. Each present, non-NULL stored
input gives `Size` and both slicing operations a common upper bound on
the byte count. No storage limit is imposed on the payload of an absent
row or a NULL field.

For four constant offset and length pairs the checker tries concrete
sources and fixes the result on each representable pair. The example
generator may prefix a literal with enough padding to reach an offset of
up to 16. The checker slices the actual source and records its length
and normalized bounds. A byte cut can leave an invalid UTF-8 sequence.
Such a result retains its exact byte count and no literal content fact.
The [tests](ut/test_string_proof.py) cover split characters, maximum
unsigned indices, NULL defaults and equality with a complete slice.

`Unicode::Strip` can only remove characters. `Unicode::ReplaceAll`
uses [SubstGlobal](../../../../../../util/string/subst.cpp), which
skips empty patterns and replaces non-overlapping occurrences.
Replacing a pattern with itself leaves the input unchanged. The
checker requires a literal replacement. For a nonempty literal
pattern, its byte length bounds the replacement length. A variable
pattern permits a replacement of at most one byte. Either the pattern
is empty or each occurrence consumes at least that many bytes.

For up to 32 short inputs the checker evaluates the three
[case mappings](../../../../../../util/charset/wide.cpp) and stripping on
ASCII only. `ToTitle` uppercases the first character and lowercases the
rest, even after spaces. For other Unicode inputs these functions stay
abstract. The byte-oriented `String::AsciiTo*` functions transform ASCII
bytes anywhere and leave all other bytes intact.
Up to four constant replacement pairs use exact UTF-8 matches. No
nonempty pattern can begin at a continuation byte. These equations
constrain only the concrete calls. Input suggestions based on them
are omitted from proof and replay queries. The [runtime check](runtime_ut/replay_text.py)
compares the equations with both optimizer modes.

The [string predicates](../../../../../../yql/essentials/udfs/common/string/string_udf.cpp)
wrap the corresponding byte tests with a false result on missing
input. Character classes use separate deterministic functions for
each reviewed Unicode UDF. The verifier never infers platform-specific
character classifications from Python. A candidate counterexample
must survive the [independent check](#checking-a-witness-with-abstract-functions).

### Derived tuples, structs and nested optionals

The [product encoding](rbo_verifier/products.py) represents a flat tuple or
struct as one value. Each required integer or Boolean occupies a digit
from zero through the size of its domain minus one. For a nullable field,
the radix increases by one, zero denotes NULL and present codes shift up
by one. Division and remainder by the successive radices recover every
digit. This makes equality of the integer codes equivalent to equality
of all the fields, including their NULL bits. The type checker compares
field types, order and struct labels before comparing codes.

The outer NULL bit is independent. A left join can therefore distinguish
padding from a matching tuple whose fields are all NULL. The same rule
distinguishes a missing nested optional from `Just(NULL)`. Grouping and
NULL-safe keys use the whole code. Ordinary equality is FALSE on any
definite mismatch and otherwise NULL if a comparison is unknown.
`SOME` selects one whole payload from its shared visit order.

These are derived logical values with up to 32 integer or Boolean
components. They have no storage, ordering, parameter or physical
join-key packing contract. The [tests](ut/test_products.py) compare
the encoding with fieldwise equality at both ends of Int64 and Uint64.

### Tuple comparisons and ColumnShard filters

For two literal tuples the [logical reader](native_adapter/lower.py) checks each tuple annotation
against its fields. It accepts equal nonempty widths up to 32 and only
stable inputs whose evaluation can be skipped or repeated safely.
The [expansion](native_adapter/scalars.py) follows
[SqlEqualTuples and SqlCompareTuplesImpl](../../../../../../yql/essentials/core/peephole_opt/yql_opt_peephole_physical.cpp).
Equality combines field comparisons with AND. Inequality uses OR.
Either can be decided by a definite difference beside a NULL.
Ordering advances to the next field only on a definite tie. With a
NULL at the first undecided field, the result stays NULL. Only the
last comparison can use the inclusive part of `<=` or `>=`.

The [ColumnShard reader](native_adapter/olap_predicates.py) decodes
the storage program independently from the logical predicate. It
follows the [compiler](../../../query_compiler/kqp_olap_compiler.cpp)
for typed arithmetic, comparisons, byte predicates, explicit defaults
and conditionals. For example, an equality feeding a conditional can
have a false default while a comparison under NOT has a true default.
Reading that bit from the program preserves the difference. Negation
requires a non-nullable Boolean. Column bindings and result descriptors
are checked against inferred types. A budget limits the size and depth
of each program, including repeated uses of a shared subtree.

The adapter checks `KqpOlapApply` through the YQL scalar reader with
its own positional bindings. The final result must be a required Bool.
A separate check limits the lambda to total operations so combining
filters cannot hide an error on a rejected row. Named string calls
require an empty options struct, the positional pair and the checked
UDF signature. Compiled LIKE and ILIKE have different function identities
selected by the captured `CaseSensitive` option.

### Mixed floating predicates

The floating input mode keeps the exact IEEE bits of a stored `Float`
or `Double`, including signed zeros and NaN payloads. Witnesses use
eight or sixteen lowercase hex digits respectively. A result comparison
observes the bits. Ordinary equality rejects every NaN and equates the
two zeros. Group equality also treats all NaNs as peers.

Scalar `IS NOT DISTINCT FROM` distinguishes types before promotion.
For identical underlying slots YQL can use `AggrEquals`. With different
floating or Decimal slots it unwraps optionals, equates two NULLs and
compares present values with ordinary `=`. In particular a Float NaN
and a Double NaN differ here. A hash join can still compare the
promoted keys as peers. The [adapter tests](native_adapter/tests/test_join_keys.py)
exercise both rules and both NULL bits independently.

The [comparison kernel](rbo_verifier/floating.py) compares mixed widths
using an exact widening for finite values, including all 23 possible
leading bits of a binary32 subnormal. Infinities keep their signs.
For NaNs only the classification matters. The temporary comparison
value cannot be projected or sent through a shuffle. The
[binary32 tests](ut/test_binary32.py) check every exponent boundary,
extremum winners and the routing equivalence classes.

Logical grouping on `Float` and `Double` selects one original key tuple
per peer class. All its fields come from the same member, including
mixed widths. A proof that treats group outputs as fixed must either
exclude [floating keys](rbo_verifier/model.py) or account for that choice.
The [representative tests](ut/test_double_distinct.py) exercise the
two zeros and different NaN payloads together.

`MIN` and `MAX` may return any original payload in the winning peer
class, with NaNs last. A structural match must preserve the entire
reduction and its choices. Independent schedules can still disagree on
the exact bits. The [aggregate contracts](rbo_verifier/aggregate_types.py)
admit both widths for key selection, `SOME`, counting and extrema, including
their checked intermediate and final phases. Only Double has an arithmetic
schedule for SUM and AVG. A staged floating grouping key requires key-only
deduplication, DISTINCT aliases or simple reductions whose values are
independent of the chosen tuple. These include counts, modular integer
sums and exact extrema. These checks do not certify
storage pushdown or a particular tie choice in a database execution.

The [scalar adapter](native_adapter/scalars.py) reads ASCII decimal
literals, signed `inf` and signed `nan` up to 2,048 characters. It
matches `GenericTryFloatFromString` in `yql/essentials/utils/parse_double.cpp`
and `TryFromStringImpl<float>` in `util/string/cast.cpp`. Decimal text
rounds to binary64 first, even for Float. Narrowing that value rounds
again to binary32. The [literal tests](native_adapter/tests/test_floating_literals.py)
include a decimal just above a halfway point that rounds to the tie
in binary64. Both widths retain signed zeros, infinities and the
sign of the quiet NaN. A local constant fold compares all result bits.

A Float slot and its IR payload both have 32 bits. A materialized
conversion to Double widens finite values exactly. Conversion to Float
has separate normal and subnormal rounding paths, preserves the sign
of zero and overflows to signed infinity. Both conversions preserve
the NaN class and leave the exact NaN bits to a shared function.

When a pair already narrows Double to Float, the [comparison kernel](rbo_verifier/floating.py)
can reuse that conversion in an ordinary equality. A Float equals a
Double exactly when both equal the rounded Float. Requiring the Double
to equal the rounded result excludes every lossy match. Either NaN
fails ordinary equality and the signs of zero still compare equal.
The [round-trip test](ut/test_floating_casts.py) proves with SMT that
every non-NaN binary32 pattern survives widening followed by narrowing.

The [explicit conversion kernel](rbo_verifier/floating_casts.py)
normalizes a present integer in six fixed shifts. The leading bit ends
at position 63. It then rounds once to 24 or 53 significant bits,
breaking ties to even. This matters for `Uint64` to `Float`, where
going through `Double` could round twice. The
[conversion tests](ut/test_floating_casts.py) compare integer distances
to neighboring binary32 values and check both sides of each floating
exponent boundary. The reduction kernel can still abstract a conversion
inside a large arithmetic tree.

For an inequality between a promoted integer and a finite literal in
the same floating slot, [predicate facts](rbo_verifier/predicate_facts.py)
can use an integer cut. For `<` and `>=` the cut K is the ceiling of the
literal. For `<=` and `>` it is one plus the floor. Require K to fit the
source slot and both K−1 and K to be exactly representable in the
destination. Round to nearest is monotone, so no integer can cross
that cut. The expression evaluates the original nullable operand once.
The [explicit evaluator](rbo_verifier/scalar.py) retains the full
conversion. The tests ask SMT for a disagreement on any Int64 input at
fractional, signed zero, integral and precision limits in both formats.

For arithmetic producing Float, computing in binary64 could miss
rounding. The adapter handles one exact case. For integer zero and a
normal Float literal, addition in either order and subtracting zero
preserve the literal. Subtracting the literal from zero flips its sign.
All these results are representable without rounding. The rule excludes
signed zero and subnormal literals.

Otherwise a distinct deterministic function of the original operands
for each operation and pair of input types can return any binary32
payload. The adapter checks NULL propagation independently. This path
accepts integer and Float inputs, with a nonzero constant divisor for
division and remainder. A proof must hold for all interpretations and a candidate
difference still needs [witness replay](#checking-a-witness-with-abstract-functions).

### Scalar cast contracts

The [adapter](native_adapter/scalars.py) compares an integer with zero
when casting it to Bool. For a present Bool it selects zero or one in
the requested numeric type, or the lower-case text `false` or `true`.
All of these conversions propagate NULL.

[Symbolic SafeCast](native_adapter/contracts.py) checks the source
and target slots, including Decimal precision and scale. The function
identity includes both slots. A missing input bypasses the function
and returns NULL. For a present input, text parsing and Double to Bool
can also return NULL. Numeric formatting and conversion to a floating
slot always return a present value for the admitted numeric inputs.
No inverse, injectivity, arithmetic or ordering property follows from
these contracts. A proof must hold for every allowed function.

For an explicit integer-to-Float cast the
[tests](native_adapter/tests/test_contracts.py) change the source column
and check the witness by independently rounding the projected inputs.
[Formatting](rbo_verifier/text_facts.py) uses a separate function for
each floating width on the original bits. It fixes only the spellings
`-2`, `-1`, `-0.5`, `-0`, `0`, `0.5`, `1`, `2` and `4` for the corresponding
exact inputs. No assumption of injectivity is needed.

### Filter initialization and YQL versions

The [program registry](../../../../tx/program/registry.cpp) calls
[LoadKernels](../../../../../../yql/essentials/core/arrow_kernels/registry/registry.h)
with its default [minimum language version](../../../../../../yql/essentials/public/langver/yql_langver.h).
On main `32979253d20` that is 2025.01. Ordinary expressions use the
language version in the capture. Recheck both the caller and the default
when updating the [adapter](native_adapter/udfs.py).

* [DateTime2.Parse](../../../../../../yql/essentials/udfs/common/datetime2/datetime_udf.cpp)
  accepts the terminal numeric `%z` format from 2025.05. Its ColumnShard
  counterpart fails during initialization. The adapter checks the
  `MakeDate` wrapper and the full comparison with a Date column.
* [Re2.Grep and Re2.Match](../../../../../../yql/essentials/udfs/common/re2/re2_udf.cpp)
  reject invalid patterns from 2025.03. Earlier versions match nothing
  under the default `YQL_RE2_REGEXP_PROBABILITY_FAIL=0`. Results for
  invalid patterns require that default on the earlier executor.
  The syntax check proves unbalanced parentheses only in short patterns
  made of ASCII letters, digits, spaces, underscores and parentheses.
  An unrecognized pattern alone never establishes a compilation error.

For staged reads the [adapter](native_adapter/reads.py) checks storage, columns and predicate
coverage against the operator. Every range and OLAP program must have
an inline predicate or an explicit reference to the native expression.
The exporter remains responsible for the meaning of an inline predicate.
Only the verifier can add scan error flags, on its own copy of the read.

The adapter records `error_on_nonempty` only for a mandatory filter
on one unconditional, unfiltered column read. Compound predicates,
ranges and limits can change demand and stay outside that rule.
The [scan evaluator](rbo_verifier/relation.py) uses the disjunction
of input row presence bits. An empty table never starts the filter.
A NULL value or a later rejected row still starts it. An opening
error such as a reversed Decimal range also applies to the empty table.
The [runtime controls](runtime_ut/replay_kernel_versions.py) exercise
both optimizers with pushdown enabled and disabled.

The bag and projection signatures require `Scan.can_summarize_as_bag`
at the scan itself. Neither signature represents a read error or a
storage cutoff. Even a proved condition on all aggregate or Concat
inputs cannot establish that the reader will deliver them. The
[regressions](ut/test_scan_effects.py) exercise both failure times,
both sides and multiple result slots. The single-row SMT check retains
the actual scan and includes the possibility of an empty table.
[Validation](rbo_verifier/plan_schema.py) limits fallible reads to one
unconditional scan with filters, maps and full sorts. On the nonempty
branch the opening and first-batch triggers have the same values for
each singleton as for the whole table, even when all rows are filtered
out. The [row reduction](rbo_verifier/verify.py) checks the original
roots under the usual single-row and comparator constraints.

### Regular expressions

The [adapter](native_adapter/udfs.py) checks the callable signature, run
configuration and absent options of `Re2.Grep` and `Re2.Match`. This includes
the lambda used by the storage filter. Only the outer application inside
that lambda may omit its type. Missing input returns false.

A [small parser](rbo_verifier/regexp.py) limits the pattern to 256 code
points. It accepts literals, escaped metacharacters, dot, simple ASCII
classes and ranges, the quantifiers `?`, `+`, `*` and outer anchors.
It rejects grouping, alternation, mode flags and unrecognized syntax.
Compilation must be safe before we treat the call as total. In particular,
[pushing an invalid pattern into storage](FINDINGS.md#regexp-pushdown-can-hide-a-compilation-error)
can change whether the query fails.

SMT uses separate deterministic predicates for a substring search and
a full match. With both anchors the accepted grammar forces a full match,
so both calls can use the same predicate. The end anchor requires the
actual end of input, including after a final newline.

For known byte pairs the [literal constraints](rbo_verifier/text_predicates.py)
use a forward scan over reachable input positions. The [YQL UDF](../../../../../../yql/essentials/udfs/common/re2/re2_udf.cpp)
chooses the encoding from the pattern. An ASCII pattern consumes bytes
even on Utf8 input. Other accepted patterns consume Unicode code points
on the valid UTF-8 literals we enumerate. A work limit stops the scan
after at most a million budgeted pattern and input position pairs.
Omitting facts leaves more outcomes possible. A constructed example
only helps the solver find an input. As with other abstract functions,
a [witness check](#checking-a-witness-with-abstract-functions) must
establish that the difference survives the remaining choices.

### Compiled LIKE and ILIKE

The [adapter](native_adapter/udfs.py) checks the `Re2.PatternFromLike`
call, absence of an escape argument and explicit case sensitivity.
The [literal matcher](rbo_verifier/regexp.py) handles patterns of up to
128 characters from the checked alphabet and printable ASCII input.
It quotes parentheses, translates `%` and `_` to arbitrary sequences and
single characters respectively, and requires a full match. On this domain
there is no newline to distinguish dot modes. ASCII lowercasing of both
arguments suffices for case-insensitive matches.

The [literal facts](rbo_verifier/text_predicates.py) share the RE2 budget
of one million input and pattern position pairs. Unchecked pairs keep
the original deterministic functions. An example string and its
case-swapped variant serve only as candidate inputs.

### Simple ASCII ILIKE

The [YQL expander](../../../../../../yql/essentials/core/peephole_opt/yql_opt_peephole_physical.cpp)
chooses the ASCII kernels only for ASCII pattern bytes. The adapter checks
the direct literal on the logical call. For a pushed filter it checks the
[kernel name](native_adapter/storage.py), argument order, column descriptor,
literal and required Bool result independently of the original predicate.
Only the four String kernels and the [accelerated containment kernel](../../../../formats/arrow/program/ascii_contains/ascii_contains.cpp)
share this contract.

The [scalar model](rbo_verifier/scalar.py) gives equality, prefix, suffix
and containment separate deterministic functions. Each returns false on
SQL NULL, so negation returns true. Only the needle is canonicalized.
For literal pairs the [byte facts](rbo_verifier/text_predicates.py) fold A–Z
on both sides. The [prefix, suffix and equality helpers](../../../../../../util/string/ascii.h)
compare lengths and use `strnicmp`. This assumes the ASCII case mapping
of the C locale. Excluding NUL from the needle makes a zero in the
compared input either a mismatch or outside the compared bytes. A NUL
in the input to containment is an ordinary byte.

For example, `foo` matches both `%foo%` and `foo%`. Adding `xfoo` to
the concrete literals distinguishes them. The SMT model still admits
other byte strings. Discovery uses a bounded number of these examples
and [replay](#checking-a-witness-with-abstract-functions) checks the
distinction with unfixed function graphs.

### Binary64 scalar expressions

The [scalar encoder](rbo_verifier/scalar.py) keeps NULL separate from the
64-bit payload. In binary64 mode, unary minus toggles the sign bit and
absolute value clears it. Comparing the magnitude with the encoding of
positive infinity distinguishes finite values, infinities and NaNs.
These operations preserve the NULL flag.

| Comparison | +0 and −0 | Two different NaN payloads | Two NULLs |
|---|---|---|---|
| Ordinary SQL equality | true | false | NULL |
| `IS NOT DISTINCT FROM` and grouping | true | true | true |
| Same observed result | false | false | true |

Static `IN` uses ordinary equality. The admitted Double set contains only
finite, present literals, so a hash lookup using aggregate equality agrees
even for a NaN probe. Neither comparison justifies substituting one Double
payload for another. For example, a division can expose the sign of a zero.

The [Double to integer conversion](rbo_verifier/floating.py) compares
the original magnitude against the inclusive bounds before truncation.
For example, 127.5 fails an Int8 cast. The largest allowed Double for a
64-bit destination is the predecessor of 2⁶³ or 2⁶⁴. NaNs and infinities
lie above either finite bound. Both zeros and all subnormals convert to
zero, including negative subnormals cast to unsigned integers.

For `Float` the [conversion](rbo_verifier/floating.py) classifies
subnormals before widening. The upper endpoint has a separate rule.
[TFloatToIntegralImpl](../../../../../../yql/essentials/minikql/invoke_builtins/mkql_builtins_convert.cpp)
compares against the largest target integer converted to `Float`.
For 32-bit and 64-bit targets that limit rounds up to the first
out-of-range integer. At that one input the model admits every nullable
result of the target type through a shared function. This is a typed
model assumption. It gives no guarantee of portable C++ behavior at an
out-of-range conversion. The [tests](ut/test_floating_casts.py) require
this case to stay abstract.

For a normal magnitude at least one, shift the 53-bit significand left
by eleven. The resulting integer has its leading bit at position 63.
For an in-range exponent E before bias removal the remaining shift is
`1023 + 63 - E` positions to the right, between 0 and 63. Six conditional
divisions by constant powers of two implement this exactly. Restoring
the sign after division gives truncation toward zero. The procedure
uses only integer arithmetic and comparisons in SMT.

Floor, ceiling, truncation and square root each use a distinct deterministic
function on payloads. Math::Round also takes the Int32 precision, with
zero for an absent argument or NULL. An equivalence proof has to work for every possible
interpretation. Only [witness replay](#checking-a-witness-with-abstract-functions)
can use the sampled values below.

### Separating results with an optional scalar error

The [scalar witness rule](rbo_verifier/witness_policy.py) covers one
case where a possible error cannot hide a difference. Take complete
logical results with no other exclusions. Reading a failing checked
column raises an error. If the check is skipped, the unchecked projection
retains the original value. A successful evaluation that skipped the
check is still possible with that projection because its data, keys
and predicates are unchanged.

Require one always-enabled successful result on each side under the
unchecked projections. Reject alternative outcomes, local choices,
decision branches, reduced domains, routed execution and checks already
classified as dependent on a particular probe or page. A shared terminal
sort may be factored out only when every row fits and the orders coincide.
Every sequence then recovers its bag.

Suppose the unchecked results are `A` and `B`. When only the second
plan has a failing producer, the first must return `A` and the second
can return at most `B` or error. If `A` and `B` differ, those sets are
disjoint. The reverse direction is symmetric. Two failing producers
could share an error. Equal unchecked results could agree when the
check is skipped. Neither case qualifies.

[Replay](rbo_verifier/replay.py) fixes the input and must refute any
way to make the results equal or make the two failure bits equal.
All function interpretations remain free subject to their contracts.
`scalar_guard_separation` reports no failure direction. The ordinary
exclusions and equivalence obligation remain intact. The
[semijoin tests](native_adapter/tests/test_scalar_demand.py) include
the cases of an empty probe, two failing counts and a failed replay.

### Repeating one input row for a count threshold

[Repeated input](rbo_verifier/repeated_input.py) checks one specific
database for a difference in **result presence**. It can never return
an equivalence proof. The two logical plans must pass ordinary admission
at the full count `N`. There is one base table and no caller-supplied
constraints, indexes, parameter values or subqueries. The first complete
row passes the same input checks as any other explicit witness.

An unconstrained bag can repeat the row. When keys exist, one integer
column present in **every** key takes the values `0` through `N - 1`.
They must fit the column type. Neither scan may read it, including
through private predicate columns. The expansion therefore preserves
every visible input and satisfies every key.

Under each fixed interpretation of the calls, total row-local operators
pass either all copies or none. Ordinary keyed grouping then produces
at most one group. Within the group a counted value contributes zero
when NULL, one for `DISTINCT` and `N` otherwise. The count fits Uint64.
The reduced plan rechecks the types of every HAVING filter with just
these counts in scope. It may discard unused extrema and integral
averages because they cannot fail here. No claim about their rounded
values is needed. A positive top limit, sort or total final projection
preserves presence.

Both reduced plans return the same constant on success with a row.
A fresh explicit replay on the fixed representative must distinguish
them. Missing witnesses, agreement and payload-only differences give
no conclusion. [Tests](ut/test_repeated_input.py) also compare small
expansions directly in the original plans.

### Checking a witness with abstract functions

A satisfying abstract mismatch gives a candidate input. The
[replay checker](rbo_verifier/replay.py) can confirm it without implementing
the called function. It asks whether **any** allowed interpretation lets the
plans agree or reach a model exclusion on that input. Confirmation
requires UNSAT. An exclusion reachable elsewhere still blocks a proof.

[Scalar encoding](rbo_verifier/scalar.py) records this obligation as soon
as it declares any opaque application or checked-concatenation failure.
Both native and semantic inputs use this rule. The fingerprint determines
which calls must agree. It cannot certify which results they return.

The [inspector](inspector/trace.py) uses the same verdict conversion. It
can request intermediate values from the candidate model. Only database
and parameter values enter the second check. On a confirmed abstract
witness, `trace_scope: "one_model"` marks the displayed intermediate
values as one possible execution. The difference is forced even if an
intermediate value can change.

For example, an unrequested lookup key can have two matching rows.
That makes scalar error timing relevant on some databases. The witness
search can still select a database where the query actually reads the
duplicate key. It checks the full exclusion again with the function
results free. If a function could change which group is read and leave
a failing group unprobed, that candidate cannot establish a difference.

* Keep row presence, NULL flags, scalar parameters and non-NULL numeric
  and Boolean inputs. Decimal values retain their scaled codes, including
  the three non-finite codes. Absent rows and NULL payloads need no value.
* Check the decoded strings against their input byte limits. Keep equality
  and order among the input strings and all actual literals. An input may
  move to a different rank when a function result moves across it. Fixing
  its rank could leave no room for a valid result. The
  [order constraints](rbo_verifier/smt.py) equate ties and compare adjacent
  distinct values. Transitivity supplies every other comparison.
* For `function_independent`, agreement means there is no unmatched
  execution in either direction. The initial SAT search leaves the
  source choices free. [Replay](rbo_verifier/replay.py) binds them
  existentially inside the negation of the mismatch, retaining their
  ranges, enabledness conditions and the response quantifiers. One
  matching execution or a disabled choice cannot establish equality
  of the outcome sets.

  On larger choice vectors, replay can first try the source visit
  suggested by the discovery model. If `M(x)` is the original mismatch
  with all responding choices still bound, the sufficient test refutes
  `NOT EXISTS x. range(x) AND x = guess AND M(x)`. Restricting this
  existential makes its negation easier to satisfy. Refuting that
  negation therefore suffices even for an untrusted guess. The domain
  exclusion remains outside this expression, and every admissible
  function interpretation remains possible. A failed trial falls back
  to the original quantifiers so the source visit may depend on the
  interpretation. [Tests](ut/test_schedule_proofs.py) cover differing
  responses, changing visits, unreachable guesses and domain holes.

  Binary64 disjointness uses its own stronger
  check for any shared outcome. Keep all interpretations consistent with the contracts
  and [byte facts](rbo_verifier/text_facts.py) below. Every actual execution on the decoded input
  admits such a ranking by the [string order argument](rbo_verifier/string_order.py).
  Other inputs can share this ranking, which can make confirmation harder.
  The rank table stores a starting rank and prefix for each run of NUL
  extensions. Decoding the nth entry appends n NULs, counting from zero.
  The verifier budgets all nonliteral terms, including unused inputs.
  It checks the byte cost of the full expansion and the longest value
  before use. A dense formula export separately limits the number of
  strings it materializes.
* For text calls, first try up to 32 short literals or NULL. For dates
  and slices use the input examples of the corresponding operation when
  available. A conditional expression can pass these suggestions to
  either value arm. Its condition gets no suggestions from the result.
  For a join using parsed dates, try dates from predicates before the
  endpoints of the date range. A table with several required integer
  columns can supply two matching rows, one per date. A decimal price
  of one uses the scale of its input column. The [date join test](ut/test_string_proof.py)
  also needs a different price that forces this search to fall back.
  If needed, try unrestricted inputs, then
  change a direct input comparison with a literal. The new value must be
  non-NULL and its row must be present. Otherwise the solver could change
  a hidden payload without changing the database. This last search skips
  quantifiers and limits its graph walk to 16,384 nodes. All attempts share
  the original solver deadline. Search constraints apply only to candidate
  queries. Failure to find a witness never proves equivalence.

For a restricted comparison with a directly decodable witness, first
ask for the full in-domain mismatch and its model without suggesting
alternative column values. For a comparison with schedule checks, the
[search](rbo_verifier/witness_search.py) can also require the last
disjunct of that mismatch. This usually asks for an execution on the
second side with no matching execution on the first. Its position only
affects search order. A miss leaves the full query, including the other
direction and empty languages, to the [solver](rbo_verifier/solver.py).

For a fixed input with text functions, trying the same input without
literal suggestions avoids asking for a second, often incompatible,
set of strings. The ordinary function-independent replay still has
to refute agreement. A feasible interpretation alone cannot confirm
a difference.

[Input binding](rbo_verifier/input_binding.py) substitutes exactly the
terms asserted on the original input symbols. A supplied text value
uses the script's deferred literal for those bytes, so equal strings
can share an expression before building joins. The script still assigns
ranks after collecting all literals. While grouping or partitioning,
it can already decide equality of two concrete atoms that it owns.
Unread input columns stay out of the interpreter's literal selection.
The final constraints pin every supplied column, including unread ones.
The bounded set of predicate samples prefers actual arguments over
shorter unrelated literals. A fixed value can participate in ordinary
ground evaluations. Calls outside the checked alphabet still
need independent confirmation. The [text tests](ut/test_string_proof.py)
compare this substitution with pinning the input after evaluation,
including NULL, embedded zero, and distinct Unicode spellings.

After the small binary64 probes, the verifier can sometimes rule out
every disjoint witness with one SMT query. Replay requires that no
choice of schedules permits either an empty execution language or a
shared outcome. Test this necessary condition with all free choice
variables set to zero. Leave the database and arithmetic functions
unrestricted. Keep the original enabled guards and quantified checks
for empty languages. A disabled schedule cannot supply an agreement.

UNSAT here stops only the search for a disjoint witness. For example,
the sets {0, 1} and {0} have a shared outcome and still differ. The
verdict stays `UNKNOWN`. SAT or a timeout continues the search with
the original replay obligation and all schedules free. This preliminary
query receives at most two seconds and a quarter of the remaining budget.

The [concatenation facts](rbo_verifier/text_facts.py) use up to 16
literal atoms of at most 1,024 code points each. Fix a concatenated
result only when its bytes also appear in the selected set. The
[predicate checker](rbo_verifier/text_predicates.py) collects up to 16
actual predicate and needle pairs, plus up to 16 literal alternatives for
each dynamic byte predicate. Examples can combine several fragments
from the same operand, including a mix of LIKE and containment checks.
For a single prefix, suffix or containment test, try the needle and an
extension that also matches it. This lets two matching rows disagree on
`MIN` and `MAX`. The [search](rbo_verifier/witness_search.py) can try
concrete literals just for the predicate arguments and leave unrelated
fields free. A field restricted by a range may need two different values
even if only one plan literal falls inside the range.
Each checked truth value comes from evaluating the two concrete byte
strings. Skipping a pair admits extra interpretations. A representative
chosen to display a string rank supplies no such facts.

On wide tables the [text search](rbo_verifier/witness_search.py) can first
try NULL or one short literal for text cells absent from the mismatch
formula. This is only a guess. A unique key or an auxiliary definition can
still need these fields. The next search restores the full literal choice.
Every witness must pass the same fixed-input replay.

For `ValidateUtf8`, every present, non-NULL `Utf8` cell and every
non-NULL `Utf8` parameter supplies one positive validity fact. MiniKQL
checks [the same encoding](../../../../../../yql/essentials/minikql/mkql_type_ops.cpp)
for typed values and conversions. A `String` matching that input by
bytes must therefore survive conversion. An arbitrary `String` may still
contain invalid bytes. [Tests](ut/test_string_proof.py) guard against
inferring validity from a missing input or from the printed witness.

Integer parsing shares three functions of the byte rank across all widths.
They give a mathematical integer, validity in the union of supported ranges,
and the presence of a leading minus. A successful cast also requires that
the number fits the destination. Unsigned targets reject the minus even
on zero. The literal parser accepts an optional sign and one or more
ASCII digits. It strips leading zeros before checking for overflow.

Formatting a present integer yields at most 20 bytes. On that rank the
decoder must succeed, recover the original value and report a minus
exactly for negative values. This left inverse proves round trips and
injectivity. Only a canonical spelling can fix the formatted rank of a
literal integer. For example, `+001` and `1` parse alike and only `1` is
the result of formatting that number.

ASCII case functions keep the input byte length. A selected literal fixes
their output rank when the resulting bytes also occur in the selected set.
Integer boundary strings and mixed case examples provide extra literal
atoms for witness search. Inputs still range over the full order model.
Every witness must survive the same independent replay.

For each present, successful `Concat(x, y)`, the byte length is the sum
of the operand lengths. Given the result and either operand, removing
that prefix or suffix recovers the other operand. The result alone cannot
recover the split. These identities use one length function per problem,
before local size clamps, and hold across all bounded execution choices.
The verifier checks the original overflow exclusion separately. If some
input could overflow, a different input can still be a witness when
agreement and all exclusions are impossible on that input.

For `disjoint_outcomes`, consider two nonempty execution languages.
The original binary64 obligation asks whether **some** pair differs.
Its negation asks whether **all** pairs agree.
That would miss a common result when both plans can produce 0 or 1.
The [replay formula](rbo_verifier/outcomes.py) instead searches for
an empty language on either side or **one** agreeing pair. It binds
local choices for the emptiness tests and leaves both schedules free
for the agreement test. Double inputs retain their 64 bits. Arithmetic
functions, routing and visit orders can change from the candidate model.

The `binary64_ground_replay` method checks the same condition with a
[finite set of arithmetic facts](rbo_verifier/floating_replay.py).
The functions come from the encoder that built the pair or result bundle.
For example, the allowed interpretations of division and remainder must
now satisfy `2.0 / 2.0 = 1.0` and `2.0 % 2.0 = +0.0`. That suffices to
distinguish two filters that compare these results with zero.

* The table covers +0, 1, 2 and 4 for integer conversion and also 0.5
  for arithmetic on Double inputs. It also checks conversion of the five
  Int64 and Uint64 values starting at 2⁵³ and their negatives for Int64.
  The [search](rbo_verifier/witness_search.py) can try a one-row input
  near this boundary. It discards the hint before replay. No sample
  restricts the inputs of an equivalence proof. The representable values there
  have spacing two. At offsets 1 and 3 ties round to even, giving offsets
  0 and 4 respectively. Every other sampled conversion, addition,
  subtraction, product, quotient and remainder with a finite result is
  exact. Nonzero divisors are powers of two apart from `6 / 3` and `3 / 3`. Finite square root inputs
  for this basic table are +0, 1 and 4. Cancellation gives +0 under
  round-to-nearest.
* For a Double mean, adding a key to DISTINCT can admit duplicate copies
  of a value. With only two equal inputs the exact mean can stay the same.
  The search tries `1, 1, 4`. The sample covers both orders of `1 + 5`,
  conversion of the count 3, `5 / 2` and `6 / 3`. Every grouping of the
  three terms gives 2, while reducing the two distinct values gives 2.5.
  The agreement check still chooses visits and merges freely.
* For an integer AVG the compact encoding can convert the final integer
  subtotal directly. Replay covers Int64 totals 3 and 6 and the additional
  exact division `3 / 3`. A three-row input can also use `1, 2, 3` as
  its primary keys. The [sample size](rbo_verifier/row_samples.py) looks
  for DISTINCT on AVG or a separate deduplication feeding an average.
  At large bounds only a confirmed witness can transfer. A failure to
  distinguish the plans at three rows gives no proof at a larger bound.

  A [fast probe](rbo_verifier/solver.py) can try a fixed group before the
  general domain test. It checks the mismatch inside the model domain.
  The independent replay must refute both any domain exclusion and
  any shared result for the chosen data. In particular it drops all
  suggested visit orders. The ordinary proof path still needs the
  original universal domain check.
* For grouped integer `STDDEV_SAMP` the [input search](rbo_verifier/moment_inputs.py)
  tries `−1, 3` in each of two groups. It can trace a pair of literal
  comparisons through conditional selections to suggest group labels.
  The search uses consecutive integer keys and one row in the other
  tables. For a supplied database the probe tries its existing values
  in an initial visit order. Replay keeps only the decoded data from
  discovery and checks all legal visit orders again. The
  [ground equations](rbo_verifier/floating_replay.py) cover
  both visit orders and the merge of two singletons. The mean is 1 and
  the sample variance is 8. The square root is rounded once using
  [integer midpoint comparisons](rbo_verifier/integral_variance.py).
  Dividing that result by the mean preserves its bits. The [group
  test](ut/test_integral_variance.py) changes a threshold from 1.5 to 3
  and rechecks the difference on a fresh four-row model.

  A second pair tests `> 1` against `>= 1`. For `p = 131836323` and
  `q = 93222358` the readings `p − q` and `p + q` have mean `p`.
  Both visit orders and the merge give sample variance `2q² = p² − 1`
  exactly. The square root rounds to `p`, so the binary64 coefficient
  is exactly one even though its real value is smaller. These extra
  ground equations apply only during witness replay.

  When groups come from a [lookup](rbo_verifier/deviation_samples.py),
  the search can supply two different lookup keys with one common group
  label. It tries reusing one group, missing a reference or giving two
  groups different secondary keys. It can also try both groups with
  different coefficients. Column lineage here is a hint. Every proposed
  database still has to satisfy the original constraints and replay.

  A third sample `−2, −2, 4` gives mean zero, while its distinct values
  have mean one. The first pair has squared deviation sum 0 or 18.
  The final update adds 24 or 6 respectively. Every order gives the
  same final sum 24 and sample variance 12. The [arithmetic tests](ut/test_integral_variance.py)
  independently check every binary operation for these deviation samples
  against exact rational arithmetic. A separate sort probe repeats both
  groups under another key, producing two rows whose order can change.
* Floor, ceiling and truncation preserve both zeros, 1, 2 and 4. The
  fractional samples ±0.5 and ±1.5 distinguish all three functions.
  At −0.5, floor returns −1 while ceiling and truncation return −0.
* Math::Round at precision zero returns −1, +0, 1 and 2 for −1.5,
  −0.5, 0.5 and 1.5. For these fractions and the small integral sample,
  precision −2 recovers the number and precisions 1, 2 and 4 yield +0.
  The result for −0 is always +0 on this grid.
* A positive dividend divided by +0 yields positive infinity. Zero over
  zero and remainder by zero require NaN without selecting its bits.
  The square root of the zero-over-zero result must likewise be NaN.
  This is the finish step for a single non-NULL sample.
  The [runtime assumptions](contracts/EXTERNAL_ASSUMPTIONS.md) apply.
* With a Uint64 conversion and division, a short search first tries at most
  one row per table containing a Float or Double, with those fields set
  to +0 or 1 in their own width. On other single-table comparisons a
  confirmed abstract mismatch can also trigger a one-row search before
  trying pairs. A changed input to MIN or MAX can already be visible
  without any ties.
  This can expose a changed AVG argument before exploring addition orders.
  Only disjointness on the full problem can certify a witness.
* For one table with a Double field, the [search](rbo_verifier/witness_search.py)
  also tries two rows. The first uses 1 and the second can repeat it or
  use +0. The sample facts cover the sums and means of both pairs.
  The solver first tries setting the free schedule choices to zero.
  This still requires a satisfiable mismatch and all original guards.
  A failed guess settles nothing. Replay keeps only the decoded inputs
  and primitive facts. An [overlap test](ut/test_schedule_proofs.py)
  shows why it has to release the schedule choices.
* The general search tries positive sample values for Double and integer inputs.
  With division and square root it also tries two rows with
  matching integer fields except for a possible key. If the ordinary
  positive sample is unsatisfiable, it includes zero, then drops
  the hint if needed. The agreement check retains only the decoded
  database, parameters and table facts.
  When the problem needs only bit comparisons, the search can also try
  positive finite Double samples. This avoids starting with a pair
  of signed zeros whose possible extreme payloads overlap.
  Any other function value, schedule or route remains free. A shared
  outcome, disabled execution language or reachable exclusion prevents
  confirmation. Neither query can prove equivalence. The original proof
  formula contains none of the table facts.

For [buffered results](rbo_verifier/family_comparison.py), both sides must be
able to execute all slots. A possible failure on each side gives a
shared error even when different slots fail. For joint success, the
independent slots can agree exactly when each slot has an agreeing
pair of successful executions. The [schedule tests](ut/test_schedule_proofs.py)
exercise overlaps, empty languages, masked differences and guards.

Replay can bind nullable `JsonDocument` and `DyNumber` table columns
to SQL NULL. Only candidate search adds this restriction. Replay pins
the null flag and leaves the hidden payload free. A failed search under
this restriction cannot prove equivalence. Replay still excludes all
present opaque values, passive Double, lists, abstract
integral AVG carriers and requests for additional model probes. A certified buffered
slot can fail on both sides and mask a sibling difference. When the
[bundle comparison](rbo_verifier/bundle.py) skips a slot with a possible
text-size error, a mismatch stays inconclusive even if it is independent
of every function in the remaining slots.

### Cross-check a proof

Use the [explicit row command](README.md#cross-check-a-structural-proof-with-z3)
on the original pair. It retains the Initial observation, schema and
domain checks. The [pair builder](rbo_verifier/verify.py) bypasses
native context proofs, logical normalization, terminal sort removal,
singleton reduction and the specialized bag comparison. The solver
must check the original outcomes and all reachable exclusions. A
multi-bound run builds each requested problem separately. An explicit
check still shares the IR, scalar encoding, row evaluator and solver
protocol. Mutate the rewrite as a negative control and check that the
result can change.

### Composing a proof chain

The [chain checker](rbo_verifier/cli.py) uses transitivity. For a fixed
database and parameter assignment, each adjacent pair must have equal
outcomes under the original observation. The checker pins the plan bytes,
including the observation, and requires compatible parameter declarations,
the same bounds and the same restrictions throughout. A link that needs
matched choices limits the chain to equality of outcome sets. Every link
must prove its claim. A difference on one link can disappear on a later
link, so an endpoint witness needs a direct comparison. The
[chain tests](ut/test_cli_budget.py) vary the observation, domain and bytes.

### Where to add a structural proof

[LogicalComparison](rbo_verifier/logical_proofs.py) keeps the original
roots separate from the inputs below a pair of terminal sorts.
For a rule about the complete plans, return the actual observation through
`_root_proof`. For a rule about the inputs, use `_input_proof`. Only the
latter can lift bag equality through a common sort and the same slice.
Different upper bounds still allow an explicit rank comparison.
Different orders require an [explicit comparator check](#comparing-different-sort-keys)
or evaluation of both original sorts.

For a bag equality whose matcher expects a particular source shape,
use `_prove_directed_bags`. The usual algebra tries the supplied direction
first. If the fast paths fail, the same rules can match the expansion on
the other side. Each input keeps its original enclosing limits for checking
scalar demand. Both attempts use the original observation and row bound
and go through `_input_proof`. The verifier never swaps the inputs of
the row evaluator or the side labels on exclusions and witnesses.

An unconditional rule must establish its own error and domain conditions.
If the rule needs checks performed by the row evaluator, add it to
`in_domain_method`. That method can discharge the semantic mismatch only.
The [solver protocol](rbo_verifier/solver.py) must still rule out every
domain exclusion before reporting a bounded proof.

### Auditing predicate and lookup proofs

The [row bounds](rbo_verifier/row_cardinality.py) are local to one pass
over one plan. Start with `record_scan` for the table keys and caps.
Check which quantity the caller needs. `product_bound` counts all rows,
`joined_row_bound` counts rows that can share a given tuple, and
`group_bound` counts the distinct groups that can survive. For example,
a thousand rows with the same key can form one group with a thousand
contributors. The [small-bag tests](ut/test_row_cardinality.py) compute
these counts independently by enumerating tables of up to two rows over
NULL, 0 and 1, with and without duplicates.

The [join shape](rbo_verifier/join.py) distinguishes allocated candidate
slots from live outputs. A semi join keeps one occurrence if any partner
matches. An anti join keeps it if none match. Both omit the other side's
columns. An outer join keeps unmatched occurrences and supplies NULLs in
the other side's columns. Only a side that contributes a real row on
every output can preserve a partition key by itself.

For outer joins, count live outputs. A left occurrence in a LEFT JOIN produces its
matches or one padded row. For FULL JOIN with $x$ matched left and $y$
matched right occurrences out of $L$ and $R$, the total is at most
$xy + (L-x) + (R-y)$. With a match this is at most $LR$. Without one
there are $L+R$ outputs. EXCLUSION retains only unmatched rows.
The [matrix test](ut/test_row_cardinality.py) checks the slot count and
the maximum live output for every join kind through three occurrences per
side. The [independent bag tests](ut/test_join.py) check which rows survive.

Swapping the inputs of FULL JOIN or EXCLUSION preserves each match
and each unmatched occurrence if the predicate, input filters and
output bindings travel with them. The signature orders the two bags
by their interned identifiers and labels every padded field with its
side in that order. The [Decimal SUM tests](ut/test_logical_congruence.py)
also change the NULL equality policy while swapping inputs. That edit
can change a match and produces a counterexample.

The [predicate facts](rbo_verifier/predicate_facts.py) describe expressions
in a single signature. An equality becomes a constraint only within the
conjunction that requires it to be TRUE. An ordinary equality on like
integer keys establishes that both keys are present. On those rows,
`COALESCE(k, default)` returns `k`. A NULL-safe equality admits two NULLs
and cannot justify that substitution. After projecting a filter through a
group, every input in the group must give the same answer. A global group
can exist even on empty input, so it admits no such movement. At an outer
join only the preserved side retains its original values on a miss.

A static `IN` test with at least one item cannot be TRUE or FALSE
on a NULL lookup. Every comparison would be UNKNOWN. Both `IN` and
`NOT IN` therefore require the lookup to be present on a selected row.
The [presence check](ut/test_join_presence.py) only keeps requirements
common to every arm of a disjunction. This rule does not cover a list
parameter, which can be empty.

An integer comparison can use the original operand of a
[`widen_integral` conversion](rbo_verifier/expression_types.py).
Validation checks that the target covers every source value and preserves
nullability. The comparison uses mathematical integers. The signature
retains the cast for arithmetic and output, and the placement proof still
checks the actual routed keys. A narrowing or signedness conversion that
can lose a value cannot use this rule.

The same conjunction can substitute equal keys in a negated ordinary
equality. With `a = b` required, `a != 7` and `b != 7` are redundant
copies of one test. The proof retains the positive equalities that
establish presence and identity. A negated comparison supplies no
equality, and an equality inside one arm of an OR cannot justify the
substitution outside that arm.

Two local simplifications matter when moving a filter into a scan.
For integer operands, `NOT (a > b)` and `a <= b` both yield UNKNOWN
on a NULL operand. The same holds for the other three order comparisons.
The [complement rule](rbo_verifier/predicate_facts.py) checks the operand
types before reversing the comparison. Floating-point NaNs would invalidate
this step. A separate [scalar rule](rbo_verifier/logical_terms.py)
can replace `f(x) = f(x)` by TRUE for a required pure call returning
an integer, string or supported temporal type. Both argument trees must
pass evaluation checks and the typed calls and bindings must match.
The rule needs no knowledge of the digest algorithm. A nullable call
can return NULL on both sides, in which case equality yields UNKNOWN.

The [projection proof](rbo_verifier/projection_congruence.py) can replace
a logical global COUNT with `EmptySource`, which emits one zero-column
row. The count emits exactly one row even on empty input, so crossing it
with another bag preserves multiplicities. Every output must be unused
across all consumers. The input must pass the closed, total expression
checks so skipping it cannot hide a failure. The rule excludes grouped,
split and DISTINCT counts, subquery captures and abstract inputs.

For [correlated lookups](rbo_verifier/subquery_congruence.py), check that
every TRUE branch fixes every parameter to the same inner column. Retain
the substituted equality `k = k` to reject NULL keys. Grouping by the full
tuple then allows one lookup per distinct parameter tuple. For `IN`, keep
the separate record of whether the group contains a NULL member. A missing
group is empty and a lookup in an empty set is false even for a NULL needle.

For an [ordered scalar](rbo_verifier/lateral_expansion.py), choosing one
position per tuple can couple independent invocations. Either the returned
value is itself a sort column or the order covers a complete scan key
through row-preserving aliases, filters and parameter bindings. A nullable
unique key that allows repeated NULLs is insufficient. Two tied rows with
different payloads let repeated invocations disagree. Check the partition
columns, rank capacity and single-position predicate before reducing the
result with MIN. The [row tests](ut/test_lateral_expansion.py) bypass the
structural proof and ask Z3 to distinguish deliberately incorrect forms.

For [FULL JOIN reconstruction](rbo_verifier/full_join.py), start with the
inner bag of matching pairs. The optimizer can attach each pair back to
the original tables by ID. Both lookups must use complete, non-NULL unique
keys of the same unfiltered scans. A missing match on the left carries a
NULL lookup key, so strict equality cannot attach it to any right row.
Each unmatched right row then appears exactly once. Rebuild the FULL JOIN
with the pair filters in ON, revalidate every consumer without the extra
pair fields, and compare the two complete bags. The [negative tests](ut/test_full_join.py)
exercise partial keys, residual predicates and mismatched identities.

### Separating row behavior from a schema change

The [output contract check](rbo_verifier/output_contract.py) may add ordered
projections to the two logical roots after a schema failure. It permits
only an optional wrapper around a required value at the same name, position
and base type. It keeps the original observation and reruns the comparison
without native identity shortcuts. The CLI reports this result under
`after_optional_lift`. It can never make the original comparison pass.

### Why two different executions can still be equivalent

For a fixed database let each plan produce a set of possible observations.
One observation is an error, a result bag or an ordered sequence. An empty
bag is a valid result. An empty **set of observations** means the model
could not give the plan a legal execution and cannot establish equality.
The exact check requires nonempty sets and containment in both directions.
An unmatched result must be possible on one side and impossible on the other.

The original logical result decides whether order matters. When Initial
is itself the left input, [proof selection](rbo_verifier/logical_proofs.py)
resolves its order with the same [analysis](rbo_verifier/analysis.py) used
for an independent observation. This happens before removing terminal
operators or trying a bag proof. A matched ordered slice can compare bags
below its sort, but the proof still records the original observation.
An internal order used to evaluate a window cannot impose a result order.

An empty result has exactly one possible ordering. The [empty-result
proof](rbo_verifier/logical_empty.py) follows only inputs required by
every output row. Both inputs of an inner join qualify. An outer join
can introduce padding, so only an input required even on a miss qualifies.
Grouping with keys needs input, while a global aggregate can create a
row on empty input. A literal false filter or a zero cap prevents output.
With `--explain-proof`, the `total_empty_results` step identifies both
roots. A `total_plan` child for each side records its own reason for
emptiness. For example, `insufficient_rank_peers` shows the partition,
order columns, required ranks and maximum possible peer groups.
For a grouped self-join, `insufficient_group_inputs` gives each arm's
minimum row count, the grouping keys both arms must share and the
maximum number of input rows with those keys.

Several required filters can also demand more distinct integer values
of one stored column than its table has rows. Follow direct copies
through projections, grouping keys and joins. A padded NULL cannot
supply a non-NULL integer. For `DistinctAll` follow each declared output
alias back to its input, even if the output has another key's name.
For a one-sided join, follow only the emitted port. Both ports may use
the same name. Compare the number of different required
values for each `(table, column)` separately with that table's cap.
For example, TPC-DS Q31 needs three quarters in one date column.
It cannot produce a row with at most two dates. A third branch using
a different field or contributing only on an optional join port does
not justify this argument.

Two filters on a stored tag can also [force a lookup equality](rbo_verifier/paired_keys.py).
Suppose one requires tag `p` and the other requires tag `q` with `p ≠ q`.
They exhaust a table of at most two rows. A strict inner join comparing
`x` with `y + k` for a nonzero constant needs two distinct non-NULL
values from the same stored column. The translation uses the same
integer width, so even wrapping cannot map a value to itself. If the
other lookup already ties `y` to the row tagged `q`, then `x` must be
the value on the row tagged `p`. Every surviving pair already satisfies
that equality, with the same multiplicity. The comparison checks the
entire graph for a single key change, a private inner join feeding the
strict comparison and total computations. It pairs unchanged aggregate
visits below the lookups and only lifts through row-local operations
and a common terminal. [The third row test](ut/test_paired_keys.py)
shows why the cap matters.

An inner self-join can also require more [distinct ranks](rbo_verifier/rank_cardinality.py)
in a partition than there are ordering tuples. Follow aliases of a shared
logical `RANK` or `DENSE_RANK`, requiring the complete partition on both
links. If the central rank is `r`, an equality `r + a = s + b` requires the
rank `r + (a − b)`. Count distinct offsets, including zero, modulo `2^64`.
For example, a predecessor and a successor require three ranks. Two
order values may give ranks 1 and 3, so the distance alone proves nothing.

Each ordering tuple must be copied from one row on one unpadded scan
port. Two aliases of the same table can supply different rows. Require
a repeatable window input, including order independence of reductions.
The [tests](ut/test_rank_cardinality.py) cover ties, independent scan
ports, omitted partition keys, outer joins and `ROW_NUMBER`. A mixed
ORDER BY tuple, row numbering, or an optional neighbor cannot supply
this argument.

An equality on a UNION ALL column also excludes every arm if each arm
projects a different literal from the required one. Check each arm's
actual port and require identical integer, Boolean or string types.
One possible match leaves the proof open. The
[tests](ut/test_logical_selection.py) include a swapped port, a matching
tag, a padded output and an unproved assertion on a discarded row. Even
when both results must be empty on success, check totality on each
original plan at the full bound. The [operator check](rbo_verifier/effects.py)
can discharge a discarded Decimal SUM without fixing its visit order.
Overflow produces a Decimal value, and no output can expose that value.
This check rejects guarded calls, Unwrap and partial expressions. A full
result signature can separately establish totality. In particular LIMIT 0 does not
discharge a possible scalar cardinality error. The CLI separately warns
about execution risks of LIMIT 0 outside the captured logical model.

When only some inputs are excluded, [compare the retained arms](rbo_verifier/logical_union.py)
of an unordered UNION ALL. Its only reader must be the rejecting filter.
Require total computations throughout the plan. Above the union, admit
only maps, filters, joins and sorts. They preserve bag equality and can
choose the same order within each tie. Retain the actual filter and each
surviving input in port order, including repeated ports. For a single
survivor, copy its mapped fields. Revalidate every retained schema, keep
the consumers of shared reductions and compare the complete surviving
graphs with their original aggregate traits.

For example, if both plans can return either `a` or `b` on tied inputs,
comparing an execution that returns `a` to one that returns `b` finds a
difference. Both sets are still equal. This distinction governs the
solver paths in [outcomes.py](rbo_verifier/outcomes.py).

* With a single symbolic outcome per side and a deterministic plan on at
  least one side, both sets agree exactly when both are nonempty and every
  enabled pair agrees. The verifier can split those three checks.
* When both have choices, that test is sufficient. The ordinary model
  can also match choices as described below. The explicit binary64 row
  comparison retains its stronger all-schedules requirement throughout.

### Comparing different sort keys

For a Sort or TopSort, the [projection proof](rbo_verifier/projection_congruence.py)
can ignore direction and NULL placement for an expression that is
constant on all rows reaching that sort. Its comparison ties every pair.
Keep the expression, its comparator and its position, so that every
other key still participates in order. An integer column equal to an
integer literal in a mandatory filter conjunct has this property.
Trace only direct copies and join ports that always supply a stored
value. A padded port can introduce a distinct NULL. A logical global
aggregate also fixes all its fields per execution if it can emit at
most one row. This excludes a combine that can flush partial results.
These are local facts. A different consumer of the same expression need
not see the filter. The [tests](ut/test_projection_congruence.py) change
the join kind, alias, predicate and grouping, and replay a padded miss.

A correlated lookup can be ordered by a field the final projection
drops. For a sufficient proof, [carry the sort keys](rbo_verifier/terminal_order.py)
in fresh columns through the private copy and slice chain. Compare the
full bags of output tuples together with their keys, including duplicates.
Require the same key types, directions, NULL placement and interval.
The same tie permutations then yield the same visible results after
projection. The original plans still determine every read of a checked
scalar. The row evaluator never sees the extra fields, so a change to
one of them alone cannot establish a counterexample.

Suppose one result orders by `a` and the other by `a, b`. Matching bags
alone would miss a tie on `a` with different `b` values. If either order
permits two visible values in a sequence that the other forbids, the
sets of sorted results differ.

[The SMT comparison](rbo_verifier/terminal_order.py) uses the following
test for complete sequences with visible keys. Both inputs must produce
one unconditionally successful bag without execution choices. A skipped
row or potentially binding upper limit rules out the test.

1. Compare both bags with NULL-safe equality including multiplicities.
   A sequence recovers its entire bag, so different bags suffice.
2. Compare the two strict order predicates on every **ordered pair** of
   present rows in the smaller input. If the bags agree, each supports
   the same pairs of visible values. A strict comparison on only one
   side means the other can put those values in the opposite order.
   Testing both directions catches both the creation and removal of ties.
   Identical predicates give exactly the same allowed permutations.

The disjunction of the two differences is the mismatch. The ordinary
model exclusions still apply. The [reference test](ut/test_terminal_order.py)
enumerates the allowed sequences with NULL keys, duplicate rows and
missing slots. Use `--explicit-rows` to compare the original sort programs.

### Checking a proposed ordering

One common [existence check](rbo_verifier/outcomes.py) needs no solver.
For a free permutation of `n` input slots, the guard requires distinct
integer ranks, each between zero and `n - 1`. Giving slot `i` rank `i`
satisfies every rank clause. Try this assignment for each permutation
and zero for other choices, including flush epochs and merge positions.
For three or more choices, verify distinct symbols, every declared bound and
the entire enabled predicate. Each conjunct must reduce to true as an
integer comparison or distinctness check, possibly negated. This covers
multiple visits and nondecreasing flush epochs. Any failed guess, an
input-dependent guard or a requirement to match a particular result
goes through the general check. The original
ranks remain free in every comparison of two executions, so a different
visitation can still change a rounded aggregate or a selected row.

The [ordinal proof](rbo_verifier/ordinal_proof.py) suggests breaking sort
and window ties by input slot. A sort can use values computed in a
window. The [substitution](rbo_verifier/smt.py) composes those candidate
positions in dependency order, preserving shared terms and declining
cycles. Z3 must prove that substituting the resulting vector into the
original enabled predicate satisfies every guard and range for every
legal input. Assuming equations such as `rank = rank + 1` could make
the premises inconsistent and hide an empty language. Renaming two
schedules still uses simultaneous substitution.

One possible ordering only proves existence. The remaining check must
cover all choices, including ties that change a LIMIT result.

When the explicit binary64 check compares multiple alternatives, each
alternative may propose its own schedule. The verifier rules out an input
on which **all** proposed schedules are disabled, separately for each
side. Different inputs may use different alternatives. A missing guess
contributes nothing to this proof of existence. The remaining check
still compares **every** pair of enabled executions, including alternatives
without a guess and schedules other than the proposals.

For ordinary language equality the verifier can also match schedules.

* With a deterministic side, check that it can execute and that every
  enabled pair agrees.
* With two equal-length vectors of distinct, disjoint choice symbols
  and matching bounds, rename each right symbol to the corresponding
  left symbol. This is a bijection on assignments. Z3 must prove that
  enabledness agrees on **every** assignment and that enabled pairs give
  the same status and, on success, the same result. Both inclusions
  follow. The left candidate supplies an execution on both sides.

For two ordered outputs Z3 may prove equality slot by slot. Present
slots must coincide and have equal ordinals and null-safe equal values.
The check also requires distinct ordinals among present left slots.
Every present slot then has the same predecessors on both sides, so
removing gaps gives the same sequence. [Schedule tests](ut/test_schedule_proofs.py)
check this implication with arbitrary symbolic ordinals and compare
the fast and exact verdicts for all pairs of binary languages. They
also enumerate every tie ordering for three rows in Python and compare
the sets of possible LIMIT results at different offsets with the
verifier's verdicts.

If matching fails, a rewrite may have moved rows between slots while
leaving one possible result. The verifier can still check every pair
independently and prove a legal execution on each side. All checks of
one complete proof must return UNSAT. The original language comparison
remains available under the remaining deadline. Only an exact check can
supply a counterexample.

#### Encoding free priorities inside each tie

The [ranked sort](rbo_verifier/sorting.py) can use one integer priority
per candidate row. Let `n` be the number of candidate slots, `c` the
number of present rows with a strictly smaller sort key, `p` an
independently chosen priority in `[0,n)`, and `i` the slot number.
The row's ordering position is `(c * n + p) * n + i`. A later key has
a larger predecessor count because it counts the entire earlier class.
Peers share a count. Every permutation of a tie class can choose
priorities in that order. Equal priorities fall back to slot order.
The zero-priority vector always meets the new range constraints.
The source still needs to admit an execution.

Different slots have different residues modulo `n`. Equality of two
integer expressions with the same literal multiplier and different
residues can therefore simplify to false. The [arithmetic tests](ut/test_smt.py)
also cover negative offsets, equal residues and different multipliers.
Positions can contain gaps, so LIMIT and OFFSET still count present
predecessors. [Sort tests](ut/test_sort.py) compare the complete
sequence and page languages with direct permutation enumeration.

### Empty and single-row results

The [single-row comparison](rbo_verifier/small_result.py) checks three
facts before replacing a sequence comparison with an optional row.

1. The error flag, slot presence, NULL flags and payloads have no
   dependencies on execution choices. The family audit has already
   registered every choice on both sides.
2. Z3 rules out two or more present slots on each side for every input.
   The count includes duplicates and counts rows even on failure.
3. Assigning zero to every choice enables a legal execution on each side.
   After step 2 any clause containing `NOT (present_i AND present_j AND …)`
   as a disjunct for distinct slots is true, even with additional sort
   conditions in the conjunction. The check can skip those clauses. It
   substitutes zero into all remaining guards, including range constraints.

Every execution now has the same observation on its side. A present row
has no predecessor, wherever it sits. An exact mismatch is a difference
in error status, or on joint success a difference in presence, or with
both rows present a difference in their NULL-aware values. Only these
exact branches can yield a witness. Failure of any prerequisite sends
the comparison back to the full execution languages.

The [arithmetic check](rbo_verifier/arithmetic_proof.py) can first try the
disjunction of those branches with fresh functions for integer operators
and Decimal division. Each function has a separate operator and arity or
both Decimal operation types, including the divisor type. Both plans use
the same function for each signature. An exact model extends to this
formula by choosing the real operations as the functions. Thus UNSAT
rules out an exact mismatch. SAT or UNKNOWN requires the exact branches.
The [tests](ut/test_schedule_proofs.py) include a spurious mismatch when
commutativity is forgotten and genuine differences from changing scale
or the divisor type.

Two related checks can only prove equivalence. If either check fails,
the original comparison remains intact.

* For two unconditional, choice-free bags, the verifier can first rule
  out multiple rows and then compare status, presence and payload. The
  bound counts slots before selecting a payload, so even two identical
  rows prevent this reduction. The two comparisons with abstract and
  exact arithmetic share the same row bound obligation. SAT on either
  comparison cannot supply a witness. The original multiplicity query keeps
  its private tuple variables. No such variable occurs in the proof.
* For one always-successful outcome per side, the verifier can ask if
  any slot can be present on either side under **any** choices, even
  ignoring schedule guards and abstracting registered arithmetic calls.
  UNSAT means every execution returns the empty result. It must still
  prove that the zero assignment enables an execution on **both** sides.
  An empty set of executions does not establish an empty result.

The same argument applies when a join compares promoted integers.
The [encoder](rbo_verifier/evaluation.py) can try a separate copy of the
complete, quantifier-free mismatch with each integer-to-floating
conversion replaced by a shared function of its operand. Its signature
keeps both the source and destination types. This check can prove a
reordering without inverting the rounding circuit. It never assumes
injectivity. In particular two distinct integers can have the same
floating key. [Witness search](rbo_verifier/witness_search.py) tries
adjacent input values at `2^24` and `2^53`. Discovery and replay always
use the exact casts. The [function tests](ut/test_floating_casts.py) and
[join regression](offline/tests/test_history.py) cover both directions.

For multi-table comparisons the verifier can also forget integer
products, quotients and remainders in the complete mismatch. It keeps
addition, subtraction and comparisons, and uses distinct functions for
`*`, `div` and `mod`. Equal arguments therefore suffice to prove the same
derived value without expanding nonlinear arithmetic. This check also
requires UNSAT. The [arithmetic tests](ut/test_arithmetic_proof.py) cover
an arbitrary function that breaks commutativity and real changes in the
operator or divisor. Only the exact check can yield a witness.

### Boolean comparisons and ordering

The strict order on present Boolean values is `FALSE < TRUE`. Both
scalar comparisons and lexicographic sort keys use `!left && right`.
A missing operand makes an ordinary comparison unknown. For a sort or
window, each key uses its own NULL placement and direction. Equal
Boolean values are peers, as are two NULLs. A later key can break the
tie. Without one, the permitted orders include all peer permutations.

### Floating-point sort and window keys

The [order contract](rbo_verifier/model.py) checks each comparison
against the stored width. `binary32_total_v1` requires Float and
`binary64_total_v1` requires Double. Both need the explicit IEEE
semantics mode. A legacy integral AVG rank remains a separate Double
carrier with checked aggregate provenance. The snapshot checker, sort
evaluator and stage merge all use this contract.

The [shared order](rbo_verifier/ordering.py) places all NaNs after
non-NaNs in ascending order. The opposite direction reverses the value
order. NULL placement remains an independent key property. Signed zeros
are peers, as are all NaN payloads. A tie advances to the next key.
[Window evaluation](rbo_verifier/window_evaluation.py) uses the same
peer relation for partition membership, RANK, DENSE_RANK and frame
boundaries. It preserves the input payload of each occurrence. A
returned −0 can therefore still distinguish two results. RANGE with
nonzero distance requires a single integer or Double order key.

The [network test](ut/test_sort.py) varies all 24 tie orders over four
floating values and checks the actual output bits. The [window test](ut/test_window_rank.py)
also includes NULL, both infinities and the two smallest signed subnormals.

### Structural proofs and binary64

A structural proof can use a bijection of choices. The [pair builder](rbo_verifier/verify.py)
records when a proof method or a common terminal sort supplies this step.
For binary64 inputs, the [reported obligation](contracts/THEOREM.md#reading-a-binary64-verdict)
then promises outcome equality. Even when the residual formula is UNSAT,
the independent-schedule claim would require a separate check on the
original roots. The same restriction applies when composing proof chains.

In the explicit binary64 model each side can use a candidate ordering
to prove that its execution language is nonempty. The candidate only
replaces an existence check. The verifier then checks the original
predicate for every pair of independent choices. Even two identical
sorts can choose different payloads from tied rows. The
[binary64 schedule test](ut/test_schedule_proofs.py) checks that this
case remains inconclusive, and that an invalid candidate falls back to
the original comparison. When execution choices are present the solver
can first look for any pair of enabled schedules that disagree. Such a
pair leaves the binary64 proof inconclusive. Agreement still requires a
separate check that each plan can execute for every input.

The evaluator checks choice ranges and disjointness between sides before
comparison. For up to six binary choices, the verifier can check the joint
predicate on at most 64 assignments. It substitutes only the responding
choices. The witness and input values stay free. If [the SMT helper](rbo_verifier/smt.py)
encounters a nested binder or exceeds its size budget on any substitution,
the original predicate keeps its full quantifier. [The solver test](ut/test_smt.py)
checks that both forms agree even when choices constrain each other.

### Unique lookups across tasks

[The source scan](rbo_verifier/stages.py) splits each stored occurrence
between tasks without copying it. A complete stored key gives two facts.
It identifies at most one row within a task and equal keys cannot occur
on different tasks. A nullable key with NULLS DISTINCT cannot supply
these facts for NULL groups. [The key checks](rbo_verifier/keys.py) also
exclude Double and Decimal storage keys.

Grouping gives local uniqueness. A hash shuffle gives separation across
tasks. A gather can retain a common local key only if the key includes a
common partition key, or if there is just one task. Broadcast copies the
gathered result to each consumer and drops separation. A join can repeat
an input row on its own task, and a NULL extension can introduce the same
NULL tuple on several tasks. Only a side that contributes a real row to
every result can pass on its partition key.

For inner and one-sided outer joins, [the row evaluator](rbo_verifier/relation.py)
can use one slot per probe if the equalities cover the lookup input's
complete null-safe key after routing. The covering comparisons must have
identical types and exclude Double and Decimal. Additional predicates can
only remove matches. The evaluator still checks each candidate and keeps
the unmatched probe for an outer join. The [broadcast test](ut/test_physical_congruence.py)
compares both encodings and requires two matching NULL groups to survive
when the tasks can produce them separately. The [window test](native_adapter/tests/test_keyed_scalar.py)
keeps peer orders when a unique key includes a column outside the window
partition and order.

### Review a new shortcut

| Shortcut | Evidence required | Negative test to keep |
|---|---|---|
| Eliminate sort peers | [Key rules](rbo_verifier/keys.py) require a null-safe key. An alias must name the same complete value in every row. A lateral join also needs an unshadowed key in every possible body. | [Switch aliases between rows or shadow an inner key](ut/test_sort.py). |
| Count predecessors for a visible slice | [Terminal ordering](rbo_verifier/terminal_order.py) traces aliases and composes half-open intervals. Under a binding slice, every result column must be an order key. Then swapping ties preserves the observed rows. | [Vary duplicates, NULLs, holes, direction and offsets](ut/test_terminal_order.py). A hidden payload must keep the original tie choices. |
| Discard an inner sort | [Scalar rules](rbo_verifier/logical_scalar.py) require a complete integer sort on a private path to an order-insensitive consumer. Scalarization observes zero, one or too many rows. | [Insert a LIMIT or a TopSort](ut/test_subplans.py). |
| Remove a dependent join domain | [The lookup proof](rbo_verifier/dependent_domain.py) traces every probe field to the same input row that supplies the distinct keys. Each right-hand group or window must retain those keys. The full algebra must discharge guards even for extra keys. | [Drop DISTINCT, change the probe, mix groups or expose another consumer](ut/test_dependent_domain.py). |
| Carry lateral parameters through a join | [Lateral expansion](rbo_verifier/lateral_expansion.py) requires a left input occurrence for every output and a repeatable, total right input independent of the invocation. | [Introduce an unmatched right row or a failing count check](ut/test_lateral_expansion.py). |
| Reconstruct DISTINCT | [Split aggregates](#logical-aggregates-split-across-union-all) require exactly the group keys and argument in the deduplication. Retain groups with only NULL arguments. Other arms keep their own multiplicities. | [Add a grouping key, unwrap an optional result or exceed the Decimal accumulator bound](ut/test_logical_congruence.py). |
| Report a mandatory scalar error | A checked lookup must fail in every successful execution of the demanded probe. An unused failing group can remain timing-dependent. | [Remove the probe or change its filter](native_adapter/tests/test_scalar_demand.py). |
| Inline a scalar by key | [Compare both bags](rbo_verifier/keyed_scalar.py) of successful results and of counts before any consumer filter. An unconditional proof must cover every produced group. | [Remove the domain, skip a NULL key or count the nullable payload](native_adapter/tests/test_keyed_scalar.py). |
| Evaluate literal DyNumber equality | [Native contracts](native_adapter/contracts.py) admit only two direct casts of signed or unsigned decimal text with at most 38 digits and no exponent. | [Change sign or scale, exceed precision, or supply malformed text](native_adapter/tests/test_contracts.py). Outside the rule equality remains abstract. |

For a new optimization, compare the result with explicit evaluation on
small inputs, include a mutation that must change the answer, and check
the case just outside its admission rule. [Solver protocol tests](ut/test_solver.py)
also compare the optimized and canonical formulas with actual solver runs.
Passing these checks gives regression evidence. The semantic argument for
each new rule still needs review against the runtime.

## Native contracts

For native rule comparisons, [contracts.py](native_adapter/contracts.py)
defines permitted pure signatures. [udfs.py](native_adapter/udfs.py) checks
the application and its cached type. [storage.py](native_adapter/storage.py)
keeps storage JSON and scalar JSON separate. See the
[external assumptions](contracts/EXTERNAL_ASSUMPTIONS.md#native-pure-udf-contracts)
before relying on a conditional result. The adjacent-event importer checks
prefix histories and Initial bytes. Mutation checks exercise the implementation
and never grant a proof of the original optimizer event.

A native query such as `SELECT DISTINCT * WITHOUT a, b` can return a
bag of empty structs. [Lowering](native_adapter/lower.py) accepts zero
output columns only with a typed `KqpOpRoot`, an explicitly empty field list
and no label hints. It encodes each empty tuple as one `TRUE` in the
reserved field `unit[]`. Every real field has a `result[index]:` prefix.
This encoding preserves multiplicity, including the distinction between
one and two rows [tested with LIMIT 1](native_adapter/tests/test_adapter.py).

The logical evaluator admits direct DISTINCT on integer SUM, MIN and MAX.
For each group and argument column it selects only the first present,
non-NULL occurrence of each value. The mask belongs to that argument.
Ordinary reductions in the same group still see duplicates, and a group
with only NULL arguments survives. The signed or unsigned SUM uses the
same fixed-width addition as the ordinary reduction. This rule excludes
split or partially evaluated DISTINCT reductions. The typed validation
tests and `test_grouped_integer_distinct_reductions_ignore_nulls_and_only_their_own_duplicates`
cover this boundary.

When a gather selects a partial integer SUM, each selected payload may
already have wrapped. [The final SUM](rbo_verifier/aggregate.py) can use
the raw addend from either arm of a conditional. The difference is a
multiple of 2⁶⁴, which vanishes when the final total wraps. Conditions,
membership, NULL flags and DISTINCT tests still use the original values.
[The concrete checks](ut/test_verify.py) include a selector that tests a
wrapped value for zero, signed and unsigned overflow and a narrower modulus.

The native adapter retains a totality obligation for Unwrap on an
optional member. For `Unwrap(Concat(...))` it first computes the nullable
text on the same row, within the original Map's stage. The following
projection checks that value for NULL. The byte-size obligation for
Concat remains in force. A subplan call cannot move to this new operator.

The storage interpreter checks the column named
by the captured unary predicate. In `kqp_olap_compiler.cpp`, CompileExists
emits IS_NULL for `empty` and inverts the result for `exists`.

#### Comparing shuffle keys

The [route reader](native_adapter/routes.py) matches each execution
edge to its native connection. The match includes both stages, the
producer port, edge kind and the set of column dependencies. For a
shuffle it also checks the ordered key vector, hash function and
spilling flag. Dependencies alone cannot distinguish `(x, y)` from
`(y, x)`. Every occurrence must match before the reader expands any
lookup or storage operators.

On a Merge the native exporter records the order and effective NULL
placement. The [adapter](native_adapter/relational.py) selects the
comparator from the checked schema of the exact producer port.
An older capture may already name a comparator. Its name must agree.
The [stage interpreter](rbo_verifier/stages.py) separately checks that
the stream actually arrives in the required order, including direction,
NULL placement and comparison at the right width.

The [symbolic router](rbo_verifier/stages.py) shares a function of the
stored codes. The [join proof](rbo_verifier/physical_folding.py) needs
a stronger fact. Every matching pair must have equal codes in every
position of the routing vector. Both checks use the
[type rules](rbo_verifier/types.py). The router allows collisions.

For staged counterexamples, `witness_routing` records which choices
the [replay](rbo_verifier/replay.py) ruled out.

* `symbolic_tasks` means the SAT model used a possible assignment.
  The input alone need not reproduce that assignment on YDB.
* `routing_independent` means no permitted assignment can make the
  plans agree or reach a model exclusion on the same input.
* `dq_hash_v2_two_tasks` uses [ground equations](rbo_verifier/dq_hash.py)
  for calls to the shared two-output DQ HashV2 function. The replay
  first finds an in-domain SAT difference with these equations. It then
  pins the input, retains the equations and refutes agreement and every
  exclusion. Both checks are necessary. Inconsistent equations could
  make the second query vacuously UNSAT. The solver's original task
  choices never enter the second query. A failed trial cannot prove equality.
* `column_shard_two_tasks` uses the same two checks with
  [storage and exchange equations](rbo_verifier/column_shard.py).
  It assumes two active MODULO_N shards with distinct reader tasks.
  The solver can relabel the two tasks independently on each side.
  Both numbering choices for each function must lead to a mismatch.
  Replay uses one family of equations at a time.

HashV2 ground evaluation assumes little-endian 64-bit YDB with the bundled libc++.
For each numeric key in order, combine the running hash (initially zero)
with the unwrapped value hash or zero for NULL. Spread the result once
and take its low bit. Float and Double use their stored IEEE bits, with
one code for both zeros and an all-ones hash for NaN. Replay samples
at most 64 tuples per function and 256 total, with at most eight keys
per vector. Other calls, source placements, private shard mappings and
HashV1 remain free. The [native routing vectors](routing_ut/decimal_shuffle_ut.cpp)
and [replay tests](ut/test_dq_hash.py) include a split and a collision.
The [binary64 witness check](#checking-a-witness-with-abstract-functions)
still requires disjoint nonempty outcome sets on the chosen input.

DQ HashV2 uses the same partition function for equal mathematical integers
across supported widths on the 64-bit YDB runtime built with bundled libc++.
Both row and block paths hash the unwrapped DataType. Integer hashing converts
the value to `size_t` before the common hash combination and spreading steps.
ColumnShardHashV1 retains its separate key representation. The native reader
uses this rule both in the row evaluator and in partitioned join proofs.
Bool and temporal slots each use their own exact representation.

For Decimal, the row and block HashV2 implementations combine the two halves
of the stored coefficient. Precision is absent from both halves. At a fixed
scale, equal keys have identical codes, including null-equal NaN. Across
scales, numerical equality does not imply co-location. The row encoder
still routes identical codes such as zero or infinity together. The
physical join proof requires the same scale for corresponding shuffle
keys. See [the two-task check](FINDINGS.md#equal-decimal-values-can-reach-different-tasks-before-a-semi-join).

For HashV1, [row and block senders](../../../../../library/yql/dq/runtime/dq_output_consumer.cpp)
differ on present Optional values. The block sender
[combines a tag with the value hash](../../../../../../yql/essentials/public/udf/arrow/block_item_hasher.h).
The [query builder](../physical_conversion/kqp_rbo_physical_query_builder.cpp)
disables block propagation into a stage with multiple HashV1 inputs.
For a lone HashV1 input with an optional key the capture leaves this
choice open. The verifier keeps a deterministic route within that edge
and cannot use it to establish agreement with a different edge. This
also applies to a route inherited through a Map or a previous join.


## Symbolic query inputs

Scalar `Parameter(name, type)` leaves are captured with their exact source name,
scalar type, and optionality. Names must begin with `$` and have a nonempty
suffix; internal `%kqp...` transaction/materialization bindings require separate
producer lineage and are rejected. Only Bool, the reviewed fixed-width integers,
Date/Datetime/Timestamp/Timestamp64, String/Utf8, and Decimal are admitted. Descriptor text,
descriptor type annotation, and result annotation must agree; scalar safety
metadata is checked on the complete descriptor. This scalar path excludes
Double, nested optionals and structured, list or Pg values. The native
adapter handles [row list parameters](#row-list-parameters) separately.
This extension does not admit dynamic LIMIT/OFFSET or new read-range grammars.

A query input has one symbolic value and (when optional) one NULL flag shared by
both plans, every row, all stages, correlated invocations, and every buffered
result in a bundle. The input contract assumes that callers supply valid typed
bindings; absent/malformed binding protocol errors are outside this model. It is
part of the database valuation, never a quantified
execution choice. Exact storage domains are asserted for integers, dates and
Decimal, including Decimal infinities and NaN. String inputs participate in the
existing order/equality representative universe. No supplied example/default
value is substituted, and NULL flags are not constrained to be present.

Same-name type or nullability conflicts are rejected across all captured nodes
and snapshots, including names pruned from one side and conflicts between result
slots. A parameter removed on one side remains a free shared query input. Opaque
source audits retain parameters as explicit external arguments, preserving their
value dependence. Existing model-domain exclusions and totality obligations are
unchanged; the proof still must rule them out. Counterexample output includes a
`parameters` map; Decimal values use the existing scaled/special integer codes.

## What is trusted

| Review unit | Responsibility |
|---|---|
| [semantic_snapshot.cpp](semantic_snapshot.cpp), [semantic_snapshot.h](semantic_snapshot.h), private exporter helpers | Faithful boundary/catalog/scalar/operator/StageGraph export, exact admission, and fail-closed diagnostics. |
| [IR and entry points](rbo_verifier/ir.py), [reader](rbo_verifier/snapshot_reader.py) | Decode the versioned format and check the same catalog and plan contracts for typed callers. |
| [Plan schemas](rbo_verifier/plan_schema.py), [expressions](rbo_verifier/expression_types.py), [aggregate types](rbo_verifier/aggregate_types.py) | Resolve each input, type and NULL flag independently of the optimizer's conclusions. |
| [Bindings](rbo_verifier/subplan_validation.py), [dataflow](rbo_verifier/dataflow.py), [windows](rbo_verifier/window_admission.py), [stages](rbo_verifier/stage_validation.py) | Check scope, hidden state, consumer topology, routing and task counts before freezing [plan facts](rbo_verifier/analysis.py). |
| [types.py](rbo_verifier/types.py), [operations](rbo_verifier/operations.py), [effects](rbo_verifier/effects.py), [scalar.py](rbo_verifier/scalar.py), [decimal.py](rbo_verifier/decimal.py), [string_order.py](rbo_verifier/string_order.py) | Domains, NULLs, scalar semantics, evaluation and reuse permissions, closed opaque identities, and certified aggregate/value metadata. |
| [stable_pickle.py](rbo_verifier/stable_pickle.py) | Reviewed scalar serialization equality; linear left-inverse axioms preserve NULL and value identity under every bounded choice. Byte contents and cross-type identity remain abstract. |
| [floating.py](rbo_verifier/floating.py) | Explicit binary64 primitive identities, bit comparisons, and literal Welford state transitions; requires the sufficient-proof mode, not default language equality. |
| [join.py](rbo_verifier/join.py), [relation.py](rbo_verifier/relation.py), [rows.py](rbo_verifier/rows.py), [family_comparison.py](rbo_verifier/family_comparison.py) | Operator semantics, baseline and optimized encodings, family composition and validation of execution choices. |
| [observation.py](rbo_verifier/observation.py), [comparison_proofs.py](rbo_verifier/comparison_proofs.py) | Bag, sequence and error equality for fixed executions, then solver obligations for the full outcome matrix. |
| [aggregate.py](rbo_verifier/aggregate.py), [window.py](rbo_verifier/window.py) | Typed group reductions and task-local window values over admitted presences, values, and ordinals; grouping, routing, choices, and provenance stay with their callers. |
| [value_transport.py](rbo_verifier/value_transport.py), [stages.py](rbo_verifier/stages.py) | Explicit scalar/physical-state/proof-hint transport, task execution, routing, locality, and occurrence/certificate propagation. |
| [sort_strategy.py](rbo_verifier/sort_strategy.py) | Pure cost/certificate-based encoding selection; choosing an encoding still affects the trusted proof path. |
| [ordinal_proof.py](rbo_verifier/ordinal_proof.py), [outcomes.py](rbo_verifier/outcomes.py) | Candidate execution checks, slot alignment, choice correspondence and comparison of outcome languages. |
| [small_result.py](rbo_verifier/small_result.py) | Prerequisites and residual comparisons for empty and single-row results. |
| [Sort network](rbo_verifier/sort_network.py), [typed terms](rbo_verifier/smt.py), [SMT renderer](rbo_verifier/smt_render.py) | Exact network topology, term ownership, local bindings, structural sharing and SMT serialization. |
| [Admission](rbo_verifier/admission.py), [bounds](rbo_verifier/bounds.py), [methods](rbo_verifier/methods.py) | Check the observation and the input domain. Distinguish reductions, diagnostics and replay. |
| [Pair construction](rbo_verifier/verify.py), [bundles](rbo_verifier/bundle.py), [evaluation](rbo_verifier/evaluation.py) | Select reductions or explicit evaluation. Share inputs and collect mandatory exclusions for every result slot. |
| [Problem](rbo_verifier/problem.py), [solver](rbo_verifier/solver.py), [protocol](rbo_verifier/smt_process.py) | Associate evidence with a bounded claim. Interpret each answer under the original deadline and require full coverage before proving equality. |
| [Replay](rbo_verifier/replay.py), [input binding](rbo_verifier/input_binding.py), [witness](rbo_verifier/witness.py) | Decode concrete inputs, check realizability and replay abstract candidates without fixing the solver's choice of functions. |

The [renderer](rbo_verifier/smt_render.py) writes a shared subexpression
once and refers to it by a local `let` name. For example, two references
to `x + 1` may share a name inside one scope. If a quantifier binds `x`,
the same expression inside the quantifier must use its local `x`.
Each binder therefore starts a new scope. Small scopes can share terms
with identical structure. Above 16,384 nodes only references to the same
term object share a binding. Both strategies group the bindings by
dependency so no binding needs a sibling defined in parallel.

Large-script quantifier rendering may reuse an immutable body's independently
hygienic text and complete source-name set. Enclosing lets still reserve those
names, and cached roots stay alive to prevent object-identity reuse. The cache
is per Script, capped at 128 MiB including name storage and 4,096 entries, and
activates at 65,536 source DAG nodes. Small scripts skip the scope cache.
Declaration/assertion changes still invalidate the complete-body cache.

Private exporter helpers include [read ranges](read_range_predicate_impl.h),
[opaque-expression audit and identity](opaque_expression_audit_impl.h),
[window leaves](window_expression_export_impl.h), [window dataflow](window_projection_audit_impl.h),
and the separately audited [ordered-ROWS corridor](q51_window_projection_audit_impl.h). They remain part of the
same trusted exporter, not independent serialization APIs.
Logical `GroupingSets` is exported independently as a bag union of aggregates
and projections over the template's input. Repeated sets retain multiplicity;
omitted keys become NULL, and indicators distinguish those keys from NULL groups.
The ordinary aggregate auditor checks each trait and branch nullability. A direct
`Just(Member)` of an admitted required Data value is an exact present optional,
with matching source/result types and the normal scalar safety audit. Treating
this wrapper as opaque would permit spurious NULLs and changed grouping values.
Binary integral `Coalesce(Member, fallback)` lowers to an exact optional branch
only when all annotations agree on the same integer type, the fallback is
required, and the closed scalar audit accepts the complete expression.
Boolean `Coalesce(Member, false)` uses the same exact optional branch with
strict Bool/Optional<Bool> annotations. Static membership may peel only complete
required Utf8-to-String byte copies. Whole-partition Decimal SUM/AVG accepts
nullable Utf8 keys under the existing grouped-key, headroom and private-path
certificates. Date-plus-whole-day arithmetic may consume a reviewed direct
String/Utf8 member cast; the parser's NULL wrapper and existing opaque Date
operation identity remain explicit. Point read ranges may use catalog Int32 or
Int64 keys, with every boundary/descriptor checked against that same type and
only the existing Int32 literal point grammar admitted.
The C++ pushed OLAP Apply extension admits only
`Coalesce(SafeCast(column, Optional<Date>) comparison Date-literal, false)`,
including a typed `Just` around the literal. Its single String/Utf8 column,
binding, descriptors, annotations, comparison and false fallback are checked.
It shares the logical parser abstraction and preserves NULL behavior; an
abstract parser counterexample still requires concrete replay.
The separate [native archive reader](#tuple-comparisons-and-columnshard-filters)
also checks other pushed predicates offline.
The SafeCast membership spelling, pushed Date comparison and native Int32
fixture corrections pass the R4 native and focused SQL gates.
Required `SafeCast(Int32(0), Decimal(p,s))` may feed the reviewed Decimal `Just`
and zero-Coalesce forms when `p > s`, even if the complete Int32 domain would
lose precision. The full target descriptor/annotation audit and exact weak-cast
kernel remain in force; other weak-cast constants are not newly admitted.

Pushed LIKE bodies may compose audited leaves with unannotated And/Or nodes
of at least two operands and unary Not. Every leaf must still use the sole
bound String/Utf8 column and the exact reviewed Re2 configuration. This does
not admit arbitrary Apply bodies.
Scan `predicate_columns` map captured physical catalog columns to bindings
visible only while evaluating the pushed predicate. They never create output
IUs or downstream values. Source/output collisions and unknown catalog columns
reject; types and nullability come from the same captured catalog as the
ordinary scan columns. The new native/fresh-SQL gates for these two extensions
are pending.
Decimal AVG transport may normalize its internal optional `(sum, count)` tuple
only after certifying the entire single-consumer path, the exact widened sum and
Uint64 count types, and the sole live AVG producer among UnionAll padding leaves.
This normalization does not admit tuples as general scalar values.

Decimal AVG checks the Uint64 count bound separately from the sum.
For a group of at most $n$ inputs with finite scaled magnitude at most
$M$, every proper subtree fits if $(n-1)M < 10^{35}$. The root can
still saturate. Without special inputs the two exact subtotals give
the same final sum in every tree. With a special input, the entire
finite subset fits and the usual infinity and NaN rules apply. See
[Decimal addition](../../../../../../yql/essentials/public/decimal/yql_decimal.h)
and the [shared check](rbo_verifier/aggregate_stability.py) for groups
and partitions. A single sign per group also suffices for the logical
group proof. Neither argument permits count wrap.

When only the last addition can overflow, [explicit AVG](rbo_verifier/aggregate.py)
uses the SUM encoder to materialize the possibly saturated sum before
division. An intermediate task exports that sum and its actual count.
The finite bound on the resulting lane applies only when its value is
finite. The next reduction checks its own inputs, including any infinities
from partial sums. It cannot flatten a saturated state back into the
original members.

When all finite subtotals fit, including the root, a small group can
use a faster encoding. For two or three slots, if each count term is exactly the same
slot's membership guard selecting one or zero, the verifier branches on
membership first. At each of the four or eight leaves, the selected values
determine both the sum and the count. Two different lookups selecting the
same values in the same slots can then share the entire rounded expression.
The empty leaf still computes 0/0 under the NULL flag. Dividing a singleton
sum by one preserves every finite value, both infinities and NaN. An
intermediate aggregate still exports its original guarded sum and count.

When a final AVG has only one possible partial after removing statically
absent inputs, its guard selects the entire computation. If selected,
folding the partial into an empty accumulator leaves both lanes unchanged.
This holds for finite sums, NaN and either infinity. Otherwise the lanes
are zero and zero. The result uses the original nullability and the NaN
payload of 0/0. Headroom and count checks still apply.

The [finalizer](rbo_verifier/aggregate.py) always uses the physical sum
and count. It ignores the intermediate scalar payload. To share the
small-group calculation, the intermediate state may also retain its two
or three inputs. The finalizer reconstructs both lanes from those inputs
and checks term equality against the actual lanes before using them.
Sorting or compaction can discard this hint. If either check fails,
division uses the actual sum and count. Both paths narrow to the final
output type. The [differential tests](ut/test_encoding_strategies.py)
compare this with the guarded fold and deliberately corrupt each lane.

For a count-based calculation the verifier enumerates constant divisors
from zero through the independently derived count bound if it is at most
eight. A partial count can represent many inputs. Larger bounds use
general division.
For a positive constant divisor $d$, SMT floors $(n + \lfloor d/2\rfloor)/d$
for either sign of $n$. This rounds to nearest with ties upward. When $d$
is even, subtracting one exactly when $n \bmod (2d) = d/2$ selects the
even lower neighbor on those ties. Odd divisors have no ties. The general
signed algorithm retains the runtime's asymmetric negative-divisor behavior.

[Symbolic tests](ut/test_encoding_strategies.py) compare the membership
and count encodings, exercise weighted partials, and check signed rounding
against general division for every numerator at divisors 1 through 8 and
all 35 positive powers of ten used in Decimal scaling. The
[concrete tests](ut/test_decimal.py) also compare 3,268 signed and
special-value combinations to an independent runtime transcription.

Checked-concat results may cross pure column projections inside the final stage.
An appended copy can retain the original identity column; every retained alias
remains audited on later consumers. At most one fresh copy per projection is
allowed. Computation, stage changes, selectors, dropped results and duplicate
new copies reject.
Both checked values and failure conditions remain observable. Up to two direct
COUNT DISTINCT traits share a membership mask when they use the same argument.
The pair budget accounts for each distinct argument.

Ordinary COUNT adds one per non-NULL input in a Uint64 accumulator.
MiniKQL's scalar count update and block aggregate both use unsigned addition,
including the merge of partial counts. Matching contributor bags therefore
give the same count modulo 2**64 even for many-to-many joins. AVG has its own
count lane and retains its separate headroom and rounding checks.

The [aggregate checks](rbo_verifier/aggregate_stability.py) share named
input facts between logical comparison and the shared subtree proof.
The row limit comes from the caller. A bound on one group may be much
smaller than the bound on its entire input. These arithmetic checks allow
independent visit orders. The [single-scan proof](#matching-one-scan)
checks visit order separately on both plans together.

### Logical bag signatures

The [logical algebra](rbo_verifier/logical_algebra.py) describes a result
by six [signature fields](rbo_verifier/logical_terms.py). The input factors
account for multiplicity, the predicates restrict which combinations
survive, and the output terms describe the returned tuple. The comparison
must also preserve scalar failures, required order and the final slice.
Comparing only the output expressions would miss extra occurrences and
errors on rows that never reach the result.

The logical congruence proof gives each scan occurrence an independent row
variable. For reordered self-joins, [scan matching](rbo_verifier/scan_matching.py)
can use the occurrences' contributions to result columns and predicates
to propose a per-table permutation. A scan that supplies only COUNT(*)
can lose its last column. If surviving aliases identify every other pair,
one pairing remains. The proof compares the full signatures again under
that bijection, including filters on the scan without columns. If the optimizer
inlines a shared subtree, surviving aliases in its first copy can suggest
labels for subsequent copies. The verifier composes ordered column renames
once and reuses their field mapping. Each visit still binds an independent row.

Conditional proofs collect the initial plan's group and reduction assumptions
again for each proposed pairing. The permuted comparison uses only facts
recorded in its own symbol table. Changing a grouping key or a predicate
can invalidate the comparison even if the output column labels still match.
[The variance tests](ut/test_integral_variance.py) cover both mutations.

An unused membership marker can leave one plan with more visits to a
table. Scan matching permutes the union of occurrence names on both sides.
An extra visit can disappear from the result signature only through a
separate proof. For example, a left join on all the keys of a DISTINCT
lookup contributes exactly one row per probe. Without DISTINCT, duplicate
matches could multiply the output and the same proof fails.

### Replaying shared subtrees

The [shared subtree proof](rbo_verifier/shared_subtrees.py) follows
each copy in the expanded graph to its actual consumers. Every copy must
produce the same bag. For each original operator, at most one copy can
have consumers that observe its row order. Given a shared execution,
replay it at every copy. In the reverse direction, keep the exact order
of the one sensitive copy. Every other consumer accepts that bag in any
order. Following the consumers through intermediate operators propagates
the same requirement to their inputs.

For example, one copy can supply a rounded AVG while a second supplies
the rows joined to that average and sorted afresh. The proof preserves
the AVG visitation order. It declines two copies that each feed an
order-sensitive reduction. A logical RANK counts strictly preceding
occurrences and is independent of the order among peers. A ROW_NUMBER
in the same window can distinguish them.

When a reduction comparison stays open, `logical_shared_input_replay`
can prove [one direction](native_adapter/README.md#comparing-possible-rounded-results).
First align the two graphs by consumer port. Build an expanded version
of the smaller graph by copying operators at exactly the aligned uses.
Every copied input must itself be copied down to complete scans.
The copied region admits total projections, filters, inner joins,
left joins, cross joins and unordered UNION ALL. A complete logical
group must pass the [order independence check](rbo_verifier/group_stability.py)
at the requested bound.
The proof excludes DISTINCT, unwraps, windows, sorts and limits in
that region.

Fix an execution of the shared plan. Replay each scan at every copy
in the same order. Choose the same group enumeration at every copy.
By induction on the copied operators, each copy delivers the original
live rows to its consumer in the original order.
The rest of the execution can keep all its choices. Finally, projection
congruence must match the reconstructed graph against the actual expanded
plan, retaining the aggregate traits. An ordered observation requires a
sequence proof. This direction uses no rounding assumption. It cannot
show that several independently selected orders admit a single shared
execution. The report names the source and destination even when the
shared plan is the second argument. The equivalence check still requires
the independent reverse argument above.

Two DISTINCTs can still preserve a shared visit order. Consider
Aggregation 10 and 62 at event 8. Give both AVG arguments the same
three values, 1, 5 and 2⁵³, in one group. Suppose each DISTINCT emits
groups on first visit and each AVG uses one sequential fold. With one
shared scan the two means must agree. With two separate scans one
can visit 1, 5, 2⁵³ and the other 1, 2⁵³, 5. Rounding each addition to
binary64 gives means 3002399751580332.5 and 3002399751580332.0.
The captures leave the available orders open. The
[regression test](ut/test_logical_congruence.py) checks that the proof
declines this split in both directions, with and without a grouping key.

For a [split aggregate](#logical-aggregates-split-across-union-all),
inspect the input port on each path to the unordered union.
[The port check](rbo_verifier/split_aggregate_inputs.py) follows direct
projections, optional lifts and NULL padding. The union feeds a single
final group. Partial keys must map to the final keys in order, and
every output must have exactly one contributing arm. The intermediate
aggregate and its projection are private to that arm.

Consider a count arm and an AVG arm reading the same scan. To reproduce
an execution of the expanded plan with one scan, keep the AVG arm's
scan order, visits, partial states and merge order. The count arm
still gets the same bag. Its partial counts may change, but adding them
in Uint64 gives the same total. Each of its rows supplies NULL to the
AVG input, so it leaves the AVG state unchanged, regardless of where
those rows appear. The same argument applies to fixed-width integer
sums and exact extrema. The verifier checks each contributing trait
with no assumed bound on group size. The order in which the final
groups appear may still change, so the proof continues through their
consumers. A fresh sort accepts every legal tie order. Taking the first
group without sorting can expose that change.

In the other direction, both copies can replay the shared scan.
This proves equality of possible results. A rewrite that introduces
partial aggregation changes the AVG schedule itself and needs the
separate [split proof](#logical-aggregates-split-across-union-all).
The [regression tests](ut/test_logical_congruence.py) cover both
directions, a changed filter, incorrect padding, changing the keys,
two rounded branches and sorted and unsorted prefixes.

A scalar count check outside the copied
nodes returns its direct input whenever it succeeds. To bound successful
reductions, the verifier can use that value on every input, including
inputs on which the check could fail. This calculation proves only
arithmetic headroom and order independence. The expansion keeps the
original checks, and projection congruence must independently match
their inputs, evaluation sites and uses on the other plan.

Ordinary equalities
between integers or strings of the same type can share a spanning tree since
every participating value must be present for the conjunction to be TRUE.
Its unordered UNION ALL signature keeps every arm and follows each
output column through its corresponding input port. An EXISTS predicate can
represent a semi-join. Nullable IN uses that rule only in a direct positive
filter conjunct, where FALSE and UNKNOWN each discard the outer row. A scalar
subplan can enter a product only if it is uncorrelated and produces exactly one
row. A Project can use that row after the verifier has checked its calculation
for every input. COUNT is present on empty input, so comparing it with an
integer literal produces a present Boolean even through a scalar binding.
When a filter fixes every integer grouping key to a literal, at most one
group survives. For a scalar integer or Decimal result, a keyless MIN then
returns the sole value or NULL on empty input. A physical cardinality guard
can be discharged when the verifier bounds its actual Uint64 count by one.
For a single scalar of a modeled MIN type returned directly over EmptySource, both endpoints
must evaluate the scalar even when its inner relation is empty. The verifier
compares the two inner bags and checks that the physical keyless aggregate
counts a required field, retains the minimum of the returned field and cannot
overflow Uint64. Zero rows return NULL, one row returns its value (including
NULL), and multiple rows fail the returned Ensure. Only column copies, ordering
of a singleton, positive limits without offset, and a cross join with one
EmptySource row can intervene. An outer scan can be empty and does not qualify.
Bool MIN and MAX reduce the present non-NULL inputs with FALSE ordered before
TRUE. In explicit binary64 mode, a stored Double is a nullable or required
unsigned 64-bit payload. Storage uniqueness on Double keys is excluded. The
bag proof can copy these payloads through projections and aggregate other
fields. Grouping stored Doubles and returning them through a scalar subplan
still require separate admission.
For a scalar filtered by outer-to-inner equality, the verifier can group the
inner input by the correlation keys. It checks every component, including
the common equality in each branch of a disjunction. Ordinary equality
excludes inner NULL keys. The distinct eligible outer keys supply missing
groups, with zero for COUNT and NULL for SUM, AVG, MIN and MAX. Scalar
projections run after restoring the empty-group result. Attaching one
summary per key preserves duplicate outer rows. The verifier validates the
constructed plan and compares its full signature with the captured endpoint.
For IN with non-NULL integer or string keys, the verifier can restrict the
inner input to keys from the eligible outer join. Each eligible outer row
contributes its key to that domain, preserving both membership and its negation.
The signature keeps outer-join matches separate from filters on the result.
For a right join it swaps the input bags and their output column roles
together so the preserved side always comes first. In a left join used
to mark existence, repeated aliases of a distinct key may repeat the same
equality. Comparing that key to a different probe field adds a restriction
and blocks this reduction.
Comparisons on available fields can follow the preserved side through a left or
right outer join. A comparison on integer or string grouping keys can follow
the entire group. Keyless aggregates keep their empty-input result.

A total, row-local filter above an unordered UNION ALL can be evaluated
on each input occurrence. The [signature builder](rbo_verifier/logical_algebra.py)
binds its columns through that arm's validated port, retaining every
occurrence and every original predicate. For a grouping with keys, a
clause on just the key values and literals either retains the whole group
or rejects it. A disjunction can move only if each alternative is a single
movable test. UNKNOWN still fails the filter. Aggregate safety is checked
on the original input before moving any clause.

For example, the filter `year = 2001` on the union of yearly totals
implies `year IN (2001, 2002)` on every contributing group. This holds
when `year` is a group key. A comparison involving an ungrouped amount
can change the total. The [tests](ut/test_logical_selection.py) exercise
both cases, including NULL, a switched port and an unfiltered use of
the same union. The proof compares complete signatures after moving
the filters. It needs no assumption about the observed data.

#### Repeated HAVING tests on the same keys

A grouping emits at most one row per complete key, including a key
with NULL fields. For an existing group row, its HAVING predicate is
TRUE precisely when its key occurs in the filtered grouping. The
[signature builder](rbo_verifier/logical_algebra.py) checks this producer
again in isolation, using fresh scan occurrences. The producer receives
the original bound and no facts about consumers. Each reduction must
be stable independently. The set identity contains the full filtered
input bag and ordered key expressions. The producer and its original
multiplicity stay in the surrounding result.

[SelectedGroups](rbo_verifier/selected_groups.py) records membership in
that set. In a conjunction, positive equalities of matching exact types
can identify arguments of two such tests. Those equalities stay present.
The tests coincide only when both the selected sets and all argument
positions agree. A further grouping can carry a test to its output only
when the remaining input equalities determine every argument from the
grouping columns. No argument can be lost when binding the output keys.
This keeps or rejects a complete group. No filter moves through an outer
join to its padded side.

The rule excludes subplans, floating schedules, independent window
choices and conditional producer bounds. The
[row tests](ut/test_logical_selection.py) distinguish a changed source,
measure or threshold, a missing or swapped key, a coarser grouping and
an outer join. With two independent ROW_NUMBER calls over ties, applying
the filter twice can leave no common key. Applying it once always keeps
a match on the checked input.

If ordinary comparison fails, the bag proof can check an outer join's
matched rows alone for a specific consumer. The [padding check](rbo_verifier/join_padding.py)
follows column requirements of strict comparisons and presence tests.
A disjunction retains only requirements common to every arm.
Both TRUE and FALSE on a strict comparison require present operands.
This lets a negated equality reject padding. Negating a NULL-safe
equality does not have that implication.
Each inner join or semijoin key that rejects NULL requires both of its
columns, even when it matches two Decimal NaNs. A semijoin keeps a probe
only when some pair succeeds. An antijoin can discard impossible matches
from the lookup input only. Its probe may survive precisely because a
key is NULL. A NULL-safe key supplies no such fact.
A left join needs a required column from the right, a right
join from the left and a full join from both. Intervening inner and cross
joins pass the columns through. A requirement can also pass down the
preserved port of a left or right join. Removing an opposite-side row
could create new padding. Stop when reducing a join to its matches and
never use that join's own keys to reject its padding.

In total predicates and projections, follow column copies, arithmetic
and casts to Float and Double. Each requires all operands to be
present to return a non-NULL value. The implication goes one way.
Integer division by zero can return NULL with both operands present.
The same totality check applies to a filter that supplies the fact
and to intervening filters. Decimal operations may return special
values. An error on a discarded row would block this reduction.
For IF, intersect the requirements of every branch that could supply a
non-NULL value. A literal NULL arm cannot supply one. A prior filter on
the exact same expression can also force the true branch, including
when the condition supplies a default on NULL. Trace these prior tests
only through filters and original, visible join payloads. A missing
right row of a left join need not satisfy any filter on the right.
Stop at other operations that can supply a default. An unordered
UNION ALL maps requirements to each input by position. Through an
ordinary keyed count, exact extremum or integer or Decimal sum, pass only requirements
on the keys. Each rejected NULL key discards its *whole group*. No
surviving group loses a single contribution. Through DISTINCT, trace
the actual aliases. The [grouped tests](ut/test_join_presence.py)
exercise exchanged names, a swapped input, a checked projection,
a global aggregate and a second reader that needs the padding.

An [independent check for shared groups](rbo_verifier/group_padding.py)
handles logical integer averages and sample deviations over one private
left or right join. For every unmatched row the grouping fields from
the padded side are NULL. Every reader must discard the entire group
on one of those fields. Follow only total row projections and filters.
Stop before any limit, window, join, potential failure or visible output.
The [negative example](ut/test_deviation_samples.py) leaves just one
reader unfiltered and returns the extra group.

The original join input to the group must fit a Uint64 count even with
the unmatched rows. The reductions are total there. Removing the rejected
groups preserves the visit of each retained group. Conversely any such
visit can be extended by inserting the discarded occurrences. Replace
only that join by an inner join, revalidate the types of its grouping
fields and arguments, and compare the entire operator graphs again.
This keeps every shared schedule and does not assume stable floating
arithmetic under arbitrary reordering.

There is a second way to preserve the visits. A private path of inner
joins, products and filters can reject every padded row **before** the
group. Trace the strict fields from each filter and inner predicate back to its input
port. A NULL on any required field is sufficient. Stop at a shared
operator or any other kind of reader. Require closed, total inputs
throughout the join tree, including siblings that might otherwise
remain unread. At a logical integer sample deviation, the group can
visit any permutation of the resulting bag. It has exactly the same
occurrences in both plans, so pair the complete visit and all
companions. Check the types of every key and argument at the group
input, then recheck the full graph. The [NULL-safe control](ut/test_deviation_samples.py)
returns an extra group on a single padded row.

Without that arbitrary visit, compare [join traversals](rbo_verifier/join_traversal.py)
in both validated plans. A lookup can interleave misses among the
matches. Once all misses have been rejected a left join with interleaved
misses retains left-first order. A right join with interleaved misses
retains right-first order under compaction. Check the surviving order at
that join and all other joins, including those using a propagated unique
key. Two unique ports can make an inner join choose a different probe
side. In that case this argument stops.

The consumer and intervening predicates must be total and free of
subquery bindings. A scalar binding could raise an error even on a
discarded row. Each surviving combination uses the original predicates
and multiplicity. Any other use of the same outer join keeps its original
semantics. The [tests](ut/test_logical_congruence.py) compare the complete
results with the row evaluator in both orientations, including a shared
consumer and a NULL-safe counterexample.
Moving a filter one level through nested joins can put it over a
different join on the other side. The verifier tries the reduction
on both sides together and on each side alone. It never needs to
enumerate subsets of the candidate joins.

For a keyless aggregation split over UNION ALL, the verifier checks which
branch supplies each COUNT, SUM or Decimal AVG and that every other branch
supplies typed NULL. The AVG carrier retains its sum and count through the
union. The verifier compares each complete branch, including its routing, to
the corresponding initial aggregate on the same database. All branches must
reach one final task. The final count restores zero on empty input. A serial
cross join of these one-row results preserves their product when each
disjoint subtree supplies the correct result columns at every ordinal.
For terminal sorting and limits it compares the key expressions, directions,
NULL ordering, offsets and limits along with the observed values.
An audited passive Double projection preserves its value and nullness when
its fingerprint and all three ordered Optional<Int64> arguments agree.

For a buffered result bundle, the solver can discharge the whole tuple when
every result slot has a physical endpoint certificate for the requested bound.
The verifier first validates the shared catalog, parameter declarations and
scalar mode. Each slot proof holds for fixed shared inputs and routing.
The bundle permits independent local choices at each slot, so the component
proofs preserve the joint outcomes. For a partially certified bundle, a
certified slot can cancel from the joint comparison if its final plan always
produces a successful outcome. For fixed shared inputs its nonempty set of
successful values is equal on both sides. A slot that can produce an error
stays in the joint comparison because its error can mask differences in
other results. All slots contribute their catalog and parameter declarations.
Merge interleavings are local to the result slot even when different roots
reuse the same physical edge IDs.

A per-task Top followed by Merge may project the sort columns under new
names. The proof traces the complete Merge order through ordered aliases to
the local Sort. Additional projected expressions may use total integer
arithmetic. The global Take must cover the same local prefix. A preceding
global Take can then be removed when its prefix covers the following OFFSET
and LIMIT. Unordered per-shard read caps use the effective storage width.

The bounded evaluator factors the successful tuple into independent result
slots for each fixed input. A complete execution requires an enabled outcome
in every slot. A successful tuple exists when every slot can succeed. An
error exists when all slots are enabled and at least one can fail. The
comparator checks these conditions on both sides and compares each successful
slot language only when both sides can produce a tuple. Binary64 mode also
compares error against success across all enabled schedule pairs. The
shared-choice audit rejects dependent result roots before this factorization.

### Using a common failure across buffered results

Suppose one result returns a scalar over all of table A. If A has two
rows, the scalar must fail. After proving this slot equivalent at the
requested bound, the [bundle checker](rbo_verifier/bundle.py) can check
the other slots with at most one row in A. Every larger input already
forces an error on both sides. A filter, a limit or a consumer that could
skip the scalar invalidates this argument. It also depends on observing
the complete buffered response. The [example](ut/test_physical_congruence.py)
uses a second slot that computes an average.

### Searching for a scalar failure

The scalar-cardinality diagnostic for a buffered capture asks for simultaneous
Initial success and a reachable Final guard on the same input. It excludes
other modeled domain failures. The [diagnostic](native_adapter/scalar_diagnostic.py)
can return `NO_CANDIDATE` without SMT when every guarded slot has a
cardinality bound that rules out failure or a matching mandatory Initial
error. This leaves differences in the successful rows unchecked.

For a logical pair, `find-scalar-input` compares two hypotheses on the same
symbolic database. For each side, let E be the original error predicate,
Fᵢ the failure predicate for a recognized global scalar check and Dᵢ the
presence of input at any filter or inner join testing its value or a
direct result returning it. The producer hypothesis uses E ∨ ⋁ᵢ Fᵢ.
The consumer hypothesis uses
E ∨ ⋁ᵢ (Fᵢ ∧ Dᵢ). The solver looks for a change in agreement between
the two sides. Membership gates and consumer input presence are evaluation
hypotheses. The diagnostic requires deterministic outcomes and isolated
scalar exclusions. Its results cannot discharge an exclusion or establish
which checks the engine evaluates.

For a filter that uses a computed integer operand, the diagnostic may
follow one total projection into its only consumer. The filter must read
every such operand. The evaluated plan still includes the computation.
For several returned scalars, trace each checked count to its own join.
Only a joined row carrying a count above one can witness a consumed
failure. A group on a different key or NULL padding cannot. Later scalar
attachments must preserve every probe exactly once. The conditional
[comparison](native_adapter/scalar_timing.py) uses the same
[decomposition](rbo_verifier/returned_scalars.py) as the ordinary proof.
It checks each lookup under the stated demand assumption and requires
the other returned fields to determine all scalar invocations. Swapping
two returned values or attaching a count on the wrong key invalidates the
proof even when the number of returned rows is unchanged.

For a global scalar, the [timing proof](native_adapter/scalar_timing.py)
compares the two sets of lookup bags. Repeating the same check cannot
change the disjunction of errors. Under producer timing, an original
scalar call still requires a row at its consumer. To match it against an
eager check, show that a failing lookup forces such a row. A full scan
of the same table suffices, even if a DISTINCT removed duplicates inside
the lookup. A keyless aggregate also supplies one row over empty input.
An independent table or a filter that can reject all contributing rows
blocks this argument. Under consumer timing, a comparison moved into an
inner join key tests demand on the candidate product before matching.
Either the probes have equal bags or each probe must reach every failure.
Independent placement needs the latter implication on every checked side.
The successful rows and Uint64 count headroom are separate obligations.

For a grouped scalar, the [per-key argument](rbo_verifier/keyed_scalar.py)
may compare producer counts after matching them to a covering input.
Duplicating a count or adding NULL padding preserves the existence of
a count above one if every failing group is represented at least once. For a
producer check, the covering input can be the probes before a filter
moved by the optimizer. The successful lookup values always use the real
filter. For independent placement, first require coverage by the actual
consumer. A contributing row proves coverage on a self-read only if its
key fields match on every link, including the NULL policy.

The [coverage check](rbo_verifier/scalar_coverage.py) can follow a distinct
parameter tuple through a separate scan of the same table. An inner join
may discard some tuples. Every surviving tuple must still have a matching
probe. Follow the actual source for each copied grouping key. DISTINCT
aliases can exchange names or repeat a source. The [anti join test](ut/test_join_presence.py)
checks for produced keys with no probe in both cases. This local inclusion
check does not expand the set of groups admitted by the scalar proof.
On a filtered self-read, a second argument uses the two contributors
required by a failing count. Above a single scan, filters, projections
and key-only grouping cannot increase the row count. The contributors
therefore need different source rows. When a comparison on a required
unique integer key can remove at most one such row, one must survive.
For example, `0 < id AND id < 3` permits 1 and 2. A probe requiring
`id > 1` can miss only 1. Removing uniqueness, changing the test to
`id > 2`, or admitting duplicate NULLs invalidates the argument.
[Negative controls](native_adapter/tests/test_scalar_coverage.py) compare
the proof against complete row-level error and value checks.

Both hypotheses evaluate the result expressions on the complete input
to a blocking terminal sort, including rows later skipped by the page.
This extra premise matters for a returned scalar. The ordinary proof
still permits its value to go unread. For a common ORDER BY, offset and
end position, equality of the complete bags with all sort keys implies
equality after paging and projection. An unequal bag may differ only in
a private key or a discarded row. In that case the diagnostic can report
an error difference, never a successful-row witness from that bag.

A positive streaming Take must have strict headroom before the search
can inspect its whole input. A nonzero Skip also requires an empty input
so that removing it preserves the rows. If these conditions fail, the
automatic example search can try an input containing only the tables
used by checked lookups. It checks every limit again on that domain.
The reduced caps accompany the example. Neither absence of an example
nor a proof about this restricted search establishes a full-domain result.

After ordinary witness propagation, `--search-scalar-witness` can
attach the same diagnostic to unresolved native comparisons. The
[CLI](rbo_verifier/cli.py) checks all three archive digests, including
the full observation. The search starts with two rows per table. A
previous guard witness can increase the search cap to three or four,
enough to keep two derivations from a binary self-join. Only the width
is used as a hint. The timing check constructs and solves a new problem.
An example is reusable only at bounds at least as large as its successful
search and within the same invocation and restrictions.
The paired and single-input branches replace just
the search predicate in the same model. Only the paired branch can
claim a conflict for every fixed choice. An exhausted budget, missing
example or inability to model the check implies no conclusion.

After a conflict under one timing, [`explain_timing`](native_adapter/scalar_timing.py)
uses the example only to select the other timing to check. It revalidates
the original plans and observation at the requested bound, preserving
all input restrictions. Without a conflict it checks independent
placements. Only a proof covering errors and successful results can
produce `scalar_timing_proof`. The automatic check uses structural proofs
and can also use SMT at a requested two-row bound.
A sweep tries the largest bound first
and reuses a proof only at smaller bounds in the same domain. For
example, a proof that depends on a nonwrapping COUNT at two rows
cannot justify agreement at 2⁶⁴ rows. All such proofs remain conditional
on the stated timing.

With `--paired`, both plans are also evaluated on a second database
in the same SMT problem. It shares the parameters and every base table
read by any checked lookup, following subplan calls and index projections.
Other tables and their indexes are empty. All input constraints are
preserved when dropping whole tables. Both evaluations must be enabled.

For any fixed subset of checks S evaluated at their producers, the
error predicate is the consumer predicate above OR ⋁ᵢ∈S Fᵢ. On one side
the two databases have identical failure bits, no consumer inputs,
producer error and consumer success. Hence every fixed S yields the
same outcome on both databases. On the other side the all-producer and
all-consumer predicates agree within each database and disagree across
databases. Every mixed choice lies between these predicates and thus
also flips. This establishes a conflict for every fixed placement
without enumerating the subsets. The diagnostic reports both inputs
and leaves the equivalence verdict unchanged.

Explicit text byte limits tighten the maximum size tracked on each base
column and its index projections. The SMT rank assigned to a literal denotes
its exact bytes. Other ranks can represent many strings in the same interval.
The solver can rule out equality with an oversized literal. It retains interval
ranks even when their chosen representative is long, so it admits every legal
input for proofs. An exact counterexample requires all present non-NULL
representatives to fit their declared byte limits. Model timeouts and
oversized representatives yield UNKNOWN on this domain.

Native running Decimal SUM and MAX use the inclusive ROWS prefix in an
ascending partition sort. Functions in one Window share its permutation of
equal keys. Separate Window operators can choose different permutations.
The physical proof places every partition on one task and matches the input
bag, partition, peer order, argument and window occurrence. A repeated visit
to a shared running Window requires the row evaluator. Prefix SUM also
requires enough Decimal headroom for every subset of the input.

For a general ordered Window, the [logical comparison](rbo_verifier/logical_algebra.py)
matches the input occurrences, partition, every directed key including its
NULL and floating comparator, argument, frame unit and both inclusive ends.
It requires fewer than 2⁶⁴ rows per partition. RANK, DENSE_RANK and RANGE
see peers together. Nonzero RANGE offsets here require integer keys. ROWS
and ROW_NUMBER use [one shared permutation](rbo_verifier/model.py) per Window,
also used by the [row evaluator](rbo_verifier/window_evaluation.py). Couple
that permutation in either direction on the same bag of occurrences. Each
frame then has the same members. COUNT, modular integer SUM and exact
MIN/MAX [agree on every visit order](rbo_verifier/aggregate_types.py).
An observed task-local sort or a split partition blocks the stage argument.
The [negative tests](ut/test_window_rank.py) change frame boundaries,
replace a frame with a rank, split a partition and give two positions
independent tie orders.

### Matching scalar errors inside membership tests

A closed IN set may be built by a filter that compares an unfiltered table
column directly with a scalar from the same table. If the scalar returns two
rows, that table is necessarily nonempty and the filter invokes the scalar.
The IN producer propagates its cardinality error even for an empty outer
lookup. On the physical side the checked output of a stage supplies the key
of an inner join with the full table scan. Its global COUNT must count NULL
rows and stay below Uint64 wraparound. The proof pairs the bags supplying
each check, including the scalar value. For the success cases a keyless MIN
returns NULL on empty input and the sole value on a singleton. The ordinary
endpoint proof then compares the full result with these MINs. A streaming or
zero limit, a conditional binding, and a filtered or independent probe table
fall outside this rule.

For logical pairs, [`logical_membership_scalar_congruence`](rbo_verifier/membership_scalar.py) follows a
checked value through column copies to an inner join key or an equality
filter over a cross join. This must build the set of a positive IN filter
or the right side of a left semijoin. The checker requires a deterministic
lookup and a row that needs the comparison whenever the lookup is nonempty.
For a filtered probe this requires a separate proof that its predicates
preserve the lookup bag. A checked projection must use a global MIN and
a count of a required field, with no Uint64 wraparound. An exclusive
MAX carrier has the same value as MIN on every successful lookup.
Its complete count check must pass the same demand and error comparison.
One occurrence can also have COUNT DISTINCT on a required field, if an
independently demanded, ordinary count on the same closed lookup bag
already forces a failure for two or more rows. Both counts then agree
on all successful inputs. Only the original full counts can justify
this step, and the changed group must feed only its checked projection.
The original plans must have only blocking, positive limits, even when
the terminal sort has been removed for the bag proof.

The proof matches the full bags behind all scalar calls and checks on the
two sides. Thus a second row makes both sides fail, even for equal values
or two NULLs. On success each lookup has at most one row, so the verifier
can replace a scalar by keyless MIN and remove the matching count check.
It validates both resulting plans and separately proves the complete
successful result. A failure to establish either part leaves the original
guard obligations in the row model.

A NULL-safe inner key on a checked value can use ordinary equality if
an original strict sibling tests the same scalar lookup bag and every
result requires a row from that sibling. On success both occurrences have
the same nullable value. If it is present, identical reflexive types give
the same comparison. If it is NULL, the strict join is empty. Follow
[mandatory inputs](rbo_verifier/logical_empty.py) through grouping and
joins and check that all computations after discharging the guards are
total. Two NULL-safe tests cannot justify each other. The
[explicit tests](ut/test_membership_scalar.py) distinguish optional
ports, separate tables, global grouping and a second NULL-safe key.

#### Checked scalar comparisons

The [checked filter proof](rbo_verifier/subquery_congruence.py) reports
`logical_checked_filter_congruence`. Both plans already contain the same
checked scalar producers. Each produces one row through a keyless COUNT
and MIN. The verifier checks every consumer for additional uses of the
checked fields. For an ordinary equality it traces the checked field
through copies to its comparison with a probe column.

* A single direct comparison above a private cross join can become
  the predicate of that same inner join. The right input is a global
  checked COUNT/MIN. It emits one candidate per left row even when
  the lookup is empty. The probe must be a required integer and the
  comparison its only use of the checked value, possibly through
  direct aliases. With no left rows neither form tests a pair. With
  left rows both forms test the same pairs. The right producer and
  its check remain in position on both sides. The verifier checks
  the COUNT capacity and retains the guard when comparing the entire
  modified plan. [Tests](native_adapter/tests/test_scalar_demand.py)
  also compare explicit error bits and successful bags separately
  under both timing rules.
* If the equality is the first conjunct above a left join, it can move
  into the left input. Each left row contributes at least one joined
  row, even on a miss. Multiple matches repeat the same test. A NULL
  test can skip only a total residual. The join must be private to the
  filter and the plan can have only one checked scalar for this change.
  Using the checked value as a join key can require building a lookup
  even with no probe rows. This case needs a separate demand argument.
* If the first conjunct is a closed, non-null IN and the second is the
  checked equality, a left semijoin on the same probe column selects
  exactly the rows that reach the equality. The set cannot contain
  another check. A nullable IN could return UNKNOWN, in which case AND
  can evaluate its second operand even though a semijoin discards the row.
* A range filter can move its lower and upper comparisons onto two
  consecutive cross joins, making them inner joins. Each scalar and
  join must be private to this path. The comparisons must test the same
  integer probe column in the original order. Every probe reaches the
  lower test. If it returns UNKNOWN, the upper test may run in the
  original AND and be skipped after the split. The verifier requires
  the two checks to fail together.

For the range proof each COUNT includes every row of a single-key
DISTINCT, including one row for NULL when present. The verifier bounds
each COUNT input below 2⁶⁴, independently of the probe size. It compares
the underlying integer bags, allowing aliases and addition or subtraction
of a same-type literal. These maps preserve NULL and are bijections even
across integer wraparound. The two DISTINCT results can have different
values but must have the same size. This justifies skipping the upper
check only after the lower one succeeded. It gives no license to drop
the check on the lower bound.

The verifier constructs the local change with every count check intact
and compares the complete result to the other plan by projection
congruence. This preserves the checked producers even for an empty
probe.

For one direct comparison or the two range comparisons, the global
COUNT/MIN on each right input yields exactly one row even on empty input.
Before the rewrite, each left occurrence contributes exactly one candidate
to the filter. After the rewrite, the first keyless inner join keeps that
occurrence precisely when the lower comparison is TRUE. For a range, the
second join keeps it precisely when the upper comparison is also TRUE.
On successful executions the same live rows reach the next operator in
the same order, including duplicates. The [checker](rbo_verifier/subquery_congruence.py)
matches every remaining operator and accumulator through projection
congruence with trait reuse disabled. It can replay the same logical
visits and merges even when one visit order can overflow a Decimal SUM
and another can cancel the inputs before overflow.

For other changes, including moving a comparison below a left join or
turning membership into a semijoin, the verifier separately compares the
bags with the checked outputs replaced by their values, to verify ordinary
computations and order-independent reductions. This second check alone
cannot establish equivalence.
The proof applies to logical pairs with a bag observation, including
bags below matching terminal sorts with positive blocking limits.

For `logical_guarded_congruence`, the row evaluator records the actual
inputs to checked logical projections on both sides. A successful input
row with a missing count or a count above one initially triggers an
exclusion. The [demand analysis](rbo_verifier/scalar_failures.py) can move
a mandatory failure to the query error channel. Such a guard no longer
justifies erasing the check on all admitted inputs. The verifier must
then prove the error domains equal as well as the successful results.
Only observations in the main logical evaluation can justify a substitution.
A nested call can be disabled by an outer row.

A top-level `producer_count` also permits one local simplification. When
a global group feeds only the guarded projection and its non-distinct
COUNT covers every row without Uint64 wraparound, the admitted input
has zero or one row. MIN and MAX both return NULL on the empty input
and the same nullable payload on a single row. The [checker](rbo_verifier/global_scalar.py)
revalidates the changed plan, compares the full result, and keeps the
original exclusions. A demand hypothesis, a nested call, or a count of
a nullable column cannot justify this substitution.

A global MIN with a COUNT of a required column counts even rows with a NULL
payload. For a closed, deterministic lookup that cannot fail, this group
always produces one row. The verifier rules out Uint64 count wraparound and
matches the full typed lookup bag before replacing a separate scalar call
by MIN. On admitted successful executions that read the scalar, the
lookup is empty or has a single row. Both return NULL on empty input
and the same value otherwise. The
verifier revalidates the transformed plans and proves their bag equality.
Any peeled terminal ordering and limit must match. This argument discharges
only the semantic mismatch outside the exclusions. Every original exclusion
still has to be unreachable for an unrestricted bounded proof.

The structural proof can also discharge a guard before constructing rows.
For each projected value it checks the COUNT and MIN traits and bounds
the cardinality of the closed lookup feeding that global group. At most
one input row suffices, even if a consumer can skip the scalar. A bound on
the consumer alone says nothing about the lookup. The deduction applies
only to the checked output. The verifier retains other checks and compares
the complete normalized plans under the original result observation.
Explicit table bounds and functional dependencies remain part of the verdict.

When a filter uses both a correlated scalar and an independent global
aggregate, the verifier can attach the latter by a cross join before
collecting distinct correlation keys. The aggregate must be repeatable
and produce exactly one row even on empty input. Both scalar predicates
remain at the consuming filter. This preserves duplicate probes and
includes keys for rows rejected by the independent scalar comparison.
The verifier drops the temporary column at the filter and checks the
entire resulting plan. A raw scalar that might return multiple rows
cannot supply the singleton without the separate count argument above.

For logical pairs at two rows the verifier can reuse the ordinary
problem to explain why a proof is conditional. The mismatch within
the admitted domain must be false, with only top-level logical scalar
exclusions remaining. If several guards are present, diagnostic Boolean
variables name their failure predicates in the same model as the input
rows. They occur only in the example query. A failed count alone says
nothing about whether the plan demands the value.

Above two rows the verifier first tries the ordinary structural proof
at the requested bound. To use a two-row example it also repeats the
conditional bag argument at the requested bound using the same guard
sites, including the full aggregate range and count checks.
Only a SAT result with decoded inputs can establish that a guard may fail.
The example respects smaller table caps and all other input restrictions.
It yields `UNKNOWN` with a conditional proof. An unsuccessful search falls
back to the ordinary check, since UNSAT on the sample says nothing about
guard reachability on larger inputs.

A checked concatenation may precede a task-local TopSort and a matching
Merge into the result stage when every eligible argument tuple is demanded. The proof
compares both the typed arguments and their input bag, preserving the
possible string-size error on each row. Primary-key joins can tighten the
upper bound on the number of eligible rows. Each selector on the checked
output must retain every distinct checked argument tuple. Each copy of
the same arguments has the same value and failure predicate.

The [prefix bound](rbo_verifier/row_cardinality.py) fixes an arbitrary
eligible combination of rows from the scans supplying the arguments.
With at most `N` combinations of those rows and `M` combinations of the
other inputs, at most `(N − 1) × M` rows can omit this combination.
The next position must include a copy if the join has that many rows.
Scan occurrences remain distinct in self joins. A shorter input is
retained in full.

Equality filters can fix the entire tuple. Then one slot suffices.
Alternatively, a single row can determine the complete tuple through
unique lookups. For each such scan, exclude one eligible row and bound
the joined rows supplied by the other rows of that occurrence. Count
duplicates and respect the key's NULL policy. Stop collecting fixed
values before choosing among multiple matching rows. The [small-bag
tests](ut/test_row_cardinality.py) enumerate nullable keys, duplicate
values and an independent input that doubles each match.

### Expanding a top sort

A logical TopSort with a count can represent a private full sort followed
by an ordered limit with the same count and no offset. The expanded form
must preserve the keys, direction and NULL placement. Two consumers of a
shared prefix see the same tied row. Two independent prefixes can pick
different rows. The [tests](ut/test_projection_congruence.py) compare both
cases against the explicit evaluator.

The [layout proof](rbo_verifier/projection_congruence.py) preserves a
TopSort on potentially failing payloads. Expanding it to Sort and Limit
or removing a private union prefix could change demand on discarded rows.
For grouped split aggregates, the [split recognizer](rbo_verifier/split_aggregate_inputs.py)
can show that every checked unwrap receives a present value from exactly
one contributing arm per group. Only the presence fact transfers. Both
original reduction trees remain in the comparison.

For an unordered `UNION ALL` followed by a global TopSort, a private
arm may use a different local comparator if its complete input fits
in the local limit. The union receives every occurrence and the global
sort can realize every permitted tie order. A keyed group consumes at
least one input occurrence per output group. A global aggregate emits
at most one row. Neither argument changes how a reduction visits rows.
Check the full arm capacity, including duplicates, against the actual
local limit. A second consumer of the union or local sort blocks this
step. The [boundary test](ut/test_projection_congruence.py) reverses
the order and checks both sides of the limit in the explicit row model.

The [logical pair check](rbo_verifier/physical_congruence.py) uses the
original roots for this proof. Removing a terminal selector first would
erase the demand obligation. It compares both complete result signatures,
including order, limit, eligibility and the ordered typed operands of the
concatenation. Only direct projections may forward the checked field,
which must remain visible and cannot participate in the sort key.

When a logical rewrite leaves the projection and selectors unchanged,
the [filtered product proof](#filtered-products-feeding-logical-aggregates)
can instead establish that the producer receives the same sequence of
typed rows, including duplicates. This check compares every scan, the
full input schema and all columns of the filtered bag. At least one side
must be an inner join tree with at most one survivor per visit. From the
producer to the root, compare the exact operators, ignoring only local
node IDs. This preserves argument order, defaults, sort keys, limits and
where each operation runs. A choice of order among ties and a choice to
evaluate a discarded name can be replayed on either side. The same
occurrences can therefore fail, even if some names never reach the
result. Replacing Sort and Limit with TopSort fails the operator check.
The argument applies only to logical plans without subplans.

If neither check succeeds, the separate conditional proof can require a byte
limit on every eligible before-side tuple. It transfers that premise only
to the same expression on the same input bag. The ordinary verifier can
report this condition when the row encoding exceeds its budget. The
condition leaves the unrestricted comparison inconclusive.

An intermediate full sort followed by a matching Merge also preserves
every row when the final output has no selector. For a totality proof of
nested concatenations, the verifier sums the byte bounds on their operands
and checks each intermediate result. A conditional takes the larger of its
branch bounds, including the fallback of an optional stored field. Two
column-store strings of at most 2³¹−1 bytes each leave room for a one-byte
separator in a result of at most 2³²−1 bytes.

A [combined byte bound](rbo_verifier/text_bounds.py) can use a filter
that every row reaching the expression satisfies. Each term in a sum
of sizes is nonnegative. Before using a sum the proof checks that the
largest possible value of **every** addition fits its result type.
Widening after an overflow cannot restore a lost carry. An empty
fallback for a missing field contributes zero bytes. For a required
sum of at most `n` bytes, any subset of its terms costs at most `n`.
The proof counts occurrences, charges each unmatched occurrence and
separator separately and checks every alternative of a disjunction.
For example, a bound on `Size(x) + Size(y)` cannot pay for two copies
of `x` without a separate bound for the second copy. The
[independent replay](BENCHMARK_COVERAGE.md#combined-byte-limits)
checks the arithmetic and both rewrite directions.

For a physical endpoint the partition proof checks that the union of task
bags contains each row with its original multiplicity. Matching pairs meet
on the probe task in a broadcast join or at a common destination of equivalent
hash keys. A Map from a final group retains the input shuffle's task indices
when the group exposes every routing key. The join compares those keys in
shuffle order and checks both hash versions. For a ColumnShardHashV1 shuffle
into a join, the capture checks the scheme-cache version, hash function,
tablet order and active layout. Like the [task graph](../../../executer_actor/kqp_tasks_graph.cpp),
the [verifier](rbo_verifier/model.py) traces shard placement through the
unique driving Map or StreamLookup at each stage. A lookup inherits the
probe task. The storage layout of the fetched table supplies no evidence
about this task. A broadcast input does not determine the receiving task.
An explicit shuffle establishes a new placement.

The [lookup check](native_adapter/lookup.py) matches every logical
equality to an ordered component of the physical primary key. A component
can also be `OptionalIf(x = y AND x = z, x)`. This represents the three
equalities `x = k`, `y = k`, `z = k` on a single target column k.
When the guard fails the component is NULL and the lookup cannot match.
Otherwise all three values agree and a single lookup tests them all.
The same argument covers any positive number of such comparisons. The
checker requires one common operand, required fields of the same exact
type, unchanged copies through the projection and precisely the listed
equalities. It evaluates the actual conditional component. An extra,
missing or null-safe test is outside this rule.

The capture checks the layout of the probe independently of the hash
chosen on the other side. With visible storage keys, the [row evaluator](rbo_verifier/stages.py)
routes equal storage keys in one scan together. Only a ColumnShardHashV1
exchange paired with a uniform consistency layout shares that function.
A MODULO_N scan and the corresponding exchange have distinct functions.
Other layouts and missing metadata prevent this inference.

The [MODULO_N replay](ut/test_column_shard.py) concatenates present integer
keys in storage order, in their original little-endian widths, up to 31 bytes.
Both functions use XXH64 with seed zero. With two shards the
[storage rule](../../../../tx/sharding/hash_modulo.cpp) selects `h % 2`.
The [DQ exchange](../../../../../library/yql/dq/runtime/dq_output_consumer.cpp)
selects `min(h / (UINT64_MAX / 2), 1)` with integer division. For each
function only relative task equality within a scan is fixed on the sampled
tuples. NULLs, larger keys, other shard counts and other functions remain
symbolic. A mismatch under this weaker model also holds if the exchange
uses the same shard-to-task mapping as the reader.

The [join proof](rbo_verifier/physical_folding.py) separately traces the
values of the ordered integer storage keys. It requires direct copies or
preserved group keys on the path from the scan and join equalities matching
the opposite shuffle in order. A computed column with the same name cannot
establish locality. Other scans have independent placements. A gather makes all partial groups
available to one task. A shuffle
on grouping keys also puts all partials of a group together. A map preserves
task ownership. Group keys can identify the owning task through a complete
unique scan key, column aliases, filters and a join side present in every
output row. A nullable key with NULLs distinct cannot establish this property.
ANSI rank and whole-partition aggregates use the full input partition when
their stage is serial or the partition keys establish the same task ownership.
A rank's local definition name can change while its peer order and partition
stay identical. Top-K elimination only crosses row-wise projections.
For an unordered global LIMIT with OFFSET over a serial gather, each task can
keep a local cap of at least LIMIT + OFFSET. The gather still has enough
rows to skip, and every allowed returned subset can be included in the
local selections. The input may be an unordered scan, aggregate, join,
mark join or unordered union. A total filter or a total row-wise projection
below the local cap leaves the choice of qualifying occurrences unrestricted.
Moving a filter above that cap could discard the entire prefix and is not
covered. A sort or window can also constrain the local choice. The same
size argument applies to a pushed ColumnShard scan cap.
A global count of zero observes an empty
result for any local cap. The proof still checks the operators below the cap.

When a serial COUNT is the only observer, a narrower argument suffices.
[Counted prefixes](rbo_verifier/physical_folding.py) require a positive
global LIMIT with no offset. Each task contributes at least the smaller of
the global cap and its input size. A scan gathered without ordering and a
local TopSort followed by a checked merge both meet this condition if
their effective caps are large enough. The global count then equals the
smaller of the total size and that cap. Only total projections may
intervene and each COUNT argument must be required. Counting a nullable
value could distinguish which occurrences were chosen. For the same
reason a complete logical sort can be ignored in this size calculation
only after the consumer has been checked.

An unordered scalar LIMIT 1 observes *which* row is chosen. A serial
gather of unordered scans preserves every possible choice when each
local cap allows at least one row. The [logical comparison](rbo_verifier/logical_algebra.py)
matches the closed scalar with the COUNT and MIN of the same selected
occurrence. It checks the input bag and the selected expression. If
the bag is empty the count is zero. Otherwise the count is one and
MIN returns the selected value, including NULL. One choice is shared
by all reads of that scalar. The checker rejects an offset, a second
independent choice or a different selection domain.

An ordered LIMIT 1 and a TopSort of one row have the same choices if
the input bag, order expressions, directions, NULL placement and
comparators agree. Every occurrence in the first peer group is eligible.
A full sort *after* this selection can only see zero or one row.
The [choice analysis](rbo_verifier/analysis.py) requires a closed,
repeatable scan and total projections. Removing a later sort leaves
the selection's original input port intact, including when two UNION ALL
arms share a single choice. The [tests](ut/test_scalar_choice.py)
change each part of the order and split a shared read into two picks.

### ColumnShard read limits

[TScannerConstructorContext](../../../../tx/columnshard/engines/reader/abstract/constructor.h)
carries the full 64-bit ItemsLimit. Since [#63627](https://github.com/ydb-platform/ydb/pull/63627),
[SetRequestedLimit](../../../../tx/columnshard/engines/reader/abstract/read_metadata.h)
ignores zero and values above the maximum unsigned 32-bit counter.
The [shared check](rbo_verifier/model.py) gives both the ordered adapter and
the stage evaluator the same effective storage limit. Each modeled source
partition applies that limit independently. SQL LIMIT and local TopSort
retain their own 64-bit counts. For captures from older readers, see
the [explicit historical injection](offline/history/stages.py).

An [ordered read](native_adapter/storage.py) can lose this cap in the
model when a direct local sort uses the complete required integer primary
key in the scan direction. A row outside a shard's prefix of J has at least
J better rows in the same task. It cannot reach a local top K with K ≤ J.
The pushed filter must be total, including both branches of IfPresent.
The [merge proof](rbo_verifier/physical_folding.py) checks sort keys
through column copies. A reviewed pure UDF in a different column can move
across the local prefix if all arguments are total. The result comparison
still checks the fingerprint, argument values and types.

The [native reader](native_adapter/reads.py) splits an unrestricted
ColumnShard JSON projection into a scan of the stored JsonDocument and
a projection in the same stage. The catalog determines the input type,
and the captured flow and Read annotations must agree on the Utf8
result. The storage and scalar extraction functions retain different
identities. An abstract mismatch needs [native replay](FINDINGS.md#json_value-can-change-distinct-results-on-columnshard-subcolumns).

A grouping set `()` without any measures emits one zero-column row even
on empty input. Each occurrence contributes its own row to UNION ALL.
The [adapter](native_adapter/relational.py) keeps the input on each scalar
aggregate. Only an unstaged logical aggregate may have both lists empty.
The [structural proof](rbo_verifier/logical_algebra.py) can replace it
by the unit bag when the producer passes the closed, total input check.
Otherwise the producer's errors still matter. The [row tests](ut/test_key_only_aggregate.py)
exercise an input that fails on the second row.

An outer COUNT can make all grouping-set output columns dead. An
unordered zero-column projection is allowed only directly over an
unstaged logical aggregate. It discards the fields but keeps every
occurrence. A keyed branch still produces one row per distinct key.
The [schema checker](rbo_verifier/plan_schema.py) separately permits an
ordered identity on an already empty schema. A missing aggregate
template is invalid even when no fields survive. The [host checks](runtime_ut/README.md#repeated-empty-grouping-sets)
exercise a valid pruned template and a damaged one from main.

For COUNT over a [deduplicated input](rbo_verifier/aggregate_inputs.py),
the inner keys normally equal the outer keys plus the argument. If the
inner group has extra keys, the retained tuple must itself cover a
NULL-safe scan key through direct aliases and filters. Then no duplicate
of that tuple exists for the extra fields to split. Uniqueness of the
wider tuple alone permits [wrong totals](FINDINGS.md#count-distinct-can-overcount-a-grand-total).

Selecting a key twice under different names can repeat its column ID
in the grouping tuple. In a key-only grouping, including each phase of
a split aggregate, the [native adapter](native_adapter/lower.py) keeps
each ID once in first-occurrence order. The physical builder does this
in [GetKeyFields](../physical_conversion/kqp_rbo_physical_aggregation_builder.cpp).
Repeated annotations must agree on type and nullability. Each result slot
still has its own label and position. Shuffle vectors must still match
the captured routes exactly.

Two DISTINCT phases can collapse into one when the final keys are aliases of
partial grouping keys. The final output keeps its declared aliases. Combining
direct partial and final traits requires compatible types, empty-group behavior
and arithmetic headroom for every visitation order. A grouped Decimal SUM
partitions its inputs, which bounds the sum of absolute finite group totals.
Any whole-window partition over those groups uses at most that same total.
UNION ALL adds the bounds of its arms. In a product of relations the verifier
multiplies each total by the maximum number of row tuples from the other
factors. This accounts for repeated groups and for join filters discarding
arbitrary subsets. Local top-K can feed a merge
with matching keys followed by the same global limit. Restricting any legal
global order to each producer gives local orders that realize it, including ties.
This also permits top-K on individual arms below a global top-K on UNION ALL.
The branch order must agree with the outer sort through its positional union
port and projection aliases. Both limits must use the same K and zero offset.
The certificate checks row-local projections, exchanges, root observation and
consumer uses before applying these rules. A replicated producer can feed
multiple distinct rename ports, each optionally followed by a task-local
partial aggregate. The verifier checks the route and aggregate of each port.
The replicated prefix must be deterministic and free of limits or tie-order
choices. Reordered self-joins over these ports bind independent row
occurrences even when both branches refer to one scan node.
An observer requesting task
values uses the explicit row evaluator, as does canonical SMT export.
For a whole-partition COUNT, numeric MIN or MAX, integer SUM, or Decimal SUM or AVG
lowered to a grouped lookup, the [logical proof](rbo_verifier/window_lookup.py)
checks that both ports see the same rows, that the join tests
every partition key, and that the grouped argument and accumulator match the
window. Full reads of the same table and storage can supply different columns
of those rows. The two branches may copy the same equijoin tree over those
reads. Each comparison retains its two input ports, key expressions, NULL
and NaN policies and join kind. The proof follows grouping keys and arguments
back to the corresponding fields of the surviving input, even in a self-join.
On closed plans a deterministic, total map may compute those fields. Each
expression keeps its operation, literal, type annotations, and the ordered
identities of its inputs. This lets two reads compute the same comparison
even when the optimizer has renamed its operands. The check excludes maps
with error obligations, window choices or possible outer bindings.
The [mutation tests](ut/test_logical_congruence.py) check these premises
against explicit row evaluation. Filtered or limited reads need independent
justification. Integer SUM adds modulo the output width, so every order
has the same result. A nullable or Decimal partition key needs equality
that reattaches even NULL or NaN.

A floating partition needs a direct peer comparison at the same width.
The [column demand analysis](rbo_verifier/dataflow.py) checks every
consumer of the joined key, including filters, hidden ordering keys and
intermediate aliases. A selected group representative can have different
bits from the current row. The key must therefore be dead after the join.
Only the detail input supplies observable floating values. A shared
aggregate with any other surviving use still undergoes all ordinary
grouping checks. The [controls](native_adapter/tests/test_window_context.py)
replace the original key by the representative and replay pairs of
signed zeros and distinct NaNs. A [staged expansion](rbo_verifier/peer_selection.py)
must also prove that every partition meets in one final task, that the
join reattaches each row exactly once and that the terminal order
survives the merge. Only then can it use the same result comparison
as the logical proof.

A global group attaches
through a cross join. With a required argument, each detail row contributes
to its own summary, so the checked Unwrap on that row succeeds. On empty
input no such row exists. A separate physical proof can also compare the
projected input bags of a NULL-safe keyed lookup. For Decimal, bounds on the sum of
absolute values rule out finite accumulator overflow. For AVG, the number
of contributing rows in any partition must also fit Uint64. A unique key
can bound each partition even when the table as a whole is much larger.

The explicit COUNT kernel counts present rows in the same partition whose
argument is present. For COUNT(*) that argument is a required Void unit.
The result is always a required Uint64. The lookup proof follows only
direct column copies and the unit through projections. It rejects changes
to the input bag, partition, argument, modifiers or join predicate, and
requires the partition size to fit Uint64. A COUNT window must be a fresh
result of a logical Window. The routed interpreter handles the grouped
implementation with the actual channels and aggregate phases.

At 16 or more table slots, each unique key uses one SMT DISTINCT over tuples.
Present rows subject to the constraint have tag zero. Each absent or NULL-exempt
row has its own positive tag. For keys with equal NULLs, a NULL field carries a
fixed payload so its hidden value cannot distinguish two keys. This encoding
preserves the same allowed databases as the pairwise constraints at smaller bounds.
The shared [RelationError boundary](rbo_verifier/errors.py) classifies unsupported
relational semantics consistently across the extracted kernels and their callers.

Certificates and optimized encodings are trusted even if private, separated into
modules, or covered by differential tests. A fast path that removes rows,
equality branches, errors, choices, or metadata must establish the corresponding
semantic-preservation premises. A compact top-level obligation builder is not a
proxy for the total trusted-code size.

## Review one operator vertically

Use the [five-item operator audit card](PLAN.md#operator-review-unit):
denotation, admission, composition, encoding equivalence, and evidence.
Trace a field through C++ export, JSON decoding/validated facts, evaluator
semantics, transported state, result equality, and the final assertion.
Review every nearby rejected shape and exact resource boundary.

Shared analysis is structural evidence, not a license to accept extra semantics.
`ValidatedPlan` performs strict schema/admission checks; cross-plan root schema
comparison precedes `analyze_validated`'s relational capability checks. Thus an
unsupported fanout cannot hide a definite root type/nullability mismatch.
Its immutable `ProjectEffects` records window leaves and error-producing
expressions once. These are syntactic facts, not proofs of totality: evaluation
still observes actual routed inputs and discharges the existing obligations.
A strategy choice must not change catalog constraints or the admitted snapshot.
Bag comparison omits only slots whose presence term is the literal false: their
multiplicity contribution is zero and their candidate obligation is true.
Symbolic guards, duplicate counts, NULL equality and schema checks remain in the
comparison. Differential tests retain the original construction by replacing
literal absence with a symbolic guard constrained to false.
For a tiny accepted input, compare the baseline, forced eligible optimization,
and an independent concrete reference; then mutate a semantic field and an
eligibility premise separately. Retain error and nondeterministic-outcome tests,
not only successful-row comparisons.

## Independent confidence boundaries

| Slice | Primary evidence |
|---|---|
| Capture/catalog/typed export | [native fixtures](native_cpp_ut), [legacy fixtures awaiting migration](cpp_ut), [real-host integration](integration_ut) |
| Logical operators and joins | [concrete bag reference](ut/test_logical_reference.py), [operator and mutation tests](ut/test_verify.py) |
| StageGraph and routing | [concrete two-task reference](ut/test_stagegraph_reference.py), [passive ports and shared choices](ut/test_stage_ports.py), [compaction tests](ut/test_stage_compaction.py) |
| NULL/scalars/Decimals/subplans/windows | [semantic unit tests](ut) and cross-language exporter mutations |
| Sort/Limit/result languages | [sort tests](ut/test_sort.py), [limit tests](ut/test_limit.py), [native Sort/Merge NULL-order comparator and mutation checks](native_cpp_ut/native_snapshot_ut.cpp) |
| SMT ownership/rendering/solver protocol | [SMT tests](ut/test_smt.py), [verdict tests](ut/test_solver.py), [proof contract](ut/test_proof_contract.py) |
| Reach and operational regressions | [coverage policy](benchmark_ut/coverage_policy.json), [benchmark runbook](BENCHMARK_COVERAGE.md) |

Small exhaustive and solver-backed differential tests provide strong evidence
within their tested domains. They do not establish universal correctness of a
semantic rule. Workload reach is the last gate, not the semantic oracle.

Inspector, replay, confirmation, prefix capture/localization, benchmark policy,
reports, all tests, documentation, and retained artifacts are outside the
normal proof-producing encoder. Their correctness is still essential to
operational use, replay safety, and attribution of findings. Passing them cannot
repair an unsound exporter or semantic encoder.

The optional [nonempty-output diagnostic](rbo_verifier/diagnostics.py) is also
outside verdict classification. It reuses bounded family composition, errors,
choice quantification and the solver protocol, replacing only the marked query
predicate under a separate deadline after the equivalence verdict is complete.

## Preserve the theorem when refactoring

Normal verification ends before physical lowering and runtime execution.
It depends on faithful host-hook placement, the captured catalog/plans, reviewed
runtime semantics, and a correct solver/protocol; see
[external assumptions](contracts/EXTERNAL_ASSUMPTIONS.md).

The emitted canonical SMT formula is not a transcript of the internal branch
portfolio. A proof requires the mandatory model-domain exclusions and either
canonical UNSAT or every required exact branch UNSAT under one deadline.
Unknown/untried branches never establish a proof. Checked-String totality,
native scalar cardinality-guard totality,
integral-AVG domain/abstract-value restrictions and explicit binary64
SAT-to-UNKNOWN rules apply to standalone SMT as well.

Do not broaden an admission gate, replace a certificate with an unchecked flag,
erase an opaque fingerprint detail, or change a runtime/hash/solver assumption
as an incidental file split. Such changes require a new semantic review.

### Trying one row per table

If the caller requests a witness and all model exclusions have been ruled
out, one extra query can look for a small counterexample. It conjoins
the **original mismatch** with the absence of every input slot after the
first in each table. All declared slots, row constraints, shared choices
and model parameters stay
in the formula. Thus SAT with a model supplies a witness at the requested
bound. The [solver driver](rbo_verifier/solver.py) checks it in the usual
way. An unsuccessful search, including UNSAT, discharges no obligation.
The normal solver still sees the entire input space.

This search targets explicit arithmetic comparisons with at least four
slots in one table and at most 256 across all tables. A bounded walk looks
for two distinct divisions by the same constant or two symbolic divisions.
The heuristic skips abstract mismatches, structural reductions and list
parameters. Search and model extraction together receive at most 500 ms
and a fifth of the remaining budget. The main deadline keeps running.
The [protocol tests](ut/test_solver.py) include a difference that requires
two rows, a timeout and an unresolved model exclusion.

### Presence checks in filters

[Predicate normalization](rbo_verifier/logical_terms.py) gives a positive
`Exists(x)` test and ordinary `x = x` the same condition for column types
with reflexive equality. Both keep every present value. For NULL, the
former returns FALSE and the latter UNKNOWN, so the equivalence holds
only at a test for TRUE. [Negative cases](ut/test_logical_congruence.py)
cover NOT, null-safe equality and Decimal NaN. A checked Unwrap can rely
on this condition only if it holds on its producer's input.

### Null-equal join keys

The exporter preserves `TJoinKey::EqualNulls` for each pair of input
columns. A match also requires both rows and a true residual predicate.
The flag controls NULL matching. Decimal NaN needs a separate check.

The [logical algebra](rbo_verifier/logical_algebra.py) evaluates pairs
of constant integer keys before matching rows. It retains both input
bags and the join kind. For example, `FULL JOIN ON FALSE` preserves
every row on either side with the opposite payload set to NULL.
The [tests](ut/test_full_join.py) also check that signed −1 and the
largest Uint64 do not match.

| Key comparison | NULL against NULL | Decimal NaN against Decimal NaN |
|---|---|---|
| Scalar `=` or ordinary untagged semantic key | No match | No match |
| Native YQL logical join key | No match | Match |
| Staged key with a lossless conversion | No match | Match |
| Staged key with a lossy strict conversion | No match | No match |
| Explicit `equal_nulls: true` | Match | Match |

The [YQL JOIN contract](../../../../../../yql/essentials/docs/en/syntax/join.md)
groups NaNs. The [adapter](native_adapter/relational.py) recognizes
native logical Decimal keys, including mark keys, and records
`yql_decimal_peers_v1` in the semantic IR. A native archive cannot
choose this tag. It is valid only on two Decimal fields with
`equal_nulls` false and no stage graph. Legacy untagged semantic keys
retain ordinary equality. Moving a scalar predicate into a join key can
therefore change the result, including under NOT EXISTS or a scalar
cardinality check. An original IN compares its elements with scalar
equality. A mark with a NULL operand contributes UNKNOWN.

Logical integer keys compare mathematical values across all eight
fixed-width types. Two missing values match only with `equal_nulls`.
Other null-equal keys require identical Bool, String, Utf8, Date,
Datetime, Timestamp or Decimal types with at most one Optional layer.
Identical Decimal types have the same precision and scale.
The decorrelator can use native null matching or StablePickle.
The compact join still requires a complete nonnullable catalog key on
the right. The concrete oracle covers ten join kinds over 256 two-slot
bag pairs each. A native mutation removes the flag and must lose NULL
matches.

#### Equality in an explicit pair of rows

The [join evaluator](rbo_verifier/join.py) combines both row presences
and the SQL-true condition. Inside this conjunction only, it can replace
equalities between SMT symbols by an equality from each symbol to the
least symbol in its connected component. Paths of original equalities
imply each new equality. Every new component equates the two
ends of every original edge. The transformation keeps all other
conjuncts. It never follows an edge inside OR, NOT or a conversion.

In a compact logical inner join, the right selectors can include the
left presence. This leaves every present row unchanged. An absent left
row emits no result. A match exists if any selector holds. Only identical
conjuncts present in every alternative can be factored out of this OR.
Routed copies retain their original selectors. The [tests](ut/test_join.py)
check all 64 graphs on four
symbols against the unsimplified formula, compare the compact output to
the pairwise product and require a counterexample after dropping a
necessary key.

#### Looking up the preserved side of an outer join

The [logical evaluator](rbo_verifier/relation.py) can use a covered
unique key even when it belongs to the preserved side. A probe still
selects at most one stored row. Each probe with a match contributes
that pair, including repeated probes. Each stored row separately
contributes a padded row exactly when it is present and **no present
probe** satisfies the keys and residual. An absent probe cannot suppress
a miss. A guard equal to literal false may drop its slot after the join.
Family errors and choices remain in force.

The probe key identifies matching pairs. Two misses may have identical
all-NULL probe keys. [MatchedKey](rbo_verifier/keys.py) can be used
only by the immediate consuming join, which must cover the entire
key and compare at least one component by strict equality. No padded
miss can pass that comparison. Grouping and sorting never use this
conditional fact as a uniqueness guarantee.

When the lookup side can supply NULL padding and the probe is
preserved, the compact encoding can use two adjacent slots for one
probe. Their guards are `matched` and `present AND NOT matched`.
Exactly one is active per present probe, in driving order. The
second slot contains the original probe and literal NULLs. A strict
key in the next join suggests this layout for small inputs. Every
match test in that join still runs on both alternatives.

The [traversal check](rbo_verifier/join_traversal.py) records a possible
reversal of the order of pairs when the left input is looked up.
Misses follow the matches in preserved input order. The [join
tests](ut/test_join.py) compare both orientations with the complete
matrix of candidate pairs and exhibit a difference in visit order
even when the two bags agree. Routing uses its existing per-task rules.

#### Projecting the support of joined extrema

The [explicit evaluator](rbo_verifier/join_extrema.py) can compute a global
MIN or MAX from the set of argument tuples in a logical inner or cross
join. Removing a duplicate preserves each exact extremum, including on an
empty input or one with only NULLs. A row is eligible only when its input
is present and each original join key evaluates to SQL TRUE.

Assign one finite slot index per input occurrence. Two reads of the same
table choose indices independently on the same symbolic database. The
presence of an assignment is the conjunction of all single-input
presences and all pairwise matches. For each tuple of indices that supplies
aggregate arguments, OR over all other indices. A term independent of the
eliminated index can stay outside the OR by distributivity. Repeating this
step yields exactly the presence of the projected tuple. The order of
elimination affects cost only. A construction limit falls back to the
ordinary join evaluator.

For each possible unmatched side of an outer join, the evaluator must
find a key in a strict ancestor whose actual comparison with a typed
NULL is literally false on every opposite slot. It also checks against a
NULL on the opposite side, since another join might have padded that
slot. To see why this suffices, take a result row with a highest unmatched
join in its derivation. All joins above it matched. The comparison just
checked would have to be true for one of the tested slots, which is
impossible. The checked product therefore contains exactly the matched
combinations needed by the aggregate. A missing test or a symbolic answer
restores ordinary evaluation. This check uses the row comparator directly
and does not consult the logical congruence proof.

This relation is private to the aggregate. Other consumers and node
observers keep the complete bag. The projection preserves input errors and
choices and excludes residual join predicates, unaccounted padding,
stage graphs, subplans, floating reductions, DISTINCT, grouping keys and all
other aggregate functions. [Tests](ut/test_join.py) compare arbitrary
Boolean match tables to full enumeration, compare results against
uncompressed joins and require a difference for a lost key or changed
NULL comparison.

#### Narrowing integer keys

The [integer domain](rbo_verifier/integer.py) decides whether all present
source values fit a destination. For integer `StrictCast` and `SafeCast`
a missing input or a value outside the destination range gives NULL.
Every in-range value is exact and passes the strict round-trip check.
Only a complete conversion of a required input can have a required
`StrictCast` result. `Convert` has separate wrapping rules.

The verifier evaluates a materialized key at its projection. For instance,
converting `-2147483649` to optional Int32 creates a NULL that matches a
NULL probe under `EqualNulls`. For an ordinary integer equality, failed
narrowing to the retained side cannot lose a true equality or gain a match.
For a NULL-sensitive key or an IN mark it may change the result. If the
staged join leaves such a conversion implicit, [admission](rbo_verifier/plan_schema.py)
requires that it preserve every value. This avoids guessing which key
type a particular version of the builder would select.

[Regression tests](native_adapter/tests/test_join_keys.py) check all 64
ordered integer type pairs and compare joins before and after a key map.
The controls retain the original output columns and use ordinary equality
or a complete conversion.

#### Physical Decimal keys

The [join builder](../physical_conversion/kqp_rbo_physical_join_builder.cpp)
on main `32979253d20` prepares both keys before hashing. Equal stored
coefficients match, including two NaN codes. For an inner, full or
exclusion join the common type widens both inputs. A left or right join
uses the retained side's type. A narrowing StrictCast checks equality
with the source. It rejects NaN and inexact candidates. On the other
values equality after a successful conversion is exact equality of the
aligned coefficients. Routing still uses the original types and values.

A native integer-to-Decimal `StrictCast` is exact when the target has
enough digits before the point for the entire source type.
[CastResult](../../../../../../yql/essentials/core/yql_expr_type_annotation.cpp)
uses [3, 5, 10 or 20 digits](../../../../../../yql/essentials/public/udf/udf_data_type.cpp)
for 8, 16, 32 or 64 bits. In this case [scaling the integer](rbo_verifier/decimal.py)
cannot saturate. Source NULLs propagate. A smaller target with at least
one integral digit requires an optional result. The
[adapter](native_adapter/scalars.py) follows
[ExpandCastOverOptionalData](../../../../../../yql/essentials/core/peephole_opt/yql_opt_peephole_physical.cpp)
and checks equality of the source and converted value. Thus saturation
of a finite integer yields NULL. In the reverse direction, failed
range checks and fractional values yield NULL. A complete Decimal
widening has no equality filter and preserves NaN. The conversion stays
at the captured projection, so hashing before it can still lose matches.

[Schema validation](rbo_verifier/plan_schema.py) derives `JoinKey.equal_nan`
from a staged plan and the two column types. A staged snapshot cannot
override this decision. A proof that removes routing, reorders keys or reverses a join must
carry the comparison along. The [row evaluator](rbo_verifier/relation.py)
uses the same comparison on join and mark keys. In a mark comparison a
NULL operand gives UNKNOWN, which matters when there is no true match.
Lossy mark conversions and Decimal alignments beyond precision 35 are
rejected.

The [bag proof](rbo_verifier/logical_algebra.py) can replace packed
equality with ordinary equality when at least one operand cannot be
NaN. In particular, converting an integer to Decimal may produce either
infinity but cannot produce NaN. This fact alone gives no finiteness
guarantee for arithmetic. The proof can use null-safe equality when the
operands have the same type and cannot both be NULL.
Bounds on the magnitude of finite values alone do not rule out
nonfinite results. The [term analysis](rbo_verifier/logical_terms.py)
checks the untruncated sum of magnitudes for addition and subtraction.
For same-type Decimal multiplication it rounds the absolute scaled
product up. These checks propagate finiteness only when both inputs
are finite and the result fits the declared precision.

The [driver](rbo_verifier/driver.py) may first try one row per table
on the complete result bundle with all the requested input restrictions.
Only a decoded mismatch establishes a result for the larger domain.
The [tests](ut/test_physical_congruence.py) cover missing operands,
infinities, NaNs, conversion directions and both overflow boundaries.
The [engine replays](runtime_ut/replay_decimal_joins.py) include
TPC-H Q2 and Q15 and a correlated IN.

These are comparisons of captured plans. The SQL importer can already
have changed the comparison before Initial. For example, on main
`32979253d20`, [SetOperations-08](tools/fixtures/sets.sql) intersects
two required Decimal NaNs. The [set operation converter](../kqp_plan_conversion_utils.cpp)
emits a LeftSemi with ordinary keys for required columns. Its logical
key rejects a NaN match and the staged key accepts it. The verifier
reports that difference. Both engines returned a count of 1 on the
two-row witness, so this is not evidence of different SQL results.

### Integer promotion, division and remainder

The [native adapter](native_adapter/scalars.py) follows MiniKQL's
[binary integral registrations](../../../../../../yql/essentials/minikql/invoke_builtins/mkql_builtins_impl.h.txt).
Both operands convert to the wider slot. At the same width, a signed
slot takes precedence. A lossless conversion preserves the integer
value. The other cases use `wrap_integral`, which takes the low bits of
the result width and interprets them with the result signedness. The
conversion preserves nullability. For example, the Uint8 value 249
becomes −7 when paired with Int8, and the Int8 value −2 becomes 65534
when paired with Uint16. Neither conversion is a nullable SafeCast.
The [expression type checker](rbo_verifier/expression_types.py) independently checks the
conversion and requires matching operand and result types at the
integer operation.

MiniKQL [division](../../../../../../yql/essentials/minikql/invoke_builtins/mkql_builtins_div.cpp)
and [remainder](../../../../../../yql/essentials/minikql/invoke_builtins/mkql_builtins_mod.cpp)
return NULL for missing inputs, a converted divisor of zero or the signed
minimum paired with −1. A narrower dividend can never convert to the
minimum of a wider signed slot. The [encoder](rbo_verifier/scalar.py)
forms magnitudes in unbounded integers, including for the signed minimum.
It substitutes 1 for a zero denominator before emitting SMT `div` or
`mod`. The quotient takes the sign of the product. A nonzero remainder
takes the sign of the dividend. Thus every present pair satisfies
`a = quotient * b + remainder` with `abs(remainder) < abs(b)`.
The NULL guard hides the substituted result. Both operations are
deterministic and total as nullable functions.

### Integer bit operations

The [type checker](rbo_verifier/types.py) uses the eight MiniKQL bitwise
operations over unsigned 8-, 16-, 32- and 64-bit words. Binary masks
zero-extend to the wider width. Bitwise complement keeps the input
width. The result is NULL if any operand is NULL. Shift and rotation
counts must be present Uint8 values. For signed data operands the
[YQL type handler](../../../../../../yql/essentials/core/type_ann/type_ann_core.cpp)
inserts a conversion to an unsigned word of the same width. A native
`Convert` therefore preserves the low bits of negative values. A checked
`SafeCast` to an unsigned type returns NULL for those values.

The [SMT encoder](rbo_verifier/smt.py) uses fixed-size bitvectors inside
these operations. At width w, `int_to_bv` takes the low w bits and
`ubv_to_int` returns the unsigned value. The latter is injective at a
fixed width, so equal-width results can be compared directly as words.
Counts fit even at the smallest width. Logical shifts return zero when
the count reaches or exceeds w. Z3's `ext_rotate_left` and
`ext_rotate_right` reduce the count modulo w. The [kernel tests](ut/test_smt.py)
prove both variable rotations equivalent to two complementary logical
shifts and a bitwise OR at each width.

For exact row comparisons the [witness search](rbo_verifier/replay.py)
can try at most one row per table and three input patterns. It assigns 1 to
fields involved in bit operations, then alternates all-zero and all-one
words in both orders. Unrelated keys and NULL flags stay free. Every
probe conjoins the extra restrictions with the original mismatch. Only
a satisfying model can settle a probe. Failed attempts leave the full
obligation intact. These probes and the existing single-row division
search share at most 500 ms and one fifth of the remaining deadline.

### Decimal and Double remainder

For `Decimal(p,s)`, the [encoder](rbo_verifier/decimal.py) follows
[TDecimalRemainder](../../../../../../yql/essentials/public/decimal/yql_decimal.h)
and [Mod](../../../../../../yql/essentials/public/decimal/yql_decimal.cpp).
Missing operands propagate NULL. An integer divisor with magnitude at
least `10^(p-s)` returns the dividend unchanged, even for infinity.
For smaller integer divisors, multiply by `10^s` to obtain the coefficient.
A Decimal divisor must already have the result type. After this conversion
a zero divisor or a nonfinite operand produces Decimal NaN. Otherwise
take the remainder of the absolute coefficients and restore the sign
of the dividend. No rounding occurs.

Each finite remainder has magnitude at most that of its dividend and
strictly below the divisor magnitude in coefficient units. This also
holds for the integer shortcut because every finite coefficient is
smaller than `10^p` in magnitude. A known upper bound `D` on a finite
divisor therefore gives the bound `max(0, D - 1)` on a finite result.
These bounds constrain only finite contributions to a sum. They cannot
rule out NaN, infinity or NULL.

For Double, [MiniKQL](../../../../../../yql/essentials/minikql/invoke_builtins/mkql_builtins_mod.cpp)
uses `std::fmod`. The [binary64 kernel](rbo_verifier/floating.py) gives
it a separate uninterpreted function on the two bit patterns. A proof
must hold for every deterministic interpretation. A discrepancy needs
an independent [replay](#checking-a-witness-with-abstract-functions).
Ordinary `COUNT` of a Double requires only its presence bit. This rule
excludes DISTINCT, unwrapping and finalization of aggregate state.

### Date fallback and complete integer constants

Optional Date `Coalesce` with the audited Date-zero fallback uses the same exact
present/missing semantics as its existing Unwrap form. The source must be a
visible optional Date member or a reviewed String/Utf8-to-Date conversion. The
fallback is exactly `Just(Date(0))` or the reviewed Int32-zero SafeCast spelling;
an unreachable typed NULL branch retains the declared Optional annotation.

A SafeCast of a direct required integer literal folds to the target-typed literal
only when the runtime cast classifier says Complete. Exact source annotation,
target descriptor, literal range and closed scalar-source audits still apply.
Native positives compare pre/post constant-folding forms, and altered fallbacks
must produce counterexamples. General integer casts do not gain new admission.

### StablePickle equality

The [packing kernel](rbo_verifier/stable_pickle.py) uses a separate function
for each exact source type. Its arguments are the NULL flag and the value,
with a fixed dummy value for NULL. The same arguments always produce the
same bytes. Two left inverses recover both arguments from each observed
encoding, including after rebinding a row choice. Equal bytes therefore
imply equal arguments within one type. This adds two constraints per use.

For fixed-width inputs the [logical comparison](rbo_verifier/logical_terms.py)
uses this inverse to replace equality of two encodings of the same type
with NULL-safe equality of the arguments. Encoding a Nullable key produces
required bytes even on NULL. A match fixes the key but does not prove its
presence. In particular a nullable UNIQUE index permitting repeated NULLs
can still yield multiple matches. [Lookup regressions](ut/test_outer_parameters.py)
cover that distinction and an unrelated column substituted for the argument.
This inference leaves observed bytes and physical routing intact. It does
not apply across types or to an encoded field padded by a later outer join.

For Decimal, MiniKQL passes the scaled integer code to
[`NDecimal::Serialize`](../../../../../../yql/essentials/public/decimal/yql_decimal_serialize.cpp).
The finite encoding retains the significant bytes with a sign and length
prefix. NaN and the two infinities have dedicated tags outside that range.
As a result, two identical NaN codes pack identically. Ordinary SQL
equality on those values is false. The [join tests](ut/test_stable_pickle.py)
require a counterexample with two required NaN values when one side uses
ordinary equality. This rule leaves native `EqualNulls` admission unchanged.

The [runtime tests](packing_ut/stable_pickle_ut.cpp) exercise the production
MiniKQL packer independently of the optimizer. They check round trips,
NULL separation, required versus present Optional bytes and collisions.
Decimal checks cover both signs around byte boundaries, extrema, scale
and repeated NaNs.

String and Utf8 use the same typed injectivity abstraction as other admitted
StablePickle scalars. `ScanTypeProperties` unwraps one Optional and sets
`UseTopLength` for either text type. `PackImpl` copies the complete byte payload;
`TValuePackerGeneric::Pack` uses an unambiguous length header and a distinct empty
Optional flag. Required text and present Optional text therefore share bytes,
including the empty string, while NULL has its own representation. The native
packer checks byte equality and round trips at short/long length boundaries,
embedded zero bytes, arbitrary String bytes, and multibyte UTF-8 values.

This admission asserts neither actual encoded bytes nor an ordering between
encoded values. Cross-type identity remains abstract, including String versus
Utf8; counterexamples involving unconstrained bytes require runtime replay.

### Unordered aggregate inputs

The [row evaluator](rbo_verifier/sorting.py) materializes one visit
for reductions that share a row order. For an unordered input with two
through four slots, a small sorting network moves present rows to the
front. Each comparator may swap two present rows. The same choice moves
every field, NULL flag and partial state. No choice can duplicate or
remove a row.

To see why all orders are possible, give the present rows ranks in the
desired order. At each comparator choose the swap that would sort those
ranks. With presence as the primary key, this produces exactly that
order followed by absent slots. [Tests](ut/test_sort.py) enumerate all
presence masks and switch settings for each size and compare the results
with all permutations of the present records, including AVG and variance
states. Larger inputs use an explicit permutation rank per slot. Ordered
inputs retain their represented order.

### Logical AVG of Double

The [adapter](native_adapter/lower.py) preserves a stored or computed
Double argument. The `binary64_average_v1` descriptor requires Double
input and sum, Uint64 count and the input's exact nullability. It applies
to complete logical AVG, including [DISTINCT](#logical-double-grouping-and-distinct),
and to matching intermediate and final AVG. In a staged plan the
evaluator carries the sum and count across the exchange. Each task
uses the schedule of its own group. Integer range bounds never apply
to these payloads.

The [row evaluator](rbo_verifier/aggregate_evaluation.py) uses one visitation for
the ordinary reductions in a group operation. For a logical integer
`STDDEV_SAMP` with only compact integer means alongside it, a literal
integer grouping field may separate the input bag into small blocks.
Every group belongs to one block. The [visit encoder](rbo_verifier/sorting.py)
permutes whole rows within each block. Any input order induces such
subsequences and any tuple of subsequences can occur together by
concatenating them. The fold sees the same rows in the same relative
order. The compact means and their domain checks depend only on each
group's multiset. The result is a bag. This check excludes sequences,
flushes, independent deviation visits and shared reduction trees.
The [test](ut/test_sort.py) compares the reachable tuples of visits
with exhaustive permutations of the full input.

Each [average](rbo_verifier/aggregate.py)
starts from the slots in its visit. A nonmember or NULL contributes
an absent state. Combining an absent state with a present one copies
the present payload exactly, preserving a lone negative zero. Two
present states call the shared binary64 addition primitive in operand
order. The final division uses the converted count of present inputs.
A global empty group and an all-NULL group return NULL.

An intermediate AVG stops before division. Its state carries the rounded
sum and the exact number of contributing inputs. The final AVG adds the
counts of present states and divides the merged sum once. For example,
merging partials for (1, 2) and (4) divides 7 by 3. Treating the two
partials as equally weighted means would give 2.75. The
[state validator](rbo_verifier/dataflow.py) traces the final input to a matching
producer, directly or through [padded branches](#logical-aggregates-split-across-union-all).
The row model supplies inert tuple fields for NULL padding. The NULL flag
prevents their use. Permutations carry the sum and count together.

At each step with `n` states left, the schedule chooses one of `n - 1`
adjacent pairs to combine. Every ordered binary tree has adjacent sibling
leaves. Collapsing such a pair and repeating constructs the whole tree.
Skipping absent states restricts that same tree to each group and
argument. The model includes sequential updates and partial sums without
assuming associative addition. Independent executions may disagree.
A [projection proof](rbo_verifier/projection_congruence.py) can instead
match the visits and tree choices of the same operator over unchanged
inputs. [Tests](ut/test_double_average.py) compare every schedule and
NULL mask through five slots with direct tree evaluation.

### Logical SUM, MIN and MAX of Double

These [reductions](rbo_verifier/aggregate.py) consume ordinary Double
arguments in binary64 mode. NULLs and nonmembers are skipped. A global
empty input or an all-NULL group gives NULL. Required input remains
required in a nonempty keyed group. An intermediate reduction
returns a scalar partial. The final reduction applies the same operation
to the non-NULL partials. The [physical checker](rbo_verifier/physical_folding.py)
excludes these phases from the rule for exact, merge-order-independent
reductions. A change to a merge tree can affect the result.

SUM uses the same tree as [AVG](#logical-avg-of-double) without a
division. [YQL](../../../../../../yql/essentials/mount/lib/yql/aggregate.yqls)
applies `AggrAdd(input, state)` for a SUM update. The
[RBO builder](../physical_conversion/kqp_rbo_physical_aggregation_builder.cpp)
uses `AggrAdd(state, input)`. Each combination can take either order,
shared by the SUM lanes. This includes both implementations even on NaNs.
The [choice audit](#checking-a-proposed-ordering) checks both the tree
positions and the operand-order choices.

[MiniKQL MIN](../../../../../../yql/essentials/minikql/invoke_builtins/mkql_builtins_min.cpp)
orders NaNs after all numbers, as does
[MAX](../../../../../../yql/essentials/minikql/invoke_builtins/mkql_builtins_max.cpp).
Signed zeros are peers. All NaNs are peers. Selecting different members
of a peer class can change observable bits. For each group and extremum
the evaluator lets one slot win a tie. Every strictly better value must
replace the current value. Thus only an extreme can survive, and choosing
any extreme slot preserves its payload through the rest of the scan.
This covers any reduction order without specifying a tie policy. Different
extrema may choose independently, which can only make the universal check
and disjointness replay harder.

The [explicit evaluator](rbo_verifier/aggregate_evaluation.py) can skip
permuting a completed group when these independent winners are its only
visit choices. For any visit, record each winning input slot. Conversely
the original order and those preferred slots realize that exact tuple.
Require exact keys, no DISTINCT, no flush and only total row-local
consumers up to the bag result. Counts, integer sums, exact extrema
and the compact integer AVG including its subtotal test depend only
on the input multiset. The check excludes later windows, pages and
other reductions that could observe the omitted visit.

The [tests](ut/test_double_reduction.py) compare both extrema against
an independent ordering on all triples drawn from NULL, both infinities,
two finite nonzero numbers, both zeros and two distinct NaN payloads.
They also check that the reduced encoding can jointly choose either
zero as the minimum and either NaN as the maximum.

### Logical Double grouping and DISTINCT

The [binary64 model](rbo_verifier/floating.py) distinguishes three
observations. Ordinary SQL equality rejects every NaN. Both signs of
zero compare equal. [MiniKQL aggregate equality](../../../../../../yql/essentials/minikql/invoke_builtins/mkql_builtins_equals.cpp)
also groups all NaNs together. Comparison of two returned values observes
every non-NULL payload bit, including the sign of a zero.

For an unsigned payload `b` in the positive sign half, the numerical
ordering key is `b`. In the negative half it is `2^63 - b`. This reverses
the magnitude order and maps either zero to zero. A payload past infinity
within its own sign half is NaN. A [solver check](ut/test_schedule_proofs.py)
compares both tests against extracting the magnitude with a remainder
for all 64-bit patterns.

A staged shuffle of Float or Double keys requires HashV2. The symbolic router
receives a [class identifier](rbo_verifier/floating.py) that merges both
zeros and puts all NaNs in one class, following `GetFloatHash` in row and
block execution. Each width has its own hash identity. Mixed widths
can compare equal without routing alike. Different classes can still
collide. The payload passed to the consumer keeps the original bits.

[Join placement](rbo_verifier/physical_folding.py) can use a required
equality in `ON` when the join key list omits a floating comparison.
Every top-level conjunct must be true for a matched pair. Only direct
references to opposite inputs are eligible. A cast, an equality under
`OR` or a different floating width cannot justify a shared hash.
The [routing controls](ut/test_peer_selection.py) send the matched
domain key, the equal inner key, and an unrelated field through the
same shuffle. The first two preserve the result. The third loses a NULL
match on a fixed database under the native two-task HashV2 function.

The [row evaluator](rbo_verifier/aggregate_evaluation.py) emits one row per group.
NULLs form one class. The first matching slot establishes group presence.
A separate choice selects the returned key from any present member.
All Float and Double fields in a composite key use the same choice. A choice
outside the class falls back to the original key. Each representative
therefore occurs in the input and every member is selectable.

COUNT(DISTINCT) counts the non-NULL classes. A group whose arguments
are all NULL still exists. A logical aggregate can have up to two direct
DISTINCT traits. DISTINCT sample deviation still requires a single trait.
Each SUM, AVG, MIN or MAX with DISTINCT may visit its own unordered set,
even after a sort. Taking the first non-NULL occurrence of each
class in a permutation covers every choice of representatives and
order. Put the desired representatives first in the desired order,
then append the remaining rows. For AVG over a converted integer,
deduplication sees the Double after rounding. Two different integers
can contribute only one rounded value.

An independent visit permutes the original keys and argument and selects
the first present member of each class within each group. It rejoins the
group by key equality, so changing one visit never changes which rows
contribute to another. When all order-sensitive reductions use DISTINCT,
the first can use the main permutation. The [tests](ut/test_double_split.py)
exercise two sets that pick opposite signs for a zero.

The [structural proof](rbo_verifier/aggregate_inputs.py) can replace a
private key-only group followed by a reduction with direct DISTINCT.
The inner keys must be exactly the outer group keys plus the argument.
Extra keys could keep duplicates. The outer keys must each identify
one exact payload. COUNT never observes the representative. For any
of the other five reductions a required equality to a nonzero Double
literal leaves at most one possible argument. For MIN and MAX a strict
sign restriction also suffices. The comparison excludes NaNs and both
zeros, so every copy of the extreme has identical bits. The rule only
follows direct column aliases and mandatory filter conjuncts.

#### Operation traces for a private DISTINCT

There is a separate [operation trace check](rbo_verifier/double_reductions.py)
for one complete logical reduction over a total scan. It accepts a direct
DISTINCT and its expansion into a private key-only group followed by that
same reduction. The private keys must be exactly the group keys and the
argument. The outer keys must have one exact payload per class. The check
compares the entire typed input and every consumer after reconstruction.
It excludes shared groups, partial states and other traits that could
observe the same visit.

In the direct visit keep the first occurrence of each class in each group.
Their payloads are valid choices for the private group. Delete the masked
leaves from the ordered tree, replacing unary nodes by their only child.
The same visit of the remaining rows works for every group together.
Conversely put the chosen representatives first in their visit order,
then append the duplicates and extend the tree with masked leaves. NULL
preserves the group but never updates the accumulator. Both constructions
preserve every active operand, its order and each merge. For Welford over
integers, choose the representatives **before** conversion to Double.
The [tests](ut/test_double_distinct.py) enumerate the resulting ordered
trees with both zeros, different NaN payloads, NULLs and two groups.

This proves `outcome_language_equality`. Two independently chosen visits
can still yield different bits. Equal sets of possible abstract payloads
alone cannot justify a proof.
The [tests](ut/test_double_distinct.py) check the exclusions, exact
group counts, composite representatives and cases that must produce
counterexamples. The model covers logical new-RBO groups. Physical
hash partitioning and the [legacy DISTINCT discrepancy](FINDINGS.md#distinct-on-stored-double-zeros-changes-cardinality)
require separate execution checks.

### Required and nullable integer AVG

For an ordinary logical AVG, the [adapter](native_adapter/lower.py) can
recover the integer behind a direct conversion to Double. The original
field must still be carried by the same map with unchanged type and
nullability. The [AVG update](../../../../../../yql/essentials/mount/lib/yql/aggregate.yqls)
converts each present integer to Double before adding it. An explicit
conversion followed by an identity conversion gives the same update,
including on integers beyond the exact binary64 range. Retain the map
for all other consumers. Exclude DISTINCT because two source integers
may convert to the same Double and deduplication would change the count.

The `integral_double_v1` state records the exact fixed-width integer source and
its nullability. Intermediate logical carriers retain source nullability;
completed scalar AVG becomes Optional even for required input, while a grouped
AVG preserves source nullability. Exporter admission mirrors `GetAvgResultType`
and RBO aggregate type annotation, and still requires one direct matching
intermediate/final state edge with identical ordered grouping keys.

The [explicit evaluator](rbo_verifier/aggregate.py) carries the count,
source extrema, integer total $T$ and sum $P$ of the positive integers
through partial states. These are proof terms for the original non-NULL
members. In particular a partial with inputs 9 and −10 contributes 9
to $P$ even though its total is −1. A completed scalar AVG is NULL
for zero contributors. For one or two contributors, count and extrema
identify the input multiset.

For larger groups the [YQL AVG implementation](../../../../../../yql/essentials/mount/lib/yql/aggregate.yqls)
converts each member to Double, adds individual or partial sums and
divides the final sum by the count. Every proper subtree of additions
uses a proper subset of the non-NULL members. The largest possible
positive subtotal is bounded by $P$. If all members are strictly
positive, a proper subset must omit at least the minimum. Applying
the same argument to the negated integers gives two bounds.

* The upper bound is $P - \max(0, \min x)$.
* The magnitude of a negative subtotal is at most
  $P - T - \max(0, -\max x)$.

If both bounds are at most $2^{53}$, all input conversions and all
proper additions are exact. The two children at the root then have
an integer sum of magnitude at most $2^{54}$. Converting this total
from Int64 to Double rounds exactly as the root addition does, even
when the source is Uint64. Division uses the same converted Uint64
count. If the source type and slot count already imply these bounds,
the evaluator can omit the symbolic tests. Otherwise it checks the
condition at the producer for every present group and every routing.
The [subset test](ut/test_integral_average.py) compares both the direct
and split formulas against explicit enumeration of all proper subsets
of four optional Int64 inputs for all assignments to two tasks.

An ordinary equality on every component of an integer
unique key permits at most one matching row per probe. The logical proof
propagates that fact through inner joins to bound group size. A union adds the
row bounds of its arms, and an outer join uses the bounds of its two inputs.
Different input rows may supply different components of one unique key. A row
can be removed from the cardinality bound only if the remaining rows still
determine its whole key through the join equalities.
A required positive membership test bounds the number of distinct grouping
keys by the number of literal alternatives. For composite groups each key
needs its own bound. A disjunction with an unrestricted alternative supplies
no such bound. A predicate moved above the group restricts only its consumers.
The same bounds limit matching rows when they cover an entire unique key.
Integer inequalities contribute the size of their intersection in the
declared integer domain. A Boolean filter selects one present Boolean value.
An `IS NULL` filter fixes the field to a single value. A null-safe
per-key cap therefore bounds the matching rows. For example, with
`--max-key-rows t:k,v=1`, the filter `v IS NULL` leaves at most one
row per `k`. This reasoning keeps fixed fields separate from present
fields. A nullable UNIQUE key with NULLS DISTINCT can still admit
many matching rows. A dependency on a missing determinant cannot
constrain the other fields.
When the AVG argument is itself a grouping key, every present member converts
to the same binary64 value. Through four members every reduction order gives
the same rounded sum. At five members the two reductions of five copies of
`2^52 + 1` can give different averages.

An explicit integer range bounds every present, non-NULL base-column value
in the shared SMT database. Each scan of the column, including through a
derived index, can use the maximum absolute endpoint when checking aggregate
headroom. The verdict carries the range with the catalog identity. Uniform
corpus and bisection runs reject verdicts containing these extra assumptions.

When a range proof needs a smaller table, the [AVG diagnostic](rbo_verifier/average_limits.py)
can try a second proof using key multiplicities. It restores the caller's
table limits and keeps the proposed value ranges. A grouping field on
the driving scan suggests a direct per-key cap. For a lookup, a group
or a filter can bound how many dimension rows contribute. A second cap
limits how many driving rows can join to each one. The caps include NULLs.

The search estimates the group size with both multiplicities set to one.
For example, a filter spanning twelve months can still admit twelve
dates. The estimate guides how to divide the available rows between
the two caps. The search can guess one when a correlated lookup hides
the estimate. **No estimate is a proof.** The checker repeats the entire
comparison at the proposed limits, including every other grouping set,
observation and error. The [tests](ut/test_average_limits.py) cover
renamed fields, a private pushed predicate, tighter caller limits and a
failed second proof. A successful restriction leaves the original
verdict unchanged.

The [integral AVG search](rbo_verifier/average_probe.py) can return early
only with `UNKNOWN` in binary64 mode. It first requires a structural
comparison conditional on stable integral AVG and sample deviation.
For a final group with all keys and results visible, it can compare the
entire input bags before grouping. Direct aliases align each key and each
aggregate argument by result position. The functions, argument types and
result types must agree. COUNT(*) only needs the bag multiplicity. This
rule allows exact integer sums, minima, maxima and counts alongside AVG
of a grouping key. It checks the original EXISTS and join predicates
in the projected input plans. Equal input bags give identical member
histograms, so stability of the reported means on the before side
suffices for both plans. Any terminal order and limit must match.

For a single Initial-to-Final comparison with a join, the ordinary
endpoint command tries unconditional structural proofs first. If those
fail and all base tables fit the row cap, it can check the complete
endpoint under stability assumptions before expanding both row models.
Only Initial inputs named in that conditional proof are eligible for
the SMT search. A reachable group with two different reductions gives
a `rounding_example` alongside `UNKNOWN`. It does not show that the
two plans realize different reductions. A missing proof or unsuccessful
search leaves the normal row check in place. Explicit row checks and
SMT export bypass this search.

After a rounding example or a row construction limit,
[the input limit search](rbo_verifier/average_limits.py) can use either
plan to suggest a smaller domain. It follows aliases to
base columns and tries to bound each proper partial sum by 2⁵³. For
DISTINCT, the sum on either side of zero through magnitude 2²⁷−1 fits
even with arbitrarily many copies of each input. A join can increase
multiplicity, and sample deviation can vary even for three small integers.
The search also tries limits on matching rows per key.

The search can misestimate the number of contributors. Only a
[fresh structural proof](rbo_verifier/restricted_proof.py) of the entire
original comparison under the proposed restrictions may produce a
`restricted_proofs` entry. It rechecks native obligations and the original
observation. No row or property of the example serves as a premise.
An example survives a failed or timed out recheck. When there is no
example and row construction fails, a successful restricted proof keeps
the construction limit in the report. It gives no evidence that the
plans admit different reductions.

For an unordered UNION ALL with a terminal top K, a completed integral
AVG can participate in the sort under `binary64_uf_universal_v1`. The
[terminal check](rbo_verifier/terminal_order.py) traces direct aliases
to the union and requires the keys to cover the entire visible result.
Tied rows then agree on every output field. A private sorted prefix of
an arm is redundant only when it retains at least K rows if available
and uses the same keys, comparisons, directions and NULL placement after
column remapping. The union and the prefix must each have a single use.
The verifier still compares the complete bags below the terminal sort.
An unconditional proof checks stability at the requested bound, without
assuming the same scan order. Conditional checks can instead report
the required stable means. The ordinary SMT sort model is unchanged.

The search chooses a present member and counts non-NULL contributors
with null-safe equality on the grouping keys. It tests two ones and one
2⁵³, two twos and two copies of 2⁵³, or five copies of the same key.
For the last case the key is floor(2⁵⁴ / 5) + 3. Merging three and two
copies rounds the three-member sum before the final addition. Merging
four and one doubles exactly twice before that addition. The two
rounded means must differ. The database and histogram come from one
model. Neither reduction identifies the schedule of a specific plan.
Searching only the first slot of one aggregate with at most five rows
per table is safe because a miss falls back to the full check.

A declared integer functional dependency maps a tuple of present integer
keys to one nullable integer. One SMT function serves all slots of the same
base table. Each present row with non-NULL keys constrains the function at
its tuple. The dependent column's exclusive upper type bound encodes NULL.
Under a filter restricting every determinant to a non-NULL finite domain,
the number of distinct dependent values, including NULL, is at most the
product of those domain sizes. Adding or subtracting an integer literal
preserves this upper bound. If the dependent column is a unique key that
also identifies NULL, the determinant tuple identifies at most one matching
row. The same holds for a nonnullable unique dependent.

Grouping by several fields of one row occurrence preserves any complete
unique key among those fields and its NULL policy. Repetition in an input
join can duplicate that row before grouping. Its other fields still have
one value per occurrence. DistinctAll aliases carry the same grouped values.

For sample standard deviation over integers, grouping by the argument or
restricting it to a single value makes every non-NULL input in the group
equal to the same integer x. When all counts and products of x and a count
fit in the exact binary64 integer range, the sequential Welford update has
zero delta and the merged weighted mean is exactly x. The squared-deviation
accumulator stays positive zero. Through three contributors the result also
holds for a full-width constant integer. Merging two identical converted
values gives their exact mean. Rounding the mean of three cannot influence
the deviation until another contributor arrives. The normal empty and singleton finish paths
still apply. For zero inputs both AVG and sample standard deviation can also
use a rounded positive denominator through the full non-wrapping Uint64
count range.

More precisely, only means of proper partial states enter a later delta.
If there are at most $n$ contributors, let $j$ be the largest odd integer
strictly below $n$. After removing a common power-of-two scale from the
inputs, $j|x| \le 2^{53}$ suffices for every proper weighted product and
weighted sum to be exact. The odd part of each proper count is at most
$j$. The final mean may round because the result uses only M2 and count.
For four or five copies this checks the weight three.

For a fixed signed power of two, multiplying each partial count by the
value scales it exactly. Round-to-nearest commutes with that scale when
adding two weighted counts, so the resulting mean equals the input even
when the count has rounded. All products stay in the normal finite range.
Indeed, for positive representable counts $a,b$, the rounded sum is at
most $a+b+\min(a,b)$ since the larger operand is itself representable.
Induction therefore bounds the computed count of $n$ leaves by $n^2$.
The admitted $n<2^{64}$ and integer input magnitudes keep all scaled
counts below $2^{192}$. For a positive such input integral AVG remains
positive. Its coefficient is zero for two or more present values, and
the singleton and all-NULL cases also fail a strict positive filter.

The integer input is converted to binary64 before either aggregate updates
its state. If both endpoints of an inclusive integer interval round to the
same binary64 value, monotonicity makes that value common to every present
input. The verifier rounds both endpoints to nearest with ties to even.
The SQL comparisons and group keys retain their original integer values.

The conditional group-size check anchors its premise on the input multiset
and grouping expressions of an Initial aggregate. It admits scans, filters,
row-wise projections and inner or cross joins below that group. The folded
physical plan can use the cap only for the same normalized bag and key
set. Multiplicities, repeated scan occurrences and predicates participate
in that identity. The cap bounds rows in each group, including those
with NULL aggregate arguments. The ordinary endpoint check supplies no
such premise. Each buffered result must pass the conditional check.

For a logical transformation pair, the left boundary defines all group
size and histogram premises. The original Initial observation supplies
only the result interface and order requirement. The checker validates
parameters, table schemas and outputs under a common scalar mode before
comparing the pair. Identical terminal order keys and top-K limits permit
a bag proof below the sort. Otherwise an ordered observation requires a
sequence proof. A histogram premise transfers only for the same input
bag, grouping keys, argument expression, function and integer type.
Source checks evaluate these conditions against the left boundary.
The ordinary transformation check introduces no aggregate premises.

In an inner join, a complete unique key on one side permits at most
one match per row of the other side. This applies in either direction
and includes keys created by GROUP BY. Fixing a field on one side of a
NULL-safe comparison fixes the other field to the same value, possibly
NULL. A unique key that allows repeated NULLs needs separate evidence
that every component is present. Ordinary equality supplies this evidence.

The [join bound](rbo_verifier/row_cardinality.py) combines unique-key
lookups with the rows eligible under the filters and grouping keys.
Compute each factor's limit before choosing a particular row. Three
qualifying facts and two matching dimension keys give at most three
joined rows if each fact looks up a unique dimension record. Starting
with the two keys and allowing three matches per key would give the
weaker bound of six. The checker also keeps the independent bound from
choosing rows successively and fixing their fields.

For a direct integer argument from one factor, count participating rows
of that factor before multiplying by later matches. Each row contributes
at most one distinct value. This bounds the number of different inputs
even when a join repeats one of them. The bound applies only to the
factor that owns the argument in this product.

When the lookup side can match at most one row, a left or right outer join
preserves each occurrence of the other side. Lookup columns depend on the
complete lookup relation and match predicate. Fixing a single preserved row
also fixes the lookup columns used in subsequent joins. If the preserved side is unique
instead, the total matched and unmatched output is bounded by the sum of the
two input sizes.
Each output row of a group or union can determine a unique dimension match.
Decimal SUM and
AVG use the resulting bound and the maximum finite argument magnitude to
check accumulator headroom. One shared rounded division models integral AVG. A
reachable unsafe sum yields UNKNOWN.

For an integral AVG, comparisons in the aggregate's input can bound the
absolute value of every contributor. The proof intersects ordinary integer
inequalities and equalities in a conjunction. Across alternatives on the
same expression it takes the interval containing every alternative. A group
of at most N rows with magnitude at most M has every partial sum within
N × M of zero. If both that product and the count fit in the exact integer
range through 2⁵³, all addition orders and the final rounded division agree.
More generally, if every input is a multiple of the same power of two,
the verifier bounds the integer coefficients after removing that factor.
An integer product retains the factors from both operands, including after
fixed-width wrapping. A sum or difference retains their common factor.
Every proper subtree of an AVG reduction has at most N−1 inputs.
If those sums are exact, the last addition rounds the same total once
in every tree. The final division uses the same non-wrapping Uint64 count.
The conditional AVG check uses the exact integers represented by the converted
binary64 leaves. Divide by the common power of two shared by all nonzero
values. The positive and absolute negative subtotals bound the magnitude of
any partial sum. If only one sign occurs, a proper nonzero subtree omits at
least the smallest magnitude. A maximum proper coefficient through $2^{53}$
therefore suffices. Zero leaves can be erased from the addition tree because
all leaves are finite converted integers and exact cancellation produces
positive zero. They still count toward the denominator. At most two nonzero
leaves need at most one addition.

For a small histogram the checker computes the smallest and largest
attainable rounded sum of every nonempty subbag. Equal converted inputs
share a multiplicity. For each bipartition, monotonicity of rounded
addition makes the two child minima sufficient for the minimum and the
two maxima sufficient for the maximum. Both child reductions can be
realized independently in the corresponding parent. The product of
$(m+1)(m+2)/2$ over nonzero-value multiplicities bounds the work at 8,192
ordered splits. The one-pass subtotal check applies independently of this budget.

For an actual group, only its final mean is observed. Divide both extreme
sums by the same rounded non-NULL count and round to nearest, ties to even.
Equal endpoints establish one binary64 result for every schedule. The
checker uses integer arithmetic in units of $2^{-116}$. Every nonzero
quotient has magnitude at least $2^{-64}$, including when the count rounds
up to $2^{64}$. A SQL predicate and key may bound the available copies
without requiring their presence. That proof checks each feasible subbag
and each feasible number of additional zeros within the group row cap.
If distinct sums can divide by a power-of-two count, the means are distinct.
In both cases the non-NULL count must be below $2^{64}$. A physical group
can borrow the condition only for the same normalized source bag, key set,
integer argument expression and source type as a reported Initial AVG.
Each padded physical aggregate branch must pass that comparison.

The ordinary verifier can apply the same check without an input premise
when SQL supplies a finite set of admissible values and the relational
keys bound the number of copies of each. The bounds on proper sums hold
for every subbag of that envelope, as does the exhaustive subbag check.
Only predicates retained in a grouped key's normalized input give that key
a reusable restriction on its values.
### Three contributors with a repeated value

The [sample deviation rule](rbo_verifier/aggregate_stability.py) accepts
at most three contributors and at most two distinct non-NULL inputs.
After removing a common power of two, the absolute integer coordinates
must be at most $2^{52}$. This makes both pair differences and pair
means exact, including the mean computed by a sequential update. A
mean beyond this range can fail even on two copies of $2^{52}$ and
one copy of $2^{52}+1$.

For a nonconstant triple, write $x,x,y$ for its members and let
$s$ be the rounded square of $x-y$. Write $R$ for binary64 round to
nearest, ties to even. Processing the equal pair first gives a final
second moment of $R(2s/3)$. Starting with a mixed pair gives
$R(s/2+R(s/6))$. Squaring half the difference scales the rounded
square by exactly one quarter. Merging a singleton with a pair gives
the same two cases as a row update. The last mean is unused.

Let $u$ be the spacing in the binade of $2s/3$. Then $s$ is an integer
multiple of $u$. In these units $2s/3$ has fractional part 0, 1/3 or
2/3, at least 1/6 from a rounding midpoint. Rounding $s/6$ introduces
at most $u/8$ of error. At an exact power of two the scaling is exact.
The two second moments therefore agree, as do the final division and
square root. The [generated checks](native_adapter/tests/check_repeated_triples.py)
exercise the argument and both ways its cardinality hypotheses can fail.

### Other aggregate input bounds

Constant-input sample variance additionally needs exact counts and weighted
means when a partial state can feed another merge.
These restrictions come from the query itself and apply only to the rows it
passes to that aggregate.
For AVG of the byte size of a stored string, a signed 32-bit upper bound on
the cell length gives an exact binary64 sum through 4,194,304 input rows.
One more row still gives the same final rounded average in every grouping.
That storage bound also allows direct `Unicode.ToUpper`, `Unicode.ToLower`
and `Unicode.ToTitle` on required or optional Utf8. The wide character
mapping keeps ASCII within ASCII and maps each non-ASCII code point
to at most four bytes. Thus the output uses at most twice the input
byte length. A NULL input returns NULL.
A DataShard scan supplies a 16 MiB per-cell bound, giving an exact byte-length
sum for AVG through 536,870,912 rows. A ColumnShard scan
supplies the signed 32-bit Arrow byte-offset bound. A Project can tighten
these widths using predicates on its input, including equality to a text
literal, an upper bound on the byte count, and a NULL branch with an explicit
fallback. A byte substring also fits its requested length. For disjunctions
the checker can consider up to eight combinations and must establish that
every admitted combination fits before moving a checked concatenation.
Logical integer and Decimal AVG(DISTINCT) reuse the first non-null occurrence
mask per group and argument. Deduplication precedes reduction. DISTINCT on
a partial or final AVG remains unsupported. A padded unordered UnionAll
may carry one matching producer per AVG lane and typed NULL pads on all
other branches. A literal-true optional lift preserves the private state.
The producer determines its source nullability even when the carrier is
optional. The validator checks the complete producer and consumer paths.
The original accumulator headroom and binary64 conditions still apply.
Float/Double/Bool AVG remains unsupported. A counterexample involving the abstract
non-binary64 result carrier still requires runtime replay.

The [logical reduction check](rbo_verifier/logical_reductions.py) can
remove DISTINCT from the signature of a complete Decimal AVG. It needs
an ordinary, stable group with no moved predicates or matched visits.
With at most two contributing rows, either all values are distinct or
all are the same. Grouping by the argument also ensures the latter.
Repeating a single finite value preserves the mean when every addition
fits and the Uint64 count cannot wrap. Repeated copies of one infinity
or NaN return that same value. NULLs contribute to neither state. Even
at two rows, order independence alone would allow a finite sum to
saturate. The [tests](ut/test_logical_congruence.py) check saturation,
special values, per-key limits and three rows with unequal frequencies.

For integer AVG in binary64 mode the same two-row check works even
when converting an individual integer rounds. Two copies of the same
integer give the same finite value. Doubling it and then dividing by
two are exact. An entire self-join result may count rows reserved for
the other group when bounding the observable contributors. A proof
about the group producer alone cannot use that reserve. The legacy
abstract mean gives no identity between one and two contributors.

If a test on a grouping key moves to the consumer, the binary64 check
can instead bound the complete input without that test. Start again
from the product of the individual factor caps. Use only remaining
key equalities and uniqueness to reduce that product to two rows or
fewer. Discard the previous filtered row bound, all assumptions about
downstream use and any filtered sum estimates. Losing uniqueness can
turn two fact rows into three contributions with unequal frequencies.

Grouping by the input to an integer mean does not by itself justify
DISTINCT. Take `x = 3002399751580331`. Three copies have the exact
integer sum `2^53 + 1`. All proper subtotals are exact. The last
addition rounds to `2^53` by ties to even. Dividing by three rounds to
`x - 0.5`. The distinct result is `x`. The [ground replay](rbo_verifier/floating_replay.py)
checks these conversions and the division on the supplied data. The
[search](rbo_verifier/lookup_samples.py) can use three references to
one lookup row, matching each reference through a second join.

### Shared visit order for SOME

Logical SOME uses a shared arbitrary row order for all SOME
arguments in the group. Each argument takes the first non-null member
and returns NULL if there is none, following the Coalesce reduction in
`yql/essentials/mount/lib/yql/aggregate.yqls`. The evaluator enumerates
small permutations and uses bounded symbolic ordinals for larger bags.
The [selector](rbo_verifier/aggregate.py) copies the exact Bool, integer,
temporal, Decimal or text payload. It propagates the largest candidate
bound on Decimal magnitude or byte length. In logical binary64 mode it
can also copy Double bits, preserving the sign of zero and NaN payloads.

An ordinary logical group can also contain COUNT, integer SUM and MIN
or MAX over exact grouping types without DISTINCT or checked unwrapping.
These use every qualifying
occurrence and give the same result under each shared order. In
particular, adding a count cannot give two SOME calls independent choices.

The [bag proof](rbo_verifier/aggregate_stability.py) can compare a logical
SOME as a deterministic selection if every group contains at most one
occurrence. All lanes then observe the same sole row or an empty group.
The [checks](ut/test_logical_reductions.py) include a required unique
key, a nullable unique key that allows repeated NULLs and a changed
tuple payload. A unique key with distinct NULLs alone is insufficient.

The [split SOME proof](rbo_verifier/some_reduction.py) covers a global or
grouped reduction over one scan. It checks the input columns, grouping keys
and total filters, including predicates pushed into the scan. A serial
gather or a hash shuffle on a subset of the grouping keys brings all partial
states of each group to one final task. The [native update](../physical_conversion/kqp_rbo_physical_aggregation_builder.cpp)
keeps the previous state for a required input and uses Coalesce on
optional values. The proof traces direct copies through both phases to
the source column of every returned value. Each order-independent companion
must have the matching partial and final operation, including a final SUM
for partial COUNT. Each group can choose its own order. Concatenating the
orders for disjoint groups gives a visit order for the full input.

* With only required arguments the result is one whole input tuple.
  Any row can be visited first. With one distinct argument, any present
  non-NULL value can be first. On empty input global SOME returns NULL and
  grouping produces no rows.
* With two input occurrences, either they meet locally or their two
  singleton states meet at the gather. In either case both orders are
  possible and the fields share the same order.
* With three occurrences, put (0, NULL) and (1, 1) on one task and
  (2, 2) on another. A logical visit in order 0, 2, 1 can return (0, 2).
  One partial per task cannot produce that pair. The capture leaves
  intermediate flush timing open. The checker declines to infer a
  concrete engine mismatch or equivalence from this schedule. It can
  report a separate proof with a two-row cap on just the affected table.
  The [permutation tests](ut/test_logical_reductions.py) exercise the
  boundary independently of SMT.

For integer `STDDEV_SAMP`, the physical congruence proof admits at most two
contributing rows per group. With two present inputs, the sequential and
two-singleton Welford reductions square the same rounded difference up to
sign, divide by two, and finish with count two. No converted integer, difference
or square can overflow binary64. The merged mean does not enter the final
square root. The empty and singleton cases use the same initialization and
finish on both sides. This is an IEEE round-to-nearest-even argument in the
structural proof. The reference row encoding still treats binary64 arithmetic
as shared uninterpreted primitives. At three inputs even the integers 0, 1
and 3 can yield different rounded sample deviations.

For a logical `STDDEV_SAMPLE(DISTINCT v)` the [row evaluator](rbo_verifier/aggregate_evaluation.py)
selects the first present non-NULL occurrence of each integer in each
group, before conversion to Double. This order matters. The distinct
Int64 values 2⁵³ and 2⁵³+1 convert to the same Double. Together they
give zero deviation. A single surviving value would give NaN.
An all-NULL group remains present with a NULL result. The admitted
aggregate has a single trait and no physical stages.

The [bag proof](rbo_verifier/aggregate_inputs.py) can compare that
aggregate with an ordinary deviation over a key-only group on exactly
the outer keys and `v`. An extra key could preserve two copies of one
value. The signature retains DISTINCT and rechecks order independence
on the surviving integers. For a finite domain the proof considers
at most one copy of each raw integer. For a conditional proof the
histogram uses the same rule in both directions. A limit on the size
of a deduplicated group cannot bound its original input. The
[regressions](ut/test_integral_variance.py) exercise each of these checks.

A self-join can further restrict the groups that contribute to its output.
When both sides read the same grouped bag and require distinct integer values
of one grouping key, a returned pair consumes at least one source row in each
group. If a strict predicate in each arm also rules out a singleton, each
partner needs at least two rows. For example, a singleton sample deviation
is NULL or NaN, and neither passes an ordinary `> 0` filter. Under a total
input bound of four, every returned pair in that case consists of two
two-row groups. A larger group leaves too few rows for its partner.
The verifier traces aliases, comparisons and both alternatives of a CASE,
checks the source for row-local operations, and uses predicates below row
selection. This argument tightens the contributor bound only while proving
the final observation. [Implementation](rbo_verifier/group_cardinality.py)

### Scalar timing and complete results

For a physical endpoint the [broadcast check](rbo_verifier/physical_scalar.py)
can establish **required** evaluation of a particular checked value.
The [native adapter](native_adapter/lower.py) retains the captured
`use_block_hash_join` selection in memory. Semantic v1 JSON lacks this
evidence. The proof checks a keyed left join or a keyless block Cross
at a buffered result. Both require a Map input on the left and a
Broadcast on the right. A Cross with a residual filter lowers to a
keyless inner join. Here the residual must directly compare a probe
column with the checked value from the build. The result can use direct
copies, a column comparison and a complete sort followed by Merge.
The verifier traces live output columns through each copy. A dead
checked column or a different join route prevents this inference.

1. [Stage assignment](../rules/assign_stages.cpp) gives this keyed
   Map/Broadcast pair to MapJoin and uses the same route for Cross.
   The [join builder](../physical_conversion/kqp_rbo_physical_join_builder.cpp)
   selects the block implementation with a right build. ReverseBlockJoin
   uses a different route. The [default build side](../../../../../library/yql/dq/comp_nodes/dq_block_hash_join_settings.h)
   is right.
2. The [block join](../../../../../library/yql/dq/comp_nodes/dq_block_hash_join.cpp)
   uses [THybridHashJoin](../../../../../library/yql/dq/comp_nodes/dq_join_common.h).
   This also holds for grid mode with no join keys.
   On the first fetch it enters `FetchingBuild`. It must reach the end of
   that stream before probing. An empty probe cannot suppress a checked
   value sent by the build stage.
3. [Projection evaluation](rbo_verifier/project_evaluation.py) tests the required
   Uint64 count on each present routed input in its own outcome. A count
   above one contributes a query error. Every other guard retains its own
   totality obligation. The buffered comparison includes errors from all
   result slots. The diagnostic search can still inspect the guard itself.

A result `LIMIT K OFFSET S` with positive K must request at least one
row or end of stream. Both [Take](../../../../../../yql/essentials/minikql/comp_nodes/mkql_take.cpp)
and [block Take](../../../../../../yql/essentials/minikql/comp_nodes/mkql_block_skiptake.cpp)
fetch upstream on that request. Skip can only increase the demand.
The verifier requires a local cap of K + S within Uint64, with no
local offset. It recognizes a matching TopSort and Merge or a local
Take and serial UnionAll. An additional global Take below Skip must
match the same cap. Even if UnionAll reads just one join task, the
[broadcast producer](../../../../../library/yql/dq/runtime/dq_output_consumer.cpp)
sends every build row to that task. Its first fetch therefore requires
the entire checked build. This argument says nothing about the unused
probe rows. A zero limit can finish without requesting any input.

If a full endpoint exceeds the explicit row budget and has this build
shape, the [driver](rbo_verifier/driver.py) can retry the **complete** comparison
with at most two rows per table. All narrower table caps and input
constraints remain in force. Only a decoded counterexample can establish
the larger verdict. A proof with an extra premise such as a single-row
scalar body does not discharge the unrestricted comparison, so the
witness search runs even if such a proof exists. If it finds no witness,
the original diagnostic or construction limit stands. The
[regression test](native_adapter/tests/test_keyed_scalar.py) reverses a sort with
OFFSET 2, which first changes a scalar result at three rows.

There is a second way to prove demand on a native block join. The
[physical scalar check](rbo_verifier/physical_scalar.py) starts at a
positive final LIMIT over Merge. The local TopSorts must match the
requested prefix including any offset, and the Merge order.
The proof follows the data needed for a
successful result.

1. The first request to [Merge](../../../../../library/yql/dq/runtime/dq_input_producer.cpp)
   needs a head row or end of stream from every producer. Both the row
   and block implementations initialize every input before choosing the
   minimum. A [TopSort](../../../../../../yql/essentials/minikql/comp_nodes/mkql_block_top.cpp)
   with a positive count consumes its input before returning a head or
   reporting end of stream. LIMIT zero would invalidate this argument.
2. Follow complete consumption backwards through projections, comparison
   filters and aggregates. At a join require the native implementation bit
   and direct routed input ports. A fully consumed [block join](../../../../../library/yql/dq/comp_nodes/dq_join_common.h)
   finishes both streams. Even when all build buckets are empty, the
   transition out of `BuildingInMemoryTable` enters `Probing`. On that
   path the join calls `Probe.FetchRow()` until the stream ends. This
   holds whichever side builds the hash table.
3. A checked column sent from a single-output stage directly into a join
   key or comparison is live. Reading the stream requires evaluating its
   count check for every present row. Several checks may qualify. If one
   fails, the whole buffered result fails, even if execution then cancels
   another read. Other limits, windows and missing implementation evidence
   stop the backward traversal.

The CLI can try two rows in the lookup sources with other tables empty.
The [explicit evaluator](rbo_verifier/bundle.py) checks every result slot
on this shared input, respecting the original constraints. Only a decoded
counterexample ends the search. Otherwise the ordinary comparison runs.

For logical pairs, [the ordinary verifier](rbo_verifier/verify.py)
recognizes a checked COUNT/MIN lookup on the right of a left join.
[The trace](rbo_verifier/logical_scalar.py) follows direct copies,
including simultaneous renames of the two comparison operands. It
tests the count on the actual joined row. A padded row contributes no
failure. A matched count above one forces an error in two cases.

* A filter directly compares the checked field with a probe value that
  is present on that row. A NULL probe may bypass the comparison.
* The checked field reaches the complete result through copies and full sorts.
  Even a NULL payload must pass the check to be returned.
  At each projection, follow visible direct copies individually. For
  example, returning both `s` and `f(id)` requires reading `s`. Returning
  only `IF(TRUE, id, s)` gives no such guarantee. Structural comparison
  still stops at a projection that computes any expression beyond copies
  and literals.

For a literal positive LIMIT on a returned lookup, inspect the
[original page](rbo_verifier/logical_scalar.py) even when the comparison
removed a common sort and limit. Track only a visible direct copy of
the checked field through projections. The [row check](rbo_verifier/relation.py)
marks each joined row whose non-NULL count exceeds one. A padded row is safe.

* With no known order, the page can avoid all marked rows if they fit in
  the skipped prefix or if enough unmarked rows exist to fill the page.
* For a direct sort on integer probe columns, count the rows strictly
  before a group of tied keys and those through the end of that group.
  This fixes the interval occupied by the group. A marked row must reach
  the page if its group has more marked rows than positions outside the
  page. This allows every tie permutation. An unknown order, a sort
  on the checked value or an excessive pair count uses the first rule.

Keep the exclusion if any successful join outcome can avoid the error.
For a Take with offset S and count N directly above a TopSort of K rows,
the visible interval in the full order ends at min(S + N, K). Only use
this rule if K exceeds S. It requires the same adjacency in the original
plan even when the comparison removes both operators.
An outer Take without an offset may wrap that page. If its literal count
covers the entire positive inner Take, the outer cap retains every possible
result. Look through that cap and any plain copies when checking demand.
The verifier still compares both original slices for result equality.

A chain of private unordered Takes has a different rule for successful
results. Each step permits every subbag of the specified size. Translate
the requested interval back through each skip and cap, then compare the
complete bags for equal intervals. Every selection of occurrences can be
extended to a larger subbag at the preceding step, even with duplicates.
The [page proof](rbo_verifier/terminal_order.py) checks that the original
input has no order, even when the result observer ignores order. It only
uses the uncapped comparison to prove equality. It checks scalar failures
on the original pages, and a difference between the uncapped bags cannot
serve as a counterexample.

For a common positive sorted prefix with no offset, a
[keyed lookup proof](rbo_verifier/keyed_scalar.py)
can show that both complete bags of attached counts fit in the prefix.
It still has to prove that every failing group reaches a probe and that
the counts and successful values agree. This checks the multiplicity
of the probes at the requested bound, even for a much larger lookup table.

For a short sorted page, [page support](rbo_verifier/keyed_scalar.py)
can reduce the unused-failure question to a smaller database. Suppose
a group fails but some allowed page avoids every failing row. Keep two
derivations in that group. Also keep a derivation of each probe through
the end of the chosen page, including every skipped row. For each table,
the sum of twice its lookup support and the end position times its probe
support suffices. The [row support argument](#bounding-the-rows-needed-for-an-unread-global-scalar)
ensures that deleting other rows cannot create a new probe or increase
a surviving group's count.

The left join must match the complete, exactly typed group key. It
then emits one row per probe even when a match disappears. The order
uses only integer fields of the probe, so changing a lookup payload
cannot change the order. Reuse the same choices at ties. The retained
prefix still fills the same positions and the selected rows are still
safe. This also covers a short or empty page. The converse needs no
construction because a smaller database is allowed at the larger bound.
Just keeping the failing group would be unsound. A safe row preceding
it can make the difference between reading it and skipping it.

The current search uses this argument for shared inputs with up to six
required slots per probe table. For larger pages or independent inputs,
a [reduced guard check](rbo_verifier/logical_scalar.py)
can exclude *all* multiple-row groups at a returned lookup. Two
derivations in one group suffice to exhibit a producer failure.
No inference about the result page depends on their positions.
The verifier checks the exact side, node and kind of each exclusion
before accepting this reduction. An unused-group check cannot stand
in for the producer check. Every reduction retains the proofs of
count headroom and equality on the admitted domain at the original bound.
When the lookup joins a distinct invocation domain to a table, the
[restriction search](rbo_verifier/scalar_lookup.py) may try uniqueness
on the table's matching key. Only a fresh proof of the complete pair
can report this restriction.

If every successful join outcome requires a failing check, the query
fails under both producer and consumer timing. Otherwise a possible
producer failure still blocks a proof. A plain unlimited integer sort
feeding only count or extrema through private copies or a lateral lookup
can be omitted because those reductions observe only the bag.

The [scalar error test](native_adapter/tests/test_keyed_scalar.py)
derives the expected error and the remaining exclusion directly from
pairs of base rows with equal keys. It checks both predicates with Z3
on three symbolic rows per table. This permits an unused failing group
beside a successful lookup. The test varies NULL matching, probe filters,
the presence of a key domain and the use of the checked value. The
[generated cases](native_adapter/tests/check_keyed_scalar.py) also check
the decoded witnesses against the original SQL predicates in Python.

For `logical_global_scalar_congruence`, inspect the
[use of the checked field](rbo_verifier/global_scalar.py) and the original
terminal operators. A global COUNT/MIN emits one row even for an empty
lookup. Every copy in the product refers to the same checked value.
Returning even one copy forces the check. A direct comparison against
a non-NULL operand also forces it. The comparison can be a
filter over a cross product, the sole inner join predicate or its only
equality key. A comparison with a literal can move into the scalar
input of the product. Inside a [Boolean filter](rbo_verifier/logical_scalar.py),
one probe must both force the scalar test and supply any required
non-NULL comparison operand. The verifier follows direct
aliases. It rejects streaming and zero limits. A complete sort
and a positive TopSort read their entire input and keep at least one
copy on nonempty input. Key-only grouping also preserves nonemptiness.
The verifier follows each visible DISTINCT alias back to its input key.
A hidden column cannot establish a returned use.

A positive literal LIMIT with OFFSET over a full sort or a TopSort
whose cap exceeds the offset has two cases.
For a comparison below the sort, all candidates must be tested even
when the page is empty. For a returned value, every copy carries the
same checked scalar. The page must read it exactly when the number of
probe rows exceeds the offset. This test is independent of tie order.
The [page check](rbo_verifier/global_scalar.py) disallows intervening
duplicate elimination with a positive offset and any further slice.
It recovers the offset from the original plan even when comparing
the inputs of a common sort as bags.

1. Compare the full lookup bags. Check that the deterministic probe
   multiplicities match, or that removing one filter on the checked side
   restores the original probe multiplicities for a scalar comparison.
   In the latter case every surviving probe still invokes the raw scalar.
   A failing count without a required read remains excluded. Both filters
   stay in the comparison of successful results.
   Prove that COUNT includes every row and fits in Uint64. A raw scalar
   fails when there is a probe and the lookup has more than one row.
2. For each checked scalar, prove a failing lookup implies a required
   read. A constant row or a scan admitting the contributing lookup rows
   guarantees a probe. When a comparison has additional conditions,
   the row evaluator tests them together on each probe using SQL
   three-valued logic. The existence of a probe alone no longer suffices.
   It keeps an exclusion for a failing count without such a read. Only
   the guarded proof can use this exclusion, and the solver must check it.
3. Compare successful bags with the checks removed. With a probe, MIN
   gives the scalar value on every success. Without one, the product
   produces no rows. This step compares all observed fields and
   predicates, including the values omitted from the demand proof.

The [tests](native_adapter/tests/test_scalar_demand.py) remove duplicate
lookup rows before counting. Two equal rows then give success instead
of an error when a probe is present. With no probes, a producer could
still check the count eagerly, so the verifier keeps `UNKNOWN`.

For `logical_keyed_scalar_congruence`, review the two obligations in
[keyed_scalar.py](rbo_verifier/keyed_scalar.py) separately.

1. **Successful values.** Use DISTINCT parameter tuples from a repeatable
   probe and expand the correlated body over those tuples. COUNT must
   include a row with a NULL payload and fit in Uint64 for each group.
   MIN returns the sole value on success. A left join restores the NULL
   for an empty invocation and each original probe occurrence. Compare
   the complete result bags with the cardinality check removed.
2. **Errors.** Compare counts attached to each probe before any filter
   testing the value. Equal bags agree on the existence of a count above
   one. A strict proof also traces each attachment key through copies,
   filters and grouping keys to the same probe domain. It checks NULL
   matching and requires a filter that must read the value or a
   value returned directly to the caller. This rules out a
   failing producer with no consumer. An independent filter may move
   before the invocation only when any body row implies it. The skipped
   invocations are then empty.

Both proofs and the row evaluator use [the same read test](rbo_verifier/logical_scalar.py).
Trace direct aliases simultaneously. Keep enclosing `NOT` operators
when testing which rows a filter accepts. Ordinary comparisons
require a present operand opposite the scalar, including a non-NULL
literal. A NULL test on a nullable checked value must read its NULL flag.
So must a NULL-safe comparison with a NULL operand. Check nullability
**before** the left join. If only join padding can introduce NULL, the
match flag alone can answer those tests. A keyless MIN always has an
optional result. For a computed operand opposite the scalar, test the
presence of the whole expression. A remainder can be NULL even with two
present inputs.

For a Boolean filter, [read_conditions](rbo_verifier/logical_scalar.py)
first follows a single occurrence of the checked field through the
expression. A checked Bool can be the predicate itself. In that case
the decision already needs the value, even without a comparison.
Each sibling must be a total expression of probe fields and fixed
parameters. Direct aliases follow the same projections as the comparison.
At AND, every sibling must be TRUE. At OR, every sibling must be FALSE.
These values leave the operator's result equal to its remaining operand
for all three SQL truth values. NOT needs its operand as well. A NULL
sibling fails the check even after negation. This is a sufficient test
independent of the order of evaluation.

For an IF arm, require the condition to select that arm. A NULL
condition in a nullable MiniKQL If selects neither arm. For a checked
comparison in the condition itself, require opposite, present Boolean
results in the two arms. Then the filter needs the decision. For
COALESCE, a read in the fallback requires the first argument to be
absent. A read in the first argument requires an identity handler
that returns the present payload unchanged. Never move a condition
out of a lambda that binds the payload. A repeated use of the checked
field or an unrecognized operator on the path stops this argument.

For a checked Bool, the row evaluator has a second test. Hold the probe
row and parameters fixed and evaluate the complete predicate with the
checked field set to TRUE and then FALSE. Every occurrence uses the
same value. All other columns must come from the probe, and the
predicate must pass the total expression check. A computation that
skips the checked field entirely has the same inputs in both evaluations,
so it must make the same decision. If acceptance changes, the read is
necessary. The two valuations test dependence on the field. They do
not replace any value in the comparison of successful results.

For example, `WHERE flag OR flag` must read the flag. In contrast,
both present values satisfy `WHERE flag OR NOT flag`. That test alone
cannot establish a required read. A filter accepts TRUE and rejects
both FALSE and NULL, so `IF(flag, TRUE, NULL)` and its negation have
different read obligations. The [tests](native_adapter/tests/test_scalar_demand.py)
exercise repeated uses, aliases and negation. A conditional read still
requires the solver to rule out every unused failure.

For a checked integer, [ScalarDecision](rbo_verifier/scalar_decision.py)
can use the same test. Compare acceptance at zero with acceptance at one,
the endpoints of the type and a candidate aimed at a comparison boundary.
For example, for `x + p = q`, try `q - p` wrapped to the width of `x`.
The candidate can depend on the probe and parameters. It introduces no
free choice under a negated error condition. Arithmetic used to choose a
candidate need only produce a legal value. The ordinary typed evaluator
must establish a difference on the **complete** predicate. For example,
halving 3 supplies a candidate for `2 * x = 3`, but no integer can pass
that filter. If no candidate changes acceptance, this test establishes
nothing. Tracing through a projection substitutes aliases simultaneously
and expands at most one layer of total integer operations on simple inputs.

The same [filter test](rbo_verifier/scalar_decision.py) accepts ordinary
UTC dates and times, Decimal, String and Utf8. It tries a bounded number
of present inputs per filter. A nearby literal can suggest a date in
the legal storage range, a scaled integer inside the declared precision,
or a concrete text spelling. For a comparison with a formatted date,
parsing an ISO string only proposes a day. The original formatter and
the complete comparison must still show that acceptance changes. The
test never uses an arbitrary SMT rank as a string or introduces a free
variable to pick a value. Out-of-range casts can produce NULL, which
may leave both choices rejected by WHERE.

An optimizer can filter a checked lookup before an inner join, as in
`WHERE scalar BETWEEN 8 AND 23`. A group with two zeros fails the
cardinality check even though its minimum would fail the filter.
[filtered_lookup](rbo_verifier/logical_scalar.py) therefore tests demand
on the original probes joined to the groups **before** filtering. It
requires an unordered result containing only probe fields, a private
lookup, copied group keys, a TRUE join residual and a total filter on
the checked field alone. At least one strict comparison must reject
a NULL-padded row. A negated strict comparison works as well because
`NOT UNKNOWN` stays unknown. Under those conditions, attaching the groups by left
join and then applying the filter preserves the successful bag. A match
tests the same value and an unmatched probe contributes no row.

An extra ordinary inner join key `probe.x = checked.value` can encode
the same test. Separate **one** such key from the nonempty list of
parameter matches. Require identical exact types, ordinary equality
and no other computation or use of the checked fields. Match probes
on all remaining keys before testing the value. In particular a group
of two zeros must still fail when `x = 1`. A read of the value is
necessary only when a possible value could match. Testing `x = x`
excludes both NULL and Decimal NaN. A null-safe key is ineligible
because it can accept a padded NULL. Under the explicit consumer
timing hypothesis every parameter match is checked before the value
test, even for an ineligible probe value. The ordinary proof makes
no such timing assumption.

[The guarded comparison](rbo_verifier/keyed_scalar.py) uses that form to
compare attached counts and successful bags and bound the required rows.
The ordinary evaluator still runs the original plan. A failing group
with no mandatory read still requires an exclusion check.

All conditions must hold on the same row. With a grouped lookup, that
very row must match a failing count. For example, the predicate
`a = 1 OR (a > 0 AND a > scalar)` forces a read on a row with `a = 2`.
Two rows with `a = 1` and `a = 0` cannot supply that read between them.
The [symbolic tests](native_adapter/tests/test_keyed_scalar.py) compare
the error and the unused-count exclusion separately with the conditions
on the original base rows. The successful-value proof still compares
the complete predicates.

An ordinary comparison needs evidence of presence only for groups that could fail.
Each group has a contributing row from the parameter domain. Trace the
domain fields through copies and grouping keys, retaining evidence from
mandatory filter conjuncts. A successful ordinary comparison requires
both direct operands to be present. An `IS NOT NULL` test also establishes
presence. A null-safe equality or a test of another column cannot supply
this evidence. The same probe occurrence must supply every attachment
key and the operand. A nullable integer, text, Boolean or temporal key
can use ordinary equality if the corresponding produced field is always
present. A Decimal key additionally requires identity equality. Even
a required field can contain NaN, which ordinary scalar equality cannot
match to its own copy. A packed key can reattach a present NaN. Only a
null-equal key can reattach NULL. Keep the comparison in the original
body unchanged.

The [type check](rbo_verifier/types.py) admits keys with exact grouping
and payloads whose singleton MIN preserves the stored value. A complete
tuple of grouping keys fixes at most one domain row, including when a
field is NULL or Decimal NaN. Thus joining that domain to an input of
`n` rows contributes at most `n` candidates **per tuple**. This bound
does not require SQL equality to be reflexive. With a subset of the
keys, several domain rows may still contribute. The
[controls](native_adapter/tests/test_keyed_scalar.py) distinguish a bound
of 7 for a full key from 49 for a prefix of that key.

For a sorted prefix, check both original roots before removing the
common order and limit. A positive TopSort or a positive Take over a
sort must read all qualifying rows. A filter directly below that sort
must therefore test every input, including a key outside the prefix.
The [demand check](rbo_verifier/logical_scalar.py) follows simple copies
and literals, and rejects streaming, zero and cardinality-checking limits.
It admits one literal offset over a complete sort or a TopSort covering
the first requested position. The interval must be nonempty and both
ends must fit in Uint64. Skipping rows still
requires reading the sorted input, even if the page is empty. A scalar
used only in the output may never be read for a discarded row. Neither
the structural proof nor explicit row SMT assumes that such a read
occurred. When reporting an unconsumed error, the large-bound diagnostic
rechecks the order and both interval endpoints on the original plans.

#### Keeping every unresolved scalar guard

For `logical_guarded_congruence`, retain the exclusions. Each
[`ScalarGuard`](rbo_verifier/outcomes.py) identifies a side, a logical
producer when one exists, and a single remaining condition. Physical
and nested checks have no independent logical producer. They cannot
justify a reduction in the input bound.

`producer_count` excludes every failing group. In this case only,
the verifier can follow the count through the left join even when a
conditional filter may skip the checked value. All counts are safe
on the admitted inputs. The complete predicate still has to agree
under the successful-value proof. `unprobed_group` records a mandatory
probe error separately and excludes failures that no probe demands.
`unread_page` excludes failures that a permissible page can omit.
[`GuardReduction.covers`](rbo_verifier/logical_scalar.py) requires exactly
one exclusion per certified site with the same side, node and condition.
On admitted inputs all three rules
therefore agree with testing the attached counts. The count comparison
can include extra probes discarded by a filter when it leaves the
producer unchanged. If all producer counts pass, no additional probe
can fail. Otherwise a retained probe must already force an error, and
the larger set still includes it. Only the existence of a failure
matters here. Successful result bags use the original filtered input.
The [large-bound diagnostic](rbo_verifier/guard_probe.py) repeats the
algebra at the requested bound, including capacity checks. A small SAT
example establishes a reachable exclusion. The diagnostic alone cannot
establish safety above two rows.

#### Bounding the rows needed for an unread global scalar

The [global scalar rule](rbo_verifier/global_scalar.py) can establish a
cutoff for one remaining question. Can a checked lookup produce at least
two rows without any probe having to read the scalar?

1. Prove successful results, coverage of the checked probes and matching
   lookup values at the requested bound. Check the original observation,
   any sort and slice, and that COUNT cannot reach 2⁶⁴.
2. Require a closed, deterministic lookup and probe made only of scans
   without limits, the constant empty tuple, total maps, filters, inner
   joins, cross joins, UNION ALL and key-only groups. Given an unread
   failure, trace two lookup rows back
   to source occurrences. For each group, keep one input with that key.
   The [aggregate checks](rbo_verifier/aggregate_types.py) require DISTINCT aliases to cover
   the full key and exclude Double and opaque keys. Every retained key
   survives, including NULL, and deleting rows cannot introduce a key.
   This argument applies recursively. A later projection can make two
   groups look identical, so retain both occurrences even if the lookup
   values coincide. Keep the parameters and delete all other rows.
   The probe can lose rows, but cannot gain a row or change a NULL
   operand into a present one. Every probe condition on a surviving
   row sees the same values. If the probe had too few rows to reach
   the global scalar's page, the smaller probe still does. This last
   argument would fail for a keyed lookup, where deleting a safe row
   can expose a failing group. Keys, dependencies and the supported
   input upper bounds still hold.
3. Bound the number of source rows needed for one lookup occurrence,
   separately for each base table. A scan needs one occurrence of its
   base table, including when it reads an index. A join needs both input
   occurrences, so add their counts, including both ports of a shared
   input. A UNION ALL occurrence comes from one arm, so take the maximum
   over arms for each table. A filter, map or key-only group needs one
   input occurrence. The constant empty tuple needs none.
4. [Evaluate](rbo_verifier/verify.py) at twice the largest such count
   for any checked lookup, with a minimum of two and preserving smaller
   input caps. The two retained derivations can overlap. They still
   produce both lookup occurrences, including two copies of a row in
   different UNION ALL arms. The bound covers a disjunction of unread
   failures because a single failure at any site suffices.
   Require exactly one matched exclusion per expected site
   and no other exclusion. Only UNSAT proves that every failing count is
   read. A reachable unread failure still leaves the verdict unknown.

For example, a probe may skip a single primary key. Two lookup rows
from the same table force at least one read. Dropping uniqueness or
skipping two keys breaks this argument. The
[controls](native_adapter/tests/test_scalar_demand.py) also change a
predicate to check that ordinary result differences remain observable.

The [self-join example](BENCHMARK_COVERAGE.md#joined-scalar-lookups)
needs four rows from one table. Deleting any one of them can hide
the failing count. Outer joins and anti joins are excluded because
deleting a match can introduce a probe. A nontrivial aggregate can
change its output value when one of its input rows disappears.

#### Unread groups in a correlated scalar

The [keyed rule](rbo_verifier/keyed_scalar.py) applies the same
source bound to one group in a checked COUNT/MIN lookup. Before
reducing the rows, it proves equality of the successful result bags
and agreement on failures at probes for the requested bound. It
checks COUNT headroom at that bound too. This leaves only the
possibility that a group fails and no failing group is read.

Keep two input occurrences from one failing group, with both of their
derivations. The group still fails because COUNT includes every row.
Other groups can disappear or shrink. The left join must match only
on direct copies of group keys, with no residual predicate. Otherwise
a changing MIN or COUNT could introduce a match. Every probe that
survives deletion keeps its key, operands and the truth value of each
independent probe condition. Consequently every failing read in the smaller
database would also have occurred in the original one.

When a cross product takes its left input from a key-only group, trace
the COUNT keys back through filters and direct copies. If they fix every
left key, the two occurrences must use the same left tuple. One source
derivation keeps that tuple. Both right derivations are still necessary.
For a scan on each side of a self-join this needs at most three rows.
Keeping just two could lose the only probe that supplied the key.
With a partial key the two left tuples can differ, so the verifier
keeps both derivations on each side.

The evaluator must identify exactly the same checked sites as the
proof and exclude all unread failures there. A satisfiable exclusion
leaves the comparison inconclusive. The [four-row control](native_adapter/tests/test_keyed_scalar.py)
shows why retaining just two base rows for a self-join would be unsafe.

The [bag comparison](rbo_verifier/logical_congruence.py) can normalize
MIN over separate duplicate elimination to MIN(DISTINCT value). A
neighboring COUNT can prevent the same normalization on the other side.
If the normalized signatures differ, the verifier can also compare the
original grouping layers. Each attempt must match the complete result.

#### Several scalars in one result row

The [returned scalar proof](rbo_verifier/returned_scalars.py) compares a
projection of scalar calls with a chain of COUNT/MIN lookups. Each call
and each check must reach a visible column through direct copies. A
global aggregate contributes one row under a cross join. A left join
must cover the complete grouping key with exact comparisons. It then
contributes one match or one padded row per probe. A terminal page
could discard the only failing match, so check the original limits
before stripping a common sort.

On success, compare all ordinary output fields together with each scalar.
Equal projections alone can lose correlations. For example, swapping
two values between customers can preserve the bag of values. Require
the ordinary fields in the original result to include either every
correlation parameter or a complete unique key of the probe scan.
Nullable keys with NULLs distinct do not establish uniqueness here.
On each fixed database, the ordinary tuple now determines the original
scalar result. Each projected equality fixes its value for every copy of
that tuple on the other side. This proves the joint bag with multiplicity.

To isolate a call, remove only other cardinality-preserving attachments
and direct copies of their outputs. Track those missing fields through
each operator. A DISTINCT domain may ignore a removed column but cannot
use it as a key. Reject dependencies on a removed lookup and validate
each new plan. The single-lookup proofs compare successful results and
the existence of a cardinality failure at the full requested bound.

The explicit evaluator separately tests every original join for an
unavoidable failing count. Each joined probe must survive to the visible
result. If any count failure is mandatory, the entire result fails,
even if another check can be skipped. Otherwise retain all possible
producer failures as exclusions.

For a reduced proof require a deletion argument for **every** lookup.
An exclusion has one failing producer and no mandatory failure.
Keep two derivations from that producer. Deletion can only shrink
the probe bag and the matching counts, so it cannot make a different
check mandatory. The largest individual support bound suffices.
Recheck the complete set of guard sites and their sides before using
the reduction. The [tests](native_adapter/tests/test_returned_scalars.py)
cover a hidden key, changed matches, swapped outputs, an unused failure
beside a mandatory one, and count overflow.

#### Multiple returned scalars in a physical plan

The [endpoint proof](rbo_verifier/returned_scalars.py) checks evaluation
and data placement separately. First, trace visible direct copies from
the buffered result through left joins and Cartesian products. Every
join on a path must use the [native block implementation](#scalar-timing-and-complete-results)
and read two direct, single-output producers. To finish successfully it
must finish both inputs, even if the build is empty. Map and Broadcast,
or HashShuffle and Map on a left join, deliver all producer rows to
the consuming tasks. A checked column sent directly to the join and
returned by the query therefore needs its count check on every row.
A limit or missing implementation evidence breaks this argument.

Second, [fold the routing](rbo_verifier/physical_folding.py). After
a final group, a projection in the same task may add the check. The
Map edge preserves the partition only for keys copied unchanged from
the group. Recheck that the two hash functions, key representations
and join equalities agree. Only after folding may the proof swap the
inputs of a Cartesian product in an unordered result. The ordinary
single-lookup proofs must still account for every returned value and
every possible failure.

For a [lookup on the probe table](rbo_verifier/keyed_scalar.py), each
nonempty group has a contributing row. An unfiltered, unlimited probe
scan must contain that same row. Trace every key through copies to the
same base column, then check self-equality and NULL handling as for a
group drawn from the probe domain. A filtered probe may omit every
contributor to a failing group. In that case the verifier can search
for an error on the complete physical plan.

#### Matching visits after scalar inlining

The [global scalar proof](rbo_verifier/global_scalar.py) can compare
the order of rows that reach a reduction when bag equality alone would
require an arithmetic bound. First account for every cardinality error
separately. On successful inputs the [guarded comparison](rbo_verifier/global_scalar.py)
can replace a scalar lookup by a global MIN over its zero or one row.
The result is NULL on an empty lookup or a single NULL.

Require all calls to be independent of the probe and used at one
filter with a total predicate. For each MIN, check that its input is
closed, total and deterministic as a bag and that the row count fits
Uint64. Construct the same MIN with a COUNT of a required literal so
that a NULL lookup row also counts. The keyless group always emits
one row. Crossing it into the filter's input therefore extends each
probe exactly once, in place. Apply the original predicate and keep
only the fields visible before adding the scalar bindings.

Revalidate that plan, [check join order](rbo_verifier/ordered_joins.py)
and [compare the complete graphs](rbo_verifier/projection_congruence.py),
preserving every aggregate trait. This checks the lookup computations,
the position of each scalar in the predicate and all downstream uses.
The same input visits allow the same partial sums and merges even when
different orders could overflow. A reachable unused count exclusion
still leaves the verdict open. The [tests](ut/test_physical_congruence.py)
cover a changed SUM argument, a missing guard and the COUNT limit.

#### Checking join order under a scalar filter

The proof compares each private chain of inner and cross joins as a
product with the input ports in their original order. Collect ordinary
same-type integer and string key equalities, residual predicates and
adjacent filters. A tuple survives exactly when all these tests are
TRUE. Match the total conjuncts after resolving aliases and port
identities. Keep each UNION ALL arm and DISTINCT in its original
position. No filter crosses a projection or a group in this construction.

Check the [join traversal](rbo_verifier/join_traversal.py) on both
original graphs before attaching scalar values or moving predicates.
The product proof requires left-first enumeration of surviving tuples.

* **Delayed cross products.** A scalar call on a filter disables
  factoring. Inlining can enable it. The [scheduler](rbo_verifier/cross_schedule.py)
  checks the direct equalities of that filter in their original nesting.
  A lookup on the right takes precedence. If the first two factors
  switch places, require the second to emit at most one row. A later
  lookup can move forward only when a prefix already fixes its entire
  key. The evaluator verifies the actual scan rows and keeps that prefix
  as the outer loop, even if a different propagated key would also allow
  a lookup in reverse.
* **Compact inner joins.** Trace the unique key of each input through
  scans, groups, filters and projections. UNION ALL clears the key.
  A compact lookup into the right input preserves the left key. A
  lookup into the left input would instead visit right rows first.
  Decline that case and any unresolved direction.

For example, consider one positive and one negative amount in key
order. A second table repeats the positive key eleven times after
one negative key. The two traversals can add the negative amount last
or first. For scaled coefficients ±(10³⁴ − 1), a sequential Decimal
sum overflows in the first order and stays finite in the second.
The [order tests](ut/test_scalar_visits.py) use Z3 to check the actual
streams and require the structural proof to decline both kinds of
reversal. A difference between two chosen traversals alone cannot
establish that the native plans have different sets of results.

#### Comparing join visits across projections

The [projection proof](rbo_verifier/projection_congruence.py) can erase a
map that copies a column. That map can hide a direct scan from the row
evaluator. For each join whose order can reach a consumer, compare the
traversals at the same graph site with key propagation both off and on.
A reference outer join emits matches before misses. A compact lookup
can interleave the two. The proof retains this distinction even when
both joins use the same driving side. It can ignore order if
[every use observes only a bag](rbo_verifier/subquery_rules.py).

For example, copying a unique key as both `x` and `y` can leave `y` as
the recorded key while the join uses `x`. The [key check](rbo_verifier/keys.py)
follows each missing component back through exact copies and requires
the same producer, column and path through join ports. Two occurrences
of a self-join stay distinct. The row evaluator additionally requires a
fixed alias carrying the identical value object, including its NULL bit,
on every input row. This inference is confined to logical joins.

#### Checking proposed scalar lookup restrictions

The [lookup analysis](rbo_verifier/scalar_lookup.py) proposes sufficient
restrictions from checked groups on both sides. A witness can identify
a failing group but cannot establish what happens on other inputs.
The [restricted proof](rbo_verifier/restricted_proof.py) therefore starts
from the original pair and observation. It rechecks every native boundary
at the proposed limits, including assigned joins. It accepts a structural
proof only with a discharged mismatch, no remaining exclusions and a
successful verifier result. The ordinary verdict and example survive
even if this extra check fails. The proposed key, table cap or dependency
is a premise of the nested proof only. The reported replay arguments must
resolve to exactly that proof's input domain.

For a correlated scalar that groups its values before counting them,
[singleton_scalar_lookups](rbo_verifier/subquery_congruence.py) carries
the invocation key through projections and adds it to every lifted
GROUP BY. Equal values from different invocations stay separate. Each
lifted group has a nonempty key and no reduction, so an empty invocation
still returns no rows. A global aggregate needs a separate argument.

Suppose the lookup matches `x = k` and groups by `v`. The lifted group
has keys `(x, v)`. If `x` determines `v`, every present `x` gives at most
one group, even when many stored rows share its value. This justifies
using MIN for the scalar and discharges the COUNT guard on that input.
The [cardinality checker](rbo_verifier/row_cardinality.py) carries a
dependency across grouping only when the keys retain every determinant
and its dependent. The dependency applies only when all determinant
fields are present. A further group key can still split the group.
The [tests](native_adapter/tests/test_keyed_scalar.py) remove grouping
on each side independently. Equal duplicate rows then cause a scalar
error on the side without grouping.

#### Comparing scalar timing hypotheses

[The timing checker](native_adapter/scalar_timing.py) compares two logical
plans under an explicit assumption about checked COUNT/MIN projections.
The [demand analysis](native_adapter/scalar_demand.py) traces aliases and
retains the original scalar subplans. Under producer timing, each checked
projection checks its count when produced. Under consumer timing, a check
is required by any row reaching a filter that tests its value, or a pair
of input rows reaching an inner join that tests it. A leading independent
two-valued IN may gate the comparison. A dead copy does not demand its
value. For a terminal chain of unordered Takes without skips, the
[timing check](native_adapter/scalar_demand.py) may remove each cap if
the maximum successful input is strictly smaller at the requested bound.
Stopping at exactly the cap could leave a later error unread. The checker
declines other streaming limits. An ordered observation
requires matching terminal order and limit for the bag proof.

With `--timing independent` the solver assigns one fresh Boolean to each
guard in each plan. Each Boolean selects the producer or consumer failure
bit for that projection. The query fails if any selected bit or the
original query error is true. Every invocation of one projection shares
the choice. A successful result retains the same rows and values. UNSAT
must exclude both differing failures and differing successful bags for
all choices. A global structural check can instead prove that any failing
lookup forces a nonempty consumer input on its own side, then compare
the two demands and successful bags. A proof under a common fixed choice
alone cannot justify independent choices. The [counterexample](native_adapter/tests/test_scalar_demand.py)
moves a predicate into a join with an empty probe. Both uniform checks
agree, but checking only one side eagerly changes success to error.
These hypotheses still leave short-circuit evaluation and lazy result
projection outside their scope.

For deterministic results involving Decimal division, `paired_timing_rows`
is a sufficient SMT check at the requested bound. It compares each
plan's error outcome and, on joint success, requires equal presence
and equal payloads in [corresponding slots](rbo_verifier/ordinal_proof.py).
This pairing preserves every duplicate. The [arithmetic check](rbo_verifier/arithmetic_proof.py)
can forget integer operations and division calls. Every exact mismatch
still has a model of this stronger comparison. Only UNSAT proves
conditional agreement. A failed pairing, SAT or a timeout leaves the
exact error and bag checks in charge of the remaining budget. A
[two-row success](native_adapter/tests/test_scalar_demand.py) never
certifies a three-row comparison.

The checker can ignore a [private full integer sort](rbo_verifier/logical_scalar.py)
inside a scalar call. A permutation changes neither the row count nor
the only possible successful nonempty value. A TopSort can change both.
For abstract text functions, [replay](native_adapter/scalar_demand.py)
fixes the decoded inputs and any selected check placements. It must
refute a change in **any** reported guard or error bit while leaving the
function results free. For a full conditional counterexample it must
also refute agreement of the original results. An arbitrary answer from
a text function is insufficient to show a difference.

The timing check uses the same literal and storage facts as an ordinary
comparison. It tries short text inputs while allowing an empty probe.
For example, `ParseDate` has an exact result on an ISO day literal.
This hint only proposes an input. An inconclusive replay or UNSAT on
the hinted branch leaves the complete query outstanding. The checker
may also try the lookup tables alone when both plans have checks. Only
a confirmed difference in errors can complete this smaller search.

For a keyed lookup, consumer timing considers exactly the matched groups.
The solver tests presence, a non-NULL count and a count above one on the
**same joined row**. A probe that matched a good group cannot trigger the
error for an unrequested key. Producer timing tests every group.

For a global scalar, the structural proof compares the bags of closed
lookup values in both directions. Each COUNT must include NULL rows
and stay below 2⁶⁴.
Duplicating the same check at one site preserves the disjunction of
failures. With consumer timing the lookups on each side must share a
filter or a join predicate with a singleton input. A single global
scalar can also be returned directly on both sides. Compare the two
input bags projected onto zero fields to prove equal demand. Maps and cross
products with a single global aggregate row
preserve nonemptiness. A left join has a result row exactly when its left
side has one. Only the demand proof discards these operations. The
successful result proof still compares the complete plans. A demanded
successful lookup has at most one row, so MIN supplies the scalar value,
including NULL on empty input. Without demand the filter has no input
and cannot inspect a substituted value.

An existing structural certificate also suffices when every guard is
statically safe, the membership proof forces every failing lookup to
reach its comparison, or the checked filter proof preserves both the
producers and the demand at their comparisons.

The SMT fallback requires one unconditionally enabled outcome per side.
On the shared database, check for different error bits and then for
unequal bags when both sides succeed. Both obligations must be UNSAT at
the requested bound to prove equivalence. Smaller searches can only
supply witnesses. The producer diagnostic first tries to expose an
error on the lookup alone when only one side has a checked projection.
With both tables available, the two-row search also checks successful
bags unless a terminal limit could hide the difference. An error
mismatch survives a positive prefix over a blocking sort.
Unequal successful bags below a prefix can still give
equal prefixes, so this case stays inconclusive. The checker withholds
witnesses that depend on abstract functions.

### Matching one scan

The [single-scan check](rbo_verifier/logical_congruence.py) handles
Decimal SUM and AVG, integral AVG and sample standard deviation over one unchanged logical
scan. Consider splitting a filter on `k > 0 AND v > 0` into two filters
below `GROUP BY k`. Each occurrence of a scan row survives on both sides
or neither. For surviving rows the ordered key tuple and the arguments of
every accumulator must agree, including NULLs. A key with values 1, 9 and
10 can give two different rounded deviations. Preserving each possible
visit order keeps both possible answers.

The check requires the same scan including storage, read columns and
pushed predicate. It allows total filters and order-preserving row-local
projections before one single-phase aggregate. Only aliases may follow.
The signatures compare all input predicates before moving any above the
group, and retain the order, type and multiplicity of the accumulator
states. Consequently each visit, partition and merge can be repeated on
the other plan with identical group membership and identical state at
every step. The argument works in either direction. A join, window,
subplan, unordered map below the aggregate or split reduction needs a
separate proof. Physical comparisons disable this rule.

For Decimal SUM, take eleven copies of the largest finite coefficient
of Decimal(34,2) and one copy of its negative. Adding all positive
values first overflows Decimal(35,2) to positive infinity. Cancelling
one pair first leaves ten positive values whose sum is finite. Matching
the visits preserves both outcomes. The `logical_scan_reduction` proof
is available only on the complete logical comparison, including beneath
a common terminal sort and slice. It cannot certify a unique value for
use in a subquery or eliminate an independently computed copy.
For Decimal AVG the visit correspondence preserves both the sum state
and the count. The proof bounds each group's row count below 2⁶⁴ and
matches the argument type, accumulator type, scale and finalization.

### Matching visits through logical lookups

The [lookup proof](rbo_verifier/lookup_reduction.py) compares a single
logical reduction above a tree of joins. Consider an AVG over customer
rows that qualify through a purchase lookup. Replacing a filtered product
inside that lookup with an equijoin can reorder purchases. The proof
compares the typed bags of eligible lookup rows, including multiplicity
and NULLs. It also checks why changing the order of those rows cannot
affect the customer visits.

* A left semi or anti join emits each left occurrence zero or one time.
  The existence of a match determines which, regardless of the right
  input order.
* For a left outer join, a key-only group must supply a complete unique
  key through any aliases. The join fixes every key component by exact
  integer equality. Thus each left occurrence has at most one matching
  right row, including when NULL matches NULL. The [reference join](rbo_verifier/join.py)
  emits matches in left-major order and then unmatched rows in left order.
  Both parts agree independently. Two matches with different payloads
  would invalidate the argument.

For a correlated EXISTS, one plan can compute TRUE markers only for
the distinct keys requested by the customer rows. The [domain check](rbo_verifier/subquery_congruence.py)
traces every key component back to the same producer and source column
as the customer probe. Each successful invocation must equate every
parameter with the same inner field in every disjunct. Substituting
those fields into the entire predicate yields all qualifying keys.
The extra keys cannot match any customer. The join still has at most
one match and its marker agrees on every customer, including misses.
The proof checks each changed join individually before using this form.

When every key comparison uses ordinary equality, no group with a NULL
key component can match. The verifier applies `k = k` on each integer key
before comparing the two key-only groups. A null-safe comparison disables
this step. Each right input must be total and private, with a true join
residual. The [enclosure check](rbo_verifier/projection_congruence.py)
assigns each lookup a separate position and binds every field use to
its typed column in the corresponding bag proof. This allows aliases
to differ while keeping two same-typed markers distinct.

The proof matches the remaining input ports, scans, map ordering,
predicates and field computations. This gives the same ordered list of
live occurrences by induction. The enclosing projection check also
matches the typed group, accumulator arguments and output uses.
Every logical visit, partition and merge can therefore be replayed in
either direction even when different choices yield different averages.
This proof makes no claim about the order a physical join or shuffle
provides. The [tests](ut/test_lookup_reduction.py) exercise permutations
of nullable keys and compare small plans with the SMT row evaluator.

### Averaging a grouping key

The [key average proof](rbo_verifier/key_average.py) compares one
single-phase logical GROUP BY on each side. Every integral AVG reads a
grouping key. Other lanes can count rows or compute COUNT, MIN, MAX or
integer SUM over keys. Group equality must imply identical argument
values, including NULLs. The proof excludes floating keys, DISTINCT,
unwrapping and other reduction sites. Key-only deduplication can still
appear inside a lookup.

Replace the group and its output aliases with a projection of the
ordered key tuple. Validate both resulting plans and prove equality of
the complete bags, including duplicates. Match key types, rounded lanes
in order and every visible use of a key or typed accumulator. This
allows two copies of COUNT(*) to share one result. Group multiplicities
agree, so a bound below 2⁶⁴ on either side suffices for both AVG counts.

* With no input rows, both grouped outputs are empty.
* With one distinct tuple, every consumed row is the same. Replay all
  visits, flushes and merges jointly, in either direction. A particular
  mean can still depend on the merge tree.
* With at least two tuples, one row must belong to another group.
  Subtract one from the **total input bound** and check independent
  stability of every unresolved lane. A per-key cap cannot be reduced
  this way. When the input predicates and cardinalities already fix all
  keys, this case is impossible.

Only the complete result can use this argument. The ordinary arithmetic
checks still report the original unstable lanes. A shared terminal sort
and slice may lift the bag proof. The [tests](ut/test_key_average.py)
cover reordered joins, duplicate counts, changed inputs and count overflow.

### Filtered products feeding logical aggregates

The [product proof](rbo_verifier/product_reduction.py) compares filtered
inner joins over the same scans. One side may instead be a filter on
a left-deep cross product.

**Inner joins on both sides.** Check [the original traversal](rbo_verifier/join_traversal.py)
of every join on the spine. Each visit selects one occurrence from every
scan. The reference evaluator nests the new scan inside the prefix. A
compact left lookup nests the prefix inside the new scan. Both sides
use the same kernel setting. Match every position that switches,
fixing the nesting order by induction. Each tuple of stored values
either passes all tests on every copy or fails on every copy. Matching
the entire output bag therefore fixes which occurrence tuples survive.
This covers many-to-many joins with filters pushed onto either side.
Turning a residual equality into a key can enable a compact left
lookup on only one side, which blocks the proof even if the bags match.

**Cross product on one side.** A visit selects one occurrence from the leftmost scan and one
from each later scan that exposes no complete stored key. These scans
must agree in position and columns. For example, in TPC-DS Q17 a store
sale can join several catalog purchases of the same item. Each pair of
occurrences is a separate visit. The remaining scans are lookups.

**Pruned columns.** A scan can omit fields on either side. First
establish which scans drive the visits on the original trees. Only
then restore the union of both field lists at each matching scan on
private copies for bag comparison. Revalidate each copy. A changed
binding or collision with a different port invalidates the proof.
The [enclosure](rbo_verifier/projection_congruence.py) checks that
the wider result contains every original column with the same type,
and matches consumers by position in that wider result. A restored
key cannot justify a lookup or change the traversal being proved.
This handles a pruned primary key on the fact table in SSB Q1–Q6.

**Multiplicity.** Fix a tuple of driving values. If a sale occurs `d`
times and a matching purchase occurs `r` times, there are `d × r`
visits with those values. Each sees the same predicates and lookup
inputs. Every lookup in the inner tree covers a complete non-null
integer key with identical types, so at most one row survives per
visit. The bag proof retains all driving columns. No other tuple can
supply these copies. Hence the product must contribute the same row
or the same absence per visit. Predicates must be total wherever they
can move.

**Order.** The [reference join](rbo_verifier/join.py) visits the left
input first. Two optimizations can change that order.

* The delayed product planner can swap the first pair and promote
  unique lookups. Require direct equalities in the top-level filter
  on the first right key and on every lookup preceding a repeating
  scan. This fixes at most one surviving prefix before each new
  driving occurrence. Repeating scans cannot be promoted. A later
  lookup can move ahead of them only when its key is already fixed.
* The compact inner join prefers the right key when both sides are
  unique. At the first repeating input it could instead probe the
  left side. Reject a join covering the leftmost scan's key, since
  every propagated prefix key includes that key. The first repeating
  join clears uniqueness, ruling out subsequent reversals.

Thus both trees enumerate surviving visits in the same order. The
[tests](ut/test_product_reduction.py) compare live sequences with Z3
and exhibit opposite orders after a seed swap or left lookup.

**Membership.** An IN or EXISTS test can keep or reject a visit.
Require a closed, deterministic inner bag with no choice of rows or
observable failure. Its nodes must be private to the membership tests,
and each use must be a filter inside the product. A lifted comparison
can refer to the current outer tuple. Comparing the complete filtered
bags includes the inner plans, correlations and SQL NULL behavior.
For example, a NULL inner value can suppress a row under NOT IN
that NOT EXISTS would retain. A failing scalar call would also make
the number of evaluations observable. The proof declines scalar calls,
parameterized bodies and inner limits.

Decimal AVG requires a separate count check on each group. Even with
the same visits, two scans of 2³² rows can supply 2⁶⁴ contributions.
Reject the proof unless each joined group fits the Uint64 counter.

For aggregate rewrites the joins are private. Every consumer reaches a complete
logical group through projections alone. This prevents a second join from
choosing a driving side using different key facts. The enclosure check
matches those groups, shared inputs, argument expressions and output
uses. Each schedule can be replayed on the same live rows in both
directions. The proof leaves physical routing and shuffles to the
endpoint check.

Several private products can change at once. Traverse the graph in
consumer port order to propose a pairing, counting a shared input once.
Give each pair its own input number. The enclosing operators must agree
with those numbers in place, including every use of a shared subtotal.
Then prove matching reads and visits for **each** numbered pair. In
TPC-DS Q77 this checks six products, one each for sales and returns
in three channels. A change to even the last product invalidates the
proof. The single-site fallback below cannot combine several pairs.

Filter pushdown can change both the input of an aggregate and a
self-join of its output. TPC-DS Q39 uses a single set of averages and
sample deviations in both join ports. When the enclosing operators
change, require exactly one aggregate in each plan. Follow direct
column aliases back to the product. Require identical grouping keys
and traits, including the resolved argument of every trait. Every scan
must belong to the product. The full bag comparison includes the
restored fields described above. This establishes matching visits,
partitions and merges at the only reduction site. The
[joint reduction check](#matching-logical-reduction-schedules) must
then match every use of its result, including the predicates on both
join ports. A second evaluation of that aggregate would require
separate reasoning about whether its choices could differ.

### Reassociating logical UNION ALL

The [logical evaluator](rbo_verifier/relation.py) concatenates the
live rows of an unordered UNION ALL in input port order. Each arm
maps columns by position. Its output carries no ordered observation,
but a downstream sum can still depend on that traversal. Flattening
`(A UNION ALL B) UNION ALL C` keeps the same visits if the outer
column mapping is composed with each inner mapping. Exchanging B
and C could change a saturated Decimal SUM.

[`logical_union_reassociation`](rbo_verifier/projection_congruence.py)
requires the removed union to have a single consumer port and to
forward every column once, allowing permutations. Two ports of the
same parent count twice. Ordered unions can choose fresh permutations
and stay in place. The proof excludes subplans, dependent inputs,
partial row expressions, windows, selectors and split aggregates from
the graph being flattened. It revalidates the resulting plan and
compares both complete graphs by projection congruence, preserving all
aggregate traits. The [tests](ut/test_projection_congruence.py)
use Z3 to compare the actual live input sequences to SUM, including
cases where the arithmetic encoder lacks sufficient headroom.

### Matching logical reduction schedules

`verify-reduction-schedules` makes the premise `joint_reduction_schedules_v1`
explicit. On each bounded database the two logical plans must admit the
same nonempty set of joint scheduling choices after matching input row
occurrences. A choice specifies the visits, flushes and merge trees across
all sites together. Every trait at a site sees the same visits and flush
boundaries, and every consumer of that site reads the same result. Identical
typed states and values have deterministic updates, merges and finalization.
For example, admitting all permutations and all partial trees of each
input bag satisfies the premise. Physical routing can invalidate it.

The [ordinary logical check](rbo_verifier/explanations.py) can attach this argument
as a nested `conditional_proof` to an `UNKNOWN` result. It checks the
original pair at the requested bound, separately from any tighter input
limits. The projection is checked first without the premise. Neither
argument changes the overall verdict. For a terminal ordered page, the
[matcher](rbo_verifier/conditional_proofs.py) compares the visible order and both
endpoints of the slice after composing literal limits and offsets. Matching
sequences then yield matching slices even when a boundary cuts a tie.

[The logical traversal](rbo_verifier/logical_algebra.py) binds every key
and typed aggregate argument to the **same input tuple**. It compares all
input factors and predicates before moving any key predicates above the
group. Equal bags give a bijection of tuple occurrences including duplicates
and NULLs. Transport a schedule along this bijection. Each corresponding
accumulator starts alike, skips the same NULLs and sees identical inputs
on each update and merge. Induction gives identical final states, even if
another schedule would round or overflow differently. Duplicated identical
traits at one site always agree. Binary64 plans can match integral AVG and
sample deviation this way. In the default mode ordinary Decimal SUM
and AVG can rely on the schedule. All other traits retain their usual checks.

For DISTINCT expansion with a Double input or an integer AVG,
the [group matcher](rbo_verifier/double_reductions.py)
uses a separate condition, `joint_double_reduction_schedules_v1`.
It reconstructs one group using the [split checks](#logical-aggregates-split-across-union-all)
or the [private DISTINCT keys](#logical-double-grouping-and-distinct).
It matches the entire typed input, including group keys, filters, aggregate
arguments, multiplicities and NULLs. It compares all traits in order,
including repeated ones, and all their consumers. Two equal expressions
in different arms could have independent visits.

Expand each partial state into its contributing values. For each input,
assume both plans admit the same nonempty set of joint choices of
representatives, ordered arithmetic trees, operand orders, Welford updates
and merges, and winners of tied extrema. The assumption covers correlations
between all groups and traits and the sharing of each result. A schedule
then supplies identical leaves to corresponding operations. Every internal
node receives the same bits and uses the same operation. The final values
and all their uses agree, including filters. Independent sets of choices
for individual columns would be insufficient. The verifier does not
establish that a particular executor offers these schedules.

The complete input predicate can also establish that two integer arguments
of the same type agree at every visit. For example, `WHERE v = w` requires
both values to be present and equal. The checker follows chains of ordinary
equalities required by the conjunction. An equality inside one alternative
of an OR is insufficient. The substitution applies to the accumulator
arguments in that group alone. It leaves keys and the input predicate intact.

The checker pairs the sites one to one and compares all uses, including
the order of the traits at repeated uses. This prevents a shared result
from matching two independent evaluations. The direct check declines
windows and subplans. In binary64 mode it also declines nested groups.
For Decimal reductions it chooses only outermost sites. Every inner group
must pass the ordinary stability check before its rows can feed a matched
site. This allows a rewrite to copy a shared, stable subtotal in TPC-DS
Q77. Copying an order-sensitive subtotal would introduce independent
choices and fails the check.

For a fully visible final group
with AVG on grouping keys, [the input projection](rbo_verifier/conditional_proofs.py)
can instead align the complete tuple by output positions and handle
EXISTS predicates. The surrounding logical proof compares consumers,
errors, ordering and limits with the same observation anchor. Any final
tie choices can be repeated on the matching bag. Transport in both
directions establishes equality of possible results under the premise.

Equal histograms alone would be insufficient. On the cross product of
`{7, 9}` with itself, visit `(7,7), (7,9), (9,9), (9,7)`.
Computing sample deviation on the two fields gives adjacent binary64
values. Computing both deviations on the first field always gives equal
values. The [regression test](native_adapter/tests/test_group_csv.py)
checks this calculation and rejects the change.

### Outputs independent of rounding

[The projection checker](rbo_verifier/reduction_projection.py) can prove
part of the same result without assuming a correspondence of reduction
schedules. For a [split aggregate](#logical-aggregates-split-across-union-all),
first reconstruct each argument bag. Check the common input, grouping
keys, unique producer and NULL padding of each lane, including the
empty-group defaults and every removed unwrap. This step gives no
guarantee about visitation or merge order. The proof of the retained
outputs must work with independent orders on the two sides.

The checker follows the result through filters, maps and unordered
UNION ALL down to the first reconstructed or single-phase group on each branch. The
affected nodes must form a private tree. A second consumer, a subplan
binding or a shared result inside that tree prevents erasure. Inputs
below the groups can still contain shared producers and subqueries.
The [group analysis](rbo_verifier/logical_reductions.py) uses the input
predicates, integer ranges and per-key multiplicities to classify
integral AVG, sample deviation and Decimal SUM and AVG separately for every argument.
This analysis returns a row bound and the fields that might round
differently. It cannot certify equality. A backward pass follows aliases
to see which numeric values a consumer might need. A separate forward
pass checks every use before accepting a proof.

Keep certified numeric fields that can affect the observation. For each
remaining integral AVG or sample deviation, use a private MIN of the
same argument. Neither reduction may unwrap. Only integral AVG may
use DISTINCT. Deduplication preserves presence and cannot increase the
count. It can also make an average stable. For example, each Int16
input to AVG(DISTINCT) occurs at most once, so even the sum of absolute
values fits exactly in a Double. Apply the multiplicity bound to
source integers before conversion because different integers can round
to the same Double.

MIN has a value exactly when at least one group member supplies a
non-NULL argument. It retains this property at every group size.
Group membership and multiplicity are unchanged. Only direct aliases
and presence tests can use the marker, including under Boolean operators
and in HAVING. A computation that turns NaN into NULL ends this
correspondence. Never expose the minimum as the original numeric value.

For a matched [Double group](rbo_verifier/double_reductions.py) the
unconditional proof uses only the input correspondence. It checks all
uses of each unstable field on both sides. DISTINCT preserves the
existence of a non-NULL input. So do partial reductions with NULL
padding. SUM, AVG and the extrema therefore have a stable NULL flag
when AVG counts cannot wrap. A single DISTINCT sample deviation also
preserves presence. The checker conservatively requires fewer than
2⁶⁴ inputs for either AVG or sample deviation here.

The minimum and maximum each belong to a fixed aggregate class. A tie
can change the zero sign or NaN bits. Ordinary and null-safe equality,
inequalities and classification tests on a direct operand have the same truth value throughout the
class. Aliases retain this property. An expression such as `1.0 / x`
can observe the sign, so this exception stops at a computed operand.
A value test on an unstable SUM or AVG still blocks a projection through
that filter. The checker intersects the safe output positions and checks
the requested order on that intersection.

The [sample deviation](../../../../../../yql/essentials/mount/lib/yql/aggregate.yqls)
has a Double count. Even a singleton sample gives a present NaN.
AVG uses a Uint64 count. When the input bound reaches 2⁶⁴, a nonempty
group might have a zero count. The [block implementation](../../../../../../yql/essentials/minikql/comp_nodes/mkql_block_agg_sum.cpp)
can emit NULL in that case. The scalar implementation uses
[floating division](../../../../../../yql/essentials/minikql/invoke_builtins/mkql_builtins_div.cpp)
even with a zero denominator. Both are total for an unused nullable
result. The proof hides even the presence flag of such an AVG, and
declines to erase a required AVG at that bound. This distinction lets
the proof retain unrelated fields, including actual COUNT values with
their ordinary modular arithmetic.

Decimal SUM can saturate without raising an error. For Decimal AVG
the proof also requires that the count cannot wrap. The checker hides
both the value and the presence flag of a discarded Decimal reduction.
Removing the last trait of a keyless group leaves a private COUNT so
the group still emits one row on empty input.

At a UNION ALL, follow each field through the corresponding input
port. If even one arm hides the value, remove that position from
every arm and block consumers that inspect it. Keep each arm and
its multiplicity, even when no columns survive. A correlated EXISTS
can become a set of matching keys. The correlated comparison requires
every remaining group to be insensitive to order.

Only total consumers may disappear. A filter that needs a hidden
number or unavailable NULL flag, or an eager unwrap, blocks the proof.
Revalidate each reduced plan and prove bag equality on the **joint tuple** of surviving
positions, retaining duplicate rows and rechecking the stability of
every retained number without coupling scans. A common visible order and slice
then give the same possible projected sequences, including peer choices.

If a later sort key may round differently, the [terminal check](rbo_verifier/terminal_order.py)
can still compare a leading sequence of exact keys. Match positions,
directions and NULL placement from the first sort key up to the first
disagreement or hidden field. Require the same slice on both sides.
Each distinct key tuple occupies a contiguous interval whose length is
its multiplicity in the proved bag. Intersecting that interval with the
slice fixes the number of copies returned, even at a cut through a tie.
Later keys can only permute rows within one interval. The projection
therefore stops at the first key the bag proof cannot retain. No payload
or subsequent key can be inferred from this argument. Rank comparisons
with a separate arithmetic obligation cannot be discarded.

The original columns and positions are in `schedule_independent_projection`.
The [schedule comparison](rbo_verifier/conditional_proofs.py) checks this
projection before assuming matching choices. For `ORDER BY k, AVG(x)` on
the same groups the two plans may agree on the ordered `k` values alone.
With `ORDER BY AVG(x), k`, different rounded means may reorder the keys.
Only the separate conditional proof can rely on matching those means.
The ordinary verifier requires all positions to survive before issuing
a full proof. The [tests](native_adapter/tests/test_group_csv.py) cover
one-sided pruning, scalar errors, changed counts, aliases, HAVING,
ordering, union port alignment and the Uint64 boundary.

For a single physical result, [endpoint_reduction_projection](rbo_verifier/conditional_proofs.py)
starts again from the original Initial and Final plans and the requested
bounds. The [stage check](rbo_verifier/physical_folding.py) must account
for every partial state, prove that groups meet at one task, and match
local sorted prefixes to the merge and global limit. The resulting logical
plan must preserve the output schema and agree with Initial on whether
order is observed. These checks alone say nothing about rounding.

The projection proof above then compares the surviving tuples without
assuming the same visit order or using any proposed input restriction.
The diagnostic skips buffered queries with multiple results because an
error in another result can suppress all rows. The [endpoint tests](ut/test_endpoint_probe.py)
check a changed COUNT argument and a missing shuffle, and compare the
projected outputs with explicitly routed rows in Z3.

### Identical logical window operations

The native adapter tries the row interpreter first. If it cannot lower a
window, [window_context.py](native_adapter/window_context.py) can still read
a complete logical pipeline from one full scan to a terminal sort. Its
`NativeWindowProgram` is a comparison record. It cannot be loaded from
snapshot JSON or used by the row evaluator. Explicit row checks lower the
original archives directly and report the unsupported operation if that fails.
Both paths run the same [catalog validator](rbo_verifier/ir.py) before
relying on a unique key, storage identity or derived index.

After expansion, both sides can be ordinary cross products with scalar
aggregates. The [offline command](rbo_verifier/driver.py) tries row evaluation
first. If allocation exceeds the row budget, it can read both programs
again for replay. It checks each digest against the first reading and
requires the original ordered observation. Explicit row checks, outstanding
native obligations and user-defined function assumptions exclude this retry.
When replay cannot prove equality, the row budget diagnostic remains.

Read the proof from the scan upward. Pair each row with the same stored
occurrence on the other side. The two sides can read different unused
columns. Follow every referenced column back to its source, through copies
and a short list of total integer operations. Reject guarded projections
unless a global reduction below proves the value present.
An initial filter records the typed predicate over stored columns. The
checker keeps comparisons, NULL tests, Boolean connectives and integer
or Boolean literals. A copied scan on the grouped side of a join must
select exactly the same occurrences, including the same NULL behavior.
An optional grouped step records its keys and signed 64-bit sums. Equal
sum inputs in a group give the same wrapped integer, including the same
NULL result when all inputs are NULL.

For [filter bounds](rbo_verifier/scan_filters.py), follow the
truth value required by WHERE. A true conjunction requires every
operand to be true. A false disjunction requires every operand to be
false. Intersect the required integer ranges in those two cases. In
the other two cases, a single operand can suffice. Retain only columns
constrained in every alternative and enclose all their ranges. NOT
reverses the required truth value. An ordinary comparison with an
integer literal implies a present operand even when the comparison
must be false. No such inference is made for NULL-safe equality.

Intersect these facts with the user's bounds for the surviving
occurrences alone. Keys, dependencies and absolute-sum limits still
hold on a subset. The complete predicate remains in both pipelines.
In particular, two different filters with the same enclosing range
cannot match on that basis.

For AVG of grouped Int64 sums, consider the non-NULL groups in one
partition. With at most two, both AVG implementations perform at most
one addition on the same converted inputs. Otherwise each group and
each proper subtree of the AVG cover a proper subset of the non-NULL
source occurrences. The [partial sum bound](rbo_verifier/aggregate_stability.py)
therefore checks the original contributors, including their maximum
multiplicity per value. Exact positive and negative subtotals through
2⁵³ also preclude Int64 wrap in a group. The final addition can round
once. With at most three source rows, three non-NULL groups must all
be singletons, so the common binary64 conversion test applies directly.

Each window step compares the frame and both offsets, partition and
order keys, directions, NULL flags, and ordered list of typed calls.
Replay one execution of the **entire** step on the paired occurrences.
That preserves errors, peer order and dependencies between results. Bind
outputs by step and slot, so a later window or the final sort must use the
same values. A terminal TopSort takes the same prefix as a complete sort
followed by a positive literal LIMIT with no offset. Repeat the same
ordering of tied rows before applying the slice. Keep the offset when
present and decline a second slice, an unsorted limit or LIMIT 0.
Compare the ordered result labels and types with the original
observation. The argument works in both directions. It does not need a row
bound or a formula for the value of an unfamiliar frame.

`build_transformation_pair_problem` checks both records before discharging
the mismatch as `native_window_congruence`. The trusted part is that replay
argument. Z3 sees the reduced obligation. The
[mutation tests](native_adapter/tests/test_window_context.py) exercise each
binding and the boundary with explicit evaluation.

If a partition reduction exceeds its arithmetic bound, the
[diagnostic](rbo_verifier/restricted_proof.py) tries a cap on rows per
common stored partition key. Without a common key it caps the base
table. It preserves any limits already supplied. A binary search over
the structural checks only proposes a candidate. The complete comparison
must prove again at that cap before the report includes it, including
all later windows, filters and the final slice. The requested bound
remains open.

### Moving windows with explicit rows

If both logical programs pass the window reader but replay fails,
the [pair reader](rbo_verifier/native_pair.py) can decode the original archives again
for explicit SMT. It checks both SHA-256 digests and keeps the original
observation. Replay tokens have no scalar semantics. A changed input,
an unresolved native obligation or an assigned join cannot enter this
retry. Arithmetic limits use the separate cap check above.

For logical joins with at least three scans and two base tables, the
[driver](rbo_verifier/driver.py) tries a full structural proof first.
It can then cap each table at one row, or at two when either plan
scans the table more than once. Two aliases may select different rows.
Counting reads is a search hint only. The comparison retains the
original observation and intersects the smaller caps with the input
domain. A [decoded witness](rbo_verifier/bound_reports.py) must fit
the requested caps and preserve the column restrictions. Agreement,
an incomplete model or a failed search returns control to the full
comparison. The [tests](ut/test_cli_budget.py) include a case that
needs two rows even in a table read only once.

For several repeated inputs, a global extremum or an average over
subtotals suggests another small database. Try a single row for each
lookup exposing a complete storage key in both plans. Keep room for
two rows on the other inputs, including aliases with different filter
conditions and a dimension whose grouping columns disappear in the
second reduction. Try two distinct Decimal
amounts and a NULL integer grouping column on a singleton table.
The [group comparison test](ut/test_cli_budget.py) distinguishes
ordinary equality from NULL-safe equality when reattaching a mean.
With more than two varying inputs, try distinct leading integer keys
on each pair of rows. This can expose a dropped grouping key when two
different groups have different means.
The sample retains all predicates, hidden keys and input constraints.
Its suggested NULLs and amounts occur only in a search for a mismatch.

For a direct lower bound on COUNT the [sample](rbo_verifier/row_samples.py)
can use the first passing group size on one input and a single row on
each lookup. The [witness search](rbo_verifier/witness_search.py) tries
one common integer value while allowing a missing value on each singleton
input. This exposes NULL-safe joins that alone admit a whole group. Unread
fields remain free to satisfy the original storage keys.

[Repeated lookups](rbo_verifier/lookup_samples.py) can require different
groups on several branches of the same comparison. Equalities with
integer literals suggest lookup rows. A partial key and two complete
keys can also suggest rows on opposite sides of a cutoff. Two adjacent
values under the partial key test predecessor and successor lookups
even at a bound of two. Three rows can give a ranked result both
neighbors. To test a changed lookup key, add an unreferenced row
that might multiply the result. To test a changed grouping field,
add a different value and a fourth fact referencing it.

For a translated integer key, place two tagged groups the specified
distance apart. Add a third lookup row with one of those tags and
leave it unreferenced. When two different tables feed a `UNION ALL`,
try matching both lookup keys in each table. These alternative origins
only guide the search. They do not identify a unique source column.

When two fact tables each contribute to both periods, try opposing
trends. Avoid cancelling two equal default amounts in a subtraction.
For an extremum change, try a third contribution in one period. For
an ordering change, copy both periods under a second lookup key.
These are input suggestions. Replay still checks the entire plan pair
on the same tables, including the key constraints and the row bound.

For two measures evaluated across three periods, vary one series at
a time. Hold two adjacent periods equal to exercise the strictness of
a growth test. Try both falling and rising totals when a different
restriction changes. A second lookup key can carry all three periods
to expose a missing equality between groups.

When a self-join requires two distinct values of one field, try two
pairs with different join keys. Give only the first pair a related
row in another table. Dropping the key on a semijoin can then let
the second pair qualify on the first pair's match.

For integer, same-scale Decimal and parsed date inequalities, intersect
the literal bounds and suggest a value in that range. A directly
requested value takes precedence. For a changed filter, try two dates
at opposite ends of the interval. Vary one field across a changed
cutoff and keep the facts linked to the dates. With visible composite
keys, vary one key field and copy each neighboring row needed for its
match. When a filter compares two references to one stored day with a
literal interval, try two dates exactly that far apart. Point one
reference at the later date. A strict comparison of two integer
quantities can require a second change just to reach the date filter.

With a supplied database and at least three input slots the binary64
replay can try the integer mean equations first. This avoids spending
the discovery budget on arbitrary interpretations of arithmetic over
fixed inputs. Neither the initial query nor the independent check for
overlapping results fixes the group visits or the sort permutations
in this attempt.

When a final sort changes NULL placement, try two groups with different
lookup keys. Supply a NULL measure in one and a present measure in the
other. For a rollup, try varying the field used in the fewest grouping
sets first. This can change one detailed subtotal without adding groups
to every coarser level. A candidate still has to distinguish the complete
ordered results.

For a reversed sort, try two different totals. Starting with a stored
grouping key, copy each referencing row. If its foreign key is outside
the primary key, vary one primary component too and follow references
to that component. Stop after visiting each stored column once.
Try varying an input to a computed amount while keeping directly stored
dates within the scanned interval. A replay must still establish the
different orders on the original pair.

For a removed comparison between [scaled totals](rbo_verifier/ratio_samples.py),
one row per table may suffice. Keep the other totals at one and use
the retained inequalities to suggest a low and a high endpoint for the
compared amounts. For example, 0.91 and 1.10 can each satisfy the same
two-way 10% tolerance against 1.00 and fail the test against each
other. Exact rational arithmetic here only generates candidate values.
The [test](ut/test_lookup_samples.py) requires a fresh replay of the
actual Decimal operations.

The search fills a referencing table with one row per lookup, varying
one aggregate input at a time. It tries up to four databases of at
most six rows per table. For a `DISTINCT` count or sum, try a repeated
value. For a mean, add a third row carrying a different value. If the measured column
belongs to a lookup with a visible unique key, repeat the *reference*,
keeping the two lookup rows distinct. The reference can come from
a fact table with an unread column in its primary key. Equality and
membership predicates suggest values for other columns, including
the ISO spelling of a day compared to `ParseDate`. The [input hints](rbo_verifier/lookup_inputs.py)
are separate from the evaluator that checks the actual filters. Inferred
source names, key relationships and payloads are search hints only.

For [lookups shared across union branches](rbo_verifier/union_samples.py),
try the two groups named by the filters. An edit within one branch can
matter even when every other branch is empty. Try a partial match on a
composite key or a reference to a filtered-out row. Above the union,
try a NULL grouping key or two branches with different groups or amounts.
When both branches recur, try amounts that increase between the two
periods in one branch and decrease in the other.
Column aliases, node identity and the apparent location of an edit only
guide the search. The [union tests](ut/test_union_samples.py) check those
probes against the row evaluator, including changed NULL policies and
restrictions that exclude a suggested input.

Each proposed database goes through the [fixed input checker](rbo_verifier/input_binding.py)
on both complete logical plans, retaining all caller restrictions and
the original observation. A candidate outside the requested bounds,
an agreement or a timeout yields no evidence. The [lookup tests](ut/test_lookup_samples.py)
restrict individual tables and value ranges and compare the reported
inputs with a fresh replay.

A direct comparison with a grouped `COUNT` can instead suggest a
specific minimum group size from 3 to 16. The [row sampler](rbo_verifier/row_samples.py)
prefers a scan that omits part of a key. Other tables get one slot,
except that one input to an average can get two. The [value search](rbo_verifier/witness_search.py)
tries a common integer join key while leaving unobserved storage keys
free. It can try amounts of 3 and 1 on distinct keys in the two-row
table. No lower bound is asserted on the true cardinalities. Every
original key, filter, domain constraint and comparison still applies.

When all tables have repeated scans, a join over unions can still
use a small database. The sample counts one input to each `UNION ALL`
and allows the right table of a left join to be empty. It considers
at most 16 combinations at any node, preferring the combination that
visits the most distinct tables. Take the larger count per table across
the two plans, limited to two and intersected with existing caps.
A zero cap really means an empty input table. All branches and outer
joins still run on that database.

The [small-input search](rbo_verifier/row_samples.py) can handle a
logical pair or one routed result that exhausted its row construction
budget after structural checks. Keep every input
restriction and normally cap each table at two rows. For unbranched
scans, compose literal skips and limits to reach the first differing
boundary or the first row of a common page, up to 16 rows. The
[prefix test](native_adapter/tests/test_window_context.py) compares
`LIMIT 2` with `LIMIT 3`. They agree on all two-row inputs. Three rows
that pass the filter distinguish them. A second test compares limits of
100 and 101 and checks that the larger claim remains open.

For a routed endpoint, keep every task, stage and connection. Preserve an
observed Initial sequence even when the sort key is hidden. Starting at
three rows per producer, [error-free local sorts](rbo_verifier/analysis.py) feeding
Merge prefer positions over enumerating all pairs of permutations. Both
encodings admit the same tie orders. The [routed offset test](ut/test_cli_budget.py)
reverses a local TopSort and its Merge together. A skipped prefix of two
rows needs a three-row witness. A sample too small to reach the output
leaves the claim open.

The same encoding applies to error-free logical sorts with at least
three candidates upstream of a union or another sort. Four independent
three-row sorts otherwise create up to 1,296 combinations at a union.
Each distinct sort has its own positions. Two uses of one sort share
its positions. A [differential test](ut/test_sort.py) enumerates both
cases with missing rows, ties and a one-row limit.

For a private logical sort feeding unordered `UNION ALL`, the
[row evaluator](rbo_verifier/relation.py) can use the original slots
when the entire input fits. The [sort check](rbo_verifier/sorting.py)
requires one successful family, at least two slots and an encoding
that keeps every row in place. Every input admits a tie-respecting
order. Any cap must fit even the absent slots. The union reads row
presence, payload and occurrence from the same slots, discards the
ordinals and gives each port its own occurrence. No other consumer
can inspect the discarded positions. A shared sort, observer, staged
edge, subplan, ordered union or shorter page retains the full sort.
The [union tests](ut/test_union_all_variadic.py) compare the observed
sort with the reduced encoding and reverse a key on either side of
the exact page boundary.

For a single outcome on each side with several free positions or rows,
the [solver](rbo_verifier/solver.py) can first ask whether the candidate
row counts differ on two enabled schedules. This can help even an
unordered result when earlier windows determine which rows survive.
For a larger vector of choices the solver can also
sample an input that defeats the proposed pairing of row positions.
This input may admit another pairing. The sample can ignore ordering,
enabledness, errors and exclusions. A SAT answer supplies only input values. The
next query normally requires the actual in-domain mismatch. For a
binary64 input without intermediate observations, first recheck
feasibility and then refute every exclusion, either empty language
and every pair of matching results on that input. These obligations
already imply an in-domain mismatch. Other abstract operations still
require a fresh refutation of agreement.
Neither failure nor agreement on the sample can supply a proof. The
[schedule tests](ut/test_schedule_proofs.py) include differing counts
with identical result sets and a floating comparison with an overlapping
empty result.

[Input suggestions](rbo_verifier/witness_search.py) can give successive
rows of joined tables small integer keys and unit measures, together
with known text inputs. Two dates can then select different rows in
a shared group. The [join test](ut/test_string_proof.py) also checks
that a required value of seven survives the failed unit sample.
The [replay checker](rbo_verifier/replay.py) selects the permitted
primitive facts separately from each search predicate.

Other [input suggestions](rbo_verifier/witness_search.py) give successive
rows distinct numeric keys, leaving each integer column's starting
value free. All filters, input constraints and ordering choices still
apply. If the requested domain already fits, solve the full problem.
Otherwise only a concrete counterexample carries over. Agreement, a
model exclusion or a missing witness leaves the larger claim open.

A direct pair sweep containing the sample size skips duplicate probes on larger
domains. It propagates a witness only after checking the archive digests
and input restrictions. Intermediate comparisons with `--via` can differ
between bounds, so each link keeps its own search.

The [native adapter](native_adapter/relational.py) converts PRECEDING and
FOLLOWING into signed offsets in sort direction. An unbounded end has
no offset. [Admission](rbo_verifier/window_admission.py) requires a single
partition, order and frame definition for the moving reductions of one
unstaged logical Window. The [evaluator](rbo_verifier/window_evaluation.py) computes
one membership matrix for all those calls, then the
[window kernel](rbo_verifier/window.py) applies the ordinary aggregate
reductions to the selected rows. A frame that skips the current row can
be empty, even with required arguments. COUNT returns zero on an empty
frame. The other admitted reductions return NULL.

An integer `Abs` in the sort expression preserves type and nullability.
The [scalar evaluator](rbo_verifier/scalar.py) keeps the minimum signed
integer unchanged, as MiniKQL does with `SafeNeg`. This makes the
operation total. The structural checker keeps the typed operation and
its input in the comparison. The [adapter tests](native_adapter/tests/test_window_context.py)
exercise the large-bound proof and change the order from `Abs(x)` to `x`.

* ROWS uses consecutive positions within a NULL-safe partition. When
  keys can tie, each enabled ordinal assignment respects the sort keys.
  Counting earlier live rows in the partition removes gaps from absent
  rows and other partitions. All ROWS calls and ROW_NUMBER in that
  Window see the same tie order. Separate executions choose independently.
  A NULL argument occupies its position and contributes nothing.
* RANK counts strictly preceding rows. DENSE_RANK counts one live
  representative per preceding peer group. A RANGE frame with only
  unbounded and current-row ends compares peer ranks, including for
  composite keys.
* A nonzero RANGE offset needs one numeric order key. Integer differences
  use mathematical integers. For Double, form each rounded endpoint
  with the [binary64 primitives](rbo_verifier/floating.py) before comparing
  keys. Two NULLs or two NaNs remain peers even when the interval skips
  zero. Crossing either block requires an unbounded end on that side.
  See the MiniKQL [comparator](../../../../../../yql/essentials/minikql/mkql_core_window_frames_collector_params_deserializer.h)
  and [endpoint arithmetic](../../../../../../yql/essentials/minikql/mkql_saturated_math.h).

The [join assignment check](native_adapter/cbo.py) can preserve a
single moving COUNT across an unstaged join with a RANGE frame.
For ROWS it also requires a NULL-safe unique key covered by partition
and order fields. Otherwise a different join traversal could give an
occurrence another position. The [frame tests](ut/test_window_rows.py)
cover direction, empty selections, special values and numeric limits.
The [rank tests](ut/test_window_rank.py) enumerate tied assignments and
check the correlation between position and running SUM.

### Whole-partition expansion

Read [window_partition.py](native_adapter/window_partition.py) for the
shape checks and [window_proof.py](rbo_verifier/window_proof.py) for
the proof at the requested bound. The proof accepts ROWS or RANGE from
unbounded preceding to unbounded following. Both frames include every
member of the partition.
Keep a remaining rank operation and its ordering in the comparison.

When both sides also have row semantics, the CLI can try this proof before
constructing rows. It requires the two saved archive hashes, the terminal
sort observation, and no outstanding native obligations or UDF assumptions.
If the observation has the same bytes as either endpoint, the validated
ordered program for that endpoint supplies the interface. A failed
proof still permits the independent row check. If the row budget is
exceeded, the CLI reports the window proof failure. `--explicit-rows`
always bypasses this proof.

The [explicit evaluator](rbo_verifier/window.py) selects the frame of
each present input occurrence using NULL-safe partition equality. On the
expanded side it independently evaluates the grouped relation and the
join. The two paths share the [typed aggregate kernels](rbo_verifier/aggregate.py).
Integer SUM wraps at the result width. Logical Interval SUM adds microseconds
with checked Decimal(35,0) headroom and casts once at the end. A total
outside the Interval domain gives NULL even if all inputs are required.

The [physical reduction](../physical_conversion/kqp_rbo_physical_aggregation_builder.cpp)
adds nullable Interval values directly. An intermediate overflow yields
NULL, which acts as the identity on the next addition. The verifier checks
the [private partial and final stages](rbo_verifier/stage_validation.py)
and every possible proper subtotal before using the single final cast.
Two inputs always meet that condition. For a repeated literal whose double
overflows, each partial represents the parity of the number of copies.
Combining two odd states overflows, and combining an odd and an even state
returns the literal. This is independent of task assignment and flushing.
Three copies of `Interval("P30000D")` therefore expose a different result.
See the [scalar and window replay](runtime_ut/replay_interval_sum.py).

When a full physical comparison exceeds the row construction limit,
an intermediate Interval SUM can trigger a [three-row search](rbo_verifier/physical_scalar.py).
The [driver](rbo_verifier/driver.py) checks every output slot with all
stricter input restrictions intact. A concrete witness is valid at the
requested larger bound. Agreement only at three rows leaves the original
comparison open. Explicit formula generation still requires the full bound.

For integer AVG, [evaluation.py](rbo_verifier/evaluation.py) checks each output's
rounding certificate at its producer, before any join or filter can
discard it. An inexact group of more than two contributors can leave
the proof open. The [tests](native_adapter/tests/test_window_context.py)
exercise both producers and remove NULL-safe matching on the join.

The structural proof checks the following conditions.

* The row branch and the aggregate input must have the same repeatable
  history, down to the table and storage. Aliases can differ. The join
  must have no residual predicate. Match every grouped integer input
  to the corresponding key on the row branch. Nullable keys require
  NULL-safe equality. Every occurrence has exactly one matching group,
  even when duplicate rows occur.
* With no keys, the scalar aggregate emits one row and a cross product
  repeats it once per input occurrence. Empty input emits no joined rows.
  On every surviving row a reduction over a required value is present
  when its nonempty result type is required. Only that fact permits
  removing a checked `Unwrap` of the widened scalar.
* In the input to a second reduction, a product with an unused scalar
  can become a product with `EmptySource`. Each gives one partner.
  The verifier checks the displaced reduction is total and repeatable,
  keeps the position of each replacement, and checks all other input
  steps for equality. A reference to a discarded scalar cannot resolve.
  If a replacement changes, the consuming reduction must also pass the
  numeric checks below (`native_scalar_product_pruning`).
* Compare each call, argument origin, result slot and downstream use.
  Neither grouping by a nonempty key nor the checked join increases
  cardinality. Each surviving row has a distinct contributing scan
  occurrence. A partition field copied directly from storage fixes that
  field on all contributors. The [common capacity check](rbo_verifier/bounds.py)
  also applies after join assignment, tracing direct copies and grouping
  keys back through [non-expanding operators](rbo_verifier/group_cardinality.py).
  A fixed nullable field can still be NULL, so nullable NULLS DISTINCT
  keys provide no bound. Explicit `--max-key-rows` includes the NULL
  group. A global reduction fixes no fields by itself. A singleton
  integer range fixes a required column. A functional dependency fixes
  its result only once every determinant is fixed and required. The
  result can be a fixed NULL. A nullable result cannot activate a
  further dependency in this calculation. Cycles without a fixed
  starting value establish no facts. COUNT must fit
  Uint64. Integer MIN, MAX and modular SUM are independent of visitation.
  Integer AVG uses Double. Two inputs need only one addition. For larger
  partitions the [integer bound](rbo_verifier/aggregate_stability.py)
  checks the largest positive and negative sums over all proper subtrees,
  taking account of the maximum multiplicity of each stored value.
  Exact conversion and exact proper sums leave only the common final
  addition to round.
* For AVG after an initial GROUP BY, each group supplies at most one
  value. When every grouping field is a direct storage reference,
  multiply the domain sizes of the fields left free in the partition.
  Include one extra value per nullable field for NULL. The one-match
  joins cannot duplicate a group. If at most two groups remain, both
  implementations average the same zero, one or two values. Even a
  wrapped Int64 SUM then gives the same input on both sides.
  For more groups, the disjoint Int64 SUMs need a bound of 2⁵³ on the
  absolute contribution of all their **source rows** together. The
  number of groups cannot bound those contributions.
* Every proper Decimal subtotal must fit the widened accumulator under
  any order. The common final addition may produce infinity.
  An explicit `--max-decimal-abs-sum` on a directly copied argument also
  bounds every subset of its contributing rows, including after grouping.
  The condition requires all present non-NULL inputs to be finite.
* For an Interval literal, both
  [window.yqls](../../../../../../yql/essentials/mount/lib/yql/window.yqls)
  and [aggregate.yqls](../../../../../../yql/essentials/mount/lib/yql/aggregate.yqls)
  use `sum_traits_factory_opt`. They convert each value to microseconds in
  Decimal(35,0) before addition. The checker bounds every partial sum in
  this type. Only the common finalizer casts the total through Int64 to
  Interval. A total outside either final domain gives NULL on both sides.

The Decimal cross-check in [test_window_context.py](native_adapter/tests/test_window_context.py)
also runs the two original plans through the explicit row interpreter.
Changing just the NULL matching flag both blocks the replay proof and
produces an SMT counterexample.

### Native ANSI Rank

Native `TOpWindow` Rank now exports the existing typed `window_rank` kernel.
Only option-free native `rank` functions with no arguments are admitted, with
at most two functions/order keys and four partition keys. Ordered ranks retain
the existing private-project and six-leaf snapshot bounds. Native frames do
not affect Rank: `TPhysicalWindowBuilder::BuildAccumulator` starts at one,
increments the row position, and changes rank only when `AggrNotEquals` detects
a different complete sort key. Partitions use the same aggregate equality.
`BuildSortKeys` passes direction only, so `SnapshotSortElements` records NULL
first for ascending and last for descending. With no order every row is a peer
and a rank-only native Window exports literal Uint64 one.

The offline native adapter also lowers the zero-argument `rownumber` produced
by correlated LIMIT decorrelation. A logical Window attaches a non-null
Uint64 position to each row. The positions restart at one in each null-safe
partition. Each function in that Window sees the same ordering of tied rows.
Separate Windows can choose independently. The row encoder counts present
predecessors using bounded ordinal choices. A unique key covered by the
partition and sort fields eliminates the choices. Without any keys the
native chain consumes its incoming order, so the row encoder requires a
known sequence or a singleton. The algebraic proof checks the input bag,
partition fields, order keys, choice site and Uint64 headroom. For Rank
and ROW_NUMBER the verifier can bound a single partition by fixing its
keys, including the NULL group. An empty partition key list still requires
the entire input to fit. ROW_NUMBER requires a partition or sort key.

A native running Decimal SUM or MAX can feed a task-local LIMIT immediately
before a serial gather. The [stage check](rbo_verifier/window_admission.py)
requires a private slice and a gather from multiple tasks. Inside each task
the [evaluator](rbo_verifier/window_evaluation.py) sorts the partition column
ascending, then the order column in its declared direction, skipping a repeat.
All functions on that Window and the local LIMIT observe the same peer
positions. The gather discards the order. The proof may remove a positive
zero-offset limit if the row bound already fits, counting broadcast copies
at the receiving inputs. A binding limit keeps the explicit positions.
[The peer test](ut/test_window_rows.py) checks both ways to choose the last
row of a short prefix.

For a staged ROW_NUMBER the [physical builder](../physical_conversion/kqp_rbo_physical_window_builder.cpp)
sorts by partition keys and then order keys, ignoring repeated keys.
The [explicit evaluator](rbo_verifier/window_evaluation.py) numbers the rows
received by each task. A partition without ORDER BY admits every
permutation of its peers. With neither kind of key the input visitation
order would matter and the staged check declines. The
[consumer check](rbo_verifier/window_admission.py) requires a bag or a
fresh sort before any order observation. It can cross integer reductions
such as the COUNT and MIN used to check a scalar lookup.

The [physical proof](rbo_verifier/physical_folding.py) can replace
those local Windows with one logical Window when every partition is
confined to one task and every partition count fits Uint64. Each partition
then has the same occurrences and the same possible peer orders. A shared
numbering before a fan-out needs a separate argument. The explicit test
changes a shuffle from the partition key to a unique row identifier.
Splitting a partition can give two rows position one.

The [group cardinality check](rbo_verifier/group_cardinality.py) can use
a filtered ROW_NUMBER to discharge a scalar COUNT guard. The group must
fix every partition key by direct copies. The filter must select at most
one position, and only projections can intervene before grouping. For
`rn > offset AND rn - offset <= 1`, the first term rules out unsigned
underflow and the second leaves at most one position. RANK can assign
that position to several peers, so it cannot supply this proof.

For a logical dependent join, each present outer row invokes the body once.
A sort with ties or an unordered LIMIT inside the body can choose
independently for each invocation, even when two outer rows bind equal
values. Each invocation selects one enabled body outcome, including all
choices shared by consumers within that outcome. Only the selected outcome
can contribute rows or raise an error. An absent outer row demands neither.
The row encoder uses a local selector when the body has multiple explicit
alternatives, so the number of selectors grows linearly with outer rows.
A closed input shared across invocations must have one unconditional,
choice-free outcome for this encoding to apply.

### Correlated aggregate and existence predicates

The scalar row evaluator binds the current outer row at every declared
capture site and evaluates the logical body with those values in scope.
It then counts its present result rows. Zero yields NULL, one supplies
that row's value, and two or more raise a cardinality error even when
all values are equal. A global aggregate supplies one row on empty
input. Grouped aggregates can supply zero or multiple rows. The
validator checks binding ownership, logical phases, exact types and scope.

A sort, LIMIT or OFFSET in the dependent body can select rows independently
for equal outer occurrences. The evaluator selects a complete outcome
per invocation, preserving decisions shared by branches within that
invocation. Only a present outer row demands an enabled body and can
observe its error. A capture-free input shared by invocations must have
one unconditional outcome without relational choices.

The [lateral aggregate proof](rbo_verifier/lateral_expansion.py) may read
a distinct parameter domain twice, once to build grouped results and once
to restore missing groups. The producer must return the same bag both
times. [Lookup groups](rbo_verifier/subquery_rules.py) allow COUNT,
extrema and fixed-width integer SUM. Integer addition wraps modulo the
result width, so row order cannot affect the total. SOME, rounded averages
and Decimal SUM lack this argument. [Domain elimination](rbo_verifier/dependent_domain.py)
additionally requires every inner group to retain the parameter keys.
The [differential checks](ut/test_dependent_domain.py) test integer SUM
against the row semantics and distinguish it from MIN.

A correlated IN or EXISTS can retain its complete logical body when a
predicate cannot be lifted above a shared inner bag. The same per-row
invocation model then evaluates the body, including grouping, HAVING,
UNION ALL, sorting and limits. EXISTS tests for a present result row.
For IN a match wins over any NULL comparison. Without a match, a NULL
comparison among present rows produces UNKNOWN. An empty bag produces
FALSE even for a NULL lookup. A Boolean binding can collapse UNKNOWN to
FALSE only at its validated positive filter use.
Each eligible row uses [ordinary equality](rbo_verifier/subplan_evaluation.py).
The [operand slots](rbo_verifier/types.py) are shared with scalar comparison.
String and Utf8 compare bytes. Instants compare signed microseconds, as
do durations with other durations. An integer rounds to the floating
operand's precision. Float and Double use the exact mixed-width comparison
in the explicit floating model. Only the Boolean escapes the subplan.
The [term algebra](rbo_verifier/logical_algebra.py) declines membership
identities that would need a conversion or different NaN handling.
For Decimal, equal values can have different scaled integers and NaN never
matches itself. A proof that substitutes grouping identity for equality
therefore excludes Decimal on either side of the comparison. The
[membership tests](ut/test_subplans.py) vary precision, scale and NaN.

A [mark join](rbo_verifier/boolean_lookup.py) can express a correlated
predicate over a repeatable, total inner bag. The proof enumerates the
distinct outer parameters used by the predicate and computes eligible
inner rows for each tuple. It then attaches one Boolean to each original
occurrence. Parameter identity matches two NULLs. A membership test uses
ordinary equality between the needle and each eligible value, so a NULL
element can still produce UNKNOWN. An empty comparison tuple tests
existence. A required binding gets a required Boolean again before use.
Unlike the SQL test, a floating mark key matches two present NaN peers.
The [tests](ut/test_mark_join.py) change each comparison independently
and check presence, the first rounding collision and signed instants.
For a staged mark the [key checker](rbo_verifier/plan_schema.py) rejects
an implicit conversion that could create a NULL or change a value.
The [witness search](rbo_verifier/witness_search.py) can try one row with
a quiet NaN or one in each floating comparison slot. Only a separate
fixed-input replay can confirm the candidate.

The check also admits an unordered scan followed by a terminal slice
when the entire projection, order and slice match. It excludes a prefix
inside either input that could change the set of parameters or candidates.

For a positive filter the prover can recognize the corresponding left
semijoin over a dependent join. It checks that the domain groups exact
column copies from the same outer input, that every parameter is attached
with the correct NULL semantics, and that IN has exactly one additional
ordinary equality to the body result. The body must return the same bag
on repeated invocations, or the outer input must have at most one row per
parameter tuple with deterministic shared inputs. This condition matters
when LIMIT can choose independently for duplicate outer rows. The
verifier reconstructs the filter, validates it and compares the entire
plan including its body and consumers under the required bag observation.

For a positive filter, [Boolean lookup expansion](rbo_verifier/boolean_lookup.py)
can also build this parameter domain directly from the original invocation.
It carries the tuple through each UNION ALL arm and through grouped counts
and HAVING. A complete sort leaves membership unchanged. For an ordered
slice the selected values must be repeatable, even at a cut through peers.
The [tests](ut/test_logical_congruence.py) compare the expanded result
against the row evaluator and change one arm, the HAVING threshold or the
NULL comparison to check that the verifier rejects the changed semantics.

For `x IN (SELECT value FROM items WHERE items.k = outer.k)`, the
eligible values depend on `outer.k` alone. The optimizer may transport
`x` into the body anyway. A [smaller domain](rbo_verifier/boolean_lookup.py)
can omit `x` if neither the predicate nor the element expression reads it.
For a bound body the proof deletes only its binding and unchecked identity
copies, then revalidates the whole plan. Any remaining read, even in a
single [union arm](ut/test_boolean_lookup.py), blocks this candidate.
The reduced body must still be repeatable for the smaller parameter tuple.
The final membership test compares each occurrence's own `x` to the
selected values using ordinary equality.

For a projected `IN`, a left join to distinct eligible elements must
match **at most one** element per probe. [Decimal alignment](rbo_verifier/decimal.py)
can saturate two distinct coefficients to the same infinity. The
[marker proof](rbo_verifier/boolean_lookup.py) requires exact alignment
when the marker is unique by element. A mark join or semijoin can
consume multiple hits without multiplying the outer row. Their comparisons
still use the actual alignment, including any saturation.

On a miss, the result is NULL if any eligible member is NULL or a NULL
needle sees a nonempty set. An ordinary `x = x` can test presence only
when every present input compares equal to itself. For a Decimal needle
the proof traces copies to an integer cast, which can return infinity
but never NaN. Otherwise the proof uses a direct presence test. A NaN
needle is present and may miss every member. A copied NaN **parameter**
must still retrieve its own group. The [row checks](ut/test_boolean_lookup.py)
exercise all three distinctions.

A grouped Boolean lookup can carry the parameters as inner columns if
every disjunct that passes the filter fixes the same complete tuple by
equality. The [expansion](rbo_verifier/boolean_lookup.py) retains
the substituted equality, including `k = k` to reject NULL. Grouping and
HAVING must keep different parameter tuples separate. Independent sibling
lookups can be compared after each expansion. Each candidate still needs
a validated comparison of the entire result.

For an unordered `UNION ALL` with private arms, the
[lateral expansion](rbo_verifier/lateral_expansion.py) carries the
distinct parameter tuple through every grouping set. It follows the
actual member's position on every port. An empty grouping set emits
one row even when there were no inputs. Grouping by parameters instead
loses that row. This is safe only when its tested value is a literal
NULL, the sole reader is a semi or anti join on ordinary member equality,
and no other inner field can affect the test. A NULL cannot supply a
match. [Negative controls](ut/test_boolean_lookup.py) change the value,
test existence or compare NULLs by identity. Reviewed native pure UDFs
in the input are total under their [contract](contracts/EXTERNAL_ASSUMPTIONS.md#native-pure-udf-contracts).
The proof retains their arguments and uses no property of the result.

Nested lookups retain their invocation site. An IN inside a scalar
aggregate's input filter tests the original inner row. A top-level
scalar body can invoke a correlated scalar leaf. Each leaf binds only
columns of its immediate consumer, including any explicit copy of a
grandparent key. The leaf has one consumer and no child bindings.
The [row evaluator](rbo_verifier/relation.py) passes down the shared
work budget and gates the leaf's cardinality error on the presence of
both caller rows. [Tests](ut/test_subplans.py) vary each capture, reverse
the binding declarations and suppress a duplicate lookup at either level.

For nested scalar aggregates the [structural proof](rbo_verifier/nested_lookup.py)
follows one chain of total calls. The child receives the same integer
parameter tuple from the caller's filtered rows. Each call computes a
repeatable global reduction. The proof enumerates eligible rows from
the outside in, then attaches one result per tuple from the inside out.
It preserves duplicate callers and checks every use of the result.

The [grouping rule](rbo_verifier/grouped_lookup.py) can use the inner
keys directly if every passing branch requires ordinary equality and
the arguments are used only for matching. All levels then agree on
the same mathematical integers, including across widths. Every empty
lookup must yield NULL. The domain form instead retains the actual
typed tuple at each call and restores empty groups before computing
the returned expression, including zero for COUNT. Both forms require
a complete match to the other plan. The [tests](ut/test_nested_lookup.py)
substitute another capture, admit missing keys, count the wrong field
and introduce a nondeterministic choice.

For a scalar
inside a positive IN filter, replacing its result with MIN requires an
independent proof of at most one row per parameter tuple. For an empty
aggregate input, a strict filter can discard a missing group when the
compared scalar is a direct copy of a result such as MAX that returns
NULL. COUNT returns zero on empty input, so it cannot use this argument.

When several independent IN expressions share a projection, they can
use the original input to enumerate lookup keys. Each earlier lookup
preserves every outer occurrence. Its distinct marker lookup contributes
one row and its global counts, if needed, contribute exactly one even
on empty input. Each expression retains its own match and NULL evidence.
An alternative expansion can read the entire preceding result to collect
its keys. Both inputs contain the same outer occurrences. The verifier
only extends one prefix of calls, so it avoids trying every combination
of these choices. A prior call that remains in the source must still
match the target, for example through a direct mark join.

The [reattachment check](rbo_verifier/types.py) asks whether every key
matches an exact copy of itself. An ordinary equality can lose a NULL
or a Decimal NaN. In the [negative control](ut/test_logical_congruence.py)
the outer and inner tables each have one required Decimal NaN. The body
uses grouping equality and finds the inner row. An ordinary semijoin on
the parameter loses that result. Both the automatic bag comparison and
explicit SMT must return this one-row counterexample.

On the tested side of a semi or anti join, only the set of matching keys
matters when the residual condition is TRUE. A private key-only group
preserves this set. A positive `ROW_NUMBER` prefix does too if every tested
field copies a partition key. Each nonempty partition keeps a first row
and every row in the partition has the same tested values. The
[support check](rbo_verifier/subquery_rules.py) retains the window and
requires a full plan comparison after removing the filter. With no
partition key or a prefix of zero, the [row tests](ut/test_join_lifting.py)
find a missing match. Both logical and folded endpoints use this check.

An EXISTS inside an OR can instead become a left join that marks matches
with TRUE. Its right side uses LateralApply over distinct outer keys and
keeps one copy of each key with a match. The prover traces both the probe
and the domain through column copies to the same producer. The join must
compare the entire tuple by ordinary equality. Each predicate disjunct
must equate every parameter to the same integer or string field of a
closed, repeatable inner input.

The prover can then collect matching keys directly from the inner rows.
It substitutes the corresponding inner fields for the parameters and
retains the full filter. In particular, `k = k` still rejects NULL.
Only in a total positive filter conjunct can the prover spell that
ordinary comparison as `Exists(k)`. It keeps all other conjuncts.
A left mark join needs only the hit set and retains the probe stream.
Extra inner keys cannot match any outer row. DISTINCT prevents multiple
hits from duplicating an outer row, while duplicate probes each retain
their own marker. The prover validates the new plan, checks the join
schemas and every consumer for sensitivity to row order, then compares
both complete plans. A downstream AVG must still pass its rounding check
at the requested bound.

The prover can also compare a rewrite inside a retained Boolean subquery.
It matches every outer operator, the consumer, the lookup operands and
the typed captures with a placeholder at the invocation site. It then
compares both private bodies using a fresh query parameter for each
captured column. These parameters range over the full scalar domain and
have distinct names from external query parameters. For IN it proves
equality of the bags of selected values. For EXISTS a constant projection
compares the numbers of qualifying rows. The body and its enclosing plan
must have disjoint operator occurrences, and any capture-free input
shared across invocations must be deterministic. Both the enclosure
comparison and an independent pre-evaluation bag proof must succeed.

For a correlated scalar, the logical algebra can interpret the body in a
separate row scope. Each captured column has a typed formal argument.
The result describes the full bag of rows, including empty results, for
a fixed argument tuple and database. This path requires deterministic
operators and order-independent reductions at the stated bound. Nested
subquery calls, window choices and checked concatenations require other
proofs. The body can return zero or one row when a full key is fixed by
the formal parameters. Ordinary equality implies both keys are present.
A NULL-safe comparison can fix a key to NULL, so a nullable unique key
with NULLs distinct may still match several rows. For a possibly
multirow body, the error-aware proof requires the same consumer input
bag, argument expressions and body on both sides. A terminal filter or
observed direct projection may be followed by column copies and an
unlimited sort. This retains the rows on which a second lookup result
raises the scalar-cardinality error.

For a row-valued scalar lookup the bag prover can bound the number of
matches for each specific tuple of parameters using keys, predicates,
join multiplicities and table bounds. When the upper bound is one,
grouped MIN returns the sole value and a left join restores NULL for
missing tuples. The bound counts input rows before Uint64 arithmetic.
A full sort in a lookup with at most one row has no effect on the
returned scalar. A checked COUNT in the captured plan can use a bound
on its own grouping input to discharge its cardinality check.

For a limit on the **outer result**, the
[singleton lookup proof](rbo_verifier/subquery_congruence.py) starts with
a scan and total row-wise operations. A single-valued lookup preserves
one occurrence per probe before the scalar filter or projection. That
gives the same bag of qualifying rows. The final comparison retains
the slice and compares its optional order, count, offset and payload,
including all legal tie choices. For an unordered local limit on a
filtered join, the filter must be total and stay below the limit.
Each task can retain the qualifying occurrences needed by the global
slice and fill its remaining prefix arbitrarily. No task needs more
than the global count plus offset. This proof never assumes a
multiple-row lookup succeeds because a limit might hide the error.
At zero rows the same argument applies only when the lookup is total.
There is no first-fetch guarantee. The CLI flags later MiniKQL iterator
failures as a separate execution risk.

On an unresolved physical check, the [endpoint diagnostic](rbo_verifier/endpoint_probe.py)
can use the folded grouping keys to suggest functional dependencies or
per-key row caps. It retains the user's other bounds and runs the
structural proof again on every original routed result slot. A failure
in any slot prevents reporting the restricted proof.

A terminal LIMIT on the outer query can follow a repeatable scalar
lookup, including a keyless aggregate or the ordered selection below.
The [slice check](rbo_verifier/subquery_rules.py) starts at one
unordered scan and follows total row-wise operations to the scalar use.
A single result per invocation preserves that bag. The proof still has
to match all projected values, an optional sort and the outer slice.
A cap below the scalar use cannot be moved by this argument.

An ordered LIMIT 1 with a literal offset also supplies at most one row.
To share it across equal parameter tuples, the scalar can copy an
integral ORDER BY key. Every peer then supplies the same value, including
NULL. A different integral payload is safe if column copies and filters
trace the order back to a complete unique scan key with no possible NULL
ties. The [lookup](rbo_verifier/lateral_expansion.py) computes one slice per
distinct parameter tuple and reattaches the result to all original rows.
Without either guarantee, two invocations on identical outer rows could
legally choose different values. The [row evaluator](ut/test_lateral_expansion.py)
finds a counterexample to sharing that lookup.

When every disjunct requires the same ordinary equality for a parameter,
the prover can group by the corresponding inner column. For a general
total predicate it can form the distinct tuples of outer parameters,
evaluate the full predicate on each tuple and inner row, and group by the
parameter tuple. The domain includes outer rows that could demand the
scalar before the enclosing filter. A null-safe lookup restores missing
groups, yielding zero for COUNT and NULL for MIN, MAX, SUM and AVG before
evaluating the scalar result projections. Grouping a required input can
produce a required aggregate field, which becomes optional at the left
join. A nullable parameter matches its own domain tuple even when the
correlation predicate inside the group uses ordinary SQL comparison.

The parameter tuple can come from the NULL-extended side of an outer
join. Build its domain from the **whole** repeatable outer bag, including
padded rows. Evaluate the original predicate against each distinct tuple
and reattach by every parameter, using NULL-safe equality on nullable
fields. A missing row on one join input can still supply an invocation
whose NULL parameter matches many inner rows. The [outer parameter
tests](ut/test_outer_parameters.py) exercise this with two identical
probes and a matching NULL key.

For a returned scalar or a filter on a repeatable reduction, a single
left join to those nonempty groups
suffices if the final scalar expression always yields NULL on an empty
invocation. The join supplies that NULL directly. COUNT and a non-NULL
default still require the empty-case calculation. Every original probe
keeps its own occurrence, even if several probes share the same summary.
A required comparison can reject a missing group, allowing an inner join.
An `IS NULL` filter can instead select just those rows. The
[filter tests](ut/test_outer_parameters.py) independently change the
join kind and the equality used to reattach a nullable parameter.

An ordinary integer equality can also supply the inner grouping key
when the widths or signs differ. Logical equality compares mathematical
integer values. A fixed parameter can therefore equal at most one
distinct non-NULL inner key, including at the signed and unsigned limits.
The [lookup proof](rbo_verifier/subquery_congruence.py) requires this
equality in every disjunct and retains the NULL rejection. It follows
aliases back from every aggregate argument and every computed field.
If the differently typed parameter is still read outside the equality,
the original parameter domain is required. No narrowing cast or equality
of shuffle hashes follows from this argument.

A projection that returns a correlated aggregate can attach that summary
once per distinct lookup key. The outer input must yield the same bag on
each use, the aggregate must be total and independent of visitation order
at the requested bound, and every consumer must tolerate the lookup's
row order. Each original row keeps its own projected values. A filtered
lookup may also compute summaries for extra outer keys under these
conditions. The comparison checks the full returned columns, final sort
and multiplicities against the physical plan.

For logical inlining and decorrelation, the verifier can derive a grouped
lookup on either side of the comparison. A LateralApply must compute one
global aggregate for each parameter tuple. Every qualifying inner row
must determine those parameters by equality. The proof retains the whole
predicate, including its treatment of NULLs. A shared input may itself
contain grouping if the reduction is total and independent of visitation
order. A COUNT over a Void marker still counts every row. Decimal result
maps run after restoration of the empty group's value.

The verifier checks the new groups even for keys that no outer row requests.
It then checks all consumers of each restored lookup in the validated plan,
where uniqueness of the grouped keys can bound downstream sums. A positive
LIMIT over a single global aggregate cannot select between rows. A LIMIT
on the lookup itself can expose order and prevents this proof. A closed
IN subplan consumes a bag, so the lookup may appear inside its set. The
proof keeps all membership bindings and excludes membership calls in the
parameterized body. It compares both complete plans after normalization.

Bound parameters can also occur in typed expressions feeding aggregate
arguments, such as `MAX(inner.c - outer.b)`. The grouped proof restores
the bound fields immediately after filtering. Each projection then
evaluates in its original field scope. Separate copies of the grouping
keys survive later projections that rename or redefine a bound field.

A direct EXISTS or NOT EXISTS filter can use the same domain and a semi
or anti join to retain the multiplicity of the outer input. The prover
checks that repeated reads of the domain source give the same bag.
Each candidate must pass IR validation and a separate comparison against
the other plan. Logical rule comparisons use this step with a bag
observation, including underneath an independently checked terminal sort.

For a logical top K directly over an unordered UNION ALL, the terminal
proof can compare the input bags before local limits. To omit an arm's
local top K, the checker requires matching keys through the union's
positional mapping, the same directions and NULL ordering, and a local
limit of at least K. The union and each omitted sort must have only one consumer.
Plans with subplans or lateral calls stay outside this reduction.

Restrict any legal global ordering to each arm. Its local prefix contains
every occurrence needed for the first K global rows, including tied rows
and duplicates. Conversely, for any local choices, each discarded row
has at least K predecessors in its arm. Place it after those predecessors
within its tie group to extend the global prefix to the full input.
Only the arm sorts immediately below the terminal union qualify. If the
input bag comparison fails and a limit can hide the difference, the
verifier checks the original plans before reporting a counterexample.

A logical dependent join can also contain a global aggregate below its
right output projections. Each left row invokes the body once and gets one
right row, even for an empty aggregate input. For bag comparison the
verifier can evaluate the body once per distinct tuple of bound values.
It carries the tuple separately through the body's filters and projections,
groups by it, and joins the results back to every original left occurrence
using NULL-safe equality. COUNT recovers zero before the right output
expressions run. If both sides expose the same field name, the right
projections see their own value and the dependent join exposes the left
value. The expansion requires repeatable input bags, total row-local
expressions and bag-insensitive consumers on every path from the join.
A LIMIT, a window that can see input order, or an unresolved checked
projection on a shared path prevents it.
The comparison of the resulting bags separately checks aggregate arithmetic
at the requested bound.

For a body with GROUP BY, each invocation emits one row per nonempty
group and nothing on empty input. The [expansion](rbo_verifier/lateral_expansion.py)
can carry all outer fields as additional grouping keys if a complete
null-safe key separates the invocations. It traces aliases back to the
outer grouping and requires all its keys to survive. Dropping a key can
combine distinct invocations and multiply COUNT. The [row-model tests](ut/test_lateral_expansion.py)
exercise this failure, a changed HAVING predicate, shadowed columns and
the different empty-input behavior of a global COUNT.

#### Removing a DISTINCT lookup domain

Consider a lookup restricted to the distinct keys of an outer table.
Each requested key has exactly one entry in that domain. The
[domain proof](rbo_verifier/dependent_domain.py) traces every key back to
the probe and reconstructs it from a mandatory equality inside the
lookup, preserving the original NULL test. Dropping the domain can add
unrequested groups. No operator can mix them with a requested group,
no additional group can fail and the probe must discard them all.
The [tests](ut/test_dependent_domain.py) change each of these premises.

For one-to-one bindings by ordinary equality, substitution leaves a
test `x = x` on each inner key. On [reflexive types](rbo_verifier/types.py),
including Bool, this has the same positive filter effect as `x IS NOT NULL`.
A Decimal key needs the full test because NaN is present. If the entire
filter consists of these equalities, an alternative proof transfers them
to the corresponding probe keys. Ordinary equality at those links rejects
every NULL or NaN group, even after grouping. All other keys retain their
original comparison. Only groups separated by the complete tuple can be
added, and their computations are checked for errors before comparison.
Residuals, NULL-safe bindings and a changed attachment block the transfer.

For a scalar aggregate a plain left join supplies NULL on a miss. The
prover checks the entire scalar result on empty input before allowing
this form. SUM, AVG, MIN and MAX return NULL, while COUNT returns zero.
Column copies and strict arithmetic can propagate a known NULL.
`COALESCE(SUM(v), 0)` must still return zero on a miss. Moving that
computation below the join loses the default, as the
[missing-group test](ut/test_logical_congruence.py) checks with Z3.

If there is already a DISTINCT domain attached to the probe, the grouped
lookup must be its only use. The domain and the probe must trace back
to the same producer through column copies. All parameter keys must
match themselves, including NULL when possible. A missing group keeps
the probe's own key values. Every exposed payload field must be NULL.
The verifier checks totality, order independence of the new groups and
all consumers before comparing the two complete plans.

For a row-valued dependent join with a total filter and projections, the
verifier can evaluate the body over the product of the original outer bag
and a repeatable inner bag. Each matching inner occurrence contributes a
row to that outer occurrence. A full inner sort can be dropped when every
consumer observes only the bag. A sort with a row limit must retain its
selection semantics. See [lateral expansion](rbo_verifier/lateral_expansion.py)
for the transformations, [shared premises](rbo_verifier/subquery_rules.py)
for the consumer and alias checks and [subquery congruence](rbo_verifier/subquery_congruence.py)
for the final comparison.

An inner, left, cross, left semi or left anti join can occur on this
path. Every output descends from a left row and keeps the parameters of
that invocation. A right-only output would have no such row. The right
input must be closed and repeatable. For a grouped or checked right
input the verifier also checks totality at the requested bound, even if
the outer input could be empty. A nested domain can depend on the outer
parameters. The [domain proof](rbo_verifier/dependent_domain.py) first
checks the local substitution, then expands the enclosing invocation and
checks the resulting input again.

Inside a lateral filter a positive `IN` or `EXISTS` conjunct can become
a left semijoin. The filter keeps a row exactly when an eligible match
exists. Duplicate matches cannot multiply that row. For `IN`, a NULL
needle or a NULL member cannot supply a TRUE comparison. The rule keeps
all other conjuncts and requires total predicates. It excludes negation,
disjunction and projected Boolean values, where distinguishing FALSE
from UNKNOWN could matter.

For a literal LIMIT with optional OFFSET inside a dependent join, a
complete outer key lets the verifier number rows separately for each
invocation. A full integral sort supplies the same keys, directions and
NULL placement. An unsorted scan permits every order. Each invocation's
legal ordering of peers extends to an ordering of the combined input by
interleaving partitions. Restricting that order to a partition recovers
one legal order for the invocation. No keys may merge two invocations.

The selected rows satisfy `n > offset AND n - offset <= count`, with
one-based row numbers. The lower bound excludes unsigned subtraction
wrap on selected rows. The algebra separately checks that each partition
fits in Uint64 and rejects repeated visits to a shared window. A keyed
ROW_NUMBER above the join can choose its own peer order. With neither
partition nor order keys it may depend on the input sequence, so the
expansion stops. [Tests against the explicit model](ut/test_lateral_expansion.py)
cover ties, missing partition keys, reversed order, an offset and a
count whose sum with that offset would overflow.

When comparing with EXISTS, the right side of a semi or anti join can
discard a positive prefix without OFFSET if it has no other consumer.
Every match must depend solely on the invocation's outer fields. Any
nonempty prefix retains those fields. A predicate on a selected row's
payload, a zero limit or a checked limit blocks this step. Both the
remaining body and the reattachment still require independent proofs.
The same existence check can skip grouping by a nonempty key without
aggregate functions. Each nonempty input produces at least one group.
Global COUNT would produce a row on empty input and stays in the plan.

For either direction of a semi or anti join, the
[match check](rbo_verifier/subquery_rules.py) can preserve the set of
tested keys without preserving duplicate counts. It requires a private
input, no residual predicate and integer, Boolean or string keys. A
nonempty grouping key with no reductions preserves the set. So does
`ROW_NUMBER <= K` for positive K when every tested key is a copy of a
partition column. Each nonempty partition retains at least one match.
The Window remains in the proof, including its capacity checks.

A [physical COUNT](rbo_verifier/physical_folding.py) over a gathered
prefix observes only the retained size when every counted value is
required and the intervening projection is total. For shard sizes
`nᵢ`, global limit `K > 0` and per-shard cap `B ≥ K`,
`min(K, Σ min(nᵢ, B)) = min(K, Σ nᵢ)`. Either no shard loses a row or
one shard alone supplies at least K rows. A serial UnionAll must gather
the shards before the global limit. The limit, projection and COUNT
each run on one task. OFFSET, shared prefixes, DISTINCT and checked
projections prevent this substitution.

An unordered UNION ALL inside a dependent join can distribute the
invocation across arms. The outer bag must be repeatable because each
arm reads it separately. The verifier traces each arm's own parameter
bindings and column positions, carries the outer fields through every
arm and preserves the multiplicity of each occurrence. Checked or
choice-dependent arms are outside this rule. The [negative test](ut/test_lateral_expansion.py)
switches a single arm from a parameter to an inner column of the same type.

### Native archive evidence

The [native adapter](native_adapter/constant_context.py) can establish
equality under both bag and sequence observation. Identical archive bytes
denote the same set of executions, even when the program can fail or
choose among several orders. For distinct bytes the adapter checks the
native context, including operator properties, binding scopes and expression
sharing. For instance, replacing `7 + 3` by `10` in a filter requires
equal typed values at a value operand. A changed join algorithm or NULL
comparison cannot be justified by this fold.

The [driver](rbo_verifier/driver.py) binds the check to the loaded pair
before any normalization. The [evidence check](rbo_verifier/native_context.py)
requires both hashes in order and the corresponding snapshots. The loader
and expression checker remain trusted. The binding protects against a stale
result or a miswired callback. In the [negative test](ut/test_row_lifting.py)
the plans have the same topology, yet `x > 10` and `x >= 10` differ on
`x = 10`. Neither a proof label nor evidence for another pair suffices.

### Unstaged CBO joins

The native archive records the assigned properties and preserves the
difference between an absent shuffle decision and an explicitly empty key
list. For a MapJoin the right input is broadcast. Each preserved left row
has one owner, with its complete set of right matches. This covers inner,
left, left semi and left anti joins. For a GraceJoin with two nonempty hash
routes, the vectors must have equal length and each position must use a
pair of equality keys with matching representations. Hash propagation
assigns the same function to both incoming shuffles. An eliminated shuffle
would additionally require the partitioning of its producer.
[Stage assignment](../rules/assign_stages.cpp) and
[hash propagation](../rules/propagate_hash_func_stage.cpp)

For [floating join keys](native_adapter/relational.py) the adapter emits
a scalar condition inside the join. The [IR](rbo_verifier/plan_schema.py)
keeps floating slots out of the list of exact keys. If two
integers compare equal to a common floating value, no rule can use those
comparisons to substitute one original integer for the other.

* [GetJoinKeyTypes](../kqp_rbo_utils.cpp) selects the common type for
  symmetric joins and the retained type for sided joins. A logical key
  uses the promoted comparison. Once an implementation has been selected,
  the adapter checks a materialized conversion or, for ordinary keys on
  a captured `BlockHashJoin`, the conversion in
  [PrepareJoinKeys](../physical_conversion/kqp_rbo_physical_join_builder.cpp).
  In the latter case the conversion affects only the match predicate.
  Original payloads and exchange columns stay unchanged. A `StrictCast`
  from an integer to a floating slot gives the promoted operand.
  [ExpandOptionalDataCast](../physical_conversion/kqp_rbo_physical_strict_cast.cpp)
  tests the original integer against its converted value by promoting it
  again. This succeeds even when the conversion rounded the integer.
  The reverse conversion can lose a match. For example, `2²⁴+1`
  compares equal to the Float `2²⁴` after rounding. Narrowing the Float
  to Int32 and comparing integers instead loses this match. The
  [search](rbo_verifier/witness_search.py) tries this first rounding
  collision in either width. It discards the hint before checking the
  two result sets on the fixed input. See the
  [engine reproducer](runtime_ut/rounded-join-keys.md).
* [YQL join keys](../../../../../../yql/essentials/docs/en/syntax/join.md)
  group NaNs together. [BlockHashJoin](../../../../../library/yql/dq/comp_nodes/hash_join_utils/tuple.h)
  also canonicalizes both zeros and keeps the original payload for output.
  Group equality followed by a presence test when both operands are optional
  implements ordinary keys. A null-equal key omits that test. Mixed
  null-equal types and unconfirmed physical implementations are refused.
* A broadcast needs no equality of hash destinations. For a shuffle
  assignment the original key vector, including implicit defaults, must
  use only exact pairs in order. A converted shuffle key needs a Final
  capture that shows the projections and both exchanges.

An unstaged join with a selected algorithm can also carry the query's
effective `join_settings.use_block_hash_join`. For the admitted kinds,
MapJoin and GraceJoin select the block implementation when this setting
is true. The physical builder accepts the reviewed integer and string key
types, keeps optional keys for null-safe comparison, and passes `EqualNulls`
at the individual marked key positions. Changing the local MapJoin kernel
to a block hash join keeps the assigned right broadcast. A missing or
disabled setting leaves the null-safe comparison unresolved. Unstaged
residual filters still require a model of their evaluation.
[Physical join builder](../physical_conversion/kqp_rbo_physical_join_builder.cpp)

The independent row interpretation requires total row expressions and
bag-determined operators throughout. An explicitly unordered unsliced
result observes the complete bag. An empty null-safe unique key at the
root proves there is at most one row. This permits an unsorted result
such as a scalar COUNT. Every operator below it still passes the same
checks, including limits, error guards and reductions.

There are two ways to justify a terminal order. First, the order may
determine every visible value in a tie or cover a null-safe unique
key. A projection can forward such a key, a grouped aggregate supplies its
grouping key, and a join can preserve a key when every preserved occurrence
has at most one partner. A nullable NULLS DISTINCT key alone cannot
establish uniqueness in a sort tie.

Second, a complete logical Sort above an assigned join can preserve the
entire set of peer orders. [AssignStage](../rules/assign_stages.cpp)
gives Sort a separate stage with a serial UnionAll input. The
[gather](rbo_verifier/stages.py) sends every occurrence to one task.
The [sort evaluator](rbo_verifier/sorting.py) permits every permutation
within each peer group independently of the order in which the join
visited those rows. Thus any allowed sequence can be reproduced after
a change of join visitation. A literal TopSort observes the corresponding
prefix, even if it splits a peer group. A particular execution can return
a different peer.

This second argument requires the other checks to have passed without
additional group bounds. The [terminal check](rbo_verifier/terminal_order.py)
requires visible keys and a private path of direct result projections,
allowing optional lifts. The comparison retains the sort and its limit.
The [stage test](ut/test_stage_compaction.py) varies task placement,
visitation, NULLs and direction and checks every prefix of a tied group.

For a complete grouped input **below** an inner join, the
[grouped join check](rbo_verifier/grouped_join.py) can instead establish
`native_grouped_join_congruence`. The two plans may differ in join assignment,
in a direct column copy above the join, or in unused read columns. The
adapter must already have checked the join routes, NULL matching, payload
uses and the final sort. Each outstanding obligation must identify the
right-hand reduction, its exact input and its keys. An unresolved tie,
scalar guard or routing check prevents this proof.

The checker matches private branches down to full reads with the same
storage and all live bindings. It compares all grouping keys and traits,
including hidden states. For each execution on one side, replay the same
stored occurrences, visits and partial sums on the other. The join routes
consume the outputs of the two branches. They can permute matches but
cannot change a reduction inside either branch. Matching the entire right
key gives at most one partner per left occurrence. The per-scan bound
keeps counts and positions within Uint64. An optional RANK depends on
the number of strictly preceding occurrences, which the matching bag
fixes. The full terminal sort fixes the observed rows. The same argument
works in reverse, including for rounded values. This argument cannot
justify replacing a window by an aggregate or changing a reduction input.

An unproved scalar COUNT check on an assigned join still blocks the
ordinary proof. If every remaining requirement is such a check, the
[guard diagnostic](rbo_verifier/guard_probe.py) can explain the exclusion.
The explicit evaluator must find exactly one matched check on each
side, with every required projection accounted for by its node ID.
The checker proves equivalence where the guards are safe at the requested
bound, including COUNT capacity. A two-row witness for an unused failing
group then gives `UNKNOWN`. Neither the witness nor the proof determines
when the assigned join checks that group.

The [timing command](native_adapter/scalar_diagnostic.py) may instead
compare the plans under a stated producer or consumer assumption.
Both paths require an independent logical observation. A sort tie,
a possible partition counter overflow or any other unresolved native
requirement blocks this treatment.

For [set operations](native_adapter/tests/test_set_operations.py), a direct
packed column is a total projection. The join compares String keys.
The original Decimal may travel beside the packed key and feed a
`DistinctAll` that only aliases group keys. Every peer then has the same
scaled code or is NULL, so changing the order cannot change the chosen
value. The projection check rejects a failing child of the packer.
Ordinary joins and sorts on Decimal remain outside this CBO proof.

On an inner join, sorting by one of two equal integer keys also fixes
the other key. A NULL-safe match can have two NULLs. A fixed key that
identifies one partner fixes its entire payload even if the other input
has duplicates. This implication stops at an outer join since unmatched
rows acquire NULLs. Integer division of total operands is a total
optional expression here. A zero divisor or signed overflow yields NULL.

#### Counting ordered window rows

When a joined count feeds further count windows, the
[window proof](native_adapter/window_partition.py) checks the selected
join routes and NULL policy through the same adapter. It requires a
single grouped join back to the full scan, integer keys, direct count
arguments or COUNT(*), and a unique final sort. RANGE counts whole
peer groups on one order key. ROWS requires partition and order keys
that jointly identify a stored occurrence. At the requested bound, all
positions and counts must fit Uint64. Only after these checks may
`native_window_count_order` replay the remaining operations.

When the independent sort argument is unavailable, the
[terminal sort check](native_adapter/cbo.py) follows direct and
computed outputs back through projections. A full sort includes every
peer, so a filter above it keeps the same number of peers regardless
of their order. A literal TopSort can cut through a tie. Its peers
must agree on the inputs to every later filter as well as the visible
outputs. Otherwise the choice of a peer could change the row count.
The rule excludes a limited sort below another sort or join.

If a tie could matter, the checker must bound the input at one row
per complete sort tuple, including NULLs. For example, suppose an
inner join on `s.b = t.b` groups by `(s.b, t.c)` and orders by `s.b`.
When each `t.b` admits one row at most, fixing `s.b` fixes `t.c`.
Duplicate rows from `s` contribute to the same group. Uniqueness of
`s.b` alone would still allow several different values of `t.c`.
The [cardinality check](rbo_verifier/row_cardinality.py) uses only
fields fixed before any join introduces multiple choices. A dependency
derived from the predicates of this input applies only to the requested
grouping operator. [Tests](ut/test_row_cardinality.py) cover both
join directions, nullable keys and null-safe comparisons.

Packing a join tree can temporarily remove a logical SUM annotation.
The [type rule](rbo_verifier/types.py) follows YQL `GetSumResultType`
for integer and Decimal inputs. A scalar SUM can see empty input and
therefore has an optional result. A grouped SUM retains input optionality.
Inference requires the original unsplit phase without Unwrap. A final
SUM may merge partial COUNTs and needs a separate empty-input rule.
Across a change in join visitation, [the adapter](native_adapter/cbo.py)
admits integer SUM because addition modulo 2⁶⁴ is associative and
commutative. The input bag also determines duplicate elimination and
whether any non-NULL input exists.

For integer AVG, at most two inputs allow one binary64 addition in
either order. For Decimal SUM and AVG, the group size times the largest
finite input magnitude must fit the widened accumulator, even when
signs cancel. Counts must fit Uint64. The adapter keeps these as
per-group obligations and [checks them at each bound](rbo_verifier/admission.py).
Projections, filters, sorts and nonempty grouping keys cannot increase
the scan bound. A global aggregation has at most one output. A join
requires an independent cardinality argument. The new Decimal and
Double values may travel through copies but cannot be used to compare,
sort, filter or group rows in this proof.

An `Ensure` that tests scalar cardinality must name a COUNT from the
immediate grouping operator. A null-safe input key covered by the group
proves that the COUNT is at most one. Otherwise, the adapter records
the bound it still needs on that group's input. For a [single selected
ROW_NUMBER](rbo_verifier/group_cardinality.py) it instead needs a bound
of 2⁶⁴−1 on the size of the original window partition. A counter that
wraps could assign the selected position twice. The [pair checker](rbo_verifier/driver.py)
checks every outstanding bound on both sides using the current table
restrictions, even when a sweep reuses the loaded snapshots. A standalone
export cannot discard these obligations. The row check stays unavailable
if any obligation is unproved or a separate native restriction applies.

When visitation, guarded evaluation or the unresolved block implementation
matters, the verifier can still compare complete native programs by
identity or substitute equal closed scalar values in the same native
context. Both typed interfaces and the original observation must validate.
The contextual proof retains the join's exact properties, keys, ports and
expression sites. A failed contextual check yields an unsupported result.
Only an independently interpretable boundary can supply a row-level witness
or a nonempty-output diagnostic. [Offline join checks](native_adapter/cbo.py)

### Non-NULL input restrictions

`--not-null TABLE.COLUMN` applies to a stored column in every present
row of the named base table. [The bounds reader](rbo_verifier/bounds.py)
checks the name against the catalog. A synchronous index reading that
column inherits the premise from its base table. The constraint changes
neither the declared SQL type nor any NULL introduced by a join.

[Row construction](rbo_verifier/database.py) asserts the implication
from presence to a non-NULL cell. The logical proof may use the fact at
the scan. For an `Unwrap` diagnostic, [the lineage check](rbo_verifier/distinct_unwrap.py)
traces copies to stored columns and stops at computed values and joins.
[The endpoint check](rbo_verifier/endpoint_probe.py) must prove every
result slot again under the proposed restrictions. It reports these
premises and replay arguments separately. The original inconclusive
verdict stands.

### Checking a nullable input before discarding rows

When every checked field is returned on every present row, a NULL
necessarily fails the query. The [demand check](rbo_verifier/logical_scalar.py)
follows direct copies and sorts from the original logical output, before
removing a common terminal. An unoffset, positive literal page is safe
only if every possible input slot at the checked projection fits on
every such page. Check this for each execution on the unreduced input.
The [evaluator](rbo_verifier/evaluation.py) then keeps the projection's
error as an observable result. A hidden check, filter, subplan, offset or
possibly truncating page still needs the totality check below.

A checked `Unwrap` in a row-local projection above a scan can encounter
a NULL that never appears in the final page. The
[logical reduction](rbo_verifier/unwrap_guard.py) keeps a separate
[obligation](rbo_verifier/outcomes.py) for each side, projection and
exact tuple of checked input fields. Any violating occurrence can be
kept on its own because every operation below that site is total and
row-local. A limit, join, window or earlier partial projection on this
path prevents the argument.

On the admitted domain, a filter requiring every checked field to be
present just before that projection passes every input. Revalidate
both plans with those filters and compare the entire result, including
any order and page, at the requested bound. Only then may the solver
check each original NULL obligation with one row per table. Any missing,
duplicate, extra or altered obligation invalidates the reduction. A
reachable NULL leaves the result inconclusive. The
[negative controls](ut/test_unwrap_guard.py) include a reversed sort
which needs two input rows to expose.

The [timing diagnostic](rbo_verifier/unwrap_timing.py) carries the
original nullable fields to the result through aliases. All checked
outputs must reach the result and none can feed a filter or sort key.
It looks for a present NULL at a projection and a clean result on
**both** sides when only returned rows are checked. Every reported
effect must hold across all enabled choices of tied rows. A second
solver query checks the same pattern on the proposed input. The output
lists the sides that fail if each projection checks all its input.
An example with both sides listed shows sensitivity to timing even
when the early checks agree. The unrestricted verdict stays `UNKNOWN`.
Any `--not-null` suggestion comes from a separate proof of the complete
observation with that restriction.

### Checked DISTINCT keys

A direct Unwrap can fail on a present NULL. The
[demand check](rbo_verifier/distinct_unwrap.py) follows each checked
output from a full scan to a returned column, either directly or through
DISTINCT keys. It allows copies, complete sorts and routes that consume
all occurrences. A direct result evaluates every returned value. DISTINCT
also needs the key for every occurrence, including duplicates.
A hidden checked column, filter, limit, other aggregate or non-total sibling
expression blocks this inference. The [row evaluator](rbo_verifier/relation.py)
includes the NULL error in the result of each task that sees it.

The structural proof checks the original endpoints and the folded
physical plan. They must all fail for the same set of stored table and
column pairs. A NULL in any checked column makes both endpoints fail.
Otherwise a filter testing the presence of all those columns passes
every row. Insert that filter before each checked projection, retain
the Unwrap, revalidate the two logical plans and compare their complete
results. The ordinary proof now sees each Unwrap's non-NULL input.
Together the two cases cover every legal database.

The [tests](ut/test_physical_congruence.py) compare the proof to
explicit SMT. Checking an extra column changes just the failure case.
Changing a default changes successful values. Removing a shuffle can
produce duplicate groups even with identical checked columns.

### One-row SMT for DISTINCT and LIMIT

[The reduction](rbo_verifier/row_lifting.py) checks both plans on one
arbitrary occurrence of the same base table. All input constraints must
hold on every singleton subset of a legal table. This includes per-key
caps, functional dependencies and absolute sum bounds. Every scalar in
the body is a total function of a single input row and shared parameters.
This includes [reviewed pure calls](contracts/EXTERNAL_ASSUMPTIONS.md).
The prover evaluates both original plans with one symbolic slot. An absent
slot covers the empty input.

Each body independently emits zero or one visible tuple per occurrence.
Take the bag union of those outputs. Both plans must apply the same
optional steps to that bag, in this order.

1. A key-only grouping or DISTINCT may retain one occurrence of each
   **visible tuple**. Trace the output through aliases and optional lifts.
   The surviving fields must cover the entire grouping key, including
   fields with NULL values. An extra hidden key can split two identical
   visible tuples into different groups.
2. A positive literal LIMIT with no offset can choose an unordered
   subbag of the specified size or the full bag if smaller. Equal bags
   give the same possible subbags. A filter above this step could remove
   the chosen row. A pushed limit, ordered input, window or checked
   cardinality can also invalidate the reduction.

On one occurrence both steps preserve the body output. Thus an
inequivalent singleton is a genuine distinguishing input under the model.
Conversely, agreement on all legal singletons gives equal input bags
for the two steps and hence equal result languages. [Tests](ut/test_row_lifting.py)
compare this argument with the full evaluator and exercise pairs that
first disagree on two or three rows.

For an ordered result, `single_row_ordered_smt` admits a different
suffix. There must be exactly one sort with a nonempty key. Its full
comparator must agree by visible output position, direction, NULL
placement and comparison mode. Only direct copies identify these
positions. Both sides select the same positive prefix or both keep
the entire sequence. A TopSort and successive positive literal limits
select the minimum of their counts. Reject offsets, filters above the
sort, caps below it, checked maps, grouping and windows.

Total projections after this sort compute one visible tuple per row.
As the key remains visible, mapping the sorted sequence gives precisely
the possible sorted sequences of the mapped bag. Every permutation of
visible peers can be lifted by assigning each occurrence to its input
row. Singleton equality therefore implies identical peer groups and
identical possible prefixes, even if a tie straddles the cut. For Double
the singleton comparison preserves the bits. The conclusion compares
sets of outcomes and permits the two executions to pick different peers.

For a physical endpoint the [stage proof](rbo_verifier/physical_folding.py)
first checks placement and any pushed limits at the **original** bound.
It must reconstruct the same bag or ordered suffix, including the
global limit. The solver then evaluates the original Initial
and staged Final on a singleton. An undersized local cap and an
incorrectly partitioned DISTINCT can each agree on all singleton
inputs. The tests show the first differences with two rows and check
that neither case uses the reduction.

For a single projected pure call on an unfiltered stored column, the
[diagnostic](rbo_verifier/row_lifting.py) traces aliases back to the
physical column. When only the function identity changes, equivalence
requires equal nullable results on that column and the same literal
arguments for every legal row. The SMT model can choose functions that
disagree. The reported condition names the exact comparison left to
check. The verdict remains `UNKNOWN` until the concrete functions are
accounted for.

The native adapter can [illustrate that condition](native_adapter/json_example.py)
for JSON_VALUE. The adapter receives the checked function identities,
column and arguments only after the comparison. It has no access to the
solver's choice of opaque function results. Under the explicit subcolumn
hypothesis it evaluates two exactly representable integers at the
ten-significant-digit formatting boundary. The [native replay](json_replay/main.cpp)
independently exercises both conversions on the same batch.

The example uses a single base table. It assigns in-range values to
unused integer fields and empty strings to unused text fields. A two-row
candidate must satisfy every declared unique key, per-key limit and
functional dependency on its concrete values. A nullable unique column
with two equal non-NULL values still constrains the pair. The example
stays within both the table bound and TAKE, so all rows survive selection.
Only a matching DISTINCT can collapse equal strings. The adapter tries
one row if it cannot use two and leaves the example out if neither fits.
The [tests](native_adapter/tests/test_contracts.py) also check reversed
calls, different paths, hidden predicates and a changed LIMIT.

### EXISTS through a set of outer keys

The [existence check](rbo_verifier/existence_join.py) turns a whole
`WHERE EXISTS` or `WHERE NOT EXISTS` filter into a semi or anti join.
Only one binding may be present. Both inputs must be total scan, filter
and projection chains. The join keeps each probe occurrence according to
whether any inner occurrence makes the original predicate true.

A second shape computes matches on a distinct set of outer keys. The
unfiltered domain must read the same stored columns of the same table.
Each probe supplies its own key, even if a filter removes some other
probes. The final NULL-safe link must compare every domain key to its
source. For a floating key any representative of a peer class is valid
only when every use tests equality or presence directly. A computation
on the key bits, even in a predicate, blocks this step.

The proof substitutes the probe fields into the complete match and
validates the resulting plan. [Projection congruence](rbo_verifier/projection_congruence.py)
must still match both inputs, including every scan, predicate and output.
Total grouping, ordering and slicing may follow the test. The complete
suffix must match, including its sequence observation. For a TopSort
with a single, immediate Skip/Take consumer, the sort cap is redundant
when it covers the skipped rows plus every requested row. Each permitted
prefix extends to a full tie order. This step keeps the complete sort,
requires a positive count and checks the sum without integer wraparound.
The [negative cases](ut/test_join_lifting.py) lose a domain key, reverse
polarity, change NULL or NaN matching, truncate a page and bind the
wrong column.

### Two rows per table for logical joins

[The support check](rbo_verifier/join_lifting.py) bounds the size of the
smallest distinguishing input for two total, unordered logical bags over
the same two independent tables. `logical_join_support_smt` evaluates the
**original plans** on zero, one or two arbitrary occurrences per table.
A successful proof requires UNSAT. The recognizer alone proves no equality.

Fix a legal database, all parameters and pure functions, and one visible
output tuple, including NULLs and any observed floating bits. Give each
input occurrence a Boolean variable indicating whether we keep it.
All supported input restrictions are preserved by deleting occurrences.
Write the output multiplicity as a multilinear polynomial in these variables.

* Each matched pair contributes zero or `x y` for its two occurrences.
* Each left occurrence `x` can also contribute
  `x (a + Σ b_i ∏_{y in S_i}(1 − y))` for nested sets `S_i`. One set of
  matching neighbors suffices for padding, semi and anti joins or EXISTS.
  IN and a three-valued mark need two sets, the TRUE matches and the
  TRUE-or-UNKNOWN matches. The absence of each set fixes the highest
  rank present. The weights encode any total use of that answer in
  filters or projections. The same holds on the right.

Equality on all restrictions to two rows per table fixes all coefficients
involving at most two rows per table by inclusion-exclusion. Every other
possible monomial has one center `x` and at least three distinct neighbors
on the opposite side. For a set `S` of `k` such neighbors divide the
coefficient by `(−1)^k`. The result is the sum of `b_i` for all `S_i`
containing `S`. Deleting any one neighbor leaves this sum unchanged
unless it was uniquely last to enter the nested sets. The normalized
coefficient therefore equals the majority of the normalized coefficients
obtained by deleting one neighbor. Each still has a unique center. Induction
fixes every multiplicity, even when join directions and predicates differ.

The recognizer admits one binary join or one ranked answer per probe.
A FULL JOIN may reattach
matching pairs through [complete unique identities](rbo_verifier/full_join.py).
A semi or anti join may first compute matches for distinct probe keys.
Every probe must supply its own key to the unfiltered domain and reattach
on every key field by NULL-safe equality. A floating group representative
may only be used for equality or presence, both invariant under zero sign
and NaN payload choices. Repeated LEFT joins through the same required,
unique integer key read at most one supplier for each probe. Local
filters and grouping that retains that key still give a contribution
affine in the supplier indicators.

[Global membership statistics](rbo_verifier/membership_support.py)
use a separate argument. The builder checks one distinct-domain hit
and counts over the same unfiltered right table, below the Uint64
overflow threshold. Raw counts and representatives cannot reach an
observable use. On a nonempty right table the contribution of a single
probe depends only on two existential bits, a hit and the presence of
a NULL. The other plan must use the same probe orientation with at most
two existential bits. A ranked answer fits via its nested thresholds.
Both plans sum over probes. Empty right tables are checked directly.

Suppose a smallest disagreement for a fixed probe requires at least
three rows. Each must be the sole witness to a bit on some side.
Thus two different rows `r,s` supply the two bits on one side A.
The pair must miss a bit on B, so at most one B bit is set on the pair.
Choose `r` to cover it if present. Then `{r,s}` and `{r}` agree on B.
The singleton `{r}` and the full set minus `s` agree on A because only
`s` supplies the other A bit. The latter set covers every B bit.
Agreement on those three smaller sets therefore connects the full
answer of A to the full answer of B. This contradicts minimality.

Self-joins, arbitrary correlated bodies, extra membership tests, limits,
ordered results, domain exclusions and observable choices fall outside
the proof. The [tests](ut/test_join_lifting.py) include a LEFT JOIN whose
lost duplicates are invisible on every one-row input. The
[membership tests](ut/test_membership_support.py) exhaust all four-row
rank/flag assignments and require two rows to expose a misplaced NULL
check that masks a TRUE match.

### Private scan predicate inputs and logical pushdown

A scan may bind catalog columns privately for its reviewed row-local predicate
when pruning removes them from the visible output. Bindings must have exact
catalog types and distinct source/output identities; private values are scoped
to predicate evaluation and cannot become downstream columns. Empty visible
rows still retain their presence and bag multiplicity. Native and Python
mutations change a private key predicate and must produce a counterexample.

### Row and column key ranges

The [physical source builder](../physical_conversion/kqp_rbo_physical_source_builder.cpp)
chooses the row store's `LiteralRange` when present. Otherwise it uses
`GetRanges()`. Column storage always takes the computed range.
The [offline reader](native_adapter/storage.py) uses the same choice at
logical rule boundaries and when replaying a staged native range.
A missing execution graph in an older archive requires recapture.

For one required Decimal key the reader accepts a single `RangeFor`
under `RangeUnion`, `RangeMultiply` with cap 10,000 and `RangeFinalize`.
The required literal or parameter and the descriptor must have the
exact key type. The [YQL range expander](../../../../../../yql/essentials/core/yql_opt_range.cpp)
intersects a computed point with the non-NaN domain. Inequality includes
the NaN point. These two cases admit SQL equality and its complement.
For ordered ranges the reader reconstructs the physical bounds. A lower
bound from `>` or `>=` ends at an exclusive NaN key. An upper bound from
`<` or `<=` starts at the beginning of the table.

Decimal row keys use signed numeric order including the special values.
Column storage [compares the bytes](../../../../../library/formats/arrow/switch/compare.h)
of the little-endian 128-bit representation as unsigned bytes. The two
[SMT comparisons](rbo_verifier/decimal.py) keep these orders separate
from SQL comparisons. A reversed column interval can fail before reading
any rows. The reader records this as `open_error` and the verifier checks
it even for an empty table. This contract requires an unconditional scan
without a pushed limit. The [runtime replay](runtime_ut/replay_decimal_ranges.py)
checks literals and parameters against both storage engines.

For row-store literal boundaries the native reader checks the key types,
order, bindings and inclusive flags. Both ends must give the same number
of fields and agree on every supplied field except possibly the last.
That makes lexicographic membership a conjunction of prefix equalities
and two comparisons on the last field. In [MakeKeyRange](../../../executer_actor/kqp_partition_helper.cpp)
NULL padding is below any required suffix and missing cells are above it.
Hence a pair of inclusive boundaries on the same prefix retains all its
suffixes. [FillKeyRange](../../../query_compiler/kqp_query_compiler.cpp)
marks byte-identical serialized endpoints as a point before binding
parameters. For a complete key, `ExtractRanges` follows that flag even
when both endpoints are exclusive. Thus `k > 42 AND k < 42` can read
the row at 42. A shorter prefix, bounds with different inclusive flags,
or two distinct parameters bound to the same value still use interval
semantics. Recapture older inline predicates for identical exclusive
endpoints before checking them on this compiler. The [runtime replay](runtime_ut/replay_exclusive_ranges.py)
includes complete keys, partial keys, repeated parameters, distinct
parameters with equal values and mixed inclusive flags.

On column storage a composite primary-key read uses the computed range
expression. For required integral and date/time keys the exporter follows
typed equality and interval bounds through intersection and multiplication.
A restricted suffix requires an equality prefix. Unbounded components must
carry the physical key types and infinity markers. Each admitted expression
produces at most one interval, which keeps it within the extractor's cap.

For `If(test, full, RangeEmpty())`, the [range interpreter](native_adapter/storage.py)
checks both endpoints of the full first-key domain, the zero-argument
empty branch and the type of the test. The test must be a total, required,
row-independent Boolean. These conditions justify using it for scan
membership even though the range program may run on an empty table.
The archived original SQL predicate cannot override this decision.

### Pushed predicates and limits

Closed And/Or/Not compositions of compiled LIKE leaves preserve the existing
leaf audit, including matching member types, constant patterns and reviewed
Re2 descriptors. String and Utf8 remain distinct typed inputs.

R6 allows the same reviewed predicate before stage assignment, where it has
ordinary row-local filter semantics. Column-storage predicates retain that
admission. The C++ semantic exporter also handles a single required
Int32/Int64 primary-key interval with exact same-type required literal or
external parameter bounds, finite inclusive/exclusive ends or unbounded ends. The
exporter audits the actual `LiteralRange` selected by physical conversion and
rejects nullable keys, system views, computed or optional bounds and empty
exclusive boundaries. Source partitioning intersects the already filtered
row-presence bits without changing bag contents.
Pushed limits still require a column-storage stage because their selection is
task-local. Logical intermediate comparisons use the diagnostic
transformation-prefix entrypoint. Initial and Final keep their usual
admission checks.

### GroupingSets COUNT(*) carriers

R6 retains the exact Void unit carrier for COUNT(*) when auditing a
GroupingSets aggregate template. Ordinary aggregate admission and the private
Void lineage audit run first; only COUNT on exact Void bypasses the scalar
input-nullability lookup. Passive Replicate ports may copy exact Void to exact
Void. A projection may discard an unused copy, including the detail branch
of a partition lookup. Only canonical COUNT may consume its value.
Grouping keys, result types, grouping indicators
and duplicate grouping-set multiplicity retain their existing checks.
This admission does not make Void a general scalar or result type.

### Zero-column UnionAll

UnionAll may project away every value column while retaining the presence and
occurrence identity of every input row. It still requires at least two inputs
and matching input/output arities, including zero. Input graphs remain fully
validated. The relational kernel concatenates the input bags with empty value
maps; a later canonical COUNT therefore observes the complete multiplicity.
The final result must still have output columns, and private Void carriers
remain confined to the existing COUNT lineage.

### Grouped exact outcome obligations

For one logical outcome and at least sixteen physical outcomes, the default
exact comparator may solve consecutive groups of four original mismatch
branches. An existing keyed portfolio takes precedence. Each group is precisely
the disjunction of its original predicates; every branch appears in one group,
including both language-nonemptiness checks and the final short group.
The canonical mismatch formula, row/task bounds and model-domain exclusions
are unchanged. UNSAT requires every group to be UNSAT. A satisfiable group
uses that same predicate for model extraction, and an unresolved group keeps
the result UNKNOWN. Multiple logical outcomes and the binary64 universal
comparison retain their previous strategies.

One [solver deadline](rbo_verifier/smt_process.py) covers rendering,
solver processes and model extraction. Large graph walks check it in
chunks. The verifier sends only a complete formula and rejects late
answers. In the batch protocol an independently completed, timely SAT
check on the exact mismatch can establish a difference even if the
second solve times out. If the witness needs replay or a domain check,
missing model values leave it unconfirmed.

On POSIX, a timed comparison with at least 128 eagerly requested terms
can [read the same model](rbo_verifier/smt_dialog.py) without a second
solve. The first status line controls only whether to send `get-value`.
For UNSAT the solver must receive no model request, return only the
status and exit successfully with no diagnostics before the deadline.
For SAT the verifier requires all requested bindings and a clean exit.
An interrupted exchange returns UNKNOWN, even after the initial SAT
line. Separate check deadlines, diagnostic probes and lazy projections
keep their existing protocols. The [protocol tests](ut/test_solver.py)
exercise all three statuses, errors, incomplete models and late replies.


### Synchronous indexes and complete-key LookupRows

The `derived_from` table field is a trusted catalog relation, not an independent
symbolic table: every index slot has the base slot's presence and exactly the
same named cells. The base physical key must be contained in the index physical
key. The native producer admits ready `GlobalSync` and `GlobalSyncUnique`
row-store indexes with loaded implementation metadata, the exact index-key
order followed by missing base-key columns, matching stored-column
types/nullability, and no in-progress column constraints/builds. Async, special,
chained, and unresolved indexes stay outside this corridor. Base rows alone
appear in counterexample witnesses.

Before deriving a UNIQUE implementation, `CaptureUniqueIndexConstraints`
validates its ready metadata, parent identity, physical key and stored schema,
and captures every original UNIQUE tuple on the base table. That business law
uses non-NULL storage equality, including Decimal NaN equal to itself; any NULL
component exempts the tuple. It does not discard NULL index rows or shorten the
physical key. The derived table retains its full NULL-safe physical-key law.
This contract concerns loader-visible READY metadata; it does not claim to
detect NotReady descriptors filtered by the loader.

`point_lookup` models plain `LookupRows` against the complete ordered physical
base key. Each input occurrence performs its own lookup: equal probes remain
duplicates, absent targets produce no rows, and NULL keys match physical NULL.
Fetched output is the target payload, not a projection of probe columns. No
join tuples, outer-join NULL extension, prefixes, residual fetch predicates,
lookup chains, or noncanonical strategy settings are erased. Native admission
requires a validated derived-index Read (optionally followed by one residual
Filter) of that target; the IR model is also tested with independent probes.

`stream_lookup` transports each probe to the same task ordinal and copies the
producer task count. The node then fetches from the global shared target, so
source placement of target rows never filters lookup results. Native export
binds table, columns, input descriptor, output index, settings, and consumer
operator to the same physical connection. The IR requires this edge to be the
lookup stage's sole input and rejects interchange with Map or Broadcast.

The separate row-range extension accepts one equal, inclusive, non-NULL Bool
literal prefix of a derived index's composite physical key. It checks
the actual `LiteralRange`, complete metadata key order, one used/point prefix,
and exact scalar boundary types. SQL equality drops NULL index flags. Other
nullable/composite range shapes remain unsupported.

`ut/test_point_lookup.py` grounds duplicate/missing/NULL/composite cases and task
ownership without a solver. Native fixtures check the 1487 schema family,
changed-prefix counterexamples, and rejected metadata/settings/range mutations.
Native execution and SMT verification remain separate validation gates. Concrete
inspection and runtime replay currently reject index/lookup witnesses explicitly;
these proofs must not be reported as replay-confirmed.


### Logical aggregates split across UNION ALL

The [split aggregate certificate](rbo_verifier/split_aggregate.py) checks
logical plans before the explicit row model. It recognizes an unordered
UNION ALL of projected partial aggregates feeding a final aggregate.
The arms must group the same input bag by the same fields. They can read
a shared producer through direct aliases. They can also use private full
scans of the same table and storage kind after shared subtree expansion.
In that case the verifier keeps one scan and its optional projection,
then traces each other arm back to stored column names. A Void marker
for COUNT(*) must match a Void marker. Private logical reads can carry
the same chain of total filters. Rebind every column leaf to its storage
name and compare the entire predicate trees, including NULL behavior.
A changed filter, a scan limit or a missing field prevents substitution.
The physical checker retains its original full-scan requirement.

A single COUNT, integer SUM, MIN or MAX can follow a grouping by exactly
the original keys and the argument. Each distinct non-NULL value then
contributes once. Retaining the NULL representative keeps a group alive
even when all its arguments are NULL. COUNT returns zero there and
SUM, MIN and MAX return NULL. Integer SUM uses the same fixed-width
addition. Only the arm with this grouping becomes DISTINCT, so a separate
ordinary COUNT still counts every input occurrence.

For AVG the intermediate and final states must match. Decimal AVG needs
sum and count headroom on the full input before deduplication. Integral
AVG needs a stable binary64 mean. The [input checks](rbo_verifier/aggregate_inputs.py)
recognize a single reduction over exactly the group keys and argument.
This permits a bound of one copy per source integer. Two different
integers that round to the same Double still count twice. For integers
in [0, 100000000], even the sum of all possible distinct values fits in
53 bits, so every partial sum is exact regardless of the raw row count.

For each final output, exactly one arm supplies a partial and the others
supply NULL. Every partial must be consumed exactly once. SUM of partial
counts uses the same Uint64 arithmetic as COUNT. Other outputs require the
matching MIN, MAX, SUM or AVG and compatible state. With no keys and no
input, all partials are absent. The final row must restore zero for COUNT
and NULL for the other aggregates. With keys, every arm covers all groups.
The certificate only removes a checked unwrap when each contributing
partial is required and the projection preserves the keys and outputs.
When all results are nullable, the next projection can already rename
the results or test them for NULL. Rebind the group keys inside each
total expression, preserve its output name and compare all consumers.
An error check on a nullable result cannot disappear in this step.

For unstaged Double reductions, each intermediate arm can flush its
group map between any two visited rows. The [row evaluator](rbo_verifier/aggregate_evaluation.py)
uses a common nondecreasing epoch number for all reductions in that arm.
Each (key, epoch) produces one partial. The final visit can reorder all
partials and skips the padding separately for each result.

Even a keyless intermediate can emit one row per input. The [aggregate
definition](rbo_verifier/ir.py) shares the flush condition with the row
evaluator, the [LIMIT check](rbo_verifier/analysis.py) and the [shared
subtree proof](rbo_verifier/shared_subtrees.py). For example, two LIMIT 1
branches over the same partial SUM can both select rows. A completed
keyless SUM emits at most one row per task. The distinction also matters
for a later AVG. Separate flushes of MIN(Double) can pass `2^53`, `1`
and `-2^53` through an Int64 cast to AVG. Adding the first two in
binary64 loses the unit. Cancelling the large values first preserves it.

In a mixed group the explicit model permutes complete states. A branch
that does not produce an AVG carries a literal NULL in that position.
Before permutation, the [row evaluator](rbo_verifier/aggregate_evaluation.py)
supplies inert fields matching the producer's Double or integer AVG state.
The NULL flag travels with those fields and excludes them from the final
reduction. A missing state on a possibly present value is an error.

The [binary64 split proof](rbo_verifier/split_aggregate.py) requires exact
group keys. It reconstructs the direct reductions and checks each for
stability before comparing the projected bags. With at most one source
row per group no reduction can regroup values. The [group bound](rbo_verifier/aggregate_inputs.py)
follows direct aliases through filters and projects to stored columns.
This admits unique keys and explicit per-key limits. A nullable key with
NULLS DISTINCT cannot bound the NULL group. At larger bounds COUNT ignores
payload bits. MIN and MAX can use the [strict sign check](#logical-double-grouping-and-distinct).
Equality to a fixed nonzero Double permits one DISTINCT contribution.
For ordinary SUM or AVG it permits at most two input rows, since the only
possible addition then combines two identical values. Larger sums could
round differently. The [tests](ut/test_double_split.py) cover changed
filters, extra deduplication keys, incorrect state sources and empty groups.

#### Independent reduction trees across a logical split

For a complete logical split there is also a
[visit correspondence](rbo_verifier/split_aggregate.py). It requires a
total scan, exact grouping keys, row-local consumers and the same complete
list of typed reductions after reconstruction. A Double DISTINCT has a
private visit. At most one other arithmetic result can observe its visit.
Count each ordinary Double SUM or AVG and each potentially unstable
integer AVG, including DISTINCT. A second integer AVG is harmless only
if it is stable or if neither plan observes its payload. The
[consumer check](rbo_verifier/reduction_projection.py) follows aliases
and checks filters as well as result columns. Presence alone depends on
the number of non-NULL inputs, which must stay below 2⁶⁴.

The restriction protects correlations. For example, two integer
DISTINCT sets could enumerate identical values in the order of the
same underlying scan. Separate scans could round the two means
differently. No such independence is assumed here. This rule excludes
Welford states and staged plans.

For integer AVG, [compile both plans](rbo_verifier/double_reductions.py)
to the ordered sum and count operations without collapsing the split.
Revalidate every node and require identical schemas. The private
`integer_average_visits` state retains the original source type.
The [row evaluator](rbo_verifier/aggregate_evaluation.py) applies
DISTINCT to integers, then converts each contributing integer to
Double before addition. Thus 2⁵³ and 2⁵³ + 1 contribute twice even
though they round to the same value. An archive cannot supply this
private state. The [tests](ut/test_double_split.py) check the conversion
boundary and replay an altered split with explicit visit and flush choices.

For each group, graft the partial addition trees into the final tree at
the leaves carrying their states. Skip NULL padding. The reconstructed
direct visit can use the leaves in that order, with exactly those additions
and operand orders. Disjoint groups can be visited as consecutive blocks,
with their trees joined above the roots. Each such joining step has an
empty side for any given group. AVG transports sums and exact counts and
performs just one division. A tied MIN or MAX keeps a member of its winning
class. For DISTINCT the [representative construction](#logical-double-grouping-and-distinct)
applies to the entire visit.

Conversely choose one flush epoch in each private branch and use the direct
tree inside it. Each final reduction sees at most one non-padding state
per group. A winning payload can be selected in the partial and again at
the final group. The private visits are independent, and the final padding
cannot couple them. This proves equality of the modeled outcome languages.
It gives no guarantee that two independent executions round alike.
For a hidden integer sort key the checker can extend the observed bag
with the complete order tuple before applying this argument. Both
directions, NULL placement and the terminal slice must still agree.

The stronger order-independent check and the ordinary compact row
encoding still require [both signs of each proper subtotal](rbo_verifier/aggregate_stability.py)
to stay exact when more than two integers contribute.
An ordinary argument can repeat up to the group bound. A DISTINCT argument
can contribute only once per source integer. For example, AVG(DISTINCT Int16)
has at most 65,536 inputs even at a table bound of 10¹⁸. If one result
can still round differently, the [projection check](rbo_verifier/reduction_projection.py)
can retain the stable columns and NULL tests. It checks every filter and
order key that can affect which rows survive.

For a direct scan through filters and projections, [ScanGroup](rbo_verifier/aggregate_inputs.py)
tracks direct aliases of stored columns. A computed field loses its link
to storage, even if its output name is unchanged. The same [filter
bounds](rbo_verifier/scan_filters.py) used for window inputs constrain
only the rows reaching this aggregate. The two plans' original predicates
must still match. No condition is added to the database being checked.

Fixing the grouping keys bounds the number of rows per group. Fixing
the argument as well bounds copies of one value in an ordinary AVG.
For example, one copy of each integer from 0 to 100,000,000 contributes
at most 5,000,000,050,000,000 to any partial sum. This fits in 53 bits.
Two copies can exceed that limit. A cap on rows per (key, value) applies
within a group by that key. It cannot give the same guarantee for a
global average where several keys can supply copies of the same value.

Internal nodes must have a single consumer and cannot be exposed through
subplans. The verifier validates the reconstructed schema and compares
both plans with [logical congruence](rbo_verifier/logical_congruence.py).
This still requires accumulator headroom and an order-independent result
for integral AVG. The single-scan visitation shortcut is disabled because
partial aggregation can change the reduction order. A common terminal sort
and LIMIT lift equality of the underlying bags to the original observation.

The optional AVG input proof names groups at the original before-side
aggregate, including the input to an intermediate aggregate. It requires
a stable final mean for the entire multiset of leaves with each key.
The matching arm preserves those keys and the argument through direct
aliases. The premise transfers to the other plan only on a matching
input bag, keys, argument, type, function and DISTINCT flag. The
[CSV check](native_adapter/moment_csv.py) builds separate histograms
for ordinary and DISTINCT averages on the same field. It ignores unused
Void markers while accounting for every key, predicate and AVG argument.

For a narrow integer type with maximum magnitude M, let B = ⌊2⁵³ / M⌋.
Every proper subtree of an addition tree on B + 1 leaves sums exactly.
Only the root can round. The [AVG probe](rbo_verifier/average_probe.py)
tries B + 2 leaves and checks that two compressed reductions actually
give different binary64 means. It requires matching full scans through
aliases and an input recipe satisfying all unique keys and table caps.
It declines extra input restrictions. Each smaller or key-limited proof
reruns the structural verifier on the original pair and observation with
its own bound. The arithmetic example never supplies a proof or a plan
counterexample.

### Routed native aggregate endpoints

The optional execution payload reuses the C++ scan and StageGraph audits.
The Python adapter checks membership and edges against the native operator
records and validates the resulting semantic IR. The source-stage translator
and YQL interpreter share the reviewed StringContains and EndsWith operations
on text columns and literal patterns.

The [peer selection proof](rbo_verifier/peer_selection.py) compares
sets of permitted payloads. Stage placement must first show that each
partial reaches its final group exactly once. For a floating grouping
key, a desired tuple can be chosen in its local group and again in the
final group. The reverse direction follows because both choices select
an input member. All fields of the tuple travel together. COUNT ignores
the choice. A private key-only group followed by a global COUNT of its
key counts the same non-NULL classes as COUNT(DISTINCT key).

For one floating MIN or MAX, a global winner wins its local group and
can survive both choices. A local winner that loses to a different
peer class at the merge could never have been a global winner. An
empty or all-NULL input supplies no winning payload. The proof checks
one lane, the merge operation, and its sole producer. It requires the
same consumers on both sides. A [three-row test](ut/test_peer_selection.py)
enumerates both cuts of every triple of zeros, infinities, signed NaNs
and NULL, including both signs of zero, for both widths and both extrema.
SUM and AVG still need their own arithmetic proof.

A grouped final aggregate over a NULL-padded UNION ALL may unwrap a lane when
its contributing branch supplies a nonnullable partial for every key. The
physical congruence check compares each keyed branch over the shared input
with its logical projection, checks that transports preserve multiplicities
and that the final tasks own whole groups, then checks the remaining result
ordering and limits. A nullable lane keeps its NULL result when the group
exists but every argument is NULL. Only required outputs may unwrap.

For grouped and global AVG, the proof checks that the active arm carries
the matching sum and count state. It can fold a private deduplication
over exactly the group keys and argument into AVG(DISTINCT argument).
The bag proof rechecks arithmetic on the original input, including
binary64 rounding, Decimal accumulator capacity and count headroom.
It cannot assume the same visit order across tasks. Unmatched shapes
continue through the task evaluator.

### Checked restrictions on a large physical endpoint

The [endpoint diagnostic](rbo_verifier/endpoint_probe.py) runs after
the ordinary physical proof and explicit row construction both fail,
and only for a row construction limit. It always leaves the original
comparison open. There are two independent checks to review.

1. For a proposed input bound, [physical congruence](rbo_verifier/bundle.py)
   checks the original Initial and Final plans in every result slot.
   The proof uses the proposed domain, including the caller's existing
   constraints. Each additional bound is explicit. Candidates can come
   from a lookup's fixed integer fields, an accumulator range, a stored
   byte length or a grouping key. The estimates never decide equality.
2. For an input condition, each slot must prove unconditionally or under
   its listed Initial premises. The premises are conjoined across slots.
   All slots see the same rows and scalar functions. The existing
   buffered result rule permits independent local execution choices, so
   the slot proofs compose, including the common query error.

For AVG of integers of magnitude at most M, a group of n members has
at most n−1 leaves in each proper subtotal. The checker can try
`floor(2^53 / M) + 1` as a table cap or a per-key cap. It rechecks join
multiplicity, NULLs, filters and every other aggregate in the full proof.
The [compressed example](rbo_verifier/average_probe.py) separately needs
a full unfiltered scan, legal values for every field and enough distinct
keys. The example establishes a possible loss of arithmetic stability
on Initial. It cannot establish a difference between the two plans.

The [input limit search](rbo_verifier/average_limits.py) can follow
grouping fields through a join on either side of a rewrite. In a buffered
query, a limit inferred from one slot is just a candidate for the entire
query. The verifier checks the original endpoints of every slot under
one common domain. A failure in any slot rules out that candidate.

For concatenation, [the proposal](rbo_verifier/conditional_proofs.py) splits the
remaining bytes after literals across argument occurrences, counting a
repeated field each time. It keeps existing tighter bounds. This estimate
does not establish that each intermediate string fits. The fresh logical
or physical comparison must check the expressions, including NULL defaults
and demand for rows that a later operator can discard.

[Regression tests](ut/test_endpoint_probe.py) change one slot in each
position, replay the per-key limit and test the next larger group.

### Per-key multiplicity and aggregate contributors

An explicit `--max-key-rows` bound counts present rows for each tuple of
base-column values. Two NULLs at the same key position compare equal for
this purpose. The SMT encoding assigns each present row an occurrence number
below the cap and requires the packed key and occurrence to be distinct.
There is an assignment precisely when every key respects the cap. A zero
cap forces the table to be empty. Every restricted verdict records its caps.

For a fixed GROUP BY key, a successful inner join fixes both sides of each
ordinary same-type equality. The certificate picks one input at a time,
bounds the number of compatible rows using known key values and finite
domains, then fixes the fields of that row for subsequent inputs. The product
bounds contributors to that group. A nullable catalog UNIQUE key with
distinct NULLs requires evidence that every key field is present. The
global bound on groups and output rows is computed separately.

For a grouped lookup, fixing a subset of the grouping keys also bounds
how many groups can be returned for that tuple. Each group needs a
different contributing row with those fixed values. If the tuple fixes
all grouping keys, at most one group survives. Trace requests back
through filters and direct copies, collapsing repeated aliases of one
key. Keep this bound local to the requested result since its predicates
may differ from those of another use of the same input.

The binary64 aggregate proof also records which fields have one value throughout
each group. Ordinary join equalities, lookups with at most one matching row,
and functional dependencies propagate these values. Every determinant of a
functional dependency must be present. Its dependent may itself be NULL.
The first lookup with multiple possible matches ends collection of group-wide
constants. The remaining lookups can still bound row counts. Repeated copies
of a fixed quantity then use the constant-input AVG and variance rules with
the bound on contributors to that group.

The coefficient filter can also discard a group with one repeated integer
through 2^50 contributors, including full-width Int64 quantities. Rounded
partial weighted means can give this group a nonzero sample deviation.
For a positive converted quantity $x$, each child mean of size $k$
has absolute error at most $8(k-1)2^{-53}x$. The squared errors entering
the variance merge have weights $ab/(a+b)$ for children of sizes $a,b$.
The identity $(a+b)^3-a^3-b^3=3ab(a+b)$ bounds their accumulated effect
over every reduction tree. After rounding, the coefficient stays below one.
The same proof requires the AVG denominator and sample deviation to use the
same input, and every observation of the group to pass the rejecting filter.

For varying positive converted integers in $[L,H]$, set $r=H/L$ and
$u=2^{-53}$. Each partial mean has absolute error at most $8(k-1)uH$.
Across the admitted sizes it stays below $2H$. Write the Welford variance
as the sum of squared child-mean differences with weights $ab/(a+b)$.
The triangle inequality for these weighted differences bounds the computed
sample coefficient before final rounding by the exact coefficient plus
$8ur\sqrt{n(n+1)/3}$. This follows from the same cubic identity above.
All count arithmetic is exact. There are at most two rounded M2 additions
per ancestor, and at most one addition per ancestor in integral AVG.
Through the squared ratio the inflation is at most $(1-u)^{-(4n+16)}$.

The exact coefficient is at most $\sqrt{n/(n-1)}(r-1)/(2\sqrt r)$.
This follows by summing $(H-x)(x-L)\ge 0$ and maximizing over the mean.
For $n\ge8$ the following conservative bounds put the final coefficient
strictly below one in every row of the table.

| Input ratio | Maximum group size | Exact coefficient | Additive error | Rounding factor |
|---|---:|---:|---:|---:|
| 2 | $2^{48}$ | 0.38 | 0.29 | 1.07 |
| 4 | $2^{46}$ | 0.81 | 0.15 | 1.02 |
| $5-2^{-32}$ | $2^{40}$ | 0.96 | 0.003 | 1.001 |

Conversion commutes with the factors two and four. An integer ratio at
most $5-2^{-32}$ gives a converted ratio below $5-2^{-33}$, even after
inflating it by $(1+u)/(1-u)$. For two through seven members
the maximum exact coefficient occurs at endpoints. Holding the other
members fixed, the derivative of the sum of squares divided by the squared
sum has the sign of $x\sum y-\sum y^2$, so an interior critical point is a
minimum. With $k$ high endpoints, the squared coefficient is
$nk(n-k)(r-1)^2/((n-1)(n+k(r-1))^2)$. This increases with $r$. At
$r=5$ and $1\le k<n\le7$ all coefficients are below 0.995 except
$n=4,k=1$. In that case the shortfall from one is $(5-r)/(r+3)$,
greater than $2^{-36}$ for the admitted converted ratio. The additive
error is below $10^{-12}$ and the rounding factor below $1+10^{-12}$ for
these small counts. A singleton has NaN sample deviation.

A self-join can further restrict an observable group if the partner must
come from a different group of the same input. A reserve within a capped
key requires evidence that both groups share that key. For Q39 the join
fixes the same item and warehouse, the dates select distinct months and each
coefficient filter excludes singleton groups. Four inventory rows per item
and warehouse therefore leave at most two contributors on each side.
The search tries caps of four, three and two when an aggregate with
sample deviation feeds both inputs of an inner or cross join. This order
can admit a nonempty result where a two-row cap would exclude all matches.
Sharing the aggregate alone gives no reserve. The proof still needs the
distinct groups, the shared key and the appropriate singleton checks.

The same calculation proves emptiness when the two minimum counts
exceed the input cap. Each distinct group needs one row. A singleton
integer `STDDEV_SAMP` produces NULL or NaN. Neither passes a comparison
against a finite lower bound. If a conditional can substitute a finite
value, count a second required row only when every possible substitute
also fails. In particular, zero fails `> 0` but passes `>= 0`. Removing
one of two strict filters can therefore lower the minimum from four rows
to three. A cap of three then proves emptiness only for the original
side. If one group can serve both roles, a required filter immediately
above the grouping can still exclude singletons. Compare its minimum of
two with the input cap for one complete grouping key. Do not follow an
optional join input or pass through a global aggregate for that argument.
Both sides still need a separate check that evaluation cannot fail.

The [terminal order check](rbo_verifier/group_order.py) uses a global
cap on the grouped input. A second result row needs at least one more
group, since each arm emits at most one row per group. Two distinct
values of a shared integer grouping field need two disjoint pairs.
For example, if each group needs two rows, the shared field must be
constant below eight input rows. A cap per value cannot justify that
claim. Only the direction and NULL placement on constant fields can be
aligned. The complete comparison then still has to match the operator
graphs, including every reduction and visit choice.

For a sort over a keyed aggregate, two different counts of
required arguments need at least three input rows. With two groups
and only two rows each group has one occurrence. Its count is one
even with `DISTINCT`. A nullable argument can already give zero and
one on singleton groups. Follow a copied count through a projection.
For a split group the [arm check](rbo_verifier/split_aggregate_inputs.py)
must recover one producer for that count on the common input. Use that
input to bound the number of contributors. Keep the original arms and
all their evaluation choices in the final graph comparison. A final
Uint64 sum alone is only a search hint. The [tests](ut/test_companion_groups.py)
replay each of those boundaries. A change to the sort direction on
a count suggests three input rows for witness search.

### Finite key domains and Decimal totals across joins

The symbolic database and the algebraic proof both bound a base table by
the size of each finite key domain times the allowed copies per tuple.
This applies even when the scan omits a key column. A nullable integer adds
one possible NULL to an explicit multiplicity cap or a NULLS NOT DISTINCT
key. A NULLS DISTINCT key with an optional component gives no global
capacity. GROUP BY also counts the NULL group when using a declared range.

For `--max-decimal-abs-sum`, the shared symbolic database requires each
present non-NULL cell of the named Decimal column to be finite. It bounds
the sum of the absolute scaled coefficients over all such cells. The
structural proof uses this as an upper bound on the same scan occurrence's
contribution. Fixing a row fixes its exported fields, including those of a
group, UNION ALL row or NULL-extended outer join row. Following true join
equalities and unique keys then bounds how many copies of that row can
contribute to a subsequent SUM. A self-join accounts for each occurrence.

For an outer join without lifted filters, each side's total absolute
contribution is at most its input bound times the larger of one and
the opposite row count. The one accounts for a possible unmatched row.
The other side of a padded row contributes NULL. EXCLUSION has no matched
pairs, so it never repeats an input. An input bound that depends on a
lifted predicate cannot be applied to the unfiltered join factor.

With finite inputs, an absolute sum of exactly $10^{35}$ in scaled units
also gives an order-independent Decimal SUM. If a partial sum reaches this
limit in either sign, it has consumed all the nonzero inputs. The signed
infinity it produces then combines only with zero or NULL. Otherwise every
partial sum is finite. The proof keeps the strict inequality when a non-NULL
input could itself be infinite or NaN. A group SUM may supply a known finite
value to a later aggregate only when its input is finite and it has strict
headroom before any group-key filters are moved.

There is a separate argument when only the last addition can overflow.
For at most $n$ inputs, each of finite magnitude at most $m$, every proper
subtree sums at most $(n-1)m$ in absolute value. If that is strictly below
$10^{35}$, every proper finite subtotal is exact. The root saturates the
same signed total in every tree. If there is a special input, the finite
inputs alone form a proper subset, so no finite overflow can create a
second infinity. For example, eleven Decimal(34,2) values meet the test.
Twelve allow eleven large positives followed by a cancelling negative.

The [explicit evaluator](rbo_verifier/aggregate.py) knows individual
magnitude bounds. It subtracts the smallest from their sum to bound
every proper subset. When this fits, it can leave that input for the
last addition, use the exact summary for the rest and apply the ordinary
saturating Decimal add once. An absent input adds zero and contributes
nothing to the presence test.

A split SUM applies this argument separately to each task and to the
final reduction. If the task's last addition can overflow, the task
returns its materialized scalar without an exact-state hint. If all
tasks provide hints but their combined bound reaches the limit, the
consumer also uses the materialized scalars. This keeps saturation at
the task boundary. A positive infinity there followed by a finite
negative value must still yield positive infinity.

The [task gather](rbo_verifier/stages.py) normally retains small sets
of conditional values as separate slots. If their Decimal magnitude
bounds sum to at least $10^{35}$, it tries to combine copies of the
same occurrence. Each pair must have contradictory routing facts.
Only one copy can contribute, and the selected scalar retains at most
the largest of the copies' bounds. Broadcast copies without that
evidence remain separate. The [gather tests](ut/test_stage_compaction.py)
exercise both cases.
The [kernel tests](ut/test_decimal.py) cover NULLs, both infinities, NaN,
finite overflow and all three-input orders at the boundary.

Row counts in this argument can exceed the Decimal range. The signature
adds UNION ALL sizes and multiplies join sizes using arbitrary-precision
integers. A visit budget limits the number of input occurrences in these
products. When the [shared-subtree check](rbo_verifier/shared_subtrees.py)
exceeds that budget it can still use identities valid at every cardinality.
It cannot assume a finite row bound from the budget.

The [copying regression](ut/test_shared_subtrees.py) joins $10^{18}$ rows
with $10^{17}$ rows, assigning +1 to each pair, then adds a row worth −1.
Adding the negative last gives positive infinity. Adding it before the
last positive gives $10^{35}-1$. A shared SUM must supply the same value
to both consumers. Proving that two copies can replace it would require
accounting for their joint visitation choices. Capping the row count at
$10^{35}$ would lose the final row and incorrectly prove order independence.

Decimal SUM also admits a proof when the non-NULL inputs in each group
all have one sign, allowing zero and NaN. On either half of the Decimal
domain, addition is closed, commutative and associative. A subtotal
can saturate only toward the infinity of that sign. NaN absorbs every
addition. Skipping NULLs preserves the empty-group result. A literal,
a grouping key, a Decimal absolute value or a necessary comparison
against a finite Decimal literal can establish the sign. This fact
alone never establishes a finite subtotal or bounds an AVG count.

For `Abs`, the result must keep the precision, scale and nullability of
its input. The [MiniKQL builtin](../../../../../../yql/essentials/minikql/invoke_builtins/mkql_builtins_abs.cpp)
negates a negative signed coefficient. This maps negative infinity to
positive infinity and leaves the positive NaN code unchanged. Finite
absolute magnitudes and their total therefore carry through unchanged.
The [tests](ut/test_window_avg.py) exercise narrow, maximum-precision
and all-fractional types and reject a changed annotation.

After a logical pair exceeds the row budget, `decimal_probe.py` may
propose smaller input domains. The estimates use the source precision,
the accumulator precision and a two-table product. For an equijoin
the search also tries limiting rows per key on either side. For a cross
join of grouped inputs it can restrict integer grouping keys, reserving
one group for NULL when the column is nullable. Actual joins may have
different multiplicities. Every reported alternative requires a
fresh structural proof of the original pair with its observation and
all existing restrictions. A scalar lookup may suggest an additional
functional dependency on fixed source columns. That dependency is an
explicit premise of the reported alternative. No estimate or dependency
discharges the original comparison.

For a cross join of two grouped inputs, the [search](rbo_verifier/decimal_probe.py)
first tries the full allowance for independent sums. If that fails, it
estimates one contribution per source table using the largest declared
amount magnitude on that table. Let D be the sum of those magnitudes
for tables supplying the crossed grouping keys, L the sum for other
tables and C the smallest available accumulator capacity. Integer square
root gives the largest candidate n satisfying `D*n² + L*n ≤ C`. For a
fixed row bound N, the search reserves `L*N` first. It divides the
remainder by `D*N` to propose a group count, or by N times the number
of repeated tables to propose an absolute total for each repeated column.

An expression can use multiple amounts from the same table. The
[regression tests](ut/test_decimal_probe.py) repeat a term to make the
estimate too optimistic and check that the verifier falls back to a
smaller domain. Changing subtraction to addition in just one plan
prevents the search from reporting any proof for that pair.

For Decimal SUM, disjoint groups partition the input's absolute finite
contributions. In a one-to-one outer lookup, each matched subtotal can
occur once and a missing match supplies NULL. The proof checks uniqueness
on each side under the actual join NULL policy before transporting the
lookup total. Choosing between a subtotal and zero preserves that upper
bound. Nested sums and differences use the sum of their operands' absolute
bounds. A many-to-one lookup may repeat the same subtotal and retains its
multiplicity bound.
