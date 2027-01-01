# Can the verifier catch the optimizer team's correctness bugs?

A normal run asks whether an optimizer rewrite
preserves the result of the captured `Initial` plan. A bad translation
can make both sides wrong in the same way. Execution can also violate a
correct plan.

In a selected set of **ten New RBO result or schema problems reproduced
on saved engines**, the original audit directly flagged two in unedited
captures. Five had a bad starting plan, one needed an unsupported type
conversion, and two involved runtime behavior. The ten include a new
reproduction of the previously reported NULL-safe join problem. This is
a boundary study. The counts do not estimate recall over all team bugs.

**Replay after adding integer key support.** The verifier now directly
flags a third family, [#65348](https://github.com/ydb-platform/ydb/pull/65348),
on the saved December 26 Final plan. The last logical plan still agrees
with Initial at two rows. The added key map is visible only later.
The historical table below describes the original run.

Three of the five translation problems in this set became visible with
an independent reference plan. For a fourth, a one-sided change detected
the failure mechanism. The struct case can now be tested the same way.

**Replay after adding derived structs.** Both archived #63065 examples
kept the correct DISTINCT keys in their captured logical plans. They
pass at two rows. Adding the hidden `b` key to just one side now produces
a counterexample in both. For the keyed example, `(k,b,c) = (0,1,0)` and
`(0,0,1)` form separate groups and project the same struct and sum.
Including `b` counts them twice. This is a controlled injection. The
archived exporter and the December 14 engine that returned two rows
come from different builds.

## Direct findings

| Report | What the unedited plans showed | Engine check |
| --- | --- | --- |
| [NULL-safe outer join, #65240](https://github.com/ydb-platform/ydb/pull/65240), related to [#60176](https://github.com/ydb-platform/ydb/issues/60176) | `COUNTEREXAMPLE` at the second `Optimize CBO tree` step and at Final. One input row suffices. | December 14 and 26 returned `(3,NULL,NULL)`. Expected `(3,NULL,3)`. Disabling CBO restored the result. |
| [Scalar COUNT, #64094](https://github.com/ydb-platform/ydb/pull/64094) | Older capture, event 2, `Inline scalar subplan` and Final both gave `SCHEMA_MISMATCH`. Newer event 2 passed. | The count was 2 in both runs. December 14 exposed `Uint64` where the subquery promised `Uint64?`. December 26 retained nullability. |

The first case needs no join hint or optimizer pragma. Use a fresh database
and run the schema, seed and query separately.

```sql
CREATE TABLE `/Root/C` (id Int32 NOT NULL, k Int32, PRIMARY KEY (id))
WITH (STORE=COLUMN);

UPSERT INTO `/Root/C` (id, k) VALUES (3, NULL);

SELECT a.id AS x, b.id AS y,
       (SELECT MAX(c.id) FROM `/Root/C` AS c
        WHERE c.k IS NOT DISTINCT FROM b.k) AS z
FROM `/Root/C` AS a LEFT JOIN `/Root/C` AS b ON a.id = b.k
WHERE a.id = 3;
```

The unmatched left row gives `b.k = NULL`. The subquery must now match
the stored NULL and return 3. After reordering, the subquery's join runs
before NULL padding and loses that match. The solver chose the exact seed
above. The December 26 captures passed Initial to event 24 and failed
24 to 25 at one row per table and two tasks. Event numbers identify
this particular capture. The old semantic exporter rejected the subquery
binding. The native structures were complete, so the offline interpreter
could compare them directly.

## Why the other eight escaped

| Report | Observed behavior | Why a normal check misses it |
| --- | --- | --- |
| [Grouped DISTINCT with EXISTS, #63176](https://github.com/ydb-platform/ydb/issues/63176) and [#63016](https://github.com/ydb-platform/ydb/pull/63016) | Two groups project the same value. Count was 2 on December 14 and 1 on December 26. | Rewriting a sublink could lose deduplication before Initial. Removing DISTINCT on just one side produced a witness. |
| [Grouped DISTINCT with a struct, #63065](https://github.com/ydb-platform/ydb/pull/63065) | Two projected copies of the same row instead of one. | The original translation kept a hidden grouping key. The adapter rejected the older struct capture. December 26 requested fallback before capture. |
| [Named ORDER BY and LIMIT, #62626](https://github.com/ydb-platform/ydb/issues/62626) and [#63896](https://github.com/ydb-platform/ydb/pull/63896) | The maximum of keys 0 and 1 came back as 0. | The old Initial already limited before sorting. New RBO rejected this shape on December 26 with fallback disabled. |
| [Qualified star, #64240](https://github.com/ydb-platform/ydb/pull/64240) | `ORDER BY line LIMIT 1` picked id 8 instead of 3 on December 14. | Translation bound `t.*` by position. The older logical prefix preserved the bad bindings. The old Final read-range export was unsupported. |
| [Hidden columns, #64085](https://github.com/ydb-platform/ydb/pull/64085) | `SELECT *` exposed `__ydb_row_id`. A UNION retained two rows instead of one. | Both endpoints already exposed the extra field. The old star endpoints passed. A corrected star reference exposed the arity difference. |
| [Captured integer keys, #65348](https://github.com/ydb-platform/ydb/pull/65348) | With `x = NULL` and `y = -2147483649`, December 26 returned `(0,0)` instead of `(0,NULL)`. | Mixed-width NULL-safe keys and narrowing `StrictCast` were rejected. A separate SQL comparison exposed how failed narrowing turns into a false NULL match. The fix merged after this engine build. |
| [Composite keys and optional payloads, #64742](https://github.com/ydb-platform/ydb/pull/64742) and [#64744](https://github.com/ydb-platform/ydb/pull/64744) | December 14 matched NULL tuple components and dropped valid payloads. December 26 passed three reductions. | The captures needed unsupported compound types. Hash packing and validity bits are also below the plan model. These two related repairs count as one family. |
| [Pushed LIMIT, #63627](https://github.com/ydb-platform/ydb/pull/63627) | With two matching rows and `LIMIT 4294967297`, December 14 returned only the first. December 26 returned both. | Both exporters preserved the 64-bit limit on the reduced integer query. Both endpoint proofs passed. The column reader narrowed it to 1 after the captured boundary. Comparing against an explicit `LIMIT 1` produced a two-row witness. |

## Replaying the captured integer key bug

```sql
CREATE TABLE `/Root/Dom` (id Int32 NOT NULL, x Int32, y Int64, PRIMARY KEY (id));
UPSERT INTO `/Root/Dom` (id, x, y) VALUES (0, NULL, -2147483649l);

PRAGMA YqlSelect = 'force';
SELECT o.id, (SELECT MAX(i.id) FROM `/Root/Dom` AS i WHERE i.y = o.x) AS v
FROM `/Root/Dom` AS o ORDER BY o.id;
```

| Initial to | One-row verdict | Reason |
|---|---|---|
| Last logical plan | `VERIFIED_BOUNDED` | `y` is present and cannot match the NULL key. |
| Final | `COUNTEREXAMPLE` | `StrictCast(y, Optional<Int32>)` gives NULL. The NULL-safe join attaches the group with maximum id 0. |

The solver found the row above. December 26 returned `(0,0)` with New RBO
and `(0,NULL)` with the legacy optimizer. See the [key comparison contract](TRUSTED_CORE.md#narrowing-integer-keys).
The upstream fix merged December 29. This replay makes no claim about a
later engine.

A nested variant uses `u Uint32`, `y Int64`, `z Uint64` and one
row `(id, u, y, z) = (0, NULL, 4294967296, 4294967296)`.

```sql
SELECT o.id, (SELECT MAX((SELECT MAX(j.id) FROM `/Root/Nums` AS j WHERE j.z = o.u))
              FROM `/Root/Nums` AS i WHERE i.y = o.u) AS v
FROM `/Root/Nums` AS o ORDER BY o.id;
```

The solver found this input at one row. The outer aggregate has no
matching rows. SQLite returned `(0,NULL)`. New RBO on December 26
returned `(0,0)` and the legacy compiler rejected `YqlSubLink`.

## What a second reference buys

I compared independently captured Initial plans with identical table
identities and declarations. The old and corrected translations disagreed
for the qualified star, hidden column and
[FULL JOIN star, #62267](https://github.com/ydb-platform/ydb/pull/62267).
In the last case, the older plan returned the left key for a right-only row.
Both available engine builds already coalesced it correctly, so this extra
example is outside the ten. For the named scalar query, comparing its old
Initial to either a nested top-one query or `MAX(Key) ?? 0` found the same
two keys. Running those inputs confirmed the difference.

As a separate controlled test, I injected five faults into copies of native
plans covering the two qualified-star queries, two DISTINCT reductions
([#62640](https://github.com/ydb-platform/ydb/pull/62640) and #63176), and
the FULL JOIN star. All five produced counterexamples with a clean Initial.
All five passed when the same error was introduced on both sides. The older
exporter did not reproduce the December 14 DISTINCT regression. The
injection and the engine run are separate evidence.

For optimizer authors the most useful additional check is to save an
independent reference for changes in SQL translation. Compare it with the
new Initial under the same schema and observation, then run the ordinary
rewrite and endpoint checks. Use execution tests for the storage reader,
hash representation and effects. Increasing the row bound alone leaves
those gaps in place.

With the same read identities, schema, query and language settings in
both exports, compare the two Initial files from the verification directory.
Use the reviewed version as the observation. This example assumes a single
result root and the same output contract.

```bash
python3 -m native_adapter verify \
  "$reference/native-structure-0.json" "$candidate/native-structure-0.json" \
  --observation "$reference/native-structure-0.json" --rows 2 --solver "$RBO_Z3"
```

Check a difference against the intended SQL. An older version can also
contain a bug, and two translations can share one.

## Other reports checked separately

| Report | Evidence and scope |
| --- | --- |
| [Legacy semi lookup, #63031](https://github.com/ydb-platform/ydb/pull/63031) | The old lookup dropped the department condition. Both join directions returned an extra employee on December 14 and passed on December 26. The solver input from an equivalent EXISTS comparison also reproduced it. The failing legacy path emits no New RBO pair. |
| [Opposite top-one branches, #58678](https://github.com/ydb-platform/ydb/issues/58678) and [outer join key, #65468](https://github.com/ydb-platform/ydb/issues/65468) | With the forced frontend the legacy path duplicated the minimum in the first case and lost an unmatched row in the second. New parser or New RBO controls returned the expected answers. Synthetic one-sided changes were detected. |
| [INSERT SELECT, #62304](https://github.com/ydb-platform/ydb/pull/62304), [column mapping, #54970](https://github.com/ydb-platform/ydb/pull/54970) and [shared writes, #58447](https://github.com/ydb-platform/ydb/pull/58447) | With the forced frontend on December 14, the standalone top-one read chose `(2,10)` while the insert returned `(1,30)`. Native-parser INSERT RETURNING controls passed. Write effects and equality of stored and returned values require a different observation. The capture tool requested fallback on the mapping and volatile write examples. |
| [Predicate pushdown, #63313](https://github.com/ydb-platform/ydb/pull/63313), [keyless LEFT, #63251](https://github.com/ydb-platform/ydb/pull/63251) and [zero-width FULL, #64467](https://github.com/ydb-platform/ydb/pull/64467) | Older executions failed. Preparation failures and runtime assertions need an engine check. A separate constant-false reduction intermittently timed out on December 26. Completed runs returned the expected empty result. |
| [Legacy COUNT, #55871](https://github.com/ydb-platform/ydb/issues/55871) and [keyless aggregate guard, #59741](https://github.com/ydb-platform/ydb/issues/59741) | Did not reproduce the old wrong answers in the tested configurations. The verifier distinguished the changed empty-count default and a guard moved below COUNT when given those alternatives. |
| [Hash mask, #55758](https://github.com/ydb-platform/ydb/issues/55758), [PG numeric, #57240](https://github.com/ydb-platform/ydb/issues/57240), [composite filter decoding, #65166](https://github.com/ydb-platform/ydb/pull/65166) and [system view, #53620](https://github.com/ydb-platform/ydb/issues/53620) | Layout, type-specific equality and the selected reader are execution contracts. Swapping the NULL-safe mask in a flat SQL reference produced a witness. That does not test the actual decoder. |
| [Floating MAX, #59353](https://github.com/ydb-platform/ydb/issues/59353) and [#59370](https://github.com/ydb-platform/ydb/pull/59370) | For inputs 1 and NaN, December 26 returned 1 with column pushdown and NaN without it for both Float and Double. Both logical captures now verify. Changing logical MAX to MIN is detectable even through the String cast. The observed pushdown divergence occurs outside that comparison. |
| [ANY join, #64256](https://github.com/ydb-platform/ydb/pull/64256), [DISTINCT aliases, #63060](https://github.com/ydb-platform/ydb/pull/63060) and [shared row reads, #48216](https://github.com/ydb-platform/ydb/issues/48216) | The older legacy ANY reduction failed preparation. The newer legacy path succeeded. The New RBO reduction yielded no comparable pair. Duplicate definitions and failures to assign shared reads similarly require preparation checks. |
| [TPC-H and TPC-DS, #54814](https://github.com/ydb-platform/ydb/issues/54814) | On 18 corresponding December 26 captures, 17 passed at two rows. TPC-DS Q6 exposed the known scalar-cardinality difference. Additional Q14 and Q54 checks also reproduced [#62957](https://github.com/ydb-platform/ydb/issues/62957). The original SF100 outputs were unavailable. Ties and unspecified column order limit comparisons of output files. |

## Evidence and limits

* I screened public reports, pull requests and source history across contributors
  from June 30 through December 30, 2026. The 74 GitHub searches returned
  564 distinct issues, 703 merged PRs and 220 unmerged PRs. These are candidate
  records, including duplicates of the same underlying problem. A PR author
  need not be the original finder. Private reports and an authoritative team
  roster were unavailable.
* Source review reached [December 30 main](https://github.com/ydb-platform/ydb/commit/bb8307be7f15690506fa95fad635bfe83068a14b).
  Engine runs used [December 14](https://github.com/ydb-platform/ydb/commit/d1f2ce9dd6563ae29fd64bae8f681a93e8d5fc51)
  and [December 26](https://github.com/ydb-platform/ydb/commit/32979253d20e71dc8aea20f4d147e6de7a6191d5)
  with optimizer fallback disabled. The older exporter is an archived December
  13 verifier-branch binary with no embedded revision. The newer exporter uses
  the December 26 base. These are separate binaries. The engine observations
  do not establish which problems remain on December 30 main.
* The generated stress set comprised 182 cases focused on NULL-sensitive
  rewrites. At one row per base table and two tasks, `verify-endpoint` gave
  **44 counterexamples, 128 bounded proofs and 10 unsupported inputs**.
  All 44 exact solver inputs reproduced on YDB against independent SQLite
  results. There were 41 NULL-safe reorder cases and three instances of the
  known empty-group fallback loss. One recorded control input per proof
  also agreed. That check validates only the recorded input. Ten preparations
  failed, eight involving shared joins with spilling disabled and two involving
  join hints. Variants are separate tests of two underlying problems.
* The earlier [seven-fix study](HISTORICAL_MUTATIONS.md#seven-historical-optimizer-fixes)
  asked which known errors the verifier can distinguish after injection.
  This study asks which errors actually reach a comparison. The samples
  overlap and the counts should be read separately.
