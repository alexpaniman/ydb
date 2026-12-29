# Which historical optimizer faults can this verifier find?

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

## Measured results

On 2026-12-29 with Z3 4.16.0, one or two rows per table and up to two
tasks, 53 cases had these outcomes. All 53 controls passed in both modes.
Fifteen use a corrected plan, the other 38 compare the original to itself.

| Outcome | Cases | Evidence |
| --- | ---: | --- |
| `DETECTED` | 41 | Normal and explicit evaluation both found a difference. A fresh explicit model confirmed the normal witness. Another confirmed a separately chosen input. |
| `SCHEMA_MISMATCH` | 1 | The public result type changed. |
| `REJECTED` | 5 | A missing field, unresolved binding or duplicate name failed the expected admission check. |
| `OUTSIDE` | 3 | The IR cannot express the necessary evaluation guarantee or storage placement. |
| `EQUIVALENT` | 3 | Surplus work or changed estimates preserve the modeled outcomes. |

A timeout, missing decoded witness, unconfirmed difference, disagreement
or unexpected rejection fails the run. The two evaluation modes share IR
validation and scalar encoding. Explicit rows bypass structural proofs.
The two-task model uses deterministic symbolic routing. Replay fixes the
tables and allows a routing consistent with the model. For an actual hash
implementation one also needs routing evidence. For example, the
[Decimal routing test](routing_ut/decimal_shuffle_ut.cpp) checks that the
coefficients of `1` and `1.0` reach different tasks with two outputs.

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

| Reporter | Units | Replayed change matching the reported semantics | Original captures only | Related mutation only | Schema difference | Invalid-plan example | Outside or no plan |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| alexpaniman | 22 | 10 | 1 | 0 | 1 | 3 | 7 |
| Other reporters | 7 | 3 | 0 | 3 | 0 | 1 | 0 |
| Total | 29 | 13 | 1 | 3 | 1 | 4 | 7 |

**Fourteen units have a matching semantic counterexample** including the
original TPC-DS captures. A fifteenth is an output schema defect. The three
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
| 6. Eager Unwrap under Top | `discarded-unwrap` | Outside. Demand at the early site is not established. |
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
| [#64058](https://github.com/ydb-platform/ydb/issues/64058) | `storage-shuffle` | Outside. The predicted loss depends on MODULO_N placement. The checker refuses to assume uniform shard keys. |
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

All nine changes below replayed. This is a separate list of changes from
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
| `lossy-closure` | [#62928](https://github.com/ydb-platform/ydb/pull/62928) | Two distinct integers can equal the same Double. |
| `keyless-left` | [#63251](https://github.com/ydb-platform/ydb/pull/63251) | LEFT ON TRUE must retain rows when the right side is empty. |
| `exclusion-null-group` | [#63583](https://github.com/ydb-platform/ydb/pull/63583) | EXCLUSION also needs regrouping on the extended NULL key. |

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
| H10, H11 | `discarded-unwrap` and `filtered-unwrap` lack an early demand guarantee. |
| H17 | `redundant-required-check` preserves the result. |
| R2, R12, R15, R17, R23, R24, H3, H4, H5, H14 | Preparation, typing, metadata or export. No matching semantic injection here. |
| R3, R9, H15 | Optimization opportunity, missing event or termination. |
| R18, R19, R21, R22 | Runtime parser or allocation behavior. |
| R25 | Legacy optimizer. |

Fourteen groups have matching replayed changes. Six have a related
downstream mutation only. The other 22 lack a demonstrated semantic
detection. No counts in this document can be added across inventories.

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
