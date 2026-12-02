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
sorts, aggregates, grouping sets, unions, replication ports and packed CBO
trees. A dependent join binds each outer row in its right subtree. Deterministic
closed inputs can be shared across invocations, including a keyless aggregate
that produces a row for an empty match. Scalar, IN and EXISTS subplans retain
their consumer scope. Nullable IN bindings preserve SQL TRUE, FALSE and UNKNOWN,
including the empty-set case. Keyless joins retain their residual predicates. Rank, partitioned Decimal SUM/AVG and ordered running
Decimal SUM/MAX preserve the shared peer order of each logical window.

The type of a new optimizer expression can be absent until the next type pass.
The interpreter derives member types from the bound row, constant types from
their constructors and cast destinations from their YQL descriptors. When
ComputeTypes shows a physical Decimal or integral AVG tuple, the interpreter follows its
union and projection mappings to the original intermediate AVG. The semantic
validator checks the producer, typed null padding, final consumer and result.
Each scalar cardinality guard creates an obligation on its actual input rows.

Scalar handlers cover booleans, fixed-width integers, String/Utf8, temporal
arithmetic and Decimal. They preserve optional values, lexical bindings,
external parameters, SQL IN collections and checked casts. Normalized DateTime2
operations validate the UDF signature and options. A literal Date cast uses
MiniKQL's numeric field widths. Binary64, symbolic byte operations and dynamic
date parsing use the kernel's abstractions. A proof must hold for every admitted
interpretation. An abstract mismatch or reachable string-length exclusion
returns `UNKNOWN`.

At the logical pair boundary, catalog keys and grouping keys can establish that
a join has at most one matching row on one side. The verifier then allocates
one candidate per row of the other side. For matching terminal sorts whose
keys are visible, it can compare output bags directly after proving that every
LIMIT is nonbinding at the requested bound. Binding limits and different sort
keys retain the sequence comparison. For pure products, filters, projections
and standard aggregates, a structural comparison can discharge the bag
obligation by matching table occurrences, SQL predicates, grouping keys and
scalar arguments. A successful match is recorded as `logical_bag_congruence`.
The regular evaluator checks model-domain obligations for both plans first.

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

The verdict records the archive hashes and uses the
`OPTIMIZER_TRANSFORMATION_PAIR` scope. When the initial archive is the left
input, the verifier reuses its parsed plan and ordering observation. The same
check on saved outputs from `lower` uses `python3 -m rbo_verifier` with
`--diagnostic-transformation-pair --diagnostic-observation-snapshot initial.json`.

The ordinary endpoint verifier rejects these logical-only final snapshots. An
adjacent transformation proof is not a proof of the full optimizer pipeline.
Existing fully exported semantic endpoints continue to use the offline corpus
runner directly, including physical StageGraph semantics.

## Adding an API in Python

`lower.py` separates structural decoding from reviewed scalar handlers. A handler
receives typed, already-lowered operands and returns a typed semantic expression.
The adapter checks its result against the captured native annotation, then the
existing semantic IR validator checks the complete plan. Handlers are part of
the trusted semantic implementation and require independent semantic tests.

The `bool_xor` handler is a small example: two nonnullable Bool operands lower to
existing Boolean operations. The fixture test first removes `Xor` from the
registry and observes rejection, then adds the handler and lowers the identical
saved graph. Optional operands remain rejected. No native export rule changes.
The API accepts an explicit handler mapping for experiments; the CLI uses only
the checked-in, source-pinned default mapping and never loads executable code
from an archive.

```bash
RBO_Z3=/existing/z3 python3 -m unittest discover \
  -s ydb/core/kqp/opt/rbo/verification/native_adapter/tests
```

The Python unit tests use synthetic native structures for scoped mutations.
The compiled `NativeStructurePersistsTypedLogicalConformanceFixtures` test
writes paired native and semantic exports of filtered, unfiltered and
aggregate/sort/limit plans. Compare each pair with its logical root as the
observation. Removing the filter or changing the analytical limit from 1 to 0
produces a counterexample at two rows per table. Benchmark coverage is measured
separately by importing captures from the query directories.
