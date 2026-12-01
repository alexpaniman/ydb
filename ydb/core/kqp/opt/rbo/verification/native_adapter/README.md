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

Use `schema/tpcds.sql` and `yql-tpcds` for TPC-DS. Each query's `attempt.json`
records root and result ordinals, preparation issues, the completed stage and
the transformation count. A diagnostic stop ends preparation before physical
execution. Pair archives by root ordinal. Evaluate each original root against
its matching candidate under that original root's observation.

Logical operators include Read, Filter, Map, Join, Limit, Root, unit EmptySource,
Sort/TopSort, Aggregate, GroupingSets, UnionAll, Replicate ports and packed
CBOTree nodes. DependentJoin can bind a domain row to a scan or unit source
through scalar maps, filters and local captures. The adapter also handles rank, whole-partition Decimal SUM/AVG and ordered running Decimal SUM/MAX
with a shared peer ordering for functions in the same logical window, full-key index point lookup and the kernel's supported
subplan shapes. Scalar, IN and EXISTS bindings carry their consumer scope.
Correlated EXISTS filters and scalar aggregates keep the outer column identity when the inner
binding uses a different name. The kernel checks each inferred operator schema
against the native annotation.

Scalar handlers cover Boolean, fixed-width integers, String/Utf8, temporal
arithmetic with microsecond intervals, and Decimal. Binary64 expressions, integral
AVG and sample variance use the kernel’s explicit binary64 abstraction. An
abstract mismatch produces UNKNOWN. They preserve optional values, lexical IfPresent arguments,
external parameters, supported SqlIn collections and checked numeric casts.
Optional Map and FlatMap check the handler's lexical binding. Normalized
DateTime2 calls cover bounded literal day intervals, literal month/year shifts
and year extraction from UTC timestamps. The adapter checks the UDF signature,
argument flags and settings. Literal prefix predicates use exact byte ordering.
Stored-text Concat and Unicode.ToUpper check a conservative maximum result byte
length. UTF-8 validation preserves the input bytes on success. Symbolic
substring and suffix/containment predicates share deterministic
functions in both plans. Dynamic Date and Timestamp parsing uses shared validity
and value functions over the bounded temporal domain. A guaranteed non-NULL
fallback can discharge a subsequent Unwrap. UNSAT proves equivalence for all interpretations and
SAT produces UNKNOWN for this abstraction.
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
