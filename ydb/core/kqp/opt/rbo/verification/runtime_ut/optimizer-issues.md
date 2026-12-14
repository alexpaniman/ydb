# YDB optimizer failures on `main`

[`d1f2ce9dd656`](https://github.com/ydb-platform/ydb/commit/d1f2ce9dd6563ae29fd64bae8f681a93e8d5fc51) - `EnableNewRBO=false / true` - fallback off - YQL `202603` - fresh database per case

## TPC-DS with empty sales tables

[Schema](https://github.com/ydb-platform/ydb/blob/d1f2ce9dd6563ae29fd64bae8f681a93e8d5fc51/ydb/core/kqp/ut/rbo/data/schema/tpcds.sql) - `WITH (STORE=COLUMN, AUTO_PARTITIONING_MIN_PARTITIONS_COUNT=16)`

`PRAGMA TablePathPrefix = '/Root/test/ds';` - Q14 spilling on - 5/5 runs per query

```sql
-- Q6
UPSERT INTO `/Root/test/ds/date_dim`
    (d_date_sk, d_date_id, d_year, d_moy, d_month_seq)
VALUES (1l, "d1"u, 2000l, 2l, 1l), (2l, "d2"u, 2000l, 2l, 2l);
```

```sql
-- Q14
UPSERT INTO `/Root/test/ds/date_dim`
    (d_date_sk, d_date_id, d_year, d_moy, d_dom, d_week_seq)
VALUES (1l, "d1"u, 1999l, 12l, 16l, 1l), (2l, "d2"u, 1999l, 12l, 16l, 2l);
```

```sql
-- Q54
UPSERT INTO `/Root/test/ds/date_dim`
    (d_date_sk, d_date_id, d_year, d_moy, d_month_seq)
VALUES (1l, "d1"u, 1999l, 3l, 1l), (2l, "d2"u, 1999l, 3l, 2l);
```

| SQL | Legacy | New RBO | Expected (legacy timing) |
| --- | --- | --- | --- |
| [Q6](https://github.com/ydb-platform/ydb/blob/d1f2ce9dd6563ae29fd64bae8f681a93e8d5fc51/ydb/core/kqp/ut/rbo/data/yql-tpcds/q6.yql) | 0 rows | `PRECONDITION_FAILED` (multiple scalar rows) | 0 rows |
| [Q14](https://github.com/ydb-platform/ydb/blob/d1f2ce9dd6563ae29fd64bae8f681a93e8d5fc51/ydb/core/kqp/ut/rbo/data/yql-tpcds/q14.yql) | 1 row with six `NULL`s, then 0 rows | `PRECONDITION_FAILED` (multiple scalar rows in statement 2) | 1 row with six `NULL`s, then 0 rows |
| [Q54](https://github.com/ydb-platform/ydb/blob/d1f2ce9dd6563ae29fd64bae8f681a93e8d5fc51/ydb/core/kqp/ut/rbo/data/yql-tpcds/q54.yql) | 0 rows | `PRECONDITION_FAILED` (multiple scalar rows) | 0 rows |

## Scalar subquery with no outer rows

<details>
<summary>Schema and SQL</summary>

```sql
CREATE TABLE outer_rows (id Int32 NOT NULL, v Int32, PRIMARY KEY (id))
    WITH (STORE=COLUMN, AUTO_PARTITIONING_MIN_PARTITIONS_COUNT=4);
CREATE TABLE inner_rows (id Int32 NOT NULL, v Int32, PRIMARY KEY (id))
    WITH (STORE=COLUMN, AUTO_PARTITIONING_MIN_PARTITIONS_COUNT=4);

UPSERT INTO inner_rows (id, v) VALUES (1, 1), (2, 2);
```

```sql
PRAGMA YqlSelect = 'force';
SELECT a.id, (SELECT DISTINCT b.v FROM inner_rows AS b) AS scalar_value
FROM outer_rows AS a;
```

</details>

| Legacy | New RBO | Expected (legacy timing) |
| --- | --- | --- |
| 0 rows | `PRECONDITION_FAILED` (multiple scalar rows) | 0 rows |

## `ROLLUP` counts one distinct value twice

<details>
<summary>Schema and SQL</summary>

```sql
CREATE TABLE `/Root/GroupingKeys` (id Int64 NOT NULL, a String, b String, PRIMARY KEY (id));

UPSERT INTO `/Root/GroupingKeys` (id, a, b)
VALUES (1l, 'x', 'same'), (2l, 'y', 'same');
```

```sql
PRAGMA YqlSelect = 'force';
SELECT a, COUNT(DISTINCT b) AS n
FROM `/Root/GroupingKeys`
GROUP BY ROLLUP(a);
```

</details>

| Legacy | New RBO | Expected |
| --- | --- | --- |
| `(NULL, 1)`, `("x", 1)`, `("y", 1)` | `(NULL, 2)`, `("x", 1)`, `("y", 1)` | `(NULL, 1)`, `("x", 1)`, `("y", 1)` |

## `FULL JOIN` splits a single NULL group

<details>
<summary>Schema and SQL</summary>

```sql
CREATE TABLE lhs (Id Uint64 NOT NULL, K Int64 NOT NULL, PRIMARY KEY(Id))
    WITH (STORE=COLUMN, AUTO_PARTITIONING_MIN_PARTITIONS_COUNT=16);
CREATE TABLE rhs (Id Uint64 NOT NULL, K Int64 NOT NULL, PRIMARY KEY(Id))
    WITH (STORE=COLUMN, AUTO_PARTITIONING_MIN_PARTITIONS_COUNT=16);

UPSERT INTO rhs (Id, K)
VALUES
    (0ul, -16l), (1ul, -15l), (2ul, -14l), (3ul, -13l), (4ul, -12l),
    (5ul, -11l), (6ul, -10l), (7ul, -9l), (8ul, -8l), (9ul, -7l),
    (10ul, -6l), (11ul, -5l), (12ul, -4l), (13ul, -3l), (14ul, -2l),
    (15ul, -1l), (16ul, 0l), (17ul, 1l), (18ul, 2l), (19ul, 3l),
    (20ul, 4l), (21ul, 5l), (22ul, 6l), (23ul, 7l), (24ul, 8l),
    (25ul, 9l), (26ul, 10l), (27ul, 11l), (28ul, 12l), (29ul, 13l),
    (30ul, 14l), (31ul, 15l);
```

```sql
PRAGMA YqlSelect = 'force';
PRAGMA ydb.CostBasedOptimizationLevel = '4';
PRAGMA ydb.OptShuffleElimination = 'true';
PRAGMA ydb.OptimizerHints = 'JoinType(l r Shuffle) JoinOrder(l r)';
SELECT l.K AS k, COUNT(r.K) AS n
FROM lhs AS l FULL OUTER JOIN rhs AS r ON l.K = r.K
GROUP BY l.K;
```

</details>

| Legacy | New RBO | Expected |
| --- | --- | --- |
| `(NULL, 32)` | `(NULL, 7)`, `(NULL, 7)`, `(NULL, 9)`, `(NULL, 9)` | `(NULL, 32)` |

## Equal Decimal keys with different scales

<details>
<summary>Schema and SQL</summary>

`UseBlockHashJoin=false`

```sql
CREATE TABLE `/Root/DecimalDomainLow` (
    Id Int32 NOT NULL, K Decimal(10,0) NOT NULL,
    PRIMARY KEY(Id)
) WITH (Store = Column);
CREATE TABLE `/Root/DecimalDomainHigh` (
    Id Int32 NOT NULL, K Decimal(12,1) NOT NULL,
    PRIMARY KEY(Id)
) WITH (Store = Column);

UPSERT INTO `/Root/DecimalDomainLow` (Id, K)
VALUES (1, Unwrap(CAST('1' AS Decimal(10,0))));
UPSERT INTO `/Root/DecimalDomainHigh` (Id, K)
VALUES (1, Unwrap(CAST('1.0' AS Decimal(12,1))));
```

```sql
PRAGMA YqlSelect = 'force';
PRAGMA ydb.CostBasedOptimizationLevel = '0';
PRAGMA ydb.HashJoinMode = 'grace';
SELECT l.Id AS id, l.K AS original_key
FROM `/Root/DecimalDomainLow` AS l
WHERE EXISTS (SELECT 1 FROM `/Root/DecimalDomainHigh` AS r WHERE r.K = l.K);
```

```sql
PRAGMA YqlSelect = 'force';
PRAGMA ydb.CostBasedOptimizationLevel = '0';
PRAGMA ydb.HashJoinMode = 'grace';
SELECT l.Id AS id, l.K AS original_key
FROM `/Root/DecimalDomainLow` AS l
WHERE NOT EXISTS (SELECT 1 FROM `/Root/DecimalDomainHigh` AS r WHERE r.K = l.K);
```

</details>

| Query | Legacy | New RBO | Expected |
| --- | --- | --- | --- |
| `EXISTS` | `(1, 1)` | 0 rows | `(1, 1)` |
| `NOT EXISTS` | 0 rows | `(1, 1)` | 0 rows |

## `ORDER BY ... LIMIT 1` evaluates a discarded NULL

<details>
<summary>Schema and SQL</summary>

```sql
CREATE TABLE t (Id Int64 NOT NULL, S String, PRIMARY KEY(Id))
    WITH (STORE=COLUMN, AUTO_PARTITIONING_MIN_PARTITIONS_COUNT=16);

UPSERT INTO t (Id, S) VALUES (1l, 'present'), (2l, NULL);
```

```sql
SELECT UNWRAP(S) AS RequiredString FROM t ORDER BY Id LIMIT 1;
```

</details>

| Legacy | New RBO | Expected |
| --- | --- | --- |
| `("present")` | `Failed to unwrap empty optional` | `("present")` |

## `LEFT JOIN` changes result nullability

<details>
<summary>Schema and SQL</summary>

```sql
CREATE TABLE lhs (id Int64 NOT NULL, k Int64, PRIMARY KEY (id)) WITH (STORE=COLUMN);
CREATE TABLE rhs (id Int64 NOT NULL, k Int64, PRIMARY KEY (id)) WITH (STORE=COLUMN);

UPSERT INTO lhs (id, k) VALUES (0l, 0l), (1l, 1l);
UPSERT INTO rhs (id, k) VALUES (-1l, 1l), (2l, 1l);
```

```sql
SELECT l.id AS a, r.id AS b
FROM lhs AS l LEFT JOIN rhs AS r ON l.id = r.k
WHERE r.id > 0 ORDER BY l.id;
```

</details>

| Legacy | New RBO | Expected |
| --- | --- | --- |
| `(1, 2)`, `b Optional<Int64>` | `(1, 2)`, `b Int64` | `(1, 2)`, `b Optional<Int64>` |

## `HAVING TRUE` fails during preparation

<details>
<summary>Schema and SQL</summary>

```sql
CREATE TABLE probes (id Int64 NOT NULL, val Int64, PRIMARY KEY(id)) WITH (STORE=COLUMN);

UPSERT INTO probes (id, val) VALUES (1l, 3l), (2l, 3l);
```

```sql
SELECT p.val, COUNT(*) AS n FROM probes AS p GROUP BY p.val HAVING TRUE;
```

</details>

| Legacy | New RBO | Expected |
| --- | --- | --- |
| `(3, 2)` | `Invalid number of filters for HAVING` | `(3, 2)` |

## NULL-safe left join fails during preparation

<details>
<summary>Schema and SQL</summary>

```sql
CREATE TABLE `/Root/lineitem` (
    l_comment Utf8, l_commitdate Date, l_discount Decimal(12, 2),
    l_extendedprice Decimal(12, 2), l_linenumber Int32 NOT NULL, l_linestatus Utf8,
    l_orderkey Int64 NOT NULL, l_partkey Int64, l_quantity Decimal(12, 2),
    l_receiptdate Date, l_returnflag Utf8, l_shipdate Date, l_shipinstruct Utf8,
    l_shipmode Utf8, l_suppkey Int64, l_tax Decimal(12, 2),
    PRIMARY KEY (l_orderkey, l_linenumber)
) WITH (STORE=COLUMN);
CREATE TABLE `/Root/nation` (
    n_comment Utf8, n_name Utf8, n_nationkey Int32 NOT NULL, n_regionkey Int32,
    PRIMARY KEY(n_nationkey)
) WITH (STORE=COLUMN);

UPSERT INTO lineitem (l_orderkey, l_linenumber, l_suppkey)
VALUES (1l, 1, NULL), (2l, 1, 7l);
UPSERT INTO nation (n_nationkey, n_regionkey) VALUES (1, NULL), (2, 7);
```

```sql
PRAGMA YqlSelect = 'force';
SELECT l.l_orderkey, n.n_nationkey
FROM lineitem AS l
LEFT JOIN nation AS n
    ON l.l_suppkey IS NOT DISTINCT FROM n.n_regionkey;
```

</details>

| Legacy | New RBO | Expected |
| --- | --- | --- |
| `(1, 1)`, `(2, 2)` | `No key columns when inlining join filter` | `(1, 1)`, `(2, 2)` |

## `LIMIT 0` fails on an empty table

<details>
<summary>Schema and SQL</summary>

```sql
CREATE TABLE t (Id Int64 NOT NULL, S String, PRIMARY KEY(Id)) WITH (STORE=COLUMN);
```

```sql
SELECT UNWRAP(S) FROM t LIMIT 0;
```

</details>

| Legacy | New RBO | Expected |
| --- | --- | --- |
| 0 rows | `Expected wide flow` | 0 rows |

## Decimal NaN matches itself in joins

<details>
<summary>Schema and SQL</summary>

`UseBlockHashJoin=false`

```sql
CREATE TABLE dl (Id Int32 NOT NULL, K Decimal(10,0), Marker Int32, PRIMARY KEY(Id));
CREATE TABLE dr (Id Int32 NOT NULL, K Decimal(10,0), Marker Int32, PRIMARY KEY(Id));

UPSERT INTO dl (Id, K, Marker)
VALUES
    (1, CAST('7' AS Decimal(10,0)), 10),
    (2, NULL, 30),
    (3, CAST('nan' AS Decimal(10,0)), 40);
UPSERT INTO dr (Id, K, Marker)
VALUES
    (1, CAST('7' AS Decimal(10,0)), 100),
    (2, NULL, 300),
    (3, CAST('nan' AS Decimal(10,0)), 400);
```

```sql
PRAGMA YqlSelect = 'force';
PRAGMA ydb.CostBasedOptimizationLevel = '0';
PRAGMA ydb.HashJoinMode = 'grace';
SELECT l.Marker AS a FROM dl AS l
WHERE EXISTS (SELECT 1 FROM dr AS r WHERE r.K = l.K)
ORDER BY a;
```

```sql
PRAGMA YqlSelect = 'force';
PRAGMA ydb.CostBasedOptimizationLevel = '0';
PRAGMA ydb.HashJoinMode = 'grace';
SELECT l.Marker AS a, r.Marker AS b
FROM dl AS l LEFT JOIN dr AS r ON l.K = r.K
ORDER BY a;
```

</details>

| Query | Legacy | New RBO | Expected |
| --- | --- | --- | --- |
| `EXISTS` | `(10)`, `(40)` | `(10)`, `(40)` | `(10)` |
| `LEFT JOIN` | `(10, 100)`, `(30, NULL)`, `(40, 400)` | `(10, 100)`, `(30, NULL)`, `(40, 400)` | `(10, 100)`, `(30, NULL)`, `(40, NULL)` |

## Correlated `SUM` loses the `COALESCE` default

<details>
<summary>Schema and SQL</summary>

```sql
CREATE TABLE t1 (a Int64 NOT NULL, PRIMARY KEY(a)) WITH (STORE=COLUMN);
CREATE TABLE t2 (id Int64 NOT NULL, a Int64, b Int64, PRIMARY KEY(id)) WITH (STORE=COLUMN);

UPSERT INTO t1 (a) VALUES (1l), (2l), (3l);
UPSERT INTO t2 (id, a, b) VALUES (1l, 1l, 7l), (2l, 1l, 5l), (3l, 3l, NULL);
```

```sql
PRAGMA YqlSelect = 'force';
SELECT l.a,
       (SELECT COALESCE(SUM(r.b), CAST(0 AS Int64))
        FROM t2 AS r WHERE r.a = l.a) AS v
FROM t1 AS l ORDER BY l.a;
```

</details>

| Legacy | New RBO | Expected |
| --- | --- | --- |
| `(1, 12)`, `(2, NULL)`, `(3, 0)` | `(1, 12)`, `(2, NULL)`, `(3, 0)` | `(1, 12)`, `(2, 0)`, `(3, 0)` |

## `LIMIT 4294967297` returns only one row

<details>
<summary>Schema and SQL</summary>

```sql
CREATE TABLE outer_rows (id Int64 NOT NULL, v Int64, PRIMARY KEY (id))
    WITH (STORE=COLUMN, AUTO_PARTITIONING_MIN_PARTITIONS_COUNT=1);

UPSERT INTO outer_rows (id, v) VALUES (1l, 0l), (0l, 0l);
```

```sql
PRAGMA YqlSelect = 'force';
SELECT id FROM outer_rows ORDER BY id LIMIT 4294967297ul;
```

</details>

| Legacy | New RBO | Expected |
| --- | --- | --- |
| `(0)` | `(0)` | `(0)`, `(1)` |

## `DISTINCT` separates signed zeros

<details>
<summary>Schema and SQL</summary>

```sql
CREATE TABLE inputs (id Int32 NOT NULL, fp Double, PRIMARY KEY (id))
    WITH (STORE=COLUMN, AUTO_PARTITIONING_MIN_PARTITIONS_COUNT=4);

UPSERT INTO inputs (id, fp)
VALUES (1, CAST("-0.0" AS Double)), (2, CAST("0.0" AS Double));
```

```sql
PRAGMA YqlSelect = 'force';
SELECT DISTINCT a.fp FROM inputs AS a;
```

```sql
PRAGMA YqlSelect = 'force';
SELECT (SELECT DISTINCT a.fp FROM inputs AS a) AS scalar_value;
```

</details>

| Query | Legacy | New RBO | Expected |
| --- | --- | --- | --- |
| `DISTINCT` | `(+0)`, `(-0)` | `(0)` | `(0)` |
| Scalar `DISTINCT` | `PRECONDITION_FAILED` (multiple scalar rows) | `(0)` | `(0)` |

## Nonzero sample deviation on four identical integers

<details>
<summary>Schema and SQL</summary>

`libmath_udf.so` - `DefaultEnableShuffleElimination=true`

```sql
CREATE TABLE samples (
    id Int64 NOT NULL, v Int64 NOT NULL, grp Int32 NOT NULL, seq Int32 NOT NULL,
    PRIMARY KEY (id)
) WITH (STORE=COLUMN, AUTO_PARTITIONING_MIN_PARTITIONS_COUNT=16);

UPSERT INTO samples (id, v, grp, seq)
VALUES
    (6657243955857192272l, 3002399751580331l, 7, 1),
    (8930327148264942513l, 3002399751580331l, 7, 2),
    (7055818653147882523l, 3002399751580331l, 7, 3),
    (3543325315892103824l, 3002399751580331l, 7, 4);
```

```sql
PRAGMA YqlSelect = 'force';
SELECT grp, COUNT(*) AS n, STDDEV_SAMPLE(v) AS s
FROM samples GROUP BY grp;
SELECT grp, COUNT(*) AS n
FROM samples GROUP BY grp
HAVING STDDEV_SAMPLE(v)>0.0;
```

</details>

| Result | Legacy | New RBO | Expected |
| --- | --- | --- | --- |
| `STDDEV_SAMPLE` | `0.25` (4/5), `0` (1/5) | `0.25` (3/5), `0` (2/5) | `0` |
| `HAVING` | `(7, 4)` (4/5), 0 rows (1/5) | 0 rows (4/5), `(7, 4)` (1/5) | 0 rows |
