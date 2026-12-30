CREATE TABLE `/Root/A` (id Int32 NOT NULL, b Int32, c Int32, s String, PRIMARY KEY (id)) WITH (STORE=COLUMN);
CREATE TABLE `/Root/B` (id Int32 NOT NULL, b Int32, c Int32, PRIMARY KEY (id)) WITH (STORE=COLUMN);
CREATE TABLE `/Root/C` (id Int32 NOT NULL, b Int32, PRIMARY KEY (id)) WITH (STORE=COLUMN);
CREATE TABLE `/Root/D` (id Int32 NOT NULL, b Decimal(10,0), PRIMARY KEY (id)) WITH (STORE=COLUMN);
CREATE TABLE `/Root/E` (id Int32 NOT NULL, b Decimal(12,1), PRIMARY KEY (id)) WITH (STORE=COLUMN);

CREATE TABLE `/Root/Nums` (k Int64 NOT NULL, PRIMARY KEY (k))
PARTITION BY HASH(k) WITH (STORE=COLUMN, PARTITION_COUNT=4);
CREATE TABLE `/Root/Decs` (id Int64 NOT NULL, k Decimal(22,2) NOT NULL, PRIMARY KEY (id))
PARTITION BY HASH(id) WITH (STORE=COLUMN, PARTITION_COUNT=4);
CREATE TABLE `/Root/LeftNums` (id Int64 NOT NULL, k Int64 NOT NULL, PRIMARY KEY (id)) WITH (STORE=COLUMN);
CREATE TABLE `/Root/DoubleKeys` (k Double NOT NULL, id Int64, pk Int32 NOT NULL, PRIMARY KEY (pk)) WITH (STORE=COLUMN);
CREATE TABLE `/Root/RightNums` (id Int64 NOT NULL, k Int64 NOT NULL, PRIMARY KEY (id)) WITH (STORE=COLUMN);

CREATE TABLE `/Root/Mod` (a Int32 NOT NULL, PRIMARY KEY (a))
PARTITION BY HASH(a) WITH (STORE=COLUMN, PARTITION_COUNT=2, PARTITION_BY_HASH_FUNCTION='modulo_n');
CREATE TABLE `/Root/Uni` (a Int32 NOT NULL, PRIMARY KEY (a))
PARTITION BY HASH(a) WITH (STORE=COLUMN, PARTITION_COUNT=2);
CREATE TABLE `/Root/Matches` (a Int32 NOT NULL, b Int32 NOT NULL, PRIMARY KEY (a))
PARTITION BY HASH(a) WITH (STORE=COLUMN, PARTITION_COUNT=2);
CREATE TABLE `/Root/LookupRows` (a Int32 NOT NULL, PRIMARY KEY (a));
CREATE TABLE `/Root/MoreRows` (a Int32 NOT NULL, PRIMARY KEY (a));
CREATE TABLE `/Root/Payload` (id Int64 NOT NULL, s String, PRIMARY KEY (id))
PARTITION BY HASH(id) WITH (STORE=COLUMN, PARTITION_COUNT=16);

-- PullMap-01
PRAGMA YqlSelect='force';
PRAGMA ydb.CostBasedOptimizationLevel='0';
SELECT x.computed AS computed, y.id AS y FROM
    (SELECT a.id AS id, a.c AS p, IF(a.c IS NULL,7,NULL) AS computed
     FROM `/Root/A` AS a INNER JOIN `/Root/C` AS c ON a.id=c.id) AS x
FULL JOIN `/Root/B` AS y ON x.id=y.b ORDER BY computed, y;

-- Residual-01
PRAGMA YqlSelect='force';
PRAGMA ydb.CostBasedOptimizationLevel='4';
PRAGMA ydb.OptimizerHints='JoinOrder((a c) b)';
SELECT a.id AS k, c.id AS c FROM `/Root/A` AS a LEFT JOIN `/Root/B` AS b ON a.id=b.b
JOIN `/Root/C` AS c ON a.id=c.id AND b.c=c.b ORDER BY k, c;

-- Hyperedge-01
PRAGMA YqlSelect='force';
SELECT x.id AS a, y.id AS b, z.id AS c
FROM `/Root/A` AS x LEFT JOIN `/Root/B` AS y ON x.b=y.id
JOIN `/Root/C` AS z ON x.c=z.id AND y.c=z.b
ORDER BY a, b, c;

-- OuterNull-01
PRAGMA YqlSelect='force';
SELECT x.id AS a, z.id AS c
FROM `/Root/A` AS x LEFT JOIN `/Root/B` AS y ON x.b=y.b
JOIN `/Root/C` AS z ON x.c=z.id AND y.c IS NOT DISTINCT FROM z.b
ORDER BY a, c;

-- Pair-01
PRAGMA YqlSelect='force';
SELECT x.id AS a, y.id AS b
FROM `/Root/A` AS x JOIN `/Root/B` AS y ON x.c=y.c AND x.b=y.b
ORDER BY a, b;

-- Opposite-01
PRAGMA YqlSelect='force';
SELECT id FROM (SELECT id FROM `/Root/A` ORDER BY id ASC LIMIT 1) AS lo
UNION ALL SELECT id FROM (SELECT id FROM `/Root/A` ORDER BY id DESC LIMIT 1) AS hi
ORDER BY id;

-- Distinct-01
PRAGMA YqlSelect='force';
SELECT COUNT(*) AS n FROM (
    SELECT DISTINCT a.b + SUM(a.c) AS expr FROM `/Root/A` AS a
    WHERE EXISTS (SELECT 1 FROM `/Root/B` AS b WHERE a.b=b.b)
    GROUP BY a.b
) AS g WHERE g.expr=1;

-- Semi-01
PRAGMA YqlSelect='force';
SELECT COUNT(*) AS n FROM `/Root/A` AS a
WHERE EXISTS (SELECT 1 FROM `/Root/B` AS b WHERE a.c=b.c);

-- FullGroup-01
PRAGMA YqlSelect='force';
PRAGMA ydb.CostBasedOptimizationLevel='4';
PRAGMA ydb.OptShuffleElimination='true';
PRAGMA ydb.OptimizerHints='JoinType(x y Shuffle) JoinOrder(x y)';
SELECT x.c AS k, COUNT(y.c) AS n
FROM `/Root/A` AS x FULL JOIN `/Root/B` AS y ON x.c=y.c
GROUP BY x.c;

-- Shuffle-01
PRAGMA YqlSelect='force';
PRAGMA ydb.CostBasedOptimizationLevel='4';
PRAGMA ydb.OptimizerHints='JoinType(x y Shuffle) JoinOrder(x y)';
SELECT x.id AS a, y.id AS b
FROM `/Root/A` AS x JOIN `/Root/B` AS y ON x.c=y.c AND x.b=y.b
ORDER BY a, b;

-- LateCast-01
PRAGMA YqlSelect='force';
PRAGMA ydb.CostBasedOptimizationLevel='4';
PRAGMA ydb.UseBlockHashJoin='false';
PRAGMA ydb.OptShuffleElimination='false';
PRAGMA ydb.OptimizerHints='JoinType(x y Shuffle) JoinOrder(x y)';
SELECT COUNT(*) AS n FROM `/Root/Nums` AS x JOIN `/Root/Decs` AS y ON x.k=y.k;

-- LateCast-02
PRAGMA YqlSelect='force';
PRAGMA ydb.CostBasedOptimizationLevel='4';
PRAGMA ydb.UseBlockHashJoin='false';
PRAGMA ydb.OptShuffleElimination='true';
PRAGMA ydb.OptimizerHints='JoinType(x y Shuffle) JoinOrder(x y)';
SELECT COUNT(*) AS n
FROM (SELECT CAST(k AS Decimal(22,2)) AS k FROM `/Root/Nums` AS src) AS x
JOIN `/Root/Decs` AS y ON x.k=y.k;

-- Scalar-01
PRAGMA YqlSelect='force';
SELECT id, (SELECT DISTINCT c FROM `/Root/B`) AS scalar FROM `/Root/A`;

-- Rollup-01
PRAGMA YqlSelect='force';
SELECT b, COUNT(DISTINCT c) AS n FROM `/Root/A` GROUP BY ROLLUP(b);

-- Scale-01
PRAGMA YqlSelect='force';
PRAGMA ydb.CostBasedOptimizationLevel='0';
PRAGMA ydb.HashJoinMode='grace';
SELECT x.id AS a FROM `/Root/D` AS x
WHERE EXISTS (SELECT 1 FROM `/Root/E` AS y WHERE x.b=y.b);

-- Required-01
PRAGMA YqlSelect='force';
SELECT x.id AS a, y.id AS b FROM `/Root/A` AS x LEFT JOIN `/Root/B` AS y ON x.id=y.b
WHERE y.id>0 ORDER BY a;

-- DecimalNan-01
PRAGMA YqlSelect='force';
PRAGMA ydb.CostBasedOptimizationLevel='0';
PRAGMA ydb.HashJoinMode='grace';
SELECT x.id AS a FROM `/Root/D` AS x
WHERE EXISTS (SELECT 1 FROM `/Root/D` AS y WHERE x.b=y.b)
ORDER BY a;

-- EmptySum-01
PRAGMA YqlSelect='force';
SELECT x.id AS a, (SELECT COALESCE(SUM(y.c),0) FROM `/Root/B` AS y WHERE x.b=y.b) AS n
FROM `/Root/A` AS x;

-- Width-01
PRAGMA YqlSelect='force';
SELECT id FROM `/Root/A` ORDER BY id LIMIT 4294967297ul;

-- Width-02
PRAGMA YqlSelect='force';
SELECT id FROM `/Root/A` ORDER BY id LIMIT 4294967296ul;

-- Width-03
PRAGMA YqlSelect='force';
SELECT id FROM `/Root/A` ORDER BY id LIMIT 4294967298ul;

-- Sharding-01
PRAGMA YqlSelect='force';
PRAGMA ydb.CostBasedOptimizationLevel='4';
PRAGMA ydb.OptShuffleElimination='true';
PRAGMA ydb.OptimizerHints='JoinType(x y Shuffle) JoinOrder(x y)';
SELECT x.a AS k, y.a AS v FROM `/Root/Mod` AS x JOIN `/Root/Matches` AS y ON x.a=y.b ORDER BY k;

-- Sharding-02
PRAGMA YqlSelect='force';
PRAGMA ydb.CostBasedOptimizationLevel='4';
PRAGMA ydb.OptShuffleElimination='false';
PRAGMA ydb.OptimizerHints='JoinType(x y Shuffle) JoinOrder(x y)';
SELECT x.a AS k, y.a AS v FROM `/Root/Mod` AS x JOIN `/Root/Matches` AS y ON x.a=y.b ORDER BY k;

-- Sharding-03
PRAGMA YqlSelect='force';
PRAGMA ydb.CostBasedOptimizationLevel='4';
PRAGMA ydb.OptShuffleElimination='true';
PRAGMA ydb.OptimizerHints='JoinType(x y Shuffle) JoinOrder(x y)';
SELECT x.a AS k, y.a AS v FROM `/Root/Uni` AS x JOIN `/Root/Matches` AS y ON x.a=y.b ORDER BY k;

-- LookupHash-01
PRAGMA YqlSelect='force';
PRAGMA ydb.CostBasedOptimizationLevel='4';
PRAGMA ydb.UseBlockHashJoin='false';
PRAGMA ydb.OptShuffleElimination='true';
PRAGMA ydb.ShuffleEliminationJoinNumCutoff='3';
PRAGMA ydb.OptimizerHints='JoinType(a l Lookup) JoinType(a l b Shuffle) JoinOrder((a l) b)';
SELECT a.a AS x, l.a AS y, b.b AS z FROM `/Root/Uni` AS a
JOIN `/Root/LookupRows` AS l ON a.a=l.a
JOIN `/Root/Matches` AS b ON a.a=b.b;

-- LookupHash-02
PRAGMA YqlSelect='force';
PRAGMA ydb.CostBasedOptimizationLevel='4';
PRAGMA ydb.UseBlockHashJoin='false';
PRAGMA ydb.OptShuffleElimination='true';
PRAGMA ydb.ShuffleEliminationJoinNumCutoff='3';
PRAGMA ydb.OptimizerHints='JoinType(a l Lookup) JoinType(a l m Lookup) JoinType(a l m b Shuffle) JoinOrder(((a l) m) b)';
SELECT a.a AS x, l.a AS y, m.a AS z, b.b AS w FROM `/Root/Uni` AS a
JOIN `/Root/LookupRows` AS l ON a.a=l.a
JOIN `/Root/MoreRows` AS m ON a.a=m.a
JOIN `/Root/Matches` AS b ON a.a=b.b;

-- LeftFilter-01
PRAGMA YqlSelect='force';
SELECT a.id AS a, b.id AS b FROM `/Root/A` AS a
LEFT JOIN `/Root/B` AS b ON a.c=b.c AND a.id>b.id ORDER BY a, b;

-- ExistsFilter-01
PRAGMA YqlSelect='force';
SELECT a.id AS a FROM `/Root/A` AS a
WHERE EXISTS (SELECT 1 FROM `/Root/B` AS b WHERE a.c=b.c AND a.id>b.id) ORDER BY a;

-- ExistsFilter-02
PRAGMA YqlSelect='force';
SELECT a.id AS a FROM `/Root/A` AS a
WHERE NOT EXISTS (SELECT 1 FROM `/Root/B` AS b WHERE a.c=b.c AND a.id>b.id) ORDER BY a;

-- GroupedKey-01
PRAGMA YqlSelect='force';
SELECT a.id AS a, COUNT(*) AS n FROM `/Root/A` AS a
LEFT JOIN (SELECT b, MIN(c) AS c FROM `/Root/B` GROUP BY b) AS b ON a.id=b.b
JOIN `/Root/C` AS c ON a.id=c.b AND b.c=c.id GROUP BY a.id ORDER BY a;

-- FloatClosure-01
PRAGMA YqlSelect='force';
SELECT a.k AS a, c.id AS c FROM `/Root/Nums` AS a
JOIN `/Root/Nums` AS b ON a.k=CAST(b.k AS Double)
JOIN `/Root/Decs` AS c ON c.id=CAST(b.k AS Double) ORDER BY a, c;

-- FloatClosure-02
PRAGMA YqlSelect='force';
PRAGMA ydb.CostBasedOptimizationLevel='4';
PRAGMA ydb.OptimizerHints='JoinOrder((a c) b)';
SELECT a.id AS x, c.id AS y FROM `/Root/LeftNums` AS a
JOIN `/Root/DoubleKeys` AS b ON a.k=b.k AND a.id=b.id
JOIN `/Root/RightNums` AS c ON c.k=b.k AND c.id=b.id;

-- Coalesced-01
PRAGMA YqlSelect='force';
SELECT COALESCE(a.b,b.b) AS k FROM `/Root/A` AS a
FULL JOIN `/Root/B` AS b ON a.b=b.b ORDER BY k;

-- Unwrap-01
SELECT UNWRAP(s) AS value FROM `/Root/Payload` ORDER BY id LIMIT 1;

-- Unwrap-02
SELECT UNWRAP(s) AS value FROM `/Root/Payload` WHERE s IS NOT NULL ORDER BY id LIMIT 1;

-- ScalarType-01
PRAGMA YqlSelect='force';
SELECT a.id AS a, (SELECT COUNT(*) FROM `/Root/B`) AS n FROM `/Root/A` AS a ORDER BY a;
