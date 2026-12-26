CREATE TABLE `/Root/SetValues` (
                id Int64 NOT NULL, v Int32, PRIMARY KEY (id)
            ) WITH (Store = Column);

-- SetOperations-01
PRAGMA YqlSelect = 'force';
SELECT a, b FROM (
                SELECT v AS a FROM `/Root/SetValues` WHERE id = 5
                UNION ALL
                SELECT v AS b FROM `/Root/SetValues` WHERE id = 9
            ) ORDER BY a, b;

-- SetOperations-02
PRAGMA YqlSelect = 'force';
SELECT q.`left.x` AS a, q.`right.x` AS b FROM (
                SELECT v AS `left.x` FROM `/Root/SetValues` WHERE id = 5
                UNION ALL
                SELECT v AS `right.x` FROM `/Root/SetValues` WHERE id = 9
            ) AS q ORDER BY a, b;

-- SetOperations-03
PRAGMA YqlSelect = 'force';
SELECT * FROM (SELECT v AS x FROM `/Root/SetValues` WHERE id <= 5 INTERSECT SELECT v AS x FROM `/Root/SetValues` WHERE id > 5) ORDER BY x;

-- SetOperations-04
PRAGMA YqlSelect = 'force';
SELECT * FROM (SELECT v AS x FROM `/Root/SetValues` WHERE id <= 5 EXCEPT SELECT v AS x FROM `/Root/SetValues` WHERE id > 5) ORDER BY x;

-- SetOperations-05
PRAGMA YqlSelect = 'force';
SELECT * FROM (SELECT v AS x FROM `/Root/SetValues` WHERE id <= 5 UNION SELECT v AS x FROM `/Root/SetValues` WHERE id > 5) ORDER BY x;

-- SetOperations-06
PRAGMA YqlSelect = 'force';
SELECT IF(x >= 0, x, NULL) AS x FROM (SELECT COALESCE(v, 0) AS x FROM `/Root/SetValues` WHERE id <= 5 INTERSECT SELECT COALESCE(v, 0) AS x FROM `/Root/SetValues` WHERE id > 5) ORDER BY x;

-- SetOperations-07
PRAGMA YqlSelect = 'force';
SELECT IF(x >= 0, x, NULL) AS x FROM (SELECT COALESCE(v, 0) AS x FROM `/Root/SetValues` WHERE id <= 5 EXCEPT SELECT COALESCE(v, 0) AS x FROM `/Root/SetValues` WHERE id > 5) ORDER BY x;

-- SetOperations-08
PRAGMA YqlSelect = 'force';
SELECT IF(c > 0, c, NULL) AS n FROM (SELECT COUNT(*) AS c FROM (SELECT Unwrap(CAST('nan' AS Decimal(15,4))) AS x FROM `/Root/SetValues` WHERE id <= 2 INTERSECT SELECT Unwrap(CAST('nan' AS Decimal(15,4))) AS x FROM `/Root/SetValues` WHERE id = 3));

-- SetOperations-09
PRAGMA YqlSelect = 'force';
SELECT a, b FROM (
                SELECT v AS a FROM `/Root/SetValues` WHERE id <= 5
                INTERSECT
                SELECT v AS b FROM `/Root/SetValues` WHERE id > 5
            ) ORDER BY a, b;

-- SetOperations-10
PRAGMA YqlSelect = 'force';
SELECT * FROM (
                SELECT id AS x FROM `/Root/SetValues` WHERE id = 5
                UNION ALL
                SELECT v AS x FROM `/Root/SetValues` WHERE id IN (6, 9)
            ) ORDER BY x;

-- SetOperations-11
PRAGMA YqlSelect = 'force';
SELECT a, b FROM (
                SELECT v AS b, v + 10 AS a FROM `/Root/SetValues` WHERE id = 5
                UNION ALL
                SELECT v + 20 AS a, v AS b FROM `/Root/SetValues` WHERE id = 9
            ) ORDER BY a, b;

-- SetOperations-12
PRAGMA YqlSelect = 'force';
SELECT a, b, c FROM (
                SELECT v AS c, v + 10 AS a FROM `/Root/SetValues` WHERE id = 5
                UNION ALL
                SELECT v AS b FROM `/Root/SetValues` WHERE id = 9
                UNION ALL
                SELECT v AS a FROM `/Root/SetValues` WHERE id = 6
            ) ORDER BY a, b, c;

-- SetOperations-13
PRAGMA YqlSelect = 'force';
SELECT `a.b` AS x FROM (
                SELECT v AS `a.b` FROM `/Root/SetValues` WHERE id = 5
                UNION ALL
                SELECT v AS `a.b` FROM `/Root/SetValues` WHERE id = 9
            ) ORDER BY x;

-- SetOperations-14
PRAGMA YqlSelect = 'force';
SELECT * FROM (SELECT CAST(v AS Int64) AS x FROM `/Root/SetValues` WHERE id <= 5 UNION SELECT v AS x FROM `/Root/SetValues` WHERE id > 5) ORDER BY x;

-- SetOperations-15
PRAGMA YqlSelect = 'force';
SELECT * FROM (SELECT v AS x FROM `/Root/SetValues` WHERE id <= 5 INTERSECT SELECT CAST(v AS Int64) AS x FROM `/Root/SetValues` WHERE id > 5) ORDER BY x;

-- SetOperations-16
PRAGMA YqlSelect = 'force';
SELECT * FROM (SELECT CAST(v AS Int64) AS x FROM `/Root/SetValues` WHERE id <= 5 EXCEPT SELECT v AS x FROM `/Root/SetValues` WHERE id > 5) ORDER BY x;

-- SetOperations-17
PRAGMA YqlSelect = 'force';
SELECT q.`left.x` AS a, q.`right.x` AS b, q.x AS c FROM (
                SELECT v AS `left.x`, v + 10 AS `right.x`, v + 20 AS x
                FROM `/Root/SetValues` WHERE id = 5
            ) AS q;

-- SetOperations-18
PRAGMA YqlSelect = 'force';
SELECT q.v AS x FROM (
                SELECT t.v FROM `/Root/SetValues` AS t WHERE t.id = 5
            ) AS q;

-- SetOperations-19
PRAGMA YqlSelect = 'force';
SELECT z.`left.x` AS x FROM (
                SELECT q.`left.x` FROM (
                    SELECT v AS `left.x` FROM `/Root/SetValues` WHERE id = 5
                ) AS q
            ) AS z;
