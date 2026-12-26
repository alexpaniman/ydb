CREATE TABLE `/Root/GroupedDistinct` (
                Id Int64 NOT NULL,
                K Int64,
                PRIMARY KEY (Id)
            ) WITH (Store = Column);

-- GroupedDistinct-01
PRAGMA YqlSelect = 'force';
SELECT DISTINCT t.K + 1 AS shifted
FROM `/Root/GroupedDistinct` AS t GROUP BY t.K;

-- GroupedDistinct-02
PRAGMA YqlSelect = 'force';
SELECT DISTINCT t.K AS k
FROM `/Root/GroupedDistinct` AS t GROUP BY t.K, t.Id;

-- GroupedDistinct-03
PRAGMA YqlSelect = 'force';
SELECT DISTINCT COUNT(*) AS n
FROM `/Root/GroupedDistinct` AS t GROUP BY t.K;

-- GroupedDistinct-04
PRAGMA YqlSelect = 'force';
SELECT DISTINCT t.K AS z, t.K AS a
FROM `/Root/GroupedDistinct` AS t GROUP BY t.K;

-- GroupedDistinct-05
PRAGMA YqlSelect = 'force';
SELECT DISTINCT t.K * t.K AS squared
FROM `/Root/GroupedDistinct` AS t GROUP BY t.K;

-- GroupedDistinct-06
PRAGMA YqlSelect = 'force';
SELECT t.K + 1 AS shifted
FROM `/Root/GroupedDistinct` AS t GROUP BY t.K;

-- GroupedDistinct-07
PRAGMA YqlSelect = 'force';
SELECT DISTINCT t.K + 1 AS shifted
FROM `/Root/GroupedDistinct` AS t;

-- GroupedDistinct-08
PRAGMA YqlSelect = 'force';
PRAGMA YqlSelectAllowUnnamedGroupByExpr;
SELECT DISTINCT t.K + 1 AS shifted
FROM `/Root/GroupedDistinct` AS t GROUP BY t.K + 1;

-- GroupedDistinct-09
PRAGMA YqlSelect = 'force';
SELECT CAST(COUNT(*) AS Int64) + t.K AS mixed
FROM `/Root/GroupedDistinct` AS t GROUP BY t.K;

-- GroupedDistinct-10
PRAGMA YqlSelect = 'force';
SELECT DISTINCT CAST(COUNT(*) AS Int64) + t.K AS mixed
FROM `/Root/GroupedDistinct` AS t GROUP BY t.K;

-- GroupedDistinct-11
PRAGMA YqlSelect = 'force';
SELECT DISTINCT t.K * t.K AS z, t.K + 1 AS a
FROM `/Root/GroupedDistinct` AS t GROUP BY t.K;

-- GroupedDistinct-12
PRAGMA YqlSelect = 'force';
SELECT DISTINCT t.K AS k
FROM `/Root/GroupedDistinct` AS t GROUP BY t.K WINDOW unused AS ();

-- GroupedDistinct-13
PRAGMA YqlSelect = 'force';
SELECT DISTINCT t.K * t.K AS sq
FROM `/Root/GroupedDistinct` AS t WHERE t.K IS NOT NULL
GROUP BY t.K ORDER BY 1 DESC;

-- GroupedDistinct-14
PRAGMA YqlSelect = 'force';
SELECT DISTINCT t.K * t.K AS K
FROM `/Root/GroupedDistinct` AS t WHERE t.K IS NOT NULL
GROUP BY t.K ORDER BY K DESC;

-- GroupedDistinct-15
PRAGMA YqlSelect = 'force';
SELECT DISTINCT t.K * t.K AS sq
FROM `/Root/GroupedDistinct` AS t WHERE t.K IS NOT NULL
GROUP BY t.K ORDER BY sq LIMIT 1;

-- GroupedDistinct-16
PRAGMA YqlSelect = 'force';
PRAGMA YqlSelectAllowUnnamedGroupByExpr;
SELECT DISTINCT t.K * t.K + 1 AS value
FROM `/Root/GroupedDistinct` AS t GROUP BY t.K * t.K;

-- GroupedDistinct-17
PRAGMA YqlSelect = 'force';
SELECT CAST((SELECT COUNT(*) FROM `/Root/GroupedDistinct` AS i) AS Int64) + t.K AS mixed
FROM `/Root/GroupedDistinct` AS t GROUP BY t.K;

-- GroupedDistinct-18
PRAGMA YqlSelect = 'force';
SELECT DISTINCT CAST((SELECT COUNT(*) FROM `/Root/GroupedDistinct` AS i) AS Int64) + t.K AS mixed
FROM `/Root/GroupedDistinct` AS t GROUP BY t.K;

-- GroupedDistinct-19
PRAGMA YqlSelect = 'force';
PRAGMA YqlSelectAllowUnnamedGroupByExpr;
SELECT DISTINCT CAST(COUNT(*) AS Int64) + t.K +
(SELECT MAX(s.mixed) FROM (
SELECT CAST(COUNT(*) AS Int64) + i.K * i.K AS mixed
FROM `/Root/GroupedDistinct` AS i GROUP BY i.K * i.K
) AS s) AS mixed
FROM `/Root/GroupedDistinct` AS t GROUP BY t.K;

-- GroupedDistinct-20
PRAGMA YqlSelect = 'force';
SELECT DISTINCT CAST(1 AS Uint64) AS n
FROM `/Root/GroupedDistinct` AS t GROUP BY t.K;

-- GroupedDistinct-21
PRAGMA YqlSelect = 'force';
SELECT DISTINCT t.K * t.K AS sq FROM `/Root/GroupedDistinct` AS t WHERE t.K IS NOT NULL GROUP BY t.K ORDER BY sq DESC;

-- GroupedDistinct-22
PRAGMA YqlSelect = 'force';
SELECT DISTINCT t.K * t.K AS sq FROM `/Root/GroupedDistinct` AS t WHERE t.K IS NOT NULL GROUP BY t.K ORDER BY t.K * t.K DESC;

-- GroupedDistinct-23
PRAGMA YqlSelect = 'force';
SELECT DISTINCT t.K * t.K AS sq FROM `/Root/GroupedDistinct` AS t WHERE t.K IS NOT NULL GROUP BY t.K ORDER BY sq + 1 DESC;
