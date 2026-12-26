CREATE TABLE `/Root/GroupingKeys` (
                id Int64 NOT NULL, a String, b String, PRIMARY KEY (id)
            );
CREATE TABLE `/Root/ScopeOuter` (
                id Int64 NOT NULL, g Int64 NOT NULL, v Int64, PRIMARY KEY (id)
            );
            CREATE TABLE `/Root/ScopeInner` (
                id Int64 NOT NULL, g Int64 NOT NULL, v Int64, PRIMARY KEY (id)
            );

-- Grouping-01
PRAGMA YqlSelect = 'force';
                SELECT a, b, GROUPING(a, b) AS mask, GROUPING(b, a) AS reverse_mask,
                       GROUPING(a) + GROUPING(b) AS depth, COUNT(*) AS n
                FROM `/Root/GroupingKeys` AS g GROUP BY ROLLUP(a, b) ORDER BY GROUPING(g.a, g.b), a, b;

-- Grouping-02
PRAGMA YqlSelect = 'force';
                SELECT a, b, GROUPING(a, b) AS mask, GROUPING(b, a) AS reverse_mask,
                       GROUPING(a) + GROUPING(b) AS depth, COUNT(*) AS n
                FROM `/Root/GroupingKeys` AS g GROUP BY a, b ORDER BY a, b;

-- Grouping-03
PRAGMA YqlSelect = 'force';
                SELECT a, b, GROUPING(a, b) AS mask, GROUPING(b, a) AS reverse_mask,
                       GROUPING(a) + GROUPING(b) AS depth, COUNT(*) AS n
                FROM `/Root/GroupingKeys` AS g GROUP BY ROLLUP(a, b) HAVING GROUPING(a, b) = 1ul ORDER BY a, b;

-- Scope-01
PRAGMA YqlSelect = 'force';
                SELECT id FROM `/Root/ScopeOuter`
                WHERE g IN (
                    SELECT o.g AS g FROM `/Root/ScopeOuter` AS o
                    GROUP BY o.g
                    HAVING SUM(o.v) > ( SELECT MAX(s) FROM (
                SELECT SUM(i.v) AS s FROM `/Root/ScopeInner` AS i GROUP BY i.g
            ) )
                )
                ORDER BY id;

-- Scope-02
PRAGMA YqlSelect = 'force';
                SELECT id FROM `/Root/ScopeOuter`
                WHERE g IN (
                    SELECT o.g AS g FROM `/Root/ScopeOuter` AS o
                    GROUP BY o.g
                    HAVING SUM(o.v) > ( SELECT SUM(i.v) FROM `/Root/ScopeInner` AS i WHERE i.g = o.g )
                )
                ORDER BY id;

-- Scope-03
PRAGMA YqlSelect = 'force';
            $filtered = SELECT g, SUM(v) AS s FROM `/Root/ScopeOuter`
                GROUP BY g HAVING SUM(v) > (SELECT MAX(v) FROM `/Root/ScopeInner`);
            SELECT a.g AS a, b.g AS b FROM $filtered AS a CROSS JOIN $filtered AS b
            ORDER BY a, b;

-- Scope-04
PRAGMA YqlSelect = 'force';
            $null_negative = ($value) -> {
                RETURN CASE WHEN $value < 0 THEN NULL ELSE $value END;
            };
            SELECT g, $null_negative(SUM(v)) AS total FROM `/Root/ScopeOuter`
            GROUP BY g ORDER BY g;
