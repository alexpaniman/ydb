# [Optimizer] New RBO loses matches at the integer precision limit of Float and Double

[main `32979253d20`](https://github.com/ydb-platform/ydb/commit/32979253d20e71dc8aea20f4d147e6de7a6191d5)
with `EnableNewRBO` off and on, fallback disabled, one fresh database per query.

```sql
CREATE TABLE L (id Int32 NOT NULL, i Int32, l Int64, PRIMARY KEY (id))
    PARTITION BY HASH(id) WITH (STORE=COLUMN, PARTITION_COUNT=2);
CREATE TABLE R (id Int32 NOT NULL, f Float, d Double, PRIMARY KEY (id))
    PARTITION BY HASH(id) WITH (STORE=COLUMN, PARTITION_COUNT=2);
```

```sql
UPSERT INTO L (id, i, l) VALUES (1, 16777217, 9007199254740993l);
UPSERT INTO R (id, f, d) VALUES (2, CAST('16777216' AS Float), CAST('9007199254740992' AS Double));
```

```sql
PRAGMA YqlSelect='force';

SELECT x.id FROM L AS x WHERE EXISTS (SELECT 1 FROM R AS y WHERE x.i = y.f);
SELECT x.id FROM L AS x WHERE NOT EXISTS (SELECT 1 FROM R AS y WHERE x.i = y.f);
SELECT x.id, y.id AS other FROM L AS x LEFT JOIN R AS y ON x.i = y.f;
SELECT x.id FROM L AS x INNER JOIN R AS y ON x.i = y.f;
SELECT x.i = y.f AS eq FROM L AS x CROSS JOIN R AS y;
```

The same results occur with `x.l = y.d` in all five queries.

| Query | Legacy | New RBO | Expected from scalar equality |
|---|---|---|---|
| `EXISTS` | `1` | Empty | `1` |
| `NOT EXISTS` | Empty | `1` | Empty |
| `LEFT JOIN` | `(1, NULL)` | `(1, NULL)` | `(1, 2)` |
| `INNER JOIN` | Empty | `1` | `1` |
| Scalar `=` | `true` | `true` | `true` |

Scalar equality rounds the integer to the floating slot. In the new
RBO semi, anti and left joins, converting the right key to the retained
integer slot makes the keys differ by one.
