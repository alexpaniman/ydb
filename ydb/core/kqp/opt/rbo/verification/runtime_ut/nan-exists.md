# [Optimizer] New RBO matches NaNs when rewriting EXISTS and NOT EXISTS

[main `32979253d20`](https://github.com/ydb-platform/ydb/commit/32979253d20e71dc8aea20f4d147e6de7a6191d5)
with `EnableNewRBO` off and on, fallback disabled, one fresh database per query.

```sql
CREATE TABLE L (id Int32 NOT NULL, x Double, PRIMARY KEY (id))
    PARTITION BY HASH(id) WITH (STORE=COLUMN, PARTITION_COUNT=2);
CREATE TABLE R (id Int32 NOT NULL, y Float, PRIMARY KEY (id))
    PARTITION BY HASH(id) WITH (STORE=COLUMN, PARTITION_COUNT=2);
```

```sql
UPSERT INTO L (id, x) VALUES (1, CAST('nan' AS Double));
UPSERT INTO R (id, y) VALUES (2, CAST('nan' AS Float));
```

```sql
PRAGMA YqlSelect='force';

SELECT x.id FROM L AS x WHERE EXISTS (SELECT 1 FROM R AS y WHERE x.x = y.y);
SELECT x.id FROM L AS x WHERE NOT EXISTS (SELECT 1 FROM R AS y WHERE x.x = y.y);
```

| Query | Legacy | New RBO | Expected |
|---|---|---|---|
| `EXISTS` | Empty | `1` | Empty |
| `NOT EXISTS` | `1` | Empty | `1` |

## Controls

```sql
PRAGMA YqlSelect='force';

SELECT x.x = y.y AS eq FROM L AS x CROSS JOIN R AS y;
SELECT x.id FROM L AS x WHERE EXISTS (SELECT 1 FROM R AS y WHERE x.x IS NOT DISTINCT FROM y.y);
SELECT x.id FROM L AS x INNER JOIN R AS y ON x.x = y.y;
```

| Query | Legacy | New RBO | Expected from scalar comparison |
|---|---|---|---|
| Scalar `=` | `false` | `false` | `false` |
| `EXISTS` with mixed-type `IS NOT DISTINCT FROM` | Empty | Empty | Empty |
| Direct `INNER JOIN` | `1` | `1` | Empty |

The logical rewrite replaces `=` in the correlated filter with a key on
`LeftSemi` or `LeftOnly`. The key matches NaN peers. The direct join
already has a key in the initial logical plan.
