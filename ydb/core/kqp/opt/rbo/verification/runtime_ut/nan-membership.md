# [Optimizer] New RBO drops rows for NaN NOT IN (1) and matches NaN in correlated IN

[main `32979253d20`](https://github.com/ydb-platform/ydb/commit/32979253d20e71dc8aea20f4d147e6de7a6191d5)
with `EnableNewRBO` off and on, fallback disabled. Each query ran separately.
The results are identical for `p`, `f` and `d`.

```sql
CREATE TABLE L (
    id Int32 NOT NULL, p Decimal(10,0), f Float, d Double, PRIMARY KEY (id)
) WITH (STORE=COLUMN);
CREATE TABLE R (
    id Int32 NOT NULL, p Decimal(10,0), f Float, d Double, PRIMARY KEY (id)
) WITH (STORE=COLUMN);

UPSERT INTO L (id, p, f, d) VALUES
    (1, CAST('nan' AS Decimal(10,0)), CAST('nan' AS Float), CAST('nan' AS Double));
```

## NaN and a finite value

```sql
UPSERT INTO R (id, p, f, d) VALUES
    (1, CAST('1' AS Decimal(10,0)), CAST('1' AS Float), CAST('1' AS Double));

PRAGMA YqlSelect='force';

SELECT id AS result FROM L WHERE p NOT IN (SELECT p FROM R);
SELECT p IN (SELECT p FROM R) AS result FROM L;
SELECT x.p = y.p AS result FROM L AS x CROSS JOIN R AS y;
```

| Query | Legacy | New RBO | Expected |
|---|---|---|---|
| `WHERE ... NOT IN` | `1` | Empty | `1` |
| `IN` | `false` | `NULL` | `false` |
| Scalar `=` | `false` | `false` | `false` |

## NaN on both sides

```sql
UPSERT INTO R (id, p, f, d) VALUES
    (1, CAST('nan' AS Decimal(10,0)), CAST('nan' AS Float), CAST('nan' AS Double));

PRAGMA YqlSelect='force';

SELECT x.p IN (SELECT y.p FROM R AS y WHERE x.id=y.id) AS result FROM L AS x;
SELECT NOT (x.p IN (SELECT y.p FROM R AS y WHERE x.id=y.id)) AS result FROM L AS x;
SELECT x.p = y.p AS result FROM L AS x CROSS JOIN R AS y;
SELECT p IN (SELECT p FROM R) AS result FROM L;
```

| Query | Legacy | New RBO | Expected from scalar equality |
|---|---|---|---|
| Correlated `IN` | `false` | `true` | `false` |
| Negated correlated `IN` | `true` | `false` | `true` |
| Scalar `=` | `false` | `false` | `false` |
| Uncorrelated `IN` | `true` | `true` | `false` |
