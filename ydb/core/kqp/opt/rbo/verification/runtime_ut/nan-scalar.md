# [Optimizer] Decimal NaN changes correlated scalar subquery results and can trigger a false cardinality error

[main `32979253d20`](https://github.com/ydb-platform/ydb/commit/32979253d20e71dc8aea20f4d147e6de7a6191d5)
with `EnableNewRBO` off and on, fallback disabled. Each query ran separately.
The results are identical for nullable `x` and required `y`.

```sql
CREATE TABLE L (
    id Int32 NOT NULL, v Int32, x Decimal(12,2), y Decimal(12,2) NOT NULL, PRIMARY KEY (id)
) WITH (STORE=COLUMN);
CREATE TABLE R (
    id Int32 NOT NULL, v Int32, x Decimal(12,2), y Decimal(12,2) NOT NULL, PRIMARY KEY (id)
) WITH (STORE=COLUMN);

UPSERT INTO L (id,v,x,y) VALUES (1, 5, Decimal('nan',12,2), Decimal('nan',12,2));
UPSERT INTO R (id,v,x,y) VALUES (1, 5, Decimal('nan',12,2), Decimal('nan',12,2));
```

## Comparing the scalar result

```sql
PRAGMA YqlSelect='force';

SELECT a.id FROM L AS a
WHERE a.x = (SELECT b.x FROM R AS b WHERE a.id=b.id);

SELECT a.x=b.x AS answer FROM L AS a CROSS JOIN R AS b;
```

| Query | Legacy | New RBO | Expected |
|---|---|---|---|
| Scalar subquery | Empty | `1` | Empty |
| Direct `=` | `false` | `false` | `false` |

## Comparing NaNs inside the subquery

```sql
PRAGMA YqlSelect='force';

SELECT a.id FROM L AS a
WHERE (SELECT b.v FROM R AS b WHERE a.x = b.x) IS NULL;

SELECT a.id FROM L AS a
WHERE a.id <> (SELECT b.v FROM R AS b WHERE a.x = b.x);

SELECT a.id FROM L AS a
WHERE (SELECT b.v FROM R AS b WHERE a.x IS NOT DISTINCT FROM b.x) IS NULL;
```

| Query | Legacy | New RBO | Expected |
|---|---|---|---|
| `IS NULL` | Empty | Empty | `1` |
| `<>` | `1` | `1` | Empty |
| `IS NOT DISTINCT FROM` | Empty | Empty | Empty |

## Add a second right row and repeat the two queries with `a.x = b.x`

```sql
UPSERT INTO R (id,v,x,y) VALUES (2, 5, Decimal('nan',12,2), Decimal('nan',12,2));
```

| Query | Legacy | New RBO | Expected |
|---|---|---|---|
| `IS NULL` | Cardinality error | Cardinality error | `1` |
| `<>` | Cardinality error | Cardinality error | Empty |
