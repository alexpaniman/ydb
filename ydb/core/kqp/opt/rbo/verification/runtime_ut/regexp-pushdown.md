# [Optimizer] OLAP pushdown hides an invalid REGEXP error

Reproduced on [main at 262f96a9c21](https://github.com/ydb-platform/ydb/commit/262f96a9c21aae2137636cad9a8d99e6396f53f2) with both optimizers.

```sql
CREATE TABLE `/Root/t` (
    id Int64 NOT NULL,
    s String,
    PRIMARY KEY (id)
) WITH (STORE = COLUMN);

UPSERT INTO `/Root/t` (id, s) VALUES (1l, 'foo');
```

Run the SELECT twice, changing only `OptEnableOlapPushdownRegexp`.

```sql
PRAGMA Kikimr.OptEnableOlapPushdownRegexp = "true";
SELECT id FROM `/Root/t` WHERE s REGEXP '(';
```

| YQL version | Pushdown | Legacy | New RBO | Expected |
|---|---|---|---|---|
| 2026.03 | on | Empty result | Empty result | Regex compilation error |
| 2026.03 | off | Regex compilation error | Regex compilation error | Regex compilation error |
| 2025.03 | on | Empty result | Empty result | Regex compilation error |
| 2025.03 | off | Regex compilation error | Regex compilation error | Regex compilation error |
| 2025.02 | on or off | Empty result | Empty result | Empty result |

The [language feature](https://github.com/ydb-platform/ydb/blob/262f96a9c21aae2137636cad9a8d99e6396f53f2/yql/essentials/data/language/features.json#L261-L264) enables [invalid-pattern errors](https://github.com/ydb-platform/ydb/blob/262f96a9c21aae2137636cad9a8d99e6396f53f2/yql/essentials/udfs/common/re2/re2_udf.cpp#L56-L63) from 2025.03. With pushdown off, KQP reports `Regexp compilation failed` and `missing ): (`.

Changing the pattern to `'foo'` on 2026.03 returns `id = 1` in all four configurations.
