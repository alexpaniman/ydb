CREATE TABLE `/Root/t1` (
    a Int64 NOT NULL,
    PRIMARY KEY (a)
) WITH (STORE = COLUMN);

-- IntervalOverflow-01
PRAGMA YqlSelect = "force";
SELECT SUM(Interval("P30000D")) AS total FROM `/Root/t1`;

-- IntervalOverflow-02
PRAGMA YqlSelect = "force";
SELECT a, SUM(Interval("P30000D")) OVER () AS total FROM `/Root/t1` ORDER BY a;
