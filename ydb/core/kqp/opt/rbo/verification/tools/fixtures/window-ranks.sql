-- Window-66
PRAGMA YqlSelect = "force";

            SELECT a, b, Rank() OVER w AS rank, DenseRank() OVER w AS dense_rank
            FROM `/Root/t1`
            WINDOW w AS (PARTITION BY b ORDER BY b DESC)
            ORDER BY a;

-- Window-67
PRAGMA YqlSelect = "force";

            SELECT a, b, c, Rank() OVER w AS rank, DenseRank() OVER w AS dense_rank
            FROM `/Root/t1`
            WINDOW w AS (PARTITION BY b ORDER BY b DESC, c DESC)
            ORDER BY a;

-- Window-69
PRAGMA YqlSelect = "force";

            SELECT a, Rank() OVER () AS rank, DenseRank() OVER () AS dense_rank
            FROM `/Root/t1`
            ORDER BY a;

-- Window-70
PRAGMA YqlSelect = "force";

            SELECT a, b, Rank() OVER w AS rank, DenseRank() OVER w AS dense_rank
            FROM `/Root/t1`
            WINDOW w AS (PARTITION BY b)
            ORDER BY a;
