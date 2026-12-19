# A prediction registered before it was computed

Registered 2026-12-18, before any run of `ccc_small_v.cpp` beyond E = 10.

**Claim under test.** For E <= 10 the closed classes without a frozen state are
the doubling clocks, plus one exception: nine states on four vertices at
E = 4. The claim "only clocks, plus the one at E = 4" has never been tested on
four vertices beyond E = 10.

**Prediction.** Among universes with at most four vertices, for every E from
11 to 16, the closed classes without a frozen state are exactly the doubling
clocks, one for each way of writing E = k (2^n + 1):

| E | clocks predicted | other closed classes predicted | immortal universes predicted |
|---|---|---|---|
| 11 | 0 | 0 | none |
| 12 | 2 (4 x 3, 6 x 2) | 0 | some |
| 13 | 0 | 0 | none |
| 14 | 1 (7 x 2) | 0 | some |
| 15 | 2 (5 x 3, 3 x 5) | 0 | some |
| 16 | 1 (8 x 2) | 0 | some |

**What would refute it.** `ccc_small_v.cpp` built with `-DV=4` reporting, for
any of these E, `other_closed_classes > 0`, a number of clocks different from
the table, or `immortal > 0` at E = 11 or E = 13. A refutation would mean a
second kind of eternally recurring universe exists on four vertices.

**What it cannot show.** Nothing about five or more vertices beyond E = 10.
