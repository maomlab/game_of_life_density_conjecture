# Every oscillator has density ≤ 0.501056828 (2026-12-29)

All 94 592 windows (x, F(x)), so every oscillator of every period. Before: 0.501394146 (`../strip-marked-all-r33-exact`). Exact, in integers, by two programs; **not in Lean**. The first bound on all windows
that uses the ties on four columns (`TIME_WIDTH=-5`, ROADMAP P.10) on a table grown with them; they are sound in Lean (`GolDensity/StripTies.lean`), Lean's finite tests of a certificate do not know them yet.

- Table: round 35 of the growth loop (`search/marked_loop.py`, ROADMAP P.6): 719 975 states, 191 478 942 vertices, 4 802 673 737 rows. `loop.log`: the rounds 33 to 35; round 35, the first with the ties, was not
  converged after 8 000 iterations.
- Point (`solve.log`): η held at 0.0020. The solve did not reach a point that satisfies every row there: after 17 000 iterations the largest violation was 1.5·10⁻⁴. But the value of that point on all rows, with h
  settled, is **0.0021104**, and that point was taken. So the table's own value is lower than the bound made from it (about 0.0018).
- `integers.log`: η = 141845/2²⁶ = 0.0021137, every row in integers (`search/marked_work_exact.py positive`, 7 minutes).
- `check.log`: `search/marked_check.py`, which makes its own graph from the table and the windows (408 903 609 vertices, 11 309 191 396 steps; 382 911 263 and 9 602 605 681 after pruning, 28 sweeps, 100 minutes with 4 of 5
  cores beside other work): **HOLDS**, density ≤ 1/2 + 141845/134217728 = 0.50105682760…, rounded up.
- Not in git: `x.exact.npz` (certificate, 757 MB) and `g.table.npz` (table, 199 MB), in `runs/marked-bound-r35` on turbo; checksums in `SHA256SUMS`.

Again: `TIME_WIDTH=-5 search/marked_check.py x.exact.npz g.table.npz all WORK` with `LOG2CAP=30 STORE=1`.
