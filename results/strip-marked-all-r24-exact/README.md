# Every oscillator has density ≤ 0.501856693 (2026-12-28)

All 94 592 windows (x, F(x)), so every oscillator of every period. Before: 0.502217874 (`../strip-marked-all-r20-exact`). Exact, in integers, by two programs; **not in Lean**.

- Table: round 24 of the growth loop (`search/marked_loop.py`, ROADMAP P.6): 308 115 states, 52 037 991 vertices, 1 295 634 051 rows. `loop.log`: the rounds since 20; the programme's value over this
  table is 0.0035607 / 0.0035164 (KKT 4.4·10⁻⁵).
- Point (`solve.log`): η held a little above the value, and only a point that satisfies every row asked for (`FIX_ETA` of `search/marked_rowgen.py`). First at 0.0038 (7 % above): 2 176 iterations on the 180 M nearly
  tight rows. From there at 0.0037 (4 % above): 3 584 iterations, 2.5 minutes on a V100 with 16 GB; then the largest violation on all rows is 9.1·10⁻⁹. At 2 % above the value the same solver did not converge (round 22).
- `integers.log`: η = 249201/2²⁶, every row in integers (`search/marked_work_exact.py positive`).
- `check.log`: `search/marked_check.py`, which makes its own graph from the table and the windows (115 635 530 vertices, 3 055 061 082 steps; 104 049 828 and 2 589 659 690 after
  pruning, 38 sweeps, 17 minutes beside other work): **HOLDS**, density ≤ 1/2 + 249201/134217728. The program prints decimals rounded to the nearest; 0.501856693 is rounded up
- Not in git: `x.exact.npz` (certificate, 508 MB) and `g.table.npz` (table, 85 MB), in `runs/marked-bound-r24` on turbo; checksums in `SHA256SUMS`.

Again: `search/marked_check.py x.exact.npz g.table.npz all WORK` with `LOG2CAP=28 STORE=1` (40 GB; 17 minutes with 5 cores beside other work).
