# Every oscillator has density ≤ 0.501394146 (2026-12-29)

All 94 592 windows (x, F(x)), so every oscillator of every period. Before: 0.501534157 (`../strip-marked-all-r30-exact`). Exact, in integers, by two programs; **not in Lean**.

- Table: round 33 of the growth loop (`search/marked_loop.py`, ROADMAP P.6; from round 30 by three steps of 40 %, each after a merge at price 0.25): 600 430 states, 147 454 256 vertices, 3 681 452 505 rows. `loop.log`: the
  rounds 30 to 33; the programme's value over this table is 0.0025930 / 0.0025678 (KKT 2.5·10⁻⁵).
- Point (`solve.log`): η held at 0.002775, 7 % above the value, and only a point that satisfies every row asked for: 7 216 iterations, 29 minutes on a V100 with 16 GB; then the largest violation on all rows is 7.2·10⁻⁹.
- `integers.log`: η = 187119/2²⁶, every row in integers (`search/marked_work_exact.py positive`). The bound printed there, 0.501394145, is rounded to the nearest digit; rounded up it is 0.501394146.
- `check.log`: `search/marked_check.py`, which makes its own graph from the table and the windows (316 482 831 vertices, 8 673 465 695 steps; 294 867 018 and 7 360 451 414 after pruning, 42 sweeps, 69 minutes with 5
  cores beside other work): **HOLDS**, density ≤ 1/2 + 187119/134217728 = 0.50139414519…, rounded up. This is the version that keeps the target and one bit a step (commit 4d943e8); on round 20's certificate it agrees with the recorded check that kept everything.
- Not in git: `x.exact.npz` (certificate, 657 MB) and `g.table.npz` (table, 166 MB), in `runs/marked-bound-r33` on turbo; checksums in `SHA256SUMS`.

Again: `search/marked_check.py x.exact.npz g.table.npz all WORK` with `LOG2CAP=29 STORE=1`.
