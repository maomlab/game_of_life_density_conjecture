# Every oscillator has density ≤ 0.502217874 (2026-12-28)

All 94 592 windows (x, F(x)), so every oscillator of every period. **The best bound so far for all periods** (before: 0.502770960, `../strip-all-periods-Osc5`). Exact, in integers, by two
programs; **not in Lean**.

- Table: round 20 of the growth loop with merging (`search/marked_loop.py`, ROADMAP P.6): 202 130 states, 24 311 311 vertices, 607 876 921 rows. `loop.log`: the rounds; the programme's value over this
  table lies between 0.00423 (dual) and 0.00426 (primal, not quite feasible).
- Point (`solve.log`): η held at 0.0043, a little above the value, and only a point that satisfies every row asked for (`FIX_ETA` of `search/marked_lp.py`): 8 000 iterations, 7 minutes on a V100.
  Its value on all rows is 0.0044323. Minimizing η instead leaves rows violated, and the value on all rows was about 0.001 above the programme's in earlier rounds.
- `check.log`: η = 297678/2²⁶, every row in integers (`search/marked_work_exact.py positive`); then **HOLDS** in `search/marked_check.py`, which makes its own graph from the table and the windows
  (48 603 491 vertices, 1 214 511 287 steps, 24 sweeps, 43 minutes with 4 threads): density ≤ 1/2 + 297678/134217728.
- Not in git: `x.exact.npz` (certificate) and `g.table.npz` (table), on scratch in `gl-marks/small/A20`; checksums in `SHA256SUMS`.

Again: `search/marked_check.py x.exact.npz g.table.npz all WORK` with `LOG2CAP=30` (13 GB).
