# 53 660 windows again, now with a table that the loop found itself: value 0 with 19.6 M rows (2026-12-28)

Every oscillator, of any period, whose windows (x, F(x)) on 3 × 3 blocks lie in the set `nd90` (53 660 of 94 592) has density ≤ 1/2. **This is known already, and in Lean** (`../lean-marked-nd90`).
New is where the table comes from: not the closed period-2 table with three letters at defects (30.9 M rows), but the growth loop with merging (`search/marked_loop.py`, `MERGE=0.25`, ROADMAP P.6),
started from the table of round 2 of the period-2 loop, whose value is 0.0130. So the loop does reach 0, not only small values.

- `loop.log`: from 10.4 M rows (0.0050 / 0.0052) to 19.6 M (0) in ten rounds; then value 0 ± 1·10⁻⁶.
- `check.log`: integers over D = 3·2²⁶ (the tight equations have no solution over a power of 2: `tight_solve` with an odd factor), every one of 19 629 768 rows; then **HOLDS** in
  `search/marked_check.py` on its own graph (4 220 803 vertices, 39 161 166 steps, 72 sweeps). Two programs in integers, not Lean.
- Not in git: certificate and table, on scratch in `gl-marks/small/gt/long`; checksums in `SHA256SUMS`.
