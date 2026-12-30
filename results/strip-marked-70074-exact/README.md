# 70 074 windows: value exactly 0 with 417 M rows (2026-12-30)

Every oscillator, of any period, whose windows (x, F(x)) on 3 × 3 blocks lie in this set (`sector.npy`, 70 074 of 94 592 windows; third rung of the ladder, ROADMAP G.11) has **density ≤ 1/2**.
Checked in integers by two programs, **not in Lean** (ROADMAP L.5). The largest set so far with an exact certificate at 0; before, 61 871 windows (`../strip-marked-61871-exact`).

- Table: the ladder's closed table with the ties on four columns (`TIME_WIDTH=-5`), 319 658 states, 29 473 105 vertices, 417 262 130 rows, not shrunk.
- `exact.log`: rows with slack below 0.05 (20 588 782 after trimming); a point where each of them is tight or has slack (two rounds, 73 344 steps, 41 minutes on a V100); 57 319 tight rows solved exactly over D = 2²⁶, no number moved by more than
  1.1·10⁻⁵; then every one of the 417 262 130 rows in integers.
- `check.log`: `search/marked_check.py`, which makes its own graph from the table and the windows (58 930 378 vertices, 833 922 220 steps, 70 sweeps, 617 s): **HOLDS**, density ≤ 1/2 + 0.
- Not in git: `x.exact.npz` (certificate, 449 MB) and `g.table.npz` (table, 89 MB), in `runs/marked-exact-70074` on turbo; checksums in `SHA256SUMS`.

Again: `TIME_WIDTH=-5 search/marked_check.py x.exact.npz g.table.npz sector.npy WORK` with `LOG2CAP=29 STORE=1`.
