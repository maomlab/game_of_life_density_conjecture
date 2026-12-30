# 61 871 windows: value exactly 0 with 70.9 M rows (2026-12-30)

Every oscillator, of any period, whose windows (x, F(x)) on 3 × 3 blocks lie in this set (`sector.npy`, 61 871 of 94 592 windows; probe set 1 of the ladder, ROADMAP G.11) has **density ≤ 1/2**.
Checked in integers by two programs, **not in Lean**: Lean's finite tests of a certificate do not know the ties on four columns yet (their soundness is proved, `GolDensity/StripTies.lean`).
The largest set so far with an exact certificate at 0; before, 53 660 windows (`../strip-marked-nd90-exact`, in Lean in `../lean-marked-nd90`). On 2026-12-28 this set had reached 0 in floating point only, with 160 M rows and no ties.

- Table: the ladder's closed table with the ties on four columns (`TIME_WIDTH=-5`), 103 M rows, shrunk to 70 877 546 rows and 5 475 997 vertices (`search/marked_shrink.py`, ROADMAP G.12).
- `exact.log`: rows with slack below 0.05 (3 288 917 after trimming); a point where each of them is tight or has slack; the tight ones solved exactly over D = 2²⁶; then every one of the 70 877 546 rows in integers
  (`search/marked_work_exact.py part`, `search/marked_exact.py`, `search/marked_work_exact.py whole`). About 7 minutes on a V100.
- `check.log`: `search/marked_check.py`, which makes its own graph from the table and the windows (10 944 337 vertices, 141 479 629 steps, 52 sweeps, 107 s): **HOLDS**, density ≤ 1/2 + 0.
- Not in git: `x.exact.npz` (certificate) and `g.table.npz` (table), in `runs/marked-exact-61871` on turbo; checksums in `SHA256SUMS`.

Again: `TIME_WIDTH=-5 search/marked_check.py x.exact.npz g.table.npz sector.npy WORK` with `LOG2CAP=27 STORE=1`.
