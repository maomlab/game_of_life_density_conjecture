# 78 282 windows: value exactly 0 with 4.9·10⁹ rows (2027-01-01)

Every oscillator, of any period, whose windows (x, F(x)) on 3 × 3 blocks lie in this set (`sector.npy`, 78 282 of 94 592 windows; fourth rung of the ladder, ROADMAP G.11) has **density ≤ 1/2**.
Checked in integers by two programs, **not in Lean**. The largest set so far with an exact certificate at 0; before, 70 074 windows (`../strip-marked-70074-exact`).

- Table: round 10 of unit `302` (20 h of rounds on a V100), with the ties on four columns (`TIME_WIDTH=-5`): 1 264 181 states, 283 151 472 vertices, 4 917 157 828 rows, not shrunk. It stood at its row limit; smaller ones may close too.
- `exact.log`: a part of the rows with little slack (48 081 366, later 48 228 999); which of them every solution holds with equality (539 227, by Newton steps on the active rows, ROADMAP P.11: 36 s on a V100); these solved exactly over D = 2²⁶, no number moved by more than 1.3·10⁻⁵; then every one of the
  4 917 157 828 rows in integers (3 sweeps, 59 s). The first part was solved over 3·2²⁶ and left rows violated by 0.0047 among the others; the second one holds for all.
- `check.log`: `search/marked_check.py`, which makes its own graph from the table and the windows (308 727 431 vertices and 6 156 471 945 steps, folded by the flip; 283 151 472 and 4 917 157 828 after pruning, the same numbers; one sweep from the exact stage's potentials, none raised, then every step once more; 2 617 s): **HOLDS**, density ≤ 1/2 + 0.
- Not in git: `x.exact.npz` (certificate, 960 MB) and `g.table.npz` (table, 350 MB), in `runs/marked-exact-78282` on turbo; checksums in `SHA256SUMS`.

Again: `TIME_WIDTH=-5 search/marked_check.py x.exact.npz g.table.npz sector.npy WORK` with `LOG2CAP=29 STORE=1 FOLD=1` (about 50 GB, 45 minutes on five cores with `H0=` from the exact stage's potentials).
