# Every oscillator has density ≤ 0.501534157 (2026-12-29)

All 94 592 windows (x, F(x)), so every oscillator of every period. Before: 0.501791686 (`../strip-marked-all-r25-exact`). Exact, in integers, by two programs; **not in Lean**.

- Table: round 30 of the growth loop (`search/marked_loop.py`, ROADMAP P.6; from round 25 by five steps of 40 %, each after a merge at price 0.25): 471 660 states, 102 656 096 vertices, 2 547 648 653 rows. `loop.log`: the
  rounds 25 to 30; the programme's value over this table is 0.0028487 / 0.0028545 (KKT 9.5·10⁻⁶).
- Point (`solve.log`): η held at 0.003055, 7 % above the value, and only a point that satisfies every row asked for (`FIX_ETA` of `search/marked_rowgen.py`): 5 752 iterations, 22 minutes on a V100 with 16 GB; then the
  largest violation on all rows is 5.2·10⁻⁹. A first attempt at 0.002969 (4 %) did not settle in 17 000 iterations.
- `integers.log`: η = 205911/2²⁶, every row in integers (`search/marked_work_exact.py positive`).
- `check.log`: `search/marked_check.py`, which makes its own graph from the table and the windows (222 321 278 vertices, 6 010 596 509 steps; 205 276 917 and 5 093 194 512 after pruning, 43 sweeps, 43 minutes with 5
  cores beside other work, 60 GB): **HOLDS**, density ≤ 1/2 + 205911/134217728 = 0.50153415650…, rounded up.
- Not in git: `x.exact.npz` (certificate, 591 MB) and `g.table.npz` (table, 131 MB), in `runs/marked-bound-r30` on turbo; checksums in `SHA256SUMS`.

Again: `search/marked_check.py x.exact.npz g.table.npz all WORK` with `LOG2CAP=29 STORE=1` (about 60 GB).
