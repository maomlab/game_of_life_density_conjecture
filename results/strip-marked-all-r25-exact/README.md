# Every oscillator has density ≤ 0.501791686 (2026-12-29)

All 94 592 windows (x, F(x)), so every oscillator of every period. Before: 0.501856693 (`../strip-marked-all-r24-exact`). Exact, in integers, by two programs; **not in Lean**.

- Table: round 25 of the growth loop (`search/marked_loop.py`, ROADMAP P.6; from round 24, merged at price 0.25, by a step of 30 %): 321 868 states, 55 510 776 vertices, 1 366 851 168 rows. `loop.log`: the
  rounds 24 to 26; the programme's value over this table is 0.0034331 / 0.0034237 (KKT 9.3·10⁻⁶).
- Point (`solve.log`): η held at 0.00357, 4 % above the value, and only a point that satisfies every row asked for (`FIX_ETA` of `search/marked_rowgen.py`): 9 000 iterations on the 349 M nearly tight rows, 24 minutes on a
  V100 with 16 GB; then the largest violation on all rows is 5.9·10⁻⁹.
- `integers.log`: η = 240476/2²⁶, every row in integers (`search/marked_work_exact.py positive`).
- `check.log`: `search/marked_check.py`, which makes its own graph from the table and the windows (122 994 467 vertices, 3 225 595 039 steps; 110 994 759 and 2 732 072 751 after pruning, 33 sweeps, 26 minutes with 3
  cores beside other work): **HOLDS**, density ≤ 1/2 + 240476/134217728 = 0.50179168581…, rounded up.
- Not in git: `x.exact.npz` (certificate, 515 MB) and `g.table.npz` (table, 89 MB), in `runs/marked-bound-r25` on turbo; checksums in `SHA256SUMS`.

Again: `search/marked_check.py x.exact.npz g.table.npz all WORK` with `LOG2CAP=28 STORE=1` (about 45 GB).
