# Every oscillator has density ≤ 0.500601829 (2027-01-01)

All 94 592 windows (x, F(x)), so every oscillator of every period. Before: 0.501056828 (`../strip-marked-all-r35-exact`). Exact, in integers, by two programs; **not in Lean**.

- Table: round 7 of the growth loop with ties on four columns (made on 2026-12-31, the start of unit `296`): 1 897 893 states, 782 784 205 vertices, 19 917 241 768 rows. Its value on the nearly tight rows was 0.00081.
- Point: η held at 0.0011135 (the third of three attempts of 13 000 iterations on a V100), 4 000 iterations more from its state, then the potentials outside the working set settled on all rows: no row violated by more than 8.62·10⁻⁵, 584 rows by more than 10⁻⁵.
- `integers.log`: η = 80776/2²⁶ = 0.0012037, every one of the 19 917 241 768 rows in integers (5 sweeps, 16 minutes on four cores, 52 GB). At 0.0011436 it does not hold: some cycles lie above, and the sweeps do not end.
- `check.log`: `search/marked_check.py` without kept steps (`CLOSED=1`): the 518 954 blocks that the pruning takes out get weights of their own, and then every allowed step has its inequality. 823 233 432 vertices, 23 396 259 488 steps, 9 sweeps, 35 minutes on four cores beside other work, 42 GB: **HOLDS**, density ≤ 1/2 + 80776/134217728 = 0.50060182809…, rounded up.
- Not in git: `x.exact.npz` (certificate, 1.36 GB) and `g.table.npz` (table), in `runs/marked-bound-g7` on turbo; checksums in `SHA256SUMS`.

The table is far from its own value, and the tables of unit `296` have since reached 0.00037 on the nearly tight rows with 4.4·10¹⁰ rows, so a better bound of this kind will follow from there.
