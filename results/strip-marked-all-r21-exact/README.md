# All windows with a third generation: density ≤ 0.505653694 (2026-12-28)

The first certificate of the marked programme (`docs/marked_strips.md`) that covers all 94 592 windows (x, F(x)), so every oscillator. **The bound is weaker than the known 0.502770960**
(`../strip-all-periods-Osc5`); what it shows is that the path from the solver over integers to the independent checker works at this size.

- Sea: the period-2 table of round 21 of the loop `gl-all-letters` (157 727 states, its own period-2 value 0.0029). 19 942 406 vertices, 499 697 837 rows, whole on a 16 GB card.
- `solve.log`: 30 000 iterations, 0.0063 (primal) / 0.0074 (dual), KKT 1.1·10⁻³, not converged. The point's value on all rows is 0.0113.
- `check.log`: every row in integers, η = 758826/2²⁶; then **HOLDS** in `search/marked_check.py` on its own graph (39 868 159 vertices, 998 293 704 steps). Checked in integers by two programs, not in Lean.
- Not in git: `x.exact.npz` (certificate) and `g0.table.npz` (table), on scratch in `gl-marks/small/r21`; checksums in `SHA256SUMS`.

Again: `search/marked_unit.py`'s `graph()` on that table, `search/marked_lp.py`, `search/marked_work_exact.py value` and `positive`, `search/marked_check.py x.exact.npz g.table.npz all WORK`.
