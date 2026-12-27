# Every oscillator: density ≤ 1/2 + 4701147/2³⁰ ≈ 0.504378284 (2026-12-26)

Strip certificate on pairs (x, F(x)) with a coupling in time on 3 × 4 blocks: Θ(block of x) − Θ(block of F(x)) sums to 0 over the generations of an oscillator of any period, for blocks of any width.
The states of the table know the last three letters, so every edge knows its block. Soundness in Lean: `StripRegular.TabCert2W.density_timedW` (`GolDensity/StripTimedWide.lean`). Best bound for all periods before: 0.505913298 (`../strip-all-periods-r5-bound/`), in Lean 0.5089.

- Table: round 9 of `TIME_WIDTH=4 hpc/tools/timeloop2.sh allT`, 37 839 states, no forbidden words (total automaton); 94 592 windows.
- `exact.log`: η ≤ 4701147/2²⁹ = 0.008756569, all 69 828 791 edge orbits in integers (`search/strip_implicit_cert.py`).
- `check.log`: **certified by the independent checker** (`search/strip_bf_implicit.py`), which builds its own graph, window list and block codes: 4 682 907 vertices, 141 897 352 steps, 42 sweeps, 457 s.
- Not in Lean yet: the exporter does not write the wider coupling.

`large/` (certificate, table, LP point) is on turbo only; checksums in `SHA256SUMS`. Rerun: `hpc/tools/timebound.sh 9 allT`.
