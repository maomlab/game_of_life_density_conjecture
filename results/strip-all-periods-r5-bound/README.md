# Every oscillator: density ≤ 1/2 + 12698711/2³¹ ≈ 0.505913298 (2026-12-26)

Strip certificate on pairs (x, F(x)) with a coupling in time: the term ψ(3 × 3 block of x) − ψ(block of F(x)) sums to 0 over the generations of an oscillator of any period
(`search/strip_time_lp.py`, `ALL_PERIODS=1`; soundness in Lean: `StripRegular.TabCert2C.density_timed`, `GolDensity/StripTimed.lean`). Best bound for all periods before: 0.5089 (Lean).

- Table: round 5 of `hpc/tools/timeloop.sh all`, 118 617 states, no forbidden words (total automaton); 94 592 windows.
- `exact.log`: η ≤ 12698711/2³⁰ = 0.011826596, all 169 335 959 edge orbits in integers (`search/strip_implicit_cert.py`).
- `check.log`: **certified by the independent checker** (`search/strip_bf_implicit.py`), which builds its own graph and window list: 11 776 097 vertices, 346 190 984 steps, 24 sweeps, 818 s.
- Not in Lean yet: the certificate has not been exported.

`large/` (certificate, table, LP point) is on turbo only; checksums in `SHA256SUMS`. Rerun: `hpc/tools/timebound.sh 5`.
