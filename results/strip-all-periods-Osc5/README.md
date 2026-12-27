# Every oscillator: density ≤ 1/2 + 46489/2²⁴ ≈ 0.502770960 (2026-12-27)

All 94 592 windows of pairs (x, F(x)), tie between x and F(x) on 3 × 5 blocks. The table is that of round 5 of the loop `allW` (171 772 states, 407 490 471 edge orbits);
its point was solved on to 30 000 iterations (LP 0.005462–0.005481, KKT 1.9·10⁻⁵, `solve.log`) and rounded to denominators 2²⁴.

- `exact.log`: η ≤ 46489/2²³ = 0.005541921, every edge orbit checked in integers.
- `check.log`: **certified by the independent checker** (27 314 025 vertices, 830 271 512 step edges, 8 sweeps), started from the certificate's own potentials.
- `exact_finer.log`: denominators 2²⁹ give η ≤ 2967313/2²⁹ = 0.005527051 (density ≤ 0.502763526). Not checked independently.
- **Not in Lean.** The best Lean bound for every oscillator is 0.504732072 (`../lean-all-Osc2`). The Lean form is written (`export.log`): `GolDensity/StripOsc5*.lean`, 3 813 modules, 7.1 GB, not in git (checksums in `files.sha256.gz`): 27 313 960 vertices, 830 268 032 edges, 425 data modules, 3 385 modules of checks. It is checked by the units `293` (test), `294a`–`294h` (parts) and `294` (last step); `StripRegular.oscillator_density_Osc5` is a theorem only when `294` has ended with `all_ok` and the standard axioms.
- `large/` (not in git): `table.npz`, `exact.bound.npz`, `finer.bound.npz`; checksums in `SHA256SUMS`.

Check again: `ALL_PERIODS=1 TIME_WIDTH=5 SKEL_TABLE=large/table.npz python3 search/strip_bf_implicit.py - large/exact.bound.npz 3000`.

Write the Lean form again (15 minutes, 3 threads; `keys` = the `.key` file of the step graph of `strip_implicit_lp.py edges`, `h` = the exact stage's `exact.npz`):
`FAST=1 STREAM=1 SHARD_MB=16 ALL_PERIODS=1 TIME_WIDTH=5 SKEL_TABLE=large/table.npz [H0=h H0_KEYS=keys H0_TABLE=large/table.npz] python3 search/strip_lean_export3.py Osc5 hpc/units/data/all_admissible_3103.json large/exact.bound.npz GolDensity/ 1`.
