# Every oscillator: density ≤ 1/2 + 79391/2²⁴ ≈ 0.504732072, in a size Lean can check in a session (2026-12-26)

The method of `../strip-all-periods-w4-r9-bound/` (pairs (x, F(x)), coupling in time on 3 × 4 blocks) with a smaller table: round 4 of `TIME_WIDTH=4 hpc/tools/timeloop2.sh allT`, 17 552 states, solved on to a KKT residual of 5·10⁻⁷ (LP value 0.009455).

- `exact.log`: η ≤ 79391/2²³ = 0.009464145, denominators 2²⁴, all 21 901 639 edge orbits in integers. `check.log`: certified by the independent checker.
- `export.log`: Lean form `Osc2`, 21 data shards, 1 452 vertex blocks in 182 files (`GolDensity/StripOsc2*.lean`, not in git).
- Kernel check: unit `290` (`StripRegular.oscillator_density_Osc2`, by `TabCert2W.density_timedW`). It is a theorem only once that unit has finished without failures.

Regenerate: `FAST=1 STREAM=1 SHARD_MB=16 ALL_PERIODS=1 SKEL_TABLE=large/split4.npz python3 search/strip_lean_export3.py Osc2 hpc/units/data/all_admissible_3103.json large/exact.bound.npz GolDensity/ 1`.
