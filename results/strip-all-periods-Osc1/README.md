# Every oscillator: density ≤ 1/2 + 215233/2²⁵ ≈ 0.506414443, in a size Lean can check here (2026-12-26)

The method of `results/strip-all-periods-r5-bound/` (pairs (x, F(x)), coupling in time) with a small table: round 7 of `hpc/tools/timeloop2.sh allS` (memory added only where the dual asks for it), 7 863 states,
exact with denominators 2²⁴ (`LOG2Q=24 STEP=2e-6 hpc/tools/timebound.sh 7 allS`).

- `exact.log`: η ≤ 215233/2²⁴ = 0.012828887, all 5 478 750 edge orbits in integers. `check.log`: certified by the independent checker (11 169 904 steps).
- `export.log`: Lean form `Osc1`, 379 654 vertices, 11 166 424 edges, 6 data shards, 371 vertex blocks (81 MB, `GolDensity/StripOsc1*.lean`, not in git).
- Kernel check: unit `289` (`StripRegular.oscillator_density_Osc1`). It is a theorem only once that unit has finished without failures.

Regenerate: `FAST=1 STREAM=1 SHARD_MB=16 SKEL_TABLE=large/table.npz python3 search/strip_lean_export3.py Osc1 hpc/units/data/all_admissible_3103.json large/exact.bound.npz GolDensity/ 1`.
