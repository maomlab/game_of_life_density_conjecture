# Every oscillator: density ≤ 1/2 + 142549/2²⁵ ≈ 0.504248291, ready for a Lean check on a cluster (2026-12-26)

The certificate of `../strip-all-periods-w4-r9-bound/` (round 9 of `TIME_WIDTH=4 hpc/tools/timeloop2.sh allT`, 37 839 states, coupling in time on 3 × 4 blocks) solved on to a KKT residual of 10⁻⁶ (LP value 0.008461), with denominators 2²⁴.

- `exact.log`: η ≤ 142549/2²⁴ = 0.008496583, all 69 828 791 edge orbits in integers. `check.log`: **certified by the independent checker** (4 682 907 vertices, 141 897 352 steps, 28 sweeps).
- `export.log`: Lean form `Osc3`: 4 682 842 vertices, 141 893 872 edges, 66 data shards, 4 574 vertex blocks in 572 files, 659 modules, 1.2 GB (`GolDensity/StripOsc3*.lean`, not in git; checksums in `files.sha256.gz`).
- Kernel check: unit `291` (`StripRegular.oscillator_density_Osc3`), not run. The same form with a smaller table is unit `290`, running in the session.

Regenerate: `FAST=1 STREAM=1 SHARD_MB=16 ALL_PERIODS=1 SKEL_TABLE=large/split9.npz python3 search/strip_lean_export3.py Osc3 hpc/units/data/all_admissible_3103.json large/exact.bound.npz GolDensity/ 1`.
