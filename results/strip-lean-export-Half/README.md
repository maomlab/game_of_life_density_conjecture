# Lean form of the closed period-2 certificate (export of unit 286, run in the interactive session, 2026-12-26)

`GolDensity/StripHalf*.lean`: 5 057 modules, 2.2 GB, on the shared folder, not in git. Written from `results/strip-all-letters-r9-exact/large/` (`lean_table.npz`, `lean_cert.npz`; η = 0, D = 2²⁸, 557 951 896 edge orbits,
37 384 355 numbered vertices). Two runs of the exporter gave the same 4 964 files; the 93 files of the automaton's soundness were added by the second. `files.sha256.gz` lists all of them, `manifest.json` = `GolDensity/StripHalf.manifest.json`.

**Statement:** `StripRegular.period2_density_Half (x) (hx : life (life x) = x)`: phase-averaged density eventually ≤ 1/2 + ε for every ε > 0.
**It is a theorem since 2026-12-27:** unit `288` ended with `all_ok` and the standard axioms (`results/lean-all-Half`).

To check it, on a cluster that sees this folder:

1. unit `287_lean_test_Half` (32 cores, 3 h): the 218 data shards, the 90 blocks and the final module of the word automaton's soundness, and one block of every other kind;
2. unit `288_lean_all_Half` (48 cores, about 7 h if the time goes with the edges; finished blocks are kept, so shorter jobs may be chained).
