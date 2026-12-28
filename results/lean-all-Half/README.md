# Period 2 at density 1/2, checked by the Lean kernel (unit `288`, 2026-12-27)

`StripRegular.period2_density_Half`: every configuration with `life (life x) = x` has phase-averaged density eventually at most 1/2 + ε, for
every ε > 0, uniformly in the position of the box. In the words of `OBJECTIVES.md`: `oscillator_density_period2`, and for every period `p` of an
`x` with `life^[2] x = x`: `oscillator_density_le_half_of_period_dvd_2` (`GolDensity/Period2Half.lean`).

- `result.json`, `log.txt`: the job on `gl3078` (20 processes, 3 h 14 min; earlier slices `288a` to `288f` had built part of the modules). 5 057 modules, none failed.
- `axioms.log`: the audit: `propext`, `Classical.choice`, `Quot.sound`. `Period2Half.lean` was audited afterwards in the interactive session, with the same result.
- The 5 057 source files have the checksums recorded at the export (`results/strip-lean-export-Half/files.sha256.gz`), compared after the job.
- The certificate: `results/strip-all-letters-r9-exact` (557 951 896 edge orbits, η = 0, D = 2²⁸), exported by unit `286`.

**What it is not.** It is the case p = 2 of the target theorem, not the target theorem. The modules `GolDensity/StripHalf*.lean` (2.2 GB) are
generated and not in git, so a clone of the repository cannot rebuild the proof without unit `286` (export) and unit `288` (check).
