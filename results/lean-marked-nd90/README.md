# Every period at once, on 53 660 windows, checked by the Lean kernel (2026-12-28)

`StripRegular.Nd90_density`: let x be a configuration with `life^[p] x = x`, for any p > 0. If in every generation t and at every place the window (3 x 3 block of
`life^[t] x`, the same block one generation later) lies in the set of the certificate, then the phase-averaged density of x is eventually at most 1/2 + ε, for every ε > 0,
uniformly in the position of the box. The full statement is in `axioms.log`; `↑0 / ↑56371445760` there is the certificate's η = 0.

**What it is not.** The set has 53 660 of the 94 592 windows: all 49 673 that are not of period 2, and 3 987 of the 44 919 of period 2. Nothing follows for an oscillator that shows
another window. So this is not the target theorem of `OBJECTIVES.md`. It is the first theorem of this project in which a certificate with a third generation speaks about all
periods at once, and it tests the whole chain (export, records, kernel tests, assembly) that a certificate for all windows would use.

- `check.log`: 257 modules, none failed; 17.3 core hours in all (4 at a time in the interactive session, beside other work), the longest 22 minutes. 196 284 states, 4 875 825 vertices,
  37 223 589 letters.
- `axioms.lean`, `axioms.log`: the audit: `propext`, `Classical.choice`, `Quot.sound`. No `native_decide`.
- `files.sha256.gz`: checksums of the 257 generated source files (1.2 GB, not in git; a copy with the compiled files is on scratch, `runs/lean-marked-nd90`).
- The certificate: `results/strip-marked-nd90-exact`. The theorem used: `density_of_pack` (`GolDensity/StripMarkedPack.lean`).

To make the modules again (T is the whole table, see the README of the certificate):

    LOG2CAP=26 VBLOCK=512 SBLOCK=512 WBLOCK=1 PER=32 python3 search/marked_lean_export.py results/strip-marked-nd90-exact/large/cert.npz full.npz \
        results/strip-marked-nd90-exact/sector.npy work OUT/GolDensity Nd90 results/strip-marked-nd90-exact/large/part.npz

A clone of the repository cannot rebuild the proof without `large/cert.npz` and `large/part.npz`, which are not in git.
