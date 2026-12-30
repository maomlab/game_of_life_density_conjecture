# Lean: density at most 1/2 for every oscillator with windows in a set of 61 871 (2026-12-30)

`StripRegular.W61871_density`: an oscillator of any period p whose windows (3 × 3 block of x and of life x, in all generations) lie in the set of the certificate has phase-averaged density
eventually at most 1/2 + 0/(2·67108864) + ε. Axioms: propext, Classical.choice, Quot.sound (`axioms.log`).

- The set: 61 871 of the 94 592 windows (`../strip-marked-61871-exact/sector.npy`). It contains the 53 660 windows of `../lean-marked-nd90`. **It is not all windows, so this is not the conjecture.**
- Certificate: `../strip-marked-61871-exact` (value exactly 0, 70 877 546 rows, with both ties on four columns). It is the first one with these ties that Lean has checked.
- Lean form: 234 163 states, 8 557 954 vertices, 88.3 M letters; soundness in `GolDensity/StripTiesFast.lean`, exporter `search/marked_lean_export.py`. The modules `GolDensity/StripW61871*.lean` are not in git
  because of their size (checksums in `files.sha256.gz`).
- Checked by unit 303: 64 data modules, 794 blocks, the last theorem and the axiom audit, about 41 core-hours, 2.1 h on 20 cores, peak 16.4 GB for one module (`result.json`).
  In its first job 21 data modules failed when twenty processes started at once in a fresh copy; the second job built them again, and no module of it failed.
