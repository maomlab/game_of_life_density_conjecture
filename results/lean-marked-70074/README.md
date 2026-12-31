# Lean: density at most 1/2 for every oscillator with windows in a set of 70 074 (2026-12-31)

`StripRegular.W70074_density`: an oscillator of any period p whose windows (3 × 3 block of x and of life x, in all generations) lie in the set of the certificate has phase-averaged density
eventually at most 1/2 + 0/(2·67108864) + ε. Axioms: propext, Classical.choice, Quot.sound (`axioms.log`).

- The set: 70 074 of the 94 592 windows (`../strip-marked-70074-exact/sector.npy`). It contains the 61 871 windows of `../lean-marked-61871`. **It is not all windows, so this is not the conjecture.**
- Certificate: `../strip-marked-70074-exact` (value exactly 0, 417 262 130 rows, with both ties on four columns).
- Lean form: 319 658 states, 35 150 493 vertices, 474.2 M letters; soundness in `GolDensity/StripTiesFast.lean`, exporter `search/marked_lean_export.py`. The modules `GolDensity/StripW70074*.lean` are not in git
  because of their size (checksums in `files.sha256.gz`).
- Checked by unit 304: 235 data modules, 2 422 blocks, the last theorem and the axiom audit; no module failed. 128 core-hours over two jobs (6.7 h on 20 cores), peak 23.8 GB for one module (`result.json`).
