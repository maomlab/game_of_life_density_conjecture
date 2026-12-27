# Lean: every oscillator has density at most 0.504732072 (2026-12-27)

`StripRegular.oscillator_density_Osc2 (p) (hp : 0 < p) (x) (hx : life^[p] x = x)`: the phase-averaged density is eventually at most
1/2 + 158782/(2·16777216) + ε, uniformly in the place of the square. Axioms: propext, Classical.choice, Quot.sound (`axioms.log`).
This is a bound above 1/2; it does not prove the conjecture.

- Certificate: `results/strip-all-periods-Osc2` (17 552 states, tie between x and F(x) on 3 x 4 blocks), modules `GolDensity/StripOsc2*.lean`
  written by `search/strip_lean_export3.py` (not in git because of their size; the exporter writes them again).
- `result.json`: the run of unit 290 (its 219 other modules built: data, main, 182 blocks, windows; 36.7 h of process time, 24.4 GB at most). It ends with `all_ok: false`, because `StripOsc2Final` failed there:
  the last rewrite named `Osc2T.eta` where the theorem has `Osc2TW.eta`. No mathematical content was affected. The exporter was corrected,
  the two lines of the module replaced, and the module built alone on top of the same compiled modules (`final_build.log`).
