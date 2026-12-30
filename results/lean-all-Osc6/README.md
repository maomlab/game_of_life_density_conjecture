# Lean: every oscillator has density at most 0.502217874 (2026-12-30)

`StripRegular.oscillator_density_Osc6 (p) (hp : 0 < p) (x) (hx : life^[p] x = x)`: the phase-averaged density is eventually at most
1/2 + 297678/(2·67108864) + ε, uniformly in the place of the square, for every period p. Axioms: propext, Classical.choice, Quot.sound (`axioms.log`).
This is a bound above 1/2; it does not prove the conjecture.

- Certificate: `results/strip-marked-all-r20-exact` (marked programme on all 94 592 windows, round 20 of the growth loop, without the ties on four columns).
- Lean form: `results/strip-lean-export-Osc6` (27 848 450 vertices, 619 715 189 letters); theorems `GolDensity/StripMarkedPack.lean`, `StripMarkedAll.lean`.
  The modules `GolDensity/StripOsc6*.lean` are not in git because of their size; the exporter writes them again.
- Checked by units 297 (data and samples), 298a to 298h (the blocks) and 298 (every block once more from the same library, the last theorem, axiom audit; `result.json`).
  19 blocks failed at first in the parts, because twenty processes had built the same library modules at once; they were built again, and the last run has no failure.
- `orbit.log`: `StripRegular.longtime_density_Osc6` (`GolDensity/OrbitDensityMarked.lean`), the same bound for the long-time average of every configuration, periodic or not; checked alone on top of the same compiled modules.
