import GolDensity.Sanity
import GolDensity.Elkies
import GolDensity.Bound813
import GolDensity.Bound332
import GolDensity.BoundM5
import GolDensity.BoundG
import GolDensity.BoundG2
import GolDensity.BoundP2Exact

/-!
# Summary of results

The target theorem of `OBJECTIVES.md`,

```
theorem oscillator_density (p : ℕ) (hp : 0 < p) (x : Config)
    (hx : life^[p] x = x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ 1 / 2 + ε
```

is **not** proved here (the oscillator density conjecture is open).  What is proved:

* `oscillator_density_one` — the case `p = 1` (still lifes), from Elkies' theorem
  `elkies_density` (M1);
* `oscillator_density_period3` — **the case `p = 3`**: every oscillator with `life^[3] x = x`
  has density at most `1/2`; more generally `oscillator_density_le_half_of_period_dvd_3` for any
  `p` when `life^[3] x = x` (`GolDensity/Period3.lean`: one space-time certificate on three
  generations of a `3 × 3` block, references modulo `(0, 0, 3)`, `8 488 123` admissible
  patterns checked by branch and bound in `4096` prefix lemmas, about `21` CPU-hours);
* `oscillator_density_add_activity_period3` — for period 3, density plus `1/400` of the
  activity is at most `1/2`: a period-3 oscillator loses density when it changes state
  (`GolDensity/Period3Act.lean`, the same tables with an extra objective term);
* `oscillator_density_le_5089` — every oscillator has density at most `5089/10000 = 0.5089`
  (`GolDensity/BoundG3.lean`: a 27-cell window three cells wide, `10 668 776` admissible
  patterns, `4096` branch-and-bound prefix lemmas, about `17` CPU-hours);
* `oscillator_density_period2_le` — every period-2 oscillator has density at most
  `2033/4000 = 0.50825` (`GolDensity/Period2Thin.lean`: one certificate on a window three cells
  wide, the first phase on `3 × 6` and the second on `3 × 3`, `5 477 408` admissible patterns);
* `period2_no_activity_bound` — no such bound for period 2: for every `κ > 0`,
  density + `κ`·activity ≤ `1/2` fails for the double stripes, a period-2 oscillator of density
  `1/2` whose next generation is its complement (`GolDensity/Period2Sharp.lean`);
* `period2_density_le_half_add_forbidden` — the obstruction on the `3 × 3` window is two
  oscillators: every period-2 oscillator has density at most `1/2` plus `10` times the fraction of
  its `3 × 3` pair windows that are among the `328` mixed windows of the oscillators on the tori
  `⟨(5,0),(2,5)⟩` and `⟨(5,0),(2,4)⟩`; `period2_density_le_half_of_avoid` is the case of an
  oscillator that avoids them (`GolDensity/Period2Forbid.lean`);
* `period2_density_le_half_add_forbidden43` — the same on the `4 × 3` window with five
  oscillators: density at most `1/2` plus `19` times the fraction of `4 × 3` pair windows among the
  `634` mixed windows of the oscillators on `⟨(5,0),(2,5)⟩`, `⟨(5,0),(2,4)⟩`, `⟨(12,0),(5,2)⟩`,
  `⟨(14,0),(4,2)⟩` and `⟨(16,0),(7,2)⟩` (`GolDensity/Period2Forbid43.lean`, 16 prefix modules);
* `Thin.tendsto_c2thin` — thin windows are exact for period 2: the LP values on pair windows
  `3` columns wide converge to `c*₂`, the largest density of a shift-invariant probability measure
  on period-2 orbits (`GolDensity/ThinWindow.lean`, measure theory via Mathlib's compactness of
  the space of probability measures);
* `oscillator_density_le_8_13` — the classical bound `8/13` for every period (M3);
* `oscillator_density_le_16_31` — the bound `16/31 ≈ 0.5161` for every period, from a
  certificate on the 3×3×2 space-time window;
* `oscillator_density_le_88_171` — the bound `88/171 ≈ 0.5146` for every period, from a
  certificate on a 21-cell window (4×3 block, then its central 3×3 block), checked by branch and
  bound;
* `oscillator_density_le_51123` — the bound `51123/100000 = 0.51123` for every period, from a
  certificate on a 25-cell window (4×4 block, then its central 3×3 block), checked by branch and
  bound (improves the best published bound `1176/2087 ≈ 0.5634`);
* `period2_phase_density_sup` — the largest density of a single phase of a period-2 oscillator
  is exactly `8/15` (Elkies asked whether it is at most `1/2`; it is not);
* `oscillator_phase_density_not_le` — a single phase of an oscillator (of period 72) can have
  density `22/29 > 3/4` (Elkies asked whether `3/4` can be exceeded);
* `oscillator_density_le_half_add_activity` — every oscillator has density at most
  `1/2 + activity / 20`, where the activity is the fraction of cell-steps that change state
  (`GolDensity/Activity.lean`);
* `oscillator_density_le_half_of_period_h1`–`_h3`, `_v1`–`_v3` — the conjecture itself holds, for
  every time period, for oscillators with a period vector `(a, 0)` or `(0, a)`, `a ≤ 4`
  (`GolDensity/Cylinder.lean`);
* `diagonal_oscillator_density_sup` — oscillators invariant under the diagonal translation
  `(1, 1)` have maximal density exactly `3/8`; `oscillator_density_le_of_period_1x2` and analogues —
  the twisted period vectors `(1, ±2)`, `(2, ±1)`, `(1, ±3)`, `(3, ±1)`, `(2, ±2)`, `(2, ±3)`,
  `(3, ±2)` give `1/2` (`GolDensity/Twisted.lean`);
* `oscillator_density_le_half_of_short_period17` — the conjecture itself holds, for every time
  period, for every oscillator invariant under a nonzero translation `s` of length at most `√17`
  (`GolDensity/ShortPeriod.lean` for `|s|² ≤ 16`, `GolDensity/ShortPeriod17.lean` for the
  vectors `(±4, ±1)`, `(±1, ±4)`: one certificate and the grid symmetries of
  `GolDensity/Symmetry.lean`); `short_period_density_sup17` — for these `s`, other than
  `(±1, ±1)`, the bound `1/2` is attained;
* `period2_density_sup_sq26` — every period-2 oscillator invariant under `(±5, ±1)` or `(±1, ±5)`
  has density at most `1/2`, attained by a still life (`GolDensity/TwistedP2.lean`,
  `GolDensity/TwistedP2Sharp.lean`; the certificate is the heaviest-walk potential of a de Bruijn
  graph, found without linear programming);
* `oscillator_density_le_half_of_st_period` — the conjecture holds for every oscillator whose
  `k`-th generation is its own translate by `(a, b)`, for `k ∈ {1, 2}`, `|a|, |b| ≤ k` and
  `gcd(a, b, k) = 1` (`GolDensity/SpaceTimeCerts.lean`, checker `GolDensity/SpaceTime.lean`);
  for `(a, b) ≠ (±1, ±1)` the bound is attained (`st_period_density_sup`);
  `oscillator_density_le_half_of_translate` drops the coprimality: every `(a, b, k)`, `k ≤ 2`,
  `|a|, |b| ≤ k`, except the pure period-2 vector `(0, 0, 2)` (`GolDensity/SpaceTimeEven.lean`,
  re-keyed certificates `GolDensity/SpaceTimeR.lean`); sharp unless `(a, b) = (±1, ±1)`
  (`st_translate_density_sup`);
* `diagonal_light_speed_density_sup` — oscillators that move diagonally at the speed of light
  (`life x` is `x` moved by `(±1, ±1)`) have maximal density exactly `1/3`
  (`GolDensity/DiagonalSpeed.lean`).

All of them depend only on the axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

/-- The strongest proved form of the oscillator density bound, valid for every period. -/
theorem oscillator_density_51123 (p : ℕ) (hp : 0 < p) (x : Config)
    (hx : life^[p] x = x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ 51123 / 100000 + ε :=
  oscillator_density_le_51123 p hp x hx

/-- The exact LP value of the 21-cell window. -/
theorem oscillator_density_88_171 (p : ℕ) (hp : 0 < p) (x : Config)
    (hx : life^[p] x = x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ 88 / 171 + ε :=
  oscillator_density_le_88_171 p hp x hx

/-- The earlier bound from the 3×3×2 window. -/
theorem oscillator_density_16_31 (p : ℕ) (hp : 0 < p) (x : Config)
    (hx : life^[p] x = x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ 16 / 31 + ε :=
  oscillator_density_le_16_31 p hp x hx

/-- The target statement for still lifes (`p = 1`). -/
theorem oscillator_density_p1 (x : Config) (hx : life^[1] x = x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x 1 v n ≤ 1 / 2 + ε :=
  oscillator_density_one x hx
