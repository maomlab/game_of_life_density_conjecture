import GolDensity.StripHalfFinal

/-!
# The oscillator density conjecture for period 2 (2026-12-27)

`oscillator_density_period2`: the target theorem of `OBJECTIVES.md` for `p = 2`.  It rests on `StripRegular.period2_density_Half`, an exact
strip certificate of 599 189 881 edges checked by the kernel in 4 834 blocks (unit `288`, `results/lean-all-Half`).  The modules
`StripHalf*` are generated and not in git, so this module is not imported by `GolDensity.lean`; `lake build GolDensity.Period2Half` needs them.
-/

open Finset

/-- **The oscillator density conjecture for period 2.** -/
theorem oscillator_density_period2 (x : Config) (hx : life^[2] x = x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x 2 v n ≤ 1 / 2 + ε :=
  StripRegular.period2_density_Half x hx

/-- Averaged over any period `p`, a configuration with `life^[2] x = x` has the density that it has over two generations. -/
theorem phaseAvgDensity_of_period2 (p : ℕ) (hp : 0 < p) (x : Config) (hx : life^[p] x = x) (h2 : life^[2] x = x) (v : ℤ × ℤ) (n : ℕ) :
    phaseAvgDensity x p v n = phaseAvgDensity x 2 v n := by
  set L : ℕ → ℝ := fun t => (liveCount (life^[t] x) (box v n) : ℝ) with hL
  have per : ∀ t, L (t + 2) = L t := by
    intro t; simp only [hL]; rw [Function.iterate_add_apply, h2]
  have even : ∀ k, ∑ t ∈ range (2 * k), L t = k * (L 0 + L 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : ∀ t k, L (2 * k + t) = L t := by
        intro t k
        induction k with
        | zero => simp
        | succ k ih' => rw [show 2 * (k + 1) + t = 2 * k + t + 2 by ring, per, ih']
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, e 1 k, show 2 * k = 2 * k + 0 by ring, e 0 k]
      push_cast; ring
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp
  have two : phaseAvgDensity x 2 v n = (L 0 + L 1) / (2 * (n : ℝ) ^ 2) := by
    unfold phaseAvgDensity
    rw [sum_range_succ, sum_range_succ, range_zero, sum_empty, zero_add]
    norm_num [hL]
  rw [two]
  show (∑ t ∈ range p, L t) / ((p : ℝ) * (n : ℝ) ^ 2) = _
  rcases Nat.even_or_odd' p with ⟨k, rfl | rfl⟩
  · rw [even k]
    have hk : (k : ℝ) ≠ 0 := by
      have : 0 < k := by omega
      exact_mod_cast this.ne'
    push_cast
    rw [show (2 * (k : ℝ)) * (n : ℝ) ^ 2 = k * (2 * (n : ℝ) ^ 2) by ring, mul_div_mul_left _ _ hk]
  · -- an odd period and the period 2 give a still life
    have h1 : life x = x := by
      have h : ∀ k, life^[2 * k] x = x := by
        intro k; rw [Function.iterate_mul]; exact Function.iterate_fixed h2 k
      have := hx
      rw [Nat.add_comm, Function.iterate_add_apply, h] at this
      exact this
    have c : ∀ t, L t = L 0 := by
      intro t; simp only [hL]; rw [Function.iterate_fixed h1, Function.iterate_fixed h1]
    rw [sum_congr rfl fun t _ => c t, c 1, sum_const, card_range, nsmul_eq_mul, mul_div_mul_left _ _ hpos.ne',
      show L 0 + L 0 = 2 * L 0 by ring, mul_div_mul_left _ _ (two_ne_zero)]

/-- **Oscillators whose period divides `2` have density at most `1/2`**, phase-averaged over any period `p`. -/
theorem oscillator_density_le_half_of_period_dvd_2 (p : ℕ) (hp : 0 < p) (x : Config) (hx : life^[p] x = x) (h2 : life^[2] x = x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ 1 / 2 + ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := oscillator_density_period2 x h2 ε hε
  exact ⟨N, fun n hn v => by rw [phaseAvgDensity_of_period2 p hp x hx h2]; exact hN n hn v⟩
