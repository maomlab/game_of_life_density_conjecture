import GolDensity.General
import GolDensity.PhaseCounterexample

/-!
# Period 2 has no activity penalty

For period 3, `oscillator_density_add_activity_period3` shows that state changes cost density:
`density + activity / 400 ≤ 1/2`, so every period-3 oscillator of density `1/2` is a still life.
No bound of this form holds for period 2.  The double stripes (rows `0, 1` live and rows `2, 3`
dead, repeated with period 4) have density exactly `1/2`, and every cell changes state at every
step: the next generation is the complement.  Every live cell has five live neighbours and dies,
and every dead cell has three and is born.
-/

open Finset

/-- Double horizontal stripes: the rows congruent to `0` or `1` mod `4` are live. -/
def dstripes : Config := perConfig 1 4 3

theorem life_dstripes : life dstripes = perConfig 1 4 12 :=
  life_perConfig_eq 1 4 3 12 (by norm_num) (by norm_num) (by decide)

theorem life_dstripes' : life (perConfig 1 4 12) = dstripes :=
  life_perConfig_eq 1 4 12 3 (by norm_num) (by norm_num) (by decide)

theorem dstripes_period : life^[2] dstripes = dstripes := by
  show life (life dstripes) = dstripes
  rw [life_dstripes, life_dstripes']

/-- Every cell of the double stripes changes state. -/
theorem dstripes_flip (w : ℤ × ℤ) : dstripes w ≠ life dstripes w := by
  rw [life_dstripes]
  obtain ⟨a, b⟩ := w
  simp only [dstripes, perConfig, Nat.cast_one, Nat.cast_ofNat, Int.emod_one]
  have h0 : 0 ≤ b % 4 := Int.emod_nonneg _ (by norm_num)
  have h4 : b % 4 < 4 := Int.emod_lt_of_pos _ (by norm_num)
  generalize b % 4 = k at h0 h4 ⊢
  interval_cases k <;> decide

theorem flips_of_ne {x y : Config} (h : ∀ w, x w ≠ y w) (v : ℤ × ℤ) (n : ℕ) :
    flips x y (box v n) = n ^ 2 := by
  unfold flips
  rw [Finset.filter_true_of_mem (fun w _ => h w)]
  simp [_root_.box, Finset.card_product, Int.card_Ico, sq]

/-- The double stripes have activity exactly `1`. -/
theorem activity_dstripes (v : ℤ × ℤ) (n : ℕ) (hn : 1 ≤ n) :
    phaseAvgActivity dstripes 2 v n = 1 := by
  unfold phaseAvgActivity
  rw [sum_range_succ, sum_range_one]
  have h1 : life^[0 + 1] dstripes = life dstripes := rfl
  have h2 : life^[1 + 1] dstripes = dstripes := dstripes_period
  rw [h1, h2, Function.iterate_zero, id,
    flips_of_ne dstripes_flip, flips_of_ne (fun w => (dstripes_flip w).symm)]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  push_cast
  field_simp
  ring

/-- The double stripes have density exactly `1/2` (on boxes of side `4 m`). -/
theorem density_dstripes (m : ℕ) (hm : 1 ≤ m) :
    phaseAvgDensity dstripes 2 (0, 0) (4 * m) = 1 / 2 := by
  unfold phaseAvgDensity
  rw [sum_range_succ, sum_range_one, Function.iterate_zero, id, Function.iterate_one,
    life_dstripes, show dstripes = perConfig 1 4 3 from rfl,
    liveCount_perConfig 1 4 3 4 8 (by norm_num) (by norm_num) (by decide) m,
    liveCount_perConfig 1 4 12 4 8 (by norm_num) (by norm_num) (by decide) m]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  push_cast
  field_simp
  ring

/-- **Period 2 has no activity penalty.**  For every `κ > 0` the period-2 analogue of
`oscillator_density_add_activity_period3` fails: the double stripes have period 2, density `1/2`
and activity `1`. -/
theorem period2_no_activity_bound (κ : ℝ) (hκ : 0 < κ) :
    ¬ ∀ x : Config, life^[2] x = x → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x 2 v n + κ * phaseAvgActivity x 2 v n ≤ 1 / 2 + ε := by
  intro h
  obtain ⟨N, hN⟩ := h dstripes dstripes_period (κ / 2) (by linarith)
  have h1 := hN (4 * (N + 1)) (by omega) (0, 0)
  rw [density_dstripes (N + 1) (by omega), activity_dstripes _ _ (by omega)] at h1
  linarith
