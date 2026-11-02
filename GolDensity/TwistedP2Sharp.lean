import GolDensity.TwistedP2
import GolDensity.ShortPeriodSharp

/-!
# Period 2, period vectors of squared length `26`: the bound `1/2` is attained

`period2_density_le_half_of_period_sq26` is sharp.  The still life `w51`, the word `10000111`
along the diagonals `i - 5 j` (period `8` in both directions), has density exactly `1/2` and is
invariant under `(5, 1)`; it is the shortest cycle of tight edges of the de Bruijn certificate.  The
grid symmetries carry the lower bound to the other seven vectors.
-/

open Finset

/-- A still life of density `1/2` invariant under `(5, 1)`. -/
def w51 : Config := perConfig 8 8 1114855445426027745

theorem life_w51 : life w51 = w51 :=
  life_perConfig_eq 8 8 _ _ (by norm_num) (by norm_num) (by decide +kernel)

theorem w51_shift : ∀ w, w51 (w + (5, 1)) = w51 w :=
  perConfig_shift 8 8 _ (by norm_num) (by norm_num) _ (by decide +kernel)

theorem liveCount_w51 (n : ℕ) : (liveCount w51 (box (0, 0) (8 * n)) : ℝ) = 32 * n ^ 2 :=
  liveCount_perConfig 8 8 _ 8 32 (dvd_refl 8) (dvd_refl 8) (by decide +kernel) n

/-- No bound below `1/2` holds for period-2 oscillators invariant under `(5, 1)`. -/
theorem not_densBound2_w51 (c : ℝ) (hc : c < 1 / 2) : ¬ DensBound2 (5, 1) c := by
  intro h
  have hx2 : life^[2] w51 = w51 := by
    rw [Function.iterate_succ_apply, Function.iterate_one, life_w51, life_w51]
  obtain ⟨N, hN⟩ := h w51 hx2 w51_shift ((1 / 2 - c) / 2) (by linarith)
  have h1 := hN (8 * (N + 1)) (by omega) (0, 0)
  have hd : phaseAvgDensity w51 2 (0, 0) (8 * (N + 1)) = 1 / 2 := by
    unfold phaseAvgDensity
    simp only [sum_range_succ, sum_range_zero, zero_add, Function.iterate_zero, id_eq,
      Function.iterate_one, life_w51, liveCount_w51]
    have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at hN1 ⊢
    field_simp
    ring
  rw [hd] at h1
  linarith

/-- **Period-2 oscillators with a period vector of squared length `26`: maximal density exactly
`1/2`.**  For `s ∈ {(±5, ±1), (±1, ±5)}` every period-2 oscillator invariant under `s` has density
at most `1/2`, and no smaller constant works. -/
theorem period2_density_sup_sq26 (s : ℤ × ℤ) (hs : s.1 ^ 2 + s.2 ^ 2 = 26) :
    DensBound2 s (1 / 2) ∧ ∀ c : ℝ, c < 1 / 2 → ¬ DensBound2 s c := by
  refine ⟨period2_density_le_half_of_period_sq26 s hs, fun c hc => ?_⟩
  have h1 : ¬ DensBound2 (5, 1) c := not_densBound2_w51 c hc
  have h2 : ¬ DensBound2 (5, -1) c := fun h => h1 (by simpa [flipY] using h.flipY)
  have h3 : ¬ DensBound2 (1, 5) c := fun h => h1 (by simpa [swapXY] using h.swapXY)
  have h4 : ¬ DensBound2 (1, -5) c := fun h => h1 (by simpa [flipY, swapXY] using h.neg.swapXY.flipY)
  have h5 : ¬ DensBound2 (-5, -1) c := fun h => h1 (by simpa using h.neg)
  have h6 : ¬ DensBound2 (-5, 1) c := fun h => h2 (by simpa using h.neg)
  have h7 : ¬ DensBound2 (-1, -5) c := fun h => h3 (by simpa using h.neg)
  have h8 : ¬ DensBound2 (-1, 5) c := fun h => h4 (by simpa using h.neg)
  obtain ⟨a, b⟩ := s
  simp only at hs
  have ha : -5 ≤ a ∧ a ≤ 5 := by
    constructor <;> nlinarith [sq_nonneg b, sq_nonneg (a + 6), sq_nonneg (a - 6)]
  have hb : -5 ≤ b ∧ b ≤ 5 := by
    constructor <;> nlinarith [sq_nonneg a, sq_nonneg (b + 6), sq_nonneg (b - 6)]
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  interval_cases a <;> interval_cases b <;>
    first
    | (norm_num at hs; done)
    | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7 | exact h8
