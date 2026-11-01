import GolDensity.SpaceTimeCerts
import GolDensity.ShortPeriodSharp

/-!
# Space-time period vectors: the bound `1/2` is attained

A still life `x` that is invariant under `(a, b)` satisfies `(life^[k] x) (w + (a, b)) = x w` for
every `k`, so it belongs to the family of `oscillator_density_le_half_of_st_period`.  For
`|a|, |b| ≤ 2` the only vectors with both coordinates odd are `(±1, ±1)`; for all others vertical
or horizontal stripes are such a still life of density `1/2`.  So for every vector of
`oscillator_density_le_half_of_st_period` other than `(±1, ±1, k)` the bound `1/2` is sharp.
-/

open Finset

/-- The statement "every oscillator whose `k`-th generation is its translate by `s` has density at
most `c`". -/
def STBound (s : ℤ × ℤ) (k : ℕ) (c : ℝ) : Prop :=
  ∀ p : ℕ, 0 < p → ∀ x : Config, life^[p] x = x → (∀ w, (life^[k] x) (w + s) = x w) →
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ, phaseAvgDensity x p v n ≤ c + ε

theorem iterate_still (x : Config) (h : life x = x) : ∀ k : ℕ, life^[k] x = x := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, h]

theorem not_stBound_of_still (x : Config) (s : ℤ × ℤ) (k : ℕ) (hlife : life x = x)
    (hsx : ∀ w, x (w + s) = x w) (P : ℕ) (hP : 0 < P)
    (hd : ∀ m, 1 ≤ m → phaseAvgDensity x 1 (0, 0) (P * m) = 1 / 2)
    (c : ℝ) (hc : c < 1 / 2) : ¬ STBound s k c := by
  intro h
  have hx1 : life^[1] x = x := by simpa using hlife
  have hsk : ∀ w, (life^[k] x) (w + s) = x w := by
    intro w; rw [iterate_still x hlife k, hsx]
  obtain ⟨N, hN⟩ := h 1 (by norm_num) x hx1 hsk ((1 / 2 - c) / 2) (by linarith)
  have hle : N ≤ P * (N + 1) := by
    have := Nat.le_mul_of_pos_left (N + 1) hP
    omega
  have h1 := hN (P * (N + 1)) hle (0, 0)
  rw [hd (N + 1) (by omega)] at h1
  linarith

/-- **Sharpness for space-time period vectors.**  For `k ∈ {1, 2}`, `|a|, |b| ≤ k`,
`gcd(a, b, k) = 1` and `(a, b) ≠ (±1, ±1)`, the maximal density of oscillators whose `k`-th
generation is their translate by `(a, b)` is exactly `1/2`. -/
theorem st_period_density_sup (a b : ℤ) (k : ℕ) (hk : k = 1 ∨ k = 2)
    (ha : |a| ≤ k) (hb : |b| ≤ k) (hprim : k = 2 → ¬ (2 ∣ a ∧ 2 ∣ b))
    (hnd : ¬ (a ^ 2 = 1 ∧ b ^ 2 = 1)) :
    STBound (a, b) k (1 / 2) ∧ ∀ c : ℝ, c < 1 / 2 → ¬ STBound (a, b) k c := by
  refine ⟨fun p hp x hx hsx => oscillator_density_le_half_of_st_period a b k hk ha hb hprim p hp x
    hx hsx, fun c hc => ?_⟩
  rcases Int.emod_two_eq_zero_or_one a with hae | hao
  · exact not_stBound_of_still stripes _ k life_stripes (stripes_shift a b hae) 2 (by norm_num)
      phaseAvgDensity_stripes c hc
  rcases Int.emod_two_eq_zero_or_one b with hbe | hbo
  · exact not_stBound_of_still hstripes _ k life_hstripes (hstripes_shift a b hbe) 2 (by norm_num)
      density_hstripes c hc
  exfalso
  apply hnd
  have hk2 : (k : ℤ) ≤ 2 := by rcases hk with rfl | rfl <;> norm_num
  obtain ⟨ha1, ha2⟩ := abs_le.mp ha
  obtain ⟨hb1, hb2⟩ := abs_le.mp hb
  have ha' : a = 1 ∨ a = -1 := by omega
  have hb' : b = 1 ∨ b = -1 := by omega
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> norm_num
