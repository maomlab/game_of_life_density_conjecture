import GolDensity.Basic

/-!
# Milestone M0: sanity checks of the fixed definitions
-/

open Finset

/-- Vertical stripes: the still life `{(i, j) : i even}` of density 1/2. -/
def stripes : Config := fun v => (v.1 % 2 == 0)

theorem life_stripes : life stripes = stripes := by
  funext v
  obtain ⟨a, b⟩ := v
  rw [life_apply, liveNeighbors_eq]
  rcases Int.emod_two_eq_zero_or_one a with h | h
  · have h0 : (2 : ℤ) ∣ a := by omega
    have h1 : ¬ (2 : ℤ) ∣ a + -1 := by omega
    have h2 : ¬ (2 : ℤ) ∣ a + 1 := by omega
    simp [offsetList, stripes, bit, lifeRule, h, h0, h1, h2]
  · have h0 : ¬ (2 : ℤ) ∣ a := by omega
    have h1 : (2 : ℤ) ∣ a + -1 := by omega
    have h2 : (2 : ℤ) ∣ a + 1 := by omega
    simp [offsetList, stripes, bit, lifeRule, h, h0, h1, h2]

theorem sum_even_indicator (m : ℕ) :
    ∑ i ∈ range (2 * m), (if ((i : ℤ) % 2 == 0) = true then (1 : ℝ) else 0) = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
    rw [e, sum_range_succ, sum_range_succ, ih]
    have h1 : ((2 * m : ℕ) : ℤ) % 2 = 0 := by omega
    have h2 : ((2 * m + 1 : ℕ) : ℤ) % 2 = 1 := by omega
    simp

theorem phaseAvgDensity_stripes (m : ℕ) (hm : 1 ≤ m) :
    phaseAvgDensity stripes 1 (0, 0) (2 * m) = 1 / 2 := by
  unfold phaseAvgDensity
  rw [sum_range_one, Function.iterate_zero, id, liveCount_box]
  simp only [stripes, zero_add]
  have : ∀ i : ℕ, ∑ j ∈ range (2 * m), (if ((i : ℤ) % 2 == 0) = true then (1 : ℝ) else 0)
      = (2 * m : ℕ) * (if ((i : ℤ) % 2 == 0) = true then (1 : ℝ) else 0) := by
    intro i; rw [sum_const, card_range, nsmul_eq_mul]
  simp only [this, ← mul_sum, sum_even_indicator]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  push_cast
  field_simp

/-- A horizontal blinker. -/
def blinker : Config := fun v => v.2 == 0 && (v.1 == -1 || v.1 == 0 || v.1 == 1)

/-- A vertical blinker. -/
def vblinker : Config := fun v => v.1 == 0 && (v.2 == -1 || v.2 == 0 || v.2 == 1)

theorem life_eq_false_of_dead (x : Config) (v : ℤ × ℤ) (h0 : x v = false)
    (h : ∀ d ∈ offsetList, x (v + d) = false) : life x v = false := by
  rw [life_apply, liveNeighbors_eq, h0]
  have : (offsetList.map fun d => bit (x (v + d))).sum = 0 := by
    simp only [offsetList, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at h
    simp [offsetList, h, bit]
  rw [this]; rfl

theorem life_blinker : life blinker = vblinker := by
  funext v
  obtain ⟨a, c⟩ := v
  by_cases hbox : -2 ≤ a ∧ a ≤ 2 ∧ -2 ≤ c ∧ c ≤ 2
  · have key : ∀ a ∈ Finset.Icc (-2 : ℤ) 2, ∀ c ∈ Finset.Icc (-2 : ℤ) 2,
        life blinker (a, c) = vblinker (a, c) := by decide
    exact key a (by simp; omega) c (by simp; omega)
  · have hv : vblinker (a, c) = false := by
      simp only [vblinker]; simp; omega
    rw [hv]
    apply life_eq_false_of_dead
    · simp only [blinker]; simp; omega
    · intro d hd
      simp only [offsetList, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        · simp only [blinker, Prod.mk_add_mk]; simp; omega

theorem life_vblinker : life vblinker = blinker := by
  funext v
  obtain ⟨a, c⟩ := v
  by_cases hbox : -2 ≤ a ∧ a ≤ 2 ∧ -2 ≤ c ∧ c ≤ 2
  · have key : ∀ a ∈ Finset.Icc (-2 : ℤ) 2, ∀ c ∈ Finset.Icc (-2 : ℤ) 2,
        life vblinker (a, c) = blinker (a, c) := by decide
    exact key a (by simp; omega) c (by simp; omega)
  · have hv : blinker (a, c) = false := by
      simp only [blinker]; simp; omega
    rw [hv]
    apply life_eq_false_of_dead
    · simp only [vblinker]; simp; omega
    · intro d hd
      simp only [offsetList, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        · simp only [vblinker, Prod.mk_add_mk]; simp; omega

theorem blinker_period_two : life (life blinker) = blinker ∧ life blinker ≠ blinker := by
  refine ⟨by rw [life_blinker, life_vblinker], ?_⟩
  rw [life_blinker]
  intro h
  have := congrFun h (0, 1)
  revert this
  decide
