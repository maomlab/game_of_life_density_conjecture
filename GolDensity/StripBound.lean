import GolDensity.HalfBoundaryP2

/-!
# The strip bound (ROADMAP Programme I, task 0.3 / (L1))

For a configuration `x` with second phase `life x`, the *excess* of a cell is `+1` at a stator (live
in both phases), `-1` at a dead cell (dead in both) and `0` at a rotor.  Fix a width `w ≥ 1`.  A
*strip potential of level `C`* assigns to every strip `{a, …, a + w - 1} × ℤ` (first coordinate in
the strip) a bounded function `P a` of the row index such that the excess of the `w` cells of row
`i` of the strip is at most `P a (i + 1) - P a i + C`.

**Strip bound** (`period2_density_of_strip_potential`): then the phase-averaged density of every
large box is at most `1/2 + C/(2w) + ε`.  Cutting the box into strips of width `w`, the potentials
telescope along each strip, and the remainder strip has fewer than `w` columns.

This is (L1) of the open-strip guidance note (`paper/period2_open_strips`, thm:stripbound) in the
form used by a certificate: the potential of a regular strip certificate restricted to the strips
of a configuration is such a family, with `M` depending on `w` only.  The corollary
`period2_density_of_uniform_strip_potentials` is the reduction of the period-2 conjecture to a
level `C` that does not depend on `w`.
-/

open Finset

namespace StripBound

/-- Excess of a cell for the phases `x`, `life x`: `+1` stator, `-1` dead, `0` rotor. -/
def excess (x : Config) (v : ℤ × ℤ) : ℤ :=
  if x v = true ∧ life x v = true then 1 else if x v = false ∧ life x v = false then -1 else 0

theorem excess_le_one (x : Config) (v : ℤ × ℤ) : excess x v ≤ 1 := by
  unfold excess; split_ifs <;> norm_num

theorem sum_excess (x : Config) (Q : Finset (ℤ × ℤ)) :
    ∑ v ∈ Q, excess x v = ((Q.filter fun v => x v = true ∧ life x v = true).card : ℤ) -
      ((Q.filter fun v => x v = false ∧ life x v = false).card : ℤ) := by
  rw [HalfBoundary.card_filter_int, HalfBoundary.card_filter_int, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold excess
  cases x v <;> cases life x v <;> simp

/-- The two phases have `n² + excess` live cells in an `n × n` box. -/
theorem live_box (x : Config) (v : ℤ × ℤ) (n : ℕ) :
    (liveCount x (_root_.box v n) : ℤ) + liveCount (life x) (_root_.box v n) =
      n * n + ∑ u ∈ _root_.box v n, excess x u := by
  rw [HalfBoundary.live_sum, HalfBoundary.card_box, sum_excess]; push_cast; ring

theorem sum_Ico_split {β : Type*} [AddCommMonoid β] (f : ℤ → β) {a b c : ℤ} (h1 : a ≤ b) (h2 : b ≤ c) :
    ∑ i ∈ Ico a c, f i = ∑ i ∈ Ico a b, f i + ∑ i ∈ Ico b c, f i := by
  rw [← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive a b c), Finset.Ico_union_Ico_eq_Ico h1 h2]

/-- Sum over the box, first coordinate outside, second inside. -/
theorem sum_box (f : ℤ × ℤ → ℤ) (v : ℤ × ℤ) (n : ℕ) :
    ∑ u ∈ _root_.box v n, f u = ∑ j ∈ Ico v.1 (v.1 + n), ∑ i ∈ Ico v.2 (v.2 + n), f (j, i) := by
  simp only [_root_.box]; rw [Finset.sum_product]

/-- Splitting `Ico a (a + m w)` into `m` consecutive blocks of length `w`. -/
theorem sum_Ico_blocks (g : ℤ → ℤ) (a : ℤ) (w : ℕ) :
    ∀ m : ℕ, ∑ j ∈ Ico a (a + (m * w : ℕ)), g j =
      ∑ k ∈ range m, ∑ j ∈ Ico (a + (k * w : ℕ)) (a + (k * w : ℕ) + w), g j
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, ← sum_Ico_blocks g a w m]
    have h1 : a ≤ a + ((m * w : ℕ) : ℤ) := by omega
    have h2 : a + ((m * w : ℕ) : ℤ) ≤ a + (((m + 1) * w : ℕ) : ℤ) := by push_cast; nlinarith
    rw [sum_Ico_split _ h1 h2]
    congr 2; push_cast; ring_nf

/-- Telescoping along a strip. -/
theorem sum_Ico_telescope (P : ℤ → ℝ) (b : ℤ) (n : ℕ) :
    ∑ i ∈ Ico b (b + n), (P (i + 1) - P i) = P (b + n) - P b := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : b ≤ b + (n : ℤ) := by omega
    have h2 : b + (n : ℤ) ≤ b + ((n + 1 : ℕ) : ℤ) := by push_cast; omega
    rw [sum_Ico_split _ h1 h2, ih]
    have : Ico (b + (n : ℤ)) (b + ((n + 1 : ℕ) : ℤ)) = {b + (n : ℤ)} := by
      ext t; simp only [mem_Ico, mem_singleton]; push_cast; omega
    rw [this, Finset.sum_singleton]; push_cast; ring_nf

/-- **The excess of an `n × n` box is at most `(n / w) (2M + n C) + w n`.** -/
theorem box_excess_le (x : Config) (w : ℕ) (hw : 0 < w) (C M : ℝ)
    (P : ℤ → ℤ → ℝ) (hP : ∀ a i, |P a i| ≤ M)
    (hrow : ∀ a i : ℤ, ((∑ j ∈ Ico a (a + (w : ℤ)), excess x (j, i) : ℤ) : ℝ) ≤ P a (i + 1) - P a i + C)
    (v : ℤ × ℤ) (n : ℕ) :
    ((∑ u ∈ _root_.box v n, excess x u : ℤ) : ℝ) ≤ (n / w : ℕ) * (2 * M + n * C) + w * n := by
  set m := n / w
  set r := n % w
  have hn : n = m * w + r := by rw [Nat.div_add_mod' n w]
  have hr : r < w := Nat.mod_lt n hw
  rw [sum_box]
  have h1 : v.1 ≤ v.1 + ((m * w : ℕ) : ℤ) := by omega
  have h2 : v.1 + ((m * w : ℕ) : ℤ) ≤ v.1 + (n : ℤ) := by
    have : m * w ≤ n := by omega
    exact_mod_cast (by omega : (v.1 + ((m * w : ℕ) : ℤ)) ≤ v.1 + (n : ℤ))
  rw [sum_Ico_split _ h1 h2, sum_Ico_blocks _ _ w m]
  push_cast
  -- full strips
  have hstrip : ∀ k ∈ range m,
      ((∑ j ∈ Ico (v.1 + ((k * w : ℕ) : ℤ)) (v.1 + ((k * w : ℕ) : ℤ) + w),
          ∑ i ∈ Ico v.2 (v.2 + n), excess x (j, i) : ℤ) : ℝ) ≤ 2 * M + n * C := by
    intro k _
    set a := v.1 + ((k * w : ℕ) : ℤ)
    rw [Finset.sum_comm]
    push_cast
    calc (∑ i ∈ Ico v.2 (v.2 + n), ∑ j ∈ Ico a (a + w), ((excess x (j, i) : ℤ) : ℝ))
        ≤ ∑ i ∈ Ico v.2 (v.2 + n), (P a (i + 1) - P a i + C) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have := hrow a i; push_cast at this; exact this
      _ = (P a (v.2 + n) - P a v.2) + n * C := by
          rw [Finset.sum_add_distrib, sum_Ico_telescope]; simp
      _ ≤ 2 * M + n * C := by
          have h3 := hP a (v.2 + n); have h4 := hP a v.2
          have := abs_le.mp h3; have := abs_le.mp h4; linarith
  have hfull := Finset.sum_le_sum hstrip
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hfull
  -- remainder: fewer than w columns, each cell at most 1
  have hrem : ((∑ j ∈ Ico (v.1 + ((m * w : ℕ) : ℤ)) (v.1 + n), ∑ i ∈ Ico v.2 (v.2 + n),
      excess x (j, i) : ℤ) : ℝ) ≤ w * n := by
    have hle : (∑ j ∈ Ico (v.1 + ((m * w : ℕ) : ℤ)) (v.1 + n), ∑ i ∈ Ico v.2 (v.2 + n),
        excess x (j, i)) ≤ ∑ j ∈ Ico (v.1 + ((m * w : ℕ) : ℤ)) (v.1 + n), ∑ i ∈ Ico v.2 (v.2 + n), (1 : ℤ) :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => excess_le_one x (j, i)
    simp only [Finset.sum_const, Int.card_Ico, nsmul_eq_mul, mul_one] at hle
    have e1 : (v.1 + (n : ℤ) - (v.1 + ((m * w : ℕ) : ℤ))).toNat = r := by omega
    have e2 : (v.2 + (n : ℤ) - v.2).toNat = n := by omega
    rw [e1, e2] at hle
    have : ((r * n : ℕ) : ℝ) ≤ w * n := by
      push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr.le) (by positivity)
    calc _ ≤ ((r * n : ℕ) : ℝ) := by exact_mod_cast (by push_cast at hle ⊢; exact_mod_cast hle)
      _ ≤ w * n := this
  push_cast at hfull hrem
  linarith

end StripBound

open StripBound in
/-- **Strip bound (L1).**  If a configuration has strip potentials of level `C ≥ 0` and width `w`,
bounded by `M`, its phase-averaged density over the phases `x`, `life x` is eventually at most
`1/2 + C/(2w) + ε` on every box. -/
theorem period2_density_of_strip_potential (x : Config) (w : ℕ) (hw : 0 < w) (C M : ℝ)
    (hC : 0 ≤ C) (P : ℤ → ℤ → ℝ) (hP : ∀ a i, |P a i| ≤ M)
    (hrow : ∀ a i : ℤ, ((∑ j ∈ Finset.Ico a (a + (w : ℤ)), excess x (j, i) : ℤ) : ℝ) ≤ P a (i + 1) - P a i + C) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x 2 v n ≤ 1 / 2 + C / (2 * w) + ε := by
  intro ε hε
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hP 0 0)
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  obtain ⟨N, hN⟩ := exists_nat_gt ((M / w + w / 2) / ε)
  refine ⟨N + 1, fun n hn v => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnN : (N : ℝ) < n := by exact_mod_cast (by omega : N < n)
  have hbox := box_excess_le x w hw C M P hP hrow v n
  have hlive := live_box x v n
  have hdiv : ((n / w : ℕ) : ℝ) ≤ n / w := by
    rw [le_div_iff₀ hw']; exact_mod_cast Nat.div_mul_le_self n w
  have hL : ((liveCount x (_root_.box v n) : ℝ) + liveCount (life x) (_root_.box v n)) ≤
      n * n + (n / w) * (2 * M + n * C) + w * n := by
    have h1 : ((liveCount x (_root_.box v n) : ℝ) + liveCount (life x) (_root_.box v n)) =
        n * n + ((∑ u ∈ _root_.box v n, excess x u : ℤ) : ℝ) := by exact_mod_cast hlive
    have h2 : ((n / w : ℕ) : ℝ) * (2 * M + n * C) ≤ (n / w) * (2 * M + n * C) :=
      mul_le_mul_of_nonneg_right hdiv (by positivity)
    linarith
  have hεn : M / w + w / 2 < ε * n := by
    have := (div_lt_iff₀ hε).mp (lt_trans hN hnN); linarith
  unfold phaseAvgDensity
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Function.iterate_zero, id_eq,
    Function.iterate_one]
  rw [div_le_iff₀ (by positivity)]
  have key : n * n + (n / w) * (2 * M + n * C) + w * n =
      (2 * n ^ 2) * (1 / 2 + C / (2 * w)) + 2 * n * (M / w + w / 2) := by
    field_simp; ring_nf
  have : (2 * n ^ 2) * (1 / 2 + C / (2 * w)) + 2 * n * (M / w + w / 2) ≤
      (2 * n ^ 2) * (1 / 2 + C / (2 * w) + ε) := by nlinarith
  push_cast
  nlinarith

open StripBound in
/-- **A level independent of the width proves the period-2 conjecture.**  If for some `C ≥ 0` and
every width `w ≥ 1` the configuration has strip potentials of level `C` (bounded by some `M w`), its
density is at most `1/2`. -/
theorem period2_density_of_uniform_strip_potentials (x : Config) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ w : ℕ, 0 < w → ∃ (M : ℝ) (P : ℤ → ℤ → ℝ), (∀ a i, |P a i| ≤ M) ∧
      ∀ a i : ℤ, ((∑ j ∈ Finset.Ico a (a + (w : ℤ)), excess x (j, i) : ℤ) : ℝ) ≤ P a (i + 1) - P a i + C) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ, phaseAvgDensity x 2 v n ≤ 1 / 2 + ε := by
  intro ε hε
  obtain ⟨w, hw⟩ := exists_nat_gt (C / ε)
  have hw0 : 0 < w := by
    have : (0 : ℝ) < w := lt_of_le_of_lt (div_nonneg hC hε.le) hw
    exact_mod_cast this
  obtain ⟨M, P, hP, hrow⟩ := h w hw0
  obtain ⟨N, hN⟩ := period2_density_of_strip_potential x w hw0 C M hC P hP hrow (ε / 2) (by linarith)
  refine ⟨N, fun n hn v => (hN n hn v).trans ?_⟩
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw0
  have : C / (2 * w) ≤ ε / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have := (div_lt_iff₀ hε).mp hw
    nlinarith
  linarith
