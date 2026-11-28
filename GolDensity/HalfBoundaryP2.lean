import GolDensity.HalfBoundary

/-!
# The half-boundary inequality implies the period-2 density bound

For a period-2 configuration (phases `x` and `life x`), a cell is a *stator* if it is live in both
phases and *dead* if it is dead in both.  The half-boundary inequality (HB, `ROADMAP.md`, track B)
says that every finite set `Q` has `2 · #stators(Q) ≤ 2 · #dead(Q) + edgeBoundary Q`.  It is proved
for still lifes (`stillLife_half_boundary`) and open for period 2.

This file shows that HB is a sufficient target: if HB holds for a period-2 configuration, its
density is at most 1/2 (`period2_density_of_half_boundary`).  On an `n × n` box the two phases have
`n² + #stators − #dead` live cells together, and HB bounds `#stators − #dead` by half the `4n`
boundary edges, so the average density is at most `1/2 + 1/n`.
-/

open Finset

namespace HalfBoundary

/-- HB for the period-2 configuration with phases `x`, `life x`. -/
def HBp2 (x : Config) : Prop :=
  ∀ Q : Finset (ℤ × ℤ),
    2 * (Q.filter fun v => x v = true ∧ life x v = true).card ≤
      2 * (Q.filter fun v => x v = false ∧ life x v = false).card + edgeBoundary Q

theorem card_filter_int (Q : Finset (ℤ × ℤ)) (p : ℤ × ℤ → Prop) [DecidablePred p] :
    ((Q.filter p).card : ℤ) = ∑ w ∈ Q, if p w then (1 : ℤ) else 0 := by
  rw [Finset.card_filter]; push_cast; rfl

/-- The two phases together have `|Q| + #stators − #dead` live cells in `Q`. -/
theorem live_sum (x y : Config) (Q : Finset (ℤ × ℤ)) :
    (liveCount x Q : ℤ) + liveCount y Q =
      Q.card + (Q.filter fun v => x v = true ∧ y v = true).card -
        (Q.filter fun v => x v = false ∧ y v = false).card := by
  unfold liveCount
  rw [card_filter_int, card_filter_int, card_filter_int, card_filter_int, ← Finset.sum_add_distrib,
    Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  cases x w <;> cases y w <;> simp

theorem card_Ico_prod_single (a c : ℤ) (n : ℕ) :
    (Finset.Ico a (a + n) ×ˢ ({c} : Finset ℤ)).card = n := by simp

theorem card_single_prod_Ico (a c : ℤ) (n : ℕ) :
    (({c} : Finset ℤ) ×ˢ Finset.Ico a (a + n)).card = n := by simp

/-- An `n × n` box has at most `4n` boundary edges. -/
theorem edgeBoundary_box (v : ℤ × ℤ) (n : ℕ) : edgeBoundary (_root_.box v n) ≤ 4 * n := by
  have h1 : ((_root_.box v n).filter fun w => w + (0, 1) ∉ _root_.box v n) ⊆
      Finset.Ico v.1 (v.1 + n) ×ˢ ({v.2 + n - 1} : Finset ℤ) := by
    intro w hw
    simp only [_root_.box, mem_filter, mem_product, mem_Ico, mem_singleton, Prod.fst_add, Prod.snd_add] at hw ⊢
    omega
  have h2 : ((_root_.box v n).filter fun w => w - (0, 1) ∉ _root_.box v n) ⊆
      Finset.Ico v.1 (v.1 + n) ×ˢ ({v.2} : Finset ℤ) := by
    intro w hw
    simp only [_root_.box, mem_filter, mem_product, mem_Ico, mem_singleton, Prod.fst_sub, Prod.snd_sub] at hw ⊢
    omega
  have h3 : ((_root_.box v n).filter fun w => w + (1, 0) ∉ _root_.box v n) ⊆
      ({v.1 + n - 1} : Finset ℤ) ×ˢ Finset.Ico v.2 (v.2 + n) := by
    intro w hw
    simp only [_root_.box, mem_filter, mem_product, mem_Ico, mem_singleton, Prod.fst_add, Prod.snd_add] at hw ⊢
    omega
  have h4 : ((_root_.box v n).filter fun w => w - (1, 0) ∉ _root_.box v n) ⊆
      ({v.1} : Finset ℤ) ×ˢ Finset.Ico v.2 (v.2 + n) := by
    intro w hw
    simp only [_root_.box, mem_filter, mem_product, mem_Ico, mem_singleton, Prod.fst_sub, Prod.snd_sub] at hw ⊢
    omega
  have c1 := (Finset.card_le_card h1).trans_eq (card_Ico_prod_single _ _ n)
  have c2 := (Finset.card_le_card h2).trans_eq (card_Ico_prod_single _ _ n)
  have c3 := (Finset.card_le_card h3).trans_eq (card_single_prod_Ico _ _ n)
  have c4 := (Finset.card_le_card h4).trans_eq (card_single_prod_Ico _ _ n)
  unfold edgeBoundary
  omega

theorem card_box (v : ℤ × ℤ) (n : ℕ) : (_root_.box v n).card = n * n := by
  simp [_root_.box]

end HalfBoundary

open HalfBoundary in
/-- **HB implies the period-2 density bound.**  A period-2 configuration that satisfies the
half-boundary inequality has density at most `1/2`. -/
theorem period2_density_of_half_boundary (x : Config) (hHB : HBp2 x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x 2 v n ≤ 1 / 2 + ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N + 1, fun n hn v => ?_⟩
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast (by omega : N ≤ n)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hb := hHB (_root_.box v n)
  have he := edgeBoundary_box v n
  have key := live_sum x (life x) (_root_.box v n)
  rw [card_box] at key
  have hL : ((liveCount x (_root_.box v n) : ℝ) + liveCount (life x) (_root_.box v n)) ≤ n * n + 2 * n := by
    have : ((liveCount x (_root_.box v n) : ℤ) + liveCount (life x) (_root_.box v n)) ≤ n * n + 2 * n := by
      rw [key]; push_cast; omega
    exact_mod_cast this
  have hεn : 1 ≤ ε * n := by
    have h1 : 1 / ε < n := lt_of_lt_of_le hN hnN
    rw [div_lt_iff₀ hε] at h1
    linarith
  unfold phaseAvgDensity
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Function.iterate_zero, id_eq,
    Function.iterate_one]
  rw [div_le_iff₀ (by positivity)]
  nlinarith

open HalfBoundary in
/-- Still lifes satisfy HB in the period-2 form (their stators are their live cells), so
`period2_density_of_half_boundary` contains Elkies' theorem. -/
theorem stillLife_HBp2 (x : Config) (hx : life x = x) : HBp2 x := by
  intro Q
  have h := stillLife_half_boundary x hx Q
  rw [hx]
  have e1 : (Q.filter fun v => x v = true ∧ x v = true) = Q.filter fun v => x v = true := by
    simp only [and_self]
  have e2 : (Q.filter fun v => x v = false ∧ x v = false) = Q.filter fun v => x v = false := by
    simp only [and_self]
  rw [e1, e2]
  exact h
