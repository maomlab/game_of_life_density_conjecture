import GolDensity.VPeriodBits

/-!
# Vertical periods from an abstract potential

`VBits.vperiod_density_le_half` reads the potential from threshold planes.  The same telescoping
works for any bounded function `h` on column pairs with `live(M) + h(L, M) ≤ p + h(M, R)` on every
valid edge: `vperiod_density_le_half_of_pot`.  Used for vertical period 7, where the potential is
defined through orbit representatives (`GolDensity/VPeriodSym.lean`).
-/

open Finset Bitslice

namespace VBits

/-- The potential between columns `i - 1` and `i`. -/
def phiP (p : ℕ) (h : ℕ → ℕ → ℕ) (x : Config) (i : ℤ) : ℕ := h (colOf x p (i - 1)) (colOf x p i)

section pot
variable {p : ℕ} (hp : 0 < p) (h : ℕ → ℕ → ℕ) (K : ℕ) (hK : ∀ X Y, h X Y ≤ K)
  (hstep : ∀ L M R, L < 2 ^ (2 * p) → M < 2 ^ (2 * p) → R < 2 ^ (2 * p) →
    edgeOK p L M R = true → liveBits p M + h L M ≤ p + h M R)
  (x : Config) (hx : life^[2] x = x) (hsx : ∀ w, x (w + (0, (p : ℤ))) = x w)


include hp hstep hx hsx in
theorem column_stepP (i : ℤ) :
    liveBits p (colOf x p i) + phiP p h x i ≤ p + phiP p h x (i + 1) := by
  have := hstep _ _ _ (colOf_lt x p (i - 1)) (colOf_lt x p i) (colOf_lt x p (i + 1))
    (edgeOK_colOf x hx hp hsx i)
  unfold phiP
  rw [show i + 1 - 1 = i by ring]
  exact this

include hp hstep hx hsx in
theorem telescopeP (a : ℤ) : ∀ n : ℕ,
    ∑ k ∈ range n, liveBits p (colOf x p (a + k)) + phiP p h x a ≤ p * n + phiP p h x (a + n)
  | 0 => by simp
  | n + 1 => by
    have ih := telescopeP a n
    have hs := column_stepP hp h hstep x hx hsx (a + n)
    rw [Finset.sum_range_succ, show a + ((n + 1 : ℕ) : ℤ) = a + n + 1 by push_cast; ring]
    rw [mul_add, mul_one]
    omega

include hp hK hstep hx hsx in
theorem box_boundP (v : ℤ × ℤ) (n : ℕ) :
    (∑ t ∈ range 2, (liveCount (life^[t] x) (box v n) : ℝ)) ≤
      (((n / p : ℕ) : ℝ) + 1) * (p * n + K) := by
  set q : ℝ := ((n / p : ℕ) : ℝ) + 1
  have hq : 0 ≤ q := by positivity
  simp only [liveCount_box]
  rw [Finset.sum_comm]
  have hcol : ∀ i ∈ range n, ∑ t ∈ range 2, ∑ j ∈ range n,
      (if (life^[t] x) (v.1 + i, v.2 + j) then (1 : ℝ) else 0) ≤
        q * (liveBits p (colOf x p (v.1 + i)) : ℝ) := by
    intro i _
    have hw : ∀ t, ∑ j ∈ range n, (if (life^[t] x) (v.1 + i, v.2 + j) then (1 : ℝ) else 0) ≤
        q * ∑ r ∈ range p, (if (life^[t] x) (v.1 + i, (r : ℤ)) then (1 : ℝ) else 0) :=
      fun t => sum_window_le (fun j => if (life^[t] x) (v.1 + i, j) then (1 : ℝ) else 0)
        (fun j => by split_ifs <;> norm_num) hp
        (fun j => by simp only [row_period x hsx t]) v.2 n
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    calc _ ≤ _ := add_le_add (hw 0) (hw 1)
      _ = _ := by
        rw [← mul_add, liveBits_colOf, Nat.cast_sum, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl (fun r _ => ?_)
        simp only [Function.iterate_zero, id, Function.iterate_one, Nat.cast_add, bit]
        split_ifs <;> simp_all
  calc _ ≤ ∑ i ∈ range n, q * (liveBits p (colOf x p (v.1 + i)) : ℝ) := Finset.sum_le_sum hcol
    _ = q * ((∑ i ∈ range n, liveBits p (colOf x p (v.1 + i)) : ℕ) : ℝ) := by
      rw [← Finset.mul_sum, Nat.cast_sum]
    _ ≤ q * (p * n + K) := by
      apply mul_le_mul_of_nonneg_left _ hq
      have ht := telescopeP hp h hstep x hx hsx v.1 n
      have hle : phiP p h x (v.1 + n) ≤ K := hK _ _
      have h2 : (∑ i ∈ range n, liveBits p (colOf x p (v.1 + i)) : ℕ) ≤ p * n + K := by
        omega
      exact_mod_cast h2

end pot

/-- **Density at most `1/2` for vertical period `p`** from any bounded potential on column pairs
that grows by at least `live(M) - p` along every valid edge `(L, M, R)`. -/
theorem vperiod_density_le_half_of_pot {p : ℕ} (hp : 0 < p) (h : ℕ → ℕ → ℕ) (K : ℕ)
    (hK : ∀ X Y, h X Y ≤ K)
    (hstep : ∀ L M R, L < 2 ^ (2 * p) → M < 2 ^ (2 * p) → R < 2 ^ (2 * p) →
      edgeOK p L M R = true → liveBits p M + h L M ≤ p + h M R) :
    DensBound2 (0, (p : ℤ)) (1 / 2) := by
  intro x hx hsx ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * K + p) / ε)
  refine ⟨N + 1, fun n hn v => ?_⟩
  have hb := box_boundP hp h K hK hstep x hx hsx v n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hpr : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hqp' : ((n / p : ℕ) : ℝ) * p ≤ n := by
    have : n / p * p ≤ n := Nat.div_mul_le_self n p
    exact_mod_cast this
  set q : ℝ := ((n / p : ℕ) : ℝ)
  have hqp : q * p ≤ n := hqp'
  have hq0 : 0 ≤ q := by positivity
  have hqn : q ≤ n := by nlinarith
  set K' : ℝ := (K : ℝ)
  have hK0 : 0 ≤ K' := by positivity
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
  have hεn : 2 * K' + p < ε * n := by
    have := (div_lt_iff₀ hε).mp hN
    nlinarith
  unfold phaseAvgDensity
  rw [div_le_iff₀ (by positivity)]
  push_cast
  have h1 : (q + 1) * (p * n + K') ≤ n * n + n * (2 * K' + p) := by nlinarith
  have h2 : n * (2 * K' + p) ≤ ε * n * n * 2 := by nlinarith
  nlinarith

end VBits
