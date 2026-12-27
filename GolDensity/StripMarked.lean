import GolDensity.StripTimed

/-!
# Strip certificates with a third generation (2026-12-27)

The last step from strips to density (`density_of_timed_strips`) accepts any cell term whose sum over the generations and the eight
images of an oscillator vanishes.  `StripTimed` uses the coupling of the windows `(y, life y)` and a function of the blocks of `y`.
Here the terms may read any number of generations:

* `cplObs`: the coupling over the symmetry group for *any* observable `K : Config → ℤ × ℤ → ℝ`, `sum_cplObs_images`;
* `timeObs`: `Θ y u - Θ (life y) u` for any observable `Θ`, `sum_timeObs_generations`;
* `density_of_marked_strips`: the density bound for every oscillator from strip potentials for the excess plus such terms;
* `density_of_steps`, `density_of_step_bounds`: the same from one inequality a step, with a potential of row pairs and a bounded one of strips;
* `sum_blockterm_images`: a block term given by its values, with sum 0 over the eight images, does as well as the coupling.

A marked strip programme (`search/marked_lp.py`) takes `K` a function of the `3 × 3` block of `(y, life y, life (life y))` and `Θ` a
function of the block of `(y, life y)` (`B33`, `B32`); the marks are the cells where `life (life y)` differs from `y`.
-/

open Finset

namespace StripRegular

/-! ### Coupling over the symmetry group, for any observable -/

/-- The coupling term at the cell `u` of `y` for the observables `K true` (generator `R`) and `K false` (generator `F`). -/
noncomputable def cplObs (K : Bool → Config → ℤ × ℤ → ℝ) (y : Config) (u : ℤ × ℤ) : ℝ :=
  (K true (y ∘ lmap sR) (lmap (linv sR) u) - K true y u) +
    (K false (y ∘ lmap sF) (lmap (linv sF) u) - K false y u)

/-- The coupling terms cancel over the eight images: for every box and every observable. -/
theorem sum_cplObs_images (x : Config) (K : Bool → Config → ℤ × ℤ → ℝ) (v : ℤ × ℤ) (n : ℕ) :
    ∑ s : Bool × Bool × Bool, ∑ u ∈ _root_.box (lcorner s v n) n, cplObs K (x ∘ lmap s) u = 0 := by
  set Φ : Bool → (Bool × Bool × Bool) → ℝ := fun T s =>
    ∑ q ∈ _root_.box v n, K T (x ∘ lmap s) (lmap (linv s) q) with hΦ
  have hs : ∀ s : Bool × Bool × Bool, ∑ u ∈ _root_.box (lcorner s v n) n, cplObs K (x ∘ lmap s) u =
      (Φ true (mulR s) - Φ true s) + (Φ false (mulF s) - Φ false s) := by
    intro s
    have h := sum_box_lmap s v n (fun q => cplObs K (x ∘ lmap s) (lmap (linv s) q))
    simp only [linv_lmap] at h
    rw [h]
    simp only [hΦ, cplObs, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    have eR : (x ∘ lmap s) ∘ lmap sR = x ∘ lmap (mulR s) := by
      funext u; simp only [Function.comp, lmap_mulR]
    have eF : (x ∘ lmap s) ∘ lmap sF = x ∘ lmap (mulF s) := by
      funext u; simp only [Function.comp, lmap_mulF]
    rw [eR, eF, linv_mulR, linv_mulF]
  rw [Finset.sum_congr rfl fun s _ => hs s, sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
    mulR_bijective.sum_comp (Φ true), mulF_bijective.sum_comp (Φ false)]
  ring

/-! ### Terms in time, for any observable -/

/-- The term in time at the cell `u` of `y`: `Θ y u - Θ (life y) u`. -/
noncomputable def timeObs (Θ : Config → ℤ × ℤ → ℝ) (y : Config) (u : ℤ × ℤ) : ℝ := Θ y u - Θ (life y) u

/-- The term in time sums to `0` over the generations of an oscillator, at every cell of every image. -/
theorem sum_timeObs_generations (Θ : Config → ℤ × ℤ → ℝ) (p : ℕ) (x : Config) (hx : life^[p] x = x)
    (s : Bool × Bool × Bool) (u : ℤ × ℤ) : ∑ t ∈ range p, timeObs Θ (life^[t] x ∘ lmap s) u = 0 := by
  have h : ∀ t : ℕ, timeObs Θ (life^[t] x ∘ lmap s) u =
      Θ (life^[t] x ∘ lmap s) u - Θ (life^[t + 1] x ∘ lmap s) u := by
    intro t
    unfold timeObs
    rw [life_lmap, Function.iterate_succ_apply']
  rw [Finset.sum_congr rfl fun t _ => h t, Finset.sum_range_sub' (fun t => Θ (life^[t] x ∘ lmap s) u), hx]
  simp

/-- The whole cell term of a marked strip programme. -/
noncomputable def markedAt (K : Bool → Config → ℤ × ℤ → ℝ) (Θ : Config → ℤ × ℤ → ℝ) (y : Config) (u : ℤ × ℤ) : ℝ :=
  cplObs K y u + timeObs Θ y u

/-- It sums to `0` over the generations and the eight images. -/
theorem sum_marked_images (K : Bool → Config → ℤ × ℤ → ℝ) (Θ : Config → ℤ × ℤ → ℝ) (p : ℕ) (x : Config)
    (hx : life^[p] x = x) (v : ℤ × ℤ) (n : ℕ) :
    ∑ t ∈ range p, ∑ s : Bool × Bool × Bool, ∑ u ∈ _root_.box (lcorner s v n) n, markedAt K Θ (life^[t] x ∘ lmap s) u = 0 := by
  simp only [markedAt, sum_add_distrib, sum_cplObs_images, zero_add]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun u _ => sum_timeObs_generations Θ p x hx s u

/-- **Density of every oscillator from marked strips.**  If each image of each generation has strip potentials (width `w`, level `C`,
bounded by `M`) for its excess plus the coupling of any observables plus a term in time, the phase-averaged density is eventually at most
`1/2 + C/(2w) + ε`. -/
theorem density_of_marked_strips (p : ℕ) (hp : 0 < p) (x : Config) (hx : life^[p] x = x)
    (K : Bool → Config → ℤ × ℤ → ℝ) (Θ : Config → ℤ × ℤ → ℝ)
    (w : ℕ) (hw : 0 < w) (C M B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ t s u, (StripBound.excess (life^[t] x ∘ lmap s) u : ℝ) + markedAt K Θ (life^[t] x ∘ lmap s) u ≤ B)
    (P : ℕ → (Bool × Bool × Bool) → ℤ → ℤ → ℝ) (hP : ∀ t s a i, |P t s a i| ≤ M)
    (hrow : ∀ t s a i, ∑ j ∈ Ico a (a + (w : ℤ)),
      ((StripBound.excess (life^[t] x ∘ lmap s) (j, i) : ℝ) + markedAt K Θ (life^[t] x ∘ lmap s) (j, i)) ≤
        P t s a (i + 1) - P t s a i + C) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ 1 / 2 + C / (2 * w) + ε :=
  density_of_timed_strips p hp x hx (markedAt K Θ) (sum_marked_images K Θ p x hx) w hw C M B hB hf P hP hrow

/-! ### From one inequality a step to the density -/

/-- Telescoping: if every term from `n0` on is at most `η + V (n + 1) - V n`, and the earlier ones at most `B`, the sum of `w` terms is
at most `η w` plus the change of `V` and a constant. -/
theorem sum_steps (f V : ℕ → ℝ) (η B : ℝ) (n0 : ℕ) (hB : ∀ n, f n ≤ B)
    (h : ∀ n, n0 ≤ n → f n - η ≤ V (n + 1) - V n) (w : ℕ) (hw : n0 ≤ w) :
    ∑ n ∈ range w, f n ≤ V w - V n0 + η * w + n0 * (B - η) := by
  induction w, hw using Nat.le_induction with
  | base =>
    have h1 : ∑ n ∈ range n0, f n ≤ ∑ _n ∈ range n0, B := sum_le_sum fun n _ => hB n
    simp only [sum_const, card_range, nsmul_eq_mul] at h1
    linarith
  | succ w hw ih =>
    rw [sum_range_succ]
    have := h w hw
    push_cast
    linarith

theorem sum_Ico_range (g : ℤ → ℝ) (a : ℤ) (w : ℕ) : ∑ j ∈ Ico a (a + (w : ℤ)), g j = ∑ n ∈ range w, g (a + n) := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [sum_range_succ, ← ih]
    have h : Ico a (a + ((w + 1 : ℕ) : ℤ)) = insert (a + (w : ℤ)) (Ico a (a + (w : ℤ))) := by
      ext j; simp only [mem_Ico, mem_insert]; push_cast; omega
    rw [h, sum_insert (by simp), add_comm]

/-- **Density of every oscillator from one inequality a step.**  `U y a i n` is a potential of the row pair `(i - 1, i)` of `y` after `n`
columns from column `a` on, at most `B` a column; `h y a i n` a bounded potential of the strip.  If from column `n0` on every cell of
every image of every generation satisfies
`excess + c - η ≤ (change of U of the lower pair) - (change of U of the upper pair) + h n - h (n + 1)`, `c` any cell term that sums to 0,
then the density is eventually at most `1/2 + η/2 + ε`.  How `U` and `h` are read from the word of a row pair (a table, silent steps,
a look ahead at the marks) does not matter. -/
theorem density_of_steps (p : ℕ) (hp : 0 < p) (x : Config) (hx : life^[p] x = x) (c : Config → ℤ × ℤ → ℝ)
    (hc : ∀ v n, ∑ t ∈ range p, ∑ s : Bool × Bool × Bool, ∑ u ∈ _root_.box (lcorner s v n) n, c (life^[t] x ∘ lmap s) u = 0)
    (η B M : ℝ) (n0 : ℕ)
    (U h : Config → ℤ → ℤ → ℕ → ℝ) (hU : ∀ y a i n, |U y a i n| ≤ n * B) (hh : ∀ y a i n, |h y a i n| ≤ M)
    (hf : ∀ t s u, (StripBound.excess (life^[t] x ∘ lmap s) u : ℝ) + c (life^[t] x ∘ lmap s) u ≤ B)
    (hstep : ∀ t s a i (n : ℕ), n0 ≤ n →
      (StripBound.excess (life^[t] x ∘ lmap s) (a + n, i) : ℝ) + c (life^[t] x ∘ lmap s) (a + n, i) - η ≤
        (U (life^[t] x ∘ lmap s) a (i + 1) (n + 1) - U (life^[t] x ∘ lmap s) a (i + 1) n) -
          (U (life^[t] x ∘ lmap s) a i (n + 1) - U (life^[t] x ∘ lmap s) a i n) +
          (h (life^[t] x ∘ lmap s) a i n - h (life^[t] x ∘ lmap s) a i (n + 1))) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ, phaseAvgDensity x p v n ≤ 1 / 2 + η / 2 + ε := by
  intro ε hε
  have hB : 0 ≤ B := by
    have := le_trans (abs_nonneg _) (hU x 0 0 1); simpa using this
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hh x 0 0 0)
  -- the constant that the ends of a strip cost
  set C : ℝ := n0 * (2 * B) + 2 * M + n0 * (B + |η|) with hC
  have hC0 : 0 ≤ C := by positivity
  obtain ⟨w, hw⟩ := exists_nat_gt (C / ε)
  set W : ℕ := w + n0 + 1 with hW
  have hWpos : (0 : ℝ) < W := by rw [hW]; positivity
  have hWw : (w : ℝ) ≤ W := by rw [hW]; push_cast; linarith [(Nat.cast_nonneg n0 : (0 : ℝ) ≤ n0)]
  obtain ⟨N, hN⟩ := density_of_timed_strips p hp x hx c hc W (by omega) (C + η * W) (W * B) B hB hf
    (fun t s a i => U (life^[t] x ∘ lmap s) a i W) (fun t s a i => hU _ a i W)
    (fun t s a i => by
      set y : Config := life^[t] x ∘ lmap s with hy
      rw [sum_Ico_range (fun j => (StripBound.excess y (j, i) : ℝ) + c y (j, i)) a W]
      have hs := sum_steps (fun n => (StripBound.excess y (a + (n : ℤ), i) : ℝ) + c y (a + (n : ℤ), i))
        (fun n => U y a (i + 1) n - U y a i n - h y a i n) η B n0 (fun n => hf t s _)
        (fun n hn => by have := hstep t s a i n hn; simp only [← hy] at this ⊢; linarith) W (by omega)
      refine hs.trans ?_
      have u1 := abs_le.mp (hU y a (i + 1) n0); have u2 := abs_le.mp (hU y a i n0)
      have h1 := abs_le.mp (hh y a i n0); have h2 := abs_le.mp (hh y a i W)
      have e : (n0 : ℝ) * (B - η) ≤ n0 * (B + |η|) :=
        mul_le_mul_of_nonneg_left (by linarith [neg_abs_le η]) (Nat.cast_nonneg _)
      rw [hC]
      linarith [u1.1, u1.2, u2.1, u2.2, h1.1, h1.2, h2.1, h2.2])
    (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn v => (hN n hn v).trans ?_⟩
  have hsplit : (C + η * W) / (2 * (W : ℝ)) = C / (2 * W) + η / 2 := by field_simp
  have hsmall : C / (2 * (W : ℝ)) ≤ ε / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have := (div_lt_iff₀ hε).mp hw
    nlinarith
  rw [hsplit]
  linarith

/-- The same with the coupling of any observables and a term in time. -/
theorem density_of_step_bounds (p : ℕ) (hp : 0 < p) (x : Config) (hx : life^[p] x = x)
    (K : Bool → Config → ℤ × ℤ → ℝ) (Θ : Config → ℤ × ℤ → ℝ) (η B M : ℝ) (n0 : ℕ)
    (U h : Config → ℤ → ℤ → ℕ → ℝ) (hU : ∀ y a i n, |U y a i n| ≤ n * B) (hh : ∀ y a i n, |h y a i n| ≤ M)
    (hf : ∀ t s u, (StripBound.excess (life^[t] x ∘ lmap s) u : ℝ) + markedAt K Θ (life^[t] x ∘ lmap s) u ≤ B)
    (hstep : ∀ t s a i (n : ℕ), n0 ≤ n →
      (StripBound.excess (life^[t] x ∘ lmap s) (a + n, i) : ℝ) + markedAt K Θ (life^[t] x ∘ lmap s) (a + n, i) - η ≤
        (U (life^[t] x ∘ lmap s) a (i + 1) (n + 1) - U (life^[t] x ∘ lmap s) a (i + 1) n) -
          (U (life^[t] x ∘ lmap s) a i (n + 1) - U (life^[t] x ∘ lmap s) a i n) +
          (h (life^[t] x ∘ lmap s) a i n - h (life^[t] x ∘ lmap s) a i (n + 1))) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ, phaseAvgDensity x p v n ≤ 1 / 2 + η / 2 + ε :=
  density_of_steps p hp x hx (markedAt K Θ) (sum_marked_images K Θ p x hx) η B M n0 U h hU hh hf hstep

/-! ### A block function that sums to 0 over the eight images -/

/-- Any cell term whose values at the eight images of a cell sum to 0 sums to 0 over every box. -/
theorem sum_images_of_zero (x : Config) (f : Config → ℤ × ℤ → ℝ)
    (hf : ∀ q, ∑ s : Bool × Bool × Bool, f (x ∘ lmap s) (lmap (linv s) q) = 0) (v : ℤ × ℤ) (n : ℕ) :
    ∑ s : Bool × Bool × Bool, ∑ u ∈ _root_.box (lcorner s v n) n, f (x ∘ lmap s) u = 0 := by
  have h : ∀ s : Bool × Bool × Bool, ∑ u ∈ _root_.box (lcorner s v n) n, f (x ∘ lmap s) u =
      ∑ q ∈ _root_.box v n, f (x ∘ lmap s) (lmap (linv s) q) := by
    intro s
    have h := sum_box_lmap s v n (fun q => f (x ∘ lmap s) (lmap (linv s) q))
    simpa only [linv_lmap] using h
  rw [Finset.sum_congr rfl fun s _ => h s, Finset.sum_comm]
  exact Finset.sum_eq_zero fun q _ => hf q

/-- A block term `f` that sums to 0 over the eight images of every cell, plus a term in time, sums to 0 over the generations and images
of an oscillator.  This is the form in which a certificate states its `f` (no generators, no rotated blocks). -/
theorem sum_blockterm_images (f Θ : Config → ℤ × ℤ → ℝ) (p : ℕ) (x : Config)
    (hf : ∀ t q, ∑ s : Bool × Bool × Bool, f (life^[t] x ∘ lmap s) (lmap (linv s) q) = 0) (hx : life^[p] x = x) (v : ℤ × ℤ) (n : ℕ) :
    ∑ t ∈ range p, ∑ s : Bool × Bool × Bool, ∑ u ∈ _root_.box (lcorner s v n) n,
      (f (life^[t] x ∘ lmap s) u + timeObs Θ (life^[t] x ∘ lmap s) u) = 0 := by
  simp only [sum_add_distrib]
  rw [Finset.sum_eq_zero fun t _ => sum_images_of_zero _ f (hf t) v n, zero_add, Finset.sum_comm]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun u _ => sum_timeObs_generations Θ p x hx s u

/-! ### The blocks that a marked strip shows -/

/-- The `3 × 3` blocks of two generations at the cell `u`. -/
def B32 (y : Config) (u : ℤ × ℤ) : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) := (B3 y u, B3 (life y) u)

/-- The `3 × 3` blocks of three generations at the cell `u`. -/
def B33 (y : Config) (u : ℤ × ℤ) : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) := (B3 y u, B3 (life y) u, B3 (life (life y)) u)

/-- The term in time of a function of the blocks of `(y, life y)` is read off the blocks of three generations. -/
theorem timeObs_B32 (Θ : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) → ℝ) (y : Config) (u : ℤ × ℤ) :
    timeObs (fun z q => Θ (B32 z q)) y u = Θ ((B33 y u).1, (B33 y u).2.1) - Θ ((B33 y u).2.1, (B33 y u).2.2) := rfl

end StripRegular
