import GolDensity.StripTimed

/-!
# Strip certificates with a third generation (2026-12-27)

The last step from strips to density (`density_of_timed_strips`) accepts any cell term whose sum over the generations and the eight
images of an oscillator vanishes.  `StripTimed` uses the coupling of the windows `(y, life y)` and a function of the blocks of `y`.
Here the terms may read any number of generations:

* `cplObs`: the coupling over the symmetry group for *any* observable `K : Config → ℤ × ℤ → ℝ`, `sum_cplObs_images`;
* `timeObs`: `Θ y u - Θ (life y) u` for any observable `Θ`, `sum_timeObs_generations`;
* `density_of_marked_strips`: the density bound for every oscillator from strip potentials for the excess plus such terms.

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

/-! ### The blocks that a marked strip shows -/

/-- The `3 × 3` blocks of two generations at the cell `u`. -/
def B32 (y : Config) (u : ℤ × ℤ) : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) := (B3 y u, B3 (life y) u)

/-- The `3 × 3` blocks of three generations at the cell `u`. -/
def B33 (y : Config) (u : ℤ × ℤ) : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) := (B3 y u, B3 (life y) u, B3 (life (life y)) u)

/-- The term in time of a function of the blocks of `(y, life y)` is read off the blocks of three generations. -/
theorem timeObs_B32 (Θ : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) → ℝ) (y : Config) (u : ℤ × ℤ) :
    timeObs (fun z q => Θ (B32 z q)) y u = Θ ((B33 y u).1, (B33 y u).2.1) - Θ ((B33 y u).2.1, (B33 y u).2.2) := rfl

end StripRegular
