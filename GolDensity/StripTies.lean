import GolDensity.StripMarked

/-!
# Ties on four columns (2026-12-29)

A step of a marked strip that reads the column `c` after `a', a, b` shows `(y, life y)` on four columns.  Two more terms can be put on it
without another row (`search/marked_lp.py`, `FourTies`):

* `Ψ` of `y` on the four columns and `life y` on the first three, at one generation against the next: a term in time (`timeObs`), for which
  `sum_timeObs_generations` is enough;
* `g` of `(y, life y)` on the four columns, odd under the mirror image.  The mirror image of a window of four columns around the cell `u` is a window
  around the cell *beside* the image of `u`, so the terms of a cell and of its image do not cancel.  Half of the term at `u` and half of the one at
  the cell before do (`halfShift_flip`, `sum_halfShift_images`), and the difference telescopes along the strip: it goes into the potential
  (`density_of_steps_odd`).
-/

open Finset

namespace StripRegular

/-- A cell term that reads a window whose centre lies between `u` and the next cell, and that changes its sign under the column flip. -/
def OddUnderFlip (m : Config → ℤ × ℤ → ℝ) : Prop :=
  ∀ (y : Config) (u : ℤ × ℤ), m (y ∘ lmap sF) (-u.1 - 1, u.2) = -m y u

/-- Half of the term at `u`, half of the one at the cell before. -/
noncomputable def halfShift (m : Config → ℤ × ℤ → ℝ) (y : Config) (u : ℤ × ℤ) : ℝ := (m y u + m y (u.1 - 1, u.2)) / 2

theorem halfShift_flip (m : Config → ℤ × ℤ → ℝ) (hm : OddUnderFlip m) (y : Config) (u : ℤ × ℤ) :
    halfShift m (y ∘ lmap sF) (lmap (linv sF) u) = -halfShift m y u := by
  have e : lmap (linv sF) u = (-u.1, u.2) := by simp [lmap, linv, sF]
  have h1 := hm y u
  have h2 := hm y (u.1 - 1, u.2)
  have e2 : (-(u.1 - 1) - 1 : ℤ) = -u.1 := by ring
  simp only [e2] at h2
  rw [e]
  unfold halfShift
  simp only
  rw [h1, h2]
  ring

/-- The halves sum to `0` over the eight images of every cell. -/
theorem sum_halfShift_images (m : Config → ℤ × ℤ → ℝ) (hm : OddUnderFlip m) (x : Config) (q : ℤ × ℤ) :
    ∑ s : Bool × Bool × Bool, halfShift m (x ∘ lmap s) (lmap (linv s) q) = 0 := by
  have h : ∀ s, halfShift m (x ∘ lmap (mulF s)) (lmap (linv (mulF s)) q) = -halfShift m (x ∘ lmap s) (lmap (linv s) q) := by
    intro s
    have eF : x ∘ lmap (mulF s) = (x ∘ lmap s) ∘ lmap sF := by
      funext u; simp only [Function.comp, lmap_mulF]
    rw [eF, linv_mulF, halfShift_flip m hm]
  have h2 := mulF_bijective.sum_comp (fun s => halfShift m (x ∘ lmap s) (lmap (linv s) q))
  simp only [h, sum_neg_distrib] at h2
  linarith

/-- **Density from one inequality a step, with a term that is odd under the mirror image.**  As `density_of_steps`, with a bounded term `m` beside `c`. -/
theorem density_of_steps_odd (p : ℕ) (hp : 0 < p) (x : Config) (hx : life^[p] x = x) (c m : Config → ℤ × ℤ → ℝ)
    (hc : ∀ v n, ∑ t ∈ range p, ∑ s : Bool × Bool × Bool, ∑ u ∈ _root_.box (lcorner s v n) n, c (life^[t] x ∘ lmap s) u = 0)
    (hm : OddUnderFlip m) (η B M L : ℝ) (hL : ∀ y u, |m y u| ≤ L) (n0 : ℕ)
    (U h : Config → ℤ → ℤ → ℕ → ℝ) (hU : ∀ y a i n, |U y a i n| ≤ n * B) (hh : ∀ y a i n, |h y a i n| ≤ M)
    (hf : ∀ t s u, (StripBound.excess (life^[t] x ∘ lmap s) u : ℝ) + c (life^[t] x ∘ lmap s) u ≤ B)
    (hstep : ∀ t s a i (n : ℕ), n0 ≤ n →
      (StripBound.excess (life^[t] x ∘ lmap s) (a + n, i) : ℝ) + (c (life^[t] x ∘ lmap s) (a + n, i) + m (life^[t] x ∘ lmap s) (a + n, i)) - η ≤
        (U (life^[t] x ∘ lmap s) a (i + 1) (n + 1) - U (life^[t] x ∘ lmap s) a (i + 1) n) -
          (U (life^[t] x ∘ lmap s) a i (n + 1) - U (life^[t] x ∘ lmap s) a i n) +
          (h (life^[t] x ∘ lmap s) a i n - h (life^[t] x ∘ lmap s) a i (n + 1))) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ, phaseAvgDensity x p v n ≤ 1 / 2 + η / 2 + ε := by
  have hL0 : 0 ≤ L := le_trans (abs_nonneg _) (hL x 0)
  refine density_of_steps p hp x hx (fun y u => c y u + halfShift m y u) ?_ η (B + L) (M + L) n0 U
    (fun y a i n => h y a i n + m y (a + n - 1, i) / 2) ?_ ?_ ?_ ?_
  · intro v n
    have h0 : ∀ t ∈ range p, ∑ s : Bool × Bool × Bool, ∑ u ∈ _root_.box (lcorner s v n) n,
        (c (life^[t] x ∘ lmap s) u + halfShift m (life^[t] x ∘ lmap s) u) =
        ∑ s : Bool × Bool × Bool, ∑ u ∈ _root_.box (lcorner s v n) n, c (life^[t] x ∘ lmap s) u := by
      intro t _
      simp only [sum_add_distrib]
      rw [sum_images_of_zero (life^[t] x) (halfShift m) (sum_halfShift_images m hm _) v n, add_zero]
    rw [sum_congr rfl h0, hc v n]
  · intro y a i n
    refine (hU y a i n).trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n))
  · intro y a i n
    have h1 := abs_le.mp (hh y a i n)
    have h2 := abs_le.mp (hL y (a + n - 1, i))
    exact abs_le.mpr ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  · intro t s u
    have h1 := hf t s u
    have h2 := abs_le.mp (hL (life^[t] x ∘ lmap s) u)
    have h3 := abs_le.mp (hL (life^[t] x ∘ lmap s) (u.1 - 1, u.2))
    show _ + (_ + halfShift m _ u) ≤ _
    unfold halfShift
    linarith [h2.2, h3.2]
  · intro t s a i n hn
    have h1 := hstep t s a i n hn
    have e : (a + ((n + 1 : ℕ) : ℤ) - 1 : ℤ) = a + n := by push_cast; ring
    simp only [halfShift, e]
    linarith

/-! ### The windows of four columns -/

/-- The letters of `y` (bits of `y` and of `life y` on three rows) at the columns `u - 1, u, u + 1, u + 2`. -/
def L4 (y : Config) (u : ℤ × ℤ) : ℕ × ℕ × ℕ × ℕ :=
  ((colCode y (u.1 - 1) u.2 : ℕ), (colCode y u.1 u.2 : ℕ), (colCode y (u.1 + 1) u.2 : ℕ), (colCode y (u.1 + 2) u.2 : ℕ))

/-- The letters of the mirror image. -/
theorem colCode_sF (y : Config) (j i : ℤ) : (colCode (y ∘ lmap sF) j i : ℕ) = (colCode y (-j) i : ℕ) := by
  have h : ∀ k : ℤ, lmap sF (j, k) = (-j, k) := by intro k; simp [lmap, sF]
  have h1 : ∀ k : ℤ, (y ∘ lmap sF) (j, k) = y (-j, k) := fun k => by rw [Function.comp, h]
  have h2 : ∀ k : ℤ, life (y ∘ lmap sF) (j, k) = life y (-j, k) := fun k => by rw [life_lmap, Function.comp, h]
  show (b2n ((y ∘ lmap sF) (j, i - 1)) + 2 * b2n ((y ∘ lmap sF) (j, i)) + 4 * b2n ((y ∘ lmap sF) (j, i + 1)) +
      8 * b2n (life (y ∘ lmap sF) (j, i - 1)) + 16 * b2n (life (y ∘ lmap sF) (j, i)) + 32 * b2n (life (y ∘ lmap sF) (j, i + 1))) =
    (b2n (y (-j, i - 1)) + 2 * b2n (y (-j, i)) + 4 * b2n (y (-j, i + 1)) +
      8 * b2n (life y (-j, i - 1)) + 16 * b2n (life y (-j, i)) + 32 * b2n (life y (-j, i + 1)))
  simp only [h1, h2]

/-- A function of four letters that changes its sign when they are read backwards is odd under the mirror image. -/
theorem oddUnderFlip_L4 (g : ℕ × ℕ × ℕ × ℕ → ℝ) (hg : ∀ a b c d, g (d, c, b, a) = -g (a, b, c, d)) :
    OddUnderFlip fun y u => g (L4 y u) := by
  intro y u
  have e1 : (-(-u.1 - 1 - 1) : ℤ) = u.1 + 2 := by ring
  have e2 : (-(-u.1 - 1) : ℤ) = u.1 + 1 := by ring
  have e3 : (-(-u.1 - 1 + 1) : ℤ) = u.1 := by ring
  have e4 : (-(-u.1 - 1 + 2) : ℤ) = u.1 - 1 := by ring
  simp only [L4, colCode_sF, e1, e2, e3, e4]
  exact hg _ _ _ _

/-- `y` on four columns and `life y` on the first three of them: what `Ψ` reads. -/
def L43 (y : Config) (u : ℤ × ℤ) : (ℕ × ℕ × ℕ) × ℕ :=
  (((colCode y (u.1 - 1) u.2 : ℕ), (colCode y u.1 u.2 : ℕ), (colCode y (u.1 + 1) u.2 : ℕ)), (colCode y (u.1 + 2) u.2 : ℕ) % 8)

/-- **Density with both ties on four columns**, from one inequality a step: a block term `f` that sums to 0 over the images, `Θ` and `Ψ` in time, `g` odd
under the mirror image. -/
theorem density_of_four_column_ties (p : ℕ) (hp : 0 < p) (x : Config) (hx : life^[p] x = x)
    (f Θ : Config → ℤ × ℤ → ℝ) (Ψ : (ℕ × ℕ × ℕ) × ℕ → ℝ) (g : ℕ × ℕ × ℕ × ℕ → ℝ)
    (hf0 : ∀ t q, ∑ s : Bool × Bool × Bool, f (life^[t] x ∘ lmap s) (lmap (linv s) q) = 0)
    (hg : ∀ a b c d, g (d, c, b, a) = -g (a, b, c, d))
    (η B M L : ℝ) (hL : ∀ y u, |g (L4 y u)| ≤ L) (n0 : ℕ)
    (U h : Config → ℤ → ℤ → ℕ → ℝ) (hU : ∀ y a i n, |U y a i n| ≤ n * B) (hh : ∀ y a i n, |h y a i n| ≤ M)
    (hf : ∀ t s u, (StripBound.excess (life^[t] x ∘ lmap s) u : ℝ) + (f (life^[t] x ∘ lmap s) u +
      timeObs (fun y u => Θ y u + Ψ (L43 y u)) (life^[t] x ∘ lmap s) u) ≤ B)
    (hstep : ∀ t s a i (n : ℕ), n0 ≤ n →
      (StripBound.excess (life^[t] x ∘ lmap s) (a + n, i) : ℝ) + ((f (life^[t] x ∘ lmap s) (a + n, i) +
          timeObs (fun y u => Θ y u + Ψ (L43 y u)) (life^[t] x ∘ lmap s) (a + n, i)) + g (L4 (life^[t] x ∘ lmap s) (a + n, i))) - η ≤
        (U (life^[t] x ∘ lmap s) a (i + 1) (n + 1) - U (life^[t] x ∘ lmap s) a (i + 1) n) -
          (U (life^[t] x ∘ lmap s) a i (n + 1) - U (life^[t] x ∘ lmap s) a i n) +
          (h (life^[t] x ∘ lmap s) a i n - h (life^[t] x ∘ lmap s) a i (n + 1))) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ, phaseAvgDensity x p v n ≤ 1 / 2 + η / 2 + ε :=
  density_of_steps_odd p hp x hx (fun y u => f y u + timeObs (fun y u => Θ y u + Ψ (L43 y u)) y u) (fun y u => g (L4 y u))
    (sum_blockterm_images f _ p x hf0 hx) (oddUnderFlip_L4 g hg) η B M L hL n0 U h hU hh hf hstep

end StripRegular

#print axioms StripRegular.density_of_four_column_ties
