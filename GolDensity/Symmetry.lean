import GolDensity.Basic

/-!
# Symmetries of the grid

Life commutes with the reflection `(i, j) ↦ (i, -j)` and the transposition `(i, j) ↦ (j, i)`, and
these maps send boxes to boxes, so the phase-averaged density of a reflected or transposed
configuration on a box is that of the original on another box (`phaseAvgDensity_comp_flipY`,
`phaseAvgDensity_comp_swapXY`).  Density bounds for the oscillators invariant under a translation
`s` therefore transfer to the image of `s` (`DensBound2.flipY` in `GolDensity/TwistedP2Core.lean`,
`DensBound.flipY` in `GolDensity/ShortPeriod17.lean`), and one certificate covers a translation
together with its reflections and transpositions.
-/

open Finset

/-- The reflection `(i, j) ↦ (i, -j)`. -/
def flipY (w : ℤ × ℤ) : ℤ × ℤ := (w.1, -w.2)

/-- The transposition `(i, j) ↦ (j, i)`. -/
def swapXY (w : ℤ × ℤ) : ℤ × ℤ := (w.2, w.1)

theorem flipY_add (v w : ℤ × ℤ) : flipY (v + w) = flipY v + flipY w := by
  simp only [flipY, Prod.fst_add, Prod.snd_add, neg_add, Prod.mk_add_mk]

theorem swapXY_add (v w : ℤ × ℤ) : swapXY (v + w) = swapXY v + swapXY w := by
  simp only [swapXY, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]

theorem flipY_flipY (w : ℤ × ℤ) : flipY (flipY w) = w := by simp [flipY]

theorem swapXY_swapXY (w : ℤ × ℤ) : swapXY (swapXY w) = w := by simp [swapXY]

theorem offsetList_flipY : (offsetList.map flipY).Perm offsetList := by decide

theorem offsetList_swapXY : (offsetList.map swapXY).Perm offsetList := by decide

/-- Life commutes with an additive map that permutes the neighbour offsets. -/
theorem life_comp (σ : ℤ × ℤ → ℤ × ℤ) (hadd : ∀ v w, σ (v + w) = σ v + σ w)
    (hperm : (offsetList.map σ).Perm offsetList) (x : Config) :
    life (x ∘ σ) = life x ∘ σ := by
  funext v
  simp only [Function.comp_apply, life_apply, liveNeighbors_eq, hadd]
  congr 1
  rw [← (hperm.map (fun d => bit (x (σ v + d)))).sum_eq, List.map_map]
  rfl

theorem iterate_life_comp (σ : ℤ × ℤ → ℤ × ℤ) (hadd : ∀ v w, σ (v + w) = σ v + σ w)
    (hperm : (offsetList.map σ).Perm offsetList) (x : Config) (t : ℕ) :
    life^[t] (x ∘ σ) = life^[t] x ∘ σ := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih, life_comp σ hadd hperm,
      Function.iterate_succ_apply']

theorem liveCount_flipY (y : Config) (v : ℤ × ℤ) (n : ℕ) :
    (liveCount (y ∘ flipY) (box v n) : ℝ) = liveCount y (box (v.1, -v.2 - n + 1) n) := by
  rw [liveCount_box, liveCount_box]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_range_reflect (fun j => (if y (v.1 + ↑i, -v.2 - ↑n + 1 + ↑j) then (1 : ℝ) else 0)) n]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  have h : -(v.2 + (j : ℤ)) = -v.2 - n + 1 + ((n - 1 - j : ℕ) : ℤ) := by omega
  simp only [Function.comp_apply, flipY, h]

theorem liveCount_swapXY (y : Config) (v : ℤ × ℤ) (n : ℕ) :
    (liveCount (y ∘ swapXY) (box v n) : ℝ) = liveCount y (box (v.2, v.1) n) := by
  rw [liveCount_box, liveCount_box, sum_comm]
  rfl

theorem phaseAvgDensity_comp_flipY (x : Config) (p : ℕ) (v : ℤ × ℤ) (n : ℕ) :
    phaseAvgDensity (x ∘ flipY) p (v.1, -v.2 - n + 1) n = phaseAvgDensity x p v n := by
  unfold phaseAvgDensity
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [iterate_life_comp _ flipY_add offsetList_flipY, liveCount_flipY]
  rw [show ((v.1, -(v.1, -v.2 - (n : ℤ) + 1).2 - n + 1) : ℤ × ℤ) = v from
    Prod.ext rfl (by simp only; ring)]

theorem phaseAvgDensity_comp_swapXY (x : Config) (p : ℕ) (v : ℤ × ℤ) (n : ℕ) :
    phaseAvgDensity (x ∘ swapXY) p (v.2, v.1) n = phaseAvgDensity x p v n := by
  unfold phaseAvgDensity
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [iterate_life_comp _ swapXY_add offsetList_swapXY, liveCount_swapXY]

theorem comp_flipY_shift (x : Config) (s : ℤ × ℤ) (hsx : ∀ w, x (w + flipY s) = x w) :
    ∀ w, (x ∘ flipY) (w + s) = (x ∘ flipY) w := by
  intro w
  simp only [Function.comp_apply, flipY_add]
  exact hsx _

theorem comp_swapXY_shift (x : Config) (s : ℤ × ℤ) (hsx : ∀ w, x (w + swapXY s) = x w) :
    ∀ w, (x ∘ swapXY) (w + s) = (x ∘ swapXY) w := by
  intro w
  simp only [Function.comp_apply, swapXY_add]
  exact hsx _
