import GolDensity.TwistedP2Core

/-!
# Symmetries of the grid

Life commutes with the reflection `(i, j) ↦ (i, -j)` and the transposition `(i, j) ↦ (j, i)`, and
these maps send boxes to boxes.  So a density bound for the oscillators invariant under a
translation `s` transfers to the oscillators invariant under the image of `s`
(`DensBound2.flipY`, `DensBound2.swapXY`), and one certificate covers a translation together with
its reflections and transpositions.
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

/-- A bound for the translation `s` gives the same bound for the reflected translation. -/
theorem DensBound2.flipY {s : ℤ × ℤ} {c : ℝ} (h : DensBound2 s c) : DensBound2 (_root_.flipY s) c := by
  intro x hx hsx ε hε
  have hx' : life^[2] (x ∘ _root_.flipY) = x ∘ _root_.flipY := by
    rw [iterate_life_comp _ flipY_add offsetList_flipY, hx]
  have hsx' : ∀ w, (x ∘ _root_.flipY) (w + s) = (x ∘ _root_.flipY) w := by
    intro w
    simp only [Function.comp_apply, flipY_add]
    exact hsx _
  obtain ⟨N, hN⟩ := h _ hx' hsx' ε hε
  refine ⟨N, fun n hn v => ?_⟩
  have hv := hN n hn (v.1, -v.2 - n + 1)
  have heq : ∀ t, (liveCount (life^[t] (x ∘ _root_.flipY)) (box (v.1, -v.2 - n + 1) n) : ℝ) =
      liveCount (life^[t] x) (box v n) := by
    intro t
    rw [iterate_life_comp _ flipY_add offsetList_flipY, liveCount_flipY]
    rw [show ((v.1, -(v.1, -v.2 - (n : ℤ) + 1).2 - n + 1) : ℤ × ℤ) = v from
      Prod.ext rfl (by simp only; ring)]
  unfold phaseAvgDensity at hv ⊢
  simp only [heq] at hv
  exact hv

/-- A bound for the translation `s` gives the same bound for the transposed translation. -/
theorem DensBound2.swapXY {s : ℤ × ℤ} {c : ℝ} (h : DensBound2 s c) : DensBound2 (_root_.swapXY s) c := by
  intro x hx hsx ε hε
  have hx' : life^[2] (x ∘ _root_.swapXY) = x ∘ _root_.swapXY := by
    rw [iterate_life_comp _ swapXY_add offsetList_swapXY, hx]
  have hsx' : ∀ w, (x ∘ _root_.swapXY) (w + s) = (x ∘ _root_.swapXY) w := by
    intro w
    simp only [Function.comp_apply, swapXY_add]
    exact hsx _
  obtain ⟨N, hN⟩ := h _ hx' hsx' ε hε
  refine ⟨N, fun n hn v => ?_⟩
  have hv := hN n hn (v.2, v.1)
  have heq : ∀ t, (liveCount (life^[t] (x ∘ _root_.swapXY)) (box (v.2, v.1) n) : ℝ) =
      liveCount (life^[t] x) (box v n) := by
    intro t
    rw [iterate_life_comp _ swapXY_add offsetList_swapXY, liveCount_swapXY]
  unfold phaseAvgDensity at hv ⊢
  simp only [heq] at hv
  exact hv
