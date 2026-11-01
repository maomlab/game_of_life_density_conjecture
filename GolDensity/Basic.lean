import GolDensity.Defs

/-!
# Basic lemmas about the fixed definitions
-/

open Finset

/-- The eight Moore offsets as an explicit list. -/
def offsetList : List (ℤ × ℤ) :=
  [(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (1, 0), (1, 1)]

theorem offsets_eq : offsets = offsetList.toFinset := by decide

theorem offsetList_nodup : offsetList.Nodup := by decide

/-- Indicator of a boolean as a number. -/
def bit (b : Bool) : ℕ := if b then 1 else 0

theorem liveNeighbors_eq (x : Config) (v : ℤ × ℤ) :
    liveNeighbors x v = (offsetList.map (fun d => bit (x (v + d)))).sum := by
  unfold liveNeighbors bit
  rw [Finset.card_filter, offsets_eq, List.sum_toFinset _ offsetList_nodup]

/-- The Life rule as a function of the current state and the neighbour count. -/
def lifeRule (alive : Bool) (k : ℕ) : Bool :=
  if alive then (k == 2 || k == 3) else k == 3

theorem life_apply (x : Config) (v : ℤ × ℤ) :
    life x v = lifeRule (x v) (liveNeighbors x v) := rfl

theorem sum_Ico_int {M : Type*} [AddCommMonoid M] (g : ℤ → M) (a : ℤ) (n : ℕ) :
    ∑ i ∈ Ico a (a + n), g i = ∑ k ∈ range n, g (a + k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, Nat.cast_succ, ← add_assoc,
      ← Finset.sum_Ico_add_eq_sum_Ico_add_one (by omega)]

/-- Live cells in a box, as a double sum over offsets. -/
theorem liveCount_box (x : Config) (v : ℤ × ℤ) (n : ℕ) :
    (liveCount x (_root_.box v n) : ℝ) =
      ∑ i ∈ range n, ∑ j ∈ range n, (if x (v.1 + i, v.2 + j) then (1 : ℝ) else 0) := by
  unfold liveCount _root_.box
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_product, sum_Ico_int]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [sum_Ico_int]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs <;> simp
