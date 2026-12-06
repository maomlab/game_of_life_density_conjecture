import Mathlib

/-!
# Chunked tables of natural numbers for kernel computation ((L3))

A large table of fixed-width fields is split into chunks (each chunk one natural number holding
`2 ^ cb` fields of `W` bits) placed at the leaves of a balanced binary tree.  A lookup walks the tree
by the bits of the chunk index and then extracts the field with a shift and a mask, so its cost in the
kernel (GMP-accelerated `Nat` operations) is proportional to the chunk size, not to the whole table.
Only the bound `NTree.get_lt` is needed in proofs; the values themselves are read by `decide +kernel`.
-/

/-- A binary tree with natural numbers at the leaves. -/
inductive NTree where
  | leaf (n : ℕ)
  | node (l r : NTree)

namespace NTree

/-- The leaf reached by the bits `b, b - 1, …` of `i` (`b` is the bit read at the root). -/
def find : NTree → ℕ → ℕ → ℕ
  | leaf n, _, _ => n
  | node l r, b, i => match i.testBit b with
    | true => r.find (b - 1) i
    | false => l.find (b - 1) i

/-- Field `i` of the table: chunk `i / 2 ^ cb` (tree root reading bit `b` of the chunk index), field
`i % 2 ^ cb` of `W` bits within it. -/
def get (t : NTree) (b cb W i : ℕ) : ℕ :=
  (t.find b (i >>> cb) >>> ((i % 2 ^ cb) * W)) % 2 ^ W

/-- A signed field: stored with offset `2 ^ (W - 1)`. -/
def getZ (t : NTree) (b cb W i : ℕ) : ℤ := (t.get b cb W i : ℤ) - 2 ^ (W - 1)

theorem get_lt (t : NTree) (b cb W i : ℕ) : t.get b cb W i < 2 ^ W :=
  Nat.mod_lt _ (Nat.two_pow_pos W)

theorem getZ_abs (t : NTree) (b cb W i : ℕ) (hW : 1 ≤ W) :
    |(t.getZ b cb W i : ℝ)| ≤ 2 ^ (W - 1) := by
  have h := t.get_lt b cb W i
  have e : (2 : ℕ) ^ W = 2 * 2 ^ (W - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [e] at h
  have h' : ((t.get b cb W i : ℕ) : ℝ) < 2 * 2 ^ (W - 1) := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ ((t.get b cb W i : ℕ) : ℝ) := Nat.cast_nonneg _
  unfold getZ
  push_cast
  rw [abs_le]
  constructor <;> linarith

end NTree
