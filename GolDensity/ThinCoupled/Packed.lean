import GolDensity.ThinCoupled.Defs

/-!
# Packed certificate tables (prefix tables with slot arrays)

A key is a digit string in row order (row 0 least significant).  A table maps the *prefix* (all
digits but the last) to a natural number that packs the values for every possible last digit, in
slots of 41 bits with offset `2^40` (`slotZ`).  A lookup is one tree search on the prefix and one
slot extraction; in a row-by-row enumeration the prefix search does not depend on the last row, so
the kernel shares it between the words that only differ in the last row.

`KN` is a binary search tree from keys to naturals (missing keys give `0`), `KNT` from keys to
`KN` sub-tables.
-/

namespace ThinCoupled

inductive KN where
  | nil : KN
  | node (k v : ℕ) (l r : KN) : KN

def KN.find : KN → ℕ → ℕ
  | .nil, _ => 0
  | .node k v l r, q => if q < k then l.find q else if k < q then r.find q else v

inductive KNT where
  | nil : KNT
  | node (k : ℕ) (t : KN) (l r : KNT) : KNT

def KNT.findT : KNT → ℕ → KN
  | .nil, _ => .nil
  | .node k t l r, q => if q < k then l.findT q else if k < q then r.findT q else t

/-- Slot `d` of a packed number: 41 bits with offset `2^40`. -/
def slotZ (p d : ℕ) : ℤ := ((p >>> (41 * d) % 2199023255552 : ℕ) : ℤ) - 1099511627776

/-- `two r 0`, `two r 1` and `pc r` by bit arithmetic. -/
def tL (r : ℕ) : ℕ := r % 2 + r / 2 % 2 * 2 + r / 8 % 2 * 4 + r / 16 % 2 * 8
def tR (r : ℕ) : ℕ := r / 2 % 2 + r / 4 % 2 * 2 + r / 16 % 2 * 4 + r / 32 % 2 * 8
def pcF (r : ℕ) : ℕ := r % 2 + r / 2 % 2 + r / 4 % 2 + r / 8 % 2 + r / 16 % 2 + r / 32 % 2

theorem two0_eq (r : ℕ) : two r 0 = tL r := by
  simp only [two, nb, tL]; norm_num; ring

theorem two1_eq (r : ℕ) : two r 1 = tR r := by
  simp only [two, nb, tR]; norm_num; ring

theorem pc_eq (r : ℕ) : pc r = pcF r := by
  simp only [pc, nb, pcF]; norm_num

theorem tL_lt (r : ℕ) : tL r < 16 := by unfold tL; omega
theorem tR_lt (r : ℕ) : tR r < 16 := by unfold tR; omega

/-- `f i` for every `i < n` (structural recursion). -/
def allB : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && allB n f

theorem allB_iff : ∀ (n : ℕ) (f : ℕ → Bool), allB n f = true ↔ ∀ i < n, f i = true
  | 0, f => by simp [allB]
  | n + 1, f => by
    rw [allB, Bool.and_eq_true, allB_iff n f]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact h2 i hi
      · exact h1
    · intro h
      exact ⟨h n (Nat.lt_succ_self n), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

theorem imp_bool_iff' (b : Bool) (p : Prop) : (b = true → p) ↔ (b = false ∨ p) := by
  cases b <;> simp

end ThinCoupled

namespace ThinCoupled

/-- Binary search tree from keys to lists (successor lists of row pairs). -/
inductive KL where
  | nil : KL
  | node (k : ℕ) (v : List ℕ) (l r : KL) : KL

def KL.find : KL → ℕ → List ℕ
  | .nil, _ => []
  | .node k v l r, q => if q < k then l.find q else if k < q then r.find q else v

end ThinCoupled
