import GolDensity.NatTable

/-!
# A faster table lookup for kernel computation ((L3))

The same chunked trees as `NatTable`, read by a cheaper walk.  `NTree.find` is defined by structural
recursion, which the kernel evaluates through `NTree.brecOn`, and it tests a bit of the chunk index at
every level.  `NTree.walk` uses the recursor `NTree.rec` directly and compares the index with the
half-size `m` (`Nat.ble`, one GMP-accelerated operation), subtracting `m` when it goes right.  On a
table of 2¹⁷ fields in 128 chunks (7 levels) a read costs 0.15 ms of kernel time against 0.45 ms
for `NTree.get` (2026-12-11).

The two walks agree on a full tree of depth `b + 1` and a chunk index below `2 ^ (b + 1)`, which is
how the exporter builds the trees; nothing in the proofs depends on it, since only the bound
`fget_lt` is used and the values are read by `decide +kernel`.  The compiled code (`implemented_by`)
is the structural walk.
-/

namespace NTree

/-- The structural twin of `walk`, for compiled code. -/
def walkImpl : NTree → ℕ → ℕ → ℕ
  | leaf n, _, _ => n
  | node l r, m, i => if m ≤ i then r.walkImpl (m / 2) (i - m) else l.walkImpl (m / 2) i

/-- The leaf of chunk index `i` when the root splits at `m` (a power of two): right iff `m ≤ i`. -/
@[implemented_by walkImpl]
def walk (t : NTree) : ℕ → ℕ → ℕ :=
  NTree.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun n _ _ => n)
    (fun _ _ fl fr m i => Bool.rec (fl (m / 2) i) (fr (m / 2) (i - m)) (Nat.ble m i)) t

/-- Field `i` of the table, as `get` (the root reads bit `b` of the chunk index), by `walk`. -/
def fget (t : NTree) (b cb W i : ℕ) : ℕ :=
  (t.walk (2 ^ b) (i >>> cb) >>> ((i % 2 ^ cb) * W)) % 2 ^ W

/-- A signed field: stored with offset `2 ^ (W - 1)`. -/
def fgetZ (t : NTree) (b cb W i : ℕ) : ℤ := (t.fget b cb W i : ℤ) - 2 ^ (W - 1)

theorem fget_lt (t : NTree) (b cb W i : ℕ) : t.fget b cb W i < 2 ^ W :=
  Nat.mod_lt _ (Nat.two_pow_pos W)

theorem fgetZ_abs (t : NTree) (b cb W i : ℕ) (hW : 1 ≤ W) :
    |(t.fgetZ b cb W i : ℝ)| ≤ 2 ^ (W - 1) := by
  have h := t.fget_lt b cb W i
  have e : (2 : ℕ) ^ W = 2 * 2 ^ (W - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [e] at h
  have h' : ((t.fget b cb W i : ℕ) : ℝ) < 2 * 2 ^ (W - 1) := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ ((t.fget b cb W i : ℕ) : ℝ) := Nat.cast_nonneg _
  unfold fgetZ
  push_cast
  rw [abs_le]
  constructor <;> linarith

/-- Bits `s, …, s + w - 1` of `x`: a field of a packed record.  Several fields of one table entry
read the same `fget` term, so the kernel walks the tree once for all of them (its `whnf` cache). -/
def fld (x s w : ℕ) : ℕ := (x >>> s) % 2 ^ w

/-- A signed field, stored with offset `2 ^ (w - 1)`. -/
def fldZ (x s w : ℕ) : ℤ := (fld x s w : ℤ) - 2 ^ (w - 1)

theorem fldZ_abs (x s w : ℕ) (hw : 1 ≤ w) : |(fldZ x s w : ℝ)| ≤ 2 ^ (w - 1) := by
  have h : fld x s w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
  have e : (2 : ℕ) ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [e] at h
  have h' : ((fld x s w : ℕ) : ℝ) < 2 * 2 ^ (w - 1) := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ ((fld x s w : ℕ) : ℝ) := Nat.cast_nonneg _
  unfold fldZ
  push_cast
  rw [abs_le]
  constructor <;> linarith

end NTree
