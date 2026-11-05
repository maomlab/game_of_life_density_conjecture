import GolDensity.Basic

/-!
# Bitsliced kernel checks

A bitmask with `2^n` bits holds one boolean per *slot* `s < 2^n`.  The Lean kernel evaluates
`Nat.land`, `Nat.lor`, `Nat.xor` and the shifts on literals with GMP, so one operation on such
masks performs the same boolean operation in all `2^n` slots at once.  This file gives the masks
used by the bitsliced certificate checks and the lemmas that read them slot by slot through
`Nat.testBit`:

* `ones n`: every slot set;
* `vmask n i`: slot `s` holds bit `i` of `s` (the input variable `i`);
* `rep x m k`: the `m`-bit table `x` repeated `2^k` times;
* `smear y k`: every set bit of `y` widened to the `2^k` bits above it.

All definitions use shifts rather than powers, so that the kernel never has to evaluate a huge
exponent.
-/

namespace Bitslice

/-- All `2^n` slots set. -/
def ones (n : ℕ) : ℕ := (1 <<< (1 <<< n)) - 1

/-- Slot `s < 2^n` holds bit `i` of `s`. -/
def vmask : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, i =>
    if i < n then vmask n i ||| (vmask n i <<< (1 <<< n))
    else if i = n then ((1 <<< (1 <<< n)) - 1) <<< (1 <<< n) else 0

/-- The table `x` (of `m` bits) repeated `2^k` times with period `m`. -/
def rep (x m : ℕ) : ℕ → ℕ
  | 0 => x
  | k + 1 => rep x m k ||| (rep x m k <<< (m * (1 <<< k)))

/-- Every set bit of `y` widened to the `2^k` bits starting at it. -/
def smear (y : ℕ) : ℕ → ℕ
  | 0 => y
  | k + 1 => smear y k ||| (smear y k <<< (1 <<< k))

theorem testBit_ones {n s : ℕ} (hs : s < 2 ^ n) : (ones n).testBit s = true := by
  simp [ones, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, hs]

/-- A number below `2^m` has no bit at or above `m`. -/
theorem testBit_of_lt {x m s : ℕ} (hx : x < 2 ^ m) (hs : m ≤ s) : x.testBit s = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hs))

/-- `x ||| (y <<< m)` with `x < 2^m` reads `x` below `m` and `y` from `m` on. -/
theorem testBit_or_shiftLeft {x y m : ℕ} (hx : x < 2 ^ m) (s : ℕ) :
    (x ||| (y <<< m)).testBit s = if s < m then x.testBit s else y.testBit (s - m) := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  split_ifs with h
  · simp [show ¬ (s ≥ m) by omega]
  · have h0 : x.testBit s = false := testBit_of_lt hx (by omega)
    simp [h0, show s ≥ m by omega]

/-- Doubling: `x ||| (x <<< m)` with `x < 2^m` is below `2^(2m)`. -/
theorem or_shiftLeft_lt {x m : ℕ} (hx : x < 2 ^ m) : x ||| (x <<< m) < 2 ^ (2 * m) := by
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  have h0 : x.testBit (j - m) = false := testBit_of_lt hx (by omega)
  simp [testBit_or_shiftLeft hx, show ¬ j < m by omega, h0]

theorem vmask_lt : ∀ n i, vmask n i < 2 ^ 2 ^ n
  | 0, _ => by simp [vmask]
  | n + 1, i => by
    have ih := vmask_lt n i
    have e : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
    simp only [vmask, Nat.one_shiftLeft]
    split_ifs
    · rw [e]; exact or_shiftLeft_lt ih
    · apply Nat.lt_pow_two_of_testBit
      intro j hj
      rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      right; omega
    · positivity

/-- **Input masks.**  Slot `s < 2^n` of `vmask n i` holds bit `i` of `s`. -/
theorem testBit_vmask : ∀ (n i s : ℕ), s < 2 ^ n → (vmask n i).testBit s = s.testBit i
  | 0, i, s, hs => by
    have : s = 0 := by simpa using hs
    subst this; simp [vmask]
  | n + 1, i, s, hs => by
    have ih := testBit_vmask n i
    simp only [vmask, Nat.one_shiftLeft]
    split_ifs with h1 h2
    · rw [testBit_or_shiftLeft (vmask_lt n i)]
      split_ifs with h3
      · exact ih s h3
      · have hs' : s - 2 ^ n < 2 ^ n := by rw [pow_succ] at hs; omega
        rw [ih _ hs']
        have : s = 2 ^ n + (s - 2 ^ n) := by omega
        conv_rhs => rw [this, Nat.testBit_two_pow_add_gt h1]
    · subst h2
      rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
      by_cases h3 : 2 ^ i ≤ s
      · have hs' : s - 2 ^ i < 2 ^ i := by rw [pow_succ] at hs; omega
        have : s = 2 ^ i + (s - 2 ^ i) := by omega
        rw [this, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hs']
        simp [hs']
      · simp [show ¬ (s ≥ 2 ^ i) by omega, Nat.testBit_lt_two_pow (show s < 2 ^ i by omega)]
    · rw [Nat.zero_testBit]
      exact (testBit_of_lt hs (by omega)).symm

theorem rep_lt {x m : ℕ} (hx : x < 2 ^ m) : ∀ k, rep x m k < 2 ^ (m * 2 ^ k)
  | 0 => by simpa [rep] using hx
  | k + 1 => by
    have e : m * 2 ^ (k + 1) = 2 * (m * 2 ^ k) := by rw [pow_succ]; ring
    simp only [rep, Nat.one_shiftLeft]
    rw [e]
    exact or_shiftLeft_lt (rep_lt hx k)

/-- **Repetition.**  `rep x m k` reads `x` periodically on its first `m * 2^k` slots. -/
theorem testBit_rep {x m : ℕ} (hx : x < 2 ^ m) (hm : 0 < m) :
    ∀ k s, (rep x m k).testBit s = (decide (s < m * 2 ^ k) && x.testBit (s % m))
  | 0, s => by
    simp only [rep, pow_zero, mul_one]
    by_cases h : s < m
    · simp [h, Nat.mod_eq_of_lt h]
    · have h0 : x.testBit s = false := testBit_of_lt hx (by omega)
      simp [h, h0]
  | k + 1, s => by
    have ih := testBit_rep hx hm k
    simp only [rep, Nat.one_shiftLeft]
    rw [testBit_or_shiftLeft (rep_lt hx k)]
    have e : m * 2 ^ (k + 1) = 2 * (m * 2 ^ k) := by rw [pow_succ]; ring
    rw [e]
    split_ifs with h
    · rw [ih]; simp [h, show s < 2 * (m * 2 ^ k) by omega]
    · rw [ih, Nat.sub_mul_mod (by omega)]
      congr 1
      simp only [decide_eq_decide]; omega

/-- **Smearing.**  If the set bits of `y` sit at multiples of `W = 2^C`, then after `k ≤ C`
doublings slot `W q + r` (`r < W`) reads bit `W q` of `y` when `r < 2^k`. -/
theorem testBit_smear {y C : ℕ}
    (hy : ∀ q r, 0 < r → r < 2 ^ C → y.testBit (2 ^ C * q + r) = false) :
    ∀ k, k ≤ C → ∀ q r, r < 2 ^ C →
      (smear y k).testBit (2 ^ C * q + r) = (decide (r < 2 ^ k) && y.testBit (2 ^ C * q))
  | 0, _, q, r, hr => by
    simp only [smear, pow_zero]
    rcases Nat.eq_zero_or_pos r with rfl | h
    · simp
    · simp [hy q r h hr, show ¬ r < 1 by omega]
  | k + 1, hk, q, r, hr => by
    have ih := testBit_smear hy k (by omega)
    have hW : 2 ^ (k + 1) ≤ 2 ^ C := Nat.pow_le_pow_right (by norm_num) hk
    have e2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    simp only [smear, Nat.one_shiftLeft, Nat.testBit_or, Nat.testBit_shiftLeft]
    rw [ih q r hr]
    by_cases hr2 : 2 ^ k ≤ r
    · have hsub : 2 ^ C * q + r - 2 ^ k = 2 ^ C * q + (r - 2 ^ k) := by omega
      rw [hsub, ih q (r - 2 ^ k) (by omega)]
      simp only [show ¬ r < 2 ^ k by omega, decide_false, Bool.false_and, Bool.false_or,
        show 2 ^ C * q + r ≥ 2 ^ k by omega, decide_true, Bool.true_and]
      congr 1
      simp only [decide_eq_decide]; omega
    · rcases Nat.eq_zero_or_pos q with rfl | hq
      · simp [show ¬ r ≥ 2 ^ k by omega, show r < 2 ^ k by omega, show r < 2 ^ (k + 1) by omega]
      · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
        have hmul : 2 ^ C * (q' + 1) = 2 ^ C * q' + 2 ^ C := by ring
        have hsub : 2 ^ C * (q' + 1) + r - 2 ^ k = 2 ^ C * q' + (2 ^ C + r - 2 ^ k) := by omega
        rw [hsub, ih q' (2 ^ C + r - 2 ^ k) (by omega)]
        simp [show r < 2 ^ k by omega, show r < 2 ^ (k + 1) by omega,
          show ¬ (2 ^ C + r - 2 ^ k < 2 ^ k) by omega]

/-- Slot `s = 2^C R + L` of a mask over pairs `(L, R)` of `C`-bit numbers. -/
theorem testBit_slot {C L R : ℕ} (hL : L < 2 ^ C) (i : ℕ) :
    (2 ^ C * R + L).testBit i = if i < C then L.testBit i else R.testBit (i - C) :=
  Nat.testBit_two_pow_mul_add R hL i

/-- The row view of a table `t` over pairs `X + 2^C Y`: `h(L, M)` for all `L`, repeated over
`R`. -/
def amask (C t M : ℕ) : ℕ :=
  rep ((t >>> ((1 <<< C) * M)) &&& ((1 <<< (1 <<< C)) - 1)) (1 <<< C) C

/-- The column view: `h(M, R)` for all `R`, smeared over `L`. -/
def bmask (C t M : ℕ) : ℕ :=
  smear ((t >>> M) &&& rep 1 (1 <<< C) C) C

theorem testBit_amask {C L R : ℕ} (t M : ℕ) (hL : L < 2 ^ C) (hR : R < 2 ^ C) :
    (amask C t M).testBit (2 ^ C * R + L) = t.testBit (L + 2 ^ C * M) := by
  have hx : (t >>> (2 ^ C * M)) &&& (2 ^ 2 ^ C - 1) < 2 ^ 2 ^ C := by
    rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by positivity)
  simp only [amask, Nat.one_shiftLeft]
  rw [testBit_rep hx (by positivity), Nat.mul_add_mod, Nat.mod_eq_of_lt hL, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  have h1 : 2 ^ C * R + L < 2 ^ C * 2 ^ C := by nlinarith
  simp only [h1, hL, decide_true, Bool.true_and, Bool.and_true]
  rw [Nat.add_comm]

theorem testBit_one (i : ℕ) : (1 : ℕ).testBit i = decide (i = 0) := by
  have := @Nat.testBit_two_pow 0 i
  simpa [eq_comm] using this

theorem testBit_bmask {C L R : ℕ} (t M : ℕ) (hL : L < 2 ^ C) (hR : R < 2 ^ C) :
    (bmask C t M).testBit (2 ^ C * R + L) = t.testBit (M + 2 ^ C * R) := by
  have hW : 0 < 2 ^ C := by positivity
  have h1 : (1 : ℕ) < 2 ^ 2 ^ C := Nat.one_lt_two_pow (by positivity)
  have hrep : ∀ q r, r < 2 ^ C → (rep 1 (2 ^ C) C).testBit (2 ^ C * q + r) =
      (decide (2 ^ C * q + r < 2 ^ C * 2 ^ C) && decide (r = 0)) := by
    intro q r hr
    rw [testBit_rep h1 hW, Nat.mul_add_mod, Nat.mod_eq_of_lt hr, testBit_one]
  simp only [bmask, Nat.one_shiftLeft]
  have hy : ∀ q r, 0 < r → r < 2 ^ C →
      ((t >>> M) &&& rep 1 (2 ^ C) C).testBit (2 ^ C * q + r) = false := by
    intro q r hr0 hr
    rw [Nat.testBit_and, hrep q r hr]
    simp [show r ≠ 0 by omega]
  rw [testBit_smear hy C le_rfl R L hL, Nat.testBit_and, Nat.testBit_shiftRight]
  have := hrep R 0 hW
  rw [add_zero] at this
  rw [this]
  have h2 : 2 ^ C * R < 2 ^ C * 2 ^ C := Nat.mul_lt_mul_of_pos_left hR hW
  simp [hL, h2]

/-! ## The Life rule as a gate circuit -/

/-- Sum bit and carry of a full adder, on masks and on booleans. -/
def faS (a b c : ℕ) : ℕ := a ^^^ b ^^^ c
def faC (a b c : ℕ) : ℕ := (a &&& b) ||| (c &&& (a ^^^ b))
def faSB (a b c : Bool) : Bool := (a ^^ b) ^^ c
def faCB (a b c : Bool) : Bool := (a && b) || (c && (a ^^ b))

/-- The next state of a cell with state `a` and neighbours `n0, …, n7`: the neighbour count
modulo 8 by carry-save adders (`s0 + 2 s1 + 4 s2`), live iff the count is 2 or 3 and `s0 || a`.
`on` is the all-ones mask (for the negation). -/
def lifeN (on a n0 n1 n2 n3 n4 n5 n6 n7 : ℕ) : ℕ :=
  let a0 := faS n0 n1 n2
  let a1 := faC n0 n1 n2
  let b0 := faS n3 n4 n5
  let b1 := faC n3 n4 n5
  let c0 := n6 ^^^ n7
  let c1 := n6 &&& n7
  let d1 := faC a0 b0 c0
  let e1 := faS a1 b1 c1
  let e2 := faC a1 b1 c1
  (e1 ^^^ d1) &&& ((e2 ^^^ (e1 &&& d1)) ^^^ on) &&& (faS a0 b0 c0 ||| a)

def lifeB (a n0 n1 n2 n3 n4 n5 n6 n7 : Bool) : Bool :=
  let a0 := faSB n0 n1 n2
  let a1 := faCB n0 n1 n2
  let b0 := faSB n3 n4 n5
  let b1 := faCB n3 n4 n5
  let c0 := n6 ^^ n7
  let c1 := n6 && n7
  let d1 := faCB a0 b0 c0
  let e1 := faSB a1 b1 c1
  let e2 := faCB a1 b1 c1
  (e1 ^^ d1) && !(e2 ^^ (e1 && d1)) && (faSB a0 b0 c0 || a)

/-- At least four of five inputs (bit 2 of their sum). -/
def ge4N (v0 v1 v2 v3 v4 : ℕ) : ℕ := faC (faC v0 v1 v2) (v3 &&& v4) (faS v0 v1 v2 &&& (v3 ^^^ v4))
def ge4B (v0 v1 v2 v3 v4 : Bool) : Bool :=
  faCB (faCB v0 v1 v2) (v3 && v4) (faSB v0 v1 v2 && (v3 ^^ v4))

theorem lifeB_spec : ∀ a n0 n1 n2 n3 n4 n5 n6 n7 : Bool,
    lifeB a n0 n1 n2 n3 n4 n5 n6 n7 =
      lifeRule a (bit n0 + bit n1 + bit n2 + bit n3 + bit n4 + bit n5 + bit n6 + bit n7) := by
  decide

theorem ge4B_spec : ∀ v0 v1 v2 v3 v4 : Bool,
    ge4B v0 v1 v2 v3 v4 = decide (4 ≤ bit v0 + bit v1 + bit v2 + bit v3 + bit v4) := by
  decide

theorem testBit_lifeN {on s : ℕ} (hon : on.testBit s = true) (a n0 n1 n2 n3 n4 n5 n6 n7 : ℕ) :
    (lifeN on a n0 n1 n2 n3 n4 n5 n6 n7).testBit s =
      lifeB (a.testBit s) (n0.testBit s) (n1.testBit s) (n2.testBit s) (n3.testBit s)
        (n4.testBit s) (n5.testBit s) (n6.testBit s) (n7.testBit s) := by
  simp only [lifeN, lifeB, faS, faC, faSB, faCB, Nat.testBit_and, Nat.testBit_or,
    Nat.testBit_xor, hon, Bool.xor_true]

theorem testBit_ge4N (s v0 v1 v2 v3 v4 : ℕ) :
    (ge4N v0 v1 v2 v3 v4).testBit s =
      ge4B (v0.testBit s) (v1.testBit s) (v2.testBit s) (v3.testBit s) (v4.testBit s) := by
  simp only [ge4N, ge4B, faS, faC, faSB, faCB, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]

/-! ## Column triples -/

/-- Bit `(q, t)` (row `q < p`, generation `t < 2`) of a column of `2p` bits. -/
def cb (X q t : ℕ) : Bool := X.testBit (2 * q + t)

/-- The constraints at row `r`, generation `t` of the column triple `(L, M, R)` (rows taken
modulo `p`): Life takes the middle cell to its state in generation `1 - t`, and a side cell that
is live in generation `1 - t` has at most three live neighbours among the five it sees. -/
def cellOK (p L M R r t : ℕ) : Bool :=
  let up := (r + p - 1) % p
  let dn := (r + 1) % p
  let u := 1 - t
  !((lifeRule (cb M r t) (bit (cb L up t) + bit (cb L r t) + bit (cb L dn t) + bit (cb M up t) +
        bit (cb M dn t) + bit (cb R up t) + bit (cb R r t) + bit (cb R dn t)) ^^ cb M r u) ||
    (cb L r u && decide (4 ≤ bit (cb L up t) + bit (cb L dn t) + bit (cb M up t) +
        bit (cb M r t) + bit (cb M dn t))) ||
    (cb R r u && decide (4 ≤ bit (cb R up t) + bit (cb R dn t) + bit (cb M up t) +
        bit (cb M r t) + bit (cb M dn t))))

/-- A valid edge of the column graph for vertical period `p`. -/
def edgeOK (p L M R : ℕ) : Bool :=
  (List.range p).all fun r => cellOK p L M R r 0 && cellOK p L M R r 1

/-- Input masks over the slots `2^(2p) R + L`: the left column, the middle column `M`
(constant), the right column. -/
def inL (p : ℕ) : List ℕ := (List.range (2 * p)).map fun k => vmask (4 * p) k
def inR (p : ℕ) : List ℕ := (List.range (2 * p)).map fun k => vmask (4 * p) (2 * p + k)
def inM (p on M : ℕ) : List ℕ := (List.range (2 * p)).map fun k => if M.testBit k then on else 0

/-- The slots where `cellOK` fails. -/
def cellBad (p on : ℕ) (Ls Ms Rs : List ℕ) (r t : ℕ) : ℕ :=
  let up := (r + p - 1) % p
  let dn := (r + 1) % p
  let u := 1 - t
  let L := fun q t' => Ls.getD (2 * q + t') 0
  let M := fun q t' => Ms.getD (2 * q + t') 0
  let R := fun q t' => Rs.getD (2 * q + t') 0
  ((lifeN on (M r t) (L up t) (L r t) (L dn t) (M up t) (M dn t) (R up t) (R r t) (R dn t)) ^^^
      M r u) |||
    (L r u &&& ge4N (L up t) (L dn t) (M up t) (M r t) (M dn t)) |||
    (R r u &&& ge4N (R up t) (R dn t) (M up t) (M r t) (M dn t))

def orAll : List ℕ → ℕ
  | [] => 0
  | x :: l => x ||| orAll l

/-- The slots `(L, R)` for which `(L, M, R)` is not a valid edge.  The input lists are bound
once, so that the kernel evaluates each input mask once. -/
def bad (p on M : ℕ) : ℕ :=
  let Ls := inL p
  let Ms := inM p on M
  let Rs := inR p
  orAll ((List.range p).map fun r => cellBad p on Ls Ms Rs r 0 ||| cellBad p on Ls Ms Rs r 1)

theorem testBit_orAll (s : ℕ) : ∀ l : List ℕ, (orAll l).testBit s = l.any (·.testBit s)
  | [] => by simp [orAll]
  | x :: l => by simp [orAll, Nat.testBit_or, testBit_orAll s l]

theorem testBit_inM {p on M k s : ℕ} (hon : on.testBit s = true) (hk : k < 2 * p) :
    ((inM p on M).getD k 0).testBit s = M.testBit k := by
  simp only [inM, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
    Option.map_some, Option.getD_some]
  cases M.testBit k <;> simp [hon]

theorem any_eq_not_all {α : Type} (f g : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, g x = !f x) → l.any g = !l.all f
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.any_cons, List.all_cons, Bool.not_and]
    rw [h a (by simp), any_eq_not_all f g l (fun x hx => h x (by simp [hx]))]

section slot
variable {p L R : ℕ} (hL : L < 2 ^ (2 * p)) (hR : R < 2 ^ (2 * p))
include hL hR

theorem slot_lt : 2 ^ (2 * p) * R + L < 2 ^ (4 * p) := by
  have : 2 ^ (4 * p) = 2 ^ (2 * p) * 2 ^ (2 * p) := by rw [← pow_add]; ring_nf
  rw [this]; nlinarith

theorem testBit_inL {k : ℕ} (hk : k < 2 * p) :
    ((inL p).getD k 0).testBit (2 ^ (2 * p) * R + L) = L.testBit k := by
  simp only [inL, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
    Option.map_some, Option.getD_some]
  rw [testBit_vmask _ _ _ (slot_lt hL hR), testBit_slot hL]
  simp [hk]

theorem testBit_inR {k : ℕ} (hk : k < 2 * p) :
    ((inR p).getD k 0).testBit (2 ^ (2 * p) * R + L) = R.testBit k := by
  simp only [inR, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
    Option.map_some, Option.getD_some]
  rw [testBit_vmask _ _ _ (slot_lt hL hR), testBit_slot hL]
  simp only [show ¬ (2 * p + k < 2 * p) by omega, ↓reduceIte]
  congr 1; omega

theorem testBit_cellBad {on M r t : ℕ} (hp : 0 < p)
    (hon : on.testBit (2 ^ (2 * p) * R + L) = true) (hr : r < p) (ht : t < 2) :
    (cellBad p on (inL p) (inM p on M) (inR p) r t).testBit (2 ^ (2 * p) * R + L) =
      !cellOK p L M R r t := by
  have hup : (r + p - 1) % p < p := Nat.mod_lt _ hp
  have hdn : (r + 1) % p < p := Nat.mod_lt _ hp
  have iL := fun q t' (hq : q < p) (ht' : t' < 2) => testBit_inL (k := 2 * q + t') hL hR (by omega)
  have iR := fun q t' (hq : q < p) (ht' : t' < 2) => testBit_inR (k := 2 * q + t') hL hR (by omega)
  have iM := fun q t' (hq : q < p) (ht' : t' < 2) => testBit_inM (p := p) (M := M) (k := 2 * q + t') hon (by omega)
  simp only [cellBad, cellOK, cb, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and,
    testBit_lifeN hon, testBit_ge4N, iL _ _ hup ht, iL _ _ hr ht, iL _ _ hdn ht,
    iL _ _ hr (show 1 - t < 2 by omega), iR _ _ hup ht, iR _ _ hr ht, iR _ _ hdn ht,
    iR _ _ hr (show 1 - t < 2 by omega), iM _ _ hup ht, iM _ _ hr ht, iM _ _ hdn ht,
    iM _ _ hr (show 1 - t < 2 by omega), lifeB_spec, ge4B_spec, Bool.not_not]
  rfl

/-- **The validity mask.**  Slot `2^(2p) R + L` of `bad p on M` is set iff `(L, M, R)` is not a
valid edge. -/
theorem testBit_bad {on M : ℕ} (hp : 0 < p) (hon : on.testBit (2 ^ (2 * p) * R + L) = true) :
    (bad p on M).testBit (2 ^ (2 * p) * R + L) = !edgeOK p L M R := by
  simp only [bad, testBit_orAll, List.any_map, edgeOK]
  apply any_eq_not_all
  intro r hr
  have hr' := List.mem_range.mp hr
  simp only [Function.comp, Nat.testBit_or, testBit_cellBad hL hR hp hon hr' (by norm_num : 0 < 2),
    testBit_cellBad hL hR hp hon hr' (by norm_num : 1 < 2), Bool.not_and]

end slot

/-! ## The potential and the check for one middle column -/

/-- Number of planes of `T` that contain the slot `q`. -/
def hcount (T : List ℕ) (q : ℕ) : ℕ := (T.map fun t => bit (t.testBit q)).sum

/-- The potential of the pair of columns `(X, Y)`: the number of threshold planes of `T` that
contain `X + 2^C Y`. -/
def hval (C : ℕ) (T : List ℕ) (X Y : ℕ) : ℕ := hcount T (X + 2 ^ C * Y)

/-- The threshold planes are nested: each one is contained in the previous one. -/
def nestedOK : List ℕ → Bool
  | a :: b :: l => Nat.beq (b &&& a) b && nestedOK (b :: l)
  | _ => true

/-- Number of live cells of a column, over both generations. -/
def liveBits (p M : ℕ) : ℕ := ((List.range (2 * p)).map fun k => bit (M.testBit k)).sum

/-- **The check for the middle column `M`.**  For every value `bb` that `h(M, R)` can take, no
valid edge `(L, M, R)` has `h(M, R) ≤ bb` and `h(L, M) ≥ bb + p + 1 - live(M)`; together these say
`live(M) + h(L, M) ≤ p + h(M, R)` on every valid edge. -/
def vchk (p : ℕ) (T : List ℕ) (M : ℕ) : Bool :=
  let C := 2 * p
  let on := ones (2 * C)
  let V := bad p on M ^^^ on
  let lv := liveBits p M
  (List.range (T.length + 1)).all fun bb =>
    let nB := bmask C (T.getD bb 0) M ^^^ on
    if bb + p + 1 ≤ lv then Nat.beq (V &&& nB) 0
    else if T.length + lv < bb + p + 1 then true
    else Nat.beq (V &&& nB &&& amask C (T.getD (bb + p - lv) 0) M) 0

theorem hcount_le (q : ℕ) : ∀ T : List ℕ, hcount T q ≤ T.length
  | [] => by simp [hcount]
  | t :: l => by
    have ih := hcount_le q l
    have hb : bit (t.testBit q) ≤ 1 := by unfold bit; split <;> omega
    simp only [hcount, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

theorem nestedOK_tail {a : ℕ} : ∀ {l : List ℕ}, nestedOK (a :: l) = true → nestedOK l = true
  | [], _ => rfl
  | b :: l, h => by
    simp only [nestedOK, Bool.and_eq_true] at h
    exact h.2

theorem nested_off {q : ℕ} : ∀ {a : ℕ} {l : List ℕ}, nestedOK (a :: l) = true →
    a.testBit q = false → ∀ t ∈ l, t.testBit q = false
  | _, [], _, _, t, ht => by simp at ht
  | a, b :: l, h, ha, t, ht => by
    simp only [nestedOK, Bool.and_eq_true] at h
    have hb : b.testBit q = false := by
      have e := congrArg (·.testBit q) (Nat.eq_of_beq_eq_true h.1)
      simp only [Nat.testBit_and, ha, Bool.and_false] at e
      exact e.symm
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hb
    · exact nested_off h.2 hb t ht

theorem hcount_eq_zero {q : ℕ} : ∀ {l : List ℕ}, (∀ t ∈ l, t.testBit q = false) → hcount l q = 0
  | [], _ => rfl
  | t :: l, h => by
    have h1 : t.testBit q = false := h t (by simp)
    have h2 := hcount_eq_zero (l := l) (fun x hx => h x (by simp [hx]))
    simp only [hcount] at h2 ⊢
    rw [List.map_cons, List.sum_cons, h1, h2]; rfl

theorem getD_off {q k : ℕ} {l : List ℕ} (h : ∀ t ∈ l, t.testBit q = false) :
    (l.getD k 0).testBit q = false := by
  rw [List.getD_eq_getElem?_getD]
  cases hk : l[k]? with
  | none => simp
  | some t => exact h t (List.mem_of_getElem? hk)

/-- With nested planes, the potential is at least `k + 1` iff plane `k` contains the slot. -/
theorem hcount_ge_iff {q : ℕ} : ∀ {T : List ℕ}, nestedOK T = true → ∀ k,
    k + 1 ≤ hcount T q ↔ (T.getD k 0).testBit q = true
  | [], _, k => by simp [hcount]
  | a :: l, hT, k => by
    have hl := nestedOK_tail hT
    have e : hcount (a :: l) q = bit (a.testBit q) + hcount l q := by simp [hcount]
    rw [e]
    cases ha : a.testBit q with
    | true =>
      cases k with
      | zero => simp [bit, ha]
      | succ k =>
        simp only [bit, ↓reduceIte, List.getD_cons_succ]
        rw [← hcount_ge_iff hl k]; omega
    | false =>
      have hoff := nested_off hT ha
      rw [hcount_eq_zero hoff]
      cases k with
      | zero => simp [bit, ha]
      | succ k =>
        have h0 := getD_off (k := k) hoff
        simp only [List.getD_cons_succ, h0]
        simp [bit]

/-- **Soundness of the check for one middle column.** -/
theorem vchk_sound {p : ℕ} (hp : 0 < p) {T : List ℕ} (hT : nestedOK T = true) {M : ℕ}
    (h : vchk p T M = true) {L R : ℕ} (hL : L < 2 ^ (2 * p)) (hR : R < 2 ^ (2 * p))
    (he : edgeOK p L M R = true) :
    liveBits p M + hval (2 * p) T L M ≤ p + hval (2 * p) T M R := by
  by_contra hlt
  have hlt : p + hval (2 * p) T M R < liveBits p M + hval (2 * p) T L M := by omega
  set s := 2 ^ (2 * p) * R + L with hs
  have hslot : s < 2 ^ (2 * (2 * p)) := by
    rw [show 2 * (2 * p) = 4 * p by ring]; exact slot_lt hL hR
  have hon : (ones (2 * (2 * p))).testBit s = true := testBit_ones hslot
  set hL' := hval (2 * p) T L M with hhL
  set hR' := hval (2 * p) T M R with hhR
  have hRle : hR' ≤ T.length := hcount_le _ _
  have hLle : hL' ≤ T.length := hcount_le _ _
  simp only [vchk, List.all_eq_true, List.mem_range] at h
  have hb := h hR' (by omega)
  have hV : ((bad p (ones (2 * (2 * p))) M) ^^^ ones (2 * (2 * p))).testBit s = true := by
    rw [Nat.testBit_xor, hon, hs, testBit_bad hL hR hp hon, he]; rfl
  have hB : (bmask (2 * p) (T.getD hR' 0) M ^^^ ones (2 * (2 * p))).testBit s = true := by
    rw [Nat.testBit_xor, hon, hs, testBit_bmask _ _ hL hR]
    have hoff : (T.getD hR' 0).testBit (M + 2 ^ (2 * p) * R) = false := by
      cases hx : (T.getD hR' 0).testBit (M + 2 ^ (2 * p) * R) with
      | false => rfl
      | true =>
        have h3 : hR' + 1 ≤ hcount T (M + 2 ^ (2 * p) * R) := (hcount_ge_iff hT hR').mpr hx
        change hR' + 1 ≤ hR' at h3
        omega
    rw [hoff]; rfl
  have zero_bit : ∀ x : ℕ, x.beq 0 = true → x.testBit s = true → False := by
    intro x hx hxs
    rw [Nat.eq_of_beq_eq_true hx, Nat.zero_testBit] at hxs
    exact Bool.false_ne_true hxs
  split_ifs at hb with h1 h2
  · exact zero_bit _ hb (by rw [Nat.testBit_and, hV, hB]; rfl)
  · omega
  · have hA : (amask (2 * p) (T.getD (hR' + p - liveBits p M) 0) M).testBit s = true := by
      rw [hs, testBit_amask _ _ hL hR, ← hcount_ge_iff hT]
      change _ ≤ hL'
      omega
    exact zero_bit _ hb (by rw [Nat.testBit_and, Nat.testBit_and, hV, hB, hA]; rfl)

/-! ## Assembling large literals

Lean parses a numeric literal in time quadratic in its length, so the large planes are written as
chunks and assembled in the kernel by a balanced merge.  No lemma about `assemble` is needed: the
checks below are about whatever number it produces. -/

/-- Merge neighbouring chunks of width `w`. -/
def pairUp (w : ℕ) : List ℕ → List ℕ
  | a :: b :: l => (a ||| (b <<< w)) :: pairUp w l
  | l => l

def assembleAux : ℕ → ℕ → List ℕ → ℕ
  | 0, _, l => l.headD 0
  | f + 1, w, l =>
    match l with
    | [] => 0
    | [a] => a
    | _ => assembleAux f (2 * w) (pairUp w l)

/-- The number whose chunks of `w` bits are the list `l`, low chunk first. -/
def assemble (w : ℕ) (l : List ℕ) : ℕ := assembleAux 64 w l

end Bitslice
