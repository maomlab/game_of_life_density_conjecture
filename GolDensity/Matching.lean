import GolDensity.Bitslice
import GolDensity.Elkies

/-!
# A local matching rule for sets of maximum degree 3

If every live cell of a configuration has at most three live neighbours (Elkies' hypothesis; every
still life), the live cells inject into the dead cells, each live cell going to one of its eight
neighbours (`degree3_matching`, `stillLife_matching`).

The proof is a fractional matching given by a local rule.  A live cell splits four quarters among
its dead neighbours as a function of its own 3x3 neighbourhood (`amt`, tables `loT`, `hiT`); the
rule was found by linear programming (`gol_density.hall`).  Two finite facts are checked by the
kernel:

* every neighbourhood with at most three live neighbours sends exactly four quarters, and none to
  a live cell (`rule_sum`, `rule_dead`);
* in every 5x5 patch with a dead centre in which the live neighbours of the centre have at most
  three live neighbours, the centre receives at most four quarters (`patch_load_le`).  The 8 cells
  around the centre are fixed (256 cases) and the 16 outer cells are bitsliced: one computation on
  numbers of 2^16 bits per case.

Hall's theorem (Mathlib, for arbitrary index types) turns the fractional matching into an
injection.
-/

open Finset Bitslice

namespace Matching

/-! ## Bitsliced table lookup and threshold -/

/-- Value of a list of bits, the head most significant. -/
def bval : List Bool → ℕ
  | [] => 0
  | b :: bs => bit b * 2 ^ bs.length + bval bs

theorem bval_lt : ∀ bs : List Bool, bval bs < 2 ^ bs.length
  | [] => by simp [bval]
  | b :: bs => by
    have h1 := bval_lt bs
    have h2 : bit b * 2 ^ bs.length ≤ 2 ^ bs.length := by cases b <;> simp [bit]
    simp only [bval, List.length_cons, pow_succ]
    omega

/-- Table lookup.  Slot `s` of the result is bit `bval (inputs at s)` of `tbl`; inputs that are the
constants `0` or `on` select a half of the table without any work on masks. -/
def lut (on : ℕ) : List ℕ → ℕ → ℕ
  | [], tbl => if tbl.testBit 0 then on else 0
  | x :: xs, tbl =>
    if x = 0 then lut on xs (tbl % 2 ^ 2 ^ xs.length)
    else if x = on then lut on xs (tbl >>> 2 ^ xs.length)
    else (lut on xs (tbl % 2 ^ 2 ^ xs.length) &&& (on ^^^ x)) |||
      (lut on xs (tbl >>> 2 ^ xs.length) &&& x)

theorem testBit_lut {on s : ℕ} (hon : on.testBit s = true) :
    ∀ (xs : List ℕ) (tbl : ℕ),
      (lut on xs tbl).testBit s = tbl.testBit (bval (xs.map (·.testBit s)))
  | [], tbl => by
    simp only [lut, List.map_nil, bval]
    split_ifs with h
    · rw [hon, h]
    · rw [Nat.zero_testBit]
      simpa using h
  | x :: xs, tbl => by
    have hlt := bval_lt (xs.map (·.testBit s))
    rw [List.length_map] at hlt
    have ih0 := testBit_lut hon xs (tbl % 2 ^ 2 ^ xs.length)
    have ih1 := testBit_lut hon xs (tbl >>> 2 ^ xs.length)
    rw [Nat.testBit_mod_two_pow] at ih0
    rw [Nat.testBit_shiftRight] at ih1
    simp only [hlt, decide_true, Bool.true_and] at ih0
    simp only [lut, List.map_cons, bval, List.length_map]
    split_ifs with h0 h1
    · rw [ih0, h0, Nat.zero_testBit]
      simp [bit]
    · rw [ih1, h1, hon]
      simp [bit]
    · rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor, hon, ih0, ih1]
      cases x.testBit s <;> simp [bit]

/-- Slots where at least `j` of the masks are set. -/
def thr (on : ℕ) : List ℕ → ℕ → ℕ
  | _, 0 => on
  | [], _ + 1 => 0
  | b :: bs, j + 1 => thr on bs (j + 1) ||| (b &&& thr on bs j)

/-- Number of masks set at slot `s`. -/
def cnt (s : ℕ) (bs : List ℕ) : ℕ := (bs.map fun b => bit (b.testBit s)).sum

theorem cnt_cons (s b : ℕ) (bs : List ℕ) : cnt s (b :: bs) = bit (b.testBit s) + cnt s bs := rfl

theorem cnt_append (s : ℕ) (as bs : List ℕ) : cnt s (as ++ bs) = cnt s as + cnt s bs := by
  simp [cnt]

theorem testBit_thr {on s : ℕ} (hon : on.testBit s = true) :
    ∀ (bs : List ℕ) (j : ℕ), (thr on bs j).testBit s = true ↔ j ≤ cnt s bs
  | [], 0 => by simp [thr, hon]
  | _ :: _, 0 => by simp [thr, hon]
  | [], j + 1 => by simp [thr, cnt]
  | b :: bs, j + 1 => by
    rw [thr, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true,
      testBit_thr hon bs (j + 1), testBit_thr hon bs j, cnt_cons]
    cases b.testBit s
    · simp [bit]
    · simp [bit]
      omega

/-! ## The rule -/

/-- Truth tables of the rule: bit `p` of `loT[k]` says that a live cell with neighbourhood pattern
`p` sends one quarter in direction `k`; `hiT[k]`, two quarters. -/
def loT : List ℕ := [0x104000001040104114400000004010415440104114415041144,
  0x100000101000013110200010000000311000003131012031101,
  0x4000100040103040c000100040107040c0103040c0703040c,
  0x1000000130000000400040046000000040013003b00040054000400c5,
  0x100000004000000040000040e00000013000013730000041c0000048d,
  0x170000000001001700000000000117047f0000000017007700,
  0x1101702000000000000000001170210003f7701,
  0x170104177f01170000173f0000]

def hiT : List ℕ := [0x100000000000000040000404000,
  0x100000012000000120000001000000012000000000000000200100212,
  0x10000000000000004000000000000000000000000000000080800,
  0x10011001200200000000100000000001000010020002a,
  0x1000001030000020100000000000000000000122000002070,
  0x10100000000000000000000000000000002000000000000000800,
  0x1007900000000000000000000016b00000080,
  0x10100001000000000000000400000]

/-- Quarters sent in direction `k` by a live cell whose neighbour bits are `bs` (the neighbour in
direction 7 first). -/
def amt (bs : List Bool) (k : ℕ) : ℕ :=
  bit ((loT.getD k 0).testBit (bval bs) || (hiT.getD k 0).testBit (bval bs)) +
    bit ((hiT.getD k 0).testBit (bval bs))

/-- A neighbourhood with at most three live neighbours sends exactly four quarters. -/
theorem rule_sum : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
    bit b0 + bit b1 + bit b2 + bit b3 + bit b4 + bit b5 + bit b6 + bit b7 ≤ 3 →
      ((List.range 8).map (amt [b7, b6, b5, b4, b3, b2, b1, b0])).sum = 4 := by
  decide +kernel

/-- Nothing is sent to a live neighbour. -/
theorem rule_dead : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool, ∀ k < 8,
    [b0, b1, b2, b3, b4, b5, b6, b7].getD k false = true →
      amt [b7, b6, b5, b4, b3, b2, b1, b0] k = 0 := by
  decide +kernel

/-! ## The 5x5 patch

Cell `i = 5 a + b` of the patch is at offset `(a - 2, b - 2)` from the centre (cell 12).  A patch is
read through `g : ℕ → Bool`. -/

/-- Patch indices of the eight neighbours of the centre, in the order of `offsetList`. -/
def nbL : List ℕ := [6, 7, 8, 11, 13, 16, 17, 18]
def nbI (k : ℕ) : ℕ := nbL.getD k 0

/-- Neighbour `i` of the cell with patch index `c` has index `c - 6 + dlI i`. -/
def dlL : List ℕ := [0, 1, 2, 5, 7, 10, 11, 12]
def dlI (i : ℕ) : ℕ := dlL.getD i 0

/-- The eight neighbour bits of the patch cell `c`, direction 7 first. -/
def nbrs (g : ℕ → Bool) (c : ℕ) : List Bool :=
  ((List.range 8).reverse.map dlI).map fun t => g (c - 6 + t)

/-- Number of live neighbours of the patch cell `c`. -/
def deg (g : ℕ → Bool) (c : ℕ) : ℕ :=
  ((nbrs g c).map bit).sum

/-- Quarters received by the centre. -/
def loadB (g : ℕ → Bool) : ℕ :=
  ((List.range 8).map fun k => if g (nbI k) = true then amt (nbrs g (nbI k)) (7 - k) else 0).sum

/-! ### The bitsliced check: inner ring `I` fixed, the 16 outer cells in the slot index -/

/-- Kind of each patch cell: 0 the centre, `1 + k` the neighbour `k` of the centre, `9 + o` the
outer cell `o`. -/
def kindL : List ℕ :=
  [9, 10, 11, 12, 13, 14, 1, 2, 3, 15, 16, 4, 0, 5, 17, 18, 6, 7, 8, 19, 20, 21, 22, 23, 24]

/-- The patch with inner ring `I` (bit `k`: neighbour `k` of the centre), outer cells `s`, and a
dead centre. -/
def gB (I s i : ℕ) : Bool :=
  if kindL.getD i 0 = 0 then false
  else if kindL.getD i 0 < 9 then I.testBit (kindL.getD i 0 - 1)
  else s.testBit (kindL.getD i 0 - 9)

/-- The mask of patch cell `i` over the slots `s < 2^16`. -/
def pm (I i : ℕ) : ℕ :=
  if kindL.getD i 0 = 0 then 0
  else if kindL.getD i 0 < 9 then (if I.testBit (kindL.getD i 0 - 1) then ones 16 else 0)
  else vmask 16 (kindL.getD i 0 - 9)

theorem testBit_pm (I i : ℕ) {s : ℕ} (hs : s < 2 ^ 16) : (pm I i).testBit s = gB I s i := by
  unfold pm gB
  split_ifs with h0 h1 h2
  · exact Nat.zero_testBit s
  · rw [testBit_ones hs, h2]
  · rw [Nat.zero_testBit]
    simpa using h2
  · exact testBit_vmask 16 _ s hs

/-- Masks of the eight neighbours of the patch cell `c`, direction 7 first. -/
def xsOf (I c : ℕ) : List ℕ :=
  ((List.range 8).reverse.map dlI).map fun t => pm I (c - 6 + t)

theorem xsOf_testBit (I c : ℕ) {s : ℕ} (hs : s < 2 ^ 16) :
    (xsOf I c).map (·.testBit s) = nbrs (gB I s) c := by
  unfold xsOf nbrs
  rw [List.map_map]
  exact List.map_congr_left fun t _ => testBit_pm I _ hs

theorem cnt_xsOf (I c : ℕ) {s : ℕ} (hs : s < 2 ^ 16) : cnt s (xsOf I c) = deg (gB I s) c := by
  unfold cnt deg
  rw [← xsOf_testBit I c hs, List.map_map]
  rfl

/-- At least one quarter arrives from neighbour `k`. -/
def u1 (I k : ℕ) : ℕ :=
  pm I (nbI k) &&& (lut (ones 16) (xsOf I (nbI k)) (loT.getD (7 - k) 0) |||
    lut (ones 16) (xsOf I (nbI k)) (hiT.getD (7 - k) 0))

/-- Two quarters arrive from neighbour `k`. -/
def u2 (I k : ℕ) : ℕ :=
  pm I (nbI k) &&& lut (ones 16) (xsOf I (nbI k)) (hiT.getD (7 - k) 0)

/-- Neighbour `k` is live and has at least four live neighbours. -/
def badk (I k : ℕ) : ℕ := pm I (nbI k) &&& thr (ones 16) (xsOf I (nbI k)) 4

/-- Slots where the centre receives at least five quarters although no neighbour is bad. -/
def viol (I : ℕ) : ℕ :=
  thr (ones 16) ((List.range 8).map (u1 I) ++ (List.range 8).map (u2 I)) 5 &&&
    (ones 16 ^^^ orAll ((List.range 8).map (badk I)))

def chk (I : ℕ) : Bool := viol I == 0

theorem sum_map_bit_add (f1 f2 : ℕ → ℕ) (h : ℕ → ℕ) (l : List ℕ)
    (e : ∀ k ∈ l, f1 k + f2 k = h k) :
    (l.map f1).sum + (l.map f2).sum = (l.map h).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := e a (List.mem_cons_self ..)
    have := ih fun k hk => e k (List.mem_cons_of_mem _ hk)
    omega

/-- The load counted on the masks is the load of the patch. -/
theorem cnt_load (I : ℕ) {s : ℕ} (hs : s < 2 ^ 16) :
    cnt s ((List.range 8).map (u1 I) ++ (List.range 8).map (u2 I)) = loadB (gB I s) := by
  have hon := testBit_ones hs
  rw [cnt_append]
  unfold cnt loadB
  rw [List.map_map, List.map_map]
  refine sum_map_bit_add _ _ _ _ fun k _ => ?_
  simp only [Function.comp, u1, u2, Nat.testBit_and, Nat.testBit_or, testBit_pm I _ hs,
    testBit_lut hon, xsOf_testBit I _ hs, amt]
  cases gB I s (nbI k) <;> simp [bit]

/-- **The patch check**, from the kernel computation for the inner ring `I`. -/
theorem load_of_chk {I : ℕ} (hI : chk I = true) {s : ℕ} (hs : s < 2 ^ 16)
    (hdeg : ∀ k < 8, gB I s (nbI k) = true → deg (gB I s) (nbI k) ≤ 3) :
    loadB (gB I s) ≤ 4 := by
  have hon := testBit_ones hs
  have hv : (viol I).testBit s = false := by
    have : viol I = 0 := by simpa [chk] using hI
    rw [this, Nat.zero_testBit]
  have hbad : (orAll ((List.range 8).map (badk I))).testBit s = false := by
    rw [testBit_orAll, List.any_eq_false]
    intro m hm
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
    have hk8 : k < 8 := List.mem_range.mp hk
    rw [badk, Nat.testBit_and, testBit_pm I _ hs]
    by_cases hg : gB I s (nbI k) = true
    · have h3 := hdeg k hk8 hg
      have : ¬ (thr (ones 16) (xsOf I (nbI k)) 4).testBit s = true := by
        rw [testBit_thr hon, cnt_xsOf I _ hs]
        omega
      simp [this]
    · simp [hg]
  rw [viol, Nat.testBit_and, Nat.testBit_xor, hon, hbad] at hv
  have h5 : ¬ (thr (ones 16) ((List.range 8).map (u1 I) ++ (List.range 8).map (u2 I)) 5).testBit s
      = true := by simpa using hv
  rw [testBit_thr hon, cnt_load I hs] at h5
  omega

/-- `f (a + i)` for every `i < n`. -/
def allFrom (f : ℕ → Bool) (a : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => f (a + n) && allFrom f a n

theorem allFrom_iff (f : ℕ → Bool) (a : ℕ) :
    ∀ n, allFrom f a n = true ↔ ∀ i, a ≤ i → i < a + n → f i = true
  | 0 => by simp [allFrom]; intro i h1 h2; omega
  | n + 1 => by
    rw [allFrom, Bool.and_eq_true, allFrom_iff f a n]
    constructor
    · rintro ⟨h1, h2⟩ i hi1 hi2
      rcases Nat.lt_or_ge i (a + n) with h | h
      · exact h2 i hi1 h
      · have : i = a + n := by omega
        rw [this]; exact h1
    · intro h
      exact ⟨h _ (by omega) (by omega), fun i h1 h2 => h i h1 (by omega)⟩

theorem chk_000 : allFrom chk 0 16 = true := by decide +kernel
theorem chk_016 : allFrom chk 16 16 = true := by decide +kernel
theorem chk_032 : allFrom chk 32 16 = true := by decide +kernel
theorem chk_048 : allFrom chk 48 16 = true := by decide +kernel
theorem chk_064 : allFrom chk 64 16 = true := by decide +kernel
theorem chk_080 : allFrom chk 80 16 = true := by decide +kernel
theorem chk_096 : allFrom chk 96 16 = true := by decide +kernel
theorem chk_112 : allFrom chk 112 16 = true := by decide +kernel
theorem chk_128 : allFrom chk 128 16 = true := by decide +kernel
theorem chk_144 : allFrom chk 144 16 = true := by decide +kernel
theorem chk_160 : allFrom chk 160 16 = true := by decide +kernel
theorem chk_176 : allFrom chk 176 16 = true := by decide +kernel
theorem chk_192 : allFrom chk 192 16 = true := by decide +kernel
theorem chk_208 : allFrom chk 208 16 = true := by decide +kernel
theorem chk_224 : allFrom chk 224 16 = true := by decide +kernel
theorem chk_240 : allFrom chk 240 16 = true := by decide +kernel

theorem chk_all {I : ℕ} (hI : I < 256) : chk I = true := by
  have h := fun (a : ℕ) (c : allFrom chk a 16 = true) (h1 : a ≤ I) (h2 : I < a + 16) =>
    (allFrom_iff chk a 16).mp c I h1 h2
  rcases Nat.lt_or_ge I 128 with q | q
  · rcases Nat.lt_or_ge I 64 with q | q
    · rcases Nat.lt_or_ge I 32 with q | q
      · rcases Nat.lt_or_ge I 16 with q | q
        · exact h 0 chk_000 (by omega) (by omega)
        · exact h 16 chk_016 (by omega) (by omega)
      · rcases Nat.lt_or_ge I 48 with q | q
        · exact h 32 chk_032 (by omega) (by omega)
        · exact h 48 chk_048 (by omega) (by omega)
    · rcases Nat.lt_or_ge I 96 with q | q
      · rcases Nat.lt_or_ge I 80 with q | q
        · exact h 64 chk_064 (by omega) (by omega)
        · exact h 80 chk_080 (by omega) (by omega)
      · rcases Nat.lt_or_ge I 112 with q | q
        · exact h 96 chk_096 (by omega) (by omega)
        · exact h 112 chk_112 (by omega) (by omega)
  · rcases Nat.lt_or_ge I 192 with q | q
    · rcases Nat.lt_or_ge I 160 with q | q
      · rcases Nat.lt_or_ge I 144 with q | q
        · exact h 128 chk_128 (by omega) (by omega)
        · exact h 144 chk_144 (by omega) (by omega)
      · rcases Nat.lt_or_ge I 176 with q | q
        · exact h 160 chk_160 (by omega) (by omega)
        · exact h 176 chk_176 (by omega) (by omega)
    · rcases Nat.lt_or_ge I 224 with q | q
      · rcases Nat.lt_or_ge I 208 with q | q
        · exact h 192 chk_192 (by omega) (by omega)
        · exact h 208 chk_208 (by omega) (by omega)
      · rcases Nat.lt_or_ge I 240 with q | q
        · exact h 224 chk_224 (by omega) (by omega)
        · exact h 240 chk_240 (by omega) (by omega)

/-! ## From patches to configurations -/

/-- The patch reader with inner ring and outer cells taken from `g`. -/
def outL : List ℕ := [0, 1, 2, 3, 4, 5, 9, 10, 14, 15, 19, 20, 21, 22, 23, 24]
def Iof (g : ℕ → Bool) : ℕ := Nat.ofBits fun k : Fin 8 => g (nbI k.1)
def sof (g : ℕ → Bool) : ℕ := Nat.ofBits fun o : Fin 16 => g (outL.getD o.1 0)

theorem kind_centre : ∀ i < 25, kindL.getD i 0 = 0 → i = 12 := by decide
theorem kind_inner : ∀ i < 25, kindL.getD i 0 ≠ 0 → kindL.getD i 0 < 9 →
    kindL.getD i 0 - 1 < 8 ∧ nbI (kindL.getD i 0 - 1) = i := by decide
theorem kind_outer : ∀ i < 25, ¬ kindL.getD i 0 < 9 →
    kindL.getD i 0 - 9 < 16 ∧ outL.getD (kindL.getD i 0 - 9) 0 = i := by decide

theorem gB_of (g : ℕ → Bool) (h12 : g 12 = false) : ∀ i < 25, gB (Iof g) (sof g) i = g i := by
  intro i hi
  unfold gB
  split_ifs with h0 h1
  · rw [kind_centre i hi h0, h12]
  · obtain ⟨hlt, he⟩ := kind_inner i hi h0 h1
    rw [Iof, Nat.testBit_ofBits]
    simp only [hlt, ↓reduceDIte, he]
  · obtain ⟨hlt, he⟩ := kind_outer i hi h1
    rw [sof, Nat.testBit_ofBits]
    simp only [hlt, ↓reduceDIte, he]

theorem nb_lt : ∀ k < 8, nbI k < 25 := by decide
theorem idx_lt : ∀ k < 8, ∀ i < 8, nbI k - 6 + dlI i < 25 := by decide

theorem nbrs_congr {g g' : ℕ → Bool} (h : ∀ i < 25, g i = g' i) {k : ℕ} (hk : k < 8) :
    nbrs g (nbI k) = nbrs g' (nbI k) := by
  unfold nbrs
  refine List.map_congr_left fun t ht => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
  exact h _ (idx_lt k hk i (List.mem_range.mp (List.mem_reverse.mp hi)))

theorem loadB_congr {g g' : ℕ → Bool} (h : ∀ i < 25, g i = g' i) : loadB g = loadB g' := by
  unfold loadB
  congr 1
  refine List.map_congr_left fun k hk => ?_
  have hk8 := List.mem_range.mp hk
  rw [h _ (nb_lt k hk8), nbrs_congr h hk8]

/-- **The patch theorem.**  A dead centre whose live neighbours have at most three live neighbours
receives at most four quarters. -/
theorem loadB_le (g : ℕ → Bool) (h12 : g 12 = false)
    (hdeg : ∀ k < 8, g (nbI k) = true → deg g (nbI k) ≤ 3) : loadB g ≤ 4 := by
  have hg := gB_of g h12
  rw [← loadB_congr hg]
  refine load_of_chk (chk_all (Nat.ofBits_lt_two_pow _)) (Nat.ofBits_lt_two_pow _) fun k hk hl => ?_
  rw [hg _ (nb_lt k hk)] at hl
  have := hdeg k hk hl
  rwa [deg, nbrs_congr hg hk]

/-- Offset of the patch cell `i`. -/
def cell (i : ℕ) : ℤ × ℤ := (((i / 5 : ℕ) : ℤ) - 2, ((i % 5 : ℕ) : ℤ) - 2)

/-- The `k`-th neighbour offset, in the order of `offsetList`. -/
def dOf (k : ℕ) : ℤ × ℤ := offsetList.getD k (0, 0)

theorem offsetList_eq : offsetList = (List.range 8).map dOf := by decide
theorem cell_centre : cell 12 = 0 := by decide
theorem cell_nb : ∀ k < 8, cell (nbI k) = dOf k := by decide
theorem cell_nn : ∀ k < 8, ∀ i < 8, cell (nbI k - 6 + dlI i) = dOf k + dOf i := by decide
theorem dOf_neg : ∀ k < 8, dOf (7 - k) = -dOf k := by decide
theorem dOf_mem : ∀ k < 8, dOf k ∈ offsetList := by decide

theorem list_sum_range (f : ℕ → ℕ) : ∀ n, ((List.range n).map f).sum = ∑ k ∈ range n, f k
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, list_sum_range f n,
      Finset.sum_range_succ]
    simp

/-- The neighbour bits of `v`, direction 7 first. -/
def nbBits (x : Config) (v : ℤ × ℤ) : List Bool :=
  (List.range 8).reverse.map fun i => x (v + dOf i)

theorem nbBits_eq (x : Config) (v : ℤ × ℤ) :
    nbBits x v = [x (v + dOf 7), x (v + dOf 6), x (v + dOf 5), x (v + dOf 4), x (v + dOf 3),
      x (v + dOf 2), x (v + dOf 1), x (v + dOf 0)] := rfl

theorem liveNeighbors_dOf (x : Config) (v : ℤ × ℤ) :
    liveNeighbors x v = ∑ i ∈ range 8, bit (x (v + dOf i)) := by
  rw [liveNeighbors_eq, offsetList_eq, List.map_map, list_sum_range]
  rfl

/-- The patch around `w` in the configuration `x`. -/
def rd (x : Config) (w : ℤ × ℤ) (i : ℕ) : Bool := x (w + cell i)

theorem nbrs_rd (x : Config) (w : ℤ × ℤ) {k : ℕ} (hk : k < 8) :
    nbrs (rd x w) (nbI k) = nbBits x (w + dOf k) := by
  unfold nbrs nbBits rd
  rw [List.map_map]
  refine List.map_congr_left fun i hi => ?_
  have hi8 := List.mem_range.mp (List.mem_reverse.mp hi)
  simp only [Function.comp, cell_nn k hk i hi8, add_assoc]

theorem deg_rd (x : Config) (w : ℤ × ℤ) {k : ℕ} (hk : k < 8) :
    deg (rd x w) (nbI k) = liveNeighbors x (w + dOf k) := by
  rw [deg, nbrs_rd x w hk, liveNeighbors_dOf, ← list_sum_range, nbBits, List.map_map,
    List.map_reverse, List.sum_reverse]
  rfl

/-- **Load bound for configurations.**  If live cells have at most three live neighbours, a dead
cell receives at most four quarters. -/
theorem load_le (x : Config) (hx : ∀ v, x v = true → liveNeighbors x v ≤ 3) (w : ℤ × ℤ)
    (hw : x w = false) :
    ∑ k ∈ range 8, (if x (w + dOf k) = true then amt (nbBits x (w + dOf k)) (7 - k) else 0) ≤ 4 := by
  have h12 : rd x w 12 = false := by rw [rd, cell_centre, add_zero, hw]
  have h := loadB_le (rd x w) h12 fun k hk hl => by
    rw [deg_rd x w hk]
    rw [rd, cell_nb k hk] at hl
    exact hx _ hl
  rw [loadB, list_sum_range] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun k hk => ?_)) h
  have hk8 := Finset.mem_range.mp hk
  rw [nbrs_rd x w hk8, rd, cell_nb k hk8]

/-- A live cell with at most three live neighbours sends four quarters. -/
theorem amt_sum (x : Config) (u : ℤ × ℤ) (hu : liveNeighbors x u ≤ 3) :
    ∑ k ∈ range 8, amt (nbBits x u) k = 4 := by
  rw [liveNeighbors_dOf] at hu
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hu
  have h := rule_sum (x (u + dOf 0)) (x (u + dOf 1)) (x (u + dOf 2)) (x (u + dOf 3))
    (x (u + dOf 4)) (x (u + dOf 5)) (x (u + dOf 6)) (x (u + dOf 7)) hu
  rw [list_sum_range] at h
  rw [nbBits_eq]
  exact h

/-- Nothing is sent to a live neighbour. -/
theorem amt_dead (x : Config) (u : ℤ × ℤ) {k : ℕ} (hk : k < 8) (h : x (u + dOf k) = true) :
    amt (nbBits x u) k = 0 := by
  rw [nbBits_eq]
  refine rule_dead (x (u + dOf 0)) (x (u + dOf 1)) (x (u + dOf 2)) (x (u + dOf 3))
    (x (u + dOf 4)) (x (u + dOf 5)) (x (u + dOf 6)) (x (u + dOf 7)) k hk ?_
  interval_cases k <;> exact h

/-! ## Hall's condition and the matching -/

/-- The dead neighbours of `v`. -/
def deadNbrs (x : Config) (v : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  ((range 8).image fun k => v + dOf k).filter fun w => x w = false

theorem mem_deadNbrs {x : Config} {v w : ℤ × ℤ} :
    w ∈ deadNbrs x v ↔ (∃ k < 8, v + dOf k = w) ∧ x w = false := by
  simp [deadNbrs]

/-- Quarters that `u` sends to `w`. -/
def send (x : Config) (u w : ℤ × ℤ) : ℕ :=
  ∑ k ∈ range 8, if u + dOf k = w then amt (nbBits x u) k else 0

/-- **Hall's condition.**  A finite set of live cells has at least as many dead neighbours as
members. -/
theorem hall_core (x : Config) (hx : ∀ v, x v = true → liveNeighbors x v ≤ 3)
    (U : Finset (ℤ × ℤ)) (hU : ∀ u ∈ U, x u = true) :
    U.card ≤ (U.biUnion (deadNbrs x)).card := by
  have hA : ∀ u ∈ U, ∑ w ∈ U.biUnion (deadNbrs x), send x u w = 4 := by
    intro u hu
    unfold send
    rw [Finset.sum_comm, ← amt_sum x u (hx u (hU u hu))]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk8 := Finset.mem_range.mp hk
    rw [Finset.sum_ite_eq]
    split_ifs with hin
    · rfl
    · by_cases hx' : x (u + dOf k) = true
      · exact (amt_dead x u hk8 hx').symm
      · exact absurd (Finset.mem_biUnion.mpr ⟨u, hu, mem_deadNbrs.mpr ⟨⟨k, hk8, rfl⟩, by simpa using hx'⟩⟩) hin
  have hB : ∀ w ∈ U.biUnion (deadNbrs x), ∑ u ∈ U, send x u w ≤ 4 := by
    intro w hw
    obtain ⟨u0, _, hw0⟩ := Finset.mem_biUnion.mp hw
    have hxw : x w = false := (mem_deadNbrs.mp hw0).2
    unfold send
    rw [Finset.sum_comm]
    refine le_trans ?_ (load_le x hx w hxw)
    rw [← Finset.sum_range_reflect
      (fun k => if x (w + dOf k) = true then amt (nbBits x (w + dOf k)) (7 - k) else 0) 8]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk8 := Finset.mem_range.mp hk
    have e : ∀ u : ℤ × ℤ, (u + dOf k = w) = (u = w - dOf k) := fun u =>
      propext eq_sub_iff_add_eq.symm
    simp only [e]
    rw [Finset.sum_ite_eq' U (w - dOf k) fun u => amt (nbBits x u) k]
    have h1 : 8 - 1 - k = 7 - k := by omega
    have h2 : 7 - (7 - k) = k := by omega
    rw [h1, dOf_neg k hk8, ← sub_eq_add_neg, h2]
    split_ifs with ha hb
    · exact le_rfl
    · exact absurd (hU _ ha) hb
    · exact Nat.zero_le _
    · exact le_rfl
  have h4 : 4 * U.card ≤ 4 * (U.biUnion (deadNbrs x)).card := by
    calc 4 * U.card = ∑ _u ∈ U, 4 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ u ∈ U, ∑ w ∈ U.biUnion (deadNbrs x), send x u w :=
        Finset.sum_congr rfl fun u hu => (hA u hu).symm
      _ = ∑ w ∈ U.biUnion (deadNbrs x), ∑ u ∈ U, send x u w := Finset.sum_comm
      _ ≤ ∑ _w ∈ U.biUnion (deadNbrs x), 4 := Finset.sum_le_sum hB
      _ = 4 * (U.biUnion (deadNbrs x)).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega

end Matching

open Matching in
/-- **Matching for sets of maximum degree 3.**  If every live cell has at most three live
neighbours, the live cells inject into the dead cells, each live cell going to one of its eight
neighbours. -/
theorem degree3_matching (x : Config) (hx : ∀ v, x v = true → liveNeighbors x v ≤ 3) :
    ∃ φ : {v : ℤ × ℤ // x v = true} → ℤ × ℤ, Function.Injective φ ∧
      ∀ u, x (φ u) = false ∧ φ u - u.1 ∈ offsets := by
  classical
  have key : ∀ s : Finset {v : ℤ × ℤ // x v = true},
      s.card ≤ (s.biUnion fun u => deadNbrs x u.1).card := by
    intro s
    have h := hall_core x hx (s.image Subtype.val) (by
      intro u hu
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
      exact a.2)
    rwa [Finset.card_image_of_injective _ Subtype.val_injective, Finset.image_biUnion] at h
  obtain ⟨φ, hinj, hφ⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective
      (fun u : {v : ℤ × ℤ // x v = true} => deadNbrs x u.1)).mp key
  refine ⟨φ, hinj, fun u => ?_⟩
  obtain ⟨⟨k, hk, he⟩, hd⟩ := mem_deadNbrs.mp (hφ u)
  refine ⟨hd, ?_⟩
  rw [← he, add_sub_cancel_left, offsets_eq, List.mem_toFinset]
  exact dOf_mem k hk

/-- **Matching in still lifes.**  The live cells of a still life inject into adjacent dead
cells. -/
theorem stillLife_matching (x : Config) (hx : life x = x) :
    ∃ φ : {v : ℤ × ℤ // x v = true} → ℤ × ℤ, Function.Injective φ ∧
      ∀ u, x (φ u) = false ∧ φ u - u.1 ∈ offsets :=
  degree3_matching x (stillLife_deg x hx)
