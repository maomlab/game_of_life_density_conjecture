import GolDensity.Matching

/-!
# The half-boundary inequality for still lifes

In every still life, every finite set `Q` of cells satisfies

    2 · #live(Q) ≤ 2 · #dead(Q) + (number of orthogonal edges between `Q` and its complement)

(`stillLife_half_boundary`).  The constant is sharp: a block of four live cells has excess 4 and
eight boundary edges.  This is an isoperimetric form of Elkies' theorem (density ≤ 1/2).

The proof is a flow on the orthogonal edges given by a local rule.  The edge from `v` to
`v + (0, 1)` carries `fH x v ∈ {-1, 0, 1}` half-units, a function of the 3 × 4 block of cells around
the edge (truth tables `PT`, `NT`); the edge from `v` to `v + (1, 0)` carries `fV x v`, the same
function of the transposed block.  The rule was found by linear programming
(`search/hb_still_rule.py`; data `src/gol_density/data/half_boundary_rule_still.json`, Lean data
written by `scripts/gen_half_boundary_tables.py`).  One finite fact is checked by the kernel:

* in every 21-cell plus around a cell that is consistent with a still life, the net outflow of
  the centre is at least 2 half-units if it is live and between -2 and 0 if it is dead
  (`patch_net`).  The centre 3 × 3 block is fixed (512 cases, `chk`) and the 12 outer cells of the
  plus are bitsliced: one computation on numbers of 2^12 bits per case.

Summing the net outflow over `Q`, the inner edges cancel and every boundary edge carries at most
one half-unit (`sum_net_le`).
-/

open Finset Bitslice Matching

namespace HalfBoundary

/-! ## Data -/

def PT : ℕ := 0x20000000000000000000000000101000000000000000000000000000000000000000000000000000000000101060600000000000000000000000001010717000000000000000000000000010007040400080000000000000000000507020600000000000000000000000007040208080000000000000000000000010107170200080000000000000000000100171440408080000000000000000017172e6e09000200000000000000000017146e7c8800000000000000000000001714286800000000000000000000000014036c400000000000000000000000003c7c28a80400080000000000000000007c40a8c0000000000000000000000000000001010000000000000000000000000000010000000400000000000000000001011706000000000000000000000000010006040000000000000000000000000100070400000000000000000000000000010403000c00080000000000000000070406080000000000000000000000000403080200080000000000000000000001000714000200010000010000000000000114034232c121000000000000000017142e6c00010000000102040000000014037c4281208012000000000000000014032c400000000000000000000000000317423c20c0041400000000000000003c402880000000000000000000000000423c802814940800

def NT : ℕ := 0x300000000000000000000000000000000000000000000000000000000000300020000000000000000000000000003000200000000020001000000000003330232000000000002000100000000000200010000000001000310000000000232012100000000000110010000000000030002000000000000010000000000033502300000000000000001000000000002000100000000000011100000000002300121000000000000100100000000023e01290000000000000000000000003e7829e8000000000000000000000000012903170000000000000000000000002968179000000000000000310000000000000003000000000000000000000000000003320000000000000000000000000003000200000000000001000000000003300230000000000000000000000000033f023e0000000000000000000000003f703ef4000000000212010100000000023e01290000100000011003000000103e7029e0000000000101031300000000013500320000000000000000000000003734323000000000000000000000000002360121000000000000100100000000323421200000000000000000000000003e7429e80000000000000000000000007c40e8c000000000000000000000000029681794000000000000000000000000684094800000000000003000

def plusL : List (ℤ × ℤ) :=
  [(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (-1, -2), (0, -2), (1, -2), (-1, 2), (0, 2), (1, 2), (-2, -1), (-2, 0), (-2, 1), (2, -1), (2, 0), (2, 1)]

def nbOptL : List (List (Option ℕ)) :=
  [[none, some 15, some 16, some 9, some 1, some 10, some 3, some 4],
   [some 15, some 16, some 17, some 0, some 2, some 3, some 4, some 5],
   [some 16, some 17, none, some 1, some 12, some 4, some 5, some 13],
   [some 9, some 0, some 1, some 10, some 4, some 11, some 6, some 7],
   [some 0, some 1, some 2, some 3, some 5, some 6, some 7, some 8],
   [some 1, some 2, some 12, some 4, some 13, some 7, some 8, some 14],
   [some 10, some 3, some 4, some 11, some 7, none, some 18, some 19],
   [some 3, some 4, some 5, some 6, some 8, some 18, some 19, some 20],
   [some 4, some 5, some 13, some 7, some 14, some 19, some 20, none],
   [none, none, some 15, none, some 0, none, some 10, some 3],
   [none, some 9, some 0, none, some 3, none, some 11, some 6],
   [none, some 10, some 3, none, some 6, none, none, some 18],
   [some 17, none, none, some 2, none, some 5, some 13, none],
   [some 2, some 12, none, some 5, none, some 8, some 14, none],
   [some 5, some 13, none, some 8, none, some 20, none, none],
   [none, none, none, none, some 16, some 9, some 0, some 1],
   [none, none, none, some 15, some 17, some 0, some 1, some 2],
   [none, none, none, some 16, none, some 1, some 2, some 12],
   [some 11, some 6, some 7, none, some 19, none, none, none],
   [some 6, some 7, some 8, some 18, some 20, none, none, none],
   [some 7, some 8, some 14, some 19, none, none, none, none]]

def ctxIdxL : List (List ℕ) :=
  [[14, 8, 7, 6, 13, 5, 4, 3, 12, 2, 1, 0],
   [20, 8, 5, 2, 19, 7, 4, 1, 18, 6, 3, 0],
   [8, 7, 6, 11, 5, 4, 3, 10, 2, 1, 0, 9],
   [8, 5, 2, 17, 7, 4, 1, 16, 6, 3, 0, 15]]

/-- Offset of the plus cell `i`. -/
def pc (i : ℕ) : ℤ × ℤ := plusL.getD i (0, 0)

/-- Index in the plus of the neighbour of the plus cell `i` in direction `k`, if it lies in the
plus. -/
def nbOpt (i k : ℕ) : Option ℕ := (nbOptL.getD i []).getD k none

/-- Plus indices of the context of edge `e`, context bit 11 first. -/
def ctxIdx (e : ℕ) : List ℕ := ctxIdxL.getD e []

/-- The context offsets of a horizontal edge: bit `i` is the cell `(i / 4 - 1, i % 4 - 1)`. -/
def offH (i : ℕ) : ℤ × ℤ := (((i / 4 : ℕ) : ℤ) - 1, ((i % 4 : ℕ) : ℤ) - 1)

/-- Transposition of an offset. -/
def tr (p : ℤ × ℤ) : ℤ × ℤ := (p.2, p.1)

/-! ## The flow -/

/-- Flow (in half-units) on an edge with context bits `bs` (bit 11 first). -/
def val (bs : List Bool) : ℤ :=
  (if PT.testBit (bval bs) then 1 else 0) - (if NT.testBit (bval bs) then 1 else 0)

theorem val_le (bs : List Bool) : val bs ≤ 1 := by unfold val; split_ifs <;> omega
theorem neg_one_le_val (bs : List Bool) : -1 ≤ val bs := by unfold val; split_ifs <;> omega

/-- Context of the horizontal edge `v → v + (0, 1)`. -/
def ctxH (x : Config) (v : ℤ × ℤ) : List Bool := (List.range 12).reverse.map fun i => x (v + offH i)

/-- Context of the vertical edge `v → v + (1, 0)`: the transposed block. -/
def ctxV (x : Config) (v : ℤ × ℤ) : List Bool :=
  (List.range 12).reverse.map fun i => x (v + tr (offH i))

def fH (x : Config) (v : ℤ × ℤ) : ℤ := val (ctxH x v)
def fV (x : Config) (v : ℤ × ℤ) : ℤ := val (ctxV x v)

/-- Net outflow of the cell `v`, in half-units. -/
def net (x : Config) (v : ℤ × ℤ) : ℤ := fH x v + fV x v - fH x (v - (0, 1)) - fV x (v - (1, 0))

/-! ## Patches

A patch is read through `g : ℕ → Bool` on the plus indices `0 … 20`; the centre is index 4. -/

def fP (g : ℕ → Bool) (e : ℕ) : ℤ := val ((ctxIdx e).map g)

def netP (g : ℕ → Bool) : ℤ := fP g 0 + fP g 1 - fP g 2 - fP g 3

/-- Live neighbours of the plus cell `i` that lie in the plus. -/
def cntIn (g : ℕ → Bool) (i : ℕ) : ℕ :=
  ((List.range 8).map fun k => match nbOpt i k with | some j => bit (g j) | none => 0).sum

/-- Neighbours of the plus cell `i` outside the plus. -/
def hid (i : ℕ) : ℕ := ((List.range 8).map fun k => if nbOpt i k = none then 1 else 0).sum

/-- Consistency with a still life: a live cell has at most 3 visible live neighbours and can have
at least 2; a dead cell whose neighbours are all visible does not have exactly 3. -/
def consP (g : ℕ → Bool) : Prop :=
  ∀ i < 21, (g i = true → cntIn g i ≤ 3 ∧ 2 ≤ cntIn g i + hid i) ∧
    (g i = false → hid i = 0 → cntIn g i ≠ 3)

/-! ## The bitsliced check: centre 3 × 3 fixed (`I < 512`), outer cells in the slot `s < 2^12` -/

def gP (I s i : ℕ) : Bool := if i < 9 then I.testBit i else s.testBit (i - 9)

def pmP (I i : ℕ) : ℕ := if i < 9 then (if I.testBit i then ones 12 else 0) else vmask 12 (i - 9)

theorem testBit_pmP (I i : ℕ) {s : ℕ} (hs : s < 2 ^ 12) : (pmP I i).testBit s = gP I s i := by
  unfold pmP gP
  split_ifs with h0 h1
  · rw [testBit_ones hs, h1]
  · rw [Nat.zero_testBit]; simpa using h1
  · rw [testBit_vmask 12 _ s hs]

def posM (I e : ℕ) : ℕ := lut (ones 12) ((ctxIdx e).map (pmP I)) PT
def negM (I e : ℕ) : ℕ := lut (ones 12) ((ctxIdx e).map (pmP I)) NT

theorem map_testBit_pmP (I : ℕ) {s : ℕ} (hs : s < 2 ^ 12) (l : List ℕ) :
    (l.map (pmP I)).map (·.testBit s) = l.map (gP I s) := by
  rw [List.map_map]
  exact List.map_congr_left fun i _ => testBit_pmP I i hs

theorem testBit_posM (I e : ℕ) {s : ℕ} (hs : s < 2 ^ 12) :
    (posM I e).testBit s = PT.testBit (bval ((ctxIdx e).map (gP I s))) := by
  rw [posM, testBit_lut (testBit_ones hs), map_testBit_pmP I hs]

theorem testBit_negM (I e : ℕ) {s : ℕ} (hs : s < 2 ^ 12) :
    (negM I e).testBit s = NT.testBit (bval ((ctxIdx e).map (gP I s))) := by
  rw [negM, testBit_lut (testBit_ones hs), map_testBit_pmP I hs]

/-- Eight masks whose count is the net outflow plus 4. -/
def Lm (I : ℕ) : List ℕ :=
  [posM I 0, posM I 1, negM I 2, negM I 3, ones 12 ^^^ negM I 0, ones 12 ^^^ negM I 1,
    ones 12 ^^^ posM I 2, ones 12 ^^^ posM I 3]

theorem bit_not_int (b : Bool) : (bit (!b) : ℤ) = 1 - bit b := by cases b <;> simp [bit]

theorem testBit_xor_ones {m s : ℕ} (hs : s < 2 ^ 12) :
    (ones 12 ^^^ m).testBit s = !m.testBit s := by
  rw [Nat.testBit_xor, testBit_ones hs]; cases m.testBit s <;> rfl

theorem val_bits (bs : List Bool) :
    val bs = (bit (PT.testBit (bval bs)) : ℤ) - bit (NT.testBit (bval bs)) := by
  unfold val bit; split_ifs <;> simp

theorem cnt_Lm (I : ℕ) {s : ℕ} (hs : s < 2 ^ 12) : (cnt s (Lm I) : ℤ) = netP (gP I s) + 4 := by
  simp only [cnt, Lm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    testBit_xor_ones hs, testBit_posM I _ hs, testBit_negM I _ hs, netP, fP, val_bits]
  push_cast
  simp only [bit_not_int]
  ring

/-- Neighbour masks of the plus cell `i` (the zero mask for a neighbour outside the plus). -/
def nbM (I i : ℕ) : List ℕ :=
  (List.range 8).map fun k => match nbOpt i k with | some j => pmP I j | none => 0

theorem cnt_nbM (I i : ℕ) {s : ℕ} (hs : s < 2 ^ 12) : cnt s (nbM I i) = cntIn (gP I s) i := by
  unfold cnt nbM cntIn
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp]
  cases nbOpt i k with
  | none => simp [bit]
  | some j => simp [testBit_pmP I j hs]

def on12 : ℕ := ones 12

/-- Slots where the plus cell `i` is consistent. -/
def okM (I i : ℕ) : ℕ :=
  (pmP I i &&& ((on12 ^^^ thr on12 (nbM I i) 4) &&& thr on12 (nbM I i) (2 - hid i))) |||
    ((on12 ^^^ pmP I i) &&&
      (if hid i = 0 then on12 ^^^ (thr on12 (nbM I i) 3 &&& (on12 ^^^ thr on12 (nbM I i) 4))
       else on12))

def andAll : List ℕ → ℕ
  | [] => on12
  | m :: ms => m &&& andAll ms

theorem testBit_andAll {s : ℕ} (hs : s < 2 ^ 12) :
    ∀ l : List ℕ, (∀ m ∈ l, m.testBit s = true) → (andAll l).testBit s = true
  | [], _ => testBit_ones hs
  | m :: ms, h => by
    rw [andAll, Nat.testBit_and, h m (List.mem_cons_self ..),
      testBit_andAll hs ms fun m' hm => h m' (List.mem_cons_of_mem _ hm)]
    rfl

def consM (I : ℕ) : ℕ := andAll ((List.range 21).map (okM I))

/-- Slots where the centre's net outflow is wrong. -/
def badM (I : ℕ) : ℕ :=
  (pmP I 4 &&& (on12 ^^^ thr on12 (Lm I) 6)) |||
    ((on12 ^^^ pmP I 4) &&& (thr on12 (Lm I) 5 ||| (on12 ^^^ thr on12 (Lm I) 2)))

def chk (I : ℕ) : Bool := (consM I &&& badM I) == 0

theorem testBit_okM (I i : ℕ) {s : ℕ} (hs : s < 2 ^ 12)
    (h1 : gP I s i = true → cntIn (gP I s) i ≤ 3 ∧ 2 ≤ cntIn (gP I s) i + hid i)
    (h2 : gP I s i = false → hid i = 0 → cntIn (gP I s) i ≠ 3) : (okM I i).testBit s = true := by
  have hon : on12.testBit s = true := testBit_ones hs
  have x1 := testBit_thr hon (nbM I i) 4
  have x2 := testBit_thr hon (nbM I i) (2 - hid i)
  have x3 := testBit_thr hon (nbM I i) 3
  rw [cnt_nbM I i hs] at x1 x2 x3
  unfold okM
  rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and,
    Nat.testBit_xor, testBit_pmP I i hs, hon]
  cases hg : gP I s i
  · have := h2 hg
    split_ifs with hh
    · rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_xor, hon]
      have := this hh
      cases hb3 : (thr on12 (nbM I i) 3).testBit s <;>
        cases hb4 : (thr on12 (nbM I i) 4).testBit s <;> (simp_all; try omega)
    · simp [hon]
  · obtain ⟨a, b⟩ := h1 hg
    cases hb4 : (thr on12 (nbM I i) 4).testBit s <;>
      cases hb2 : (thr on12 (nbM I i) (2 - hid i)).testBit s <;> (simp_all; try omega)

/-- **The patch check** for the centre block `I`, from the kernel computation. -/
theorem net_of_chk {I : ℕ} (hI : chk I = true) {s : ℕ} (hs : s < 2 ^ 12) (hc : consP (gP I s)) :
    (gP I s 4 = true → 2 ≤ netP (gP I s)) ∧
      (gP I s 4 = false → -2 ≤ netP (gP I s) ∧ netP (gP I s) ≤ 0) := by
  have hon : on12.testBit s = true := testBit_ones hs
  have hcons : (consM I).testBit s = true := by
    refine testBit_andAll hs _ fun m hm => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
    have hi21 := List.mem_range.mp hi
    exact testBit_okM I i hs (hc i hi21).1 (hc i hi21).2
  have hbad : (badM I).testBit s = false := by
    have h0 : consM I &&& badM I = 0 := by simpa [chk] using hI
    have := congrArg (·.testBit s) h0
    simp only [Nat.testBit_and, hcons, Bool.true_and, Nat.zero_testBit] at this
    exact this
  have c := cnt_Lm I hs
  have t6 := testBit_thr hon (Lm I) 6
  have t5 := testBit_thr hon (Lm I) 5
  have t2 := testBit_thr hon (Lm I) 2
  unfold badM at hbad
  rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor,
    Nat.testBit_or, Nat.testBit_xor, testBit_pmP I 4 hs, hon] at hbad
  constructor
  · intro h4
    rw [h4] at hbad
    cases hb : (thr on12 (Lm I) 6).testBit s <;> (simp_all; try omega)
  · intro h4
    rw [h4] at hbad
    cases hb5 : (thr on12 (Lm I) 5).testBit s <;> cases hb2 : (thr on12 (Lm I) 2).testBit s <;>
      (simp_all; try omega)

theorem chk_000 : allFrom chk 0 64 = true := by decide +kernel
theorem chk_064 : allFrom chk 64 64 = true := by decide +kernel
theorem chk_128 : allFrom chk 128 64 = true := by decide +kernel
theorem chk_192 : allFrom chk 192 64 = true := by decide +kernel
theorem chk_256 : allFrom chk 256 64 = true := by decide +kernel
theorem chk_320 : allFrom chk 320 64 = true := by decide +kernel
theorem chk_384 : allFrom chk 384 64 = true := by decide +kernel
theorem chk_448 : allFrom chk 448 64 = true := by decide +kernel

theorem chk_all {I : ℕ} (hI : I < 512) : chk I = true := by
  have h := fun (a : ℕ) (c : allFrom chk a 64 = true) (h1 : a ≤ I) (h2 : I < a + 64) =>
    (allFrom_iff chk a 64).mp c I h1 h2
  rcases Nat.lt_or_ge I 256 with q | q
  · rcases Nat.lt_or_ge I 128 with q | q
    · rcases Nat.lt_or_ge I 64 with q | q
      · exact h 0 chk_000 (by omega) (by omega)
      · exact h 64 chk_064 (by omega) (by omega)
    · rcases Nat.lt_or_ge I 192 with q | q
      · exact h 128 chk_128 (by omega) (by omega)
      · exact h 192 chk_192 (by omega) (by omega)
  · rcases Nat.lt_or_ge I 384 with q | q
    · rcases Nat.lt_or_ge I 320 with q | q
      · exact h 256 chk_256 (by omega) (by omega)
      · exact h 320 chk_320 (by omega) (by omega)
    · rcases Nat.lt_or_ge I 448 with q | q
      · exact h 384 chk_384 (by omega) (by omega)
      · exact h 448 chk_448 (by omega) (by omega)

/-! ## From the bitsliced check to every patch -/

def Iof (g : ℕ → Bool) : ℕ := Nat.ofBits fun k : Fin 9 => g k.1
def sof (g : ℕ → Bool) : ℕ := Nat.ofBits fun o : Fin 12 => g (9 + o.1)

theorem gP_of (g : ℕ → Bool) : ∀ i < 21, gP (Iof g) (sof g) i = g i := by
  intro i hi
  unfold gP
  split_ifs with h
  · rw [Iof, Nat.testBit_ofBits]; simp [h]
  · rw [sof, Nat.testBit_ofBits]
    simp only [show i - 9 < 12 by omega, ↓reduceDIte]
    congr 1; omega

theorem ctxIdx_lt : ∀ e < 4, ∀ j ∈ ctxIdx e, j < 21 := by decide
theorem nbOpt_lt : ∀ i < 21, ∀ k < 8, (nbOpt i k).all (· < 21) = true := by decide

theorem fP_congr {g g' : ℕ → Bool} (h : ∀ i < 21, g i = g' i) {e : ℕ} (he : e < 4) :
    fP g e = fP g' e := by
  unfold fP
  congr 1
  exact List.map_congr_left fun j hj => h j (ctxIdx_lt e he j hj)

theorem netP_congr {g g' : ℕ → Bool} (h : ∀ i < 21, g i = g' i) : netP g = netP g' := by
  unfold netP
  rw [fP_congr h (by norm_num : 0 < 4), fP_congr h (by norm_num : 1 < 4),
    fP_congr h (by norm_num : 2 < 4), fP_congr h (by norm_num : 3 < 4)]

theorem cntIn_congr {g g' : ℕ → Bool} (h : ∀ i < 21, g i = g' i) {i : ℕ} (hi : i < 21) :
    cntIn g i = cntIn g' i := by
  unfold cntIn
  congr 1
  refine List.map_congr_left fun k hk => ?_
  have hk8 := List.mem_range.mp hk
  have hl := nbOpt_lt i hi k hk8
  cases hn : nbOpt i k with
  | none => rfl
  | some j =>
    rw [hn] at hl
    simp only [Option.all_some, decide_eq_true_eq] at hl
    simp only [h j hl]

theorem consP_congr {g g' : ℕ → Bool} (h : ∀ i < 21, g i = g' i) (hc : consP g) : consP g' := by
  intro i hi
  rw [← h i hi, ← cntIn_congr h hi]
  exact hc i hi

/-- **The patch theorem.**  In a patch consistent with a still life, the net outflow of the centre
is at least 2 if it is live and between -2 and 0 if it is dead. -/
theorem patch_net (g : ℕ → Bool) (hc : consP g) :
    (g 4 = true → 2 ≤ netP g) ∧ (g 4 = false → -2 ≤ netP g ∧ netP g ≤ 0) := by
  have hg := gP_of g
  have hs : sof g < 2 ^ 12 := Nat.ofBits_lt_two_pow _
  have hI : Iof g < 512 := Nat.ofBits_lt_two_pow _
  have h := net_of_chk (chk_all hI) hs (consP_congr (fun i hi => (hg i hi).symm) hc)
  rw [netP_congr hg, hg 4 (by norm_num)] at h
  exact h

/-! ## From patches to configurations -/

/-- The plus around `w` in the configuration `x`. -/
def rd (x : Config) (w : ℤ × ℤ) (i : ℕ) : Bool := x (w + pc i)

theorem pc_centre : pc 4 = 0 := by decide
theorem ctx0 : (ctxIdx 0).map pc = (List.range 12).reverse.map offH := by decide
theorem ctx1 : (ctxIdx 1).map pc = (List.range 12).reverse.map (fun i => tr (offH i)) := by decide
theorem ctx2 : (ctxIdx 2).map pc = (List.range 12).reverse.map (fun i => offH i + (0, -1)) := by
  decide
theorem ctx3 : (ctxIdx 3).map pc = (List.range 12).reverse.map (fun i => tr (offH i) + (-1, 0)) := by
  decide
theorem nbOpt_spec : ∀ i < 21, ∀ k < 8, (nbOpt i k).all (fun j => decide (pc j = pc i + dOf k)) = true := by
  decide

theorem map_rd (x : Config) (w : ℤ × ℤ) (l : List ℕ) :
    l.map (rd x w) = (l.map pc).map fun p => x (w + p) := by
  rw [List.map_map]; rfl

theorem shift_eq (w a d : ℤ × ℤ) : w + (a + -d) = w - d + a := by abel

theorem netP_rd (x : Config) (w : ℤ × ℤ) : netP (rd x w) = net x w := by
  have e2 : ((0 : ℤ), (-1 : ℤ)) = -((0 : ℤ), (1 : ℤ)) := by simp
  have e3 : ((-1 : ℤ), (0 : ℤ)) = -((1 : ℤ), (0 : ℤ)) := by simp
  unfold netP fP net fH fV ctxH ctxV
  rw [map_rd, map_rd, map_rd, map_rd, ctx0, ctx1, ctx2, ctx3, e2, e3]
  simp only [List.map_map, Function.comp_def, shift_eq]

theorem term_spec (x : Config) (w : ℤ × ℤ) {i k : ℕ} (hi : i < 21) (hk : k < 8) :
    (match nbOpt i k with | some j => bit (rd x w j) | none => 0) ≤ bit (x (w + pc i + dOf k)) ∧
      bit (x (w + pc i + dOf k)) ≤
        (match nbOpt i k with | some j => bit (rd x w j) | none => 0) +
          (if nbOpt i k = none then 1 else 0) := by
  have hs := nbOpt_spec i hi k hk
  cases hn : nbOpt i k with
  | none => simp only [reduceIte, zero_add, Nat.zero_le, true_and]; unfold bit; split_ifs <;> omega
  | some j =>
    rw [hn] at hs
    simp only [Option.all_some, decide_eq_true_eq] at hs
    simp only [rd, hs, add_assoc, reduceCtorEq, reduceIte, add_zero, le_refl, and_self]

theorem cntIn_bounds (x : Config) (w : ℤ × ℤ) {i : ℕ} (hi : i < 21) :
    cntIn (rd x w) i ≤ liveNeighbors x (w + pc i) ∧
      liveNeighbors x (w + pc i) ≤ cntIn (rd x w) i + hid i ∧
      (hid i = 0 → cntIn (rd x w) i = liveNeighbors x (w + pc i)) := by
  rw [liveNeighbors_dOf]
  unfold cntIn hid
  rw [list_sum_range, list_sum_range]
  have hle : ∀ k ∈ range 8, (match nbOpt i k with | some j => bit (rd x w j) | none => 0) ≤
      bit (x (w + pc i + dOf k)) := fun k hk => (term_spec x w hi (Finset.mem_range.mp hk)).1
  have hge : ∀ k ∈ range 8, bit (x (w + pc i + dOf k)) ≤
      (match nbOpt i k with | some j => bit (rd x w j) | none => 0) +
        (if nbOpt i k = none then 1 else 0) :=
    fun k hk => (term_spec x w hi (Finset.mem_range.mp hk)).2
  refine ⟨Finset.sum_le_sum hle, ?_, ?_⟩
  · rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hge
  · intro h0
    have hz := (Finset.sum_eq_zero_iff.mp h0)
    refine le_antisymm (Finset.sum_le_sum hle) (Finset.sum_le_sum fun k hk => ?_)
    have := hge k hk
    rw [hz k hk, add_zero] at this
    exact this

/-- Every plus of a still life is consistent. -/
theorem consP_rd (x : Config) (hx : life x = x) (w : ℤ × ℤ) : consP (rd x w) := by
  intro i hi
  obtain ⟨b1, b2, b3⟩ := cntIn_bounds x w hi
  have hl := congrFun hx (w + pc i)
  rw [life_apply] at hl
  constructor
  · intro hv
    have hv' : x (w + pc i) = true := hv
    rw [hv'] at hl
    simp only [lifeRule, ite_true, Bool.or_eq_true, beq_iff_eq] at hl
    omega
  · intro hv h0
    have hv' : x (w + pc i) = false := hv
    rw [hv'] at hl
    simp only [lifeRule, Bool.false_eq_true, ite_false, beq_eq_false_iff_ne, ne_eq] at hl
    rw [b3 h0]
    exact hl

/-- **The local bound.**  In a still life the net outflow of a live cell is at least 2 half-units,
and that of a dead cell is between -2 and 0. -/
theorem net_bounds (x : Config) (hx : life x = x) (w : ℤ × ℤ) :
    (x w = true → 2 ≤ net x w) ∧ (x w = false → -2 ≤ net x w ∧ net x w ≤ 0) := by
  have h := patch_net (rd x w) (consP_rd x hx w)
  rw [netP_rd] at h
  have hc : rd x w 4 = x w := by rw [rd, pc_centre, add_zero]
  rw [hc] at h
  exact h

/-! ## Summation over a finite set -/

theorem fH_bounds (x : Config) (v : ℤ × ℤ) : -1 ≤ fH x v ∧ fH x v ≤ 1 :=
  ⟨neg_one_le_val _, val_le _⟩
theorem fV_bounds (x : Config) (v : ℤ × ℤ) : -1 ≤ fV x v ∧ fV x v ≤ 1 :=
  ⟨neg_one_le_val _, val_le _⟩

/-- Telescoping along one direction: the inner edges cancel. -/
theorem telescope (F : ℤ × ℤ → ℤ) (hF : ∀ v, -1 ≤ F v ∧ F v ≤ 1) (Q : Finset (ℤ × ℤ))
    (d : ℤ × ℤ) :
    ∑ w ∈ Q, F w - ∑ w ∈ Q, F (w - d) ≤
      ((Q.filter fun w => w + d ∉ Q).card : ℤ) + (Q.filter fun w => w - d ∉ Q).card := by
  classical
  set Q' := Q.image fun w => w - d with hQ'
  have hinj : Function.Injective fun w : ℤ × ℤ => w - d := sub_left_injective
  have hs : ∑ w ∈ Q, F (w - d) = ∑ u ∈ Q', F u := (Finset.sum_image fun a _ b _ h => hinj h).symm
  rw [hs, ← Finset.sum_inter_add_sum_sdiff Q Q' F, ← Finset.sum_inter_add_sum_sdiff Q' Q F,
    Finset.inter_comm Q' Q]
  have h1 : Q \ Q' ⊆ Q.filter fun w => w + d ∉ Q := by
    intro w hw
    rw [Finset.mem_sdiff] at hw
    refine Finset.mem_filter.mpr ⟨hw.1, fun h => hw.2 ?_⟩
    exact Finset.mem_image.mpr ⟨w + d, h, by abel⟩
  have h2 : Q' \ Q ⊆ (Q.filter fun w => w - d ∉ Q).image fun w => w - d := by
    intro u hu
    rw [Finset.mem_sdiff] at hu
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu.1
    exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hu.2⟩, rfl⟩
  have c1 : ∑ w ∈ Q \ Q', F w ≤ ((Q \ Q').card : ℤ) := by
    have := Finset.sum_le_sum fun w (_ : w ∈ Q \ Q') => (hF w).2
    simpa using this
  have c2 : -((Q' \ Q).card : ℤ) ≤ ∑ w ∈ Q' \ Q, F w := by
    have := Finset.sum_le_sum fun w (_ : w ∈ Q' \ Q) => (hF w).1
    simpa using this
  have d1 : ((Q \ Q').card : ℤ) ≤ (Q.filter fun w => w + d ∉ Q).card := by
    exact_mod_cast Finset.card_le_card h1
  have d2 : ((Q' \ Q).card : ℤ) ≤ (Q.filter fun w => w - d ∉ Q).card := by
    exact_mod_cast (Finset.card_le_card h2).trans Finset.card_image_le
  linarith

/-- Orthogonal edges between `Q` and its complement, counted from inside: pairs `(w, d)` with
`w ∈ Q`, `d` one of the four unit vectors, and `w + d ∉ Q`. -/
def edgeBoundary (Q : Finset (ℤ × ℤ)) : ℕ :=
  (Q.filter fun w => w + (0, 1) ∉ Q).card + (Q.filter fun w => w - (0, 1) ∉ Q).card +
    (Q.filter fun w => w + (1, 0) ∉ Q).card + (Q.filter fun w => w - (1, 0) ∉ Q).card

end HalfBoundary

open HalfBoundary in
/-- **The half-boundary inequality for still lifes.**  In every still life, every finite set `Q`
of cells has at most half as many more live cells than dead cells as there are orthogonal edges
between `Q` and its complement:  `2 · #live(Q) ≤ 2 · #dead(Q) + edgeBoundary Q`.  Sharp (a block of
four live cells). -/
theorem stillLife_half_boundary (x : Config) (hx : life x = x) (Q : Finset (ℤ × ℤ)) :
    2 * liveCount x Q ≤ 2 * (Q.filter fun v => x v = false).card + edgeBoundary Q := by
  classical
  have hsum : ∑ w ∈ Q, net x w ≤ (edgeBoundary Q : ℤ) := by
    have t1 := telescope (fH x) (fH_bounds x) Q (0, 1)
    have t2 := telescope (fV x) (fV_bounds x) Q (1, 0)
    have e : ∑ w ∈ Q, net x w = (∑ w ∈ Q, fH x w - ∑ w ∈ Q, fH x (w - (0, 1))) +
        (∑ w ∈ Q, fV x w - ∑ w ∈ Q, fV x (w - (1, 0))) := by
      unfold net
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      ring
    rw [e, edgeBoundary]
    push_cast
    linarith
  have hlow : ∑ w ∈ Q, (if x w = true then (2 : ℤ) else -2) ≤ ∑ w ∈ Q, net x w := by
    refine Finset.sum_le_sum fun w _ => ?_
    have hb := net_bounds x hx w
    cases hw : x w
    · simp only [Bool.false_eq_true, ite_false]; exact (hb.2 hw).1
    · simp only [ite_true]; exact hb.1 hw
  have hcount : ∑ w ∈ Q, (if x w = true then (2 : ℤ) else -2) =
      2 * (liveCount x Q : ℤ) - 2 * ((Q.filter fun v => x v = false).card : ℤ) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, liveCount]
    simp only [Bool.not_eq_true]
    ring
  have := hlow.trans hsum
  rw [hcount] at this
  omega
