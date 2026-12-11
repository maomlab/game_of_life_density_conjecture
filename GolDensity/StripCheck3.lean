import GolDensity.StripCheck2
import GolDensity.NatTableFast

/-!
# A faster vertex test for numbered strip certificates (roadmap S.6d, 2026-12-11)

In `TabCert2.vertOK` the comparison of the listed successor letters with the live continuations
`conts a b k kk` walks the whole window list `vlist a b` and reads two skeleton transitions per
letter; for the large certificates that is more than half of the kernel time of a vertex.  Here the
comparison is made with bit masks:

* `vm a b`: the mask of the letters of `vlist a b`, checked once for all `a, b < 64` (`vlistOK`,
  which also checks that every `vlist a b` is strictly increasing with letters `< 64`);
* `tm k`, `bm k`: the masks of the letters `d` with `step k (topN d)`, resp. `step k (botN d)`,
  defined, checked once per skeleton state `k < K` (`stateOK`, from the 16-bit mask of the defined
  transitions of `k`);
* at a vertex the listed letters must be strictly increasing with mask
  `vm a b &&& tm k &&& bm kk` (`fastVertOK`).

Two strictly increasing lists with the same elements are equal, so `fastVertOK i` implies
`vertOK i` (`vertOK_of_fast`), and `TabCert2.edges_of_vert` applies unchanged (`edges_of_fast`).
The masks are arbitrary functions: the exporter stores them in its tables.
-/

/-! ### Raw `Nat` forms for the kernel

Every arithmetic operation written with notation costs the kernel a few instance unfoldings; the
hot path of the vertex test (and the exporter's table reads) is written with the `Nat` functions
themselves. -/

namespace NTree

/-- `NTree.walk` in raw `Nat` operations. -/
@[implemented_by walkImpl]
def rwalk (t : NTree) : ℕ → ℕ → ℕ :=
  NTree.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun n _ _ => n)
    (fun _ _ fl fr m i => Bool.rec (fl (Nat.div m 2) i) (fr (Nat.div m 2) (Nat.sub i m)) (Nat.ble m i)) t

/-- `NTree.fld` in raw `Nat` operations. -/
def rfld (x s w : ℕ) : ℕ := Nat.mod (Nat.shiftRight x s) (Nat.pow 2 w)

theorem rfld_eq (x s w : ℕ) : rfld x s w = fld x s w := rfl

theorem fldZ_eq (x s w : ℕ) : fldZ x s w = (fld x s w : ℤ) - ((2 ^ (w - 1) : ℕ) : ℤ) := by
  unfold fldZ
  push_cast
  rfl

end NTree

namespace StripRegular

/-- The bit mask of a list of numbers. -/
def lmask (l : List ℕ) : ℕ := l.foldr (fun d m => 2 ^ d ||| m) 0

theorem testBit_lmask (l : List ℕ) (n : ℕ) : (lmask l).testBit n = true ↔ n ∈ l := by
  induction l with
  | nil => simp [lmask]
  | cons d l ih =>
    simp only [lmask, List.foldr_cons] at ih ⊢
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, ih, decide_eq_true_eq, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h

/-- Strictly increasing. -/
def incr : List ℕ → Bool
  | a :: b :: l => Nat.blt a b && incr (b :: l)
  | _ => true

theorem pairwise_of_incr : ∀ l : List ℕ, incr l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: l, h => by
    simp only [incr, Bool.and_eq_true, Nat.blt_eq] at h
    have ih := pairwise_of_incr (b :: l) h.2
    refine List.Pairwise.cons (fun c hc => ?_) ih
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact lt_trans h.1 (List.rel_of_pairwise_cons ih hc)

/-- The union of the masks `S g` over the bits `g < 16` of `m`. -/
def expand (S : ℕ → ℕ) (m : ℕ) : ℕ :=
  (List.range 16).foldr (fun g acc => if m.testBit g then S g ||| acc else acc) 0

theorem testBit_expand (S : ℕ → ℕ) (m d : ℕ) :
    (expand S m).testBit d = true ↔ ∃ g < 16, m.testBit g = true ∧ (S g).testBit d = true := by
  have key : ∀ l : List ℕ, (l.foldr (fun g acc => if m.testBit g then S g ||| acc else acc) 0).testBit d
      = true ↔ ∃ g ∈ l, m.testBit g = true ∧ (S g).testBit d = true := by
    intro l
    induction l with
    | nil => simp
    | cons g l ih =>
      simp only [List.foldr_cons]
      by_cases hg : m.testBit g = true
      · simp only [hg, ↓reduceIte]
        rw [Nat.testBit_or, Bool.or_eq_true, ih]
        constructor
        · rintro (h | ⟨g', hg', h⟩)
          · exact ⟨g, List.mem_cons_self, hg, h⟩
          · exact ⟨g', List.mem_cons_of_mem _ hg', h⟩
        · rintro ⟨g', hg', h⟩
          rcases List.mem_cons.mp hg' with rfl | hg'
          · exact Or.inl h.2
          · exact Or.inr ⟨g', hg', h⟩
      · simp only [Bool.not_eq_true] at hg
        simp only [hg, Bool.false_eq_true, ↓reduceIte]
        rw [ih]
        constructor
        · rintro ⟨g', hg', h⟩
          exact ⟨g', List.mem_cons_of_mem _ hg', h⟩
        · rintro ⟨g', hg', h⟩
          rcases List.mem_cons.mp hg' with rfl | hg'
          · exact absurd h.1 (by simp [hg])
          · exact ⟨g', hg', h⟩
  rw [expand, key]
  simp only [List.mem_range]

/-- The letters with a given top (bottom) row pair. -/
def topSet (g : ℕ) : ℕ := lmask ((List.range 64).filter fun d => TabCert.topN d == g)
def botSet (g : ℕ) : ℕ := lmask ((List.range 64).filter fun d => TabCert.botN d == g)

theorem topN_lt (d : ℕ) : TabCert.topN d < 16 := by
  have h : ∀ n k, bitk n k ≤ 1 := fun n k => Nat.lt_succ_iff.mp (Nat.mod_lt _ (by norm_num))
  unfold TabCert.topN
  have := h d 0; have := h d 1; have := h d 3; have := h d 4
  omega

theorem botN_lt (d : ℕ) : TabCert.botN d < 16 := by
  have h : ∀ n k, bitk n k ≤ 1 := fun n k => Nat.lt_succ_iff.mp (Nat.mod_lt _ (by norm_num))
  unfold TabCert.botN
  have := h d 1; have := h d 2; have := h d 4; have := h d 5
  omega

theorem testBit_topSet (g d : ℕ) : (topSet g).testBit d = true ↔ d < 64 ∧ TabCert.topN d = g := by
  rw [topSet, testBit_lmask, List.mem_filter, List.mem_range, beq_iff_eq]

theorem testBit_botSet (g d : ℕ) : (botSet g).testBit d = true ↔ d < 64 ∧ TabCert.botN d = g := by
  rw [botSet, testBit_lmask, List.mem_filter, List.mem_range, beq_iff_eq]

/-- The top and bottom row pairs of a letter, bitwise. -/
def topR (d : ℕ) : ℕ := Nat.lor (Nat.land d 3) (Nat.land (Nat.shiftRight d 1) 12)
def botR (d : ℕ) : ℕ := Nat.lor (Nat.land (Nat.shiftRight d 1) 3) (Nat.land (Nat.shiftRight d 2) 12)

theorem topR_eq : ∀ d < 64, topR d = TabCert.topN d := by decide
theorem botR_eq : ∀ d < 64, botR d = TabCert.botN d := by decide

namespace TabCert2

variable (T : TabCert2)

/-- The 16-bit mask of the defined transitions of state `k`. -/
def amask (k : ℕ) : ℕ := lmask ((List.range 16).filter fun g => (T.step k g).isSome)

/-- The letter masks of state `k`. -/
def stateOK (tm bm : ℕ → ℕ) (k : ℕ) : Bool :=
  tm k == expand topSet (T.amask k) && bm k == expand botSet (T.amask k)

/-- The window masks, and the window lists strictly increasing with letters below 64. -/
def vlistOK (vm : ℕ → ℕ → ℕ) : Bool :=
  (List.range 64).all fun a => (List.range 64).all fun b =>
    incr (T.vlist a b) && (T.vlist a b).all (fun d => decide (d < 64)) && vm a b == lmask (T.vlist a b)

/-- The vertex test with masks: as `vertOK`, with the continuation lists compared by masks. -/
def fastVertOK (vm : ℕ → ℕ → ℕ) (tm bm : ℕ → ℕ) (K : ℕ) (i : ℕ) : Bool :=
  (decide (T.nv ≤ i + 1) || decide (T.key i < T.key (i + 1))) &&
  (decide (T.kk1 i < K) && decide (T.kk2 i < K) && incr ((T.succ i).map Prod.fst) &&
    lmask ((T.succ i).map Prod.fst) == (vm (T.ka i) (T.kb i) &&& tm (T.kk1 i) &&& bm (T.kk2 i))) &&
  (T.succ i).all (T.stepOK (T.kb i) (T.kk1 i) (T.kk2 i) (T.hv i) true
      (T.eta - (T.D : ℤ) * TabCert.chiN (T.kb i))) &&
  (!T.kf i || decide (-T.C ≤ T.hv i + T.psi (T.kk2 i) - T.psi (T.kk1 i)))

variable {T}

theorem testBit_amask (k g : ℕ) : (T.amask k).testBit g = true ↔ g < 16 ∧ (T.step k g).isSome := by
  rw [amask, testBit_lmask, List.mem_filter, List.mem_range]

theorem testBit_tm {tm bm : ℕ → ℕ} {k : ℕ} (h : T.stateOK tm bm k = true) (d : ℕ) :
    (tm k).testBit d = true ↔ d < 64 ∧ (T.step k (TabCert.topN d)).isSome := by
  simp only [stateOK, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1, testBit_expand]
  constructor
  · rintro ⟨g, _, hg, hd⟩
    rw [testBit_amask] at hg
    rw [testBit_topSet] at hd
    exact ⟨hd.1, hd.2 ▸ hg.2⟩
  · rintro ⟨hd, hs⟩
    exact ⟨_, topN_lt d, (testBit_amask _ _).mpr ⟨topN_lt d, hs⟩, (testBit_topSet _ _).mpr ⟨hd, rfl⟩⟩

theorem testBit_bm {tm bm : ℕ → ℕ} {k : ℕ} (h : T.stateOK tm bm k = true) (d : ℕ) :
    (bm k).testBit d = true ↔ d < 64 ∧ (T.step k (TabCert.botN d)).isSome := by
  simp only [stateOK, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.2, testBit_expand]
  constructor
  · rintro ⟨g, _, hg, hd⟩
    rw [testBit_amask] at hg
    rw [testBit_botSet] at hd
    exact ⟨hd.1, hd.2 ▸ hg.2⟩
  · rintro ⟨hd, hs⟩
    exact ⟨_, botN_lt d, (testBit_amask _ _).mpr ⟨botN_lt d, hs⟩, (testBit_botSet _ _).mpr ⟨hd, rfl⟩⟩

theorem vlist_spec {vm : ℕ → ℕ → ℕ} (h : T.vlistOK vm = true) {a b : ℕ} (ha : a < 64) (hb : b < 64) :
    (T.vlist a b).Pairwise (· < ·) ∧ (∀ d ∈ T.vlist a b, d < 64) ∧ vm a b = lmask (T.vlist a b) := by
  have h' := (List.all_eq_true.mp ((List.all_eq_true.mp h) a (List.mem_range.mpr ha))) b
    (List.mem_range.mpr hb)
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h'
  exact ⟨pairwise_of_incr _ h'.1.1, h'.1.2, h'.2⟩

/-- The mask comparison gives the continuation lists, from the letter masks of `k` and `kk`. -/
theorem conts_of_mask' {vm : ℕ → ℕ → ℕ} (hvl : T.vlistOK vm = true) {a b k kk tk bk : ℕ}
    (ha : a < 64) (hb : b < 64) (htk : ∀ d, tk.testBit d = true ↔ d < 64 ∧ (T.step k (TabCert.topN d)).isSome)
    (hbk : ∀ d, bk.testBit d = true ↔ d < 64 ∧ (T.step kk (TabCert.botN d)).isSome)
    {L : List ℕ} (hinc : incr L = true) (hm : lmask L = (vm a b &&& tk &&& bk)) :
    L = T.conts a b k kk := by
  obtain ⟨hsort, hlt, hvm⟩ := vlist_spec hvl ha hb
  refine List.Pairwise.eq_of_mem_iff (pairwise_of_incr L hinc) (hsort.filter _) fun d => ?_
  rw [← testBit_lmask, hm, Nat.testBit_and, Nat.testBit_and, hvm, Bool.and_eq_true, Bool.and_eq_true,
    testBit_lmask, htk, hbk, conts, List.mem_filter, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨hd, _, h1⟩, _, h2⟩
    exact ⟨hd, h1, h2⟩
  · rintro ⟨hd, h1, h2⟩
    exact ⟨⟨hd, hlt d hd, h1⟩, hlt d hd, h2⟩

/-- The mask comparison gives the continuation lists. -/
theorem conts_of_mask {vm : ℕ → ℕ → ℕ} {tm bm : ℕ → ℕ} (hvl : T.vlistOK vm = true) {a b k kk : ℕ}
    (ha : a < 64) (hb : b < 64) (hk : T.stateOK tm bm k = true) (hkk : T.stateOK tm bm kk = true)
    {L : List ℕ} (hinc : incr L = true) (hm : lmask L = (vm a b &&& tm k &&& bm kk)) :
    L = T.conts a b k kk := by
  obtain ⟨hsort, hlt, hvm⟩ := vlist_spec hvl ha hb
  refine List.Pairwise.eq_of_mem_iff (pairwise_of_incr L hinc) (hsort.filter _) fun d => ?_
  rw [← testBit_lmask, hm, Nat.testBit_and, Nat.testBit_and, hvm, Bool.and_eq_true, Bool.and_eq_true,
    testBit_lmask, testBit_tm hk, testBit_bm hkk, conts, List.mem_filter, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨hd, _, h1⟩, _, h2⟩
    exact ⟨hd, h1, h2⟩
  · rintro ⟨hd, h1, h2⟩
    exact ⟨⟨hd, hlt d hd, h1⟩, hlt d hd, h2⟩

theorem vertOK_of_fast {vm : ℕ → ℕ → ℕ} {tm bm : ℕ → ℕ} {K : ℕ} (hvl : T.vlistOK vm = true)
    (hst : UpTo (T.stateOK tm bm) K) {i : ℕ} (h : T.fastVertOK vm tm bm K i = true) :
    T.vertOK i = true := by
  simp only [fastVertOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, ⟨⟨⟨hk, hkk⟩, hinc⟩, hm⟩⟩, h3⟩, h4⟩ := h
  have hl := conts_of_mask hvl (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) (hst _ hk)
    (hst _ hkk) hinc hm
  simp only [vertOK, Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨⟨h1, hl⟩, h3⟩, h4⟩

/-- **Soundness of the mask checker.** -/
theorem edges_of_fast {vm : ℕ → ℕ → ℕ} {tm bm : ℕ → ℕ} {K : ℕ} (hD : 0 < T.D) (hs : T.checkStart = true)
    (hf : T.checkFirst = true) (hvl : T.vlistOK vm = true) (hst : UpTo (T.stateOK tm bm) K)
    (hv : UpTo (T.fastVertOK vm tm bm K) T.nv) : Edges T.cert :=
  T.edges_of_vert hD hs hf fun i hi => vertOK_of_fast hvl hst (hv i hi)

/-! ### Edges in natural numbers

Integer arithmetic is slow in the kernel (five `ℤ` operations and a comparison cost ~9 times the
same in `Nat.add`/`Nat.ble`, 2026-12-11), and decoding a signed field (`NTree.fldZ`) costs about as
much as reading the table.  The exporter stores the potentials and weights biased, `hv i = hN i - Bh`
and `phi k g = pN k g - Bp` with natural `hN`, `pN` (that is how `fldZ` decodes them), so the edge
inequality `hv j ≤ hv i + phi kk (bot d) - phi k (top d) + extra` is
`hN j + pN k (top d) + cP ≤ hN i + pN kk (bot d) + cN` with `cN - cP = extra`. -/

/-- The key of a vertex in raw `Nat` operations (`vkeyN_eq`). -/
def vkeyN (a b k kk : ℕ) : ℕ :=
  Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add 64 a) 64) b) 16777216) k) 16777216) kk

theorem vkeyN_eq (a b k kk : ℕ) : vkeyN a b k kk = vkey true a b k kk := by
  simp only [vkeyN, vkey, ite_true]
  norm_num

/-- One edge of a vertex after the first two letters, in natural numbers. -/
def stepN (hN : ℕ → ℕ) (pN : ℕ → ℕ → ℕ) (b k kk Hi cP cN : ℕ) (dj : ℕ × ℕ) : Bool :=
  match T.step k (topR dj.1), T.step kk (botR dj.1) with
  | some k2, some kk2 => Nat.blt dj.2 T.nv && Nat.blt k2 16777216 && Nat.blt kk2 16777216 &&
      Nat.beq (T.key dj.2) (vkeyN b dj.1 k2 kk2) &&
      Nat.ble (Nat.add (Nat.add (hN dj.2) (pN k (topR dj.1))) cP)
        (Nat.add (Nat.add Hi (pN kk (botR dj.1))) cN)
  | _, _ => false

/-- The vertex test with masks and edges in natural numbers. -/
def fastVertOK2 (vm : ℕ → ℕ → ℕ) (tm bm : ℕ → ℕ) (K : ℕ) (hN : ℕ → ℕ) (pN : ℕ → ℕ → ℕ) (i : ℕ) : Bool :=
  (decide (T.nv ≤ i + 1) || decide (T.key i < T.key (i + 1))) &&
  (Nat.blt (T.kk1 i) K && Nat.blt (T.kk2 i) K && incr ((T.succ i).map Prod.fst) &&
    Nat.beq (lmask ((T.succ i).map Prod.fst)) (Nat.land (Nat.land (vm (T.ka i) (T.kb i)) (tm (T.kk1 i)))
      (bm (T.kk2 i)))) &&
  (T.succ i).all (T.stepN hN pN (T.kb i) (T.kk1 i) (T.kk2 i) (hN i)
      (Int.toNat (-(T.eta - (T.D : ℤ) * TabCert.chiN (T.kb i))))
      (Int.toNat (T.eta - (T.D : ℤ) * TabCert.chiN (T.kb i)))) &&
  (!T.kf i || decide (-T.C ≤ T.hv i + T.psi (T.kk2 i) - T.psi (T.kk1 i)))

theorem stepOK_of_stepN {hN : ℕ → ℕ} {pN : ℕ → ℕ → ℕ} {Bh Bp : ℤ}
    (hh : ∀ i, T.hv i = (hN i : ℤ) - Bh) (hp : ∀ k g, T.phi k g = (pN k g : ℤ) - Bp)
    {b k kk i : ℕ} {x : ℤ} {dj : ℕ × ℕ} (hd : dj.1 < 64)
    (h : T.stepN hN pN b k kk (hN i) (Int.toNat (-x)) (Int.toNat x) dj = true) :
    T.stepOK b k kk (T.hv i) true x dj = true := by
  unfold stepN at h
  rw [topR_eq _ hd, botR_eq _ hd] at h
  unfold stepOK
  rcases hk : T.step k (TabCert.topN dj.1) with _ | k2
  · simp [hk] at h
  rcases hkk : T.step kk (TabCert.botN dj.1) with _ | kk2
  · simp [hk, hkk] at h
  simp only [hk, hkk] at h ⊢
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.ble_eq, decide_eq_true_eq, beq_iff_eq,
    Nat.add_eq] at h ⊢
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨⟨⟨⟨h1, by norm_num; exact h2⟩, by norm_num; exact h3⟩, by rw [h4, vkeyN_eq]⟩, ?_⟩
  rw [hh, hh, hp, hp]
  have e : ((Int.toNat x : ℕ) : ℤ) - ((Int.toNat (-x) : ℕ) : ℤ) = x := by
    rw [Int.toNat_sub_toNat_neg]
  have h5' : ((hN dj.2 + pN k (TabCert.topN dj.1) + Int.toNat (-x) : ℕ) : ℤ) ≤
      ((hN i + pN kk (TabCert.botN dj.1) + Int.toNat x : ℕ) : ℤ) := by exact_mod_cast h5
  push_cast at h5'
  linarith

theorem vertOK_of_fast2 {vm : ℕ → ℕ → ℕ} {tm bm : ℕ → ℕ} {K : ℕ} {hN : ℕ → ℕ} {pN : ℕ → ℕ → ℕ}
    {Bh Bp : ℤ} (hh : ∀ i, T.hv i = (hN i : ℤ) - Bh) (hp : ∀ k g, T.phi k g = (pN k g : ℤ) - Bp)
    (hvl : T.vlistOK vm = true) (hst : UpTo (T.stateOK tm bm) K) {i : ℕ}
    (h : T.fastVertOK2 vm tm bm K hN pN i = true) : T.vertOK i = true := by
  simp only [fastVertOK2, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨h1, ⟨⟨⟨hk, hkk⟩, hinc⟩, hm⟩⟩, h3⟩, h4⟩ := h
  have hl := conts_of_mask hvl (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) (hst _ hk)
    (hst _ hkk) hinc hm
  simp only [vertOK, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨h1, hl⟩, List.all_eq_true.mpr fun dj hdj => ?_⟩, h4⟩
  have hd : dj.1 < 64 := by
    have hm : dj.1 ∈ T.conts (T.ka i) (T.kb i) (T.kk1 i) (T.kk2 i) := hl ▸ List.mem_map_of_mem hdj
    exact (vlist_spec hvl (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))).2.1 _
      (List.mem_filter.mp hm).1
  exact stepOK_of_stepN hh hp hd ((List.all_eq_true.mp h3) dj hdj)

/-- **Soundness of the mask checker with edges in natural numbers.** -/
theorem edges_of_fast2 {vm : ℕ → ℕ → ℕ} {tm bm : ℕ → ℕ} {K : ℕ} {hN : ℕ → ℕ} {pN : ℕ → ℕ → ℕ}
    {Bh Bp : ℤ} (hD : 0 < T.D) (hs : T.checkStart = true) (hf : T.checkFirst = true)
    (hh : ∀ i, T.hv i = (hN i : ℤ) - Bh) (hp : ∀ k g, T.phi k g = (pN k g : ℤ) - Bp)
    (hvl : T.vlistOK vm = true) (hst : UpTo (T.stateOK tm bm) K)
    (hv : UpTo (T.fastVertOK2 vm tm bm K hN pN) T.nv) : Edges T.cert :=
  T.edges_of_vert hD hs hf fun i hi => vertOK_of_fast2 hh hp hvl hst (hv i hi)

end TabCert2


end StripRegular
