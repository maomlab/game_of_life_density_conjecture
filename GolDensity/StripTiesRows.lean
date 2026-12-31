import GolDensity.StripMarkedOrbit

/-!
# The rows of a marked certificate in any order and any format (2026-12-31, ROADMAP I.3)

`vertexOK4` reads the targets of a vertex from two tables of the certificate, `succ` and `sil`.  Here they are only asked to exist: for every vertex and every
letter that it reads there is a target for which the row holds (`RowsOK`).  So a block of rows may bring its own targets, in a format of its own, and the rows of
a vertex may be tested in different blocks.

`MPack.wVert`: the fast test of a vertex whose rows come with the block, as one number `r`: 16 bits for the number `n` of its letters, then `n + 4` fields of 44 bits,
12 for the letter and 32 for the target.  The certificate itself then keeps no rows (`E` is not read, and a record of `V` ends after 96 bits), and a target may have a
number up to `2^32` instead of `2^28`.  At `4·10^10` rows this leaves some 30 GB for all blocks to share instead of 300.
-/

open Finset

namespace StripRegular
namespace MNum

variable (N : MNum) (T4 : Ties4)

/-- The letters that the vertex `i` reads, as a mask. -/
def lettersAt (i : ℕ) : ℕ :=
  Nat.land (Nat.land (N.allowed (N.colAt i 0) (N.colAt i 1) (N.colAt i 2) (N.markAt i 1) (N.markAt i 2)) (reads topL (N.kind (N.vt i)))) (reads botL (N.kind (N.vb i)))

/-- The same certificate with other targets. -/
def withRows (sil : ℕ → ℕ → ℕ) (succ : ℕ → List (ℕ × ℕ)) : MNum := { N with sil := sil, succ := succ }

/-- Every vertex is in order, and every row has a target for which it holds. -/
structure RowsOK : Prop where
  order : ∀ i < N.nv, N.orderOK i = true
  silent : ∀ i < N.nv, ∃ s : ℕ → ℕ, (N.withRows (fun _ => s) N.succ).silOK i = true
  read : ∀ i < N.nv, ∀ x < 512, (N.lettersAt i).testBit x = true → ∃ j, N.edgeOK4 T4 i (x, j) = true

variable {N T4}

theorem lettersAt_lt {i x : ℕ} (h : (N.lettersAt i).testBit x = true) : x < 512 := by
  unfold lettersAt reads at h
  change Nat.testBit (_ &&& lmask _) _ = true at h
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_lmask] at h
  exact List.mem_range.mp (List.mem_filter.mp h.2).1

/-- Targets that exist can be put into tables. -/
theorem exists_tables (h : N.RowsOK T4) : ∃ sil succ, ∀ i < N.nv, (N.withRows sil succ).vertexOK4 T4 i = true := by
  classical
  choose s hs using h.silent
  choose t ht using h.read
  let succ : ℕ → List (ℕ × ℕ) := fun i =>
    if hi : i < N.nv then ((List.range 512).attach.filter fun x => (N.lettersAt i).testBit x.1).map
      fun x => (x.1, if hx : (N.lettersAt i).testBit x.1 = true then t i hi x.1 (List.mem_range.mp x.2) hx else 0) else []
  refine ⟨fun i => if hi : i < N.nv then s i hi else fun _ => 0, succ, fun i hi => ?_⟩
  unfold vertexOK4
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨h.order i hi, ?_⟩, ?_⟩
  · have := hs i hi
    unfold silOK silT silB at this ⊢
    simp only [withRows, dite_eq_left hi] at this ⊢
    exact this
  · have hsucc : (N.withRows (fun i => if hi : i < N.nv then s i hi else fun _ => 0) succ).succ i = succ i := rfl
    have hmem : ∀ e ∈ succ i, (N.lettersAt i).testBit e.1 = true ∧ N.edgeOK4 T4 i e = true := by
      intro e he
      simp only [succ, dite_eq_left hi, List.mem_map, List.mem_filter] at he
      obtain ⟨x, ⟨_, hx⟩, rfl⟩ := he
      refine ⟨hx, ?_⟩
      simp only [dite_eq_left hx]
      exact ht i hi x.1 (List.mem_range.mp x.2) hx
    unfold readOK4
    rw [hsucc, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true]
    refine ⟨?_, fun e he => (hmem e he).2⟩
    show N.lettersAt i = _
    apply Nat.eq_of_testBit_eq
    intro x
    rw [Bool.eq_iff_iff, testBit_lmask]
    constructor
    · intro hx
      have hr : x ∈ List.range 512 := List.mem_range.mpr (lettersAt_lt hx)
      simp only [succ, dite_eq_left hi, List.map_map, List.mem_map, List.mem_filter]
      exact ⟨⟨x, hr⟩, ⟨List.mem_attach _ _, hx⟩, rfl⟩
    · intro hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact (hmem e he).1

end MNum

namespace MPack

variable (P : MPack) (X : TPack)

/-- `F e` with `e` evaluated first: the kernel gives `F` a literal, not the term, which it would evaluate again at every use. -/
noncomputable def seqB (F : ℕ → Bool) (e : ℕ) : Bool := Nat.rec (motive := fun _ => Bool) true (fun n _ => F n) (Nat.add e 1)

theorem seqB_eq (F : ℕ → Bool) (e : ℕ) : seqB F e = F e := rfl

/-- The letter and the target of the step `t` of the rows of a vertex. -/
def wx (r t : ℕ) : ℕ := fd r (Nat.mul 44 t) 12
def wj (r t : ℕ) : ℕ := fd r (Nat.add (Nat.mul 44 t) 12) 32

/-- `fSil`, `fRead4`, `fVert4` with the rows `r`. -/
noncomputable def wSil (s u h r n : ℕ) : Bool :=
  selB (Nat.beq (kd s) 3) (seqB (P.fSil1 (en s 16) u h) (wj r n))
    (selB (Nat.beq (kd s) 2) (seqB (P.fSil1 (en s 0) u h) (wj r n) && seqB (P.fSil1 (en s 1) u h) (wj r (Nat.add n 1))) true)

noncomputable def wRead1 (sa sb h r n c0 c1 c2 m0 m1 : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.land (P.fAllowed c1 c2 (rup c0 m0) (rup c1 m1)) (rdT (kd sa))) (rdB (kd sb))) (orB (fun t => Nat.pow 2 (wx r t)) n) &&
    allB (fun t => seqB (fun x => seqB (P.fEdge4 X sa sb (Nat.shiftRight (P.B (ix (c0, c1, c2))) (Nat.mul 48 (Nat.add m0 (Nat.mul 8 m1))))
      (Nat.add h (Nat.add 141836999983104 P.eta)) (X.G (ix (c0, c1, c2))) (Nat.add (Nat.mul 4096 (rup c0 m0)) (Nat.mul 64 (rup c1 m1))) c2 x) (wj r t)) (wx r t)) n

noncomputable def wRead (sa sb l l' h r n : ℕ) : Bool :=
  P.wRead1 X sa sb h r n (rjc (Nat.mod (Nat.div l 4096) 64) (Nat.mod (Nat.div l' 4096) 64)) (rjc (Nat.mod (Nat.div l 64) 64) (Nat.mod (Nat.div l' 64) 64))
    (rjc (Nat.mod l 64) (Nat.mod l' 64)) (rjm (Nat.mod (Nat.div l 64) 64) (Nat.mod (Nat.div l' 64) 64)) (rjm (Nat.mod l 64) (Nat.mod l' 64))

noncomputable def wVert2 (a b sa sb h r n : ℕ) : Bool :=
  (P.wSil sa b h r n && P.wSil sb a h r (Nat.add n 2)) && P.wRead X sa sb (la sa) (la sb) h r n

noncomputable def wVert1 (i v r n : ℕ) : Bool :=
  P.fOrd i (fd v 0 24) (fd v 24 24) (P.V (Nat.add i 1)) &&
    P.wVert2 X (fd v 0 24) (fd v 24 24) (P.S (fd v 0 24)) (P.S (fd v 24 24)) (fd v 48 48) r n

/-! The same test with every value that is used more than once evaluated first; equal by definition, 1.6 times faster in the kernel. -/

/-- One letter: the record of the target and the two entries first. -/
noncomputable def qEdge (sa sb pb R gr zz c2 x j : ℕ) : Bool :=
  seqB (fun v => seqB (fun ea => seqB (fun eb => P.fEdge41 pb R x j v ea eb (fd gr (Nat.mul 48 (Nat.mod x 64)) 48)
      (fd (X.Q (Nat.add zz (rup c2 (Nat.div x 64)))) (Nat.mul 48 (Nat.div (Nat.mod x 64) 8)) 48))
    (Nat.shiftRight sb (fd offB (Nat.mul 16 x) 16))) (Nat.shiftRight sa (fd offT (Nat.mul 16 x) 16))) (P.V j)

noncomputable def qRead1 (sa sb h r n c0 c1 c2 m0 m1 : ℕ) : Bool :=
  seqB (fun c0 => seqB (fun c1 => seqB (fun c2 => seqB (fun m0 => seqB (fun m1 =>
    Nat.beq (Nat.land (Nat.land (P.fAllowed c1 c2 (rup c0 m0) (rup c1 m1)) (rdT (kd sa))) (rdB (kd sb))) (orB (fun t => Nat.pow 2 (wx r t)) n) &&
      seqB (fun pb => seqB (fun R => seqB (fun gr => seqB (fun zz =>
        allB (fun t => seqB (fun x => seqB (P.qEdge X sa sb pb R gr zz c2 x) (wj r t)) (wx r t)) n)
          (Nat.add (Nat.mul 4096 (rup c0 m0)) (Nat.mul 64 (rup c1 m1)))) (X.G (ix (c0, c1, c2)))) (Nat.add h (Nat.add 141836999983104 P.eta)))
        (Nat.shiftRight (P.B (ix (c0, c1, c2))) (Nat.mul 48 (Nat.add m0 (Nat.mul 8 m1))))) m1) m0) c2) c1) c0

noncomputable def qRead (sa sb l l' h r n : ℕ) : Bool :=
  P.qRead1 X sa sb h r n (rjc (Nat.mod (Nat.div l 4096) 64) (Nat.mod (Nat.div l' 4096) 64)) (rjc (Nat.mod (Nat.div l 64) 64) (Nat.mod (Nat.div l' 64) 64))
    (rjc (Nat.mod l 64) (Nat.mod l' 64)) (rjm (Nat.mod (Nat.div l 64) 64) (Nat.mod (Nat.div l' 64) 64)) (rjm (Nat.mod l 64) (Nat.mod l' 64))

noncomputable def qVert1 (i v r n : ℕ) : Bool :=
  seqB (fun v => seqB (fun a => seqB (fun b => seqB (fun h => P.fOrd i a b (P.V (Nat.add i 1)) && seqB (fun sa => seqB (fun sb =>
    (P.wSil sa b h r n && P.wSil sb a h r (Nat.add n 2)) && P.qRead X sa sb (la sa) (la sb) h r n) (P.S b)) (P.S a)) (fd v 48 48)) (fd v 24 24)) (fd v 0 24)) v

/-- **The fast test of the vertex `i` with the rows `r`.** -/
noncomputable def wVert (i r : ℕ) : Bool := seqB (fun q => seqB (P.qVert1 X i (P.V i) q) (fd r 0 16)) (Nat.shiftRight r 16)

/-- The vertices from `i` on with the rows of a list. -/
noncomputable def wAll (l : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true) (fun r _ ih i => seqB (fun k => P.wVert X k r && ih (Nat.add k 1)) i) l

/-- The vertices below `n` have rows that pass. -/
def WUpTo (n : ℕ) : Prop := ∀ i < n, ∃ r, P.wVert X i r = true

variable {P X}

theorem qEdge_eq (sa sb pb R gr zz c2 x j : ℕ) : P.qEdge X sa sb pb R gr zz c2 x j = P.fEdge4 X sa sb pb R gr zz c2 x j := rfl
theorem qRead1_eq (sa sb h r n c0 c1 c2 m0 m1 : ℕ) : P.qRead1 X sa sb h r n c0 c1 c2 m0 m1 = P.wRead1 X sa sb h r n c0 c1 c2 m0 m1 := rfl
theorem qVert1_eq (i v r n : ℕ) : P.qVert1 X i v r n = P.wVert1 X i v r n := rfl

theorem wUpTo_zero : WUpTo P X 0 := fun _ h => absurd h (Nat.not_lt_zero _)

theorem wAll_spec : ∀ (l : List ℕ) (i : ℕ), P.wAll X l i = true → ∀ k < l.length, ∃ r, P.wVert X (i + k) r = true := by
  intro l
  induction l with
  | nil => intro i _ k hk; exact absurd hk (Nat.not_lt_zero _)
  | cons r l ih =>
    intro i h k hk
    have h' : (P.wVert X i r && P.wAll X l (Nat.add i 1)) = true := h
    rw [Bool.and_eq_true] at h'
    rcases k with _ | k
    · exact ⟨r, h'.1⟩
    · have := ih _ h'.2 k (Nat.lt_of_succ_lt_succ hk)
      have e : Nat.add i 1 + k = i + (k + 1) := by show i + 1 + k = _; omega
      rwa [e] at this

/-- One block more. -/
theorem wUpTo_add {n m : ℕ} (h : WUpTo P X n) {l : List ℕ} (hl : l.length = m) (hb : P.wAll X l n = true) : WUpTo P X (n + m) := by
  intro i hi
  by_cases hn : i < n
  · exact h i hn
  · have := wAll_spec l n hb (i - n) (by omega)
    have e : n + (i - n) = i := by omega
    rwa [e] at this

theorem wSil_ok {i r n : ℕ} (h1 : P.wSil (P.S (P.num.vt i)) (P.num.vb i) (fd (P.V i) 48 48) r n = true)
    (h2 : P.wSil (P.S (P.num.vb i)) (P.num.vt i) (fd (P.V i) 48 48) r (Nat.add n 2) = true) :
    (P.num.withRows (fun _ s => wj r (Nat.add n s)) P.num.succ).silOK i = true := by
  have ha : P.num.vt i < 16777216 := fd_lt _ _ _
  have hb : P.num.vb i < 16777216 := fd_lt _ _ _
  have hh : P.num.hv i = (fd (P.V i) 48 48 : ℤ) - 140737488355328 := rfl
  have a51 : MNum.allow 2 51 ≠ 0 := by decide
  have a60 : MNum.allow 2 60 ≠ 0 := by decide
  have a48 : MNum.allow 3 48 ≠ 0 := by decide
  unfold MNum.silOK
  rw [Bool.and_eq_true]
  constructor
  · unfold wSil at h1
    rw [selB_eq, selB_eq] at h1
    show (if P.num.kind (P.num.vt i) = 2 then P.num.silT i 51 (wj r (Nat.add n 0)) && P.num.silT i 60 (wj r (Nat.add n 1))
      else if P.num.kind (P.num.vt i) = 3 then P.num.silT i 48 (wj r (Nat.add n 0)) else true) = true
    rw [kind_num]
    by_cases k2 : kd (P.S (P.num.vt i)) = 2
    · rw [ite_eq_right (by rw [k2]; decide), ite_eq_left (Nat.beq_eq.mpr k2), Bool.and_eq_true] at h1
      rw [ite_eq_left k2, Bool.and_eq_true]
      have x := sil_of_fast (s := 51) hb (by rw [k2]; exact a51) (by rw [k2]; rfl) hh h1.1
      have y := sil_of_fast (s := 60) hb (by rw [k2]; exact a60) (by rw [k2]; rfl) hh h1.2
      unfold MNum.silT
      rw [Bool.and_eq_true, Bool.and_eq_true, MNum.isAt_iff, MNum.isAt_iff, decide_eq_true_eq, decide_eq_true_eq]
      exact ⟨x, y⟩
    · rw [ite_eq_right k2]
      by_cases k3 : kd (P.S (P.num.vt i)) = 3
      · rw [ite_eq_left (Nat.beq_eq.mpr k3)] at h1
        rw [ite_eq_left k3]
        have x := sil_of_fast (s := 48) hb (by rw [k3]; exact a48) (by rw [k3]; rfl) hh h1
        unfold MNum.silT
        rw [Bool.and_eq_true, MNum.isAt_iff, decide_eq_true_eq]
        exact x
      · rw [ite_eq_right k3]
  · unfold wSil at h2
    rw [selB_eq, selB_eq] at h2
    show (if P.num.kind (P.num.vb i) = 2 then P.num.silB i 51 (wj r (Nat.add n 2)) && P.num.silB i 60 (wj r (Nat.add n 3))
      else if P.num.kind (P.num.vb i) = 3 then P.num.silB i 48 (wj r (Nat.add n 2)) else true) = true
    rw [kind_num]
    by_cases k2 : kd (P.S (P.num.vb i)) = 2
    · rw [ite_eq_right (by rw [k2]; decide), ite_eq_left (Nat.beq_eq.mpr k2), Bool.and_eq_true] at h2
      rw [ite_eq_left k2, Bool.and_eq_true]
      have x := sil_of_fast (s := 51) ha (by rw [k2]; exact a51) (by rw [k2]; rfl) hh h2.1
      have y := sil_of_fast (s := 60) ha (by rw [k2]; exact a60) (by rw [k2]; rfl) hh h2.2
      unfold MNum.silB
      rw [Bool.and_eq_true, Bool.and_eq_true, MNum.isAt_iff, MNum.isAt_iff, decide_eq_true_eq, decide_eq_true_eq]
      exact ⟨⟨x.1.symm, x.2⟩, ⟨y.1.symm, y.2⟩⟩
    · rw [ite_eq_right k2]
      by_cases k3 : kd (P.S (P.num.vb i)) = 3
      · rw [ite_eq_left (Nat.beq_eq.mpr k3)] at h2
        rw [ite_eq_left k3]
        have x := sil_of_fast (s := 48) ha (by rw [k3]; exact a48) (by rw [k3]; rfl) hh h2
        unfold MNum.silB
        rw [Bool.and_eq_true, MNum.isAt_iff, decide_eq_true_eq]
        exact ⟨x.1.symm, x.2⟩
      · rw [ite_eq_right k3]

/-- What the fast test of a vertex gives. -/
theorem wVert_ok (hx : ∀ a < 64, ∀ b < 64, P.nx a b = MNum.spread (MNum.or8 (P.wm a b))) (hst : ∀ k < P.K, P.fSt k = true) {i r : ℕ}
    (h : P.wVert X i r = true) :
    P.num.orderOK i = true ∧ (∃ s : ℕ → ℕ, (P.num.withRows (fun _ => s) P.num.succ).silOK i = true) ∧
      ∀ x < 512, (P.num.lettersAt i).testBit x = true → ∃ j, P.num.edgeOK4 X.t4 i (x, j) = true := by
  unfold wVert at h
  rw [seqB_eq, seqB_eq, qVert1_eq] at h
  unfold wVert1 wVert2 at h
  generalize Nat.shiftRight r 16 = q at h
  generalize fd r 0 16 = n at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨horder, hs, hread⟩ := h
  rw [Bool.and_eq_true] at hs
  obtain ⟨hs1, hs2⟩ := hs
  unfold fOrd at horder
  have hb : P.num.vb i < P.K := by
    rw [Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq] at horder; exact horder.1.2
  have ha : P.num.vt i < P.K := by
    rw [Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq] at horder; exact lt_of_le_of_lt horder.1.1 hb
  have kind6 : ∀ k < P.K, kd (P.S k) < 6 := fun k hk => (MNum.state_spec (P.state_of_fast (hst k hk))).2.2.2.2.1
  refine ⟨horder, ⟨fun s => wj q (Nat.add n s), wSil_ok hs1 hs2⟩, ?_⟩
  unfold wRead wRead1 at hread
  rw [Bool.and_eq_true, Nat.beq_eq, allB_iff] at hread
  obtain ⟨hmask, hall⟩ := hread
  have e0 : P.num.colAt i 0 = rjc (Nat.mod (Nat.div (la (P.S (P.num.vt i))) 4096) 64) (Nat.mod (Nat.div (la (P.S (P.num.vb i))) 4096) 64) := rfl
  have e1 : P.num.colAt i 1 = rjc (Nat.mod (Nat.div (la (P.S (P.num.vt i))) 64) 64) (Nat.mod (Nat.div (la (P.S (P.num.vb i))) 64) 64) := rfl
  have e2 : P.num.colAt i 2 = rjc (Nat.mod (la (P.S (P.num.vt i))) 64) (Nat.mod (la (P.S (P.num.vb i))) 64) := by
    show MNum.jc (la (P.S (P.num.vt i)) / 1 % 64) (la (P.S (P.num.vb i)) / 1 % 64) = _
    rw [Nat.div_one, Nat.div_one]; rfl
  have f1 : P.num.markAt i 1 = rjm (Nat.mod (Nat.div (la (P.S (P.num.vt i))) 64) 64) (Nat.mod (Nat.div (la (P.S (P.num.vb i))) 64) 64) := rfl
  have f2 : P.num.markAt i 2 = rjm (Nat.mod (la (P.S (P.num.vt i))) 64) (Nat.mod (la (P.S (P.num.vb i))) 64) := by
    show MNum.jm (la (P.S (P.num.vt i)) / 1 % 64) (la (P.S (P.num.vb i)) / 1 % 64) = _
    rw [Nat.div_one, Nat.div_one]; rfl
  have hall' : ∀ t < n, P.fEdge4 X (P.S (P.num.vt i)) (P.S (P.num.vb i))
      (Nat.shiftRight (P.B (ix (P.num.colAt i 0, P.num.colAt i 1, P.num.colAt i 2))) (Nat.mul 48 (Nat.add (P.num.markAt i 1) (Nat.mul 8 (P.num.markAt i 2)))))
      (Nat.add (fd (P.V i) 48 48) (Nat.add 141836999983104 P.eta))
      (X.G (ix (P.num.colAt i 0, P.num.colAt i 1, P.num.colAt i 2)))
      (Nat.add (Nat.mul 4096 (rup (P.num.colAt i 0) (P.num.markAt i 1))) (Nat.mul 64 (rup (P.num.colAt i 1) (P.num.markAt i 2)))) (P.num.colAt i 2)
      (wx q t) (wj q t) = true := by
    rw [e0, e1, e2, f1, f2]; exact hall
  have c0 : P.num.colAt i 0 < 64 := jc_lt _ _
  have c1 : P.num.colAt i 1 < 64 := jc_lt _ _
  have c2 : P.num.colAt i 2 < 64 := jc_lt _ _
  have m1 : P.num.markAt i 1 < 8 := jm_lt _ _
  have m2 : P.num.markAt i 2 < 8 := jm_lt _ _
  have hup : ∀ c < 64, ∀ m < 8, upC c m < 64 := by decide +kernel
  have hmask' : Nat.land (Nat.land (P.fAllowed (P.num.colAt i 1) (P.num.colAt i 2) (upC (P.num.colAt i 0) (P.num.markAt i 1)) (upC (P.num.colAt i 1) (P.num.markAt i 2)))
      (rdT (kd (P.S (P.num.vt i))))) (rdB (kd (P.S (P.num.vb i)))) = orB (fun t => Nat.pow 2 (wx q t)) n := by
    rw [e0, e1, e2, f1, f2]; exact hmask
  rw [nxOK_spec hx (hup _ c1 _ m2) (hup _ c2), rdT_eq _ (kind6 _ ha), rdB_eq _ (kind6 _ hb)] at hmask'
  have hmask' : P.num.lettersAt i = orB (fun t => Nat.pow 2 (wx q t)) n := hmask'
  intro x hx5 hbit
  have hbit' := hbit
  rw [hmask', testBit_orB] at hbit'
  obtain ⟨t, ht, hxt⟩ := hbit'
  have hxt' : wx q t = x := by
    have : (2 ^ wx q t).testBit x = true := hxt
    rw [Nat.testBit_two_pow] at this
    exact of_decide_eq_true this
  unfold MNum.lettersAt at hbit
  change Nat.testBit ((P.num.allowed _ _ _ _ _ &&& MNum.reads MNum.topL _) &&& MNum.reads MNum.botL _) _ = true at hbit
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true] at hbit
  have r1 := mem_reads hbit.1.2
  have r2 := mem_reads hbit.2
  refine ⟨wj q t, ?_⟩
  subst hxt'
  exact edge4_of_fast r1.1 r1.2 r2.2 slot_read (fun m hm => pay_fast _ _ _ _ _ _ c0 c1 c2 m1 m2 hm) (tie_num _ _ _) rfl (hall' t ht)

/-- The rows of all blocks together. -/
theorem rows_of_fast (hx : ∀ a < 64, P.fNext a = true) (hst : ∀ k < P.K, P.fSt k = true) (hv : WUpTo P X P.nv) : P.num.RowsOK X.t4 := by
  have hx' : ∀ a < 64, ∀ b < 64, P.nx a b = MNum.spread (MNum.or8 (P.wm a b)) := by
    intro a ha b hb
    have := hx a ha
    unfold fNext at this
    rw [List.all_eq_true] at this
    exact Nat.beq_eq.mp (this b (List.mem_range.mpr hb))
  exact ⟨fun i hi => (wVert_ok hx' hst (hv i hi).choose_spec).1, fun i hi => (wVert_ok hx' hst (hv i hi).choose_spec).2.1,
    fun i hi => (wVert_ok hx' hst (hv i hi).choose_spec).2.2⟩

/-! ### The density -/

/-- What the tests of the windows and of the ties give, for the theorems on a numbered certificate. -/
theorem window_facts (hS : P.num.startOK = true) (hw : ∀ n < 4096, P.fPair n = true) (ht : ∀ n < 4096, P.fTie X n = true) :
    (∀ c0 < 64, ∀ c1 < 64, ∀ c2 < 64, (P.num.wm c0 c1).testBit c2 = true → ∀ m0 < 8, ∀ m1 < 8, ∃ j, P.num.firstOK c0 c1 c2 m0 m1 j = true) ∧
    (∀ w, P.num.Win w = true → P.num.Win (udW w) = true) ∧ (∀ w, P.num.Win w = true → P.num.tie (udW w) = P.num.tie w) ∧
    (∀ w, P.num.Win w = true → P.num.Win (mirW w) = true) ∧ (∀ w, P.num.Win w = true → ∀ z < 8, X.t4.ps (udW w) (udM z) = X.t4.ps w z) ∧
    (∀ a b c d, P.num.Win (a, b, c) = true → P.num.Win (b, c, d) = true → X.t4.g d c b a = -X.t4.g a b c d) ∧
    (∀ a b c d, P.num.Win (a, b, c) = true → P.num.Win (b, c, d) = true → X.t4.g (udC a) (udC b) (udC c) (udC d) = X.t4.g a b c d) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c0 h0 c1 h1 c2 h2 hb g0 g0 m1 g1
    have hW : P.num.Win (c0, c1, c2) = true := by
      unfold MNum.Win
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
      exact ⟨⟨⟨h0, h1⟩, h2⟩, hb⟩
    exact ⟨_, first_of_fast hS h0 h1 h2 (pair_spec hw hW).2.2 g0 g1⟩
  · intro w hW
    rw [udW_mv3 (win_lt hW)]
    exact (im_spec (pair_spec hw hW).1 _).1
  · intro w hW
    show ((P.T (ix (udW w)) : ℕ) : ℤ) = (P.T (ix w) : ℕ)
    rw [udW_mv3 (win_lt hW), (im_spec (pair_spec hw hW).1 _).2]
  · intro w hW
    rw [mirW_mv3 (win_lt hW)]
    exact (im_spec (pair_spec hw hW).1 _).1
  · intro w hW z hz
    have := (tie_spec ht hW).1 z hz
    show (fd (X.Q (ix (udW w))) (Nat.mul 48 (udM z)) 48 : ℤ) - 140737488355328 = (fd (X.Q (ix w)) (Nat.mul 48 z) 48 : ℤ) - 140737488355328
    rw [this]
  · intro a b c d h1 h2
    have := ((tie_spec ht h1).2 d h2).2
    show (fd (X.G (ix (d, c, b))) (Nat.mul 48 a) 48 : ℤ) - fd (X.Q (ix (d, c, b))) (Nat.mul 48 (a % 8)) 48 =
      -((fd (X.G (ix (a, b, c))) (Nat.mul 48 d) 48 : ℤ) - fd (X.Q (ix (a, b, c))) (Nat.mul 48 (d % 8)) 48)
    zify at this
    linarith
  · intro a b c d h1 h2
    have t1 := ((tie_spec ht h1).2 d h2).1
    have hd : d < 64 := (win_lt h2).2.2
    have t2 := (tie_spec ht h1).1 (d % 8) (Nat.mod_lt _ (by norm_num))
    show (fd (X.G (ix (udW (a, b, c)))) (Nat.mul 48 (udC d)) 48 : ℤ) - fd (X.Q (ix (udW (a, b, c)))) (Nat.mul 48 (udC d % 8)) 48 =
      (fd (X.G (ix (a, b, c))) (Nat.mul 48 d) 48 : ℤ) - fd (X.Q (ix (a, b, c))) (Nat.mul 48 (d % 8)) 48
    rw [udC_mod d hd, t1, t2]

theorem eta_num (P : MPack) : ((P.num.eta : ℤ) : ℝ) = (P.eta : ℝ) := by show (((P.eta : ℕ) : ℤ) : ℝ) = _; push_cast; rfl

/-- `density_of_pack_ties` with the rows in the blocks: the density of every oscillator all of whose windows, in all generations, lie in the set of the certificate. -/
theorem density_of_pack_rows (P : MPack) (X : TPack) (hK : 0 < P.K) (hD : 0 < P.D) (hS : P.num.startOK = true) (hst : ∀ k < P.K, P.fSt k = true)
    (hx : ∀ a < 64, P.fNext a = true) (hv : WUpTo P X P.nv) (hw : ∀ n < 4096, P.fPair n = true) (ht : ∀ n < 4096, P.fTie X n = true)
    (p : ℕ) (hp : 0 < p) (x : Config) (hper : life^[p] x = x) (hwin : ∀ t u, P.num.Win (W3 (life^[t] x) u) = true) :
    ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n ≥ n0, ∀ v : ℤ × ℤ, phaseAvgDensity x p v n ≤ 1 / 2 + (P.eta : ℝ) / P.D / 2 + ε := by
  obtain ⟨sil, succ, hr⟩ := MNum.exists_tables (rows_of_fast hx hst hv)
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := window_facts hS hw ht
  have h := MNum.density_of_numbered_ties (P.num.withRows sil succ) X.t4 hK hD hS (fun k hk => P.state_of_fast (hst k hk)) hr f1 f2
    (sums_zero hw) (flip_same hw) f3 f4 f5 f6 f7 p hp x hper ?_
  · rw [← eta_num P]
    exact h
  · intro t s u
    rw [W3_lmap]
    exact (im_spec (pair_spec hw (hwin t _)).1 s).1

/-- **Density of every oscillator, of any period**, with the rows in the blocks, over all windows. -/
theorem oscillator_density_of_pack_rows (P : MPack) (X : TPack) (hK : 0 < P.K) (hD : 0 < P.D) (hS : P.num.startOK = true) (hst : ∀ k < P.K, P.fSt k = true)
    (hx : ∀ a < 64, P.fNext a = true) (hv : WUpTo P X P.nv) (hw : ∀ n < 4096, P.fPair n = true) (ht : ∀ n < 4096, P.fTie X n = true)
    (hall : ∀ n < 4096, P.fFull n = true) (p : ℕ) (hp : 0 < p) (x : Config) (hper : life^[p] x = x) :
    ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n ≥ n0, ∀ v : ℤ × ℤ, phaseAvgDensity x p v n ≤ 1 / 2 + (P.eta : ℝ) / P.D / 2 + ε :=
  density_of_pack_rows P X hK hD hS hst hx hv hw ht p hp x hper fun t u => P.win_of_full hall (life^[t] x) u

/-- **Every configuration, periodic or not**, with the rows in the blocks, over all windows. -/
theorem longtime_of_pack_rows (P : MPack) (X : TPack) (hK : 0 < P.K) (hD : 0 < P.D) (hS : P.num.startOK = true) (hst : ∀ k < P.K, P.fSt k = true)
    (hx : ∀ a < 64, P.fNext a = true) (hv : WUpTo P X P.nv) (hw : ∀ n < 4096, P.fPair n = true) (ht : ∀ n < 4096, P.fTie X n = true)
    (hall : ∀ n < 4096, P.fFull n = true) : LongTimeLe (1 / 2 + (P.eta : ℝ) / P.D / 2) := by
  obtain ⟨sil, succ, hr⟩ := MNum.exists_tables (rows_of_fast hx hst hv)
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := window_facts hS hw ht
  have h := MNum.longtime_of_numbered_ties (P.num.withRows sil succ) X.t4 hK hD hS (fun k hk => P.state_of_fast (hst k hk)) hr f1 f2
    (sums_zero hw) (flip_same hw) f3 f4 f5 f6 f7 (P.win_of_full hall)
  rw [← eta_num P]
  exact h

end MPack
end StripRegular

#print axioms StripRegular.MPack.oscillator_density_of_pack_rows
#print axioms StripRegular.MPack.longtime_of_pack_rows
