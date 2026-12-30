import GolDensity.StripMarkedAll
import GolDensity.StripTiesCheck

/-!
# The packed marked certificate with both ties on four columns (2026-12-30, ROADMAP L.5)

Beside the records of `MPack`, two for each window `w` with the number `ix w`:

* `Q`: 8 fields of 48 bits, `ψ (w, z)` for the cells `z` of `y` in the next column, `2^47` added;
* `G`: 64 fields of 48 bits, for the next column letter `d` the odd term and `ψ (w, d % 8)` together, `2^47` added.

A row pays the field `d` of the record `G` of its window and gets back the field `d / 8` of the record `Q` of the window one generation later, so a row costs one field
and one record more than in `fVert`.  `fTie`: the finite tests of the ties, by windows.  `oscillator_density_of_pack_ties`: the density of every oscillator.
-/

open Finset

namespace StripRegular

/-- The records of the ties. -/
structure TPack where
  G : ℕ → ℕ
  Q : ℕ → ℕ

namespace MPack

/-- The ties that the records hold. -/
def _root_.StripRegular.TPack.t4 (X : TPack) : Ties4 where
  ps := fun w z => (fd (X.Q (ix w)) (Nat.mul 48 z) 48 : ℤ) - 140737488355328
  g := fun a b c d => (fd (X.G (ix (a, b, c))) (Nat.mul 48 d) 48 : ℤ) - fd (X.Q (ix (a, b, c))) (Nat.mul 48 (d % 8)) 48

variable (P : MPack) (X : TPack)

/-- One letter `x` that leads to `j`, as `fEdge1`; `gf`, `qf`: the fields of the ties. -/
noncomputable def fEdge41 (pb R x j v ea eb gf qf : ℕ) : Bool :=
  P.fAt1 v j (tg ea) (tg eb) &&
    Nat.ble (Nat.add (Nat.add (Nat.add (Nat.add (fd pb (Nat.mul 3072 (Nat.div x 64)) 48) (fd v 48 48)) (ph ea)) (ph eb)) gf) (Nat.add R qf)

/-- `gr`: the record `G` of the window, `zz`: the first two letters of the next window, `c2`: the last letter of the window. -/
noncomputable def fEdge4 (sa sb pb R gr zz c2 x j : ℕ) : Bool :=
  P.fEdge41 pb R x j (P.V j) (Nat.shiftRight sa (fd offT (Nat.mul 16 x) 16)) (Nat.shiftRight sb (fd offB (Nat.mul 16 x) 16))
    (fd gr (Nat.mul 48 (Nat.mod x 64)) 48) (fd (X.Q (Nat.add zz (rup c2 (Nat.div x 64)))) (Nat.mul 48 (Nat.div (Nat.mod x 64) 8)) 48)

noncomputable def fRead41 (sa sb h r n c0 c1 c2 m0 m1 : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.land (P.fAllowed c1 c2 (rup c0 m0) (rup c1 m1)) (rdT (kd sa))) (rdB (kd sb))) (orB (fun t => Nat.pow 2 (ex r t)) n) &&
    allB (fun t => P.fEdge4 X sa sb (Nat.shiftRight (P.B (ix (c0, c1, c2))) (Nat.mul 48 (Nat.add m0 (Nat.mul 8 m1))))
      (Nat.add h (Nat.add 141836999983104 P.eta)) (X.G (ix (c0, c1, c2))) (Nat.add (Nat.mul 4096 (rup c0 m0)) (Nat.mul 64 (rup c1 m1))) c2 (ex r t) (ej r t)) n

noncomputable def fRead4 (sa sb l l' h r n : ℕ) : Bool :=
  P.fRead41 X sa sb h r n (rjc (Nat.mod (Nat.div l 4096) 64) (Nat.mod (Nat.div l' 4096) 64)) (rjc (Nat.mod (Nat.div l 64) 64) (Nat.mod (Nat.div l' 64) 64))
    (rjc (Nat.mod l 64) (Nat.mod l' 64)) (rjm (Nat.mod (Nat.div l 64) 64) (Nat.mod (Nat.div l' 64) 64)) (rjm (Nat.mod l 64) (Nat.mod l' 64))

noncomputable def fVert42 (a b sa sb h r n : ℕ) : Bool :=
  (P.fSil sa b h r n && P.fSil sb a h r (Nat.add n 2)) && P.fRead4 X sa sb (la sa) (la sb) h r n

noncomputable def fVert41 (i v : ℕ) : Bool :=
  P.fOrd i (fd v 0 24) (fd v 24 24) (P.V (Nat.add i 1)) &&
    P.fVert42 X (fd v 0 24) (fd v 24 24) (P.S (fd v 0 24)) (P.S (fd v 24 24)) (fd v 48 48) (P.E (fd v 96 40)) (fd v 136 16)

noncomputable def fVert4 (i : ℕ) : Bool := P.fVert41 X i (P.V i)

/-! ### Its soundness -/

variable {P X}

theorem tie_num (w w' : ℕ × ℕ × ℕ) (d : ℕ) : P.num.tie4 X.t4 w w' d = (fd (X.G (ix w)) (Nat.mul 48 d) 48 : ℤ) - fd (X.Q (ix w')) (Nat.mul 48 (d / 8)) 48 := by
  unfold MNum.tie4 TPack.t4
  dsimp only
  ring

theorem edge4_of_fast {i x j R c0 c1 c2 m0 m1 : ℕ} (hx : x < 512)
    (ha : MNum.allow (kd (P.S (P.num.vt i))) (MNum.topL (x % 64) (x / 64)) ≠ 0 ∧ MNum.allow (kd (P.S (P.num.vt i))) (MNum.topL (x % 64) (x / 64)) < 64)
    (hb : MNum.allow (kd (P.S (P.num.vb i))) (MNum.botL (x % 64) (x / 64)) ≠ 0 ∧ MNum.allow (kd (P.S (P.num.vb i))) (MNum.botL (x % 64) (x / 64)) < 64)
    (hs : ∀ κ g, MNum.allow κ g ≠ 0 ∧ MNum.allow κ g < 64 → slot κ g = g)
    (hp : ∀ m < 8, P.num.payAtN i m = (fd (Nat.shiftRight (P.B (ix (c0, c1, c2))) (Nat.mul 48 (Nat.add m0 (Nat.mul 8 m1)))) (Nat.mul 3072 m) 48 : ℤ) - 140737488355328)
    (ht : P.num.tie4At X.t4 i x = (fd (X.G (ix (c0, c1, c2))) (Nat.mul 48 (Nat.mod x 64)) 48 : ℤ) -
      fd (X.Q (Nat.add (Nat.add (Nat.mul 4096 (rup c0 m0)) (Nat.mul 64 (rup c1 m1))) (rup c2 (Nat.div x 64)))) (Nat.mul 48 (Nat.div (Nat.mod x 64) 8)) 48)
    (hR : R = fd (P.V i) 48 48 + (141836999983104 + P.eta))
    (h : P.fEdge4 X (P.S (P.num.vt i)) (P.S (P.num.vb i)) (Nat.shiftRight (P.B (ix (c0, c1, c2))) (Nat.mul 48 (Nat.add m0 (Nat.mul 8 m1)))) R
      (X.G (ix (c0, c1, c2))) (Nat.add (Nat.mul 4096 (rup c0 m0)) (Nat.mul 64 (rup c1 m1))) c2 x j = true) :
    P.num.edgeOK4 X.t4 i (x, j) = true := by
  unfold fEdge4 fEdge41 at h
  rw [offT_eq _ hx, offB_eq _ hx] at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h1, h2⟩ := h
  have ea : Nat.shiftRight (P.S (P.num.vt i)) (Nat.add 64 (Nat.mul 64 (MNum.topL (x % 64) (x / 64)))) =
      P.ent (P.num.vt i) (MNum.topL (x % 64) (x / 64)) := by unfold ent; rw [hs _ _ ha]; rfl
  have eb : Nat.shiftRight (P.S (P.num.vb i)) (Nat.add 64 (Nat.mul 64 (MNum.botL (x % 64) (x / 64)))) =
      P.ent (P.num.vb i) (MNum.botL (x % 64) (x / 64)) := by unfold ent; rw [hs _ _ hb]; rfl
  rw [ea, eb] at h1 h2
  unfold MNum.edgeOK4
  rw [Bool.and_eq_true, MNum.isAt_iff, decide_eq_true_eq]
  dsimp only
  rw [P.tab_some ha.1, P.tab_some hb.1, P.phi_some ha.1, P.phi_some hb.1, Nat.add_sub_cancel, Nat.add_sub_cancel, hv_num, hv_num, hp _ (by omega), ht]
  refine ⟨at_of_fast (tg_lt _) (tg_lt _) h1, ?_⟩
  have h2' : fd (Nat.shiftRight (P.B (ix (c0, c1, c2))) (Nat.mul 48 (Nat.add m0 (Nat.mul 8 m1)))) (Nat.mul 3072 (x / 64)) 48 + fd (P.V (j)) 48 48 +
      ph (P.ent (P.num.vt i) (MNum.topL (x % 64) (x / 64))) + ph (P.ent (P.num.vb i) (MNum.botL (x % 64) (x / 64))) +
      fd (X.G (ix (c0, c1, c2))) (Nat.mul 48 (Nat.mod x 64)) 48 ≤
      R + fd (X.Q (Nat.add (Nat.add (Nat.mul 4096 (rup c0 m0)) (Nat.mul 64 (rup c1 m1))) (rup c2 (Nat.div x 64)))) (Nat.mul 48 (Nat.div (Nat.mod x 64) 8)) 48 := h2
  have he : P.num.eta = (P.eta : ℤ) := rfl
  rw [he]
  omega

/-- **The fast test of a vertex with the ties.** -/
theorem vertex4_of_fast (hx : ∀ a < 64, ∀ b < 64, P.nx a b = MNum.spread (MNum.or8 (P.wm a b))) (hst : ∀ k < P.K, P.fSt k = true) {i : ℕ}
    (h : P.fVert4 X i = true) : P.num.vertexOK4 X.t4 i = true := by
  unfold fVert4 fVert41 fVert42 at h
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
  unfold MNum.vertexOK4
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨horder, silOK_of_fast hs1 hs2⟩, ?_⟩
  unfold fRead4 fRead41 at hread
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
  have hall' : ∀ t < fd (P.V i) 136 16, P.fEdge4 X (P.S (P.num.vt i)) (P.S (P.num.vb i))
      (Nat.shiftRight (P.B (ix (P.num.colAt i 0, P.num.colAt i 1, P.num.colAt i 2))) (Nat.mul 48 (Nat.add (P.num.markAt i 1) (Nat.mul 8 (P.num.markAt i 2)))))
      (Nat.add (fd (P.V i) 48 48) (Nat.add 141836999983104 P.eta))
      (X.G (ix (P.num.colAt i 0, P.num.colAt i 1, P.num.colAt i 2)))
      (Nat.add (Nat.mul 4096 (rup (P.num.colAt i 0) (P.num.markAt i 1))) (Nat.mul 64 (rup (P.num.colAt i 1) (P.num.markAt i 2)))) (P.num.colAt i 2)
      (ex (P.E (fd (P.V i) 96 40)) t) (ej (P.E (fd (P.V i) 96 40)) t) = true := by
    rw [e0, e1, e2, f1, f2]; exact hall
  have hmask' : Nat.land (Nat.land (P.fAllowed (P.num.colAt i 1) (P.num.colAt i 2) (upC (P.num.colAt i 0) (P.num.markAt i 1)) (upC (P.num.colAt i 1) (P.num.markAt i 2)))
      (rdT (kd (P.S (P.num.vt i))))) (rdB (kd (P.S (P.num.vb i)))) = lmask ((P.num.succ i).map Prod.fst) := by
    rw [e0, e1, e2, f1, f2]
    refine Eq.trans hmask ?_
    apply Nat.eq_of_testBit_eq
    intro x
    rw [Bool.eq_iff_iff, testBit_orB, testBit_lmask]
    show (∃ k < _, Nat.testBit (2 ^ _) x = true) ↔ x ∈ ((List.range (fd (P.V i) 136 16)).map fun t => (ex (P.E (fd (P.V i) 96 40)) t, ej (P.E (fd (P.V i) 96 40)) t)).map Prod.fst
    simp only [Nat.testBit_two_pow, decide_eq_true_eq, List.mem_map, List.mem_range, exists_exists_and_eq_and]
  have c0 : P.num.colAt i 0 < 64 := jc_lt _ _
  have c1 : P.num.colAt i 1 < 64 := jc_lt _ _
  have c2 : P.num.colAt i 2 < 64 := jc_lt _ _
  have m1 : P.num.markAt i 1 < 8 := jm_lt _ _
  have m2 : P.num.markAt i 2 < 8 := jm_lt _ _
  have hup : ∀ c < 64, ∀ m < 8, upC c m < 64 := by decide +kernel
  rw [nxOK_spec hx (hup _ c1 _ m2) (hup _ c2), rdT_eq _ (kind6 _ ha), rdB_eq _ (kind6 _ hb)] at hmask'
  unfold MNum.readOK4
  rw [Bool.and_eq_true, Nat.beq_eq, List.all_eq_true]
  refine ⟨hmask', fun e he => ?_⟩
  have hbit := (testBit_lmask _ _).mpr (List.mem_map_of_mem (f := Prod.fst) he)
  rw [← hmask'] at hbit
  change Nat.testBit ((P.num.allowed _ _ _ _ _ &&& MNum.reads MNum.topL _) &&& MNum.reads MNum.botL _) _ = true at hbit
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true] at hbit
  have r1 := mem_reads hbit.1.2
  have r2 := mem_reads hbit.2
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
  exact edge4_of_fast r1.1 r1.2 r2.2 slot_read (fun m hm => pay_fast _ _ _ _ _ _ c0 c1 c2 m1 m2 hm) (tie_num _ _ _) rfl (hall' t (List.mem_range.mp ht))

/-! ### The tests of the ties, by windows -/

/-- `udC d` and `udM z` from tables of bytes. -/
def ucTab : ℕ := 3311697288549779590681811080314342545810458444575319017588665817956389634762813848733090376838847790491288395504010745675763241223936849980474429527950336
def umTab : ℕ := 505253085149529088
def uc (d : ℕ) : ℕ := fd ucTab (Nat.mul 8 d) 8
def um (z : ℕ) : ℕ := fd umTab (Nat.mul 8 z) 8

theorem uc_eq : ∀ d < 64, uc d = udC d := by decide +kernel
theorem um_eq : ∀ z < 8, um z = udM z := by decide +kernel

variable (P X)

/-- The odd term of four columns and of the same columns read backwards sum to nothing; `g'`, `q'`: the records of the window `(d, c, b)`. -/
def fOdd (g' q' gf qf a : ℕ) : Bool := Nat.beq (Nat.add (fd g' (Nat.mul 48 a) 48) gf) (Nat.add (fd q' (Nat.mul 48 (Nat.mod a 8)) 48) qf)

/-- One window: `g`, `q` its records, `gu`, `qu` those of the window upside down, `w` the letters after `(b, c)`. -/
noncomputable def fTie1 (g q gu qu a b c w : ℕ) : Bool :=
  allB (fun z => Nat.beq (fd qu (Nat.mul 48 (um z)) 48) (fd q (Nat.mul 48 z) 48)) 8 &&
    allB (fun d => selB (tb w d) (Nat.beq (fd gu (Nat.mul 48 (uc d)) 48) (fd g (Nat.mul 48 d) 48) &&
      fOdd (X.G (ix (d, c, b))) (X.Q (ix (d, c, b))) (fd g (Nat.mul 48 d) 48) (fd q (Nat.mul 48 (Nat.mod d 8)) 48) a) true) 64

noncomputable def fTie2 (a b w : ℕ) : Bool :=
  allB (fun c => selB (tb w c) (fTie1 X (X.G (ix (a, b, c))) (X.Q (ix (a, b, c))) (X.G (ix (uc a, uc b, uc c))) (X.Q (ix (uc a, uc b, uc c))) a b c (P.wm b c)) true) 64

/-- All windows `(n / 64, n % 64, c)`. -/
noncomputable def fTie (n : ℕ) : Bool := P.fTie2 X (Nat.div n 64) (Nat.mod n 64) (P.wm (Nat.div n 64) (Nat.mod n 64))

variable {P X}

theorem tie_spec (ht : ∀ n < 4096, P.fTie X n = true) {a b c : ℕ} (h : P.num.Win (a, b, c) = true) :
    (∀ z < 8, fd (X.Q (ix (udW (a, b, c)))) (Nat.mul 48 (udM z)) 48 = fd (X.Q (ix (a, b, c))) (Nat.mul 48 z) 48) ∧
    ∀ d, P.num.Win (b, c, d) = true →
      fd (X.G (ix (udW (a, b, c)))) (Nat.mul 48 (udC d)) 48 = fd (X.G (ix (a, b, c))) (Nat.mul 48 d) 48 ∧
      fd (X.G (ix (d, c, b))) (Nat.mul 48 a) 48 + fd (X.G (ix (a, b, c))) (Nat.mul 48 d) 48 =
        fd (X.Q (ix (d, c, b))) (Nat.mul 48 (a % 8)) 48 + fd (X.Q (ix (a, b, c))) (Nat.mul 48 (d % 8)) 48 := by
  obtain ⟨ha, hb, hc, h⟩ := (win_iff a b c).mp h
  have := ht (64 * a + b) (by omega)
  have e1 : Nat.div (64 * a + b) 64 = a := by show (64 * a + b) / 64 = a; omega
  have e2 : Nat.mod (64 * a + b) 64 = b := by show (64 * a + b) % 64 = b; omega
  unfold fTie fTie2 at this
  rw [e1, e2] at this
  have := allB_iff.mp this c hc
  rw [h, selB_eq, ite_eq_left rfl, uc_eq _ ha, uc_eq _ hb, uc_eq _ hc] at this
  unfold fTie1 at this
  rw [Bool.and_eq_true] at this
  obtain ⟨t1, t2⟩ := this
  refine ⟨fun z hz => ?_, fun d hd => ?_⟩
  · have := allB_iff.mp t1 z hz
    rw [Nat.beq_eq, um_eq _ hz] at this
    exact this
  · obtain ⟨_, _, hd', hd⟩ := (win_iff b c d).mp hd
    have := allB_iff.mp t2 d hd'
    rw [hd, selB_eq, ite_eq_left rfl, Bool.and_eq_true, Nat.beq_eq, uc_eq _ hd'] at this
    unfold fOdd at this
    rw [Nat.beq_eq] at this
    exact this

theorem mirW_mv3 {w : ℕ × ℕ × ℕ} (h : w.1 < 64 ∧ w.2.1 < 64 ∧ w.2.2 < 64) : mirW w = mv3 (false, true, false) w := by
  have key : ∀ c < 64, c = bitk c 0 + 2 * bitk c 1 + 4 * bitk c 2 + 8 * bitk c 3 + 16 * bitk c 4 + 32 * bitk c 5 := by decide +kernel
  exact Prod.ext (key _ h.2.2) (Prod.ext (key _ h.2.1) (key _ h.1))

/-- **Density of every oscillator from a packed marked certificate with both ties on four columns**: tests of the start, of every state, of every
vertex, and of every pair of column letters.  The bound holds for every oscillator all of whose windows, in all generations, lie in the set of the certificate. -/
theorem density_of_pack_ties (P : MPack) (X : TPack) (hK : 0 < P.K) (hD : 0 < P.D) (hS : P.num.startOK = true) (hst : ∀ k < P.K, P.fSt k = true)
    (hx : ∀ a < 64, P.fNext a = true) (hv : ∀ i < P.nv, P.fVert4 X i = true) (hw : ∀ n < 4096, P.fPair n = true) (ht : ∀ n < 4096, P.fTie X n = true)
    (p : ℕ) (hp : 0 < p) (x : Config) (hper : life^[p] x = x) (hwin : ∀ t u, P.num.Win (W3 (life^[t] x) u) = true) :
    ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n ≥ n0, ∀ v : ℤ × ℤ, phaseAvgDensity x p v n ≤ 1 / 2 + (P.eta : ℝ) / P.D / 2 + ε := by
  have hx' : ∀ a < 64, ∀ b < 64, P.nx a b = MNum.spread (MNum.or8 (P.wm a b)) := by
    intro a ha b hb
    have := hx a ha
    unfold fNext at this
    rw [List.all_eq_true] at this
    exact Nat.beq_eq.mp (this b (List.mem_range.mpr hb))
  have h := MNum.density_of_numbered_ties P.num X.t4 hK hD hS (fun k hk => P.state_of_fast (hst k hk)) (fun i hi => vertex4_of_fast hx' hst (hv i hi)) ?_ ?_
    (sums_zero hw) (flip_same hw) ?_ ?_ ?_ ?_ ?_ p hp x hper ?_
  · intro ε hε
    obtain ⟨n0, hn⟩ := h ε hε
    refine ⟨n0, fun n hn' v => ?_⟩
    have := hn n hn' v
    have e : ((P.num.eta : ℤ) : ℝ) = (P.eta : ℝ) := by show (((P.eta : ℕ) : ℤ) : ℝ) = _; push_cast; rfl
    rw [e] at this
    exact this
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
  · intro t s u
    rw [W3_lmap]
    exact (im_spec (pair_spec hw (hwin t _)).1 s).1

/-- **Density of every oscillator, of any period**, from a packed marked certificate with both ties over all windows. -/
theorem oscillator_density_of_pack_ties (P : MPack) (X : TPack) (hK : 0 < P.K) (hD : 0 < P.D) (hS : P.num.startOK = true) (hst : ∀ k < P.K, P.fSt k = true)
    (hx : ∀ a < 64, P.fNext a = true) (hv : ∀ i < P.nv, P.fVert4 X i = true) (hw : ∀ n < 4096, P.fPair n = true) (ht : ∀ n < 4096, P.fTie X n = true)
    (hall : ∀ n < 4096, P.fFull n = true) (p : ℕ) (hp : 0 < p) (x : Config) (hper : life^[p] x = x) :
    ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n ≥ n0, ∀ v : ℤ × ℤ, phaseAvgDensity x p v n ≤ 1 / 2 + (P.eta : ℝ) / P.D / 2 + ε :=
  density_of_pack_ties P X hK hD hS hst hx hv hw ht p hp x hper fun t u => P.win_of_full hall (life^[t] x) u

end MPack

end StripRegular

#print axioms StripRegular.MPack.oscillator_density_of_pack_ties
