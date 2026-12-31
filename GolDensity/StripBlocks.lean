import GolDensity.StripTiesRows
import GolDensity.StripLanes

/-!
# Many rows of a marked certificate at once (2026-12-31, ROADMAP I.3)

The sources whose two states have the same last letters pay the same for a letter and go to targets with the same last letters.  So a block of them is one number of
lanes, one lane a source: its lane is `k * S + l` for the `k`-th upper and the `l`-th lower state of the block.  For one letter the kernel then forms

* `TT`: in every lane the pair of states to which the letter leads,
* `D`: in every lane the potential of the source and what the row allows, less all that is paid, `2^63` added,

and for every target `j` that occurs, two operations tell the lanes whose pair is that of `j`, and those where `D` leaves room for the potential of `j` (`bT1`).  Every lane
of a source must be told by some target (`bTest`).  A silent step is tested in the same way.  The cost is one step a target of a letter instead of one a row.

A pair of states may be stored more than once: then the smallest potential counts (`StripRepeat`).  So the vertices may be numbered block by block.
-/

open Finset

namespace StripRegular
namespace MPack

variable (P : MPack) (X : TPack)

/-! ### The test -/

/-- `F e` with `e` evaluated first, for numbers. -/
noncomputable def seqN (F : ℕ → ℕ) (e : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun n _ => F n) (Nat.add e 1)
/-- A sum. -/
noncomputable def loopN (f : ℕ → ℕ) (n : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun k acc => Nat.add acc (f k)) n
/-- `F a` for every member of a list. -/
noncomputable def allL {α : Type} (F : α → Bool) (l : List α) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun a _ ih => Bool.rec (motive := fun _ => Bool) false ih (F a)) l

/-- The lanes whose target is the vertex with the record `v` (`sw`: turned round) and that have room for its potential. -/
noncomputable def bT1 (O M TT D sw v : ℕ) : ℕ :=
  Nat.land (Nat.sub M (Nat.xor TT (Nat.mul (selN (Nat.beq sw 0) (fd v 0 48) (Nat.add (fd v 24 24) (Nat.mul 16777216 (fd v 0 24)))) O)))
    (Nat.sub D (Nat.mul (fd v 48 48) O))
/-- `W`: the records of the vertices that are targets of the block, `L` of them; `w`: 19 bits for the place of one, and whether it is turned round. -/
noncomputable def bT2 (W L O M TT D w : ℕ) : ℕ :=
  selN (Nat.blt (Nat.mod w 524288) L) (seqN (bT1 O M TT D (Nat.div w 524288)) (fd W (Nat.mul 96 (Nat.mod w 524288)) 96)) 0
/-- A list of targets `z`: 12 bits for a letter, 12 for their number, then 20 for each. -/
noncomputable def bT (W L O M TT D z n : ℕ) : ℕ := orB (fun k => seqN (bT2 W L O M TT D) (fd z (Nat.add 24 (Nat.mul 20 k)) 20)) n
noncomputable def bTest (W L O M PR z TT D : ℕ) : Bool := seqB (fun g => Nat.beq (Nat.land g PR) PR) (bT W L O M TT D z (fd z 12 12))

/-- One column of the entries of the upper states, over all lanes. -/
noncomputable def col (T MA OB q : ℕ) : ℕ := Nat.mul (Nat.land (Nat.shiftRight T q) MA) OB
/-- One column of the entries of the lower states. -/
noncomputable def bRow (nb BB SB u : ℕ) : ℕ := loopN (fun l => Nat.shiftLeft (fd BB (Nat.mul 64 (Nat.add (Nat.mul l SB) u)) 64) (Nat.mul 64 l)) nb
noncomputable def bTB (RB OB OA : ℕ) : ℕ := Nat.mul (Nat.mul (Nat.land RB (Nat.mul 16777215 OB)) 16777216) OA
noncomputable def bFB (RB OB OA : ℕ) : ℕ := Nat.mul (Nat.land (Nat.shiftRight RB 24) (Nat.mul 1099511627775 OB)) OA

/-- One letter `x`, the first field of `z`. -/
noncomputable def bX (W L O M PR MA OB TA FA HR pb gr QQ ub SS TB FB z : ℕ) : Bool :=
  seqB (fun x => seqB (fun q => (Nat.beq (fd offB (Nat.mul 16 x) 16) ub && Nat.blt q SS) &&
    seqB (fun TT => seqB (bTest W L O M PR z TT)
        (Nat.sub (Nat.add HR (Nat.mul (fd QQ (Nat.add (Nat.mul 384 (Nat.div x 64)) (Nat.mul 48 (Nat.div (Nat.mod x 64) 8))) 48) O))
          (Nat.add (Nat.add (col FA MA OB q) FB) (Nat.mul (Nat.add (fd pb (Nat.mul 3072 (Nat.div x 64)) 48) (fd gr (Nat.mul 48 (Nat.mod x 64)) 48)) O))))
      (Nat.add (col TA MA OB q) TB)) (Nat.sub (fd offT (Nat.mul 16 x) 16) 64)) (fd z 0 12)

/-- The letters whose lower part is `p.1`. -/
noncomputable def bU (W L O M PR MA OB OA TA FA HR BB nb SB pb gr QQ SS : ℕ) (p : ℕ × List ℕ) : Bool :=
  Nat.blt p.1 SB && seqB (fun RB => seqB (fun TB => seqB (fun FB => allL (bX W L O M PR MA OB TA FA HR pb gr QQ (Nat.add 64 (Nat.mul 64 p.1)) SS TB FB) p.2)
    (bFB RB OB OA)) (bTB RB OB OA)) (bRow nb BB SB p.1)

noncomputable def mask1 (l : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun z _ ih => Nat.lor (Nat.pow 2 (fd z 0 12)) ih) l
/-- The letters of a block. -/
noncomputable def maskL (l : List (ℕ × List ℕ)) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun p _ ih => Nat.lor (mask1 p.2) ih) l

/-- The records `Q` of the windows `zz + rup c2 m`, `m < 8`, one after the other; only those that `mq` names, 0 for the others (what a window gives back is then missing: the test is
stricter). -/
noncomputable def bQQ (mq zz c2 : ℕ) : ℕ :=
  loopN (fun m => selN (tb mq m) (Nat.shiftLeft (fd (X.Q (Nat.add zz (rup c2 m))) 0 384) (Nat.mul 384 m)) 0) 8

noncomputable def bRead1 (mq W L O M PR MA OB OA TA FA HR BB nb SB SS ka kb : ℕ) (l : List (ℕ × List ℕ)) (c0 c1 c2 m0 m1 : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.land (P.fAllowed c1 c2 (rup c0 m0) (rup c1 m1)) (rdT ka)) (rdB kb)) (maskL l) &&
    seqB (fun pb => seqB (fun gr => seqB (fun QQ => allL (bU W L O M PR MA OB OA TA FA HR BB nb SB pb gr QQ SS) l)
      (bQQ X mq (Nat.add (Nat.mul 4096 (rup c0 m0)) (Nat.mul 64 (rup c1 m1))) c2)) (X.G (ix (c0, c1, c2))))
      (Nat.shiftRight (P.B (ix (c0, c1, c2))) (Nat.mul 48 (Nat.add m0 (Nat.mul 8 m1))))

noncomputable def bRead (mq W L O M PR MA OB OA TA FA HR BB nb SB SS ka kb : ℕ) (r : List (ℕ × List ℕ)) (l l' : ℕ) : Bool :=
  P.bRead1 X mq W L O M PR MA OB OA TA FA HR BB nb SB SS ka kb r
    (rjc (Nat.mod (Nat.div l 4096) 64) (Nat.mod (Nat.div l' 4096) 64)) (rjc (Nat.mod (Nat.div l 64) 64) (Nat.mod (Nat.div l' 64) 64))
    (rjc (Nat.mod l 64) (Nat.mod l' 64)) (rjm (Nat.mod (Nat.div l 64) 64) (Nat.mod (Nat.div l' 64) 64)) (rjm (Nat.mod l 64) (Nat.mod l' 64))

/-- The states `A` as a column, the states `B` as a row. -/
noncomputable def bAV (na S A OB : ℕ) : ℕ := Nat.mul (loopN (fun k => Nat.shiftLeft (fd A (Nat.mul 24 k) 24) (Nat.mul (Nat.mul 64 S) k)) na) OB
noncomputable def bBV (nb B OA : ℕ) : ℕ := Nat.mul (Nat.mul (loopN (fun l => Nat.shiftLeft (fd B (Nat.mul 24 l) 24) (Nat.mul 64 l)) nb) 16777216) OA

/-- The silent step with the entry `p` of the upper states, and of the lower ones. -/
noncomputable def bSilT (W L O M PR MA OB OA TA FA HM nb B SS p z : ℕ) : Bool :=
  Nat.blt (Nat.mul 64 p) SS && seqB (fun TT => seqB (bTest W L O M PR z TT) (Nat.sub (Nat.add HM (Nat.mul 549755813888 O)) (col FA MA OB (Nat.mul 64 p))))
    (Nat.add (col TA MA OB (Nat.mul 64 p)) (bBV nb B OA))
noncomputable def bSilB (W L O M PR OB OA HM BB na nb S SB A p z : ℕ) : Bool :=
  Nat.blt p SB && seqB (fun RB => seqB (fun TT => seqB (bTest W L O M PR z TT) (Nat.sub (Nat.add HM (Nat.mul 549755813888 O)) (bFB RB OB OA)))
    (Nat.add (bAV na S A OB) (bTB RB OB OA))) (bRow nb BB SB p)
noncomputable def bSil (κ : ℕ) (f : ℕ → ℕ → Bool) (z z' : ℕ) : Bool :=
  selB (Nat.beq κ 3) (f 16 z) (selB (Nat.beq κ 2) (f 0 z && f 1 z') true)

/-- A block: `ns` sources; `na` upper and `nb` lower states, the lists `A`, `B`; `S` lanes a row, `SB` entries of a lower state; the lanes `s` of the sources, 16 bits
each, rising, `na * S` at the end; the targets of the silent steps; the letters by their lower part, each with its targets; `mq`: the marks that occur in the letters; the `q` chunks of 1024 vertices `cs`, 32 bits
each, in which the targets lie; `qs`: in how many chunks the sources lie. -/
structure Blk where
  ns : ℕ
  na : ℕ
  nb : ℕ
  S : ℕ
  SB : ℕ
  A : ℕ
  B : ℕ
  s : ℕ
  z0 : ℕ
  z1 : ℕ
  z2 : ℕ
  z3 : ℕ
  mq : ℕ
  q : ℕ
  cs : ℕ
  qs : ℕ
  l : List (ℕ × List ℕ)

noncomputable def bK (mq W L na nb S SB A B z0 z1 z2 z3 : ℕ) (l : List (ℕ × List ℕ)) (ka kb l0 l1 O OA OB BB M TA FA MA HM PR SS : ℕ) : Bool :=
  (bSil ka (bSilT W L O M PR MA OB OA TA FA HM nb B SS) z0 z1 && bSil kb (bSilB W L O M PR OB OA HM BB na nb S SB A) z2 z3) &&
    seqB (fun HR => P.bRead X mq W L O M PR MA OB OA TA FA HR BB nb SB SS ka kb l l0 l1) (Nat.add HM (Nat.mul (Nat.add 141836999983104 P.eta) O))

noncomputable def bJ (mq W L na nb S SB A B z0 z1 z2 z3 : ℕ) (l : List (ℕ × List ℕ)) (ka kb l0 l1 O OA OB BA BB H : ℕ) : Bool :=
  seqB (fun M => seqB (fun TA => seqB (fun FA => seqB (fun MA => seqB (fun HM => seqB (fun PR => seqB (fun SS =>
    P.bK X mq W L na nb S SB A B z0 z1 z2 z3 l ka kb l0 l1 O OA OB BB M TA FA MA HM PR SS)
    (Nat.mul 64 S)) (Nat.land H M)) (Nat.lor H M)) (Nat.mul OA 18446744073709551615)) (Nat.land (Nat.shiftRight BA 24) (Nat.mul 1099511627775 O)))
    (Nat.land BA (Nat.mul 16777215 O))) (Nat.mul 9223372036854775808 O)

/-- The entries of a state, from the record `v`: the sources of the block must have the class `cl` (kind and last letters). -/
noncomputable def bS (S : ℕ) (cl : ℕ) (src : ℕ → ℕ) (k : ℕ → Bool) (n : ℕ) : Bool :=
  loopB (fun v _ => Nat.beq (fd v 24 40) cl) (fun v e => Nat.shiftLeft (fd v 64 (Nat.mul 64 S)) (Nat.mul (Nat.mul 64 S) e)) src k n 0

/-- One source, with the record `v`, in the lane `o` before the lane `o'`. -/
noncomputable def bV1 (nb S A B v o o' : ℕ) : Bool :=
  ((Nat.beq (fd v 0 24) (fd A (Nat.mul 24 (Nat.div o S)) 24) && Nat.beq (fd v 24 24) (fd B (Nat.mul 24 (Nat.mod o S)) 24)) && (Nat.blt (Nat.mod o S) nb && Nat.blt o o')) &&
    (Nat.ble (fd v 0 24) (fd v 24 24) && Nat.blt (fd v 24 24) P.K)
/-- The chunks `id 0, …, id (q - 1)` of 1024 records of 96 bits each, as one number; `nc` chunks exist. -/
noncomputable def bW (C : ℕ → ℕ) (nc : ℕ) (id : ℕ → ℕ) (k : ℕ → Bool) (q : ℕ) : Bool :=
  loopB (fun _ e => Nat.blt (id e) nc) (fun v e => Nat.shiftLeft (fd v 0 98304) (Nat.mul 98304 e)) (fun e => C (id e)) k q 0

/-- `VS`: records, that of the first source at the place `r0`. -/
noncomputable def bV (VS r0 ns nb S A B s : ℕ) (k : ℕ → Bool) : Bool :=
  loopB (fun v e => seqB (fun o => P.bV1 nb S A B v o (fd s (Nat.mul 16 (Nat.add e 1)) 16)) (fd s (Nat.mul 16 e) 16))
    (fun v e => Nat.shiftLeft (Nat.add 9223372036854775808 (fd v 48 48)) (Nat.mul 64 (fd s (Nat.mul 16 e) 16))) (fun e => fd VS (Nat.mul 96 (Nat.add r0 e)) 96) k ns 0

noncomputable def blk1 (r : Blk) (ns na nb S SB sa sb W L VS r0 : ℕ) : Bool :=
  ((Nat.ble nb S && Nat.blt 0 S) && (Nat.blt 0 SB && Nat.ble P.eta 140737488355328)) && (Nat.beq (fd r.s (Nat.mul 16 ns) 16) (Nat.mul na S) &&
    seqB (fun O => seqB (fun OA => seqB (fun OB =>
      bS S (fd sa 24 40) (fun k => P.S (fd r.A (Nat.mul 24 k) 24)) (fun BA => bS SB (fd sb 24 40) (fun k => P.S (fd r.B (Nat.mul 24 k) 24)) (fun BB =>
        P.bV VS r0 ns nb S r.A r.B r.s (P.bJ X r.mq W L na nb S SB r.A r.B r.z0 r.z1 r.z2 r.z3 r.l (kd sa) (kd sb) (la sa) (la sb) O OA OB BA BB)) nb) na)
      (ones nb 64)) (ones na (Nat.mul 64 S))) (ones (Nat.mul na S) 64))

/-- **The test of a block** whose sources are the vertices `i0, i0 + 1, …`; the records of the vertices come in `nc` chunks `C`. -/
noncomputable def blk (C : ℕ → ℕ) (nc : ℕ) (r : Blk) (i0 : ℕ) : Bool :=
  Nat.ble (Nat.add (Nat.mod i0 1024) r.ns) (Nat.mul 1024 r.qs) &&
    seqB (fun c0 => bW C nc (Nat.add c0) (fun VS => bW C nc (fun e => fd r.cs (Nat.mul 32 e) 32) (fun W => seqB (fun sa => seqB (fun sb =>
      P.blk1 X r r.ns r.na r.nb r.S r.SB sa sb W (Nat.mul 1024 r.q) VS (Nat.mod i0 1024)) (P.S (fd r.B 0 24))) (P.S (fd r.A 0 24))) r.q) r.qs) (Nat.div i0 1024)

/-- A list of blocks, one after the other. -/
noncomputable def bAll (C : ℕ → ℕ) (nc : ℕ) (l : List Blk) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true) (fun r _ ih i => seqB (fun i => P.blk X C nc r i && ih (Nat.add i r.ns)) i) l

/-! ### Its soundness: the test of a list of targets -/

theorem seqN_eq (F : ℕ → ℕ) (e : ℕ) : seqN F e = F e := rfl

theorem loopN_eq (f : ℕ → ℕ) (n : ℕ) : loopN f n = ∑ k ∈ range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]; rfl

theorem allL_iff {α : Type} {F : α → Bool} {l : List α} : allL F l = true ↔ ∀ a ∈ l, F a = true := by
  induction l with
  | nil => exact ⟨fun _ a ha => by simp at ha, fun _ => rfl⟩
  | cons b l ih =>
    have e : allL F (b :: l) = Bool.rec (motive := fun _ => Bool) false (allL F l) (F b) := rfl
    rw [e]
    cases hb : F b with
    | false => exact ⟨fun h => absurd (show false = true from h) (by decide), fun h => by have := h b (List.mem_cons_self ..); rw [hb] at this; exact this⟩
    | true =>
      show allL F l = true ↔ _
      rw [ih, List.forall_mem_cons]; exact ⟨fun h => ⟨hb, h⟩, fun h => h.2⟩

theorem fd_fd (x s w t u : ℕ) (h : t + u ≤ w) : fd (fd x s w) t u = fd x (s + t) u := by
  apply Nat.eq_of_testBit_eq; intro b
  unfold fd
  change (((x >>> s) % 2 ^ w) >>> t % 2 ^ u).testBit b = ((x >>> (s + t)) % 2 ^ u).testBit b
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
  by_cases hb : b < u
  · rw [show s + (t + b) = s + t + b by omega]; simp [hb, show t + b < w by omega]
  · simp [hb]

theorem fd_sr (x s t u : ℕ) : fd (Nat.shiftRight x s) t u = fd x (s + t) u := fd_shift x s t u

theorem tg_eq (x s : ℕ) : tg (Nat.shiftRight x s) = fd (fd x s 64) 0 24 := by
  rw [fd_fd _ _ _ _ _ (by norm_num), ← fd_sr]; rfl
theorem ph_eq (x s : ℕ) : ph (Nat.shiftRight x s) = fd (fd x s 64) 24 40 := by
  rw [fd_fd _ _ _ _ _ (by norm_num), ← fd_sr]; rfl

theorem bit_lsum {f : ℕ → ℕ} {m c : ℕ} (hf : ∀ c < m, f c < 2 ^ 64) (hc : c < m) : (lsum f m).testBit (64 * c + 63) = (f c).testBit 63 := by
  rw [← testBit_lane _ _ _ (by norm_num), lane_lsum hf hc]

variable {P X}

theorem bT1_ok {m : ℕ} {t d : ℕ → ℕ} (ht : ∀ c < m, t c < 2 ^ 48) (hd : ∀ c < m, 2 ^ 48 ≤ d c ∧ d c < 2 ^ 64) {sw j c : ℕ} (hc : c < m) (hj : j < P.nv)
    (h : (bT1 (ones m 64) (Nat.mul 9223372036854775808 (ones m 64)) (lsum t m) (lsum d m) sw (P.V j)).testBit (64 * c + 63) = true) :
    P.fAt1 (P.V j) j (t c % 16777216) (t c / 16777216) = true ∧ 2 ^ 63 + fd (P.V j) 48 48 ≤ d c := by
  unfold bT1 at h
  generalize hk : selN (Nat.beq sw 0) (fd (P.V j) 0 48) (Nat.add (fd (P.V j) 24 24) (Nat.mul 16777216 (fd (P.V j) 0 24))) = key at h
  have f0 := fd_lt (P.V j) 0 24
  have f1 := fd_lt (P.V j) 24 24
  have f48 : fd (P.V j) 0 48 = fd (P.V j) 0 24 + 16777216 * fd (P.V j) 24 24 := by
    rw [fd_def, fd_def, fd_def, show (48 : ℕ) = 24 + 24 by norm_num, pow_add, Nat.mod_mul]; norm_num
  have hkey : key < 2 ^ 48 := by
    rw [← hk, selN_eq]
    split_ifs
    · exact fd_lt _ _ _
    · show fd (P.V j) 24 24 + 16777216 * fd (P.V j) 0 24 < _
      norm_num at f0 f1 ⊢; omega
  have hh := fd_lt (P.V j) 48 48
  have hx : ∀ c < m, Nat.xor (t c) key < 2 ^ 48 := fun c hc => Nat.xor_lt_two_pow (ht c hc) hkey
  change Nat.testBit (_ &&& _) _ = true at h
  rw [Nat.testBit_and, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  rw [rep_lsum, rep_lsum, lsum_xor (fun c hc => lt_trans (ht c hc) (by norm_num)) (fun _ _ => lt_trans hkey (by norm_num))] at h1
  change Nat.testBit (_ - _) _ = true at h1
  rw [lsum_sub (fun c hc => by have := hx c hc; norm_num at this ⊢; omega), bit_lsum (fun c _ => lt_of_le_of_lt (Nat.sub_le _ _) (by norm_num)) hc] at h1
  rw [rep_lsum] at h2
  change Nat.testBit (_ - _) _ = true at h2
  rw [lsum_sub (fun c hc => by have := (hd c hc).1; omega), bit_lsum (fun c hc => lt_of_le_of_lt (Nat.sub_le _ _) (hd c hc).2) hc] at h2
  have g1 := Nat.ge_two_pow_of_testBit h1
  have g2 := Nat.ge_two_pow_of_testBit h2
  have hxc := hx c hc
  have e0 : Nat.xor (t c) key = 0 := by
    generalize Nat.xor (t c) key = y at g1 hxc
    omega
  have e1 : t c = key := Nat.xor_eq_zero_iff.mp e0
  refine ⟨?_, by have := (hd c hc).1; omega⟩
  unfold fAt1
  rw [Nat.blt_eq.mpr hj, Bool.true_and, selB_eq, e1, ← hk, selN_eq]
  by_cases hs : Nat.beq sw 0 = true
  · rw [ite_eq_left hs, ite_eq_left]
    rw [Nat.beq_eq]; exact (Nat.mod_add_div _ _).symm
  · rw [ite_eq_right hs]
    have q1 : Nat.add (fd (P.V j) 24 24) (Nat.mul 16777216 (fd (P.V j) 0 24)) % 16777216 = fd (P.V j) 24 24 := by
      show (fd (P.V j) 24 24 + 16777216 * fd (P.V j) 0 24) % 16777216 = _
      rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt f1
    have q2 : Nat.add (fd (P.V j) 24 24) (Nat.mul 16777216 (fd (P.V j) 0 24)) / 16777216 = fd (P.V j) 0 24 := by
      show (fd (P.V j) 24 24 + 16777216 * fd (P.V j) 0 24) / 16777216 = _
      rw [Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt (show _ < 16777216 from f1), Nat.zero_add]
    rw [q1, q2]
    have q3 : Nat.beq (fd (P.V j) 0 48) (Nat.add (fd (P.V j) 0 24) (Nat.mul 16777216 (fd (P.V j) 24 24))) = true := by rw [Nat.beq_eq]; exact f48
    rw [q3]; split_ifs <;> rfl

/-- The first `L` records of `W` are those of vertices. -/
def Recs (P : MPack) (W L : ℕ) : Prop := ∀ e < L, ∃ j < P.nv, P.V j = fd W (96 * e) 96

theorem bTest_ok {m W L : ℕ} (hW : Recs P W L) {t d : ℕ → ℕ} {z PR : ℕ} (ht : ∀ c < m, t c < 2 ^ 48) (hd : ∀ c < m, 2 ^ 48 ≤ d c ∧ d c < 2 ^ 64)
    (h : bTest W L (ones m 64) (Nat.mul 9223372036854775808 (ones m 64)) PR z (lsum t m) (lsum d m) = true) {c : ℕ} (hc : c < m) (hp : PR.testBit (64 * c + 63) = true) :
    ∃ j, P.fAt1 (P.V j) j (t c % 16777216) (t c / 16777216) = true ∧ 2 ^ 63 + fd (P.V j) 48 48 ≤ d c := by
  unfold bTest at h
  rw [seqB_eq, Nat.beq_eq] at h
  have h1 : (Nat.land (bT W L (ones m 64) (Nat.mul 9223372036854775808 (ones m 64)) (lsum t m) (lsum d m) z (fd z 12 12)) PR).testBit (64 * c + 63) = true := by rw [h]; exact hp
  change Nat.testBit (_ &&& _) _ = true at h1
  rw [Nat.testBit_and, Bool.and_eq_true] at h1
  have h2 := h1.1
  unfold bT at h2
  rw [testBit_orB] at h2
  obtain ⟨k, _, h3⟩ := h2
  rw [seqN_eq] at h3
  unfold bT2 at h3
  rw [selN_eq] at h3
  split_ifs at h3 with hL
  · rw [seqN_eq] at h3
    obtain ⟨j, hj, e⟩ := hW _ (Nat.blt_eq.mp hL)
    have e' : fd W (Nat.mul 96 (Nat.mod (fd z (Nat.add 24 (Nat.mul 20 k)) 20) 524288)) 96 = P.V j := e.symm
    rw [e'] at h3
    exact ⟨j, bT1_ok ht hd hc hj h3⟩
  · rw [Nat.zero_testBit] at h3; exact absurd h3 (by decide)

/-- The chunks in one number. -/
theorem bW_ok {C : ℕ → ℕ} {nc q : ℕ} {id : ℕ → ℕ} {k : ℕ → Bool} (hC : ∀ j, P.V j = fd (C (j / 1024)) (96 * (j % 1024)) 96) (h : bW C nc id k q = true) :
    ∃ W, k W = true ∧ ∀ e < 1024 * q, id (e / 1024) < nc ∧ P.V (1024 * id (e / 1024) + e % 1024) = fd W (96 * e) 96 := by
  unfold bW at h
  obtain ⟨h1, h2⟩ := loopB_spec h
  rw [Nat.zero_add] at h2
  have e0 : ∑ e ∈ range q, Nat.shiftLeft (fd (C (id e)) 0 98304) (Nat.mul 98304 e) = ∑ e ∈ range q, fd (C (id e)) 0 98304 * 2 ^ (98304 * e) := by
    refine sum_congr rfl fun e _ => ?_
    change _ <<< (98304 * e) = _
    rw [Nat.shiftLeft_eq]
  rw [e0] at h2
  refine ⟨_, h2, fun e he => ?_⟩
  have hq : e / 1024 < q := Nat.div_lt_of_lt_mul he
  have hr : e % 1024 < 1024 := Nat.mod_lt _ (by norm_num)
  refine ⟨Nat.blt_eq.mp (h1 _ hq), ?_⟩
  rw [hC, show (1024 * id (e / 1024) + e % 1024) / 1024 = id (e / 1024) by omega, show (1024 * id (e / 1024) + e % 1024) % 1024 = e % 1024 by omega]
  have h3 := fd_sum (f := fun e => fd (C (id e)) 0 98304) (w := 98304) (m := q) (fun _ _ => fd_lt _ _ _) hq
  have h4 : 96 * e = 98304 * (e / 1024) + 96 * (e % 1024) := by omega
  rw [h4, ← fd_fd _ _ 98304 _ _ (by omega), h3, fd_fd _ _ _ _ _ (by omega), Nat.zero_add]

/-! ### The vectors of a block -/

/-- The entries of a state, 64 bits each. -/
theorem rec_lsum (v S : ℕ) : fd v 64 (Nat.mul 64 S) = lsum (fun p => fd v (64 + 64 * p) 64) S := by
  rw [eq_lsum (row_lt v 64 S)]
  refine lsum_congr fun p hp => ?_
  show fd (fd v 64 (64 * S)) (64 * p) 64 = _
  rw [fd_fd _ _ _ _ _ (by omega)]

/-- The sum over the states of a block. -/
theorem states_lsum (v : ℕ → ℕ) {S n : ℕ} (hS : 0 < S) : ∑ e ∈ range n, Nat.shiftLeft (fd (v e) 64 (Nat.mul 64 S)) (Nat.mul (Nat.mul 64 S) e) =
    lsum (fun c => fd (v (c / S)) (64 + 64 * (c % S)) 64) (n * S) := by
  rw [← rows_lsum (fun k p => fd (v k) (64 + 64 * p) 64) S n hS]
  refine sum_congr rfl fun e _ => ?_
  rw [rec_lsum]
  change _ <<< (64 * S * e) = _
  rw [Nat.shiftLeft_eq]

theorem bS_ok {S cl n : ℕ} {src : ℕ → ℕ} {k : ℕ → Bool} (hS : 0 < S) (h : bS S cl src k n = true) :
    (∀ e < n, fd (src e) 24 40 = cl) ∧ k (lsum (fun c => fd (src (c / S)) (64 + 64 * (c % S)) 64) (n * S)) = true := by
  unfold bS at h
  obtain ⟨h1, h2⟩ := loopB_spec h
  rw [Nat.zero_add, states_lsum _ hS] at h2
  exact ⟨fun e he => Nat.beq_eq.mp (h1 e he), h2⟩

/-- The row of the entries `u` of the lower states. -/
theorem bRow_lsum {G : ℕ → ℕ → ℕ} {nb SB u : ℕ} (hG : ∀ l p, G l p < 2 ^ 64) (hu : u < SB) :
    bRow nb (lsum (fun c => G (c / SB) (c % SB)) (nb * SB)) SB u = lsum (fun l => G l u) nb := by
  unfold bRow
  rw [loopN_eq]
  refine sum_congr rfl fun l hl => ?_
  have hS : 0 < SB := by omega
  have hc : l * SB + u < nb * SB := by
    calc l * SB + u < l * SB + SB := by omega
      _ = (l + 1) * SB := by ring
      _ ≤ nb * SB := Nat.mul_le_mul_right _ (mem_range.mp hl)
  have e : fd (lsum (fun c => G (c / SB) (c % SB)) (nb * SB)) (Nat.mul 64 (Nat.add (Nat.mul l SB) u)) 64 = G l u := by
    have := lane_lsum (f := fun c => G (c / SB) (c % SB)) (fun _ _ => hG _ _) hc
    rw [show l * SB + u = u + l * SB by ring] at this
    rw [Nat.add_mul_div_right _ _ hS, Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hu, Nat.mod_eq_of_lt hu, Nat.zero_add] at this
    rw [← this]
    show fd _ (64 * (l * SB + u)) 64 = fd _ (64 * (u + l * SB)) 64
    rw [Nat.add_comm (l * SB) u]
  rw [e]
  change _ <<< (64 * l) = _
  rw [Nat.shiftLeft_eq]

theorem fd_mask_lt {x s w : ℕ} : fd x s w < 2 ^ w := fd_lt x s w

/-- The targets of the lower states, over all lanes. -/
theorem bTB_lsum {g : ℕ → ℕ} {S na nb : ℕ} (hg : ∀ l < nb, g l < 2 ^ 64) (hS : 0 < S) (hb : nb ≤ S) :
    bTB (lsum g nb) (ones nb 64) (ones na (Nat.mul 64 S)) = lsum (fun c => if c % S < nb then 16777216 * fd (g (c % S)) 0 24 else 0) (na * S) := by
  unfold bTB
  have h := lsum_fld (f := g) (m := nb) (s := 0) (w := 24) hg (by norm_num)
  have h0 : Nat.land (lsum g nb) (Nat.mul 16777215 (ones nb 64)) = lsum (fun c => fd (g c) 0 24) nb := h
  rw [h0]
  have e : Nat.mul (lsum (fun c => fd (g c) 0 24) nb) 16777216 = lsum (fun c => 16777216 * fd (g c) 0 24) nb := by
    rw [← mul_lsum]; exact Nat.mul_comm _ _
  rw [e, row_lsum _ hS hb]

theorem bFB_lsum {g : ℕ → ℕ} {S na nb : ℕ} (hg : ∀ l < nb, g l < 2 ^ 64) (hS : 0 < S) (hb : nb ≤ S) :
    bFB (lsum g nb) (ones nb 64) (ones na (Nat.mul 64 S)) = lsum (fun c => if c % S < nb then fd (g (c % S)) 24 40 else 0) (na * S) := by
  unfold bFB
  have h : Nat.land (Nat.shiftRight (lsum g nb) 24) (Nat.mul 1099511627775 (ones nb 64)) = lsum (fun c => fd (g c) 24 40) nb :=
    lsum_fld (f := g) (m := nb) (s := 24) (w := 40) hg (by norm_num)
  rw [h, row_lsum _ hS hb]

/-- The states of a block, over all lanes. -/
theorem bBV_lsum {S na nb B : ℕ} (hS : 0 < S) (hb : nb ≤ S) :
    bBV nb B (ones na (Nat.mul 64 S)) = lsum (fun c => if c % S < nb then 16777216 * fd B (24 * (c % S)) 24 else 0) (na * S) := by
  unfold bBV
  rw [loopN_eq]
  have e : Nat.mul (∑ l ∈ range nb, Nat.shiftLeft (fd B (Nat.mul 24 l) 24) (Nat.mul 64 l)) 16777216 = lsum (fun l => 16777216 * fd B (24 * l) 24) nb := by
    rw [Nat.mul_eq, sum_mul]
    refine sum_congr rfl fun l _ => ?_
    change (fd B (24 * l) 24 <<< (64 * l)) * _ = _
    rw [Nat.shiftLeft_eq]; ring
  rw [e, row_lsum _ hS hb]

theorem bAV_lsum {S na nb A : ℕ} (hS : 0 < S) (hb : nb ≤ S) :
    bAV na S A (ones nb 64) = lsum (fun c => if c % S < nb then fd A (24 * (c / S)) 24 else 0) (na * S) := by
  unfold bAV
  rw [loopN_eq, ones_lsum]
  have e : ∑ k ∈ range na, Nat.shiftLeft (fd A (Nat.mul 24 k) 24) (Nat.mul (Nat.mul 64 S) k) = ∑ k ∈ range na, fd A (24 * k) 24 * 2 ^ (64 * S * k) := by
    refine sum_congr rfl fun k _ => ?_
    change fd A (24 * k) 24 <<< (64 * S * k) = _
    rw [Nat.shiftLeft_eq]
  rw [e, Nat.mul_eq, outer_lsum (fun k => fd A (24 * k) 24) _ hS hb]
  exact lsum_congr fun c _ => by simp only [Nat.mul_one]

/-- The sources of a block: their lanes and what lies in them. -/
theorem bV_ok {VS r0 i0 ns na nb S A B s : ℕ} {k : ℕ → Bool} (hVS : ∀ e < ns, fd VS (96 * (r0 + e)) 96 = P.V (i0 + e)) (hlast : fd s (16 * ns) 16 = na * S)
    (h : P.bV VS r0 ns nb S A B s k = true) :
    ∃ w : ℕ → ℕ, k (lsum w (na * S)) = true ∧ (∀ c < na * S, w c = 0 ∨ ∃ h < 2 ^ 48, w c = 2 ^ 63 + h) ∧
      ∀ e < ns, ∃ o < na * S, o % S < nb ∧ fd (P.V (i0 + e)) 0 24 = fd A (24 * (o / S)) 24 ∧ fd (P.V (i0 + e)) 24 24 = fd B (24 * (o % S)) 24 ∧
        fd (P.V (i0 + e)) 0 24 ≤ fd (P.V (i0 + e)) 24 24 ∧ fd (P.V (i0 + e)) 24 24 < P.K ∧ w o = 2 ^ 63 + fd (P.V (i0 + e)) 48 48 := by
  unfold bV at h
  obtain ⟨h1, h2⟩ := loopB_spec h
  have h3 : ∀ e < ns, P.bV1 nb S A B (P.V (i0 + e)) (fd s (16 * e) 16) (fd s (16 * (e + 1)) 16) = true := by
    intro e he
    rw [← hVS e he]; exact h1 e he
  have rise : ∀ e < ns, fd s (16 * e) 16 < fd s (16 * (e + 1)) 16 := by
    intro e he
    have := h3 e he
    unfold bV1 at this
    simp only [Bool.and_eq_true, Nat.blt_eq] at this
    exact this.1.2.2
  have below : ∀ e < ns, fd s (16 * e) 16 < na * S := by
    have key : ∀ d e, e + d + 1 = ns → fd s (16 * e) 16 < na * S := by
      intro d
      induction d with
      | zero => intro e he; have := rise e (by omega); rw [show e + 1 = ns by omega, hlast] at this; exact this
      | succ d ih => intro e he; exact (rise e (by omega)).trans (ih (e + 1) (by omega))
    exact fun e he => key (ns - e - 1) e (by omega)
  have hinj := inj_of_rise (p := fun e => fd s (16 * e) 16) (n := ns) fun e he => rise e (by omega)
  refine ⟨at_ (fun e => 2 ^ 63 + fd (P.V (i0 + e)) 48 48) (fun e => fd s (16 * e) 16) ns, ?_, ?_, ?_⟩
  · rw [← sum_put _ _ _ _ below]
    rw [Nat.zero_add] at h2
    have e : ∑ e ∈ range ns, Nat.shiftLeft (Nat.add 9223372036854775808 (fd (fd VS (Nat.mul 96 (Nat.add r0 e)) 96) 48 48)) (Nat.mul 64 (fd s (Nat.mul 16 e) 16)) =
        ∑ e ∈ range ns, (2 ^ 63 + fd (P.V (i0 + e)) 48 48) * 2 ^ (64 * fd s (16 * e) 16) := by
      refine sum_congr rfl fun e he => ?_
      change (2 ^ 63 + fd (fd VS (96 * (r0 + e)) 96) 48 48) <<< (64 * fd s (16 * e) 16) = _
      rw [hVS e (mem_range.mp he), Nat.shiftLeft_eq]
    rw [← e]; exact h2
  · intro c _
    by_cases hc : ∃ e < ns, fd s (16 * e) 16 = c
    · obtain ⟨e, he, rfl⟩ := hc
      exact Or.inr ⟨_, fd_lt _ _ _, at_eq (f := fun e => 2 ^ 63 + fd (P.V (i0 + e)) 48 48) hinj he⟩
    · push Not at hc; exact Or.inl (at_none hc)
  · intro e he
    have := h3 e he
    unfold bV1 at this
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.ble_eq] at this
    obtain ⟨⟨⟨a1, a2⟩, a3, _⟩, a5, a6⟩ := this
    exact ⟨_, below e he, a3, a1, a2, a5, a6, at_eq (f := fun e => 2 ^ 63 + fd (P.V (i0 + e)) 48 48) hinj he⟩

/-! ### One letter -/

theorem dvec {m : ℕ} {hr f1 f2 : ℕ → ℕ} (Q pg : ℕ) (h : ∀ c < m, f1 c + f2 c + pg ≤ hr c + Q) :
    Nat.sub (Nat.add (lsum hr m) (Nat.mul Q (ones m 64))) (Nat.add (Nat.add (lsum f1 m) (lsum f2 m)) (Nat.mul pg (ones m 64))) =
      lsum (fun c => hr c + Q - (f1 c + f2 c + pg)) m := by
  rw [rep_lsum, rep_lsum]
  show (lsum hr m + lsum (fun _ => Q) m) - ((lsum f1 m + lsum f2 m) + lsum (fun _ => pg) m) = _
  rw [lsum_add, lsum_add, lsum_add, lsum_sub h]

theorem if_lt {p : Prop} [Decidable p] {a B : ℕ} (hB : 0 < B) (h : p → a < B) : (if p then a else 0) < B := by
  split_ifs with hp
  · exact h hp
  · exact hB

theorem bX_ok {O' M' W L : ℕ} (hW : Recs P W L) {na nb S PR pb gr QQ ub z p c : ℕ} {Ta Fa : ℕ → ℕ → ℕ} {tb fb hr : ℕ → ℕ} (hO : O' = ones (na * S) 64) (hM : M' = Nat.mul 9223372036854775808 O')
    (hb : nb ≤ S) (hTa : ∀ k l, Ta k l < 2 ^ 24) (hFa : ∀ k l, Fa k l < 2 ^ 40) (htb : ∀ l, tb l < 2 ^ 24) (hfb : ∀ l, fb l < 2 ^ 40)
    (hhr : ∀ c < na * S, 2 ^ 63 ≤ hr c ∧ hr c < 2 ^ 63 + 2 ^ 50)
    (h : bX W L O' M' PR (Nat.mul (ones na (Nat.mul 64 S)) 18446744073709551615) (ones nb 64) (lsum (fun c => Ta (c / S) (c % S)) (na * S)) (lsum (fun c => Fa (c / S) (c % S)) (na * S))
      (lsum hr (na * S)) pb gr QQ ub (Nat.mul 64 S) (lsum (fun c => if c % S < nb then 16777216 * tb (c % S) else 0) (na * S))
      (lsum (fun c => if c % S < nb then fb (c % S) else 0) (na * S)) z = true)
    (hq : Nat.sub (fd offT (Nat.mul 16 (fd z 0 12)) 16) 64 = 64 * p) (hc : c < na * S) (hl : c % S < nb) (hp : PR.testBit (64 * c + 63) = true) :
    fd offB (Nat.mul 16 (fd z 0 12)) 16 = ub ∧ ∃ j, P.fAt1 (P.V j) j (Ta (c / S) p) (tb (c % S)) = true ∧
      2 ^ 63 + (fd pb (Nat.mul 3072 (Nat.div (fd z 0 12) 64)) 48 + fd (P.V j) 48 48 + Fa (c / S) p + fb (c % S) + fd gr (Nat.mul 48 (Nat.mod (fd z 0 12) 64)) 48) ≤
        hr c + fd QQ (Nat.add (Nat.mul 384 (Nat.div (fd z 0 12) 64)) (Nat.mul 48 (Nat.div (Nat.mod (fd z 0 12) 64) 8))) 48 := by
  subst hM hO
  unfold bX at h
  rw [seqB_eq, seqB_eq] at h
  generalize fd z 0 12 = x at h hq ⊢
  rw [hq, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, ?_⟩
  have hp' : p < S := by have : 64 * p < 64 * S := h2; omega
  have l24 : (2 : ℕ) ^ 24 < 2 ^ 64 := by norm_num
  have l40 : (2 : ℕ) ^ 40 < 2 ^ 64 := by norm_num
  have cT : col (lsum (fun c => Ta (c / S) (c % S)) (na * S)) (Nat.mul (ones na (Nat.mul 64 S)) 18446744073709551615) (ones nb 64) (64 * p) =
      lsum (fun c => if c % S < nb then Ta (c / S) p else 0) (na * S) := col_lsum (fun k l => (hTa k l).trans l24) hp' hb
  have cF : col (lsum (fun c => Fa (c / S) (c % S)) (na * S)) (Nat.mul (ones na (Nat.mul 64 S)) 18446744073709551615) (ones nb 64) (64 * p) =
      lsum (fun c => if c % S < nb then Fa (c / S) p else 0) (na * S) := col_lsum (fun k l => (hFa k l).trans l40) hp' hb
  rw [seqB_eq, seqB_eq, cT, cF] at h3
  generalize hQ : fd QQ (Nat.add (Nat.mul 384 (Nat.div x 64)) (Nat.mul 48 (Nat.div (Nat.mod x 64) 8))) 48 = Q at h3 ⊢
  generalize hPb : fd pb (Nat.mul 3072 (Nat.div x 64)) 48 = Pb at h3 ⊢
  generalize hGr : fd gr (Nat.mul 48 (Nat.mod x 64)) 48 = Gr at h3 ⊢
  have bQ : Q < 2 ^ 48 := by rw [← hQ]; exact fd_lt _ _ _
  have bP : Pb < 2 ^ 48 := by rw [← hPb]; exact fd_lt _ _ _
  have bG : Gr < 2 ^ 48 := by rw [← hGr]; exact fd_lt _ _ _
  have b1 : ∀ c : ℕ, (if c % S < nb then Fa (c / S) p else 0) < 2 ^ 40 := fun c => if_lt (by norm_num) fun _ => hFa _ _
  have b2 : ∀ c : ℕ, (if c % S < nb then fb (c % S) else 0) < 2 ^ 40 := fun c => if_lt (by norm_num) fun _ => hfb _
  rw [dvec Q (Nat.add Pb Gr) (fun c hc => by
    have := b1 c; have := b2 c; have := (hhr c hc).1
    show _ + _ + (Pb + Gr) ≤ _
    norm_num at *; omega)] at h3
  have eT : Nat.add (lsum (fun c => if c % S < nb then Ta (c / S) p else 0) (na * S)) (lsum (fun c => if c % S < nb then 16777216 * tb (c % S) else 0) (na * S)) =
      lsum (fun c => (if c % S < nb then Ta (c / S) p else 0) + if c % S < nb then 16777216 * tb (c % S) else 0) (na * S) := lsum_add _ _ _
  rw [eT] at h3
  obtain ⟨j, g1, g2⟩ := bTest_ok hW (fun c _ => by
      have := hTa (c / S) p; have := htb (c % S)
      split_ifs <;> (norm_num at *; try omega)) (fun c hc => by
      have := b1 c; have := b2 c; have := (hhr c hc).1; have := (hhr c hc).2
      show _ ≤ hr c + Q - (_ + _ + (Pb + Gr)) ∧ hr c + Q - (_ + _ + (Pb + Gr)) < _
      norm_num at *; omega) h3 hc hp
  have f1 := hTa (c / S) p
  rw [ite_eq_left hl, ite_eq_left hl] at g1
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show _ < 16777216 from f1), Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt (show _ < 16777216 from f1), Nat.zero_add] at g1
  refine ⟨j, g1, ?_⟩
  have g3 : 2 ^ 63 + fd (P.V j) 48 48 ≤ hr c + Q - ((if c % S < nb then Fa (c / S) p else 0) + (if c % S < nb then fb (c % S) else 0) + (Pb + Gr)) := g2
  rw [ite_eq_left hl, ite_eq_left hl] at g3
  have := (hhr c hc).1; have := hFa (c / S) p; have := hfb (c % S)
  norm_num at *; omega

/-- A silent step: what the test of its targets gives. -/
theorem quiet_ok {O' M' W L : ℕ} (hW : Recs P W L) {m PR z c TT DD : ℕ} {t f hm : ℕ → ℕ} (hO : O' = ones m 64) (hM : M' = Nat.mul 9223372036854775808 O')
    (hT : TT = lsum t m) (hD : DD = lsum f m) (ht : ∀ c < m, t c < 2 ^ 48) (hf : ∀ c < m, f c < 2 ^ 40) (hhm : ∀ c < m, 2 ^ 63 ≤ hm c ∧ hm c < 2 ^ 63 + 2 ^ 48)
    (h : bTest W L O' M' PR z TT (Nat.sub (Nat.add (lsum hm m) (Nat.mul 549755813888 O')) DD) = true) (hc : c < m) (hp : PR.testBit (64 * c + 63) = true) :
    ∃ j, P.fAt1 (P.V j) j (t c % 16777216) (t c / 16777216) = true ∧ 2 ^ 63 + (fd (P.V j) 48 48 + f c) ≤ hm c + 549755813888 := by
  subst hM hO hT hD
  have e : Nat.sub (Nat.add (lsum hm m) (Nat.mul 549755813888 (ones m 64))) (lsum f m) = lsum (fun c => hm c + 549755813888 - f c) m := by
    rw [rep_lsum]
    show lsum hm m + lsum (fun _ => 549755813888) m - lsum f m = _
    rw [lsum_add, lsum_sub fun c hc => by have := (hhm c hc).1; have := hf c hc; norm_num at *; omega]
  rw [e] at h
  obtain ⟨j, g1, g2⟩ := bTest_ok hW ht (fun c hc => by have := hhm c hc; have := hf c hc; norm_num at *; omega) h hc hp
  exact ⟨j, g1, by have := (hhm c hc).1; have := hf c hc; have g3 : 2 ^ 63 + fd (P.V j) 48 48 ≤ hm c + 549755813888 - f c := g2; norm_num at *; omega⟩

/-! ### All letters -/

theorem testBit_mask1 (l : List ℕ) (x : ℕ) : (mask1 l).testBit x = true ↔ ∃ z ∈ l, fd z 0 12 = x := by
  induction l with
  | nil => simp [mask1]
  | cons z l ih =>
    show ((2 ^ fd z 0 12) ||| mask1 l).testBit x = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq]
    simp

theorem testBit_maskL (l : List (ℕ × List ℕ)) (x : ℕ) : (maskL l).testBit x = true ↔ ∃ p ∈ l, ∃ z ∈ p.2, fd z 0 12 = x := by
  induction l with
  | nil => simp [maskL]
  | cons p l ih =>
    show (mask1 p.2 ||| maskL l).testBit x = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih, testBit_mask1]
    simp

theorem bQQ_ok (mq zz c2 m d : ℕ) (hm : m < 8) (hd : d < 8) : fd (bQQ X mq zz c2) (384 * m + 48 * d) 48 ≤ fd (X.Q (zz + rup c2 m)) (48 * d) 48 := by
  unfold bQQ
  rw [loopN_eq]
  have e0 : ∑ m ∈ range 8, selN (tb mq m) (Nat.shiftLeft (fd (X.Q (Nat.add zz (rup c2 m))) 0 384) (Nat.mul 384 m)) 0 =
      ∑ m ∈ range 8, (if tb mq m = true then fd (X.Q (zz + rup c2 m)) 0 384 else 0) * 2 ^ (384 * m) := by
    refine sum_congr rfl fun e _ => ?_
    rw [selN_eq]
    split_ifs
    · change _ <<< (384 * e) = _
      rw [Nat.shiftLeft_eq]; rfl
    · rw [Nat.zero_mul]
  have hlt : ∀ m < 8, (if tb mq m = true then fd (X.Q (zz + rup c2 m)) 0 384 else 0) < 2 ^ 384 := fun m _ => by
    split_ifs
    · exact fd_lt _ _ _
    · positivity
  rw [e0, ← fd_fd _ _ 384 _ _ (by omega), fd_sum (f := fun m => if tb mq m = true then fd (X.Q (zz + rup c2 m)) 0 384 else 0) hlt hm]
  split_ifs
  · rw [fd_fd _ _ _ _ _ (by omega), Nat.zero_add]
  · rw [show fd 0 (48 * d) 48 = 0 by rw [fd_def, Nat.zero_div, Nat.zero_mod]]; exact Nat.zero_le _

/-- The rows of one source: `Ga k p`, `Gb l p` the entries of the states. -/
theorem bRead_ok (hx : ∀ a < 64, ∀ b < 64, P.nx a b = MNum.spread (MNum.or8 (P.wm a b))) (hst : ∀ k < P.K, P.fSt k = true)
    {O' M' W L mq : ℕ} (hW : Recs P W L) {na nb S SB PR c i : ℕ} {Ga Gb : ℕ → ℕ → ℕ} {hr : ℕ → ℕ} {l : List (ℕ × List ℕ)}
    (hO : O' = ones (na * S) 64) (hM : M' = Nat.mul 9223372036854775808 O') (hS : 0 < S) (hb : nb ≤ S) (hGb : ∀ l p, Gb l p < 2 ^ 64)
    (hhr : ∀ c < na * S, 2 ^ 63 ≤ hr c ∧ hr c < 2 ^ 63 + 2 ^ 50)
    (hva : P.num.vt i < P.K) (hvb : P.num.vb i < P.K) (hc : c < na * S) (hl : c % S < nb) (hp : PR.testBit (64 * c + 63) = true)
    (ha : ∀ p, Ga (c / S) p = fd (P.S (P.num.vt i)) (64 + 64 * p) 64) (hbe : ∀ p, Gb (c % S) p = fd (P.S (P.num.vb i)) (64 + 64 * p) 64)
    (hh : hr c = 2 ^ 63 + (fd (P.V i) 48 48 + (141836999983104 + P.eta)))
    (h : P.bRead X mq W L O' M' PR (Nat.mul (ones na (Nat.mul 64 S)) 18446744073709551615) (ones nb 64) (ones na (Nat.mul 64 S))
      (lsum (fun c => fd (Ga (c / S) (c % S)) 0 24) (na * S)) (lsum (fun c => fd (Ga (c / S) (c % S)) 24 40) (na * S)) (lsum hr (na * S))
      (lsum (fun c => Gb (c / SB) (c % SB)) (nb * SB)) nb SB (Nat.mul 64 S) (kd (P.S (P.num.vt i))) (kd (P.S (P.num.vb i))) l (la (P.S (P.num.vt i))) (la (P.S (P.num.vb i))) = true) :
    ∀ x < 512, (P.num.lettersAt i).testBit x = true → ∃ j, P.num.edgeOK4 X.t4 i (x, j) = true := by
  have kind6 : ∀ k < P.K, kd (P.S k) < 6 := fun k hk => (MNum.state_spec (P.state_of_fast (hst k hk))).2.2.2.2.1
  have e0 : P.num.colAt i 0 = rjc (Nat.mod (Nat.div (la (P.S (P.num.vt i))) 4096) 64) (Nat.mod (Nat.div (la (P.S (P.num.vb i))) 4096) 64) := rfl
  have e1 : P.num.colAt i 1 = rjc (Nat.mod (Nat.div (la (P.S (P.num.vt i))) 64) 64) (Nat.mod (Nat.div (la (P.S (P.num.vb i))) 64) 64) := rfl
  have e2 : P.num.colAt i 2 = rjc (Nat.mod (la (P.S (P.num.vt i))) 64) (Nat.mod (la (P.S (P.num.vb i))) 64) := by
    show MNum.jc (la (P.S (P.num.vt i)) / 1 % 64) (la (P.S (P.num.vb i)) / 1 % 64) = _
    rw [Nat.div_one, Nat.div_one]; rfl
  have f1 : P.num.markAt i 1 = rjm (Nat.mod (Nat.div (la (P.S (P.num.vt i))) 64) 64) (Nat.mod (Nat.div (la (P.S (P.num.vb i))) 64) 64) := rfl
  have f2 : P.num.markAt i 2 = rjm (Nat.mod (la (P.S (P.num.vt i))) 64) (Nat.mod (la (P.S (P.num.vb i))) 64) := by
    show MNum.jm (la (P.S (P.num.vt i)) / 1 % 64) (la (P.S (P.num.vb i)) / 1 % 64) = _
    rw [Nat.div_one, Nat.div_one]; rfl
  unfold bRead at h
  rw [← e0, ← e1, ← e2, ← f1, ← f2] at h
  unfold bRead1 at h
  rw [Bool.and_eq_true, Nat.beq_eq, seqB_eq, seqB_eq, seqB_eq, allL_iff] at h
  obtain ⟨hmask, hall⟩ := h
  have c0 : P.num.colAt i 0 < 64 := jc_lt _ _
  have c1 : P.num.colAt i 1 < 64 := jc_lt _ _
  have c2 : P.num.colAt i 2 < 64 := jc_lt _ _
  have m1 : P.num.markAt i 1 < 8 := jm_lt _ _
  have m2 : P.num.markAt i 2 < 8 := jm_lt _ _
  have hup : ∀ c < 64, ∀ m < 8, upC c m < 64 := by decide +kernel
  have hmask' : Nat.land (Nat.land (P.fAllowed (P.num.colAt i 1) (P.num.colAt i 2) (upC (P.num.colAt i 0) (P.num.markAt i 1)) (upC (P.num.colAt i 1) (P.num.markAt i 2)))
      (rdT (kd (P.S (P.num.vt i))))) (rdB (kd (P.S (P.num.vb i)))) = maskL l := hmask
  rw [nxOK_spec hx (hup _ c1 _ m2) (hup _ c2), rdT_eq _ (kind6 _ hva), rdB_eq _ (kind6 _ hvb)] at hmask'
  have hmask' : P.num.lettersAt i = maskL l := hmask'
  intro x hx5 hbit
  have hbit' := hbit
  rw [hmask', testBit_maskL] at hbit'
  obtain ⟨q, hq, z, hz, hxz⟩ := hbit'
  have hU := hall q hq
  unfold bU at hU
  rw [Bool.and_eq_true, Nat.blt_eq, seqB_eq, seqB_eq, seqB_eq, allL_iff] at hU
  have hZ := hU.2 z hz
  have hrow : bRow nb (lsum (fun c => Gb (c / SB) (c % SB)) (nb * SB)) SB q.1 = lsum (fun l => Gb l q.1) nb := bRow_lsum hGb hU.1
  rw [hrow, bTB_lsum (fun l _ => hGb l _) hS hb, bFB_lsum (fun l _ => hGb l _) hS hb] at hZ
  have hoff : Nat.sub (fd offT (Nat.mul 16 (fd z 0 12)) 16) 64 = 64 * MNum.topL (x % 64) (x / 64) := by
    rw [hxz, offT_eq x hx5]; exact Nat.add_sub_cancel_left ..
  obtain ⟨u1, j, u2, u3⟩ := bX_ok (Ta := fun k p => fd (Ga k p) 0 24) (Fa := fun k p => fd (Ga k p) 24 40) (tb := fun l => fd (Gb l q.1) 0 24) (fb := fun l => fd (Gb l q.1) 24 40)
    hW hO hM hb (fun _ _ => fd_lt _ _ _) (fun _ _ => fd_lt _ _ _) (fun _ => fd_lt _ _ _) (fun _ => fd_lt _ _ _) hhr hZ hoff hc hl hp
  rw [hxz] at u1 u3
  have eQ : fd (bQQ X mq (Nat.add (Nat.mul 4096 (rup (P.num.colAt i 0) (P.num.markAt i 1))) (Nat.mul 64 (rup (P.num.colAt i 1) (P.num.markAt i 2)))) (P.num.colAt i 2))
      (Nat.add (Nat.mul 384 (Nat.div x 64)) (Nat.mul 48 (Nat.div (Nat.mod x 64) 8))) 48 ≤
      fd (X.Q (Nat.add (Nat.add (Nat.mul 4096 (rup (P.num.colAt i 0) (P.num.markAt i 1))) (Nat.mul 64 (rup (P.num.colAt i 1) (P.num.markAt i 2)))) (rup (P.num.colAt i 2) (Nat.div x 64))))
        (Nat.mul 48 (Nat.div (Nat.mod x 64) 8)) 48 := bQQ_ok _ _ _ (x / 64) (x % 64 / 8) (by omega) (by omega)
  replace u3 := le_trans u3 (Nat.add_le_add_left eQ _)
  have hub : MNum.botL (x % 64) (x / 64) = q.1 := by
    rw [offB_eq x hx5] at u1
    have : 64 + 64 * MNum.botL (x % 64) (x / 64) = 64 + 64 * q.1 := u1
    omega
  unfold MNum.lettersAt at hbit
  change Nat.testBit ((P.num.allowed _ _ _ _ _ &&& MNum.reads MNum.topL _) &&& MNum.reads MNum.botL _) _ = true at hbit
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true] at hbit
  have r1 := mem_reads hbit.1.2
  have r2 := mem_reads hbit.2
  refine ⟨j, ?_⟩
  refine edge4_of_fast r1.1 r1.2 r2.2 slot_read (fun m hm => pay_fast _ _ _ _ _ _ c0 c1 c2 m1 m2 hm) (tie_num _ _ _) rfl ?_
  have ta : ∀ s, tg (Nat.shiftRight s (Nat.add 64 (Nat.mul 64 (MNum.topL (x % 64) (x / 64))))) = fd (fd s (64 + 64 * MNum.topL (x % 64) (x / 64)) 64) 0 24 := fun s => tg_eq _ _
  have pa : ∀ s, ph (Nat.shiftRight s (Nat.add 64 (Nat.mul 64 (MNum.topL (x % 64) (x / 64))))) = fd (fd s (64 + 64 * MNum.topL (x % 64) (x / 64)) 64) 24 40 := fun s => ph_eq _ _
  have tb : ∀ s, tg (Nat.shiftRight s (Nat.add 64 (Nat.mul 64 (MNum.botL (x % 64) (x / 64))))) = fd (fd s (64 + 64 * MNum.botL (x % 64) (x / 64)) 64) 0 24 := fun s => tg_eq _ _
  have pb : ∀ s, ph (Nat.shiftRight s (Nat.add 64 (Nat.mul 64 (MNum.botL (x % 64) (x / 64))))) = fd (fd s (64 + 64 * MNum.botL (x % 64) (x / 64)) 64) 24 40 := fun s => ph_eq _ _
  unfold fEdge4 fEdge41
  rw [offT_eq x hx5, offB_eq x hx5, ta, pa, tb, pb, ← ha, hub, ← hbe, Bool.and_eq_true, Nat.ble_eq]
  refine ⟨u2, ?_⟩
  rw [hh] at u3
  show ((_ + _) + _ + _) + _ ≤ (_ + (141836999983104 + P.eta)) + _
  have u4 := u3
  change 2 ^ 63 + (_ + _ + _ + _ + _) ≤ 2 ^ 63 + (_ + (141836999983104 + P.eta)) + _ at u4
  omega

/-! ### The silent steps -/

theorem fAt1_comm {v j t u : ℕ} (h : P.fAt1 v j t u = true) : P.fAt1 v j u t = true := by
  unfold fAt1 at h ⊢
  rw [selB_eq, Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  by_cases h3 : Nat.beq (fd v 0 48) (Nat.add u (Nat.mul 16777216 t)) = true
  · rw [ite_eq_left h3]
  · rw [ite_eq_right h3]
    split_ifs at h2 with h4
    · exact h4
    · exact absurd h2 h3

theorem bSil_ok {κ : ℕ} {f : ℕ → ℕ → Bool} {z z' : ℕ} (h : bSil κ f z z' = true) :
    (κ = 3 → f 16 z = true) ∧ (κ = 2 → f 0 z = true ∧ f 1 z' = true) := by
  unfold bSil at h
  rw [selB_eq, selB_eq] at h
  constructor
  · intro e; rw [e] at h; exact h
  · intro e; rw [e] at h; exact Bool.and_eq_true_iff.mp h

theorem bSilT_ok {O' M' W L : ℕ} (hW : Recs P W L) {na nb S PR B p z c a u h : ℕ} {Ga : ℕ → ℕ → ℕ} {hm : ℕ → ℕ} (hO : O' = ones (na * S) 64) (hM : M' = Nat.mul 9223372036854775808 O')
    (hS : 0 < S) (hb : nb ≤ S) (hhm : ∀ c < na * S, 2 ^ 63 ≤ hm c ∧ hm c < 2 ^ 63 + 2 ^ 48) (hc : c < na * S) (hl : c % S < nb) (hp : PR.testBit (64 * c + 63) = true)
    (ha : ∀ p, Ga (c / S) p = fd (P.S a) (64 + 64 * p) 64) (hu : u = fd B (24 * (c % S)) 24) (hh : hm c = 2 ^ 63 + h)
    (hs : bSilT W L O' M' PR (Nat.mul (ones na (Nat.mul 64 S)) 18446744073709551615) (ones nb 64) (ones na (Nat.mul 64 S))
      (lsum (fun c => fd (Ga (c / S) (c % S)) 0 24) (na * S)) (lsum (fun c => fd (Ga (c / S) (c % S)) 24 40) (na * S)) (lsum hm (na * S)) nb B (Nat.mul 64 S) p z = true) :
    ∃ j, P.fSil1 (en (P.S a) p) u h j = true := by
  unfold bSilT at hs
  rw [Bool.and_eq_true, Nat.blt_eq, seqB_eq, seqB_eq] at hs
  obtain ⟨h2, h3⟩ := hs
  have hp' : p < S := by have : 64 * p < 64 * S := h2; omega
  have cT : col (lsum (fun c => fd (Ga (c / S) (c % S)) 0 24) (na * S)) (Nat.mul (ones na (Nat.mul 64 S)) 18446744073709551615) (ones nb 64) (Nat.mul 64 p) =
      lsum (fun c => if c % S < nb then fd (Ga (c / S) p) 0 24 else 0) (na * S) :=
    col_lsum (F := fun k p => fd (Ga k p) 0 24) (fun k l => lt_trans (fd_lt _ _ _) (by norm_num)) hp' hb
  have cF : col (lsum (fun c => fd (Ga (c / S) (c % S)) 24 40) (na * S)) (Nat.mul (ones na (Nat.mul 64 S)) 18446744073709551615) (ones nb 64) (Nat.mul 64 p) =
      lsum (fun c => if c % S < nb then fd (Ga (c / S) p) 24 40 else 0) (na * S) :=
    col_lsum (F := fun k p => fd (Ga k p) 24 40) (fun k l => lt_trans (fd_lt _ _ _) (by norm_num)) hp' hb
  rw [cT, cF, bBV_lsum hS hb] at h3
  obtain ⟨j, g1, g2⟩ := quiet_ok hW hO hM (lsum_add _ _ _) rfl (fun c _ => by
      have := fd_lt (Ga (c / S) p) 0 24; have := fd_lt B (24 * (c % S)) 24
      split_ifs <;> (norm_num at *; try omega)) (fun c _ => if_lt (by norm_num) fun _ => fd_lt _ _ _) hhm h3 hc hp
  have f1 := fd_lt (Ga (c / S) p) 0 24
  rw [ite_eq_left hl, ite_eq_left hl] at g1
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show _ < 16777216 from f1), Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt (show _ < 16777216 from f1), Nat.zero_add] at g1
  rw [ite_eq_left hl, hh] at g2
  refine ⟨j, ?_⟩
  have e1 : tg (en (P.S a) p) = fd (Ga (c / S) p) 0 24 := by rw [ha]; exact tg_eq _ _
  have e2 : ph (en (P.S a) p) = fd (Ga (c / S) p) 24 40 := by rw [ha]; exact ph_eq _ _
  unfold fSil1 fAt
  rw [e1, e2, hu, Bool.and_eq_true, Nat.ble_eq]
  refine ⟨g1, ?_⟩
  show _ + _ ≤ h + 549755813888
  omega

theorem bSilB_ok {O' M' W L : ℕ} (hW : Recs P W L) {na nb S SB PR A p z c b u h : ℕ} {Gb : ℕ → ℕ → ℕ} {hm : ℕ → ℕ} (hO : O' = ones (na * S) 64) (hM : M' = Nat.mul 9223372036854775808 O')
    (hS : 0 < S) (hb : nb ≤ S) (hGb : ∀ l p, Gb l p < 2 ^ 64) (hhm : ∀ c < na * S, 2 ^ 63 ≤ hm c ∧ hm c < 2 ^ 63 + 2 ^ 48) (hc : c < na * S) (hl : c % S < nb)
    (hp : PR.testBit (64 * c + 63) = true)
    (hbe : ∀ p, Gb (c % S) p = fd (P.S b) (64 + 64 * p) 64) (hu : u = fd A (24 * (c / S)) 24) (hh : hm c = 2 ^ 63 + h)
    (hs : bSilB W L O' M' PR (ones nb 64) (ones na (Nat.mul 64 S)) (lsum hm (na * S)) (lsum (fun c => Gb (c / SB) (c % SB)) (nb * SB)) na nb S SB A p z = true) :
    ∃ j, P.fSil1 (en (P.S b) p) u h j = true := by
  unfold bSilB at hs
  rw [Bool.and_eq_true, Nat.blt_eq, seqB_eq, seqB_eq, seqB_eq] at hs
  obtain ⟨h2, h3⟩ := hs
  have hrow : bRow nb (lsum (fun c => Gb (c / SB) (c % SB)) (nb * SB)) SB p = lsum (fun l => Gb l p) nb := bRow_lsum hGb h2
  rw [hrow, bTB_lsum (fun l _ => hGb l _) hS hb, bFB_lsum (fun l _ => hGb l _) hS hb, bAV_lsum hS hb] at h3
  obtain ⟨j, g1, g2⟩ := quiet_ok hW hO hM (lsum_add _ _ _) rfl (fun c _ => by
      have := fd_lt (Gb (c % S) p) 0 24; have := fd_lt A (24 * (c / S)) 24
      split_ifs <;> (norm_num at *; try omega)) (fun c _ => if_lt (by norm_num) fun _ => fd_lt _ _ _) hhm h3 hc hp
  have f1 := fd_lt A (24 * (c / S)) 24
  rw [ite_eq_left hl, ite_eq_left hl] at g1
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show _ < 16777216 from f1), Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt (show _ < 16777216 from f1), Nat.zero_add] at g1
  rw [ite_eq_left hl, hh] at g2
  refine ⟨j, ?_⟩
  have e1 : tg (en (P.S b) p) = fd (Gb (c % S) p) 0 24 := by rw [hbe]; exact tg_eq _ _
  have e2 : ph (en (P.S b) p) = fd (Gb (c % S) p) 24 40 := by rw [hbe]; exact ph_eq _ _
  unfold fSil1 fAt
  rw [e1, e2, hu, Bool.and_eq_true, Nat.ble_eq]
  refine ⟨fAt1_comm g1, ?_⟩
  show _ + _ ≤ h + 549755813888
  omega

/-- The silent steps of a vertex, from targets that exist. -/
theorem silent_ok {i : ℕ}
    (h1 : (kd (P.S (P.num.vt i)) = 3 → ∃ j, P.fSil1 (en (P.S (P.num.vt i)) 16) (P.num.vb i) (fd (P.V i) 48 48) j = true) ∧
      (kd (P.S (P.num.vt i)) = 2 → (∃ j, P.fSil1 (en (P.S (P.num.vt i)) 0) (P.num.vb i) (fd (P.V i) 48 48) j = true) ∧
        ∃ j, P.fSil1 (en (P.S (P.num.vt i)) 1) (P.num.vb i) (fd (P.V i) 48 48) j = true))
    (h2 : (kd (P.S (P.num.vb i)) = 3 → ∃ j, P.fSil1 (en (P.S (P.num.vb i)) 16) (P.num.vt i) (fd (P.V i) 48 48) j = true) ∧
      (kd (P.S (P.num.vb i)) = 2 → (∃ j, P.fSil1 (en (P.S (P.num.vb i)) 0) (P.num.vt i) (fd (P.V i) 48 48) j = true) ∧
        ∃ j, P.fSil1 (en (P.S (P.num.vb i)) 1) (P.num.vt i) (fd (P.V i) 48 48) j = true)) :
    ∃ s : ℕ → ℕ, (P.num.withRows (fun _ => s) P.num.succ).silOK i = true := by
  have ha : P.num.vt i < 16777216 := fd_lt _ _ _
  have hb : P.num.vb i < 16777216 := fd_lt _ _ _
  have hh : P.num.hv i = (fd (P.V i) 48 48 : ℤ) - 140737488355328 := rfl
  have a51 : MNum.allow 2 51 ≠ 0 := by decide
  have a60 : MNum.allow 2 60 ≠ 0 := by decide
  have a48 : MNum.allow 3 48 ≠ 0 := by decide
  have top : ∃ t0 t1, (if P.num.kind (P.num.vt i) = 2 then P.num.silT i 51 t0 && P.num.silT i 60 t1 else if P.num.kind (P.num.vt i) = 3 then P.num.silT i 48 t0 else true) = true := by
    rw [kind_num]
    by_cases k2 : kd (P.S (P.num.vt i)) = 2
    · obtain ⟨⟨t0, x0⟩, t1, x1⟩ := h1.2 k2
      refine ⟨t0, t1, ?_⟩
      have x := sil_of_fast (s := 51) hb (by rw [k2]; exact a51) (by rw [k2]; rfl) hh x0
      have y := sil_of_fast (s := 60) hb (by rw [k2]; exact a60) (by rw [k2]; rfl) hh x1
      rw [ite_eq_left k2, Bool.and_eq_true]
      unfold MNum.silT
      rw [Bool.and_eq_true, Bool.and_eq_true, MNum.isAt_iff, MNum.isAt_iff, decide_eq_true_eq, decide_eq_true_eq]
      exact ⟨x, y⟩
    · by_cases k3 : kd (P.S (P.num.vt i)) = 3
      · obtain ⟨t0, x0⟩ := h1.1 k3
        refine ⟨t0, 0, ?_⟩
        have x := sil_of_fast (s := 48) hb (by rw [k3]; exact a48) (by rw [k3]; rfl) hh x0
        rw [ite_eq_right k2, ite_eq_left k3]
        unfold MNum.silT
        rw [Bool.and_eq_true, MNum.isAt_iff, decide_eq_true_eq]
        exact x
      · exact ⟨0, 0, by rw [ite_eq_right k2, ite_eq_right k3]⟩
  have bot : ∃ t0 t1, (if P.num.kind (P.num.vb i) = 2 then P.num.silB i 51 t0 && P.num.silB i 60 t1 else if P.num.kind (P.num.vb i) = 3 then P.num.silB i 48 t0 else true) = true := by
    rw [kind_num]
    by_cases k2 : kd (P.S (P.num.vb i)) = 2
    · obtain ⟨⟨t0, x0⟩, t1, x1⟩ := h2.2 k2
      refine ⟨t0, t1, ?_⟩
      have x := sil_of_fast (s := 51) ha (by rw [k2]; exact a51) (by rw [k2]; rfl) hh x0
      have y := sil_of_fast (s := 60) ha (by rw [k2]; exact a60) (by rw [k2]; rfl) hh x1
      rw [ite_eq_left k2, Bool.and_eq_true]
      unfold MNum.silB
      rw [Bool.and_eq_true, Bool.and_eq_true, MNum.isAt_iff, MNum.isAt_iff, decide_eq_true_eq, decide_eq_true_eq]
      exact ⟨⟨x.1.symm, x.2⟩, ⟨y.1.symm, y.2⟩⟩
    · by_cases k3 : kd (P.S (P.num.vb i)) = 3
      · obtain ⟨t0, x0⟩ := h2.1 k3
        refine ⟨t0, 0, ?_⟩
        have x := sil_of_fast (s := 48) ha (by rw [k3]; exact a48) (by rw [k3]; rfl) hh x0
        rw [ite_eq_right k2, ite_eq_left k3]
        unfold MNum.silB
        rw [Bool.and_eq_true, MNum.isAt_iff, decide_eq_true_eq]
        exact ⟨x.1.symm, x.2⟩
      · exact ⟨0, 0, by rw [ite_eq_right k2, ite_eq_right k3]⟩
  obtain ⟨t0, t1, ht⟩ := top
  obtain ⟨b0, b1, hb⟩ := bot
  refine ⟨fun n => if n = 0 then t0 else if n = 1 then t1 else if n = 2 then b0 else b1, ?_⟩
  unfold MNum.silOK
  rw [Bool.and_eq_true]
  exact ⟨ht, hb⟩

/-! ### A block -/

/-- What is asked of a vertex, wherever its targets come from. -/
def VOK (P : MPack) (X : TPack) (i : ℕ) : Prop :=
  (P.num.vt i ≤ P.num.vb i ∧ P.num.vb i < P.K) ∧ (∃ s : ℕ → ℕ, (P.num.withRows (fun _ => s) P.num.succ).silOK i = true) ∧
    ∀ x < 512, (P.num.lettersAt i).testBit x = true → ∃ j, P.num.edgeOK4 X.t4 i (x, j) = true

/-- **The test of a block is sound.** -/
theorem blk_ok (hx : ∀ a < 64, ∀ b < 64, P.nx a b = MNum.spread (MNum.or8 (P.wm a b))) (hst : ∀ k < P.K, P.fSt k = true) {C : ℕ → ℕ} {nc : ℕ}
    (hC : ∀ j, P.V j = fd (C (j / 1024)) (96 * (j % 1024)) 96) (hnc : 1024 * nc = P.nv) {r : Blk} {i0 : ℕ}
    (h : P.blk X C nc r i0 = true) : ∀ e < r.ns, VOK P X (i0 + e) := by
  unfold blk at h
  rw [Bool.and_eq_true, Nat.ble_eq, seqB_eq] at h
  obtain ⟨hq, h⟩ := h
  obtain ⟨VS, h, hVS'⟩ := bW_ok hC h
  obtain ⟨W, h, hW'⟩ := bW_ok hC h
  have hW : Recs P W (Nat.mul 1024 r.q) := by
    intro e he
    obtain ⟨g1, g2⟩ := hW' e he
    exact ⟨_, by have : e % 1024 < 1024 := Nat.mod_lt _ (by norm_num); omega, g2⟩
  have hVS : ∀ e < r.ns, fd VS (96 * (Nat.mod i0 1024 + e)) 96 = P.V (i0 + e) := by
    intro e he
    have hq' : i0 % 1024 + r.ns ≤ 1024 * r.qs := hq
    obtain ⟨_, g2⟩ := hVS' (i0 % 1024 + e) (by omega)
    have e1 : 1024 * Nat.add (Nat.div i0 1024) ((i0 % 1024 + e) / 1024) + (i0 % 1024 + e) % 1024 = i0 + e := by
      show 1024 * (i0 / 1024 + (i0 % 1024 + e) / 1024) + (i0 % 1024 + e) % 1024 = i0 + e
      omega
    rw [e1] at g2
    exact g2.symm
  rw [seqB_eq, seqB_eq] at h
  unfold blk1 at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, seqB_eq, seqB_eq, seqB_eq, Nat.beq_eq, Nat.ble_eq, Nat.ble_eq, Nat.blt_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨hb, hS⟩, hSB, heta⟩, hlast, h⟩ := h
  obtain ⟨hA, h⟩ := bS_ok hS h
  obtain ⟨hB, h⟩ := bS_ok hSB h
  obtain ⟨w, h, hw, hsrc⟩ := bV_ok hVS hlast h
  intro e he
  obtain ⟨o, ho, hol, va, vb, hab, hbK, hwo⟩ := hsrc e he
  have hk : o / r.S < r.na := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ho)
  have hcA : fd (P.S (P.num.vt (i0 + e))) 24 40 = fd (P.S (fd r.A 0 24)) 24 40 := by rw [← hA _ hk]; show fd (P.S (fd (P.V (i0 + e)) 0 24)) 24 40 = _; rw [va]; rfl
  have hcB : fd (P.S (P.num.vb (i0 + e))) 24 40 = fd (P.S (fd r.B 0 24)) 24 40 := by rw [← hB _ hol]; show fd (P.S (fd (P.V (i0 + e)) 24 24)) 24 40 = _; rw [vb]; rfl
  have kdla : ∀ {s s' : ℕ}, fd s 24 40 = fd s' 24 40 → kd s = kd s' ∧ la s = la s' := by
    intro s s' e
    have k : ∀ s, kd s = fd (fd s 24 40) 0 8 := fun s => (fd_fd s 24 40 0 8 (by norm_num)).symm
    have l : ∀ s, la s = fd (fd s 24 40) 8 32 := fun s => (fd_fd s 24 40 8 32 (by norm_num)).symm
    exact ⟨by rw [k, k s', e], by rw [l, l s', e]⟩
  obtain ⟨kA, lA⟩ := kdla hcA
  obtain ⟨kB, lB⟩ := kdla hcB
  rw [← kA, ← lA, ← kB, ← lB] at h
  -- the vectors
  generalize hGa : (fun k p => fd (P.S (fd r.A (Nat.mul 24 k) 24)) (64 + 64 * p) 64 : ℕ → ℕ → ℕ) = Ga at h
  generalize hGb : (fun k p => fd (P.S (fd r.B (Nat.mul 24 k) 24)) (64 + 64 * p) 64 : ℕ → ℕ → ℕ) = Gb at h
  have eA : (fun c => fd (P.S (fd r.A (Nat.mul 24 (c / r.S)) 24)) (64 + 64 * (c % r.S)) 64) = fun c => Ga (c / r.S) (c % r.S) := by rw [← hGa]
  have eB : (fun c => fd (P.S (fd r.B (Nat.mul 24 (c / r.SB)) 24)) (64 + 64 * (c % r.SB)) 64) = fun c => Gb (c / r.SB) (c % r.SB) := by rw [← hGb]
  rw [eA, eB] at h
  have lGa : ∀ k p, Ga k p < 2 ^ 64 := fun k p => by rw [← hGa]; exact fd_lt _ _ _
  have lGb : ∀ k p, Gb k p < 2 ^ 64 := fun k p => by rw [← hGb]; exact fd_lt _ _ _
  unfold bJ at h
  rw [seqB_eq, seqB_eq, seqB_eq, seqB_eq, seqB_eq, seqB_eq, seqB_eq] at h
  have hw64 : ∀ c < r.na * r.S, w c < 2 ^ 64 := fun c hc => by
    rcases hw c hc with e | ⟨q, hq, e⟩
    · rw [e]; norm_num
    · rw [e]; norm_num at hq ⊢; omega
  have eT : Nat.land (lsum (fun c => Ga (c / r.S) (c % r.S)) (r.na * r.S)) (Nat.mul 16777215 (ones (r.na * r.S) 64)) =
      lsum (fun c => fd (Ga (c / r.S) (c % r.S)) 0 24) (r.na * r.S) :=
    lsum_fld (f := fun c => Ga (c / r.S) (c % r.S)) (s := 0) (w := 24) (fun _ _ => lGa _ _) (by norm_num)
  have eF : Nat.land (Nat.shiftRight (lsum (fun c => Ga (c / r.S) (c % r.S)) (r.na * r.S)) 24) (Nat.mul 1099511627775 (ones (r.na * r.S) 64)) =
      lsum (fun c => fd (Ga (c / r.S) (c % r.S)) 24 40) (r.na * r.S) :=
    lsum_fld (f := fun c => Ga (c / r.S) (c % r.S)) (s := 24) (w := 40) (fun _ _ => lGa _ _) (by norm_num)
  have eM : Nat.lor (lsum w (r.na * r.S)) (Nat.mul 9223372036854775808 (ones (r.na * r.S) 64)) = lsum (fun c => Nat.lor (w c) 9223372036854775808) (r.na * r.S) := by
    rw [rep_lsum, lsum_lor hw64 fun _ _ => by norm_num]
  have top_lor : ∀ q < 2 ^ 48, Nat.lor (2 ^ 63 + q) 9223372036854775808 = 2 ^ 63 + q := by
    intro q hq
    have h1 := Nat.two_pow_add_eq_or_of_lt (i := 63) (b := q) (lt_trans hq (by norm_num)) 1
    rw [Nat.mul_one] at h1
    rw [h1]
    change (2 ^ 63 ||| q) ||| 2 ^ 63 = _
    rw [Nat.or_comm (2 ^ 63) q, Nat.or_assoc, Nat.or_self]
  have hhm : ∀ c < r.na * r.S, 2 ^ 63 ≤ Nat.lor (w c) 9223372036854775808 ∧ Nat.lor (w c) 9223372036854775808 < 2 ^ 63 + 2 ^ 48 := by
    intro c hc
    rcases hw c hc with e | ⟨q, hq, e⟩
    · rw [e]; have : Nat.lor 0 9223372036854775808 = 9223372036854775808 := by decide
      rw [this]; norm_num
    · rw [e, top_lor q hq]; omega
  have hbit : (Nat.land (lsum w (r.na * r.S)) (Nat.mul 9223372036854775808 (ones (r.na * r.S) 64))).testBit (64 * o + 63) = true := by
    change Nat.testBit (_ &&& _) _ = true
    rw [Nat.testBit_and, bit_lsum hw64 ho, rep_lsum, bit_lsum (fun _ _ => by norm_num) ho, hwo,
      Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (lt_trans (fd_lt _ _ _) (by norm_num))]
    decide
  have hhmo : Nat.lor (w o) 9223372036854775808 = 2 ^ 63 + fd (P.V (i0 + e)) 48 48 := by rw [hwo, top_lor _ (fd_lt _ _ _)]
  have h' := h
  rw [show (Nat.mul r.na r.S) = r.na * r.S from rfl, eT, eF, eM] at h'
  generalize Nat.land (lsum w (r.na * r.S)) (Nat.mul 9223372036854775808 (ones (r.na * r.S) 64)) = PR at h' hbit
  unfold bK at h'
  rw [Bool.and_eq_true, Bool.and_eq_true, seqB_eq] at h'
  obtain ⟨⟨s1, s2⟩, hread⟩ := h'
  have qA : ∀ p, Ga (o / r.S) p = fd (P.S (P.num.vt (i0 + e))) (64 + 64 * p) 64 := by
    intro p; rw [← hGa]; show fd (P.S (fd r.A (24 * (o / r.S)) 24)) _ _ = fd (P.S (fd (P.V (i0 + e)) 0 24)) _ _; rw [va]
  have qB : ∀ p, Gb (o % r.S) p = fd (P.S (P.num.vb (i0 + e))) (64 + 64 * p) 64 := by
    intro p; rw [← hGb]; show fd (P.S (fd r.B (24 * (o % r.S)) 24)) _ _ = fd (P.S (fd (P.V (i0 + e)) 24 24)) _ _; rw [vb]
  have t1 := bSil_ok s1
  have t2 := bSil_ok s2
  have T : ∀ {p z : ℕ}, _ → ∃ j, P.fSil1 (en (P.S (P.num.vt (i0 + e))) p) (P.num.vb (i0 + e)) (fd (P.V (i0 + e)) 48 48) j = true :=
    fun {p z} hs => bSilT_ok hW (z := z) rfl rfl hS hb hhm ho hol hbit qA vb hhmo hs
  have B : ∀ {p z : ℕ}, _ → ∃ j, P.fSil1 (en (P.S (P.num.vb (i0 + e))) p) (P.num.vt (i0 + e)) (fd (P.V (i0 + e)) 48 48) j = true :=
    fun {p z} hs => bSilB_ok hW (z := z) (SB := r.SB) rfl rfl hS hb lGb hhm ho hol hbit qB va hhmo hs
  refine ⟨⟨hab, hbK⟩, silent_ok ⟨fun k => T (t1.1 k), fun k => ⟨T (t1.2 k).1, T (t1.2 k).2⟩⟩ ⟨fun k => B (t2.1 k), fun k => ⟨B (t2.2 k).1, B (t2.2 k).2⟩⟩, ?_⟩
  have eR : Nat.add (lsum (fun c => Nat.lor (w c) 9223372036854775808) (r.na * r.S)) (Nat.mul (Nat.add 141836999983104 P.eta) (ones (r.na * r.S) 64)) =
      lsum (fun c => Nat.lor (w c) 9223372036854775808 + (141836999983104 + P.eta)) (r.na * r.S) := by
    rw [rep_lsum]; exact lsum_add _ _ _
  rw [eR] at hread
  exact bRead_ok hx hst hW rfl rfl hS hb lGb (fun c hc => by have := hhm c hc; norm_num at *; omega) (lt_of_le_of_lt hab hbK) hbK ho hol hbit qA qB
    (by rw [hhmo, Nat.add_assoc]) hread

/-- The vertices below `n` are tested. -/
def BUpTo (P : MPack) (X : TPack) (n : ℕ) : Prop := ∀ i < n, VOK P X i

theorem bUpTo_zero : BUpTo P X 0 := fun _ h => absurd h (Nat.not_lt_zero _)

theorem bAll_spec (hx : ∀ a < 64, ∀ b < 64, P.nx a b = MNum.spread (MNum.or8 (P.wm a b))) (hst : ∀ k < P.K, P.fSt k = true) {C : ℕ → ℕ} {nc : ℕ}
    (hC : ∀ j, P.V j = fd (C (j / 1024)) (96 * (j % 1024)) 96) (hnc : 1024 * nc = P.nv) :
    ∀ (l : List Blk) (i : ℕ), P.bAll X C nc l i = true → ∀ k < (l.map Blk.ns).sum, VOK P X (i + k) := by
  intro l
  induction l with
  | nil => intro i _ k hk; exact absurd hk (Nat.not_lt_zero _)
  | cons r l ih =>
    intro i h k hk
    have h' : (P.blk X C nc r i && P.bAll X C nc l (Nat.add i r.ns)) = true := h
    rw [Bool.and_eq_true] at h'
    rw [List.map_cons, List.sum_cons] at hk
    by_cases hr : k < r.ns
    · exact blk_ok hx hst hC hnc h'.1 k hr
    · have := ih _ h'.2 (k - r.ns) (by omega)
      have e : Nat.add i r.ns + (k - r.ns) = i + k := by show i + r.ns + _ = _; omega
      rwa [e] at this

/-- Some blocks more. -/
theorem bUpTo_add (hx : ∀ a < 64, ∀ b < 64, P.nx a b = MNum.spread (MNum.or8 (P.wm a b))) (hst : ∀ k < P.K, P.fSt k = true) {C : ℕ → ℕ} {nc : ℕ}
    (hC : ∀ j, P.V j = fd (C (j / 1024)) (96 * (j % 1024)) 96) (hnc : 1024 * nc = P.nv) {n m : ℕ} (h : BUpTo P X n)
    {l : List Blk} (hl : (l.map Blk.ns).sum = m) (hb : P.bAll X C nc l n = true) : BUpTo P X (n + m) := by
  intro i hi
  by_cases hn : i < n
  · exact h i hn
  · have := bAll_spec hx hst hC hnc l n hb (i - n) (by omega)
    have e : n + (i - n) = i := by omega
    rwa [e] at this

end MPack
end StripRegular
