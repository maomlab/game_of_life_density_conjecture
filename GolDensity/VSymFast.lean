import GolDensity.VSym

/-!
# A faster orbit check: the cell circuit specialised to the middle column

In an orbit check the middle column `M` is fixed, so its cells are constants.  The constraint at
row `r` then depends on the count of the six side cells `L, R` at rows `r - 1, r, r + 1` (a 3-bit
sum, two full adders and a 2-bit addition) and on two side tests that collapse to at most two
gates each.  `cellBadS` builds these masks in about half the operations of `Bitslice.cellBad`;
`testBit_cellBadS` shows it reads `!cellOK` slot by slot (the identity on bits is a `decide` over
all values of the twelve cells involved).  `vchkF` is `vchkO` with this circuit.
-/

namespace VSym
open Bitslice

/-- The specialised circuit on booleans: `mup mr mdn mru` the middle cells (rows `r - 1, r,
r + 1` in generation `t`, row `r` in generation `u`), then the side cells. -/
def cellBadB (mup mr mdn mru lu lr ld ru rr rd lru rru : Bool) : Bool :=
  let a1 := lu ^^ lr
  let a0 := a1 ^^ ld
  let a2 := (lu && lr) || (ld && a1)
  let b1 := ru ^^ rr
  let b0 := b1 ^^ rd
  let b2 := (ru && rr) || (rd && b1)
  let s0 := a0 ^^ b0
  let k0 := a0 && b0
  let x1 := a2 ^^ b2
  let s1 := x1 ^^ k0
  let s2 := (a2 && b2) || (k0 && x1)
  let c := bit mup + bit mdn
  let eqv := fun v : ℕ => (if v % 2 = 1 then s0 else !s0) && (if v / 2 % 2 = 1 then s1 else !s1) &&
    (if v / 4 % 2 = 1 then s2 else !s2)
  let nxt := eqv (3 - c) || (if mr then eqv (2 - c) else false)
  let mid := if mru then !nxt else nxt
  let m := bit mup + bit mr + bit mdn
  let sideL := if m = 3 then lru && (lu || ld) else if m = 2 then lru && (lu && ld) else false
  let sideR := if m = 3 then rru && (ru || rd) else if m = 2 then rru && (ru && rd) else false
  mid || sideL || sideR

/-- **The specialised circuit is the cell constraint.** -/
theorem cellBadB_spec : ∀ mup mr mdn mru lu lr ld ru rr rd lru rru : Bool,
    cellBadB mup mr mdn mru lu lr ld ru rr rd lru rru =
      ((lifeRule mr (bit lu + bit lr + bit ld + bit mup + bit mdn + bit ru + bit rr + bit rd) ^^ mru) ||
        (lru && decide (4 ≤ bit lu + bit ld + bit mup + bit mr + bit mdn)) ||
        (rru && decide (4 ≤ bit ru + bit rd + bit mup + bit mr + bit mdn))) := by
  decide

/-- The masks of the slots where the constraint at row `r`, generation `t` fails, for the known
middle column `M`. -/
def cellBadS (p on : ℕ) (Ls Rs : List ℕ) (M r t : ℕ) : ℕ :=
  let up := (r + p - 1) % p
  let dn := (r + 1) % p
  let u := 1 - t
  let lu := Ls.getD (2 * up + t) 0
  let lr := Ls.getD (2 * r + t) 0
  let ld := Ls.getD (2 * dn + t) 0
  let ru := Rs.getD (2 * up + t) 0
  let rr := Rs.getD (2 * r + t) 0
  let rd := Rs.getD (2 * dn + t) 0
  let lru := Ls.getD (2 * r + u) 0
  let rru := Rs.getD (2 * r + u) 0
  let mup := cb M up t
  let mr := cb M r t
  let mdn := cb M dn t
  let mru := cb M r u
  let a1 := lu ^^^ lr
  let a0 := a1 ^^^ ld
  let a2 := (lu &&& lr) ||| (ld &&& a1)
  let b1 := ru ^^^ rr
  let b0 := b1 ^^^ rd
  let b2 := (ru &&& rr) ||| (rd &&& b1)
  let s0 := a0 ^^^ b0
  let k0 := a0 &&& b0
  let x1 := a2 ^^^ b2
  let s1 := x1 ^^^ k0
  let s2 := (a2 &&& b2) ||| (k0 &&& x1)
  let c := bit mup + bit mdn
  let eqv := fun v : ℕ => (if v % 2 = 1 then s0 else s0 ^^^ on) &&&
    (if v / 2 % 2 = 1 then s1 else s1 ^^^ on) &&& (if v / 4 % 2 = 1 then s2 else s2 ^^^ on)
  let nxt := eqv (3 - c) ||| (if mr then eqv (2 - c) else 0)
  let mid := if mru then nxt ^^^ on else nxt
  let m := bit mup + bit mr + bit mdn
  let sideL := if m = 3 then lru &&& (lu ||| ld) else if m = 2 then lru &&& (lu &&& ld) else 0
  let sideR := if m = 3 then rru &&& (ru ||| rd) else if m = 2 then rru &&& (ru &&& rd) else 0
  mid ||| sideL ||| sideR

theorem testBit_cellBadS {p on s L M R r t : ℕ} {Ls Rs : List ℕ} (hp : 0 < p) (hon : on.testBit s = true)
    (hL : ∀ k < 2 * p, (Ls.getD k 0).testBit s = L.testBit k)
    (hR : ∀ k < 2 * p, (Rs.getD k 0).testBit s = R.testBit k) (hr : r < p) (ht : t < 2) :
    (cellBadS p on Ls Rs M r t).testBit s = !cellOK p L M R r t := by
  have hup : (r + p - 1) % p < p := Nat.mod_lt _ hp
  have hdn : (r + 1) % p < p := Nat.mod_lt _ hp
  have key : (cellBadS p on Ls Rs M r t).testBit s =
      cellBadB (cb M ((r + p - 1) % p) t) (cb M r t) (cb M ((r + 1) % p) t) (cb M r (1 - t))
        ((Ls.getD (2 * ((r + p - 1) % p) + t) 0).testBit s) ((Ls.getD (2 * r + t) 0).testBit s)
        ((Ls.getD (2 * ((r + 1) % p) + t) 0).testBit s)
        ((Rs.getD (2 * ((r + p - 1) % p) + t) 0).testBit s) ((Rs.getD (2 * r + t) 0).testBit s)
        ((Rs.getD (2 * ((r + 1) % p) + t) 0).testBit s)
        ((Ls.getD (2 * r + (1 - t)) 0).testBit s) ((Rs.getD (2 * r + (1 - t)) 0).testBit s) := by
    simp only [cellBadS, cellBadB, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and,
      apply_ite (fun x : ℕ => x.testBit s), Nat.zero_testBit, hon, Bool.xor_true]
  rw [key, hL _ (by omega), hL _ (by omega), hL _ (by omega), hL _ (by omega), hR _ (by omega),
    hR _ (by omega), hR _ (by omega), hR _ (by omega), cellBadB_spec]
  simp only [cellOK, cb, Bool.not_not]
  rfl

/-- The slots where `(L, M, R)` is not a valid edge, for the known middle column `M`. -/
def badS (p on : ℕ) (Ls Rs : List ℕ) (M : ℕ) : ℕ :=
  orAll ((List.range p).map fun r => cellBadS p on Ls Rs M r 0 ||| cellBadS p on Ls Rs M r 1)

theorem testBit_badS {p on s L M R : ℕ} {Ls Rs : List ℕ} (hp : 0 < p) (hon : on.testBit s = true)
    (hL : ∀ k < 2 * p, (Ls.getD k 0).testBit s = L.testBit k)
    (hR : ∀ k < 2 * p, (Rs.getD k 0).testBit s = R.testBit k) :
    (badS p on Ls Rs M).testBit s = !edgeOK p L M R := by
  simp only [badS, testBit_orAll, List.any_map, edgeOK]
  apply any_eq_not_all
  intro r hr
  have hr' := List.mem_range.mp hr
  simp only [Function.comp, Nat.testBit_or,
    testBit_cellBadS hp hon hL hR hr' (by norm_num : 0 < 2),
    testBit_cellBadS hp hon hL hR hr' (by norm_num : 1 < 2), Bool.not_and]

/-- **The orbit check with the specialised circuit** (otherwise as `vchkO`). -/
def vchkF (p : ℕ) (Ls Rs rowsR Minv rowsM : List ℕ) (M : ℕ) : Bool :=
  let C := 2 * p
  let on := ones (C + 5)
  let V := badS p on Ls Rs M ^^^ on
  let lv := liveBits p M
  let K := rowsM.length
  (List.range (rowsR.length + 1)).all fun bb =>
    let nB := blk C (patOf (Minv.map fun z => (rowsR.getD bb 0).testBit z) 0) ^^^ on
    if bb + p + 1 ≤ lv then Nat.beq (V &&& nB) 0
    else if K + lv < bb + p + 1 then true
    else Nat.beq (V &&& nB &&& rep (rowsM.getD (bb + p - lv) 0) (1 <<< C) 5) 0

/-- **Soundness of the fast orbit check.** -/
theorem vchkF_sound {p : ℕ} (hp : 0 < p) {Ls Rs rowsR Minv rowsM : List ℕ} {M : ℕ}
    (hnR : nestedOK rowsR = true) (hnM : nestedOK rowsM = true)
    (hrows : ∀ a, rowsM.getD a 0 < 2 ^ 2 ^ (2 * p))
    (hLs : ∀ k < 2 * p, Ls.getD k 0 = vmask (2 * p + 5) k)
    (Rimg : ℕ → ℕ)
    (hRs : ∀ k < 2 * p, ∀ g < 32, ∀ L < 2 ^ (2 * p),
      (Rs.getD k 0).testBit (2 ^ (2 * p) * g + L) = (Rimg g).testBit k)
    (hMinv : Minv.length = 32)
    (h : vchkF p Ls Rs rowsR Minv rowsM M = true) {L g : ℕ} (hL : L < 2 ^ (2 * p)) (hg : g < 32)
    (he : edgeOK p L M (Rimg g) = true) :
    liveBits p M + hcount rowsM L ≤ p + hcount rowsR (Minv.getD g 0) := by
  by_contra hlt
  set C := 2 * p with hC
  set s := 2 ^ C * g + L with hs
  have hslot : s < 2 ^ (C + 5) := slotO_lt hg hL
  have hon : (ones (C + 5)).testBit s = true := testBit_ones hslot
  set hM' := hcount rowsM L with hhM
  set hR' := hcount rowsR (Minv.getD g 0) with hhR
  have hRle : hR' ≤ rowsR.length := hcount_le _ _
  have hMle : hM' ≤ rowsM.length := hcount_le _ _
  simp only [vchkF, List.all_eq_true, List.mem_range] at h
  have hb := h hR' (by omega)
  have iL : ∀ k < 2 * p, (Ls.getD k 0).testBit s = L.testBit k := by
    intro k hk
    rw [hLs k hk, testBit_vmask _ _ _ hslot, hs, testBit_slot hL]
    simp [show k < C by omega]
  have iR : ∀ k < 2 * p, (Rs.getD k 0).testBit s = (Rimg g).testBit k :=
    fun k hk => hRs k hk g hg L hL
  have hV : ((badS p (ones (C + 5)) Ls Rs M) ^^^ ones (C + 5)).testBit s = true := by
    rw [Nat.testBit_xor, hon, testBit_badS hp hon iL iR, he]; rfl
  have hB : (blk C (patOf (Minv.map fun z => (rowsR.getD hR' 0).testBit z) 0) ^^^
      ones (C + 5)).testBit s = true := by
    rw [Nat.testBit_xor, hon, hs, testBit_blk hg hL, testBit_patOf]
    have hgm : (Minv.map fun z => (rowsR.getD hR' 0).testBit z).getD g false =
        (rowsR.getD hR' 0).testBit (Minv.getD g 0) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem
        (show g < Minv.length by omega)]
    have hoff : (rowsR.getD hR' 0).testBit (Minv.getD g 0) = false := by
      cases hx : (rowsR.getD hR' 0).testBit (Minv.getD g 0) with
      | false => rfl
      | true =>
        have h3 : hR' + 1 ≤ hcount rowsR (Minv.getD g 0) := (hcount_ge_iff hnR hR').mpr hx
        change hR' + 1 ≤ hR' at h3
        omega
    simp only [Nat.zero_le, decide_true, Bool.true_and, zero_add, List.length_map, hMinv,
      hg, Nat.sub_zero, hgm, hoff]
    rfl
  have zero_bit : ∀ x : ℕ, x.beq 0 = true → x.testBit s = true → False := by
    intro x hx hxs
    rw [Nat.eq_of_beq_eq_true hx, Nat.zero_testBit] at hxs
    exact Bool.false_ne_true hxs
  split_ifs at hb with h1 h2
  · exact zero_bit _ hb (by rw [Nat.testBit_and, hV, hB]; rfl)
  · omega
  · have hA : (rep (rowsM.getD (hR' + p - liveBits p M) 0) (1 <<< C) 5).testBit s = true := by
      rw [Nat.one_shiftLeft, testBit_rep (hrows _) (by positivity), hs, Nat.mul_add_mod,
        Nat.mod_eq_of_lt hL]
      have hs32 : 2 ^ C * g + L < 2 ^ C * 2 ^ 5 := by
        have := slotO_lt (C := C) hg hL; rw [pow_add] at this; exact this
      rw [show decide (2 ^ C * g + L < 2 ^ C * 2 ^ 5) = true from decide_eq_true hs32,
        Bool.true_and, ← hcount_ge_iff hnM]
      change _ ≤ hM'
      omega
    exact zero_bit _ hb (by rw [Nat.testBit_and, Nat.testBit_and, hV, hB, hA]; rfl)

end VSym
