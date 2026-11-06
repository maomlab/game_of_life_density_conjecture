import GolDensity.VPeriodBits

/-!
# Laminated configurations by bitsliced checks

A period-2 configuration is *laminated* with `w` free rows when both generations agree with a
background slab on the rows `(w + 2) k` and `(w + 2) k + 1` (`Laminated`): the slab cell in row `j`
of a column of parity `e` (`e = true` for even columns) is `β e j`.  Between two slabs lies a strip
of `w` rows.  Column `i` of strip `k` is `colS x w k i` (`2w` bits); with the slab rows on both
sides it is the extended column `colE x w k i = ext w β (par i) (colS x w k i)` of `w + 4` rows.
Three consecutive extended columns satisfy the Life constraints at their rows `1 … w + 2`
(`edgeL_colE`), i.e. at the strip rows and the slab rows next to them; Life has radius 1, so the
two slab rows decouple the strips.

The checks `lchk w β b e T_e T_(!e) M` for both parities `e` and all middle columns `M` give
`live(M) + h_e(L, M) ≤ b + h_(!e)(M, R)` on every valid edge (`lchk_sound`), with the potentials
`h_e` read from nested threshold planes.  Summing along `n` columns the potential telescopes, so
the strip rows of `n` columns hold at most `b n + |T|` live cells over the two generations; with
`2 b + (live slab cells of an even and an odd column) ≤ 2 (w + 2)` the density is at most `1/2`
(`laminated_density_le_half`).
-/

open Finset Bitslice

namespace Lam

/-- The parity flag of a column: `true` for even columns. -/
def par (i : ℤ) : Bool := decide (i % 2 = 0)

theorem par_sub_one (i : ℤ) : par (i - 1) = !par i := by
  unfold par
  by_cases h : i % 2 = 0
  · have h' : ¬ (i - 1) % 2 = 0 := by omega
    simp [h, h']
  · have h' : (i - 1) % 2 = 0 := by omega
    simp [h, h']

theorem par_add_one (i : ℤ) : par (i + 1) = !par i := by
  unfold par
  by_cases h : i % 2 = 0
  · have h' : ¬ (i + 1) % 2 = 0 := by omega
    simp [h, h']
  · have h' : (i + 1) % 2 = 0 := by omega
    simp [h, h']

/-- `x` is laminated with `w` free rows between slabs `β`: both generations agree with `β` on the
rows `(w + 2) k` and `(w + 2) k + 1`. -/
def Laminated (w : ℕ) (β : Bool → ℕ → Bool) (x : Config) : Prop :=
  ∀ t, t < 2 → ∀ (i k : ℤ) (j : ℕ), j < 2 → (life^[t] x) (i, ((w : ℤ) + 2) * k + j) = β (par i) j

/-- Density bound `c` for laminated period-2 configurations. -/
def LamBound (w : ℕ) (β : Bool → ℕ → Bool) (c : ℝ) : Prop :=
  ∀ x : Config, life^[2] x = x → Laminated w β x →
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ, phaseAvgDensity x 2 v n ≤ c + ε

/-! ## Extended columns and valid edges -/

/-- Bit `k` of the extended column (rows `0 … w + 3`, bit `2 r + t`) with slab rows `β e` and free
rows `2 … w + 1` given by `X`. -/
def extBit (w : ℕ) (β : Bool → ℕ → Bool) (e : Bool) (X k : ℕ) : Bool :=
  if k < 4 then β e (k / 2) else if k < 2 * w + 4 then X.testBit (k - 4)
  else β e ((k - (2 * w + 4)) / 2)

def ext (w : ℕ) (β : Bool → ℕ → Bool) (e : Bool) (X : ℕ) : ℕ :=
  Nat.ofBits fun k : Fin (2 * (w + 4)) => extBit w β e X k.1

theorem testBit_ext {w : ℕ} {β : Bool → ℕ → Bool} {e : Bool} {X k : ℕ} (hk : k < 2 * (w + 4)) :
    (ext w β e X).testBit k = extBit w β e X k := by
  unfold ext
  rw [Nat.testBit_ofBits]
  simp only [hk, ↓reduceDIte]

/-- A valid edge: the Life constraints at the rows `1 … w + 2` of three extended columns. -/
def edgeL (w L M R : ℕ) : Bool :=
  (List.range (w + 2)).all fun r => cellOK (w + 4) L M R (r + 1) 0 && cellOK (w + 4) L M R (r + 1) 1

/-- Input masks over the slots `2^(2w) R + L` for an extended side column: the slab bits are
constant, the free bits are the variables `o … o + 2w - 1` (`o = 0` for `L`, `2w` for `R`). -/
def inX (w : ℕ) (β : Bool → ℕ → Bool) (e : Bool) (on o : ℕ) : List ℕ :=
  (List.range (2 * (w + 4))).map fun k =>
    if k < 4 then (if β e (k / 2) then on else 0)
    else if k < 2 * w + 4 then vmask (4 * w) (o + (k - 4))
    else (if β e ((k - (2 * w + 4)) / 2) then on else 0)

theorem testBit_inX {w : ℕ} {β : Bool → ℕ → Bool} {e : Bool} {on L R k : ℕ}
    (hL : L < 2 ^ (2 * w)) (hR : R < 2 ^ (2 * w)) (hon : on.testBit (2 ^ (2 * w) * R + L) = true)
    (hk : k < 2 * (w + 4)) :
    ((inX w β e on 0).getD k 0).testBit (2 ^ (2 * w) * R + L) = (ext w β e L).testBit k ∧
      ((inX w β e on (2 * w)).getD k 0).testBit (2 ^ (2 * w) * R + L) = (ext w β e R).testBit k := by
  have hs := slot_lt (p := w) hL hR
  have hv : ∀ i, (vmask (4 * w) i).testBit (2 ^ (2 * w) * R + L) =
      if i < 2 * w then L.testBit i else R.testBit (i - 2 * w) := by
    intro i; rw [testBit_vmask _ _ _ hs, testBit_slot hL]
  have hc : ∀ b : Bool, (if b then on else 0).testBit (2 ^ (2 * w) * R + L) = b := by
    intro b; cases b <;> simp [hon]
  simp only [inX, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
    Option.map_some, Option.getD_some, testBit_ext hk, extBit]
  by_cases h1 : k < 4
  · simp only [h1, ↓reduceIte, hc, and_self]
  · by_cases h2 : k < 2 * w + 4
    · simp only [h1, h2, ↓reduceIte, hv]
      refine ⟨by simp only [Nat.zero_add, show k - 4 < 2 * w by omega, ↓reduceIte], ?_⟩
      simp only [show ¬ (2 * w + (k - 4) < 2 * w) by omega, ↓reduceIte]; congr 1; omega
    · simp only [h1, h2, ↓reduceIte, hc, and_self]

/-- `cellBad` read slot by slot, for any input lists that read the columns `L`, `M`, `R`. -/
theorem testBit_cellBad' {p on s : ℕ} (hp : 0 < p) (hon : on.testBit s = true)
    {Ls Ms Rs : List ℕ} {L M R : ℕ}
    (iL : ∀ k < 2 * p, (Ls.getD k 0).testBit s = L.testBit k)
    (iM : ∀ k < 2 * p, (Ms.getD k 0).testBit s = M.testBit k)
    (iR : ∀ k < 2 * p, (Rs.getD k 0).testBit s = R.testBit k)
    {r t : ℕ} (hr : r < p) (ht : t < 2) :
    (cellBad p on Ls Ms Rs r t).testBit s = !cellOK p L M R r t := by
  have hup : (r + p - 1) % p < p := Nat.mod_lt _ hp
  have hdn : (r + 1) % p < p := Nat.mod_lt _ hp
  have iL' := fun q t' (hq : q < p) (ht' : t' < 2) => iL (2 * q + t') (by omega)
  have iR' := fun q t' (hq : q < p) (ht' : t' < 2) => iR (2 * q + t') (by omega)
  have iM' := fun q t' (hq : q < p) (ht' : t' < 2) => iM (2 * q + t') (by omega)
  simp only [cellBad, cellOK, cb, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and,
    testBit_lifeN hon, testBit_ge4N, iL' _ _ hup ht, iL' _ _ hr ht, iL' _ _ hdn ht,
    iL' _ _ hr (show 1 - t < 2 by omega), iR' _ _ hup ht, iR' _ _ hr ht, iR' _ _ hdn ht,
    iR' _ _ hr (show 1 - t < 2 by omega), iM' _ _ hup ht, iM' _ _ hr ht, iM' _ _ hdn ht,
    iM' _ _ hr (show 1 - t < 2 by omega), lifeB_spec, ge4B_spec, Bool.not_not]
  rfl

/-- The slots `(L, R)` for which the extended columns `(L, M, R)` (side columns of parity `!e`,
middle column of parity `e`) are not a valid edge. -/
def badL (w : ℕ) (β : Bool → ℕ → Bool) (e : Bool) (on M : ℕ) : ℕ :=
  let Ls := inX w β (!e) on 0
  let Ms := inM (w + 4) on (ext w β e M)
  let Rs := inX w β (!e) on (2 * w)
  orAll ((List.range (w + 2)).map fun r =>
    cellBad (w + 4) on Ls Ms Rs (r + 1) 0 ||| cellBad (w + 4) on Ls Ms Rs (r + 1) 1)

/-- **The validity mask.** -/
theorem testBit_badL {w : ℕ} {β : Bool → ℕ → Bool} {e : Bool} {on M L R : ℕ}
    (hL : L < 2 ^ (2 * w)) (hR : R < 2 ^ (2 * w)) (hon : on.testBit (2 ^ (2 * w) * R + L) = true) :
    (badL w β e on M).testBit (2 ^ (2 * w) * R + L) =
      !edgeL w (ext w β (!e) L) (ext w β e M) (ext w β (!e) R) := by
  simp only [badL, testBit_orAll, List.any_map, edgeL]
  apply any_eq_not_all
  intro r hr
  have hr' := List.mem_range.mp hr
  have iL := fun k (hk : k < 2 * (w + 4)) => (testBit_inX (β := β) (e := !e) hL hR hon hk).1
  have iR := fun k (hk : k < 2 * (w + 4)) => (testBit_inX (β := β) (e := !e) hL hR hon hk).2
  have iM := fun k (hk : k < 2 * (w + 4)) => testBit_inM (p := w + 4) (M := ext w β e M) hon hk
  simp only [Function.comp, Nat.testBit_or,
    testBit_cellBad' (by omega) hon iL iM iR (show r + 1 < w + 4 by omega) (by norm_num : 0 < 2),
    testBit_cellBad' (by omega) hon iL iM iR (show r + 1 < w + 4 by omega) (by norm_num : 1 < 2),
    Bool.not_and]

/-- **The check for the middle column `M` of parity `e`**: potential `TA` on the pairs ending at
`M`, `TB` on the pairs starting at `M`, budget `b`. -/
def lchk (w : ℕ) (β : Bool → ℕ → Bool) (b : ℕ) (e : Bool) (TA TB : List ℕ) (M : ℕ) : Bool :=
  let C := 2 * w
  let on := ones (2 * C)
  let V := badL w β e on M ^^^ on
  let lv := liveBits w M
  (List.range (TB.length + 1)).all fun bb =>
    let nB := bmask C (TB.getD bb 0) M ^^^ on
    if bb + b + 1 ≤ lv then Nat.beq (V &&& nB) 0
    else if TA.length + lv < bb + b + 1 then true
    else Nat.beq (V &&& nB &&& amask C (TA.getD (bb + b - lv) 0) M) 0

/-- **Soundness of the check for one middle column.** -/
theorem lchk_sound {w : ℕ} {β : Bool → ℕ → Bool} {b : ℕ} {e : Bool} {TA TB : List ℕ}
    (hA : nestedOK TA = true) (hB : nestedOK TB = true) {M : ℕ}
    (h : lchk w β b e TA TB M = true) {L R : ℕ} (hL : L < 2 ^ (2 * w)) (hR : R < 2 ^ (2 * w))
    (he : edgeL w (ext w β (!e) L) (ext w β e M) (ext w β (!e) R) = true) :
    liveBits w M + hval (2 * w) TA L M ≤ b + hval (2 * w) TB M R := by
  by_contra hlt
  have hlt : b + hval (2 * w) TB M R < liveBits w M + hval (2 * w) TA L M := by omega
  set s := 2 ^ (2 * w) * R + L with hs
  have hslot : s < 2 ^ (2 * (2 * w)) := by
    rw [show 2 * (2 * w) = 4 * w by ring]; exact slot_lt hL hR
  have hon : (ones (2 * (2 * w))).testBit s = true := testBit_ones hslot
  set hL' := hval (2 * w) TA L M with hhL
  set hR' := hval (2 * w) TB M R with hhR
  have hRle : hR' ≤ TB.length := hcount_le _ _
  have hLle : hL' ≤ TA.length := hcount_le _ _
  simp only [lchk, List.all_eq_true, List.mem_range] at h
  have hb := h hR' (by omega)
  have hV : ((badL w β e (ones (2 * (2 * w))) M) ^^^ ones (2 * (2 * w))).testBit s = true := by
    rw [Nat.testBit_xor, hon, hs, testBit_badL hL hR hon, he]; rfl
  have hBm : (bmask (2 * w) (TB.getD hR' 0) M ^^^ ones (2 * (2 * w))).testBit s = true := by
    rw [Nat.testBit_xor, hon, hs, testBit_bmask _ _ hL hR]
    have hoff : (TB.getD hR' 0).testBit (M + 2 ^ (2 * w) * R) = false := by
      cases hx : (TB.getD hR' 0).testBit (M + 2 ^ (2 * w) * R) with
      | false => rfl
      | true =>
        have h3 : hR' + 1 ≤ hcount TB (M + 2 ^ (2 * w) * R) := (hcount_ge_iff hB hR').mpr hx
        change hR' + 1 ≤ hR' at h3
        omega
    rw [hoff]; rfl
  have zero_bit : ∀ x : ℕ, x.beq 0 = true → x.testBit s = true → False := by
    intro x hx hxs
    rw [Nat.eq_of_beq_eq_true hx, Nat.zero_testBit] at hxs
    exact Bool.false_ne_true hxs
  split_ifs at hb with h1 h2
  · exact zero_bit _ hb (by rw [Nat.testBit_and, hV, hBm]; rfl)
  · omega
  · have hAm : (amask (2 * w) (TA.getD (hR' + b - liveBits w M) 0) M).testBit s = true := by
      rw [hs, testBit_amask _ _ hL hR, ← hcount_ge_iff hA]
      change _ ≤ hL'
      omega
    exact zero_bit _ hb (by rw [Nat.testBit_and, Nat.testBit_and, hV, hBm, hAm]; rfl)

/-! ## Columns of a configuration -/

/-- Column `i` of strip `k`: rows `(w + 2) k + 2 + r`, `r < w`, both generations (bit `2 r + t`). -/
def colS (x : Config) (w : ℕ) (k i : ℤ) : ℕ :=
  Nat.ofBits fun q : Fin (2 * w) => (life^[q.1 % 2] x) (i, ((w : ℤ) + 2) * k + 2 + ((q.1 / 2 : ℕ) : ℤ))

/-- The extended column: rows `(w + 2) k + r`, `r < w + 4`. -/
def colE (x : Config) (w : ℕ) (k i : ℤ) : ℕ :=
  Nat.ofBits fun q : Fin (2 * (w + 4)) => (life^[q.1 % 2] x) (i, ((w : ℤ) + 2) * k + ((q.1 / 2 : ℕ) : ℤ))

theorem colS_lt (x : Config) (w : ℕ) (k i : ℤ) : colS x w k i < 2 ^ (2 * w) := Nat.ofBits_lt_two_pow _

theorem cb_colE (x : Config) (w : ℕ) (k i : ℤ) {r t : ℕ} (hr : r < w + 4) (ht : t < 2) :
    cb (colE x w k i) r t = (life^[t] x) (i, ((w : ℤ) + 2) * k + (r : ℤ)) := by
  unfold cb colE
  rw [Nat.testBit_ofBits]
  simp only [show 2 * r + t < 2 * (w + 4) by omega, ↓reduceDIte]
  have h1 : (2 * r + t) % 2 = t := by omega
  have h2 : (2 * r + t) / 2 = r := by omega
  simp only [h1, h2]

/-- The constraints at one row of a column triple hold when the columns read a configuration and
its successor. -/
theorem cellOK_of (y : Config) (i Y : ℤ) {p L M R r t : ℕ}
    (hL0 : cb L ((r + p - 1) % p) t = y (i - 1, Y - 1)) (hL1 : cb L r t = y (i - 1, Y))
    (hL2 : cb L ((r + 1) % p) t = y (i - 1, Y + 1))
    (hM0 : cb M ((r + p - 1) % p) t = y (i, Y - 1)) (hM1 : cb M r t = y (i, Y))
    (hM2 : cb M ((r + 1) % p) t = y (i, Y + 1))
    (hR0 : cb R ((r + p - 1) % p) t = y (i + 1, Y - 1)) (hR1 : cb R r t = y (i + 1, Y))
    (hR2 : cb R ((r + 1) % p) t = y (i + 1, Y + 1))
    (hLn : cb L r (1 - t) = life y (i - 1, Y)) (hMn : cb M r (1 - t) = life y (i, Y))
    (hRn : cb R r (1 - t) = life y (i + 1, Y)) :
    cellOK p L M R r t = true := by
  unfold cellOK
  simp only [hL0, hL1, hL2, hM0, hM1, hM2, hR0, hR1, hR2, hLn, hMn, hRn]
  have hA := VBits.liveNeighbors_explicit y i Y
  have hB := VBits.liveNeighbors_explicit y (i - 1) Y
  have hC := VBits.liveNeighbors_explicit y (i + 1) Y
  simp only [sub_add_cancel, add_sub_cancel_right] at hB hC
  rw [life_apply y (i, Y), hA, life_apply y (i - 1, Y), life_apply y (i + 1, Y), Bool.xor_self,
    Bool.false_or]
  have hBL : (lifeRule (y (i - 1, Y)) (liveNeighbors y (i - 1, Y)) &&
      decide (4 ≤ bit (y (i - 1, Y - 1)) + bit (y (i - 1, Y + 1)) + bit (y (i, Y - 1)) +
        bit (y (i, Y)) + bit (y (i, Y + 1)))) = false := by
    cases h : lifeRule (y (i - 1, Y)) (liveNeighbors y (i - 1, Y))
    · rfl
    · have := VBits.le_three_of_lifeRule h
      rw [hB] at this
      simp only [Bool.true_and, decide_eq_false_iff_not]; omega
  have hCR : (lifeRule (y (i + 1, Y)) (liveNeighbors y (i + 1, Y)) &&
      decide (4 ≤ bit (y (i + 1, Y - 1)) + bit (y (i + 1, Y + 1)) + bit (y (i, Y - 1)) +
        bit (y (i, Y)) + bit (y (i, Y + 1)))) = false := by
    cases h : lifeRule (y (i + 1, Y)) (liveNeighbors y (i + 1, Y))
    · rfl
    · have := VBits.le_three_of_lifeRule h
      rw [hC] at this
      simp only [Bool.true_and, decide_eq_false_iff_not]; omega
  rw [hBL, hCR]; rfl

/-- **Real extended columns form valid edges.** -/
theorem edgeL_colE (x : Config) (hx : life^[2] x = x) (w : ℕ) (k i : ℤ) :
    edgeL w (colE x w k (i - 1)) (colE x w k i) (colE x w k (i + 1)) = true := by
  unfold edgeL
  rw [List.all_eq_true]
  intro r hr
  rw [List.mem_range] at hr
  have hup : (r + 1 + (w + 4) - 1) % (w + 4) = r := by
    rw [show r + 1 + (w + 4) - 1 = r + (w + 4) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hdn : (r + 1 + 1) % (w + 4) = r + 2 := Nat.mod_eq_of_lt (by omega)
  set Y : ℤ := ((w : ℤ) + 2) * k + ((r + 1 : ℕ) : ℤ) with hY
  have e0 : ((w : ℤ) + 2) * k + ((r : ℕ) : ℤ) = Y - 1 := by rw [hY]; push_cast; ring
  have e2 : ((w : ℤ) + 2) * k + ((r + 2 : ℕ) : ℤ) = Y + 1 := by rw [hY]; push_cast; ring
  have key : ∀ t, t < 2 → cellOK (w + 4) (colE x w k (i - 1)) (colE x w k i) (colE x w k (i + 1))
      (r + 1) t = true := by
    intro t ht
    have hnext : life^[1 - t] x = life (life^[t] x) := by
      rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
      · rfl
      · have h2 : life (life x) = x := by simpa [Function.iterate_succ_apply'] using hx
        simp only [Function.iterate_one, Nat.sub_self, Function.iterate_zero, id]
        exact h2.symm
    have c := fun i' (q : ℕ) (hq : q < w + 4) => cb_colE x w k i' hq ht
    have cn := fun i' => cb_colE x w k i' (r := r + 1) (by omega) (show 1 - t < 2 by omega)
    rw [hnext] at cn
    apply cellOK_of (life^[t] x) i Y
    all_goals first
      | (rw [hup, c _ _ (by omega), e0])
      | (rw [hdn, c _ _ (by omega), e2])
      | (rw [c _ _ (by omega)])
      | (rw [cn])
  simp [key 0 (by norm_num), key 1 (by norm_num)]

/-- **The extended column of a laminated configuration** is its strip column with the slabs. -/
theorem colE_eq {w : ℕ} {β : Bool → ℕ → Bool} {x : Config} (hl : Laminated w β x) (k i : ℤ) :
    colE x w k i = ext w β (par i) (colS x w k i) := by
  apply Nat.eq_of_testBit_eq
  intro q
  by_cases hq : q < 2 * (w + 4)
  · rw [testBit_ext hq]
    unfold colE extBit
    rw [Nat.testBit_ofBits]
    simp only [hq, ↓reduceDIte]
    by_cases h1 : q < 4
    · simp only [h1, ↓reduceIte]
      exact hl (q % 2) (by omega) i k (q / 2) (by omega)
    · by_cases h2 : q < 2 * w + 4
      · simp only [h1, h2, ↓reduceIte]
        unfold colS
        rw [Nat.testBit_ofBits]
        simp only [show q - 4 < 2 * w by omega, ↓reduceDIte]
        have e1 : (q - 4) % 2 = q % 2 := by omega
        have e2 : ((w : ℤ) + 2) * k + 2 + (((q - 4) / 2 : ℕ) : ℤ) = ((w : ℤ) + 2) * k + ((q / 2 : ℕ) : ℤ) := by
          have : (q - 4) / 2 + 2 = q / 2 := by omega
          rw [← this]; push_cast; ring
        rw [e1, e2]
      · simp only [h1, h2, ↓reduceIte]
        have h3 := hl (q % 2) (by omega) i (k + 1) ((q - (2 * w + 4)) / 2) (by omega)
        have e3 : ((w : ℤ) + 2) * (k + 1) + (((q - (2 * w + 4)) / 2 : ℕ) : ℤ) =
            ((w : ℤ) + 2) * k + ((q / 2 : ℕ) : ℤ) := by
          have : (q - (2 * w + 4)) / 2 + (w + 2) = q / 2 := by omega
          rw [← this]; push_cast; ring
        rw [e3] at h3
        exact h3
  · have h0 : (colE x w k i).testBit q = false := by
      unfold colE; rw [Nat.testBit_ofBits]; simp [hq]
    have h1 : (ext w β (par i) (colS x w k i)).testBit q = false := by
      unfold ext; rw [Nat.testBit_ofBits]; simp [hq]
    rw [h0, h1]

/-! ## Counting -/

/-- Live cells of a strip column, both generations. -/
theorem liveBits_colS (x : Config) (w : ℕ) (k i : ℤ) :
    liveBits w (colS x w k i) = ∑ r ∈ range w, (bit (x (i, ((w : ℤ) + 2) * k + 2 + (r : ℤ))) +
      bit (life x (i, ((w : ℤ) + 2) * k + 2 + (r : ℤ)))) := by
  unfold liveBits
  rw [VBits.list_sum_range]
  have e : ∀ q ∈ range (2 * w), bit ((colS x w k i).testBit q) =
      bit ((life^[q % 2] x) (i, ((w : ℤ) + 2) * k + 2 + ((q / 2 : ℕ) : ℤ))) := by
    intro q hq
    rw [mem_range] at hq
    unfold colS
    rw [Nat.testBit_ofBits]
    simp only [hq, ↓reduceDIte]
  rw [Finset.sum_congr rfl e,
    VBits.sum_pairs (fun q => bit ((life^[q % 2] x) (i, ((w : ℤ) + 2) * k + 2 + ((q / 2 : ℕ) : ℤ)))) w]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have h1 : (2 * r) % 2 = 0 := by omega
  have h2 : (2 * r) / 2 = r := by omega
  have h3 : (2 * r + 1) % 2 = 1 := by omega
  have h4 : (2 * r + 1) / 2 = r := by omega
  simp only [h1, h2, h3, h4, Function.iterate_zero, id, Function.iterate_one]

/-- Rows `c … c + n - 1` lie in `n / P + 2` whole periods of `P` rows. -/
theorem rows_le (f : ℤ → ℕ) {P : ℕ} (hP : 0 < P) (c : ℤ) (n : ℕ) :
    ∑ j ∈ range n, f (c + j) ≤
      ∑ m ∈ range (n / P + 2), ∑ r ∈ range P, f ((P : ℤ) * (c / P + m) + r) := by
  have hPz : (0 : ℤ) < P := by exact_mod_cast hP
  have hd0 : 0 ≤ c % P := Int.emod_nonneg c (by omega)
  have hdP : c % P < P := Int.emod_lt_of_pos c hPz
  have hc : c = P * (c / P) + c % P := (Int.mul_ediv_add_emod c P).symm
  obtain ⟨dn, hdn⟩ : ∃ dn : ℕ, c % P = dn := ⟨(c % P).toNat, (Int.toNat_of_nonneg hd0).symm⟩
  have hdnP : dn < P := by omega
  have hblk : ∀ m : ℕ, ∑ u ∈ range (P * m), f ((P : ℤ) * (c / P) + u) =
      ∑ m' ∈ range m, ∑ r ∈ range P, f ((P : ℤ) * (c / P + m') + r) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show P * (m + 1) = P * m + P by ring, Finset.sum_range_add, ih, Finset.sum_range_succ]
      congr 1
      refine Finset.sum_congr rfl (fun r _ => ?_)
      congr 1; push_cast; ring
  have hsub : ∑ j ∈ range n, f (c + j) ≤ ∑ u ∈ range (P * (n / P + 2)), f ((P : ℤ) * (c / P) + u) := by
    have e : ∑ j ∈ range n, f (c + j) = ∑ u ∈ Ico dn (dn + n), f ((P : ℤ) * (c / P) + u) := by
      rw [Finset.sum_Ico_eq_sum_range, show dn + n - dn = n by omega]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      congr 1
      conv_lhs => rw [hc, hdn]
      push_cast; ring
    rw [e]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro u hu
      rw [mem_Ico] at hu
      rw [mem_range]
      have h1 : n < P * (n / P + 1) := by
        have := Nat.div_add_mod n P
        have := Nat.mod_lt n hP
        nlinarith
      nlinarith
    · intros; exact Nat.zero_le _
  rw [← hblk]
  exact hsub

/-- Over `n` consecutive columns the even and the odd columns alternate. -/
theorem parity_sum (g : Bool → ℕ) (a : ℤ) :
    ∀ n : ℕ, 2 * ∑ m ∈ range n, g (par (a + m)) ≤ (n + 1) * (g true + g false)
  | 0 => by simp
  | 1 => by
    simp only [Finset.sum_range_one, Nat.cast_zero, add_zero]
    cases par a <;> omega
  | n + 2 => by
    have ih := parity_sum g a n
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hp : par (a + ((n + 1 : ℕ) : ℤ)) = !par (a + (n : ℤ)) := by
      rw [show a + ((n + 1 : ℕ) : ℤ) = a + n + 1 by push_cast; ring, par_add_one]
    rw [hp]
    cases par (a + (n : ℤ)) <;> simp only [Bool.not_true, Bool.not_false] <;> nlinarith

/-- Live cell-phases of the two slab rows of a column of parity `e`. -/
def gs (β : Bool → ℕ → Bool) (e : Bool) : ℕ := 2 * (bit (β e 0) + bit (β e 1))

/-! ## The density bound -/

/-- The potential table for the pairs whose right column has parity `e`. -/
def Tsel (T1 T0 : List ℕ) (e : Bool) : List ℕ := if e then T1 else T0

/-- The potential between the columns `i - 1` and `i` of strip `k`. -/
def phi (w : ℕ) (T1 T0 : List ℕ) (x : Config) (k i : ℤ) : ℕ :=
  hval (2 * w) (Tsel T1 T0 (par i)) (colS x w k (i - 1)) (colS x w k i)

theorem phi_le (w : ℕ) (T1 T0 : List ℕ) (x : Config) (k i : ℤ) :
    phi w T1 T0 x k i ≤ T1.length + T0.length := by
  unfold phi hval Tsel
  split
  · have := hcount_le (colS x w k (i - 1) + 2 ^ (2 * w) * colS x w k i) T1; omega
  · have := hcount_le (colS x w k (i - 1) + 2 ^ (2 * w) * colS x w k i) T0; omega

section bound
variable {w : ℕ} {β : Bool → ℕ → Bool} {b : ℕ} {T1 T0 : List ℕ}
  (hn1 : nestedOK T1 = true) (hn0 : nestedOK T0 = true)
  (h1 : ∀ M < 2 ^ (2 * w), lchk w β b true T1 T0 M = true)
  (h0 : ∀ M < 2 ^ (2 * w), lchk w β b false T0 T1 M = true)
  (x : Config) (hx : life^[2] x = x) (hl : Laminated w β x)
include hn1 hn0 h1 h0 hx hl

theorem column_step (k i : ℤ) :
    liveBits w (colS x w k i) + phi w T1 T0 x k i ≤ b + phi w T1 T0 x k (i + 1) := by
  have hedge := edgeL_colE x hx w k i
  rw [colE_eq hl, colE_eq hl, colE_eq hl, par_sub_one, par_add_one] at hedge
  have hchk : lchk w β b (par i) (Tsel T1 T0 (par i)) (Tsel T1 T0 (!par i)) (colS x w k i) = true := by
    cases par i
    · exact h0 _ (colS_lt x w k i)
    · exact h1 _ (colS_lt x w k i)
  have hA : nestedOK (Tsel T1 T0 (par i)) = true := by cases par i <;> assumption
  have hB : nestedOK (Tsel T1 T0 (!par i)) = true := by cases par i <;> assumption
  have h := lchk_sound hA hB hchk (colS_lt x w k (i - 1)) (colS_lt x w k (i + 1)) hedge
  unfold phi
  rw [show i + 1 - 1 = i by ring, par_add_one]
  exact h

/-- **Telescoping** along `n` columns of a strip. -/
theorem telescope (k a : ℤ) : ∀ n : ℕ,
    ∑ m ∈ range n, liveBits w (colS x w k (a + m)) + phi w T1 T0 x k a ≤
      b * n + phi w T1 T0 x k (a + n)
  | 0 => by simp
  | n + 1 => by
    have ih := telescope k a n
    have hs := column_step hn1 hn0 h1 h0 x hx hl k (a + n)
    rw [Finset.sum_range_succ, show a + ((n + 1 : ℕ) : ℤ) = a + n + 1 by push_cast; ring]
    rw [mul_add, mul_one]
    omega

/-- One period of `w + 2` rows over `n` columns: the strip and the two slab rows. -/
theorem period_bound (v1 k : ℤ) (n : ℕ) :
    ∑ r ∈ range (w + 2), ∑ a ∈ range n, (bit (x (v1 + a, ((w : ℤ) + 2) * k + r)) +
        bit (life x (v1 + a, ((w : ℤ) + 2) * k + r))) ≤
      b * n + (T1.length + T0.length) + ∑ a ∈ range n, gs β (par (v1 + a)) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hstrip : ∑ r ∈ range w, ∑ a ∈ range n, (bit (x (v1 + a, ((w : ℤ) + 2) * k + ((r + 1 + 1 : ℕ) : ℤ))) +
      bit (life x (v1 + a, ((w : ℤ) + 2) * k + ((r + 1 + 1 : ℕ) : ℤ)))) =
      ∑ a ∈ range n, liveBits w (colS x w k (v1 + a)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [liveBits_colS]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    have e : ((w : ℤ) + 2) * k + ((r + 1 + 1 : ℕ) : ℤ) = ((w : ℤ) + 2) * k + 2 + (r : ℤ) := by
      push_cast; ring
    rw [e]
  have hslab : ∀ j : ℕ, j < 2 → ∀ a : ℕ,
      bit (x (v1 + a, ((w : ℤ) + 2) * k + ((j : ℕ) : ℤ))) +
        bit (life x (v1 + a, ((w : ℤ) + 2) * k + ((j : ℕ) : ℤ))) = 2 * bit (β (par (v1 + a)) j) := by
    intro j hj a
    have e0 := hl 0 (by norm_num) (v1 + a) k j hj
    have e1 := hl 1 (by norm_num) (v1 + a) k j hj
    simp only [Function.iterate_zero, id, Function.iterate_one] at e0 e1
    rw [e0, e1]; ring
  have hs0 := Finset.sum_congr rfl (fun a (_ : a ∈ range n) => hslab 0 (by norm_num) a)
  have hs1 := Finset.sum_congr rfl (fun a (_ : a ∈ range n) => hslab 1 (by norm_num) a)
  simp only [Nat.cast_zero, Nat.cast_one] at hs0 hs1
  have hcomb : ∑ a ∈ range n, 2 * bit (β (par (v1 + ↑a)) 0) + ∑ a ∈ range n, 2 * bit (β (par (v1 + ↑a)) 1) =
      ∑ a ∈ range n, gs β (par (v1 + a)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    unfold gs; ring
  have ht := telescope hn1 hn0 h1 h0 x hx hl k v1 n
  have hp := phi_le w T1 T0 x k (v1 + n)
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add] at hstrip ⊢
  omega

end bound

/-- **Laminated configurations have density at most `1/2`**, from nested threshold planes `T1`
(pairs whose right column is even) and `T0` (odd) that pass the bitsliced check for both parities
and every middle column, when the budget `b` and the slabs average `1/2`. -/
theorem laminated_density_le_half {w : ℕ} {β : Bool → ℕ → Bool} {b : ℕ} (T1 T0 : List ℕ)
    (hn1 : nestedOK T1 = true) (hn0 : nestedOK T0 = true)
    (hbud : 2 * b + gs β true + gs β false ≤ 2 * (w + 2))
    (h1 : ∀ M < 2 ^ (2 * w), lchk w β b true T1 T0 M = true)
    (h0 : ∀ M < 2 ^ (2 * w), lchk w β b false T0 T1 M = true) : LamBound w β (1 / 2) := by
  intro x hx hl ε hε
  set K : ℕ := T1.length + T0.length with hK
  set G : ℕ := gs β true + gs β false with hG
  set D : ℕ := 1 + 3 * K + 4 * (w + 2) with hD
  obtain ⟨N, hN⟩ := exists_nat_gt ((D : ℝ) / ε)
  refine ⟨N + 1, fun n hn v => ?_⟩
  set F : ℤ → ℕ := fun y => ∑ a ∈ range n, (bit (x (v.1 + a, y)) + bit (life x (v.1 + a, y))) with hF
  have hbit : ∀ c : Bool, (if c = true then (1 : ℝ) else 0) = ((bit c : ℕ) : ℝ) := by
    intro c; cases c <;> simp [bit]
  have hbox : (∑ t ∈ range 2, (liveCount (life^[t] x) (box v n) : ℝ)) =
      ∑ j ∈ range n, (F (v.2 + j) : ℝ) := by
    simp only [liveCount_box, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Function.iterate_zero, id, Function.iterate_one]
    rw [← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [hF, Nat.cast_sum, Nat.cast_add, hbit]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    congr 1
    by_cases hc : x (v.1 + i, v.2 + j) = true <;> simp [hc, bit]
  -- whole periods
  have hrows := rows_le F (show 0 < w + 2 by omega) v.2 n
  set S : ℕ := ∑ a ∈ range n, gs β (par (v.1 + a)) with hS
  have hper : ∀ m ∈ range (n / (w + 2) + 2), ∑ r ∈ range (w + 2),
      F (((w + 2 : ℕ) : ℤ) * (v.2 / ((w + 2 : ℕ) : ℤ) + m) + r) ≤ b * n + K + S := by
    intro m _
    have := period_bound hn1 hn0 h1 h0 x hx hl v.1 (v.2 / ((w + 2 : ℕ) : ℤ) + m) n
    simp only [hF]
    push_cast at this ⊢
    exact this
  have htot : ∑ j ∈ range n, F (v.2 + j) ≤ (n / (w + 2) + 2) * (b * n + K + S) := by
    calc _ ≤ _ := hrows
      _ ≤ ∑ m ∈ range (n / (w + 2) + 2), (b * n + K + S) := Finset.sum_le_sum hper
      _ = _ := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hSb : 2 * S ≤ (n + 1) * G := parity_sum (gs β) v.1 n
  set q : ℕ := n / (w + 2) with hq
  have hqP : q * (w + 2) ≤ n := Nat.div_mul_le_self n (w + 2)
  have hqn : q ≤ n := Nat.div_le_self n (w + 2)
  have hn1' : 1 ≤ n := by omega
  have ha : b * n + S ≤ n * (w + 2) + (w + 2) := by
    have h' : n * (2 * b + G) ≤ n * (2 * (w + 2)) := Nat.mul_le_mul_left n (by rw [hG]; omega)
    have hG2 : G ≤ 2 * (w + 2) := by rw [hG]; omega
    nlinarith
  have hb' : (q + 2) * (b * n + K + S) ≤ (q + 2) * (n * (w + 2) + (w + 2) + K) :=
    Nat.mul_le_mul_left _ (by omega)
  have hc : (q + 2) * (n * (w + 2) + (w + 2) + K) ≤ n * n + n * D := by
    have e1 : n * (q * (w + 2)) ≤ n * n := Nat.mul_le_mul_left n hqP
    have e2 : q * K ≤ n * K := Nat.mul_le_mul_right K hqn
    have e3 : 2 * (w + 2) + 2 * K ≤ n * (2 * (w + 2) + 2 * K) := by nlinarith
    nlinarith
  have hfin : ((∑ j ∈ range n, F (v.2 + j) : ℕ) : ℝ) ≤ (n : ℝ) * n + n * D := by
    have := htot.trans (hb'.trans hc)
    exact_mod_cast this
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
  have hDn : (D : ℝ) < ε * n := by
    have := (div_lt_iff₀ hε).mp hN
    nlinarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  unfold phaseAvgDensity
  rw [div_le_iff₀ (by positivity), hbox]
  push_cast at hfin ⊢
  nlinarith

end Lam
