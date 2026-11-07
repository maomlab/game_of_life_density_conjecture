import GolDensity.Bitslice

/-!
# Orbit checks for vertical periods

The bitsliced check of `GolDensity/Bitslice.lean` runs over all pairs `(L, R)` of side columns
for one middle column `M`: `2^(4p)` slots, too many for `p = 7` (one check would hold 16 GB of masks
in the kernel).  Here the slots are pairs `(L, g)`: the left column `L` and an element `g` of a
group of 32 column symmetries, the right column being `σ_g R₀` for a fixed column `R₀`.  The
potential is read from two rows only: `h(L, M)` for all `L` (the row of `M`) and `h(M, σ_g R₀)` for
the 32 values of `g`.  Checking every pair (`M₀`, `R₀`) of orbit representatives covers every valid
edge up to symmetry (`GolDensity/VPeriodSym.lean`).

* `csym π X`: the column whose bit `k` is bit `π[k]` of `X` (`testBit_csym`, `csym_comp`);
* `blk C pat`: over the slots `2^C g + L`, bit `g` of `pat` repeated on every `L` (`testBit_blk`);
* `ofPos l`: the number with set bits `l` (rows of the potential are stored sparsely);
* `vchkO` and `vchkO_sound`.
-/

namespace VSym
open Bitslice

/-! ## Bit patterns -/

/-- Bit `g + i` of `patOf l g` is `l[i]`. -/
def patOf : List Bool → ℕ → ℕ
  | [], _ => 0
  | b :: l, g => (if b then 1 <<< g else 0) ||| patOf l (g + 1)

theorem testBit_ite_shift (b : Bool) (k i : ℕ) :
    (if b = true then 1 <<< k else 0).testBit i = (b && decide (i = k)) := by
  cases b
  · simp
  · simp only [↓reduceIte, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.true_and]
    exact decide_eq_decide.mpr eq_comm

theorem testBit_patOf : ∀ (l : List Bool) (g i : ℕ),
    (patOf l g).testBit i = (decide (g ≤ i) && decide (i < g + l.length) && l.getD (i - g) false)
  | [], g, i => by simp [patOf]
  | b :: l, g, i => by
    rw [patOf, Nat.testBit_or, testBit_ite_shift, testBit_patOf l (g + 1) i]
    rcases Nat.lt_trichotomy i g with h | h | h
    · simp [show ¬ g ≤ i by omega, show ¬ g + 1 ≤ i by omega, show i ≠ g by omega]
    · subst h; simp
    · obtain ⟨d, rfl⟩ : ∃ d, i = g + 1 + d := ⟨i - g - 1, by omega⟩
      have e1 : g + 1 + d - g = d + 1 := by omega
      have e2 : g + 1 + d - (g + 1) = d := by omega
      simp only [show g + 1 + d ≠ g by omega, decide_false, Bool.and_false, Bool.false_or,
        show g ≤ g + 1 + d by omega, show g + 1 ≤ g + 1 + d by omega, decide_true, Bool.true_and,
        e1, e2, List.getD_cons_succ, List.length_cons]
      congr 1
      exact decide_eq_decide.mpr (by omega)

theorem patOf_lt : ∀ (l : List Bool) (g : ℕ), patOf l g < 2 ^ (g + l.length)
  | l, g => by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rw [testBit_patOf]
    simp [show ¬ i < g + l.length by omega]

/-! ## Column permutations -/

/-- The column whose bit `k` is bit `π[k]` of `X`. -/
def csym (π : List ℕ) (X : ℕ) : ℕ := patOf (π.map X.testBit) 0

theorem testBit_csym (π : List ℕ) (X i : ℕ) :
    (csym π X).testBit i = (decide (i < π.length) && X.testBit (π.getD i 0)) := by
  unfold csym
  rw [testBit_patOf]
  simp only [Nat.zero_le, decide_true, Bool.true_and, zero_add, List.length_map, Nat.sub_zero]
  by_cases h : i < π.length
  · simp [h, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [h]

theorem csym_lt (π : List ℕ) (X : ℕ) : csym π X < 2 ^ π.length := by
  have := patOf_lt (π.map X.testBit) 0
  simpa [csym] using this

/-- **Composition**: permuting by `ρ` and then by `π` is permuting by `π` composed with `ρ`. -/
theorem csym_comp {π ρ : List ℕ} (h : ∀ s ∈ π, s < ρ.length) (X : ℕ) :
    csym π (csym ρ X) = csym (π.map fun s => ρ.getD s 0) X := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_csym, testBit_csym, testBit_csym, List.length_map]
  by_cases hi : i < π.length
  · have hlt : π[i] < ρ.length := h _ (List.getElem_mem hi)
    simp [hi, hlt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
  · simp [hi]

/-- The identity permutation. -/
theorem csym_range {n X : ℕ} (hX : X < 2 ^ n) : csym (List.range n) X = X := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_csym, List.length_range]
  by_cases hi : i < n
  · simp [hi, List.getD_eq_getElem?_getD, List.getElem?_range hi]
  · simp only [hi, decide_false, Bool.false_and]
    exact (testBit_of_lt hX (by omega)).symm

/-! ## Sparse rows -/

/-- The number whose set bits are the elements of `l`. -/
def ofPos (l : List ℕ) : ℕ := l.foldl (fun acc P => acc ||| (1 <<< P)) 0

theorem testBit_foldl_pos (i : ℕ) : ∀ (l : List ℕ) (acc : ℕ),
    (l.foldl (fun acc P => acc ||| (1 <<< P)) acc).testBit i = (acc.testBit i || decide (i ∈ l))
  | [], acc => by simp
  | P :: l, acc => by
    rw [List.foldl_cons, testBit_foldl_pos i l, Nat.testBit_or, Nat.one_shiftLeft,
      Nat.testBit_two_pow]
    simp only [List.mem_cons, Bool.or_assoc]
    congr 1
    by_cases h : i = P
    · subst h; simp
    · simp [h, Ne.symm h]

theorem testBit_ofPos (l : List ℕ) (i : ℕ) : (ofPos l).testBit i = decide (i ∈ l) := by
  rw [ofPos, testBit_foldl_pos]; simp

theorem ofPos_lt {l : List ℕ} {m : ℕ} (h : ∀ P ∈ l, P < m) : ofPos l < 2 ^ m := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_ofPos]
  simp only [decide_eq_false_iff_not]
  intro hm
  exact absurd (h i hm) (by omega)

/-! ## Block masks over the slots `2^C g + L` -/

/-- Bit `g` of `pat` moved to position `2^C g` (`g < 2^n`). -/
def spread (C : ℕ) : ℕ → ℕ → ℕ
  | pat, 0 => pat &&& 1
  | pat, n + 1 => spread C pat n ||| (spread C (pat >>> (1 <<< n)) n <<< ((1 <<< C) * (1 <<< n)))

theorem testBit_spread (C : ℕ) : ∀ (n pat q r : ℕ), r < 2 ^ C →
    (spread C pat n).testBit (2 ^ C * q + r) =
      (decide (r = 0) && decide (q < 2 ^ n) && pat.testBit q)
  | 0, pat, q, r, hr => by
    simp only [spread, Nat.testBit_and, pow_zero]
    rw [testBit_one]
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · rcases Nat.eq_zero_or_pos r with rfl | hr0
      · simp
      · simp [show r ≠ 0 by omega]
    · have : 2 ^ C * q + r ≠ 0 := by positivity
      simp [this, show q ≠ 0 by omega]
  | n + 1, pat, q, r, hr => by
    have hW : 0 < 2 ^ C := by positivity
    have hlt : ∀ pat', spread C pat' n < 2 ^ (2 ^ C * 2 ^ n) := by
      intro pat'
      apply Nat.lt_pow_two_of_testBit
      intro j hj
      have hdiv := Nat.div_add_mod j (2 ^ C)
      have hmod := Nat.mod_lt j hW
      rw [← hdiv, testBit_spread C n pat' (j / 2 ^ C) (j % 2 ^ C) hmod]
      have : ¬ (j / 2 ^ C < 2 ^ n) := by
        intro h3
        have : j < 2 ^ C * 2 ^ n := by
          calc j = 2 ^ C * (j / 2 ^ C) + j % 2 ^ C := hdiv.symm
            _ < 2 ^ C * (j / 2 ^ C) + 2 ^ C := by omega
            _ = 2 ^ C * (j / 2 ^ C + 1) := by ring
            _ ≤ 2 ^ C * 2 ^ n := Nat.mul_le_mul_left _ h3
        omega
      simp [this]
    simp only [spread, Nat.one_shiftLeft]
    rw [testBit_or_shiftLeft (hlt pat)]
    have e2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
    by_cases hq : q < 2 ^ n
    · have h1 : 2 ^ C * q + r < 2 ^ C * 2 ^ n := by
        calc 2 ^ C * q + r < 2 ^ C * q + 2 ^ C := by omega
          _ = 2 ^ C * (q + 1) := by ring
          _ ≤ 2 ^ C * 2 ^ n := Nat.mul_le_mul_left _ hq
      rw [ite_cond_eq_true _ _ (eq_true h1), testBit_spread C n pat q r hr]
      simp [hq, show q < 2 ^ (n + 1) by omega]
    · have h1 : ¬ (2 ^ C * q + r < 2 ^ C * 2 ^ n) := by
        intro h3
        have : 2 ^ C * 2 ^ n ≤ 2 ^ C * q := Nat.mul_le_mul_left _ (by omega)
        omega
      rw [ite_cond_eq_false _ _ (eq_false h1)]
      have e3 : 2 ^ C * q + r - 2 ^ C * 2 ^ n = 2 ^ C * (q - 2 ^ n) + r := by
        rw [Nat.mul_sub]; have : 2 ^ C * 2 ^ n ≤ 2 ^ C * q := Nat.mul_le_mul_left _ (by omega)
        omega
      rw [e3, testBit_spread C n _ (q - 2 ^ n) r hr, Nat.testBit_shiftRight,
        show 2 ^ n + (q - 2 ^ n) = q by omega]
      congr 2
      exact decide_eq_decide.mpr (by omega)

/-- Over the slots `2^C g + L` (`g < 32`, `L < 2^C`): bit `g` of `pat`. -/
def blk (C pat : ℕ) : ℕ := smear (spread C pat 5) C

theorem testBit_blk {C pat g L : ℕ} (hg : g < 32) (hL : L < 2 ^ C) :
    (blk C pat).testBit (2 ^ C * g + L) = pat.testBit g := by
  unfold blk
  have hy : ∀ q r, 0 < r → r < 2 ^ C → (spread C pat 5).testBit (2 ^ C * q + r) = false := by
    intro q r hr0 hr
    rw [testBit_spread C 5 pat q r hr]
    simp [show r ≠ 0 by omega]
  rw [testBit_smear hy C le_rfl g L hL, show 2 ^ C * g = 2 ^ C * g + 0 by ring,
    testBit_spread C 5 pat g 0 (by positivity)]
  simp [hL, hg]

/-! ## The validity mask with general inputs -/

/-- The slots where `(L, M, R)` is not a valid edge, inputs given as masks. -/
def badG (p on : ℕ) (Ls Ms Rs : List ℕ) : ℕ :=
  orAll ((List.range p).map fun r => cellBad p on Ls Ms Rs r 0 ||| cellBad p on Ls Ms Rs r 1)

section general
variable {p on s L M R : ℕ} {Ls Ms Rs : List ℕ} (hon : on.testBit s = true)
  (hL : ∀ k < 2 * p, (Ls.getD k 0).testBit s = L.testBit k)
  (hM : ∀ k < 2 * p, (Ms.getD k 0).testBit s = M.testBit k)
  (hR : ∀ k < 2 * p, (Rs.getD k 0).testBit s = R.testBit k)
include hon hL hM hR

theorem testBit_cellBad_gen {r t : ℕ} (hp : 0 < p) (hr : r < p) (ht : t < 2) :
    (cellBad p on Ls Ms Rs r t).testBit s = !cellOK p L M R r t := by
  have hup : (r + p - 1) % p < p := Nat.mod_lt _ hp
  have hdn : (r + 1) % p < p := Nat.mod_lt _ hp
  have iL := fun q t' (hq : q < p) (ht' : t' < 2) => hL (2 * q + t') (by omega)
  have iR := fun q t' (hq : q < p) (ht' : t' < 2) => hR (2 * q + t') (by omega)
  have iM := fun q t' (hq : q < p) (ht' : t' < 2) => hM (2 * q + t') (by omega)
  simp only [cellBad, cellOK, cb, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and,
    testBit_lifeN hon, testBit_ge4N, iL _ _ hup ht, iL _ _ hr ht, iL _ _ hdn ht,
    iL _ _ hr (show 1 - t < 2 by omega), iR _ _ hup ht, iR _ _ hr ht, iR _ _ hdn ht,
    iR _ _ hr (show 1 - t < 2 by omega), iM _ _ hup ht, iM _ _ hr ht, iM _ _ hdn ht,
    iM _ _ hr (show 1 - t < 2 by omega), lifeB_spec, ge4B_spec, Bool.not_not]
  rfl

theorem testBit_badG (hp : 0 < p) : (badG p on Ls Ms Rs).testBit s = !edgeOK p L M R := by
  simp only [badG, testBit_orAll, List.any_map, edgeOK]
  apply any_eq_not_all
  intro r hr
  have hr' := List.mem_range.mp hr
  simp only [Function.comp, Nat.testBit_or,
    testBit_cellBad_gen hon hL hM hR hp hr' (by norm_num : 0 < 2),
    testBit_cellBad_gen hon hL hM hR hp hr' (by norm_num : 1 < 2), Bool.not_and]

end general

/-! ## The orbit check -/

/-- **The check for the middle column `M` against the 32 images of a right column.**
`Ls`: the left-column input masks (`vmask (2p + 5) k`); `Rs`: the right-column input masks (bit
`k` of `σ_g R₀` on block `g`); `rowsR`: the planes of the row of `R₀`; `Minv[g] = σ_g⁻¹ M`, so
the potential `h(M, σ_g R₀)` is read at `Minv[g]` in the row of `R₀`; `rowsM`: the planes of the
row of `M`.  The logic is that of `Bitslice.vchk`. -/
def vchkO (p : ℕ) (Ls Rs rowsR Minv rowsM : List ℕ) (M : ℕ) : Bool :=
  let C := 2 * p
  let on := ones (C + 5)
  let V := badG p on Ls (inM p on M) Rs ^^^ on
  let lv := liveBits p M
  let K := rowsM.length
  (List.range (rowsR.length + 1)).all fun bb =>
    let nB := blk C (patOf (Minv.map fun z => (rowsR.getD bb 0).testBit z) 0) ^^^ on
    if bb + p + 1 ≤ lv then Nat.beq (V &&& nB) 0
    else if K + lv < bb + p + 1 then true
    else Nat.beq (V &&& nB &&& rep (rowsM.getD (bb + p - lv) 0) (1 <<< C) 5) 0

theorem slotO_lt {C g L : ℕ} (hg : g < 32) (hL : L < 2 ^ C) : 2 ^ C * g + L < 2 ^ (C + 5) := by
  have : 2 ^ (C + 5) = 2 ^ C * 32 := by rw [pow_add]; norm_num
  rw [this]
  calc 2 ^ C * g + L < 2 ^ C * g + 2 ^ C := by omega
    _ = 2 ^ C * (g + 1) := by ring
    _ ≤ 2 ^ C * 32 := Nat.mul_le_mul_left _ (by omega)

/-- **Soundness of the orbit check.** -/
theorem vchkO_sound {p : ℕ} (hp : 0 < p) {Ls Rs rowsR Minv rowsM : List ℕ} {M : ℕ}
    (hnR : nestedOK rowsR = true) (hnM : nestedOK rowsM = true)
    (hrows : ∀ a, rowsM.getD a 0 < 2 ^ 2 ^ (2 * p))
    (hLs : ∀ k < 2 * p, Ls.getD k 0 = vmask (2 * p + 5) k)
    (Rimg : ℕ → ℕ)
    (hRs : ∀ k < 2 * p, ∀ g < 32, ∀ L < 2 ^ (2 * p),
      (Rs.getD k 0).testBit (2 ^ (2 * p) * g + L) = (Rimg g).testBit k)
    (hMinv : Minv.length = 32)
    (h : vchkO p Ls Rs rowsR Minv rowsM M = true) {L g : ℕ} (hL : L < 2 ^ (2 * p)) (hg : g < 32)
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
  simp only [vchkO, List.all_eq_true, List.mem_range] at h
  have hb := h hR' (by omega)
  have iL : ∀ k < 2 * p, (Ls.getD k 0).testBit s = L.testBit k := by
    intro k hk
    rw [hLs k hk, testBit_vmask _ _ _ hslot, hs, testBit_slot hL]
    simp [show k < C by omega]
  have iM : ∀ k < 2 * p, ((inM p (ones (C + 5)) M).getD k 0).testBit s = M.testBit k :=
    fun k hk => testBit_inM hon hk
  have iR : ∀ k < 2 * p, (Rs.getD k 0).testBit s = (Rimg g).testBit k :=
    fun k hk => hRs k hk g hg L hL
  have hV : ((badG p (ones (C + 5)) Ls (inM p (ones (C + 5)) M) Rs) ^^^ ones (C + 5)).testBit s =
      true := by
    rw [Nat.testBit_xor, hon, testBit_badG hon iL iM iR hp, he]; rfl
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

/-! ## The right-column masks -/

/-- Bit `k` of the images `imgs[g]`, on block `g`. -/
def rsOf (p : ℕ) (imgs : List ℕ) : List ℕ :=
  (List.range (2 * p)).map fun k => blk (2 * p) (patOf (imgs.map fun Y => Y.testBit k) 0)

theorem testBit_rsOf {p : ℕ} {imgs : List ℕ} (himgs : imgs.length = 32) {k g L : ℕ}
    (hk : k < 2 * p) (hg : g < 32) (hL : L < 2 ^ (2 * p)) :
    ((rsOf p imgs).getD k 0).testBit (2 ^ (2 * p) * g + L) = (imgs.getD g 0).testBit k := by
  simp only [rsOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
    Option.map_some, Option.getD_some]
  rw [testBit_blk hg hL, testBit_patOf]
  have hgl : g < imgs.length := by omega
  simp [hg, himgs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hgl]

end VSym
