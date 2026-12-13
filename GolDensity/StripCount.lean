import GolDensity.StripDefectsCode

/-!
# Counting the windows a core round drops (ROADMAP B.13(a))

A *core round* replaces a window set `W_t` (lists `vl`) by the windows `W_{t+1}` (lists `vk`) on cycles
of the plain product of `W_t` with an extension skeleton.  A window off every cycle can occur only
boundedly often along a row: this file proves it from a **rank function** on the product, the
topological order of its strongly connected components, which never decreases along an edge and rises
on every edge whose window is outside `W_{t+1}` (`RankOK`).

* `rank_path`: along one row segment read from the start state, the windows outside `W_{t+1}` number
  at most the maximal rank `R`;
* `row_count`: if every row of a configuration has at most `Bt` windows outside `W_t` and the skeleton
  is locally sound (`LSound2`, depth `d`), every row has at most
  `7 (2d + 1) Bt + ((2d + 1) Bt + 1) R` windows outside `W_{t+1}`.  The row is cut at the *bad
  columns* (an invalid window within `d` rows); a segment between bad columns is read from the start
  state, and the skeleton stays alive on it by local soundness.  No restarts are needed: the counting
  of each segment is separate.

Iterating from the admissible windows (`Bt = 0`) to the final core `W*` bounds the windows outside
`W*` per row, which is the hypothesis of `TabCert2.density_half_of_lsound_sparse`.
-/

open Finset

namespace StripRegular

/-- A rank function on the plain product of the window set `vl` with the skeleton `step` (the product
vertices `(a, b, k, kk)`: last two column letters, top and bottom state, on an invariant `Inv`
containing every vertex reached after two columns), never decreasing along an edge and rising on every
window outside `vk`, bounded by `R`. -/
structure RankOK (step : ℕ → ℕ → Option ℕ) (vl vk : ℕ → ℕ → List ℕ) (Inv : ℕ → ℕ → ℕ → ℕ → Prop)
    (r : ℕ → ℕ → ℕ → ℕ → ℕ) (R : ℕ) : Prop where
  init : ∀ d0 d1 k1 kk1 k2 kk2 : ℕ, d0 < 64 → d1 < 64 → step 0 (TabCert.topN d0) = some k1 →
    step 0 (TabCert.botN d0) = some kk1 → step k1 (TabCert.topN d1) = some k2 →
    step kk1 (TabCert.botN d1) = some kk2 → Inv d0 d1 k2 kk2
  next : ∀ a b d k kk k' kk' : ℕ, d < 64 → Inv a b k kk → (vl a b).contains d = true →
    step k (TabCert.topN d) = some k' → step kk (TabCert.botN d) = some kk' →
    Inv b d k' kk' ∧ r a b k kk + (if (vk a b).contains d = true then 0 else 1) ≤ r b d k' kk'
  bound : ∀ a b k kk, Inv a b k kk → r a b k kk ≤ R

section rank

variable {step : ℕ → ℕ → Option ℕ} {vl vk : ℕ → ℕ → List ℕ} {Inv : ℕ → ℕ → ℕ → ℕ → Prop}
  {r : ℕ → ℕ → ℕ → ℕ → ℕ} {R : ℕ}

theorem card_filter_Icc_succ (p : ℕ → Prop) [DecidablePred p] (m : ℕ) :
    ((Finset.Icc 1 (m + 1)).filter p).card ≤ ((Finset.Icc 1 m).filter p).card + (if p (m + 1) then 1 else 0) := by
  have e : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [e, Finset.filter_insert]
  split_ifs with h
  · exact Finset.card_insert_le _ _
  · simp

/-- **Rank along a segment.**  On a row segment of column letters `col 0, col 1, …` read from the start
state, with valid windows at `1 … w + 1` and both runs alive, at most `R` windows are outside `vk`. -/
theorem rank_path (hR : RankOK step vl vk Inv r R) (col : ℕ → ℕ) (w : ℕ) (hcol : ∀ m, col m < 64)
    (hv : ∀ j, 1 ≤ j → j ≤ w + 1 → (vl (col (j - 1)) (col j)).contains (col (j + 1)) = true)
    (hal : ∀ n, n ≤ w + 3 → (orun step (fun m => TabCert.topN (col m)) n).isSome ∧
      (orun step (fun m => TabCert.botN (col m)) n).isSome) :
    ((Finset.Icc 1 (w + 1)).filter fun j => (vk (col (j - 1)) (col j)).contains (col (j + 1)) = false).card ≤ R := by
  classical
  set nk : ℕ → Prop := fun j => (vk (col (j - 1)) (col j)).contains (col (j + 1)) = false with hnk
  have claim : ∀ m, m ≤ w + 1 → ∃ k kk, orun step (fun m => TabCert.topN (col m)) (m + 2) = some k ∧
      orun step (fun m => TabCert.botN (col m)) (m + 2) = some kk ∧ Inv (col m) (col (m + 1)) k kk ∧
      ((Finset.Icc 1 m).filter nk).card ≤ r (col m) (col (m + 1)) k kk := by
    intro m
    induction m with
    | zero =>
      intro _
      have h2 := hal 2 (by omega)
      have h1 := hal 1 (by omega)
      obtain ⟨k1, hk1⟩ := Option.isSome_iff_exists.mp h1.1
      obtain ⟨kk1, hkk1⟩ := Option.isSome_iff_exists.mp h1.2
      simp only [orun, Option.bind_some] at hk1 hkk1
      obtain ⟨k2, hk2⟩ := Option.isSome_iff_exists.mp h2.1
      obtain ⟨kk2, hkk2⟩ := Option.isSome_iff_exists.mp h2.2
      have hk2' := hk2
      have hkk2' := hkk2
      simp only [orun, Option.bind_some, hk1, hkk1] at hk2' hkk2'
      refine ⟨k2, kk2, hk2, hkk2, hR.init _ _ _ _ _ _ (hcol 0) (hcol 1) hk1 hkk1 hk2' hkk2', ?_⟩
      simp
    | succ m ih =>
      intro hm
      obtain ⟨k, kk, hk, hkk, hI, hc⟩ := ih (by omega)
      have hvm := hv (m + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hvm
      have h3 := hal (m + 3) (by omega)
      have ht : orun step (fun m => TabCert.topN (col m)) (m + 3) =
          step k (TabCert.topN (col (m + 2))) := by
        show (orun step (fun m => TabCert.topN (col m)) (m + 2)).bind _ = _
        rw [hk, Option.bind_some]
      have hb : orun step (fun m => TabCert.botN (col m)) (m + 3) =
          step kk (TabCert.botN (col (m + 2))) := by
        show (orun step (fun m => TabCert.botN (col m)) (m + 2)).bind _ = _
        rw [hkk, Option.bind_some]
      rw [ht] at h3
      rw [hb] at h3
      obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.mp h3.1
      obtain ⟨kk', hkk'⟩ := Option.isSome_iff_exists.mp h3.2
      obtain ⟨hI', hr'⟩ := hR.next _ _ _ _ _ _ _ (hcol (m + 1 + 1)) hI hvm hk' hkk'
      refine ⟨k', kk', by rw [show m + 1 + 2 = m + 3 by ring, ht, hk'],
        by rw [show m + 1 + 2 = m + 3 by ring, hb, hkk'], hI', ?_⟩
      have hcs := card_filter_Icc_succ nk m
      have e : nk (m + 1) ↔ ¬ (vk (col m) (col (m + 1))).contains (col (m + 2)) = true := by
        simp only [hnk, Nat.add_sub_cancel, Bool.not_eq_true]
      by_cases hn : nk (m + 1)
      · rw [if_pos hn] at hcs
        rw [if_neg (e.mp hn)] at hr'
        omega
      · rw [if_neg hn] at hcs
        have : (vk (col m) (col (m + 1))).contains (col (m + 2)) = true := by
          by_contra h; exact hn (e.mpr h)
        rw [if_pos this] at hr'
        omega
  obtain ⟨k, kk, _, _, hI, hc⟩ := claim (w + 1) le_rfl
  exact hc.trans (hR.bound _ _ _ _ hI)

end rank

/-- A window of `x` (centred at column `j`, row `i`) lies in the window set `vl`. -/
def WinIn (vl : ℕ → ℕ → List ℕ) (x : Config) (j i : ℤ) : Prop :=
  (vl (colCode x (j - 1) i) (colCode x j i)).contains (colCode x (j + 1) i) = true

instance (vl : ℕ → ℕ → List ℕ) (x : Config) (j i : ℤ) : Decidable (WinIn vl x j i) := by
  unfold WinIn; infer_instance

/-- **Rank along a segment of a configuration.**  If the windows centred at columns `a … e + 3`, rows
`i - d … i + d`, are valid, at most `R` windows of row `i` in columns `a … e` lie outside `vk`. -/
theorem rank_segment {step : ℕ → ℕ → Option ℕ} {vl vk : ℕ → ℕ → List ℕ} {Inv : ℕ → ℕ → ℕ → ℕ → Prop}
    {r : ℕ → ℕ → ℕ → ℕ → ℕ} {R d : ℕ} (hR : RankOK step vl vk Inv r R) (hS : LSound2 vl step d)
    (x : Config) (i a e : ℤ) (hae : a ≤ e) (hbox : WinOKOn vl x a (e + 3) (i - d) (i + d)) :
    ((Finset.Icc a e).filter fun j => ¬ WinIn vk x j i).card ≤ R := by
  classical
  obtain ⟨w, hw⟩ : ∃ w : ℕ, e = a + w := ⟨(e - a).toNat, by omega⟩
  subst hw
  set col : ℕ → ℕ := fun m => (colCode x (a - 1 + m) i : ℕ) with hcol
  have hv : ∀ j, 1 ≤ j → j ≤ w + 1 → (vl (col (j - 1)) (col j)).contains (col (j + 1)) = true := by
    intro j hj hj2
    have := hbox (a - 1 + (j : ℤ)) i (by omega) (by omega) (by omega) (by omega)
    have e1 : a - 1 + ((j - 1 : ℕ) : ℤ) = a - 1 + (j : ℤ) - 1 := by push_cast [Nat.cast_sub hj]; ring
    have e2 : a - 1 + ((j + 1 : ℕ) : ℤ) = a - 1 + (j : ℤ) + 1 := by push_cast; ring
    simp only [hcol, e1, e2]
    exact this
  have hal : ∀ n, n ≤ w + 3 → (orun step (fun m => TabCert.topN (col m)) n).isSome ∧
      (orun step (fun m => TabCert.botN (col m)) n).isSome := by
    intro n hn
    have et : (fun m => TabCert.topN (col m)) = fun m : ℕ => (pairCode x (a - 1 + (m : ℤ)) i : ℕ) := by
      funext m; simp only [hcol, SimCert.top_colCode]
    have eb : (fun m => TabCert.botN (col m)) = fun m : ℕ => (pairCode x (a - 1 + (m : ℤ)) (i + 1) : ℕ) := by
      funext m
      have := SimCert.bot_colCode x (a - 1 + (m : ℤ)) (i + 1)
      simp only [add_sub_cancel_right] at this
      simp only [hcol, this]
    rw [et, eb]
    exact ⟨hS x a i n (hbox.mono le_rfl (by omega) le_rfl (by omega)),
      hS x a (i + 1) n (hbox.mono le_rfl (by omega) (by omega) (by omega))⟩
  have hp := rank_path hR col w (fun m => SimCert.colCode_lt _ _ _) hv hal
  -- the columns a … a + w are the images of the indices 1 … w + 1
  have himg : (Finset.Icc a (a + w)).filter (fun j => ¬ WinIn vk x j i) ⊆
      ((Finset.Icc 1 (w + 1)).filter fun j => (vk (col (j - 1)) (col j)).contains (col (j + 1)) = false).image
        (fun j : ℕ => a - 1 + (j : ℤ)) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨(j - a + 1).toNat, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
    have e0 : a - 1 + (((j - a + 1).toNat - 1 : ℕ) : ℤ) = j - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; omega
    have e1 : a - 1 + (((j - a + 1).toNat : ℕ) : ℤ) = j := by omega
    have e2 : a - 1 + (((j - a + 1).toNat + 1 : ℕ) : ℤ) = j + 1 := by push_cast; omega
    simp only [hcol, e0, e1, e2]
    simpa [WinIn] using hj.2
  exact (Finset.card_le_card himg).trans (Finset.card_image_le.trans hp)

/-- **One core round.**  If every row has at most `Bt` windows outside `vl` and the skeleton is locally
sound, every row has at most `7 (2d + 1) Bt + ((2d + 1) Bt + 1) R` windows outside `vk`. -/
theorem row_count {step : ℕ → ℕ → Option ℕ} {vl vk : ℕ → ℕ → List ℕ} {Inv : ℕ → ℕ → ℕ → ℕ → Prop}
    {r : ℕ → ℕ → ℕ → ℕ → ℕ} {R d : ℕ} (hR : RankOK step vl vk Inv r R) (hS : LSound2 vl step d)
    (x : Config) (Bt : ℕ) (hx : ∀ (i : ℤ) (J : Finset ℤ), (∀ j ∈ J, ¬ WinIn vl x j i) → J.card ≤ Bt)
    (i : ℤ) (J : Finset ℤ) (hJ : ∀ j ∈ J, ¬ WinIn vk x j i) :
    J.card ≤ 7 * ((2 * d + 1) * Bt) + ((2 * d + 1) * Bt + 1) * R := by
  classical
  rcases J.eq_empty_or_nonempty with hJe | hJn
  · simp [hJe]
  set lo := J.min' hJn
  set hi := J.max' hJn
  have hlo : ∀ j ∈ J, lo ≤ j := fun j hj => J.min'_le j hj
  have hhi : ∀ j ∈ J, j ≤ hi := fun j hj => J.le_max' j hj
  set Rng := Finset.Icc (lo - 3) (hi + 3)
  set Bad := Rng.filter fun c => ∃ q ∈ Finset.Icc (i - d) (i + d), ¬ WinIn vl x c q
  -- bad columns: at most (2d + 1) Bt
  have hBad : Bad.card ≤ (2 * d + 1) * Bt := by
    have hsub : Bad ⊆ (Finset.Icc (i - d) (i + d)).biUnion fun q => Rng.filter fun c => ¬ WinIn vl x c q := by
      intro c hc
      simp only [Bad, Finset.mem_filter] at hc
      obtain ⟨hcR, q, hq, hqc⟩ := hc
      exact Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_filter.mpr ⟨hcR, hqc⟩⟩
    calc Bad.card ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ q ∈ Finset.Icc (i - d) (i + d), (Rng.filter fun c => ¬ WinIn vl x c q).card := Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ Finset.Icc (i - d) (i + d), Bt :=
          Finset.sum_le_sum fun q _ => hx q _ fun c hc => (Finset.mem_filter.mp hc).2
      _ = (2 * d + 1) * Bt := by
          rw [Finset.sum_const, smul_eq_mul, Int.card_Icc]
          have : (i + d + 1 - (i - d)).toNat = 2 * d + 1 := by omega
          rw [this]
  -- near and far elements
  set near : ℤ → Prop := fun j => ∃ c ∈ Bad, j - 3 ≤ c ∧ c ≤ j + 3
  have hsplit : J.card ≤ (J.filter near).card + (J.filter fun j => ¬ near j).card := by
    exact (Finset.card_filter_add_card_filter_not (s := J) near).ge
  have hnear : (J.filter near).card ≤ 7 * Bad.card := by
    have hsub : J.filter near ⊆ Bad.biUnion fun c => Finset.Icc (c - 3) (c + 3) := by
      intro j hj
      obtain ⟨_, c, hc, h1, h2⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ c ∈ Bad, (Finset.Icc (c - 3) (c + 3)).card := Finset.card_biUnion_le
      _ = ∑ _c ∈ Bad, 7 := Finset.sum_congr rfl fun c _ => by rw [Int.card_Icc]; omega
      _ = 7 * Bad.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  -- far elements, grouped by the number of bad columns below them
  set far := J.filter fun j => ¬ near j
  set seg : ℤ → ℕ := fun j => (Bad.filter fun c => c < j).card
  have hseg : ∀ j, seg j ∈ Finset.range (Bad.card + 1) := fun j =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.filter_subset _ _)))
  have hgroup : ∀ s, (far.filter fun j => seg j = s).card ≤ R := by
    intro s
    set F := far.filter fun j => seg j = s
    rcases F.eq_empty_or_nonempty with hFe | hFn
    · simp [hFe]
    set a := F.min' hFn
    set e := F.max' hFn
    have haF : a ∈ F := F.min'_mem hFn
    have heF : e ∈ F := F.max'_mem hFn
    have hae : a ≤ e := F.min'_le_max' hFn
    have haJ : a ∈ J := (Finset.mem_filter.mp (Finset.mem_filter.mp haF).1).1
    have heJ : e ∈ J := (Finset.mem_filter.mp (Finset.mem_filter.mp heF).1).1
    have hanear : ¬ near a := (Finset.mem_filter.mp (Finset.mem_filter.mp haF).1).2
    have henear : ¬ near e := (Finset.mem_filter.mp (Finset.mem_filter.mp heF).1).2
    have hsa : seg a = s := (Finset.mem_filter.mp haF).2
    have hse : seg e = s := (Finset.mem_filter.mp heF).2
    -- no bad column in a … e + 3
    have hnobad : ∀ c ∈ Bad, ¬ (a ≤ c ∧ c ≤ e + 3) := by
      rintro c hc ⟨h1, h2⟩
      by_cases hce : c < e
      · -- c lies between a and e: the segment counts differ
        have hsub : insert c (Bad.filter fun c' => c' < a) ⊆ Bad.filter fun c' => c' < e := by
          intro c' hc'
          rcases Finset.mem_insert.mp hc' with rfl | hc'
          · exact Finset.mem_filter.mpr ⟨hc, hce⟩
          · obtain ⟨h1', h2'⟩ := Finset.mem_filter.mp hc'
            exact Finset.mem_filter.mpr ⟨h1', by omega⟩
        have hnot : c ∉ Bad.filter fun c' => c' < a := by
          intro h; have := (Finset.mem_filter.mp h).2
          -- c < a contradicts a ≤ c, unless c is near a
          omega
        have := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnot] at this
        have : seg a + 1 ≤ seg e := this
        omega
      · exact henear ⟨c, hc, by omega, by omega⟩
    have hbox : WinOKOn vl x a (e + 3) (i - d) (i + d) := by
      intro c q h1 h2 h3 h4
      by_contra hq
      have hcR : c ∈ Rng := by
        have := hlo a haJ; have := hhi e heJ
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hcB : c ∈ Bad := Finset.mem_filter.mpr ⟨hcR, q, Finset.mem_Icc.mpr ⟨h3, h4⟩, by
        simpa [WinIn] using hq⟩
      exact hnobad c hcB ⟨h1, h2⟩
    have hsubF : F ⊆ (Finset.Icc a e).filter fun j => ¬ WinIn vk x j i := by
      intro j hj
      have hjJ : j ∈ J := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨F.min'_le j hj, F.le_max' j hj⟩, hJ j hjJ⟩
    exact (Finset.card_le_card hsubF).trans (rank_segment hR hS x i a e hae hbox)
  have hfar : far.card ≤ (Bad.card + 1) * R := by
    have hsub : far ⊆ (Finset.range (Bad.card + 1)).biUnion fun s => far.filter fun j => seg j = s := by
      intro j hj
      exact Finset.mem_biUnion.mpr ⟨seg j, hseg j, Finset.mem_filter.mpr ⟨hj, rfl⟩⟩
    calc far.card ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ s ∈ Finset.range (Bad.card + 1), (far.filter fun j => seg j = s).card := Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ Finset.range (Bad.card + 1), R := Finset.sum_le_sum fun s _ => hgroup s
      _ = (Bad.card + 1) * R := by rw [Finset.sum_const, smul_eq_mul, Finset.card_range]
  calc J.card ≤ _ := hsplit
    _ ≤ 7 * Bad.card + (Bad.card + 1) * R := Nat.add_le_add hnear hfar
    _ ≤ 7 * ((2 * d + 1) * Bt) + ((2 * d + 1) * Bt + 1) * R := by
        apply Nat.add_le_add
        · exact Nat.mul_le_mul_left _ hBad
        · exact Nat.mul_le_mul_right _ (by omega)

/-- **The core rounds.**  A chain of window sets `vls 0 ⊇ … ⊇ vls T` whose rounds carry rank functions on
locally sound skeletons bounds, in every configuration with all windows in `vls 0`, the windows outside
`vls T` per row. -/
theorem rows_count_chain (vls : ℕ → ℕ → ℕ → List ℕ) (steps : ℕ → ℕ → ℕ → Option ℕ)
    (Invs : ℕ → ℕ → ℕ → ℕ → ℕ → Prop) (rs : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (Rs ds : ℕ → ℕ) (T : ℕ)
    (hR : ∀ t < T, RankOK (steps t) (vls t) (vls (t + 1)) (Invs t) (rs t) (Rs t))
    (hS : ∀ t < T, LSound2 (vls t) (steps t) (ds t))
    (x : Config) (hx : ∀ j i, WinIn (vls 0) x j i) :
    ∃ B : ℕ, ∀ (i : ℤ) (J : Finset ℤ), (∀ j ∈ J, ¬ WinIn (vls T) x j i) → J.card ≤ B := by
  induction T with
  | zero =>
    refine ⟨0, fun i J hJ => ?_⟩
    rcases J.eq_empty_or_nonempty with h | ⟨j, hj⟩
    · simp [h]
    · exact absurd (hx j i) (hJ j hj)
  | succ T ih =>
    obtain ⟨B, hB⟩ := ih (fun t ht => hR t (by omega)) (fun t ht => hS t (by omega))
    exact ⟨_, fun i J hJ => row_count (hR T (by omega)) (hS T (by omega)) x B hB i J hJ⟩

open TabCert2 in
/-- **The period-2 density theorem from a core chain and a final certificate.**  If the windows of a
configuration all lie in `vls 0` (for an oscillator: the admissible windows), the core rounds
`vls 0 ⊇ … ⊇ vls T` carry rank functions on locally sound skeletons, and a numbered certificate with
`η = 0` and a locally sound skeleton certifies `vls T`, then the configuration has phase-averaged
density eventually at most `1/2 + ε` for every `ε > 0`. -/
theorem period2_density_half_of_core_chain (vls : ℕ → ℕ → ℕ → List ℕ) (steps : ℕ → ℕ → ℕ → Option ℕ)
    (Invs : ℕ → ℕ → ℕ → ℕ → ℕ → Prop) (rs : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (Rs ds : ℕ → ℕ) (T : ℕ)
    (hR : ∀ t < T, RankOK (steps t) (vls t) (vls (t + 1)) (Invs t) (rs t) (Rs t))
    (hS : ∀ t < T, LSound2 (vls t) (steps t) (ds t))
    (Tc : TabCert2) (hvl : Tc.vlist = vls T) (hD : 0 < Tc.D) (hE : Edges Tc.cert) {d : ℕ}
    (hSc : LSound2 Tc.vlist Tc.step d) (B : ℝ) (hφ : ∀ k g, |(Tc.phi k g : ℝ)| ≤ B)
    (hψ : ∀ k, |(Tc.psi k : ℝ)| ≤ B) (hC : 0 ≤ Tc.C) (hη : Tc.eta = 0)
    (x : Config) (hx : ∀ j i, WinIn (vls 0) x j i) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ, phaseAvgDensity x 2 v n ≤ 1 / 2 + ε := by
  obtain ⟨Bw, hBw⟩ := rows_count_chain vls steps Invs rs Rs ds T hR hS x hx
  refine Tc.density_half_of_lsound_sparse hD hE hSc B hφ hψ hC hη x Bw fun r J hJ => hBw r J fun j hj => ?_
  have := hJ j hj
  simp only [WinIn, ← hvl, this]
  decide

end StripRegular
