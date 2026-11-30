import GolDensity.HeightFunctionsPolygon

/-!
# Frozen directions

`paper/height_functions_period2`, `thm:frozen`.  Setting of `HeightFunctionsPolygon`: an orientation
`ω₀` periodic under a lattice `L` of finite index; `Realized p` says that the period map `p` (the
flux vector, relative to `ω₀`) is realized by a periodic fractional orientation with the in-degrees
of `ω₀` (a point of the flux polygon `P`).  The flux is *frozen along* `λ ∈ L` if `p λ = 0` for
every realized `p` (`p = 0` is realized by `ω₀`, so this says that the flux across curves of class
`λ` is constant on `P`); `P` is *not a point* if some realized `p` is nonzero on `L`.

**(a)** (`frozen_zero_walks`, `frozen_rigid_along`).  If the flux is frozen along `λ ≠ 0` and `P` is
not a point, there are closed dual walks `W₊` and `W₋` whose classes are positive multiples of `λ`
and of `-λ`, crossed by no arc of `ω₀` from left to right (`wBound = 0`); and every periodic
fractional orientation with the in-degrees of `ω₀` agrees with `ω₀` on every edge they cross: its
potential is constant along them.  (The paper takes `W₊`, `W₋` simple, of class exactly `±c`.)

**(b)** (`frozen_tight`).  Under the same hypotheses, `σ` has a nonempty proper tight set: an
`L`-invariant set `Q`, neither empty nor everything, that no arc of `ω₀` enters.  On the torus
`ℤ² / L`, where `ω₀` is saturated, such a set has slack `0` (`slack_identity`: slack = inward edges +
unused capacity).  The proof: an edge crossed by `W₊` is rigid; if its head could reach the orbit of
its tail by a directed path, reversing a small multiple of the periodic flow along that path would
give a realized fractional orientation that changes the rigid edge.  So the set of cells from which
the orbit of the tail can be reached is the required tight set.  (The paper also describes the
components of the tight set, annuli in direction `λ` or discs; that topological part is not
formalized.)

The proof of (a) reduces the walk condition of `polygon_walks` to walks of length at most the index
of `L` (`walkCondition_of_short`: a longer closed walk revisits a face class and splits into two
shorter closed walks), and then perturbs a nonzero realized `p₁`: if no zero-weight closed walk had a
class that is a positive multiple of `λ`, then `p₁ / 2 + ε q` with `q(λ) = 1` would be realized for
small `ε > 0`, against frozenness.
-/

namespace HalfBoundary

variable {L : AddSubgroup (ℤ × ℤ)} {oH0 oV0 : ℤ × ℤ → Bool}

/-! ## Short walks suffice -/

theorem wEnd_take_drop (f : ℤ × ℤ) (w : List Dir) (i : ℕ) :
    wEnd f w = wEnd (wEnd f (w.take i)) (w.drop i) := by
  rw [← wEnd_append, List.take_append_drop]

theorem wBound_take_drop (f : ℤ × ℤ) (w : List Dir) (i : ℕ) :
    wBound oH0 oV0 f w = wBound oH0 oV0 f (w.take i) + wBound oH0 oV0 (wEnd f (w.take i)) (w.drop i) := by
  rw [← wBound_append, List.take_append_drop]

/-- **Short closed walks suffice for the walk condition.** -/
theorem walkCondition_of_short [L.FiniteIndex] (hp : Periodic L oH0 oV0) (p : ℤ × ℤ →+ ℝ)
    (h : ∀ f (w : List Dir), w.length ≤ L.index → wEnd f w - f ∈ L →
      p (wEnd f w - f) ≤ wBound oH0 oV0 f w) :
    WalkCondition L oH0 oV0 p := by
  intro f w
  induction hn : w.length using Nat.strong_induction_on generalizing f w with
  | _ n ih =>
  intro hw
  by_cases hs : w.length ≤ L.index
  · exact h f w hs hw
  push Not at hs
  obtain ⟨i, j, hij, heq⟩ : ∃ i j : Fin (L.index + 1), i ≠ j ∧
      (QuotientAddGroup.mk (wEnd f (w.take i)) : (ℤ × ℤ) ⧸ L) =
        QuotientAddGroup.mk (wEnd f (w.take j)) := by
    let _ := Fintype.ofFinite ((ℤ × ℤ) ⧸ L)
    apply Fintype.exists_ne_map_eq_of_card_lt
      (fun k : Fin (L.index + 1) => (QuotientAddGroup.mk (wEnd f (w.take k)) : (ℤ × ℤ) ⧸ L))
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, ← AddSubgroup.index_eq_card]
    omega
  have key : ∀ i j : ℕ, i < j → j ≤ L.index →
      -wEnd f (w.take i) + wEnd f (w.take j) ∈ L → p (wEnd f w - f) ≤ wBound oH0 oV0 f w := by
    intro i j hij hj hmem
    set a := wEnd f (w.take i) with ha
    set b := wEnd f (w.take j) with hb
    have hν : b - a ∈ L := by rw [sub_eq_neg_add]; exact hmem
    set m := (w.drop i).take (j - i) with hm
    have htake : w.take j = w.take i ++ m := by
      rw [hm, ← List.take_add]; congr 1; omega
    have hbm : b = wEnd a m := by rw [hb, htake, wEnd_append]
    have hmlen : m.length = j - i := by
      rw [hm, List.length_take, List.length_drop]; omega
    -- the middle closed walk
    have hmid := ih m.length (by omega) a m rfl (by rw [← hbm]; exact hν)
    rw [← hbm] at hmid
    -- the remainder
    set r := w.take i ++ w.drop j with hr
    have hrlen : r.length = i + (w.length - j) := by
      rw [hr, List.length_append, List.length_take, List.length_drop]; omega
    have hend : wEnd f w = wEnd b (w.drop j) := wEnd_take_drop f w j
    have hab : a = b + (a - b) := by abel
    have hab' : a - b ∈ L := by rw [← neg_sub]; exact L.neg_mem hν
    have hrend : wEnd f r = wEnd f w - (b - a) := by
      rw [hr, wEnd_append, ← ha, hab, wEnd_add, hend]; abel
    have hrdisp : wEnd f r - f ∈ L := by
      rw [hrend, show wEnd f w - (b - a) - f = (wEnd f w - f) - (b - a) by abel]
      exact L.sub_mem hw hν
    have hrest := ih r.length (by omega) f r rfl hrdisp
    have hrb : wBound oH0 oV0 f r = wBound oH0 oV0 f (w.take i) + wBound oH0 oV0 b (w.drop j) := by
      rw [hr, wBound_append, ← ha, hab, wBound_add hp hab']
    have hwb : wBound oH0 oV0 f w =
        wBound oH0 oV0 f (w.take i) + wBound oH0 oV0 a m + wBound oH0 oV0 b (w.drop j) := by
      rw [wBound_take_drop f w j, ← hb, htake, wBound_append, ← ha]
    rw [hrend, show wEnd f w - (b - a) - f = (wEnd f w - f) - (b - a) by abel, map_sub] at hrest
    rw [hrb] at hrest
    rw [hwb]
    push_cast at hmid hrest ⊢
    linarith
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h1 | h1
  · exact key i j h1 (by omega) (QuotientAddGroup.eq.1 heq)
  · exact key j i h1 (by omega) (QuotientAddGroup.eq.1 heq.symm)

/-! ## Part (a): zero-weight walks -/

/-- The displacement of a walk is bounded by its length. -/
theorem wEnd_sub_bound (f : ℤ × ℤ) (w : List Dir) :
    |(wEnd f w - f).1| + |(wEnd f w - f).2| ≤ w.length := by
  induction w generalizing f with
  | nil => simp [wEnd]
  | cons d w ih =>
    have := ih (f + d.vec)
    simp only [wEnd, List.length_cons] at this ⊢
    have e1 : (wEnd (f + d.vec) w - f).1 = (wEnd (f + d.vec) w - (f + d.vec)).1 + d.vec.1 := by
      simp only [Prod.fst_sub, Prod.fst_add]; ring
    have e2 : (wEnd (f + d.vec) w - f).2 = (wEnd (f + d.vec) w - (f + d.vec)).2 + d.vec.2 := by
      simp only [Prod.snd_sub, Prod.snd_add]; ring
    rw [e1, e2]
    set x := (wEnd (f + d.vec) w - (f + d.vec)).1
    set y := (wEnd (f + d.vec) w - (f + d.vec)).2
    have := abs_add_le x 1; have := abs_add_le x (-1)
    have := abs_add_le y 1; have := abs_add_le y (-1)
    cases d <;> simp only [Dir.vec, add_zero] at * <;> push_cast <;> norm_num at * <;> linarith

/-- A period map on `ℤ²` is determined by its values on the unit vectors. -/
theorem addHom_apply (p : ℤ × ℤ →+ ℝ) (μ : ℤ × ℤ) :
    p μ = μ.1 * p (1, 0) + μ.2 * p (0, 1) := by
  have : μ = μ.1 • ((1 : ℤ), (0 : ℤ)) + μ.2 • ((0 : ℤ), (1 : ℤ)) := by
    ext <;> simp
  conv_lhs => rw [this]
  rw [map_add, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]

/-- The functional `q μ = ⟨μ, λ⟩ / ⟨λ, λ⟩`. -/
noncomputable def dotHom (lam : ℤ × ℤ) : ℤ × ℤ →+ ℝ :=
  AddMonoidHom.mk' (fun μ => ((μ.1 * lam.1 + μ.2 * lam.2 : ℤ) : ℝ) / ((lam.1 ^ 2 + lam.2 ^ 2 : ℤ) : ℝ))
    (by intro a b; simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring)

/-- **One zero-weight walk.**  Frozen along `λ ≠ 0` and `P` not a point: some closed dual walk of
class a positive multiple of `λ` crosses no arc of `ω₀` from left to right. -/
theorem frozen_zero_walk [L.FiniteIndex] (hp : Periodic L oH0 oV0) (lam : ℤ × ℤ) (hlam : lam ≠ 0)
    (hfroz : ∀ p, Realized L oH0 oV0 p → p lam = 0)
    (p1 : ℤ × ℤ →+ ℝ) (hp1 : Realized L oH0 oV0 p1) (hp1ne : ∃ l ∈ L, p1 l ≠ 0) :
    ∃ (f : ℤ × ℤ) (w : List Dir), wEnd f w - f ∈ L ∧ wBound oH0 oV0 f w = 0 ∧
      (wEnd f w - f).1 * lam.2 = (wEnd f w - f).2 * lam.1 ∧
      0 < (wEnd f w - f).1 * lam.1 + (wEnd f w - f).2 * lam.2 := by
  by_contra hno
  push Not at hno
  set N : ℤ := (L.index : ℤ) with hN
  have hs : (0 : ℤ) < lam.1 ^ 2 + lam.2 ^ 2 := by
    rcases lam with ⟨l1, l2⟩
    by_contra hc
    have h1 : l1 = 0 := by nlinarith [sq_nonneg l1, sq_nonneg l2]
    have h2 : l2 = 0 := by nlinarith [sq_nonneg l1, sq_nonneg l2]
    exact hlam (by simp [h1, h2])
  have hsR : (0 : ℝ) < ((lam.1 ^ 2 + lam.2 ^ 2 : ℤ) : ℝ) := by exact_mod_cast hs
  have hwalk1 := (polygon_walks L oH0 oV0 hp p1).1 hp1
  -- the box of short displacements
  set Bx : Finset (ℤ × ℤ) := (Finset.Icc (-N) N) ×ˢ (Finset.Icc (-N) N) with hBx
  have hshort : ∀ f (w : List Dir), w.length ≤ L.index → wEnd f w - f ∈ Bx := by
    intro f w hw
    have := wEnd_sub_bound f w
    simp only [hBx, Finset.mem_product, Finset.mem_Icc]
    have h1 := abs_nonneg (wEnd f w - f).1
    have h2 := abs_nonneg (wEnd f w - f).2
    have hl : (w.length : ℤ) ≤ N := by rw [hN]; exact_mod_cast hw
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [abs_le.1 (le_refl |(wEnd f w - f).1|),
      neg_abs_le (wEnd f w - f).1, le_abs_self (wEnd f w - f).1,
      neg_abs_le (wEnd f w - f).2, le_abs_self (wEnd f w - f).2]
  -- a margin for the strictly negative values of p1 on the box
  obtain ⟨δ, hδ, hδb⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ μ ∈ Bx, p1 μ < 0 → δ ≤ -p1 μ := by
    by_cases he : (Bx.filter fun μ => p1 μ < 0).Nonempty
    · obtain ⟨μ0, hμ0, hmin⟩ := Finset.exists_max_image _ (fun μ => p1 μ) he
      refine ⟨-p1 μ0, by linarith [(Finset.mem_filter.1 hμ0).2], fun μ hμ hneg => ?_⟩
      have := hmin μ (Finset.mem_filter.2 ⟨hμ, hneg⟩); linarith
    · refine ⟨1, one_pos, fun μ hμ hneg => absurd ⟨μ, Finset.mem_filter.2 ⟨hμ, hneg⟩⟩ he⟩
  -- a bound for q on the box
  set C : ℝ := (N : ℝ) * (|(lam.1 : ℝ)| + |(lam.2 : ℝ)|) / ((lam.1 ^ 2 + lam.2 ^ 2 : ℤ) : ℝ) + 1 with hC
  have hCpos : 0 < C := by
    have : 0 ≤ (N : ℝ) * (|(lam.1 : ℝ)| + |(lam.2 : ℝ)|) / ((lam.1 ^ 2 + lam.2 ^ 2 : ℤ) : ℝ) := by
      apply div_nonneg _ hsR.le
      apply mul_nonneg (by rw [hN]; positivity) (by positivity)
    linarith
  have hqb : ∀ μ ∈ Bx, dotHom lam μ ≤ C := by
    intro μ hμ
    simp only [hBx, Finset.mem_product, Finset.mem_Icc] at hμ
    simp only [dotHom, AddMonoidHom.mk'_apply]
    rw [div_le_iff₀ hsR, hC, add_mul, div_mul_cancel₀ _ hsR.ne']
    push_cast
    have a1 : (μ.1 : ℝ) * lam.1 ≤ N * |(lam.1 : ℝ)| := by
      have : |(μ.1 : ℝ)| ≤ N := by rw [abs_le]; exact ⟨by exact_mod_cast hμ.1.1, by exact_mod_cast hμ.1.2⟩
      calc (μ.1 : ℝ) * lam.1 ≤ |(μ.1 : ℝ) * lam.1| := le_abs_self _
        _ = |(μ.1 : ℝ)| * |(lam.1 : ℝ)| := abs_mul _ _
        _ ≤ N * |(lam.1 : ℝ)| := mul_le_mul_of_nonneg_right this (abs_nonneg _)
    have a2 : (μ.2 : ℝ) * lam.2 ≤ N * |(lam.2 : ℝ)| := by
      have : |(μ.2 : ℝ)| ≤ N := by rw [abs_le]; exact ⟨by exact_mod_cast hμ.2.1, by exact_mod_cast hμ.2.2⟩
      calc (μ.2 : ℝ) * lam.2 ≤ |(μ.2 : ℝ) * lam.2| := le_abs_self _
        _ = |(μ.2 : ℝ)| * |(lam.2 : ℝ)| := abs_mul _ _
        _ ≤ N * |(lam.2 : ℝ)| := mul_le_mul_of_nonneg_right this (abs_nonneg _)
    nlinarith
  -- p1 vanishes on λ, and its kernel is the line of λ
  have hp1lam := hfroz p1 hp1
  have hker : ∀ μ : ℤ × ℤ, p1 μ = 0 → μ.1 * lam.2 = μ.2 * lam.1 := by
    intro μ hμ
    obtain ⟨l, -, hl⟩ := hp1ne
    rw [addHom_apply] at hμ hp1lam hl
    set a := p1 (1, 0); set b := p1 (0, 1)
    have hab : a ≠ 0 ∨ b ≠ 0 := by
      by_contra hc; push Not at hc; apply hl; rw [hc.1, hc.2]; ring
    have det_a : ((μ.1 * lam.2 - μ.2 * lam.1 : ℤ) : ℝ) * a = 0 := by
      push_cast; linear_combination (lam.2 : ℝ) * hμ - (μ.2 : ℝ) * hp1lam
    have det_b : ((μ.1 * lam.2 - μ.2 * lam.1 : ℤ) : ℝ) * b = 0 := by
      push_cast; linear_combination (μ.1 : ℝ) * hp1lam - (lam.1 : ℝ) * hμ
    have : ((μ.1 * lam.2 - μ.2 * lam.1 : ℤ) : ℝ) = 0 := by
      rcases hab with h | h
      · exact (mul_eq_zero.1 det_a).resolve_right h
      · exact (mul_eq_zero.1 det_b).resolve_right h
    have : μ.1 * lam.2 - μ.2 * lam.1 = 0 := by exact_mod_cast this
    linarith
  -- the perturbation
  set ε : ℝ := min (1 / (2 * C)) (δ / (2 * C)) with hε
  have hεpos : 0 < ε := lt_min (by positivity) (by positivity)
  have hεC1 : ε * C ≤ 1 / 2 := by
    have := min_le_left (1 / (2 * C)) (δ / (2 * C))
    calc ε * C ≤ 1 / (2 * C) * C := mul_le_mul_of_nonneg_right this hCpos.le
      _ = 1 / 2 := by field_simp
  have hεC2 : ε * C ≤ δ / 2 := by
    have := min_le_right (1 / (2 * C)) (δ / (2 * C))
    calc ε * C ≤ δ / (2 * C) * C := mul_le_mul_of_nonneg_right this hCpos.le
      _ = δ / 2 := by field_simp
  set p : ℤ × ℤ →+ ℝ := (1 / 2 : ℝ) • p1 + ε • dotHom lam with hpdef
  have hpapp : ∀ μ, p μ = p1 μ / 2 + ε * dotHom lam μ := by
    intro μ; simp only [hpdef, AddMonoidHom.add_apply, AddMonoidHom.smul_apply, smul_eq_mul]; ring
  have hreal : Realized L oH0 oV0 p := by
    apply (polygon_walks L oH0 oV0 hp p).2
    apply walkCondition_of_short hp p
    intro f w hw hmem
    set μ := wEnd f w - f
    have hμB := hshort f w hw
    have h1 := hwalk1 f w hmem
    have hBnn := wBound_nonneg oH0 oV0 f w
    have hq := hqb μ hμB
    have hεq : ε * dotHom lam μ ≤ ε * C := mul_le_mul_of_nonneg_left hq hεpos.le
    rw [hpapp]
    rcases (show wBound oH0 oV0 f w = 0 ∨ 1 ≤ wBound oH0 oV0 f w by omega) with h0 | h0
    · rw [h0] at h1 ⊢
      push_cast at h1 ⊢
      rcases lt_or_eq_of_le h1 with hneg | hzero
      · have := hδb μ hμB hneg
        linarith
      · have hpar := hker μ hzero
        have hdot : μ.1 * lam.1 + μ.2 * lam.2 ≤ 0 := by
          by_contra hc; push Not at hc; exact absurd hc (not_lt.2 (hno f w hmem h0 hpar))
        have : dotHom lam μ ≤ 0 := by
          simp only [dotHom, AddMonoidHom.mk'_apply]
          apply div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hdot) hsR.le
        rw [hzero]
        nlinarith
    · have h0R : (1 : ℝ) ≤ wBound oH0 oV0 f w := by exact_mod_cast h0
      linarith
  have := hfroz p hreal
  rw [hpapp, hp1lam] at this
  have hq1 : dotHom lam lam = 1 := by
    simp only [dotHom, AddMonoidHom.mk'_apply]
    rw [div_eq_one_iff_eq hsR.ne']; push_cast; ring
  rw [hq1] at this
  linarith

/-- **Part (a): zero-weight walks in both directions.** -/
theorem frozen_zero_walks [L.FiniteIndex] (hp : Periodic L oH0 oV0) (lam : ℤ × ℤ) (hlam : lam ≠ 0)
    (hfroz : ∀ p, Realized L oH0 oV0 p → p lam = 0)
    (hseg : ∃ p1, Realized L oH0 oV0 p1 ∧ ∃ l ∈ L, p1 l ≠ 0) :
    (∃ (f : ℤ × ℤ) (w : List Dir), wEnd f w - f ∈ L ∧ wBound oH0 oV0 f w = 0 ∧
      (wEnd f w - f).1 * lam.2 = (wEnd f w - f).2 * lam.1 ∧
      0 < (wEnd f w - f).1 * lam.1 + (wEnd f w - f).2 * lam.2) ∧
    (∃ (f : ℤ × ℤ) (w : List Dir), wEnd f w - f ∈ L ∧ wBound oH0 oV0 f w = 0 ∧
      (wEnd f w - f).1 * lam.2 = (wEnd f w - f).2 * lam.1 ∧
      (wEnd f w - f).1 * lam.1 + (wEnd f w - f).2 * lam.2 < 0) := by
  obtain ⟨p1, hp1, hne⟩ := hseg
  refine ⟨frozen_zero_walk hp lam hlam hfroz p1 hp1 hne, ?_⟩
  obtain ⟨f, w, h1, h2, h3, h4⟩ := frozen_zero_walk hp (-lam) (neg_ne_zero.2 hlam)
    (fun p hp' => by rw [map_neg, hfroz p hp', neg_zero]) p1 hp1 hne
  refine ⟨f, w, h1, h2, ?_, ?_⟩
  · simp only [Prod.fst_neg, Prod.snd_neg] at h3; linarith
  · simp only [Prod.fst_neg, Prod.snd_neg] at h4; linarith

/-- **Part (a), rigidity.**  Along a zero-weight closed walk whose class is parallel to a frozen
direction, the potential of every realized fractional orientation is constant: every such
orientation crosses the walk exactly as `ω₀` does. -/
theorem frozen_rigid_along (lam : ℤ × ℤ) (hlam : lam ≠ 0)
    (hfroz : ∀ p, Realized L oH0 oV0 p → p lam = 0) (f : ℤ × ℤ) (w : List Dir)
    (hw : wEnd f w - f ∈ L) (h0 : wBound oH0 oV0 f w = 0)
    (hpar : (wEnd f w - f).1 * lam.2 = (wEnd f w - f).2 * lam.1)
    (p : ℤ × ℤ →+ ℝ) (G : ℤ × ℤ → ℝ) (hG : Feasible oH0 oV0 G)
    (hper : ∀ l ∈ L, ∀ f, G (f + l) = G f + p l) :
    ∀ k, G (wEnd f (w.take k)) = G f := by
  have hreal : Realized L oH0 oV0 p := ⟨G, hG, hper⟩
  have hplam := hfroz p hreal
  set μ := wEnd f w - f with hμ
  have hs : (0 : ℤ) < lam.1 ^ 2 + lam.2 ^ 2 := by
    rcases lam with ⟨l1, l2⟩
    by_contra hc
    have h1 : l1 = 0 := by nlinarith [sq_nonneg l1, sq_nonneg l2]
    have h2 : l2 = 0 := by nlinarith [sq_nonneg l1, sq_nonneg l2]
    exact hlam (by simp [h1, h2])
  have hvec : (lam.1 ^ 2 + lam.2 ^ 2) • μ = (μ.1 * lam.1 + μ.2 * lam.2) • lam := by
    ext
    · simp only [Prod.smul_fst, smul_eq_mul]; linear_combination lam.2 * hpar
    · simp only [Prod.smul_snd, smul_eq_mul]; linear_combination -lam.1 * hpar
  have hpμ : p μ = 0 := by
    have := congrArg p hvec
    rw [map_zsmul, map_zsmul, hplam, smul_zero] at this
    have hsR : ((lam.1 ^ 2 + lam.2 ^ 2 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
    rw [zsmul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left hsR
  have hend : G (wEnd f w) = G f := by
    have := hper μ hw f
    rw [hμ, show f + (wEnd f w - f) = wEnd f w by abel, ← hμ, hpμ, add_zero] at this
    exact this
  intro k
  have a1 := feasible_walk hG f (w.take k)
  have a2 := feasible_walk hG (wEnd f (w.take k)) (w.drop k)
  rw [← wEnd_take_drop] at a2
  have hsplit := wBound_take_drop (oH0 := oH0) (oV0 := oV0) f w k
  have n1 := wBound_nonneg oH0 oV0 f (w.take k)
  have n2 := wBound_nonneg oH0 oV0 (wEnd f (w.take k)) (w.drop k)
  have z1 : wBound oH0 oV0 f (w.take k) = 0 := by omega
  have z2 : wBound oH0 oV0 (wEnd f (w.take k)) (w.drop k) = 0 := by omega
  rw [z1] at a1; rw [z2] at a2
  push_cast at a1 a2
  linarith

/-! ## Part (b): a tight set -/

/-- An arc of `ω₀` leaving the cell `x` in direction `d`. -/
def stepArc (oH0 oV0 : ℤ × ℤ → Bool) (x : ℤ × ℤ) : Dir → Prop
  | .px => oV0 x = true
  | .nx => oV0 (x - (1, 0)) = false
  | .py => oH0 x = true
  | .ny => oH0 (x - (0, 1)) = false

/-- `a → b` is an arc of `ω₀`. -/
def Arc (oH0 oV0 : ℤ × ℤ → Bool) (a b : ℤ × ℤ) : Prop :=
  ∃ d, b = a + d.vec ∧ stepArc oH0 oV0 a d

/-- A directed walk of `ω₀` (on cells). -/
def DWalk (oH0 oV0 : ℤ × ℤ → Bool) : ℤ × ℤ → List Dir → Prop
  | _, [] => True
  | x, d :: w => stepArc oH0 oV0 x d ∧ DWalk oH0 oV0 (x + d.vec) w

theorem reach_walk {a b : ℤ × ℤ} (h : Relation.ReflTransGen (Arc oH0 oV0) a b) :
    ∃ w, DWalk oH0 oV0 a w ∧ wEnd a w = b := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], trivial, rfl⟩
  | head hab _ ih =>
    obtain ⟨d, rfl, hd⟩ := hab
    obtain ⟨w, hw, he⟩ := ih
    exact ⟨d :: w, ⟨hd, hw⟩, he⟩

theorem stepArc_add (hp : Periodic L oH0 oV0) {m : ℤ × ℤ} (hm : m ∈ L) (x : ℤ × ℤ) (d : Dir) :
    stepArc oH0 oV0 (x + m) d ↔ stepArc oH0 oV0 x d := by
  cases d <;> simp only [stepArc]
  · rw [(hp m hm x).2]
  · rw [show x + m - (1, 0) = x - (1, 0) + m by abel, (hp m hm _).2]
  · rw [(hp m hm x).1]
  · rw [show x + m - (0, 1) = x - (0, 1) + m by abel, (hp m hm _).1]

theorem arc_add (hp : Periodic L oH0 oV0) {m : ℤ × ℤ} (hm : m ∈ L) {a b : ℤ × ℤ}
    (h : Arc oH0 oV0 a b) : Arc oH0 oV0 (a + m) (b + m) := by
  obtain ⟨d, rfl, hd⟩ := h
  exact ⟨d, by abel, (stepArc_add hp hm a d).2 hd⟩

open Classical in
/-- `1` if `P`, else `0`. -/
noncomputable def ind (P : Prop) : ℤ := if P then 1 else 0

theorem ind_congr {P Q : Prop} (h : P ↔ Q) : ind P = ind Q := by
  rw [h]

theorem ind_nonneg (P : Prop) : 0 ≤ ind P := by unfold ind; split_ifs <;> norm_num

theorem ind_le_one (P : Prop) : ind P ≤ 1 := by unfold ind; split_ifs <;> norm_num

variable (L) in
/-- One step's contribution to the multiplicity of the edge `oH c` (positive: from `c` to
`c + (0, 1)`), counted modulo `L`. -/
noncomputable def tH (c x : ℤ × ℤ) : Dir → ℤ
  | .py => ind (x - c ∈ L)
  | .ny => -ind (x - (0, 1) - c ∈ L)
  | _ => 0

variable (L) in
/-- One step's contribution to the multiplicity of the edge `oV c`. -/
noncomputable def tV (c x : ℤ × ℤ) : Dir → ℤ
  | .px => ind (x - c ∈ L)
  | .nx => -ind (x - (1, 0) - c ∈ L)
  | _ => 0

variable (L) in
/-- The multiplicity (modulo `L`, signed by direction) of the edge `oH c` in a walk. -/
noncomputable def mH (c : ℤ × ℤ) : ℤ × ℤ → List Dir → ℤ
  | _, [] => 0
  | x, d :: w => tH L c x d + mH c (x + d.vec) w

variable (L) in
/-- The multiplicity of the edge `oV c` in a walk. -/
noncomputable def mV (c : ℤ × ℤ) : ℤ × ℤ → List Dir → ℤ
  | _, [] => 0
  | x, d :: w => tV L c x d + mV c (x + d.vec) w

/-- **A walk is a flow from its start to its end**, modulo `L`. -/
theorem net_eq (z x : ℤ × ℤ) (w : List Dir) :
    mH L z x w + mV L z x w - mH L (z - (0, 1)) x w - mV L (z - (1, 0)) x w =
      ind (x - z ∈ L) - ind (wEnd x w - z ∈ L) := by
  induction w generalizing x with
  | nil => simp [mH, mV, wEnd]
  | cons d w ih =>
    simp only [mH, mV, wEnd]
    have := ih (x + d.vec)
    cases d <;> simp only [tH, tV, Dir.vec] at this ⊢
    · have e : ind (x - (z - (1, 0)) ∈ L) = ind (x + (1, 0) - z ∈ L) :=
        ind_congr (by rw [show x - (z - (1, 0)) = x + (1, 0) - z by abel])
      rw [e]; linarith
    · have e1 : ind (x - (1, 0) - (z - (1, 0)) ∈ L) = ind (x - z ∈ L) :=
        ind_congr (by rw [show x - (1, 0) - (z - (1, 0)) = x - z by abel])
      have e2 : ind (x - (1, 0) - z ∈ L) = ind (x + (-1, 0) - z ∈ L) :=
        ind_congr (by rw [show x - (1, 0) - z = x + (-1, 0) - z by ext <;> simp; ring])
      rw [e1, e2]; linarith
    · have e : ind (x - (z - (0, 1)) ∈ L) = ind (x + (0, 1) - z ∈ L) :=
        ind_congr (by rw [show x - (z - (0, 1)) = x + (0, 1) - z by abel])
      rw [e]; linarith
    · have e1 : ind (x - (0, 1) - (z - (0, 1)) ∈ L) = ind (x - z ∈ L) :=
        ind_congr (by rw [show x - (0, 1) - (z - (0, 1)) = x - z by abel])
      have e2 : ind (x - (0, 1) - z ∈ L) = ind (x + (0, -1) - z ∈ L) :=
        ind_congr (by rw [show x - (0, 1) - z = x + (0, -1) - z by ext <;> simp; ring])
      rw [e1, e2]; linarith

theorem mem_shift (hp : Periodic L oH0 oV0) {x c : ℤ × ℤ} (h : x - c ∈ L) :
    oH0 x = oH0 c ∧ oV0 x = oV0 c := by
  have := hp (x - c) h c
  rwa [show c + (x - c) = x by abel] at this

theorem mH_nonneg (hp : Periodic L oH0 oV0) {c : ℤ × ℤ} (hc : oH0 c = true) :
    ∀ x w, DWalk oH0 oV0 x w → 0 ≤ mH L c x w := by
  intro x w
  induction w generalizing x with
  | nil => intro; simp [mH]
  | cons d w ih =>
    rintro ⟨hd, hw⟩
    simp only [mH]
    have := ih _ hw
    cases d <;> simp only [tH]
    · linarith
    · linarith
    · linarith [ind_nonneg (x - c ∈ L)]
    · have : ind (x - (0, 1) - c ∈ L) = 0 := by
        unfold ind; split_ifs with h
        · simp only [stepArc] at hd; rw [(mem_shift hp h).1, hc] at hd; exact absurd hd (by simp)
        · rfl
      linarith

theorem mH_nonpos (hp : Periodic L oH0 oV0) {c : ℤ × ℤ} (hc : oH0 c = false) :
    ∀ x w, DWalk oH0 oV0 x w → mH L c x w ≤ 0 := by
  intro x w
  induction w generalizing x with
  | nil => intro; simp [mH]
  | cons d w ih =>
    rintro ⟨hd, hw⟩
    simp only [mH]
    have := ih _ hw
    cases d <;> simp only [tH]
    · linarith
    · linarith
    · have : ind (x - c ∈ L) = 0 := by
        unfold ind; split_ifs with h
        · simp only [stepArc] at hd; rw [(mem_shift hp h).1, hc] at hd; exact absurd hd (by simp)
        · rfl
      linarith
    · linarith [ind_nonneg (x - (0, 1) - c ∈ L)]

theorem mV_nonneg (hp : Periodic L oH0 oV0) {c : ℤ × ℤ} (hc : oV0 c = true) :
    ∀ x w, DWalk oH0 oV0 x w → 0 ≤ mV L c x w := by
  intro x w
  induction w generalizing x with
  | nil => intro; simp [mV]
  | cons d w ih =>
    rintro ⟨hd, hw⟩
    simp only [mV]
    have := ih _ hw
    cases d <;> simp only [tV]
    · linarith [ind_nonneg (x - c ∈ L)]
    · have : ind (x - (1, 0) - c ∈ L) = 0 := by
        unfold ind; split_ifs with h
        · simp only [stepArc] at hd; rw [(mem_shift hp h).2, hc] at hd; exact absurd hd (by simp)
        · rfl
      linarith
    · linarith
    · linarith

theorem mV_nonpos (hp : Periodic L oH0 oV0) {c : ℤ × ℤ} (hc : oV0 c = false) :
    ∀ x w, DWalk oH0 oV0 x w → mV L c x w ≤ 0 := by
  intro x w
  induction w generalizing x with
  | nil => intro; simp [mV]
  | cons d w ih =>
    rintro ⟨hd, hw⟩
    simp only [mV]
    have := ih _ hw
    cases d <;> simp only [tV]
    · have : ind (x - c ∈ L) = 0 := by
        unfold ind; split_ifs with h
        · simp only [stepArc] at hd; rw [(mem_shift hp h).2, hc] at hd; exact absurd hd (by simp)
        · rfl
      linarith
    · linarith [ind_nonneg (x - (1, 0) - c ∈ L)]
    · linarith
    · linarith

theorem mH_abs (c x : ℤ × ℤ) (w : List Dir) : |mH L c x w| ≤ w.length := by
  induction w generalizing x with
  | nil => simp [mH]
  | cons d w ih =>
    simp only [mH, List.length_cons]
    have := ih (x + d.vec)
    have : |tH L c x d| ≤ 1 := by
      cases d <;> simp only [tH, abs_zero, zero_le_one, abs_neg] <;>
        rw [abs_of_nonneg (ind_nonneg _)] <;> exact ind_le_one _
    push_cast
    linarith [abs_add_le (tH L c x d) (mH L c (x + d.vec) w)]

theorem mV_abs (c x : ℤ × ℤ) (w : List Dir) : |mV L c x w| ≤ w.length := by
  induction w generalizing x with
  | nil => simp [mV]
  | cons d w ih =>
    simp only [mV, List.length_cons]
    have := ih (x + d.vec)
    have : |tV L c x d| ≤ 1 := by
      cases d <;> simp only [tV, abs_zero, zero_le_one, abs_neg] <;>
        rw [abs_of_nonneg (ind_nonneg _)] <;> exact ind_le_one _
    push_cast
    linarith [abs_add_le (tV L c x d) (mV L c (x + d.vec) w)]

theorem mH_add {m : ℤ × ℤ} (hm : m ∈ L) (c x : ℤ × ℤ) (w : List Dir) :
    mH L (c + m) x w = mH L c x w := by
  induction w generalizing x with
  | nil => rfl
  | cons d w ih =>
    simp only [mH]; rw [ih]
    congr 1
    cases d <;> simp only [tH]
    · apply ind_congr
      rw [show x - (c + m) = x - c - m by abel]; exact ⟨fun h => by simpa using L.add_mem h hm,
        fun h => L.sub_mem h hm⟩
    · congr 1; apply ind_congr
      rw [show x - (0, 1) - (c + m) = x - (0, 1) - c - m by abel]
      exact ⟨fun h => by simpa using L.add_mem h hm, fun h => L.sub_mem h hm⟩

theorem mV_add {m : ℤ × ℤ} (hm : m ∈ L) (c x : ℤ × ℤ) (w : List Dir) :
    mV L (c + m) x w = mV L c x w := by
  induction w generalizing x with
  | nil => rfl
  | cons d w ih =>
    simp only [mV]; rw [ih]
    congr 1
    cases d <;> simp only [tV]
    · apply ind_congr
      rw [show x - (c + m) = x - c - m by abel]; exact ⟨fun h => by simpa using L.add_mem h hm,
        fun h => L.sub_mem h hm⟩
    · congr 1; apply ind_congr
      rw [show x - (1, 0) - (c + m) = x - (1, 0) - c - m by abel]
      exact ⟨fun h => by simpa using L.add_mem h hm, fun h => L.sub_mem h hm⟩

/-- A periodic fractional orientation with the in-degrees of `ω₀` realizes some period map, with a
feasible potential. -/
theorem realized_of_periodic [L.FiniteIndex] (hp : Periodic L oH0 oV0) (θH θV : ℤ × ℤ → ℝ)
    (hH : ∀ v, 0 ≤ θH v ∧ θH v ≤ 1) (hV : ∀ v, 0 ≤ θV v ∧ θV v ≤ 1)
    (hsat : ∀ v, fracIndeg θH θV v = (indeg oH0 oV0 v : ℝ))
    (hθp : ∀ l ∈ L, ∀ v, θH (v + l) = θH v ∧ θV (v + l) = θV v) :
    ∃ (p : ℤ × ℤ →+ ℝ) (G : ℤ × ℤ → ℝ), IsPotential oH0 oV0 θH θV G ∧ Feasible oH0 oV0 G ∧
      ∀ l ∈ L, ∀ f, G (f + l) = G f + p l := by
  obtain ⟨G, hG⟩ := exists_potential oH0 oV0 θH θV hsat
  -- the increments along `L` do not depend on the face
  have hinc : ∀ l ∈ L, ∀ f, G (f + l) = G f + (G l - G 0) := by
    intro l hl f
    have hG' : IsPotential oH0 oV0 θH θV (fun f => G (f + l)) := by
      constructor
      · intro v
        have := hG.1 (v + l)
        rw [show v + l - (1, 0) = v - (1, 0) + l by abel, (hθp l hl v).1, (hp l hl v).1] at this
        exact this
      · intro v
        have := hG.2 (v + l)
        rw [show v + l - (0, 1) = v - (0, 1) + l by abel, (hθp l hl v).2, (hp l hl v).2] at this
        exact this
    have := potential_unique hG' hG f
    simp only [show ((0 : ℤ), (0 : ℤ)) + l = l by simp] at this
    have h00 : ((0 : ℤ), (0 : ℤ)) = (0 : ℤ × ℤ) := rfl
    rw [h00] at this
    linarith
  set n := L.index with hn
  have hn0 : n ≠ 0 := AddSubgroup.FiniteIndex.index_ne_zero
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  have hmul : ∀ l ∈ L, ∀ k : ℕ, G (k • l) - G 0 = k * (G l - G 0) := by
    intro l hl k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [succ_nsmul, hinc l hl]; push_cast; linarith
  let p : ℤ × ℤ →+ ℝ :=
    { toFun := fun v => (G (n • v) - G 0) / n
      map_zero' := by simp
      map_add' := by
        intro a b
        rw [nsmul_add, hinc _ (L.nsmul_index_mem b)]
        field_simp
        ring }
  refine ⟨p, G, hG, (feasible_iff oH0 oV0 G).2 ⟨θH, θV, hH, hV, hG⟩, fun l hl f => ?_⟩
  rw [hinc l hl f]
  show G f + (G l - G 0) = G f + (G (n • l) - G 0) / n
  rw [hmul l hl n]
  field_simp

/-- **A rigid edge.**  Frozen along `λ` with `P` not a point: there is an edge whose multiplicity
in every closed directed walk of `ω₀` (closed modulo `L`) is zero. -/
theorem frozen_rigid_edge [L.FiniteIndex] (hp : Periodic L oH0 oV0) (lam : ℤ × ℤ) (hlam : lam ≠ 0)
    (hfroz : ∀ p, Realized L oH0 oV0 p → p lam = 0)
    (hseg : ∃ p1, Realized L oH0 oV0 p1 ∧ ∃ l ∈ L, p1 l ≠ 0) :
    ∃ (isH : Bool) (c : ℤ × ℤ), ∀ x w, DWalk oH0 oV0 x w → wEnd x w - x ∈ L →
      (if isH then mH L c x w else mV L c x w) = 0 := by
  obtain ⟨⟨f0, w0, hw0, hb0, hpar0, hpos0⟩, -⟩ := frozen_zero_walks hp lam hlam hfroz hseg
  obtain ⟨d0, w0', rfl⟩ : ∃ d0 w0', w0 = d0 :: w0' := by
    cases w0 with
    | nil => simp [wEnd] at hpos0
    | cons d0 w0' => exact ⟨d0, w0', rfl⟩
  -- the fractional orientation of a closed directed walk
  have key : ∀ x w, DWalk oH0 oV0 x w → wEnd x w - x ∈ L →
      ∃ ε : ℝ, 0 < ε ∧ ∃ G : ℤ × ℤ → ℝ,
        IsPotential oH0 oV0 (fun c => br (oH0 c) - ε * mH L c x w)
          (fun c => br (oV0 c) - ε * mV L c x w) G ∧ G (f0 + d0.vec) = G f0 := by
    intro x w hw hcl
    set ε : ℝ := 1 / ((w.length : ℝ) + 1) with hε
    have hεpos : 0 < ε := by positivity
    have hεl : ε * w.length ≤ 1 := by
      rw [hε, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; linarith
    have bnd : ∀ (b : Bool) (m : ℤ), (b = true → 0 ≤ m) → (b = false → m ≤ 0) → |m| ≤ w.length →
        0 ≤ br b - ε * m ∧ br b - ε * m ≤ 1 := by
      intro b m h1 h2 h3
      have hm : (|m| : ℝ) ≤ w.length := by exact_mod_cast h3
      cases b
      · have := h2 rfl
        have hm' : (-m : ℝ) ≤ w.length := by
          have : (|m| : ℝ) = -m := by rw [abs_of_nonpos (by exact_mod_cast this)]
          linarith
        have hmR : (m : ℝ) ≤ 0 := by exact_mod_cast this
        have := mul_nonneg hεpos.le (neg_nonneg.2 hmR)
        simp only [br, Bool.false_eq_true, ite_false]; constructor <;> nlinarith
      · have := h1 rfl
        have hm' : (m : ℝ) ≤ w.length := by
          have : (|m| : ℝ) = m := by rw [abs_of_nonneg (by exact_mod_cast this)]
          linarith
        have : (0 : ℝ) ≤ m := by exact_mod_cast this
        simp only [br, ite_true]; constructor <;> nlinarith
    have hH : ∀ c, 0 ≤ br (oH0 c) - ε * mH L c x w ∧ br (oH0 c) - ε * mH L c x w ≤ 1 := fun c =>
      bnd _ _ (fun h => mH_nonneg hp h x w hw) (fun h => mH_nonpos hp h x w hw) (mH_abs c x w)
    have hV : ∀ c, 0 ≤ br (oV0 c) - ε * mV L c x w ∧ br (oV0 c) - ε * mV L c x w ≤ 1 := fun c =>
      bnd _ _ (fun h => mV_nonneg hp h x w hw) (fun h => mV_nonpos hp h x w hw) (mV_abs c x w)
    have hsat : ∀ z, fracIndeg (fun c => br (oH0 c) - ε * mH L c x w)
        (fun c => br (oV0 c) - ε * mV L c x w) z = (indeg oH0 oV0 z : ℝ) := by
      intro z
      have hn := net_eq (L := L) z x w
      have hi : ind (wEnd x w - z ∈ L) = ind (x - z ∈ L) := by
        apply ind_congr
        rw [show wEnd x w - z = (x - z) + (wEnd x w - x) by abel]
        exact ⟨fun h => by simpa using L.sub_mem h hcl, fun h => L.add_mem h hcl⟩
      rw [hi, sub_self] at hn
      have e := indeg_eq oH0 oV0 z
      have e' : (indeg oH0 oV0 z : ℝ) = (1 - br (oH0 z)) + (1 - br (oV0 z)) +
          br (oH0 (z - (0, 1))) + br (oV0 (z - (1, 0))) := by
        rw [br_eq, br_eq, br_eq, br_eq]; exact_mod_cast e
      rw [e']
      unfold fracIndeg
      have hnR : ((mH L z x w + mV L z x w - mH L (z - (0, 1)) x w - mV L (z - (1, 0)) x w : ℤ) : ℝ) = 0 := by
        exact_mod_cast hn
      push_cast at hnR
      linear_combination ε * hnR
    have hθp : ∀ l ∈ L, ∀ v, (br (oH0 (v + l)) - ε * mH L (v + l) x w = br (oH0 v) - ε * mH L v x w) ∧
        (br (oV0 (v + l)) - ε * mV L (v + l) x w = br (oV0 v) - ε * mV L v x w) := by
      intro l hl v
      rw [mH_add hl, mV_add hl, (hp l hl v).1, (hp l hl v).2]
      exact ⟨rfl, rfl⟩
    obtain ⟨p, G, hpot, hfeas, hper⟩ := realized_of_periodic hp _ _ hH hV hsat hθp
    refine ⟨ε, hεpos, G, hpot, ?_⟩
    have := frozen_rigid_along lam hlam hfroz f0 (d0 :: w0') hw0 hb0 hpar0 p G hfeas hper 1
    simpa [wEnd] using this
  cases d0
  · refine ⟨true, f0 + (1, 0), fun x w hw hcl => ?_⟩
    obtain ⟨ε, hε, G, hpot, hG⟩ := key x w hw hcl
    have := hpot.1 (f0 + (1, 0))
    simp only [Dir.vec, add_sub_cancel_right] at this hG
    rw [hG] at this
    simp only [ite_true]
    have : ε * (mH L (f0 + (1, 0)) x w : ℝ) = 0 := by linarith
    exact_mod_cast (mul_eq_zero.1 this).resolve_left hε.ne'
  · refine ⟨true, f0, fun x w hw hcl => ?_⟩
    obtain ⟨ε, hε, G, hpot, hG⟩ := key x w hw hcl
    have := hpot.1 f0
    have e : f0 + Dir.nx.vec = f0 - (1, 0) := by simp only [Dir.vec]; rw [sub_eq_add_neg]; rfl
    rw [e] at hG
    rw [hG] at this
    simp only [ite_true]
    have : ε * (mH L f0 x w : ℝ) = 0 := by linarith
    exact_mod_cast (mul_eq_zero.1 this).resolve_left hε.ne'
  · refine ⟨false, f0 + (0, 1), fun x w hw hcl => ?_⟩
    obtain ⟨ε, hε, G, hpot, hG⟩ := key x w hw hcl
    have := hpot.2 (f0 + (0, 1))
    simp only [Dir.vec, add_sub_cancel_right] at this hG
    rw [hG] at this
    simp only [Bool.false_eq_true, ite_false]
    have : ε * (mV L (f0 + (0, 1)) x w : ℝ) = 0 := by linarith
    exact_mod_cast (mul_eq_zero.1 this).resolve_left hε.ne'
  · refine ⟨false, f0, fun x w hw hcl => ?_⟩
    obtain ⟨ε, hε, G, hpot, hG⟩ := key x w hw hcl
    have := hpot.2 f0
    have e : f0 + Dir.ny.vec = f0 - (0, 1) := by simp only [Dir.vec]; rw [sub_eq_add_neg]; rfl
    rw [e] at hG
    rw [hG] at this
    simp only [Bool.false_eq_true, ite_false]
    have : ε * (mV L f0 x w : ℝ) = 0 := by linarith
    exact_mod_cast (mul_eq_zero.1 this).resolve_left hε.ne'

/-- **Part (b): a nonempty proper tight set.**  Frozen along `λ ≠ 0` with `P` not a point: there is
an `L`-invariant set of cells, neither empty nor everything, that no arc of `ω₀` enters. -/
theorem frozen_tight [L.FiniteIndex] (hp : Periodic L oH0 oV0) (lam : ℤ × ℤ) (hlam : lam ≠ 0)
    (hfroz : ∀ p, Realized L oH0 oV0 p → p lam = 0)
    (hseg : ∃ p1, Realized L oH0 oV0 p1 ∧ ∃ l ∈ L, p1 l ≠ 0) :
    ∃ Q : Set (ℤ × ℤ), (∀ m ∈ L, ∀ z ∈ Q, z + m ∈ Q) ∧
      (∀ y z, Arc oH0 oV0 y z → z ∈ Q → y ∈ Q) ∧ Q.Nonempty ∧ Q ≠ Set.univ := by
  obtain ⟨isH, c, hrig⟩ := frozen_rigid_edge hp lam hlam hfroz hseg
  -- the arc of `ω₀` on the rigid edge, and the value of its first step
  obtain ⟨a, d, hd, hfirst⟩ : ∃ a d, stepArc oH0 oV0 a d ∧ ∀ w, DWalk oH0 oV0 (a + d.vec) w →
      (if isH then mH L c a (d :: w) else mV L c a (d :: w)) ≠ 0 := by
    cases isH
    · cases hc : oV0 c
      · refine ⟨c + (1, 0), .nx, by simp [stepArc, hc], fun w hw => ?_⟩
        simp only [Bool.false_eq_true, ite_false, mV, tV]
        have h1 : ind (c + (1, 0) - (1, 0) - c ∈ L) = 1 := by
          unfold ind; simp [L.zero_mem]
        have := mV_nonpos hp hc _ w hw
        omega
      · refine ⟨c, .px, by simp [stepArc, hc], fun w hw => ?_⟩
        simp only [Bool.false_eq_true, ite_false, mV, tV]
        have h1 : ind (c - c ∈ L) = 1 := by unfold ind; simp [L.zero_mem]
        have := mV_nonneg hp hc _ w hw
        omega
    · cases hc : oH0 c
      · refine ⟨c + (0, 1), .ny, by simp [stepArc, hc], fun w hw => ?_⟩
        simp only [ite_true, mH, tH]
        have h1 : ind (c + (0, 1) - (0, 1) - c ∈ L) = 1 := by
          unfold ind; simp [L.zero_mem]
        have := mH_nonpos hp hc _ w hw
        omega
      · refine ⟨c, .py, by simp [stepArc, hc], fun w hw => ?_⟩
        simp only [ite_true, mH, tH]
        have h1 : ind (c - c ∈ L) = 1 := by unfold ind; simp [L.zero_mem]
        have := mH_nonneg hp hc _ w hw
        omega
  let Q : Set (ℤ × ℤ) := {z | ∃ l ∈ L, Relation.ReflTransGen (Arc oH0 oV0) z (a + l)}
  refine ⟨Q, ?_, ?_, ⟨a, 0, L.zero_mem, by simpa using Relation.ReflTransGen.refl⟩, ?_⟩
  · rintro m hm z ⟨l, hl, hz⟩
    refine ⟨l + m, L.add_mem hl hm, ?_⟩
    have : Relation.ReflTransGen (Arc oH0 oV0) (z + m) (a + l + m) :=
      Relation.ReflTransGen.lift (fun z => z + m) (fun _ _ h => arc_add hp hm h) _ _ hz
    rwa [add_assoc] at this
  · rintro y z hyz ⟨l, hl, hz⟩
    exact ⟨l, hl, Relation.ReflTransGen.head hyz hz⟩
  · intro hQ
    have hb : a + d.vec ∈ Q := hQ ▸ Set.mem_univ _
    obtain ⟨l, hl, hr⟩ := hb
    obtain ⟨w, hw, he⟩ := reach_walk hr
    have hcl : wEnd a (d :: w) - a ∈ L := by
      simp only [wEnd]; rw [he]; simpa using hl
    exact hfirst w hw (hrig a (d :: w) ⟨hd, hw⟩ hcl)

end HalfBoundary
