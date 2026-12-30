import GolDensity.StripOrbit
import GolDensity.StripTiesFast

/-!
# Every configuration, not only oscillators, from a marked certificate (2026-12-30, ROADMAP L.6)

The theorems of `StripTies.lean`, `StripTiesCert.lean`, `StripTiesFold.lean`, `StripTiesCheck.lean` and `StripTiesFast.lean` once more, for the density averaged
over the first `τ` generations of any configuration ([SB] Remark 4.4): the inequality of a step holds for every configuration, the terms in time leave at most a
bounded amount (`sum_orbit_ge`), and no period is needed.  The certificate has to contain all windows (`MPack.fFull`).

* `longtime_of_pack_ties`: from the tests of a packed certificate with the ties on four columns (`MPack.fVert4`);
* `longtime_of_pack`: from those of one without them (`MPack.fVert`), by ties that are 0.
-/

open Finset

namespace StripRegular

/-- For every `ε` there are `T₀` and `N`, the same for all configurations, such that the density averaged over the first `τ ≥ T₀` generations is at most `C + ε`
in every box of side `n ≥ N`. -/
def LongTimeLe (C : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T₀ N : ℕ, ∀ τ ≥ T₀, ∀ n ≥ N, ∀ (x : Config) (v : ℤ × ℤ), phaseAvgDensity x τ v n ≤ C + ε

theorem LongTimeLe.of_orbit {C : ℝ} (E : ℝ) (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ (x : Config) (τ : ℕ), 0 < τ → ∀ v : ℤ × ℤ,
    phaseAvgDensity x τ v n ≤ C + (E + 1) / (2 * τ) + ε) : LongTimeLe C := by
  intro ε hε
  obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨T₀, hT₀⟩ := exists_nat_gt ((|E| + 1) / ε)
  refine ⟨T₀ + 1, N, fun τ hτ n hn x v => (hN n hn x τ (by omega) v).trans ?_⟩
  have h1 : (T₀ : ℝ) < τ := by exact_mod_cast (by omega : T₀ < τ)
  have h0 : (0 : ℝ) < τ := lt_of_le_of_lt (Nat.cast_nonneg _) h1
  have h2 : (E + 1) / (2 * τ) ≤ ε / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have := (div_lt_iff₀ hε).mp (hT₀.trans h1)
    nlinarith [le_abs_self E]
  linarith

/-- `density_of_steps_odd` without a period. -/
theorem orbit_of_steps_odd (c m : Config → ℤ × ℤ → ℝ)
    (E : ℝ) (hc : ∀ (x : Config) (τ : ℕ) (v : ℤ × ℤ) (n : ℕ), -(8 * (E * ((n : ℝ) * n))) ≤
      ∑ t ∈ range τ, ∑ s : Bool × Bool × Bool, ∑ u ∈ _root_.box (lcorner s v n) n, c (life^[t] x ∘ lmap s) u)
    (hm : OddUnderFlip m) (η B M L : ℝ) (hL : ∀ y u, |m y u| ≤ L) (n0 : ℕ)
    (U h : Config → ℤ → ℤ → ℕ → ℝ) (hU : ∀ y a i n, |U y a i n| ≤ n * B) (hh : ∀ y a i n, |h y a i n| ≤ M)
    (hf : ∀ y u, (StripBound.excess y u : ℝ) + c y u ≤ B)
    (hstep : ∀ y a i (n : ℕ), n0 ≤ n →
      (StripBound.excess y (a + n, i) : ℝ) + (c y (a + n, i) + m y (a + n, i)) - η ≤
        (U y a (i + 1) (n + 1) - U y a (i + 1) n) -
          (U y a i (n + 1) - U y a i n) +
          (h y a i n - h y a i (n + 1))) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ (x : Config) (τ : ℕ), 0 < τ → ∀ v : ℤ × ℤ, phaseAvgDensity x τ v n ≤ 1 / 2 + η / 2 + (E + 1) / (2 * τ) + ε := by
  have hL0 : 0 ≤ L := le_trans (abs_nonneg _) (hL (fun _ => false) 0)
  refine orbit_of_steps (fun y u => c y u + halfShift m y u) E ?_ η (B + L) (M + L) n0 U
    (fun y a i n => h y a i n + m y (a + n - 1, i) / 2) ?_ ?_ ?_ ?_
  · intro x τ v n
    have h0 : ∀ t ∈ range τ, ∑ s : Bool × Bool × Bool, ∑ u ∈ _root_.box (lcorner s v n) n,
        (c (life^[t] x ∘ lmap s) u + halfShift m (life^[t] x ∘ lmap s) u) =
        ∑ s : Bool × Bool × Bool, ∑ u ∈ _root_.box (lcorner s v n) n, c (life^[t] x ∘ lmap s) u := by
      intro t _
      simp only [sum_add_distrib]
      rw [sum_images_of_zero (life^[t] x) (halfShift m) (sum_halfShift_images m hm _) v n, add_zero]
    rw [sum_congr rfl h0]; exact hc x τ v n
  · intro y a i n
    refine (hU y a i n).trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n))
  · intro y a i n
    have h1 := abs_le.mp (hh y a i n)
    have h2 := abs_le.mp (hL y (a + n - 1, i))
    exact abs_le.mpr ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  · intro y u
    have h1 := hf y u
    have h2 := abs_le.mp (hL y u)
    have h3 := abs_le.mp (hL y (u.1 - 1, u.2))
    show _ + (_ + halfShift m _ u) ≤ _
    unfold halfShift
    linarith [h2.2, h3.2]
  · intro y a i n hn
    have h1 := hstep y a i n hn
    have e : (a + ((n + 1 : ℕ) : ℤ) - 1 : ℤ) = a + n := by push_cast; ring
    simp only [halfShift, e]
    linarith

/-- `density_of_silent_table_odd` without a period. -/
theorem orbit_of_silent_table_odd {σ Γ : Type*} (T : STab σ Γ) (L : Config → ℤ → ℤ → Γ) (fst : Γ → Γ) (hfst : ∀ g, fst (fst g) = fst g)
    {P : σ → Γ → Γ → Prop} (hP : T.Good fst P) {last : σ → Γ × Γ × Γ} (hl : T.Remembers fst last)
    (V : σ → σ → Prop) (H : σ → σ → ℝ) (hs : T.SilentRows V H)
    (c m₄ : Config → ℤ × ℤ → ℝ)
    (E : ℝ) (hc : ∀ (x : Config) (τ : ℕ) (v : ℤ × ℤ) (n : ℕ), -(8 * (E * ((n : ℝ) * n))) ≤
      ∑ t ∈ range τ, ∑ s : Bool × Bool × Bool, ∑ u ∈ _root_.box (lcorner s v n) n, c (life^[t] x ∘ lmap s) u)
    (hm : OddUnderFlip m₄) (η B M L₄ : ℝ) (hL₄ : ∀ y u, |m₄ y u| ≤ L₄) (hφ : ∀ k g, |T.φ k g| ≤ B) (hψ : ∀ k g g', |T.ψ k g g'| ≤ B) (hH : ∀ k q, |H k q| ≤ M)
    (hf : ∀ (y : Config) u, (StripBound.excess y u : ℝ) + c y u ≤ B)
    (hstart : ∀ (y : Config) a i, V (T.run (wordFrom L fst y a i) 3) (T.run (wordFrom L fst y a (i + 1)) 3))
    (hread : ∀ (y : Config) j i k q k' q', V k q →
      fst (last k).1 = fst (L y i (j - 1)) →
      (last k).2 = (L y i j, L y i (j + 1)) →
      fst (last q).1 = fst (L y (i + 1) (j - 1)) →
      (last q).2 = (L y (i + 1) j, L y (i + 1) (j + 1)) →
      T.step k (L y i (j + 2)) = some k' → T.step q (L y (i + 1) (j + 2)) = some q' →
      V k' q' ∧ (StripBound.excess y (j, i) : ℝ) + (c y (j, i) + m₄ y (j, i)) - η + H k' q' ≤
        H k q + T.φ q (L y (i + 1) (j + 2)) - T.φ k (L y i (j + 2))) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ (x : Config) (τ : ℕ), 0 < τ → ∀ v : ℤ × ℤ, phaseAvgDensity x τ v n ≤ 1 / 2 + η / 2 + (E + 1) / (2 * τ) + ε := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hφ T.s0 (L (fun _ => false) 0 0))
  set w : Config → ℤ → ℤ → ℕ → Γ := wordFrom L fst with hw
  have w1 : ∀ y a i (n : ℕ), 1 ≤ n → w y a i n = L y i (a + n) := by
    intro y a i n hn; simp only [hw, wordFrom, ite_eq_right (by omega : ¬ n = 0)]
  have w0 : ∀ y a i, fst (w y a i 0) = w y a i 0 := fun y a i => hfst _
  have wf : ∀ y a i (n : ℕ), fst (w y a i n) = fst (L y i (a + n)) := by
    intro y a i n
    by_cases hn : n = 0
    · subst hn; simp only [hw, wordFrom, ite_true, hfst]; simp
    · rw [w1 y a i n (by omega)]
  -- one letter of a strip that has read `m + 3` of them
  have one : ∀ (y : Config) a i (m : ℕ), V (T.run (w y a i) (m + 3)) (T.run (w y a (i + 1)) (m + 3)) →
      V (T.run (w y a i) (m + 4)) (T.run (w y a (i + 1)) (m + 4)) ∧
      (StripBound.excess y (a + ((m + 1 : ℕ) : ℤ), i) : ℝ) + (c y (a + ((m + 1 : ℕ) : ℤ), i) + m₄ y (a + ((m + 1 : ℕ) : ℤ), i)) - η ≤
        T.inc (w y a (i + 1)) (m + 3) - T.inc (w y a i) (m + 3) +
          (H (T.run (w y a i) (m + 3)) (T.run (w y a (i + 1)) (m + 3)) -
            H (T.run (w y a i) (m + 4)) (T.run (w y a (i + 1)) (m + 4))) := by
    intro y a i m hV
    obtain ⟨v1, h1⟩ := hs.norm_top (T.run (w y a (i + 1)) (m + 3)) (w y a i (m + 3)) (w y a i (m + 4)) T.fuel _ hV
    obtain ⟨v2, h2⟩ := hs.norm_bot _ (w y a (i + 1) (m + 3)) (w y a (i + 1) (m + 4)) T.fuel _ v1
    have e1 : (a + ((m + 1 : ℕ) : ℤ)) - 1 = a + (m : ℤ) := by push_cast; ring
    have e2 : (a + ((m + 1 : ℕ) : ℤ)) + 1 = a + ((m + 2 : ℕ) : ℤ) := by push_cast; ring
    have e3 : (a + ((m + 1 : ℕ) : ℤ)) + 2 = a + ((m + 3 : ℕ) : ℤ) := by push_cast; ring
    have lastOf : ∀ r, fst (last (T.pre (w y a r) (m + 3))).1 = fst (L y r (a + ((m + 1 : ℕ) : ℤ) - 1)) ∧
        (last (T.pre (w y a r) (m + 3))).2 = (L y r (a + ((m + 1 : ℕ) : ℤ)), L y r (a + ((m + 1 : ℕ) : ℤ) + 1)) := by
      intro r
      have h : last (T.pre (w y a r) (m + 3)) = _ := (hl.norm _ _ _ _).trans (hl.run hP (w y a r) (w0 y a r) m)
      rw [h, e1, e2]
      exact ⟨(hfst _).trans (wf y a r m), by rw [w1 y a r (m + 1) (by omega), w1 y a r (m + 2) (by omega)]⟩
    have st : ∀ r, T.step (T.pre (w y a r) (m + 3)) (L y r (a + ((m + 1 : ℕ) : ℤ) + 2)) = some (T.run (w y a r) (m + 4)) := by
      intro r
      rw [e3, ← w1 y a r (m + 3) (by omega)]
      exact hP.step (w y a r) (w0 y a r) (m + 3)
    obtain ⟨v3, h3⟩ := hread y (a + ((m + 1 : ℕ) : ℤ)) i _ _ _ _ v2 (lastOf i).1 (lastOf i).2 (lastOf (i + 1)).1 (lastOf (i + 1)).2
      (st i) (st (i + 1))
    refine ⟨v3, ?_⟩
    rw [e3, ← w1 y a i (m + 3) (by omega), ← w1 y a (i + 1) (m + 3) (by omega)] at h3
    unfold STab.inc
    simp only [STab.pre] at h3 ⊢
    linarith
  have hV : ∀ (y : Config) a i (m : ℕ),
      V (T.run (w y a i) (m + 3)) (T.run (w y a (i + 1)) (m + 3)) := by
    intro y a i m
    induction m with
    | zero => exact hstart y a i
    | succ m ih => exact (one y a i m ih).1
  set B' : ℝ := (T.fuel + 1) * B with hB'
  have hBB : B ≤ B' := by
    rw [hB']; nlinarith [(Nat.cast_nonneg T.fuel : (0 : ℝ) ≤ T.fuel)]
  refine orbit_of_steps_odd c m₄ E hc hm η B' M L₄ hL₄ 1
    (fun y a i n => ∑ j ∈ range n, T.inc (w y a i) (j + 2))
    (fun y a i n => H (T.run (w y a i) (n + 2)) (T.run (w y a (i + 1)) (n + 2)))
    (fun y a i n => ?_) (fun y a i n => hH _ _) (fun y u => (hf y u).trans hBB) (fun y a i n hn => ?_)
  · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => T.abs_inc_le hφ hψ (w y a i) (j + 2)).trans ?_)
    simp [hB']
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h := (one y a i m (hV y a i m)).2
    simp only [sum_range_succ, add_sub_cancel_left]
    exact h

/-- A term of the blocks whose sum over the eight images is 0 at every cell cancels over the images of every box. -/
theorem blocks_images_zero {Win : ℕ × ℕ × ℕ → Bool} {f : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ → ℝ}
    (hf : ∀ w w', Win w = true → Win w' = true → Follows w w' → ∑ s : Bool × Bool × Bool, f (mv3 s w) (mv3 s w') = 0)
    (hwin : ∀ (y : Config) (u : ℤ × ℤ), Win (W3 y u) = true) (y : Config) (v : ℤ × ℤ) (n : ℕ) :
    ∑ s : Bool × Bool × Bool, ∑ u ∈ _root_.box (lcorner s v n) n, f (W3 (y ∘ lmap s) u) (W3 (life (y ∘ lmap s)) u) = 0 := by
  refine sum_images_of_zero y (fun z u => f (W3 z u) (W3 (life z) u)) (fun q => ?_) v n
  have := hf _ _ (hwin y q) (hwin (life y) q) (follows_W3 _ q)
  simpa only [life_lmap, W3_lmap, lmap_linv] using this

/-- **Long-time density of every configuration from a marked certificate with both ties on four columns** (`density_of_marked_certificate_ties`). -/
theorem longtime_of_marked_certificate_ties {σ : Type*} [Finite σ] (T : STab σ (Fin 64)) (Win : ℕ × ℕ × ℕ → Bool)
    {P : σ → Fin 64 → Fin 64 → Prop} (hP : T.Good noMarks P) {last : σ → Three} (hl : T.Remembers noMarks last)
    (V : σ → σ → Prop) (H : σ → σ → ℝ) (hs : T.SilentRows V H)
    (f : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ → ℝ) (Θ : ℕ × ℕ × ℕ → ℝ) (Ψ : (ℕ × ℕ × ℕ) × ℕ → ℝ) (g₄ : ℕ × ℕ × ℕ × ℕ → ℝ)
    (hg : ∀ a b c d, g₄ (d, c, b, a) = -g₄ (a, b, c, d)) (η : ℝ)
    (hf : ∀ w w', Win w = true → Win w' = true → Follows w w' → ∑ s : Bool × Bool × Bool, f (mv3 s w) (mv3 s w') = 0)
    (hq0 : ∀ g g', T.rule T.s0 g g' = none) (hq1 : ∀ e k, T.step T.s0 e = some k → ∀ g g', T.rule k g g' = none)
    (hq2 : ∀ e e' k k', T.step T.s0 e = some k → T.step k e' = some k' → ∀ g g', T.rule k' g g' = none)
    (hstart : ∀ (e e' : Three) (k1 k2 k3 q1 q2 q3 : σ), startsOK Win e e' = true →
      T.step T.s0 (noMarks e.1) = some k1 → T.step k1 e.2.1 = some k2 → T.step k2 e.2.2 = some k3 →
      T.step T.s0 (noMarks e'.1) = some q1 → T.step q1 e'.2.1 = some q2 → T.step q2 e'.2.2 = some q3 → V k3 q3)
    (hread : ∀ k q k' q' e e', V k q → showsOK Win (last k) (last q) e e' = true → T.step k e = some k' → T.step q e' = some q' →
      V k' q' ∧ payAt4 f Θ Ψ g₄ (seen1 (last k) (last q)) (seen2 (last k) (last q) e e') (joinC e e') - η + H k' q' ≤ H k q + T.φ q e' - T.φ k e)
    (hwin : ∀ (y : Config) (u : ℤ × ℤ), Win (W3 y u) = true) : LongTimeLe (1 / 2 + η / 2) := by
  classical
  -- bounds exist because everything is finite
  obtain ⟨B1, hB1⟩ := Finite.exists_le (fun z : σ × Fin 64 => |T.φ z.1 z.2|)
  obtain ⟨B2, hB2⟩ := Finite.exists_le (fun z : σ × Fin 64 × Fin 64 => |T.ψ z.1 z.2.1 z.2.2|)
  obtain ⟨M, hM⟩ := Finite.exists_le (fun z : σ × σ => |H z.1 z.2|)
  obtain ⟨B3', hB3⟩ := Finite.exists_le (fun z : Three × Three => |payAt f Θ (z.1.1, z.1.2.1, z.1.2.2) (z.2.1, z.2.2.1, z.2.2.2)|)
  obtain ⟨B4, hB4⟩ := Finite.exists_le (fun z : Three × Fin 8 => |Ψ ((z.1.1, z.1.2.1, z.1.2.2), z.2)|)
  obtain ⟨L4', hL4⟩ := Finite.exists_le (fun z : Fin 64 × Three => |g₄ (z.1, z.2.1, z.2.2.1, z.2.2.2)|)
  have hΨ : ∀ y u, |Ψ (L43 y u)| ≤ B4 := fun y u =>
    hB4 ((colCode y (u.1 - 1) u.2, colCode y u.1 u.2, colCode y (u.1 + 1) u.2), ⟨(colCode y (u.1 + 2) u.2 : ℕ) % 8, Nat.mod_lt _ (by norm_num)⟩)
  set c : Config → ℤ × ℤ → ℝ := fun y u => f (W3 y u) (W3 (life y) u) + timeObs (fun z q => Θ (W3 z q) + Ψ (L43 z q)) y u with hc
  have pay : ∀ y (j i : ℤ), (StripBound.excess y (j, i) : ℝ) + c y (j, i) =
      payAt f Θ (W3 y (j, i)) (W3 (life y) (j, i)) + (Ψ (L43 y (j, i)) - Ψ (L43 (life y) (j, i))) := by
    intro y j i
    rw [← chi64_colCode]
    simp only [hc, timeObs, payAt]
    have e : ((chi64 (colCode y j i) : ℤ) : ℝ) = ((if bitk (W3 y (j, i)).2.1 1 = 1 ∧ bitk (W3 y (j, i)).2.1 4 = 1 then 1
        else if bitk (W3 y (j, i)).2.1 1 = 0 ∧ bitk (W3 y (j, i)).2.1 4 = 0 then -1 else 0 : ℤ) : ℝ) := rfl
    rw [e]; ring
  obtain ⟨B5, hB5⟩ := Finite.exists_le (fun z : Three => |Θ (z.1, z.2.1, z.2.2)|)
  have hf0 := blocks_images_zero hf hwin
  have hb : ∀ (y : Config) (u : ℤ × ℤ), |Θ (W3 y u) + Ψ (L43 y u)| ≤ B5 + B4 := fun y u =>
    (abs_add_le _ _).trans (add_le_add (hB5 (colCode y (u.1 - 1) u.2, colCode y u.1 u.2, colCode y (u.1 + 1) u.2)) (hΨ y u))
  have hc0 : ∀ (x : Config) (τ : ℕ) (v : ℤ × ℤ) (n : ℕ), -(8 * (2 * (B5 + B4) * ((n : ℝ) * n))) ≤
      ∑ t ∈ range τ, ∑ s : Bool × Bool × Bool, ∑ u ∈ _root_.box (lcorner s v n) n, c (life^[t] x ∘ lmap s) u :=
    sum_orbit_ge (fun y u => f (W3 y u) (W3 (life y) u)) hf0 (fun z q => Θ (W3 z q) + Ψ (L43 z q)) (B5 + B4) hb
  refine LongTimeLe.of_orbit (2 * (B5 + B4)) (orbit_of_silent_table_odd T (fun y i j => markLetter y i j) noMarks (fun g => Fin.ext (Nat.mod_mod _ _)) hP hl V H hs c
    (fun y u => g₄ (L4 y u)) (2 * (B5 + B4)) hc0 (oddUnderFlip_L4 g₄ hg) η (max B1 (max B2 (B3' + 2 * B4))) M L4'
    (fun y u => hL4 (colCode y (u.1 - 1) u.2, colCode y u.1 u.2, colCode y (u.1 + 1) u.2, colCode y (u.1 + 2) u.2)) (fun k g => (hB1 (k, g)).trans (le_max_left _ _))
    (fun k g g' => (hB2 (k, g, g')).trans ((le_max_left _ _).trans (le_max_right _ _))) (fun k q => hM (k, q)) (fun y u => ?_) (fun y a i => ?_)
    (fun y j i k q k' q' hV h1 h2 h3 h4 hk hq => ?_))
  · obtain ⟨j, i⟩ := u
    rw [pay]
    have b3 := (le_abs_self _).trans (hB3 ((colCode y (j - 1) i, colCode y j i, colCode y (j + 1) i),
      (colCode (life y) (j - 1) i, colCode (life y) j i, colCode (life y) (j + 1) i)))
    have b4 := (abs_le.mp (hΨ y (j, i))).2
    have b5 := (abs_le.mp (hΨ (life y) (j, i))).1
    have b6 : B3' + 2 * B4 ≤ max B1 (max B2 (B3' + 2 * B4)) := (le_max_right _ _).trans (le_max_right _ _)
    refine le_trans ?_ b6
    have b7 : payAt f Θ (W3 y (j, i)) (W3 (life y) (j, i)) ≤ B3' := b3
    linarith
  · -- the first three letters are read without silent steps
    have none_norm : ∀ k g g', (∀ g g', T.rule k g g' = none) → ∀ m, T.norm m k g g' = k := by
      intro k g g' h m
      cases m with
      | zero => rfl
      | succ m => unfold STab.norm; rw [h]
    have first : ∀ r : ℤ, ∃ k1 k2 k3, T.step T.s0 (noMarks (markLetter y r a)) = some k1 ∧ T.step k1 (markLetter y r (a + 1)) = some k2 ∧
        T.step k2 (markLetter y r (a + 2)) = some k3 ∧ T.run (wordFrom (fun y i j => markLetter y i j) noMarks y a r) 3 = k3 := by
      intro r
      set w := wordFrom (fun y i j => markLetter y i j) noMarks y a r with hw
      have w0 : noMarks (w 0) = w 0 := Fin.ext (Nat.mod_mod _ _)
      have s0 := hP.step w w0 0; have s1 := hP.step w w0 1; have s2 := hP.step w w0 2
      have n0 : T.pre w 0 = T.s0 := none_norm _ _ _ hq0 _
      rw [n0] at s0
      have n1 : T.pre w 1 = T.run w 1 := none_norm _ _ _ (hq1 _ _ s0) _
      rw [n1] at s1
      have n2 : T.pre w 2 = T.run w 2 := none_norm _ _ _ (hq2 _ _ _ _ s0 s1) _
      rw [n2] at s2
      exact ⟨_, _, _, s0, s1, s2, rfl⟩
    obtain ⟨k1, k2, k3, a1, a2, a3, a4⟩ := first i
    obtain ⟨q1, q2, q3, b1, b2, b3, b4⟩ := first (i + 1)
    rw [a4, b4]
    refine hstart (markLetter y i a, markLetter y i (a + 1), markLetter y i (a + 2))
      (markLetter y (i + 1) a, markLetter y (i + 1) (a + 1), markLetter y (i + 1) (a + 2)) k1 k2 k3 q1 q2 q3 ?_ a1 a2 a3 b1 b2 b3
    have e1 : a + 1 - 1 = a := by ring
    have e2 : a + 1 + 1 = a + 2 := by ring
    exact startsOK_config (y := y) (i := i) (j := a + 1) (by rw [e1]) (by rw [e2]) (by rw [e1]) (by rw [e2]) (hwin y)
  · have hw' : ∀ u, Win (W3 (life y) u) = true := hwin (life y)
    obtain ⟨v1, v2⟩ := hread k q k' q' _ _ hV (showsOK_config h1 h2 h3 h4 (hwin y) hw') hk hq
    refine ⟨v1, ?_⟩
    rw [seen1_config h1 h2 h3 h4, seen2_config h1 h2 h3 h4, joinC_letter] at v2
    have e : payAt4 f Θ Ψ g₄ (W3 y (j, i)) (W3 (life y) (j, i)) (colCode y (j + 2) i) =
        (StripBound.excess y (j, i) : ℝ) + (c y (j, i) + g₄ (L4 y (j, i))) := by
      rw [← add_assoc, pay]
      have u : (colCode (life y) (j + 2) i : ℕ) % 8 = (colCode y (j + 2) i : ℕ) / 8 := colCode_life y _ _
      simp only [payAt4, L43, L4, W3, u]
    rw [e] at v2
    exact v2

/-- `density_of_folded_certificate_ties` without a period. -/
theorem longtime_of_folded_certificate_ties {σ : Type*} [Finite σ] (T : STab σ (Fin 64)) (Win : ℕ × ℕ × ℕ → Bool)
    {P : σ → Fin 64 → Fin 64 → Prop} (hP : T.Good noMarks P) {last : σ → Three} (hl : T.Remembers noMarks last)
    (m : σ → σ) (hm : ∀ k, m (m k) = k) (hs0 : m T.s0 = T.s0)
    (hstep : ∀ k g, T.step (m k) (udL g) = (T.step k g).map m) (hrule : ∀ k g g', T.rule (m k) (udL g) (udL g') = (T.rule k g g').map m)
    (hφ : ∀ k g, T.φ (m k) (udL g) = -T.φ k g) (hψ : ∀ k g g', T.ψ (m k) (udL g) (udL g') = -T.ψ k g g')
    (hlast : ∀ k, last (m k) = udT (last k)) (hW : ∀ w, Win w = true → Win (udW w) = true)
    (f : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ → ℝ) (Θ : ℕ × ℕ × ℕ → ℝ) (η : ℝ)
    (hf : ∀ w w', Win w = true → Win w' = true → Follows w w' → ∑ s : Bool × Bool × Bool, f (mv3 s w) (mv3 s w') = 0)
    (hff : ∀ w w', Win w = true → Win w' = true → Follows w w' → f (udW w) (udW w') = f w w') (hΘ : ∀ w, Win w = true → Θ (udW w) = Θ w)
    (Ψ : (ℕ × ℕ × ℕ) × ℕ → ℝ) (g₄ : ℕ × ℕ × ℕ × ℕ → ℝ) (hg : ∀ a b c d, g₄ (d, c, b, a) = -g₄ (a, b, c, d))
    (hΨu : ∀ w, Win w = true → ∀ z < 8, Ψ (udW w, udM z) = Ψ (w, z))
    (hgu : ∀ a b c d, Win (a, b, c) = true → Win (b, c, d) = true → g₄ (udC a, udC b, udC c, udC d) = g₄ (a, b, c, d))
    (R : σ → σ → Prop) (h : σ → σ → ℝ) (hh : ∀ k q, h k q = h q k)
    (hq0 : ∀ g g', T.rule T.s0 g g' = none) (hq1 : ∀ e k, T.step T.s0 e = some k → ∀ g g', T.rule k g g' = none)
    (hq2 : ∀ e e' k k', T.step T.s0 e = some k → T.step k e' = some k' → ∀ g g', T.rule k' g g' = none)
    (hstart : ∀ (e e' : Three) (k1 k2 k3 q1 q2 q3 : σ), startsOK Win e e' = true →
      T.step T.s0 (noMarks e.1) = some k1 → T.step k1 e.2.1 = some k2 → T.step k2 e.2.2 = some k3 →
      T.step T.s0 (noMarks (udL e'.1)) = some q1 → T.step q1 (udL e'.2.1) = some q2 → T.step q2 (udL e'.2.2) = some q3 → R k3 q3 ∨ R q3 k3)
    (htop : ∀ k q g g' t, R k q → T.rule k g g' = some t → (R t q ∨ R q t) ∧ h t q + T.ψ k g g' ≤ h k q)
    (hbot : ∀ k q g g' t, R k q → T.rule q g g' = some t → (R k t ∨ R t k) ∧ h k t + T.ψ q g g' ≤ h k q)
    (hread : ∀ k q k' q' e e', R k q → showsOK Win (last k) (udT (last q)) e (udL e') = true → T.step k e = some k' → T.step q e' = some q' →
      (R k' q' ∨ R q' k') ∧
        payAt4 f Θ Ψ g₄ (seen1 (last k) (udT (last q))) (seen2 (last k) (udT (last q)) e (udL e')) (joinC e (udL e')) - η + h k' q' + T.φ k e + T.φ q e' ≤ h k q)
    (hwin : ∀ (y : Config) (u : ℤ × ℤ), Win (W3 y u) = true) : LongTimeLe (1 / 2 + η / 2) := by
  -- a step of the flipped state
  have stepm : ∀ k g t, T.step (m k) g = some t → T.step k (udL g) = some (m t) := by
    intro k g t ht
    have := hstep (m k) g
    rw [hm, ht] at this
    exact this
  have rulem : ∀ k g g' t, T.rule (m k) g g' = some t → T.rule k (udL g) (udL g') = some (m t) := by
    intro k g g' t ht
    have := hrule (m k) g g'
    rw [hm, ht] at this
    exact this
  have ψm : ∀ k g g', T.ψ k (udL g) (udL g') = -T.ψ (m k) g g' := by
    intro k g g'; have := hψ (m k) g g'; rwa [hm] at this
  have φm : ∀ k g, T.φ k (udL g) = -T.φ (m k) g := by
    intro k g; have := hφ (m k) g; rwa [hm] at this
  have hlast' : ∀ q, last q = udT (last (m q)) := by
    intro q; rw [hlast, udT_udT]
  -- the row of a stored pair, for either order
  have silent : ∀ a b g g' t, (R a b ∨ R b a) → T.rule a g g' = some t → (R t b ∨ R b t) ∧ h t b + T.ψ a g g' ≤ h a b := by
    intro a b g g' t hR ht
    rcases hR with hR | hR
    · exact htop a b g g' t hR ht
    · obtain ⟨h1, h2⟩ := hbot b a g g' t hR ht
      rw [hh b t, hh b a] at h2
      exact ⟨h1.symm, h2⟩
  have payF : ∀ w w', w.2.1 < 64 → Win w = true → Win w' = true → Follows w w' → payAt f Θ (udW w) (udW w') = payAt f Θ w w' := by
    intro w w' hw h1 h2 hfo
    unfold payAt
    rw [hff w w' h1 h2 hfo, hΘ w h1, hΘ w' h2]
    have := chi_udC w.2.1 hw
    show ((if bitk (udC w.2.1) 1 = 1 ∧ bitk (udC w.2.1) 4 = 1 then (1 : ℤ) else if bitk (udC w.2.1) 1 = 0 ∧ bitk (udC w.2.1) 4 = 0 then -1 else 0 : ℤ) : ℝ) + _ = _
    rw [this]
  have payF4 : ∀ w w' d, w.2.1 < 64 → d < 64 → Win w = true → Win w' = true → Win (w.2.1, w.2.2, d) = true → Follows w w' →
      payAt4 f Θ Ψ g₄ (udW w) (udW w') (udC d) = payAt4 f Θ Ψ g₄ w w' d := by
    intro w w' d hw hd h1 h2 h3 hfo
    unfold payAt4
    rw [payF w w' hw h1 h2 hfo, udC_mod d hd, udC_div d hd, hΨu w h1 _ (Nat.mod_lt _ (by norm_num)), hΨu w' h2 _ (by omega)]
    have := hgu w.1 w.2.1 w.2.2 d h1 h3
    show _ + _ + g₄ (udC w.1, udC w.2.1, udC w.2.2, udC d) = _
    rw [this]
  refine longtime_of_marked_certificate_ties T Win hP hl (fun k q => R k (m q) ∨ R (m q) k) (fun k q => h k (m q)) ⟨?_, ?_⟩ f Θ Ψ g₄ hg η hf hq0 hq1 hq2
    ?_ ?_ hwin
  · intro k q g g' t hV ht
    exact silent k (m q) g g' t hV ht
  · intro k q g g' t hV ht
    have ht' : T.rule (m q) (udL g) (udL g') = some (m t) := by rw [hrule, ht]; rfl
    obtain ⟨h1, h2⟩ := silent (m q) k _ _ _ hV.symm ht'
    refine ⟨h1.symm, ?_⟩
    rw [hψ, hh (m t) k, hh (m q) k] at h2
    linarith
  · intro e e' k1 k2 k3 q1 q2 q3 he a1 a2 a3 b1 b2 b3
    refine hstart e e' k1 k2 k3 (m q1) (m q2) (m q3) he a1 a2 a3 ?_ ?_ ?_
    · rw [noMarks_udL]
      have := hstep T.s0 (noMarks e'.1)
      rw [hs0, b1] at this; exact this
    · rw [hstep, b2]; rfl
    · rw [hstep, b3]; rfl
  · intro k q k' q' e e' hV hsh hk hq
    have hq' : T.step (m q) (udL e') = some (m q') := by rw [hstep, hq]; rfl
    have hsh' := hsh
    unfold showsOK at hsh'
    simp only [Bool.and_eq_true] at hsh'
    obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, w1⟩, w12⟩, w2⟩, _⟩ := hsh'
    rcases hV with hR | hR
    · obtain ⟨r1, r2⟩ := hread k (m q) k' (m q') e (udL e') hR (by rw [udL_udL, ← hlast']; exact hsh) hk hq'
      refine ⟨r1, ?_⟩
      rw [udL_udL, ← hlast', hφ] at r2
      linarith
    · have hsh2 := showsOK_flip hW hsh
      rw [← hlast] at hsh2
      obtain ⟨r1, r2⟩ := hread (m q) k (m q') k' (udL e') e hR hsh2 hq' hk
      refine ⟨r1.symm, ?_⟩
      rw [hlast, seen1_flip h0 h1 h2, seen2_flip h0 h1 h2 h3, joinC_flip (fits_noMarks h3),
        payF4 _ _ _ (joinC_lt _ _) (joinC_lt _ _) w1 w2 w12 (follows_seen _ _ _ _), hφ, hh (m q') k', hh (m q) k] at r2
      linarith

namespace MNum

/-- `density_of_numbered_ties` without a period. -/
theorem longtime_of_numbered_ties (N : MNum) (T4 : Ties4) (hK : 0 < N.K) (hD : 0 < N.D) (hS : N.startOK = true) (hst : ∀ k < N.K, N.stateOK k = true)
    (hv : ∀ i < N.nv, N.vertexOK4 T4 i = true)
    (hfirst : ∀ c0 < 64, ∀ c1 < 64, ∀ c2 < 64, (N.wm c0 c1).testBit c2 = true → ∀ m0 < 8, ∀ m1 < 8, ∃ j, N.firstOK c0 c1 c2 m0 m1 j = true)
    (hW : ∀ w, N.Win w = true → N.Win (udW w) = true)
    (hf : ∀ w w', N.Win w = true → N.Win w' = true → Follows w w' → ∑ s : Bool × Bool × Bool, N.blk (mv3 s w) (mv3 s w') = 0)
    (hff : ∀ w w', N.Win w = true → N.Win w' = true → Follows w w' → N.blk (udW w) (udW w') = N.blk w w')
    (hΘ : ∀ w, N.Win w = true → N.tie (udW w) = N.tie w)
    (hmir : ∀ w, N.Win w = true → N.Win (mirW w) = true)
    (hψu : ∀ w, N.Win w = true → ∀ z < 8, T4.ps (udW w) (udM z) = T4.ps w z)
    (hg : ∀ a b c d, N.Win (a, b, c) = true → N.Win (b, c, d) = true → T4.g d c b a = -T4.g a b c d)
    (hgu : ∀ a b c d, N.Win (a, b, c) = true → N.Win (b, c, d) = true → T4.g (udC a) (udC b) (udC c) (udC d) = T4.g a b c d)
    (hwin : ∀ (y : Config) (u : ℤ × ℤ), N.Win (W3 y u) = true) : LongTimeLe (1 / 2 + (N.eta : ℝ) / N.D / 2) := by
  obtain ⟨L, hL⟩ := slack_ok (T4 := T4) hv
  unfold startOK at hS
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at hS
  obtain ⟨⟨⟨_, hk0⟩, hu0⟩, hS⟩ := hS
  -- the first two letters lead to states of kind 0
  have small : ∀ (e : Fin 64) (k : Fin N.K), (N.table hK).step (N.table hK).s0 e = some k → (e : ℕ) < 16 ∧ N.tab 0 e = k + 1 := by
    intro e k h
    obtain ⟨h1, h2, _⟩ := step_some hK hst h
    refine ⟨?_, h1⟩
    by_contra hc
    apply h2
    show allow (N.kind 0) e = 0
    rw [hk0]
    exact ite_eq_right hc
  have k1 : ∀ (e : Fin 64) (k : Fin N.K), (N.table hK).step (N.table hK).s0 e = some k → N.kind k = 0 := by
    intro e k h
    obtain ⟨h1, h2⟩ := small e k h
    have := (hS e h1).1
    rwa [h2, Nat.add_sub_cancel] at this
  have k2 : ∀ (e e' : Fin 64) (k k' : Fin N.K), (N.table hK).step (N.table hK).s0 e = some k → (N.table hK).step k e' = some k' → N.kind k' = 0 := by
    intro e e' k k' h h'
    obtain ⟨h1, h2⟩ := small e k h
    have := (hS e h1).2 e' e'.isLt
    rwa [h2, Nat.add_sub_cancel, (step_some hK hst h').1, Nat.add_sub_cancel] at this
  refine longtime_of_folded_certificate_ties (N.table hK) N.Win (good hK hst hk0) (remembers hK hst) (udF hK) (udF_udF hK hst) ?_
    (step_ud hK hst) (rule_ud hK hst) (phi_ud hK hst) (psi_ud hK hst) (last_ud hK hst) hW N.blkR N.tieR ((N.eta : ℝ) / N.D)
    (fun w w' h1 h2 h3 => ?_) (fun w w' h1 h2 h3 => ?_) (fun w h1 => ?_) (N.psiR T4) (N.gR T4) (gR_odd hg) (fun w h1 z hz => ?_)
    (gR_flip hW hgu) N.Stored N.pot (pot_symm (N := N.slack L) hL) ?_ ?_ ?_
    (start_rows hK hst hfirst) (silent_top (N := N.slack L) hK hst hL hD) (silent_bot (N := N.slack L) hK hst hL hD) (read_rows4 hK hst hv hD hmir) hwin
  · apply Fin.ext
    rw [udF_val hK hst]
    exact hu0
  · unfold blkR
    rw [← Finset.sum_div]
    have := hf w w' h1 h2 h3
    have h : (∑ s : Bool × Bool × Bool, (N.blk (mv3 s w) (mv3 s w') : ℝ)) = 0 := by exact_mod_cast this
    rw [h, zero_div]
  · unfold blkR; rw [hff w w' h1 h2 h3]
  · unfold tieR; rw [hΘ w h1]
  · show (T4.ps (udW w) (udM z) : ℝ) / N.D = (T4.ps w z : ℝ) / N.D
    rw [hψu w h1 z hz]
  · intro g g'
    refine rule_none hK _ g g' (quiet_none ?_ ?_ _ _)
    · show N.kind 0 ≠ 2; omega
    · show N.kind 0 ≠ 3; omega
  · intro e k h g g'
    have := k1 e k h
    exact rule_none hK _ g g' (quiet_none (by omega) (by omega) _ _)
  · intro e e' k k' h h' g g'
    have := k2 e e' k k' h h'
    exact rule_none hK _ g g' (quiet_none (by omega) (by omega) _ _)

/-- Ties that are 0. -/
def noTies : Ties4 := ⟨fun _ _ => 0, fun _ _ _ _ => 0⟩

theorem vertexOK4_noTies {N : MNum} {i : ℕ} (h : N.vertexOK i = true) : N.vertexOK4 noTies i = true := by
  have e : N.edgeOK4 noTies i = N.edgeOK i := by
    funext e
    unfold edgeOK4 edgeOK tie4At tie4 noTies
    simp only [sub_self, add_zero]
  unfold vertexOK4 readOK4
  rw [e]
  exact h


end MNum

namespace MPack

/-- **Every configuration, periodic or not**, from a packed marked certificate with both ties over all windows. -/
theorem longtime_of_pack_ties (P : MPack) (X : TPack) (hK : 0 < P.K) (hD : 0 < P.D) (hS : P.num.startOK = true) (hst : ∀ k < P.K, P.fSt k = true)
    (hx : ∀ a < 64, P.fNext a = true) (hv : ∀ i < P.nv, P.fVert4 X i = true) (hw : ∀ n < 4096, P.fPair n = true) (ht : ∀ n < 4096, P.fTie X n = true)
    (hall : ∀ n < 4096, P.fFull n = true) : LongTimeLe (1 / 2 + (P.eta : ℝ) / P.D / 2) := by
  have hx' : ∀ a < 64, ∀ b < 64, P.nx a b = MNum.spread (MNum.or8 (P.wm a b)) := by
    intro a ha b hb
    have := hx a ha
    unfold fNext at this
    rw [List.all_eq_true] at this
    exact Nat.beq_eq.mp (this b (List.mem_range.mpr hb))
  have h := MNum.longtime_of_numbered_ties P.num X.t4 hK hD hS (fun k hk => P.state_of_fast (hst k hk)) (fun i hi => vertex4_of_fast hx' hst (hv i hi)) ?_ ?_
    (sums_zero hw) (flip_same hw) ?_ ?_ ?_ ?_ ?_ (P.win_of_full hall)
  · have e : ((P.num.eta : ℤ) : ℝ) = (P.eta : ℝ) := by show (((P.eta : ℕ) : ℤ) : ℝ) = _; push_cast; rfl
    rw [e] at h
    exact h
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

/-- **Every configuration, periodic or not**, from a packed marked certificate without the ties on four columns, over all windows. -/
theorem longtime_of_pack (P : MPack) (hK : 0 < P.K) (hD : 0 < P.D) (hS : P.num.startOK = true) (hst : ∀ k < P.K, P.fSt k = true)
    (hx : ∀ a < 64, P.fNext a = true) (hv : ∀ i < P.nv, P.fVert i = true) (hw : ∀ n < 4096, P.fPair n = true)
    (hall : ∀ n < 4096, P.fFull n = true) : LongTimeLe (1 / 2 + (P.eta : ℝ) / P.D / 2) := by
  have hx' : ∀ a < 64, ∀ b < 64, P.nx a b = MNum.spread (MNum.or8 (P.wm a b)) := by
    intro a ha b hb
    have := hx a ha
    unfold fNext at this
    rw [List.all_eq_true] at this
    exact Nat.beq_eq.mp (this b (List.mem_range.mpr hb))
  have h := MNum.longtime_of_numbered_ties P.num MNum.noTies hK hD hS (fun k hk => P.state_of_fast (hst k hk)) (fun i hi => MNum.vertexOK4_noTies (vertex_of_fast hx' hst (hv i hi))) ?_ ?_
    (sums_zero hw) (flip_same hw) ?_ ?_ ?_ ?_ ?_ (P.win_of_full hall)
  · have e : ((P.num.eta : ℤ) : ℝ) = (P.eta : ℝ) := by show (((P.eta : ℕ) : ℤ) : ℝ) = _; push_cast; rfl
    rw [e] at h
    exact h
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
  · intro w _ z _; rfl
  · intro a b c d _ _; rfl
  · intro a b c d _ _; rfl

end MPack

end StripRegular

#print axioms StripRegular.MPack.longtime_of_pack_ties
#print axioms StripRegular.MPack.longtime_of_pack
