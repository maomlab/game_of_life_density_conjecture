import GolDensity.StripMarkedCert
import GolDensity.StripTies

/-!
# Marked certificates with both ties on four columns (2026-12-30)

`density_of_marked_certificate` for certificates whose rows also pay `Ψ` (`y` on four columns and `life y` on the first three, at one generation against the
next) and `g₄` (`(y, life y)` on four columns, odd under the mirror image).  A row reads the fourth column, so both are functions of the windows that the
strip sees and of the column letter `d` read next: `payAt4`.  Everything else is as before; the hypotheses are again about finitely many states, letters
and windows.
-/

open Finset

namespace StripRegular

/-- **Density of every oscillator from a table with silent steps and a cell term that is odd under the mirror image**: `density_of_silent_table` with `m₄`
beside `c`. -/
theorem density_of_silent_table_odd {σ Γ : Type*} (T : STab σ Γ) (L : Config → ℤ → ℤ → Γ) (fst : Γ → Γ) (hfst : ∀ g, fst (fst g) = fst g)
    {P : σ → Γ → Γ → Prop} (hP : T.Good fst P) {last : σ → Γ × Γ × Γ} (hl : T.Remembers fst last)
    (V : σ → σ → Prop) (H : σ → σ → ℝ) (hs : T.SilentRows V H)
    (p : ℕ) (hp : 0 < p) (x : Config) (hx : life^[p] x = x) (c m₄ : Config → ℤ × ℤ → ℝ)
    (hc : ∀ v n, ∑ t ∈ range p, ∑ s : Bool × Bool × Bool, ∑ u ∈ _root_.box (lcorner s v n) n, c (life^[t] x ∘ lmap s) u = 0)
    (hm : OddUnderFlip m₄) (η B M L₄ : ℝ) (hL₄ : ∀ y u, |m₄ y u| ≤ L₄) (hφ : ∀ k g, |T.φ k g| ≤ B) (hψ : ∀ k g g', |T.ψ k g g'| ≤ B) (hH : ∀ k q, |H k q| ≤ M)
    (hf : ∀ t s u, (StripBound.excess (life^[t] x ∘ lmap s) u : ℝ) + c (life^[t] x ∘ lmap s) u ≤ B)
    (hstart : ∀ t s a i, V (T.run (wordFrom L fst (life^[t] x ∘ lmap s) a i) 3) (T.run (wordFrom L fst (life^[t] x ∘ lmap s) a (i + 1)) 3))
    (hread : ∀ t s j i k q k' q', V k q →
      fst (last k).1 = fst (L (life^[t] x ∘ lmap s) i (j - 1)) →
      (last k).2 = (L (life^[t] x ∘ lmap s) i j, L (life^[t] x ∘ lmap s) i (j + 1)) →
      fst (last q).1 = fst (L (life^[t] x ∘ lmap s) (i + 1) (j - 1)) →
      (last q).2 = (L (life^[t] x ∘ lmap s) (i + 1) j, L (life^[t] x ∘ lmap s) (i + 1) (j + 1)) →
      T.step k (L (life^[t] x ∘ lmap s) i (j + 2)) = some k' → T.step q (L (life^[t] x ∘ lmap s) (i + 1) (j + 2)) = some q' →
      V k' q' ∧ (StripBound.excess (life^[t] x ∘ lmap s) (j, i) : ℝ) + (c (life^[t] x ∘ lmap s) (j, i) + m₄ (life^[t] x ∘ lmap s) (j, i)) - η + H k' q' ≤
        H k q + T.φ q (L (life^[t] x ∘ lmap s) (i + 1) (j + 2)) - T.φ k (L (life^[t] x ∘ lmap s) i (j + 2))) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ, phaseAvgDensity x p v n ≤ 1 / 2 + η / 2 + ε := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hφ T.s0 (L x 0 0))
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
  have one : ∀ t s a i (m : ℕ), V (T.run (w (life^[t] x ∘ lmap s) a i) (m + 3)) (T.run (w (life^[t] x ∘ lmap s) a (i + 1)) (m + 3)) →
      V (T.run (w (life^[t] x ∘ lmap s) a i) (m + 4)) (T.run (w (life^[t] x ∘ lmap s) a (i + 1)) (m + 4)) ∧
      (StripBound.excess (life^[t] x ∘ lmap s) (a + ((m + 1 : ℕ) : ℤ), i) : ℝ) + (c (life^[t] x ∘ lmap s) (a + ((m + 1 : ℕ) : ℤ), i) + m₄ (life^[t] x ∘ lmap s) (a + ((m + 1 : ℕ) : ℤ), i)) - η ≤
        T.inc (w (life^[t] x ∘ lmap s) a (i + 1)) (m + 3) - T.inc (w (life^[t] x ∘ lmap s) a i) (m + 3) +
          (H (T.run (w (life^[t] x ∘ lmap s) a i) (m + 3)) (T.run (w (life^[t] x ∘ lmap s) a (i + 1)) (m + 3)) -
            H (T.run (w (life^[t] x ∘ lmap s) a i) (m + 4)) (T.run (w (life^[t] x ∘ lmap s) a (i + 1)) (m + 4))) := by
    intro t s a i m hV
    set y : Config := life^[t] x ∘ lmap s with hy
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
    obtain ⟨v3, h3⟩ := hread t s (a + ((m + 1 : ℕ) : ℤ)) i _ _ _ _ v2 (lastOf i).1 (lastOf i).2 (lastOf (i + 1)).1 (lastOf (i + 1)).2
      (st i) (st (i + 1))
    refine ⟨v3, ?_⟩
    rw [← hy, e3, ← w1 y a i (m + 3) (by omega), ← w1 y a (i + 1) (m + 3) (by omega)] at h3
    unfold STab.inc
    simp only [STab.pre] at h3 ⊢
    linarith
  have hV : ∀ t s a i (m : ℕ),
      V (T.run (w (life^[t] x ∘ lmap s) a i) (m + 3)) (T.run (w (life^[t] x ∘ lmap s) a (i + 1)) (m + 3)) := by
    intro t s a i m
    induction m with
    | zero => exact hstart t s a i
    | succ m ih => exact (one t s a i m ih).1
  set B' : ℝ := (T.fuel + 1) * B with hB'
  have hBB : B ≤ B' := by
    rw [hB']; nlinarith [(Nat.cast_nonneg T.fuel : (0 : ℝ) ≤ T.fuel)]
  refine density_of_steps_odd p hp x hx c m₄ hc hm η B' M L₄ hL₄ 1
    (fun y a i n => ∑ j ∈ range n, T.inc (w y a i) (j + 2))
    (fun y a i n => H (T.run (w y a i) (n + 2)) (T.run (w y a (i + 1)) (n + 2)))
    (fun y a i n => ?_) (fun y a i n => hH _ _) (fun t s u => (hf t s u).trans hBB) (fun t s a i n hn => ?_)
  · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => T.abs_inc_le hφ hψ (w y a i) (j + 2)).trans ?_)
    simp [hB']
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h := (one t s a i m (hV t s a i m)).2
    simp only [sum_range_succ, add_sub_cancel_left]
    exact h

/-! ### The certificate -/

/-- What a strip pays at a cell when it reads the column letter `d` two columns on: `payAt`, `Ψ` in time, and `g₄`. -/
noncomputable def payAt4 (f : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ → ℝ) (Θ : ℕ × ℕ × ℕ → ℝ) (Ψ : (ℕ × ℕ × ℕ) × ℕ → ℝ) (g₄ : ℕ × ℕ × ℕ × ℕ → ℝ)
    (w w' : ℕ × ℕ × ℕ) (d : ℕ) : ℝ :=
  payAt f Θ w w' + (Ψ (w, d % 8) - Ψ (w', d / 8)) + g₄ (w.1, w.2.1, w.2.2, d)

/-- **Density of every oscillator from a marked certificate with both ties on four columns.**  As `density_of_marked_certificate`; `Ψ` is arbitrary, `g₄`
changes its sign when its four letters are read backwards. -/
theorem density_of_marked_certificate_ties {σ : Type*} [Finite σ] (T : STab σ (Fin 64)) (Win : ℕ × ℕ × ℕ → Bool)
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
    (p : ℕ) (hp : 0 < p) (x : Config) (hx : life^[p] x = x) (hwin : ∀ t s u, Win (W3 (life^[t] x ∘ lmap s) u) = true) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ, phaseAvgDensity x p v n ≤ 1 / 2 + η / 2 + ε := by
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
  have hc0 : ∀ v n, ∑ t ∈ range p, ∑ s : Bool × Bool × Bool, ∑ u ∈ _root_.box (lcorner s v n) n, c (life^[t] x ∘ lmap s) u = 0 := by
    refine sum_blockterm_images (fun y u => f (W3 y u) (W3 (life y) u)) (fun z q => Θ (W3 z q) + Ψ (L43 z q)) p x (fun t q => ?_) hx
    have w1 := hwin t (false, false, false) q
    have w2 := hwin (t + 1) (false, false, false) q
    rw [comp_lmap_id] at w1 w2
    rw [Function.iterate_succ_apply'] at w2
    have := hf _ _ w1 w2 (follows_W3 _ q)
    simpa only [life_lmap, W3_lmap, lmap_linv] using this
  refine density_of_silent_table_odd T (fun y i j => markLetter y i j) noMarks (fun g => Fin.ext (Nat.mod_mod _ _)) hP hl V H hs p hp x hx c
    (fun y u => g₄ (L4 y u)) hc0 (oddUnderFlip_L4 g₄ hg) η (max B1 (max B2 (B3' + 2 * B4))) M L4'
    (fun y u => hL4 (colCode y (u.1 - 1) u.2, colCode y u.1 u.2, colCode y (u.1 + 1) u.2, colCode y (u.1 + 2) u.2)) (fun k g => (hB1 (k, g)).trans (le_max_left _ _))
    (fun k g g' => (hB2 (k, g, g')).trans ((le_max_left _ _).trans (le_max_right _ _))) (fun k q => hM (k, q)) (fun t s u => ?_) (fun t s a i => ?_)
    (fun t s j i k q k' q' hV h1 h2 h3 h4 hk hq => ?_)
  · obtain ⟨j, i⟩ := u
    rw [pay]
    set y := life^[t] x ∘ lmap s
    have b3 := (le_abs_self _).trans (hB3 ((colCode y (j - 1) i, colCode y j i, colCode y (j + 1) i),
      (colCode (life y) (j - 1) i, colCode (life y) j i, colCode (life y) (j + 1) i)))
    have b4 := (abs_le.mp (hΨ y (j, i))).2
    have b5 := (abs_le.mp (hΨ (life y) (j, i))).1
    have b6 : B3' + 2 * B4 ≤ max B1 (max B2 (B3' + 2 * B4)) := (le_max_right _ _).trans (le_max_right _ _)
    refine le_trans ?_ b6
    have b7 : payAt f Θ (W3 y (j, i)) (W3 (life y) (j, i)) ≤ B3' := b3
    linarith
  · set y := life^[t] x ∘ lmap s
    -- the first three letters are read without silent steps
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
    exact startsOK_config (y := y) (i := i) (j := a + 1) (by rw [e1]) (by rw [e2]) (by rw [e1]) (by rw [e2]) (hwin t s)
  · have hw' : ∀ u, Win (W3 (life (life^[t] x ∘ lmap s)) u) = true := by
      intro u
      have := hwin (t + 1) s u
      rwa [Function.iterate_succ_apply', ← life_lmap] at this
    obtain ⟨v1, v2⟩ := hread k q k' q' _ _ hV (showsOK_config h1 h2 h3 h4 (hwin t s) hw') hk hq
    refine ⟨v1, ?_⟩
    rw [seen1_config h1 h2 h3 h4, seen2_config h1 h2 h3 h4, joinC_letter] at v2
    set y := life^[t] x ∘ lmap s
    have e : payAt4 f Θ Ψ g₄ (W3 y (j, i)) (W3 (life y) (j, i)) (colCode y (j + 2) i) =
        (StripBound.excess y (j, i) : ℝ) + (c y (j, i) + g₄ (L4 y (j, i))) := by
      rw [← add_assoc, pay]
      have u : (colCode (life y) (j + 2) i : ℕ) % 8 = (colCode y (j + 2) i : ℕ) / 8 := colCode_life y _ _
      simp only [payAt4, L43, L4, W3, u]
    rw [e] at v2
    exact v2

end StripRegular

#print axioms StripRegular.density_of_marked_certificate_ties
