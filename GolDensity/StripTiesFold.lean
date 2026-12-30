import GolDensity.StripMarkedFold
import GolDensity.StripTiesCert

/-!
# Marked certificates with both ties on four columns, folded by the vertical flip (2026-12-30)

`density_of_folded_certificate` with `payAt4`: `Ψ` and `g₄` do not change when a window is turned upside down.
-/

open Finset

namespace StripRegular

theorem udC_mod : ∀ d < 64, udC d % 8 = udM (d % 8) := by decide +kernel

theorem udC_div : ∀ d < 64, udC d / 8 = udM (d / 8) := by decide +kernel

/-- **Density of every oscillator from a folded certificate with both ties on four columns.** -/
theorem density_of_folded_certificate_ties {σ : Type*} [Finite σ] (T : STab σ (Fin 64)) (Win : ℕ × ℕ × ℕ → Bool)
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
    (p : ℕ) (hp : 0 < p) (x : Config) (hx : life^[p] x = x) (hwin : ∀ t s u, Win (W3 (life^[t] x ∘ lmap s) u) = true) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ, phaseAvgDensity x p v n ≤ 1 / 2 + η / 2 + ε := by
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
  refine density_of_marked_certificate_ties T Win hP hl (fun k q => R k (m q) ∨ R (m q) k) (fun k q => h k (m q)) ⟨?_, ?_⟩ f Θ Ψ g₄ hg η hf hq0 hq1 hq2
    ?_ ?_ p hp x hx hwin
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

end StripRegular

#print axioms StripRegular.density_of_folded_certificate_ties
