import GolDensity.StripMarkedCert

/-!
# Marked certificates folded by the vertical flip (2026-12-27, ROADMAP P.4)

A certificate stores each pair of states once for a strip and for the same strip upside down.  The row pair below the middle row is read
upside down: a vertex is `(k, q)` with `k` the state of the upper row pair and `q` that of the lower one, both read with the outer row first,
and `(q, k)` is the vertex of the flipped strip.  `m` is the flip on states, `udL` on letters.  With `φ`, `ψ` odd and the cell terms even
under the flip, the rows of one of `(k, q)`, `(q, k)` give those of the other (`density_of_folded_certificate`).
-/

open Finset

namespace StripRegular

/-! ### The flip on letters -/

/-- A letter of a row pair upside down: the outer and the inner row change places. -/
def udN (g : ℕ) : ℕ := (g / 2 % 2) + 2 * (g % 2) + 4 * (g / 8 % 2) + 8 * (g / 4 % 2) + 16 * (g / 32 % 2) + 32 * (g / 16 % 2)

theorem udN_lt (g : ℕ) : udN g < 64 := by unfold udN; omega

def udL (g : Fin 64) : Fin 64 := ⟨udN g, udN_lt g⟩

theorem udL_udL : ∀ g : Fin 64, udL (udL g) = g := by decide +kernel

/-- Three letters upside down. -/
def udT (l : Three) : Three := (udL l.1, udL l.2.1, udL l.2.2)

theorem udT_udT (l : Three) : udT (udT l) = l := by simp [udT, udL_udL]

/-- A column letter of three rows upside down. -/
def udC (c : ℕ) : ℕ := (c / 4 % 2) + 2 * (c / 2 % 2) + 4 * (c % 2) + 8 * (c / 32 % 2) + 16 * (c / 16 % 2) + 32 * (c / 8 % 2)

/-- A window upside down. -/
def udW (w : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (udC w.1, udC w.2.1, udC w.2.2)

/-- The marks of a column upside down. -/
def udM (m : ℕ) : ℕ := (m / 4 % 2) + 2 * (m / 2 % 2) + 4 * (m % 2)

theorem fits_flip : ∀ e f : Fin 64, fits (udL f) (udL e) = fits e f := by decide +kernel

theorem noMarks_udL : ∀ e : Fin 64, noMarks (udL e) = udL (noMarks e) := by decide +kernel

theorem joinC_flip : ∀ {e f : Fin 64}, fits (noMarks e) (noMarks f) = true → joinC (udL f) (udL e) = udC (joinC e f) := by decide +kernel

theorem joinM_flip : ∀ {e f : Fin 64}, fits e f = true → joinM (udL f) (udL e) = udM (joinM e f) := by decide +kernel

theorem joinC_lt (e f : ℕ) : joinC e f < 64 := by unfold joinC; omega

theorem joinM_lt (e f : ℕ) : joinM e f < 8 := by unfold joinM; omega

theorem upC_flip : ∀ c < 64, ∀ m < 8, upC (udC c) (udM m) = udC (upC c m) := by decide +kernel

theorem udM_lt (m : ℕ) : udM m < 8 := by unfold udM; omega


/-! ### The flip on what a strip knows -/

theorem seen1_flip {l r : Three} (h0 : fits (noMarks l.1) (noMarks r.1) = true) (h1 : fits l.2.1 r.2.1 = true) (h2 : fits l.2.2 r.2.2 = true) :
    seen1 (udT r) (udT l) = udW (seen1 l r) := by
  unfold seen1 udW udT
  dsimp only
  rw [joinC_flip h0, joinC_flip (fits_noMarks h1), joinC_flip (fits_noMarks h2)]

theorem seen2_flip {l r : Three} {e f : Fin 64} (h0 : fits (noMarks l.1) (noMarks r.1) = true) (h1 : fits l.2.1 r.2.1 = true)
    (h2 : fits l.2.2 r.2.2 = true) (h3 : fits e f = true) : seen2 (udT r) (udT l) (udL f) (udL e) = udW (seen2 l r e f) := by
  unfold seen2 udW udT
  dsimp only
  rw [joinC_flip h0, joinC_flip (fits_noMarks h1), joinC_flip (fits_noMarks h2), joinM_flip h1, joinM_flip h2, joinM_flip h3,
    upC_flip _ (joinC_lt _ _) _ (joinM_lt _ _), upC_flip _ (joinC_lt _ _) _ (joinM_lt _ _), upC_flip _ (joinC_lt _ _) _ (joinM_lt _ _)]

theorem showsOK_flip {Win : ℕ × ℕ × ℕ → Bool} (hW : ∀ w, Win w = true → Win (udW w) = true) {l r : Three} {e f : Fin 64}
    (h : showsOK Win l r e f = true) : showsOK Win (udT r) (udT l) (udL f) (udL e) = true := by
  unfold showsOK at h
  simp only [Bool.and_eq_true, List.any_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, a⟩, b⟩, c⟩, m, hm, d⟩ := h
  unfold showsOK
  rw [seen1_flip h0 h1 h2, seen2_flip h0 h1 h2 h3]
  simp only [Bool.and_eq_true, List.any_eq_true, List.mem_range]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, hW _ a⟩, ?_⟩, hW _ c⟩, udM m, udM_lt m, ?_⟩
  · show fits (noMarks (udL r.1)) (noMarks (udL l.1)) = true
    rw [noMarks_udL, noMarks_udL, fits_flip]; exact h0
  · show fits (udL r.2.1) (udL l.2.1) = true
    rw [fits_flip]; exact h1
  · show fits (udL r.2.2) (udL l.2.2) = true
    rw [fits_flip]; exact h2
  · rw [fits_flip]; exact h3
  · rw [joinC_flip (fits_noMarks h3)]; exact hW _ b
  · rw [joinC_flip (fits_noMarks h3), upC_flip _ (joinC_lt _ _) _ hm]; exact hW _ d

theorem upC_mod {c : ℕ} (h : c < 64) (m : ℕ) : upC c m % 8 = c / 8 := by unfold upC; omega

theorem follows_seen (l r : Three) (e f : Fin 64) : Follows (seen1 l r) (seen2 l r e f) :=
  ⟨upC_mod (joinC_lt _ _) _, upC_mod (joinC_lt _ _) _, upC_mod (joinC_lt _ _) _⟩

theorem chi_udC : ∀ c < 64, (if bitk (udC c) 1 = 1 ∧ bitk (udC c) 4 = 1 then (1 : ℤ) else if bitk (udC c) 1 = 0 ∧ bitk (udC c) 4 = 0 then -1 else 0) =
    (if bitk c 1 = 1 ∧ bitk c 4 = 1 then 1 else if bitk c 1 = 0 ∧ bitk c 4 = 0 then -1 else 0) := by decide +kernel

/-! ### The folded certificate -/

/-- **Density of every oscillator from a certificate folded by the vertical flip.**  `R k q`: the stored pairs, the lower row pair read upside
down; `h`: their potential, the same for `(k, q)` and `(q, k)`. -/
theorem density_of_folded_certificate {σ : Type*} [Finite σ] (T : STab σ (Fin 64)) (Win : ℕ × ℕ × ℕ → Bool)
    {P : σ → Fin 64 → Fin 64 → Prop} (hP : T.Good noMarks P) {last : σ → Three} (hl : T.Remembers noMarks last)
    (m : σ → σ) (hm : ∀ k, m (m k) = k) (hs0 : m T.s0 = T.s0)
    (hstep : ∀ k g, T.step (m k) (udL g) = (T.step k g).map m) (hrule : ∀ k g g', T.rule (m k) (udL g) (udL g') = (T.rule k g g').map m)
    (hφ : ∀ k g, T.φ (m k) (udL g) = -T.φ k g) (hψ : ∀ k g g', T.ψ (m k) (udL g) (udL g') = -T.ψ k g g')
    (hlast : ∀ k, last (m k) = udT (last k)) (hW : ∀ w, Win w = true → Win (udW w) = true)
    (f : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ → ℝ) (Θ : ℕ × ℕ × ℕ → ℝ) (η : ℝ)
    (hf : ∀ w w', Win w = true → Win w' = true → Follows w w' → ∑ s : Bool × Bool × Bool, f (mv3 s w) (mv3 s w') = 0)
    (hff : ∀ w w', Win w = true → Win w' = true → Follows w w' → f (udW w) (udW w') = f w w') (hΘ : ∀ w, Win w = true → Θ (udW w) = Θ w)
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
        payAt f Θ (seen1 (last k) (udT (last q))) (seen2 (last k) (udT (last q)) e (udL e')) - η + h k' q' + T.φ k e + T.φ q e' ≤ h k q)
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
  refine density_of_marked_certificate T Win hP hl (fun k q => R k (m q) ∨ R (m q) k) (fun k q => h k (m q)) ⟨?_, ?_⟩ f Θ η hf hq0 hq1 hq2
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
    obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, w1⟩, _⟩, w2⟩, _⟩ := hsh'
    rcases hV with hR | hR
    · obtain ⟨r1, r2⟩ := hread k (m q) k' (m q') e (udL e') hR (by rw [udL_udL, ← hlast']; exact hsh) hk hq'
      refine ⟨r1, ?_⟩
      rw [udL_udL, ← hlast', hφ] at r2
      linarith
    · have hsh2 := showsOK_flip hW hsh
      rw [← hlast] at hsh2
      obtain ⟨r1, r2⟩ := hread (m q) k (m q') k' (udL e') e hR hsh2 hq' hk
      refine ⟨r1.symm, ?_⟩
      rw [hlast, seen1_flip h0 h1 h2, seen2_flip h0 h1 h2 h3, payF _ _ (joinC_lt _ _) w1 w2 (follows_seen _ _ _ _), hφ, hh (m q') k', hh (m q) k] at r2
      linarith

end StripRegular
