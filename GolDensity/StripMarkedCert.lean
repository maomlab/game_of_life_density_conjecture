import GolDensity.StripSilent

/-!
# Marked certificates over letters (2026-12-27, ROADMAP P.4)

`density_of_silent_table` with hypotheses about finitely many letters instead of configurations.  A letter of the row pair `(i - 1, i)` at
column `j` is a number below 64: the cells of `y` and `life y` at the two rows (`pairCode`), and the marks of the two cells of column
`j - 1`, a mark being a cell where `life (life y)` differs from `y`.  From the last three letters of the two row pairs of a strip and the two
letters read next, the strip knows `y` and `life y` on four columns and `life (life y)` on three.  `showsOK` is a test that every
configuration passes whose windows lie in a set `Win`: the two row pairs agree on the row they share, and the windows of `(y, life y)` and of
`(life y, life (life y))` are in `Win`.  All windows of pairs `(y, life y)`: `allWin`.
-/

open Finset

namespace StripRegular

/-! ### Letters with marks -/

/-- The cells where the third generation differs from the first. -/
def mark (y : Config) (u : ℤ × ℤ) : Bool := xor (life (life y) u) (y u)

/-- The letter of the row pair `(i - 1, i)` at column `j`. -/
def markLetter (y : Config) (i j : ℤ) : Fin 64 :=
  ⟨(pairCode y j i : ℕ) + 16 * b2n (mark y (j - 1, i - 1)) + 32 * b2n (mark y (j - 1, i)), by
    have := (pairCode y j i).isLt; have := b2n_le (mark y (j - 1, i - 1)); have := b2n_le (mark y (j - 1, i)); omega⟩

/-- The first letter of a strip forgets the marks of the column to its left. -/
def noMarks (g : Fin 64) : Fin 64 := ⟨(g : ℕ) % 16, by omega⟩

/-- The column letter of `(y, life y)` from the letters of the upper and the lower row pair. -/
def joinC (e f : ℕ) : ℕ := e % 4 + 4 * (f / 2 % 2) + 8 * (e / 4 % 4) + 32 * (f / 8 % 2)

/-- The marks of the column before, from the same letters. -/
def joinM (e f : ℕ) : ℕ := e / 16 % 4 + 4 * (f / 32 % 2)

/-- The column letter of `(life y, life (life y))` from that of `(y, life y)` and the marks. -/
def upC (c m : ℕ) : ℕ := c / 8 + 8 * Nat.xor (c % 8) m

/-- The two letters agree on the row that the row pairs share. -/
def fits (e f : ℕ) : Bool := Nat.beq (e / 2 % 2) (f % 2) && Nat.beq (e / 8 % 2) (f / 4 % 2) && Nat.beq (e / 32 % 2) (f / 16 % 2)

theorem joinC_letter (y : Config) (i j : ℤ) : joinC (markLetter y i j) (markLetter y (i + 1) j) = colCode y j i := by
  have h : ∀ b : Bool, b2n b ≤ 1 := b2n_le
  have e : i + 1 - 1 = i := by ring
  show joinC (b2n (y (j, i - 1)) + 2 * b2n (y (j, i)) + 4 * b2n (life y (j, i - 1)) + 8 * b2n (life y (j, i)) + 16 * _ + 32 * _)
      (b2n (y (j, i + 1 - 1)) + 2 * b2n (y (j, i + 1)) + 4 * b2n (life y (j, i + 1 - 1)) + 8 * b2n (life y (j, i + 1)) + 16 * _ + 32 * _) =
    b2n (y (j, i - 1)) + 2 * b2n (y (j, i)) + 4 * b2n (y (j, i + 1)) +
      8 * b2n (life y (j, i - 1)) + 16 * b2n (life y (j, i)) + 32 * b2n (life y (j, i + 1))
  rw [e]
  unfold joinC
  have := h (y (j, i - 1)); have := h (y (j, i)); have := h (y (j, i + 1))
  have := h (life y (j, i - 1)); have := h (life y (j, i)); have := h (life y (j, i + 1))
  have := h (mark y (j - 1, i - 1)); have := h (mark y (j - 1, i)); have := h (mark y (j - 1, i + 1))
  omega

theorem joinC_noMarks (e f : Fin 64) : joinC (noMarks e) (noMarks f) = joinC e f := by
  have := e.isLt; have := f.isLt
  unfold joinC noMarks; dsimp only; omega

theorem joinM_letter (y : Config) (i j : ℤ) : joinM (markLetter y i (j + 1)) (markLetter y (i + 1) (j + 1)) =
    b2n (mark y (j, i - 1)) + 2 * b2n (mark y (j, i)) + 4 * b2n (mark y (j, i + 1)) := by
  have e : i + 1 - 1 = i := by ring
  have e2 : j + 1 - 1 = j := by ring
  have h1 := (pairCode y (j + 1) i).isLt
  have h2 := (pairCode y (j + 1) (i + 1)).isLt
  show joinM ((pairCode y (j + 1) i : ℕ) + 16 * b2n (mark y (j + 1 - 1, i - 1)) + 32 * b2n (mark y (j + 1 - 1, i)))
      ((pairCode y (j + 1) (i + 1) : ℕ) + 16 * b2n (mark y (j + 1 - 1, i + 1 - 1)) + 32 * b2n (mark y (j + 1 - 1, i + 1))) = _
  rw [e, e2]
  unfold joinM
  have := b2n_le (mark y (j, i - 1)); have := b2n_le (mark y (j, i)); have := b2n_le (mark y (j, i + 1))
  omega

theorem xor_bits : ∀ a b c a' b' c' : Bool, Nat.xor (b2n a + 2 * b2n b + 4 * b2n c)
    (b2n (xor a' a) + 2 * b2n (xor b' b) + 4 * b2n (xor c' c)) = b2n a' + 2 * b2n b' + 4 * b2n c' := by decide

theorem upC_letter (y : Config) (i j : ℤ) :
    upC (colCode y j i) (joinM (markLetter y i (j + 1)) (markLetter y (i + 1) (j + 1))) = colCode (life y) j i := by
  have h : ∀ b : Bool, b2n b ≤ 1 := b2n_le
  have hx := xor_bits (y (j, i - 1)) (y (j, i)) (y (j, i + 1)) (life (life y) (j, i - 1)) (life (life y) (j, i)) (life (life y) (j, i + 1))
  have h8 : (colCode y j i : ℕ) % 8 = b2n (y (j, i - 1)) + 2 * b2n (y (j, i)) + 4 * b2n (y (j, i + 1)) := by
    show (b2n (y (j, i - 1)) + 2 * b2n (y (j, i)) + 4 * b2n (y (j, i + 1)) +
      8 * b2n (life y (j, i - 1)) + 16 * b2n (life y (j, i)) + 32 * b2n (life y (j, i + 1))) % 8 = _
    have := h (y (j, i - 1)); have := h (y (j, i)); have := h (y (j, i + 1))
    omega
  rw [joinM_letter, upC, h8]
  show _ + 8 * Nat.xor _ (b2n (xor _ _) + 2 * b2n (xor _ _) + 4 * b2n (xor _ _)) = _
  rw [hx, ← colCode_life]
  show (b2n (life y (j, i - 1)) + 2 * b2n (life y (j, i)) + 4 * b2n (life y (j, i + 1)) +
      8 * b2n (life (life y) (j, i - 1)) + 16 * b2n (life (life y) (j, i)) + 32 * b2n (life (life y) (j, i + 1))) % 8 + _ =
    b2n (life y (j, i - 1)) + 2 * b2n (life y (j, i)) + 4 * b2n (life y (j, i + 1)) +
      8 * b2n (life (life y) (j, i - 1)) + 16 * b2n (life (life y) (j, i)) + 32 * b2n (life (life y) (j, i + 1))
  have := h (life y (j, i - 1)); have := h (life y (j, i)); have := h (life y (j, i + 1))
  omega

theorem fits_letter (y : Config) (i j : ℤ) : fits (markLetter y i j) (markLetter y (i + 1) j) = true := by
  have h : ∀ b : Bool, b2n b ≤ 1 := b2n_le
  have e : i + 1 - 1 = i := by ring
  show fits (b2n (y (j, i - 1)) + 2 * b2n (y (j, i)) + 4 * b2n (life y (j, i - 1)) + 8 * b2n (life y (j, i)) +
        16 * b2n (mark y (j - 1, i - 1)) + 32 * b2n (mark y (j - 1, i)))
      (b2n (y (j, i + 1 - 1)) + 2 * b2n (y (j, i + 1)) + 4 * b2n (life y (j, i + 1 - 1)) + 8 * b2n (life y (j, i + 1)) +
        16 * b2n (mark y (j - 1, i + 1 - 1)) + 32 * b2n (mark y (j - 1, i + 1))) = true
  rw [e]
  unfold fits
  simp only [Bool.and_eq_true, Nat.beq_eq]
  have := h (y (j, i - 1)); have := h (y (j, i)); have := h (y (j, i + 1))
  have := h (life y (j, i - 1)); have := h (life y (j, i)); have := h (life y (j, i + 1))
  have := h (mark y (j - 1, i - 1)); have := h (mark y (j - 1, i)); have := h (mark y (j - 1, i + 1))
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega

/-! ### What a strip knows -/

abbrev Three := Fin 64 × Fin 64 × Fin 64

/-- The window of `(y, life y)` on the last three columns, from the last three letters of the two row pairs. -/
def seen1 (l r : Three) : ℕ × ℕ × ℕ := (joinC l.1 r.1, joinC l.2.1 r.2.1, joinC l.2.2 r.2.2)

/-- The window of `(life y, life (life y))` on the same columns; its last marks come with the next letters `e`, `f`. -/
def seen2 (l r : Three) (e f : Fin 64) : ℕ × ℕ × ℕ :=
  (upC (joinC l.1 r.1) (joinM l.2.1 r.2.1), upC (joinC l.2.1 r.2.1) (joinM l.2.2 r.2.2), upC (joinC l.2.2 r.2.2) (joinM e f))

/-- The windows that a pair `(y, life y)` can show, as far as nine cells tell. -/
def allWin (w : ℕ × ℕ × ℕ) : Bool := admOKAll w.1 w.2.1 w.2.2

/-- The test that every configuration with windows in `Win` passes (`showsOK_config`). -/
def showsOK (Win : ℕ × ℕ × ℕ → Bool) (l r : Three) (e f : Fin 64) : Bool :=
  fits (noMarks l.1) (noMarks r.1) && fits l.2.1 r.2.1 && fits l.2.2 r.2.2 && fits e f &&
  Win (seen1 l r) && Win ((seen1 l r).2.1, (seen1 l r).2.2, joinC e f) && Win (seen2 l r e f) &&
  (List.range 8).any fun m => Win ((seen2 l r e f).2.1, (seen2 l r e f).2.2, upC (joinC e f) m)

/-- The same for the first three letters. -/
def startsOK (Win : ℕ × ℕ × ℕ → Bool) (l r : Three) : Bool :=
  fits (noMarks l.1) (noMarks r.1) && fits l.2.1 r.2.1 && fits l.2.2 r.2.2 && Win (seen1 l r)

theorem allWin_config (y : Config) (u : ℤ × ℤ) : allWin (W3 y u) = true := by
  have h := winOK_admAll y u.1 u.2
  rw [List.contains_iff_mem] at h
  exact (List.mem_filter.mp h).2

theorem fits_noMarks {e f : Fin 64} (h : fits e f = true) : fits (noMarks e) (noMarks f) = true := by
  have := e.isLt; have := f.isLt
  unfold fits noMarks at *
  simp only [Bool.and_eq_true, Nat.beq_eq] at *
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega

theorem joinC_of_noMarks {e f e' f' : Fin 64} (h : noMarks e = noMarks e') (h' : noMarks f = noMarks f') : joinC e f = joinC e' f' := by
  rw [← joinC_noMarks e f, h, h', joinC_noMarks]

section config

variable {y : Config} {i j : ℤ} {l r : Three} {Win : ℕ × ℕ × ℕ → Bool}
  (h1 : noMarks l.1 = noMarks (markLetter y i (j - 1))) (h2 : l.2 = (markLetter y i j, markLetter y i (j + 1)))
  (h3 : noMarks r.1 = noMarks (markLetter y (i + 1) (j - 1))) (h4 : r.2 = (markLetter y (i + 1) j, markLetter y (i + 1) (j + 1)))

include h1 h2 h3 h4

theorem seen1_config : seen1 l r = W3 y (j, i) := by
  unfold seen1 W3
  rw [joinC_of_noMarks h1 h3, h2, h4, joinC_letter, joinC_letter, joinC_letter]

theorem seen2_config : seen2 l r (markLetter y i (j + 2)) (markLetter y (i + 1) (j + 2)) = W3 (life y) (j, i) := by
  have u0 := upC_letter y i (j - 1); have u1 := upC_letter y i j; have u2 := upC_letter y i (j + 1)
  rw [show j - 1 + 1 = j by ring] at u0
  rw [show j + 1 + 1 = j + 2 by ring] at u2
  unfold seen2 W3
  rw [joinC_of_noMarks h1 h3, h2, h4, joinC_letter, joinC_letter, joinC_letter]
  rw [u0, u1, u2]

theorem startsOK_config (hw : ∀ u, Win (W3 y u) = true) : startsOK Win l r = true := by
  have a := hw (j, i)
  unfold startsOK
  rw [seen1_config h1 h2 h3 h4, h1, h3, h2, h4]
  simp only [fits_letter, fits_noMarks (fits_letter y i (j - 1)), a, Bool.and_self]

theorem showsOK_config (hw : ∀ u, Win (W3 y u) = true) (hw' : ∀ u, Win (W3 (life y) u) = true) :
    showsOK Win l r (markLetter y i (j + 2)) (markLetter y (i + 1) (j + 2)) = true := by
  have a := hw (j, i)
  have b := hw (j + 1, i)
  have c := hw' (j, i)
  have d := hw' (j + 1, i)
  unfold W3 at a b c d
  dsimp only at a b c d
  rw [show j + 1 - 1 = j by ring, show j + 1 + 1 = j + 2 by ring] at b d
  have u3 := upC_letter y i (j + 2)
  unfold showsOK
  rw [seen1_config h1 h2 h3 h4, seen2_config h1 h2 h3 h4, h1, h3, h2, h4]
  simp only [fits_letter, fits_noMarks (fits_letter y i (j - 1)), W3, a, b, c, joinC_letter, Bool.true_and, List.any_eq_true, List.mem_range]
  refine ⟨_, ?_, by rw [u3]; exact d⟩
  rw [joinM_letter]
  have h : ∀ b : Bool, b2n b ≤ 1 := b2n_le
  have := h (mark y (j + 2, i - 1)); have := h (mark y (j + 2, i)); have := h (mark y (j + 2, i + 1))
  omega

end config

/-! ### The certificate -/

/-- What a strip pays at a cell with the windows `w` of `(y, life y)` and `w'` of `(life y, life (life y))`: the excess, a block term `f`
and a tie in time. -/
noncomputable def payAt (f : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ → ℝ) (Θ : ℕ × ℕ × ℕ → ℝ) (w w' : ℕ × ℕ × ℕ) : ℝ :=
  ((if bitk w.2.1 1 = 1 ∧ bitk w.2.1 4 = 1 then 1 else if bitk w.2.1 1 = 0 ∧ bitk w.2.1 4 = 0 then -1 else 0 : ℤ) : ℝ) +
    (f w w' + (Θ w - Θ w'))

/-- `w'` starts with the generation with which `w` ends. -/
def Follows (w w' : ℕ × ℕ × ℕ) : Prop := w'.1 % 8 = w.1 / 8 ∧ w'.2.1 % 8 = w.2.1 / 8 ∧ w'.2.2 % 8 = w.2.2 / 8

theorem follows_W3 (y : Config) (u : ℤ × ℤ) : Follows (W3 y u) (W3 (life y) u) := ⟨colCode_life y _ _, colCode_life y _ _, colCode_life y _ _⟩

theorem comp_lmap_id (y : Config) : y ∘ lmap (false, false, false) = y := by
  funext u; simp [lmap]

/-- **Density of every oscillator from a marked certificate over letters.**  `T`: the table with its rule and potentials; `V`: a set of
pairs of states; `H`: potentials of the pairs; `f`: a term of the blocks of three generations with sum 0 over the eight images; `Θ`: a tie
in time; `Win`: a set of windows that contains those of all images of all generations (`allWin` always does).  The hypotheses about the
certificate are about finitely many states, letters and windows. -/
theorem density_of_marked_certificate {σ : Type*} [Finite σ] (T : STab σ (Fin 64)) (Win : ℕ × ℕ × ℕ → Bool)
    {P : σ → Fin 64 → Fin 64 → Prop} (hP : T.Good noMarks P) {last : σ → Three} (hl : T.Remembers noMarks last)
    (V : σ → σ → Prop) (H : σ → σ → ℝ) (hs : T.SilentRows V H)
    (f : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ → ℝ) (Θ : ℕ × ℕ × ℕ → ℝ) (η : ℝ)
    (hf : ∀ w w', Win w = true → Win w' = true → Follows w w' → ∑ s : Bool × Bool × Bool, f (mv3 s w) (mv3 s w') = 0)
    (hq0 : ∀ g g', T.rule T.s0 g g' = none) (hq1 : ∀ e k, T.step T.s0 e = some k → ∀ g g', T.rule k g g' = none)
    (hq2 : ∀ e e' k k', T.step T.s0 e = some k → T.step k e' = some k' → ∀ g g', T.rule k' g g' = none)
    (hstart : ∀ (e e' : Three) (k1 k2 k3 q1 q2 q3 : σ), startsOK Win e e' = true →
      T.step T.s0 (noMarks e.1) = some k1 → T.step k1 e.2.1 = some k2 → T.step k2 e.2.2 = some k3 →
      T.step T.s0 (noMarks e'.1) = some q1 → T.step q1 e'.2.1 = some q2 → T.step q2 e'.2.2 = some q3 → V k3 q3)
    (hread : ∀ k q k' q' e e', V k q → showsOK Win (last k) (last q) e e' = true → T.step k e = some k' → T.step q e' = some q' →
      V k' q' ∧ payAt f Θ (seen1 (last k) (last q)) (seen2 (last k) (last q) e e') - η + H k' q' ≤ H k q + T.φ q e' - T.φ k e)
    (p : ℕ) (hp : 0 < p) (x : Config) (hx : life^[p] x = x) (hwin : ∀ t s u, Win (W3 (life^[t] x ∘ lmap s) u) = true) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ, phaseAvgDensity x p v n ≤ 1 / 2 + η / 2 + ε := by
  classical
  -- bounds exist because everything is finite
  obtain ⟨B1, hB1⟩ := Finite.exists_le (fun z : σ × Fin 64 => |T.φ z.1 z.2|)
  obtain ⟨B2, hB2⟩ := Finite.exists_le (fun z : σ × Fin 64 × Fin 64 => |T.ψ z.1 z.2.1 z.2.2|)
  obtain ⟨M, hM⟩ := Finite.exists_le (fun z : σ × σ => |H z.1 z.2|)
  obtain ⟨B3', hB3⟩ := Finite.exists_le (fun z : Three × Three => |payAt f Θ (z.1.1, z.1.2.1, z.1.2.2) (z.2.1, z.2.2.1, z.2.2.2)|)
  set c : Config → ℤ × ℤ → ℝ := fun y u => f (W3 y u) (W3 (life y) u) + timeObs (fun z q => Θ (W3 z q)) y u with hc
  have pay : ∀ y (j i : ℤ), (StripBound.excess y (j, i) : ℝ) + c y (j, i) = payAt f Θ (W3 y (j, i)) (W3 (life y) (j, i)) := by
    intro y j i
    rw [← chi64_colCode]
    rfl
  have hc0 : ∀ v n, ∑ t ∈ range p, ∑ s : Bool × Bool × Bool, ∑ u ∈ _root_.box (lcorner s v n) n, c (life^[t] x ∘ lmap s) u = 0 := by
    refine sum_blockterm_images (fun y u => f (W3 y u) (W3 (life y) u)) (fun z q => Θ (W3 z q)) p x (fun t q => ?_) hx
    have w1 := hwin t (false, false, false) q
    have w2 := hwin (t + 1) (false, false, false) q
    rw [comp_lmap_id] at w1 w2
    rw [Function.iterate_succ_apply'] at w2
    have := hf _ _ w1 w2 (follows_W3 _ q)
    simpa only [life_lmap, W3_lmap, lmap_linv] using this
  refine density_of_silent_table T (fun y i j => markLetter y i j) noMarks (fun g => Fin.ext (Nat.mod_mod _ _)) hP hl V H hs p hp x hx c hc0 η
    (max B1 (max B2 B3')) M (fun k g => (hB1 (k, g)).trans (le_max_left _ _))
    (fun k g g' => (hB2 (k, g, g')).trans ((le_max_left _ _).trans (le_max_right _ _))) (fun k q => hM (k, q)) (fun t s u => ?_) (fun t s a i => ?_)
    (fun t s j i k q k' q' hV h1 h2 h3 h4 hk hq => ?_)
  · obtain ⟨j, i⟩ := u
    rw [pay]
    set y := life^[t] x ∘ lmap s
    exact (le_abs_self _).trans ((hB3 ((colCode y (j - 1) i, colCode y j i, colCode y (j + 1) i),
      (colCode (life y) (j - 1) i, colCode (life y) j i, colCode (life y) (j + 1) i))).trans ((le_max_right _ _).trans (le_max_right _ _)))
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
    rw [seen1_config h1 h2 h3 h4, seen2_config h1 h2 h3 h4, ← pay] at v2
    exact v2

end StripRegular
