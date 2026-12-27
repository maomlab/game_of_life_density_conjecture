import GolDensity.StripMarked

/-!
# Tables with steps that read nothing (2026-12-27, ROADMAP P.4)

A marked certificate (`docs/marked_strips.md`) runs a table over the word of every row pair.  Some of its steps read no letter: before a
letter is read, a `rule` that sees this letter and the next one may move the state.  The run is a function of the word alone, so the two
strips that contain a row pair see the same run, and the potential of the upper pair of one is the potential of the lower pair of the
other.  This file turns

* a table whose rule leads every word on (`Good`),
* potentials `H` of pairs of states, with one inequality for every silent step and one for every letter read (`Rows`)

into the density bound for every oscillator (`density_of_silent_table`).  Nothing is said here about how the inequalities are checked.
-/

open Finset

namespace StripRegular

/-- A table that reads the word of a row pair.  `rule k g g'`: the step without reading at the state `k` when `g` is the next letter and
`g'` the one after it, or `none`: read.  At most `fuel` of them are made between two letters.  `φ`: the weights of the letters read, `ψ`: of
the silent steps, by the state and the two letters that the rule sees. -/
structure STab (σ Γ : Type*) where
  s0 : σ
  step : σ → Γ → Option σ
  rule : σ → Γ → Γ → Option σ
  fuel : ℕ
  φ : σ → Γ → ℝ
  ψ : σ → Γ → Γ → ℝ

namespace STab

variable {σ Γ : Type*} (T : STab σ Γ)

/-- The state from which the next letter is read. -/
def norm : ℕ → σ → Γ → Γ → σ
  | 0, k, _, _ => k
  | m + 1, k, g, g' => match T.rule k g g' with
    | none => k
    | some t => norm m t g g'

/-- The weight of the silent steps before the next letter. -/
noncomputable def cost : ℕ → σ → Γ → Γ → ℝ
  | 0, _, _, _ => 0
  | m + 1, k, g, g' => match T.rule k g g' with
    | none => 0
    | some t => T.ψ k g g' + cost m t g g'

/-- The state after `n` letters of the word `w` (before the silent steps that follow). -/
def run (w : ℕ → Γ) : ℕ → σ
  | 0 => T.s0
  | n + 1 => (T.step (T.norm T.fuel (run w n) (w n) (w (n + 1))) (w n)).getD T.s0

/-- The state that reads the letter `n`. -/
def pre (w : ℕ → Γ) (n : ℕ) : σ := T.norm T.fuel (T.run w n) (w n) (w (n + 1))

/-- The weight of the letter `n` with the silent steps before it. -/
noncomputable def inc (w : ℕ → Γ) (n : ℕ) : ℝ := T.cost T.fuel (T.run w n) (w n) (w (n + 1)) + T.φ (T.pre w n) (w n)

theorem abs_cost_le {B : ℝ} (hψ : ∀ k g g', |T.ψ k g g'| ≤ B) (g g' : Γ) : ∀ m k, |T.cost m k g g'| ≤ m * B
  | 0, k => by simp [cost]
  | m + 1, k => by
    have hB : 0 ≤ B := le_trans (abs_nonneg _) (hψ k g g')
    unfold cost
    cases T.rule k g g' with
    | none => simp only [abs_zero]; positivity
    | some t =>
      have h1 := abs_cost_le hψ g g' m t
      have h2 := abs_add_le (T.ψ k g g') (T.cost m t g g')
      push_cast
      linarith [hψ k g g']

theorem abs_inc_le {B : ℝ} (hφ : ∀ k g, |T.φ k g| ≤ B) (hψ : ∀ k g g', |T.ψ k g g'| ≤ B) (w : ℕ → Γ) (n : ℕ) :
    |T.inc w n| ≤ (T.fuel + 1) * B := by
  unfold inc
  have h1 := T.abs_cost_le hψ (w n) (w (n + 1)) T.fuel (T.run w n)
  have h2 := abs_add_le (T.cost T.fuel (T.run w n) (w n) (w (n + 1))) (T.φ (T.pre w n) (w n))
  linarith [hφ (T.pre w n) (w n)]

/-- The rule leads every word on: `P k g g'` holds at the start for all first letters (`fst g`: the first letter forgets its marks), and where it holds, the letter `g` is read and `P` holds
again whatever comes after `g'`. -/
structure Good (fst : Γ → Γ) (P : σ → Γ → Γ → Prop) : Prop where
  start : ∀ g g', P T.s0 (fst g) g'
  next : ∀ k g g', P k g g' → ∃ t, T.step (T.norm T.fuel k g g') g = some t ∧ ∀ g'', P t g' g''

variable {T}

theorem Good.run {fst : Γ → Γ} {P : σ → Γ → Γ → Prop} (h : T.Good fst P) (w : ℕ → Γ) (hw : fst (w 0) = w 0) :
    ∀ n, P (T.run w n) (w n) (w (n + 1))
  | 0 => by rw [← hw]; exact h.start _ _
  | n + 1 => by
    obtain ⟨t, ht, hP⟩ := h.next _ _ _ (h.run w hw n)
    show P ((T.step _ _).getD T.s0) _ _
    rw [ht]
    exact hP _

theorem Good.step {fst : Γ → Γ} {P : σ → Γ → Γ → Prop} (h : T.Good fst P) (w : ℕ → Γ) (hw : fst (w 0) = w 0) (n : ℕ) :
    T.step (T.pre w n) (w n) = some (T.run w (n + 1)) := by
  obtain ⟨t, ht, _⟩ := h.next _ _ _ (h.run w hw n)
  show T.step (T.norm _ _ _ _) _ = some ((T.step _ _).getD T.s0)
  rw [ht]; rfl

/-! ### What a state remembers -/

/-- `last k`: the last three letters read, the newest in the last place; of the oldest only `fst` is known (a state forgets its marks). -/
structure Remembers (T : STab σ Γ) (fst : Γ → Γ) (last : σ → Γ × Γ × Γ) : Prop where
  read : ∀ k g t, T.step k g = some t → last t = (fst (last k).2.1, (last k).2.2, g)
  silent : ∀ k g g' t, T.rule k g g' = some t → last t = last k

theorem Remembers.norm {fst : Γ → Γ} {last : σ → Γ × Γ × Γ} (h : T.Remembers fst last) (g g' : Γ) :
    ∀ m k, last (T.norm m k g g') = last k
  | 0, k => rfl
  | m + 1, k => by
    unfold STab.norm
    cases hr : T.rule k g g' with
    | none => rfl
    | some t => exact (h.norm g g' m t).trans (h.silent k g g' t hr)

theorem Remembers.run {fst : Γ → Γ} {last : σ → Γ × Γ × Γ} (h : T.Remembers fst last) {P : σ → Γ → Γ → Prop} (hP : T.Good fst P) (w : ℕ → Γ)
    (hw : fst (w 0) = w 0) (n : ℕ) : last (T.run w (n + 3)) = (fst (w n), w (n + 1), w (n + 2)) := by
  have e : ∀ m, last (T.run w (m + 1)) = (fst (last (T.run w m)).2.1, (last (T.run w m)).2.2, w m) := by
    intro m
    rw [h.read _ _ _ (hP.step w hw m), STab.pre, h.norm]
  rw [e (n + 2), e (n + 1), e n]

/-! ### The inequalities -/

/-- The silent steps: `V` is closed under them, for the upper pair and for the lower pair, and `H` pays for them. -/
structure SilentRows (T : STab σ Γ) (V : σ → σ → Prop) (H : σ → σ → ℝ) : Prop where
  top : ∀ k q g g' t, V k q → T.rule k g g' = some t → V t q ∧ H t q + T.ψ k g g' ≤ H k q
  bot : ∀ k q g g' t, V k q → T.rule q g g' = some t → V k t ∧ H k t ≤ H k q + T.ψ q g g'

theorem SilentRows.norm_top {V : σ → σ → Prop} {H : σ → σ → ℝ} (h : T.SilentRows V H) (q : σ) (g g' : Γ) :
    ∀ m k, V k q → V (T.norm m k g g') q ∧ H (T.norm m k g g') q + T.cost m k g g' ≤ H k q
  | 0, k, hV => ⟨hV, by simp [STab.norm, STab.cost]⟩
  | m + 1, k, hV => by
    unfold STab.norm STab.cost
    cases hr : T.rule k g g' with
    | none => exact ⟨hV, by simp⟩
    | some t =>
      obtain ⟨h1, h2⟩ := h.top k q g g' t hV hr
      obtain ⟨h3, h4⟩ := h.norm_top q g g' m t h1
      exact ⟨h3, by dsimp only; linarith⟩

theorem SilentRows.norm_bot {V : σ → σ → Prop} {H : σ → σ → ℝ} (h : T.SilentRows V H) (k : σ) (g g' : Γ) :
    ∀ m q, V k q → V k (T.norm m q g g') ∧ H k (T.norm m q g g') ≤ H k q + T.cost m q g g'
  | 0, q, hV => ⟨hV, by simp [STab.norm, STab.cost]⟩
  | m + 1, q, hV => by
    unfold STab.norm STab.cost
    cases hr : T.rule q g g' with
    | none => exact ⟨hV, by simp⟩
    | some t =>
      obtain ⟨h1, h2⟩ := h.bot k q g g' t hV hr
      obtain ⟨h3, h4⟩ := h.norm_bot k g g' m t h1
      exact ⟨h3, by dsimp only; linarith⟩

end STab

/-! ### The density -/

/-- The word that the run of the row pair `i` reads from column `a` on: the letters `L y i a, L y i (a + 1), …`, the first of them changed
by `fst` (it may forget what lies to the left of the strip). -/
def wordFrom {Γ : Type*} (L : Config → ℤ → ℤ → Γ) (fst : Γ → Γ) (y : Config) (a i : ℤ) (n : ℕ) : Γ :=
  if n = 0 then fst (L y i a) else L y i (a + n)

/-- **Density of every oscillator from a table with silent steps.**  `L y i j`: the letter of the row pair `(i - 1, i)` of `y` at column
`j`.  A strip that has read the columns up to `j + 1` pays the excess and the cell term `c` of its middle cell in column `j` when it
reads column `j + 2`. -/
theorem density_of_silent_table {σ Γ : Type*} (T : STab σ Γ) (L : Config → ℤ → ℤ → Γ) (fst : Γ → Γ) (hfst : ∀ g, fst (fst g) = fst g)
    {P : σ → Γ → Γ → Prop} (hP : T.Good fst P) {last : σ → Γ × Γ × Γ} (hl : T.Remembers fst last)
    (V : σ → σ → Prop) (H : σ → σ → ℝ) (hs : T.SilentRows V H)
    (p : ℕ) (hp : 0 < p) (x : Config) (hx : life^[p] x = x) (c : Config → ℤ × ℤ → ℝ)
    (hc : ∀ v n, ∑ t ∈ range p, ∑ s : Bool × Bool × Bool, ∑ u ∈ _root_.box (lcorner s v n) n, c (life^[t] x ∘ lmap s) u = 0)
    (η B M : ℝ) (hφ : ∀ k g, |T.φ k g| ≤ B) (hψ : ∀ k g g', |T.ψ k g g'| ≤ B) (hH : ∀ k q, |H k q| ≤ M)
    (hf : ∀ t s u, (StripBound.excess (life^[t] x ∘ lmap s) u : ℝ) + c (life^[t] x ∘ lmap s) u ≤ B)
    (hstart : ∀ t s a i, V (T.run (wordFrom L fst (life^[t] x ∘ lmap s) a i) 3) (T.run (wordFrom L fst (life^[t] x ∘ lmap s) a (i + 1)) 3))
    (hread : ∀ t s j i k q k' q', V k q →
      fst (last k).1 = fst (L (life^[t] x ∘ lmap s) i (j - 1)) →
      (last k).2 = (L (life^[t] x ∘ lmap s) i j, L (life^[t] x ∘ lmap s) i (j + 1)) →
      fst (last q).1 = fst (L (life^[t] x ∘ lmap s) (i + 1) (j - 1)) →
      (last q).2 = (L (life^[t] x ∘ lmap s) (i + 1) j, L (life^[t] x ∘ lmap s) (i + 1) (j + 1)) →
      T.step k (L (life^[t] x ∘ lmap s) i (j + 2)) = some k' → T.step q (L (life^[t] x ∘ lmap s) (i + 1) (j + 2)) = some q' →
      V k' q' ∧ (StripBound.excess (life^[t] x ∘ lmap s) (j, i) : ℝ) + c (life^[t] x ∘ lmap s) (j, i) - η + H k' q' ≤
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
      (StripBound.excess (life^[t] x ∘ lmap s) (a + ((m + 1 : ℕ) : ℤ), i) : ℝ) + c (life^[t] x ∘ lmap s) (a + ((m + 1 : ℕ) : ℤ), i) - η ≤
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
  refine density_of_steps p hp x hx c hc η B' M 1
    (fun y a i n => ∑ j ∈ range n, T.inc (w y a i) (j + 2))
    (fun y a i n => H (T.run (w y a i) (n + 2)) (T.run (w y a (i + 1)) (n + 2)))
    (fun y a i n => ?_) (fun y a i n => hH _ _) (fun t s u => (hf t s u).trans hBB) (fun t s a i n hn => ?_)
  · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => T.abs_inc_le hφ hψ (w y a i) (j + 2)).trans ?_)
    simp [hB']
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h := (one t s a i m (hV t s a i m)).2
    simp only [sum_range_succ, add_sub_cancel_left]
    exact h

end StripRegular
