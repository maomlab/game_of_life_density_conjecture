import GolDensity.StripMarkedFold
import GolDensity.StripCheck3

/-!
# The numbered marked certificate (2026-12-27, ROADMAP P.4)

A marked certificate as functions on natural numbers, to be filled from packed tables, and the finite tests that give the hypotheses of
`density_of_folded_certificate`.

Kinds of states (`search/marked_sea.py`, `drop_table`): `0` reads any letter; `1` reads letters with a mark; `2` reads nothing and moves
silently, to a state of kind `1` when a mark comes next and into the sea otherwise; `3` the sea: reads letters without marks, and moves to a
state of kind `4` when the letter after the next has a mark; `4` reads one letter without a mark, a letter with a mark follows; `5` the start.
The entries `48`, `51`, `60` of a state of kind `2` or `3` are its silent steps, not letters.
-/

open Finset

namespace StripRegular

/-- The data.  `tab k g`: `0` for no step, `t + 1` for a step to `t`.  `last k`: the last three letters, six bits each, the newest lowest.
`ud k`: the state upside down.  `vt`, `vb`: the states of the vertex `i`, both with the outer row first.  `wm a b`: the letters `c` of the
windows `(a, b, c)` as a mask. -/
structure MNum where
  K : ℕ
  D : ℕ
  eta : ℤ
  tab : ℕ → ℕ → ℕ
  kind : ℕ → ℕ
  last : ℕ → ℕ
  ud : ℕ → ℕ
  phi : ℕ → ℕ → ℤ
  blk : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ → ℤ
  tie : ℕ × ℕ × ℕ → ℤ
  wm : ℕ → ℕ → ℕ
  nv : ℕ
  vt : ℕ → ℕ
  vb : ℕ → ℕ
  hv : ℕ → ℤ
  sil : ℕ → ℕ → ℕ
  succ : ℕ → List (ℕ × ℕ)

namespace MNum

variable (N : MNum)

/-! ### The table -/

/-- What the letter `g` may do at a state of kind `κ`: `0` nothing; otherwise the mask of the kinds that the step may lead to, plus `64` for
a step that reads nothing. -/
def allow (κ g : ℕ) : ℕ :=
  match κ with
  | 0 => 5
  | 1 => if 16 ≤ g then 5 else 0
  | 2 => if g = 51 then 66 else if g = 60 then 72 else 0
  | 3 => if g < 16 then 13 else if g = 48 then 80 else 0
  | 4 => if g < 16 then 2 else 0
  | 5 => if g < 16 then 1 else 0
  | _ => 0

/-- The last three letters after one more; the oldest forgets its marks. -/
def push (l g : ℕ) : ℕ := g + 64 * (l % 64) + 4096 * (l / 64 % 16)

/-- Three letters upside down. -/
def udLast (l : ℕ) : ℕ := udN (l % 64) + 64 * udN (l / 64 % 64) + 4096 * udN (l / 4096 % 64)

/-- The test of the entry `g` of the state `k`. -/
def entryOK (k g : ℕ) : Bool :=
  if allow (N.kind k) g = 0 then N.tab k g == 0
  else decide (0 < N.tab k g) && decide (N.tab k g - 1 < N.K) && Nat.testBit (allow (N.kind k) g) (N.kind (N.tab k g - 1)) &&
    (N.last (N.tab k g - 1) == if 64 ≤ allow (N.kind k) g then N.last k else push (N.last k) g)

/-- The test that the flip carries the entry `g` of `k` to that of `ud k`. -/
def flipOK (k g : ℕ) : Bool :=
  (N.tab (N.ud k) (udN g) == if N.tab k g = 0 then 0 else N.ud (N.tab k g - 1) + 1) && (N.phi (N.ud k) (udN g) == -N.phi k g)

/-- The test of the state `k`. -/
def stateOK (k : ℕ) : Bool :=
  decide (N.ud k < N.K) && (N.ud (N.ud k) == k) && (N.kind (N.ud k) == N.kind k) && (N.last (N.ud k) == udLast (N.last k)) &&
    decide (N.kind k < 6) && (List.range 64).all fun g => N.entryOK k g && N.flipOK k g

/-- The test of the start: the first two letters lead to states that read any letter. -/
def startOK : Bool :=
  decide (0 < N.K) && (N.kind 0 == 5) && (N.ud 0 == 0) && (List.range 16).all fun g =>
    (N.kind (N.tab 0 g - 1) == 0) && (List.range 64).all fun g' => N.kind (N.tab (N.tab 0 g - 1) g' - 1) == 0

/-- A step to a state, if the entry `g` allows it (`si`: a silent step). -/
def go (hK : 0 < N.K) (k g : ℕ) (si : Bool) : Option (Fin N.K) :=
  if N.tab k g = 0 ∨ (decide (64 ≤ allow (N.kind k) g) != si) then none else some ⟨(N.tab k g - 1) % N.K, Nat.mod_lt _ hK⟩

/-- The silent letter that the rule takes, `0` for none. -/
def quiet (κ g g' : ℕ) : ℕ := if κ = 2 then (if 16 ≤ g then 51 else 60) else if κ = 3 ∧ g < 16 ∧ 16 ≤ g' then 48 else 0

/-- The table as an automaton with silent steps. -/
noncomputable def table (hK : 0 < N.K) : STab (Fin N.K) (Fin 64) where
  s0 := ⟨0, hK⟩
  step := fun k g => N.go hK k g false
  rule := fun k g g' => if quiet (N.kind k) g g' = 0 then none else N.go hK k (quiet (N.kind k) g g') true
  fuel := 2
  φ := fun k g => (N.phi k g : ℝ) / N.D
  ψ := fun k g g' => if quiet (N.kind k) g g' = 0 then 0 else (N.phi k (quiet (N.kind k) g g') : ℝ) / N.D

/-- The letters that a state remembers. -/
def lastT (k : ℕ) : Three :=
  (⟨N.last k / 4096 % 64, by omega⟩, ⟨N.last k / 64 % 64, by omega⟩, ⟨N.last k % 64, by omega⟩)

variable {N}

theorem udN_udN : ∀ g < 64, udN (udN g) = g := by decide +kernel

theorem allow_ud : ∀ κ < 6, ∀ g < 64, allow κ (udN g) = allow κ g := by decide +kernel

/-- What a tested entry gives. -/
theorem entry_spec {k g : ℕ} (h : N.entryOK k g = true) (ha : allow (N.kind k) g ≠ 0) :
    ∃ t, N.tab k g = t + 1 ∧ t < N.K ∧ (allow (N.kind k) g).testBit (N.kind t) = true ∧
      N.last t = if 64 ≤ allow (N.kind k) g then N.last k else push (N.last k) g := by
  unfold entryOK at h
  rw [ite_eq_right ha] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h5⟩ := h
  exact ⟨N.tab k g - 1, by omega, h2, h3, h5⟩

theorem entry_none {k g : ℕ} (h : N.entryOK k g = true) (ha : allow (N.kind k) g = 0) : N.tab k g = 0 := by
  unfold entryOK at h
  rw [ite_eq_left ha] at h
  exact beq_iff_eq.mp h

theorem go_of {hK : 0 < N.K} {k g t : ℕ} {si : Bool} (h : N.tab k g = t + 1) (ht : t < N.K) (hs : decide (64 ≤ allow (N.kind k) g) = si) :
    N.go hK k g si = some ⟨t, ht⟩ := by
  unfold go
  rw [ite_eq_right (by rw [h, hs]; simp)]
  congr 1
  apply Fin.ext
  show (N.tab k g - 1) % N.K = t
  rw [h, Nat.add_sub_cancel, Nat.mod_eq_of_lt ht]

/-- A step comes from a tested entry. -/
theorem go_some {hK : 0 < N.K} {k g : ℕ} {si : Bool} {t : Fin N.K} (h : N.entryOK k g = true) (hg : N.go hK k g si = some t) :
    N.tab k g = t + 1 ∧ decide (64 ≤ allow (N.kind k) g) = si ∧ (allow (N.kind k) g).testBit (N.kind t) = true ∧
      N.last t = if si = true then N.last k else push (N.last k) g := by
  have hne : ¬ (N.tab k g = 0 ∨ (decide (64 ≤ allow (N.kind k) g) != si) = true) := by
    intro hc; unfold go at hg; rw [ite_eq_left hc] at hg; exact absurd hg (by simp)
  have h0 : N.tab k g ≠ 0 := fun h' => hne (Or.inl h')
  have h1 : decide (64 ≤ allow (N.kind k) g) = si := by
    by_contra h'; exact hne (Or.inr (by simpa using h'))
  have ha : allow (N.kind k) g ≠ 0 := fun h' => h0 (entry_none h h')
  obtain ⟨t', e1, e2, e3, e5⟩ := entry_spec h ha
  rw [go_of e1 e2 h1] at hg
  have : t = ⟨t', e2⟩ := (Option.some.inj hg).symm
  subst this
  refine ⟨e1, h1, e3, ?_⟩
  rw [e5, ← h1]
  simp only [decide_eq_true_eq]

/-! ### Every word is led on -/

theorem state_spec {k : ℕ} (h : N.stateOK k = true) :
    N.ud k < N.K ∧ N.ud (N.ud k) = k ∧ N.kind (N.ud k) = N.kind k ∧ N.last (N.ud k) = udLast (N.last k) ∧ N.kind k < 6 ∧
      ∀ g < 64, N.entryOK k g = true ∧ N.flipOK k g = true := by
  unfold stateOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- What a state knows of the next two letters. -/
def Promise (N : MNum) (k : Fin N.K) (g g' : Fin 64) : Prop :=
  (N.kind k = 1 → 16 ≤ (g : ℕ)) ∧ (N.kind k = 3 → (g : ℕ) < 16) ∧ (N.kind k = 4 → (g : ℕ) < 16 ∧ 16 ≤ (g' : ℕ)) ∧ (N.kind k = 5 → (g : ℕ) < 16)

theorem bits_allow : ∀ κ < 6, (Nat.testBit 5 κ = true → κ = 0 ∨ κ = 2) ∧ (Nat.testBit 13 κ = true → κ = 0 ∨ κ = 2 ∨ κ = 3) ∧
    (Nat.testBit 2 κ = true → κ = 1) ∧ (Nat.testBit 1 κ = true → κ = 0) ∧ (Nat.testBit 66 κ = true → κ = 1) ∧
    (Nat.testBit 72 κ = true → κ = 3) ∧ (Nat.testBit 80 κ = true → κ = 4) := by decide

variable (hK : 0 < N.K) (hst : ∀ k < N.K, N.stateOK k = true)

include hst in
/-- A state that need not move silently reads the next letter. -/
theorem read_on (k : Fin N.K) (g g' : Fin 64) (hP : N.Promise k g g') (hq : quiet (N.kind k) g g' = 0) :
    ∃ t, (N.table hK).step k g = some t ∧ ∀ g'', N.Promise t g' g'' := by
  obtain ⟨_, _, _, _, hκ, he⟩ := state_spec (hst k k.isLt)
  have h := (he g g.isLt).1
  obtain ⟨p1, p3, p4, p5⟩ := hP
  -- the entry is a letter, and the kind of its target keeps the promise
  have key : ∀ A, allow (N.kind k) g = A → A ≠ 0 → A < 64 → (∀ t : Fin N.K, A.testBit (N.kind t) = true → N.kind t < 6 → ∀ g'', N.Promise t g' g'') →
      ∃ t, (N.table hK).step k g = some t ∧ ∀ g'', N.Promise t g' g'' := by
    intro A hA h0 h64 hT
    subst hA
    obtain ⟨t, e1, e2, e3, _⟩ := entry_spec h h0
    exact ⟨⟨t, e2⟩, go_of (hK := hK) e1 e2 (by simpa using h64), hT ⟨t, e2⟩ e3 (state_spec (hst t e2)).2.2.2.2.1⟩
  have two : ∀ t : Fin N.K, (N.kind t = 0 ∨ N.kind t = 2) → ∀ g'', N.Promise t g' g'' := by
    intro t ht g''
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h' <;> omega
  have cases : N.kind k = 0 ∨ N.kind k = 1 ∨ N.kind k = 2 ∨ N.kind k = 3 ∨ N.kind k = 4 ∨ N.kind k = 5 := by omega
  rcases cases with c | c | c | c | c | c
  · exact key 5 (by rw [c]; rfl) (by norm_num) (by norm_num) fun t ht h6 => two t ((bits_allow _ h6).1 ht)
  · exact key 5 (by rw [c]; exact ite_eq_left (p1 c)) (by norm_num) (by norm_num) fun t ht h6 => two t ((bits_allow _ h6).1 ht)
  · exfalso
    unfold quiet at hq
    rw [ite_eq_left c] at hq
    split_ifs at hq
  · have hg := p3 c
    have hg' : ¬ 16 ≤ (g' : ℕ) := by
      intro h'
      unfold quiet at hq
      rw [ite_eq_right (by omega), ite_eq_left ⟨c, hg, h'⟩] at hq
      exact absurd hq (by norm_num)
    refine key 13 (by rw [c]; exact ite_eq_left hg) (by norm_num) (by norm_num) fun t ht h6 g'' => ?_
    have := (bits_allow _ h6).2.1 ht
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h' <;> omega
  · obtain ⟨hg, hg'⟩ := p4 c
    refine key 2 (by rw [c]; exact ite_eq_left hg) (by norm_num) (by norm_num) fun t ht h6 g'' => ?_
    have := (bits_allow _ h6).2.2.1 ht
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h' <;> omega
  · refine key 1 (by rw [c]; exact ite_eq_left (p5 c)) (by norm_num) (by norm_num) fun t ht h6 => two t (Or.inl ((bits_allow _ h6).2.2.2.1 ht))

include hst in
/-- A silent step that the rule names exists, and the promise is kept. -/
theorem silent_on (k : Fin N.K) (g g' : Fin 64) (hq : quiet (N.kind k) g g' ≠ 0) :
    ∃ t, (N.table hK).rule k g g' = some t ∧ N.Promise t g g' ∧
      ((N.kind k = 2 ∧ (N.kind t = 1 ∨ N.kind t = 3)) ∨ (N.kind k = 3 ∧ N.kind t = 4)) := by
  obtain ⟨_, _, _, _, hκ, he⟩ := state_spec (hst k k.isLt)
  have key : ∀ s A, quiet (N.kind k) g g' = s → s ≠ 0 → s < 64 → allow (N.kind k) s = A → 64 ≤ A →
      ∃ t, (N.table hK).rule k g g' = some t ∧ A.testBit (N.kind t) = true ∧ N.kind t < 6 := by
    intro s A hs h0 h64 hA hA'
    subst hs; subst hA
    obtain ⟨t, e1, e2, e3, _⟩ := entry_spec (he _ h64).1 (by omega)
    refine ⟨⟨t, e2⟩, ?_, e3, (state_spec (hst t e2)).2.2.2.2.1⟩
    show (if _ then _ else _) = _
    rw [ite_eq_right h0]
    exact go_of (hK := hK) e1 e2 (by simpa using hA')
  by_cases c : N.kind k = 2
  · by_cases hg : 16 ≤ (g : ℕ)
    · obtain ⟨t, h1, h2, h3⟩ := key 51 66 (by unfold quiet; rw [ite_eq_left c, ite_eq_left hg]) (by norm_num) (by norm_num) (by rw [c]; rfl) (by norm_num)
      have := (bits_allow _ h3).2.2.2.2.1 h2
      exact ⟨t, h1, ⟨fun _ => hg, by omega, by omega, by omega⟩, Or.inl ⟨c, Or.inl this⟩⟩
    · obtain ⟨t, h1, h2, h3⟩ := key 60 72 (by unfold quiet; rw [ite_eq_left c, ite_eq_right hg]) (by norm_num) (by norm_num) (by rw [c]; rfl) (by norm_num)
      have := (bits_allow _ h3).2.2.2.2.2.1 h2
      exact ⟨t, h1, ⟨by omega, by omega, by omega, by omega⟩, Or.inl ⟨c, Or.inr this⟩⟩
  · have h' : N.kind k = 3 ∧ (g : ℕ) < 16 ∧ 16 ≤ (g' : ℕ) := by
      by_contra h'
      exact hq (by unfold quiet; rw [ite_eq_right c, ite_eq_right h'])
    obtain ⟨t, h1, h2, h3⟩ := key 48 80 (by unfold quiet; rw [ite_eq_right c, ite_eq_left h']) (by norm_num) (by norm_num) (by rw [h'.1]; rfl) (by norm_num)
    have := (bits_allow _ h3).2.2.2.2.2.2 h2
    exact ⟨t, h1, ⟨by omega, by omega, fun _ => h'.2, by omega⟩, Or.inr ⟨h'.1, this⟩⟩

theorem rule_none (k : Fin N.K) (g g' : Fin 64) (hq : quiet (N.kind k) g g' = 0) : (N.table hK).rule k g g' = none := by
  show (if _ then _ else _) = _
  rw [ite_eq_left hq]

include hst in
/-- **The rule leads every word on.** -/
theorem good (hs : N.kind 0 = 5) : (N.table hK).Good noMarks N.Promise := by
  refine ⟨fun g g' => ?_, fun k g g' hP => ?_⟩
  · have hz : N.kind ((N.table hK).s0 : Fin N.K) = 5 := hs
    have : ((noMarks g : Fin 64) : ℕ) < 16 := by show (g : ℕ) % 16 < 16; omega
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h' <;> omega
  · show ∃ t, (N.table hK).step ((N.table hK).norm 2 k g g') g = some t ∧ _
    by_cases hq : quiet (N.kind k) g g' = 0
    · have : (N.table hK).norm 2 k g g' = k := by unfold STab.norm; rw [rule_none hK k g g' hq]
      rw [this]
      exact read_on hK hst k g g' hP hq
    · obtain ⟨t, h1, h2, h3⟩ := silent_on hK hst k g g' hq
      have e : (N.table hK).norm 2 k g g' = (N.table hK).norm 1 t g g' := by conv_lhs => unfold STab.norm; rw [h1]
      rw [e]
      by_cases hq' : quiet (N.kind t) g g' = 0
      · have : (N.table hK).norm 1 t g g' = t := by unfold STab.norm; rw [rule_none hK t g g' hq']
        rw [this]
        exact read_on hK hst t g g' h2 hq'
      · obtain ⟨u, u1, u2, u3⟩ := silent_on hK hst t g g' hq'
        have : (N.table hK).norm 1 t g g' = u := by unfold STab.norm; rw [u1]; rfl
        rw [this]
        refine read_on hK hst u g g' u2 ?_
        have hu : N.kind u = 4 := by
          rcases u3 with ⟨a, _⟩ | ⟨_, b⟩
          · exfalso; rcases h3 with ⟨_, b⟩ | ⟨_, b⟩ <;> omega
          · exact b
        unfold quiet
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]

include hst in
theorem remembers : (N.table hK).Remembers noMarks (fun k => N.lastT k) := by
  refine ⟨fun k g t h => ?_, fun k g g' t h => ?_⟩
  · obtain ⟨_, _, _, h4⟩ := go_some (hK := hK) ((state_spec (hst k k.isLt)).2.2.2.2.2 g g.isLt).1 h
    rw [ite_eq_right (by simp)] at h4
    have hg := g.isLt
    unfold push at h4
    unfold lastT noMarks
    refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> dsimp only <;> rw [h4] <;> omega
  · have h' : N.go hK k (quiet (N.kind k) g g') true = some t := by
      change (if _ then _ else _) = _ at h
      split_ifs at h
      exact h
    have hq : quiet (N.kind k) g g' < 64 := by unfold quiet; split_ifs <;> norm_num
    obtain ⟨_, _, _, h4⟩ := go_some (hK := hK) ((state_spec (hst k k.isLt)).2.2.2.2.2 _ hq).1 h'
    rw [ite_eq_left rfl] at h4
    unfold lastT
    refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> dsimp only <;> rw [h4]

/-! ### The flip -/

/-- The state upside down. -/
def udF (k : Fin N.K) : Fin N.K := ⟨N.ud k % N.K, Nat.mod_lt _ hK⟩

theorem quiet_ud : ∀ κ < 6, ∀ g < 64, ∀ g' < 64, quiet κ (udN g) (udN g') = quiet κ g g' := by decide +kernel

theorem quiet_fix (κ g g' : ℕ) : udN (quiet κ g g') = quiet κ g g' := by
  unfold quiet; split_ifs <;> rfl

theorem quiet_lt (κ g g' : ℕ) : quiet κ g g' < 64 := by unfold quiet; split_ifs <;> norm_num

include hst in
theorem udF_val (k : Fin N.K) : (udF hK k : ℕ) = N.ud k := Nat.mod_eq_of_lt (state_spec (hst k k.isLt)).1

include hst in
theorem udF_udF (k : Fin N.K) : udF hK (udF hK k) = k := by
  apply Fin.ext
  rw [udF_val hK hst, udF_val hK hst]
  exact (state_spec (hst k k.isLt)).2.1

include hst in
theorem kind_ud (k : Fin N.K) : N.kind (udF hK k) = N.kind k := by
  rw [udF_val hK hst]; exact (state_spec (hst k k.isLt)).2.2.1

include hst in
theorem flip_spec (k : Fin N.K) (g : ℕ) (hg : g < 64) :
    N.tab (udF hK k) (udN g) = (if N.tab k g = 0 then 0 else N.ud (N.tab k g - 1) + 1) ∧ N.phi (udF hK k) (udN g) = -N.phi k g := by
  have h := ((state_spec (hst k k.isLt)).2.2.2.2.2 g hg).2
  unfold flipOK at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rw [udF_val hK hst]
  exact h

include hst in
theorem go_ud (k : Fin N.K) (g : ℕ) (hg : g < 64) (si : Bool) : N.go hK (udF hK k) (udN g) si = (N.go hK k g si).map (udF hK) := by
  have hs := state_spec (hst k k.isLt)
  have h1 := (flip_spec hK hst k g hg).1
  have ha : allow (N.kind (udF hK k)) (udN g) = allow (N.kind k) g := by rw [kind_ud hK hst, allow_ud _ hs.2.2.2.2.1 _ hg]
  cases hgo : N.go hK k g si with
  | some t =>
    obtain ⟨e1, e2, _⟩ := go_some (hs.2.2.2.2.2 g hg).1 hgo
    have e3 : N.tab (udF hK k) (udN g) = N.ud t + 1 := by rw [h1, e1]; simp
    have e4 := (state_spec (hst t t.isLt)).1
    rw [go_of (hK := hK) e3 e4 (by rw [ha]; exact e2)]
    show _ = some (udF hK t)
    congr 1
    apply Fin.ext
    exact (udF_val hK hst t).symm
  | none =>
    unfold go at hgo ⊢
    split_ifs at hgo with hc
    rw [ite_eq_left]
    · rfl
    · rw [ha, h1]
      rcases hc with hc | hc
      · left; rw [ite_eq_left hc]
      · exact Or.inr hc

include hst in
theorem step_ud (k : Fin N.K) (g : Fin 64) : (N.table hK).step (udF hK k) (udL g) = ((N.table hK).step k g).map (udF hK) :=
  go_ud hK hst k g g.isLt false

include hst in
theorem rule_ud (k : Fin N.K) (g g' : Fin 64) :
    (N.table hK).rule (udF hK k) (udL g) (udL g') = ((N.table hK).rule k g g').map (udF hK) := by
  have hκ := (state_spec (hst k k.isLt)).2.2.2.2.1
  have e : quiet (N.kind (udF hK k)) (udL g) (udL g') = quiet (N.kind k) g g' := by
    rw [kind_ud hK hst]; exact quiet_ud _ hκ _ g.isLt _ g'.isLt
  show (if quiet (N.kind (udF hK k)) (udL g) (udL g') = 0 then none else N.go hK (udF hK k) (quiet (N.kind (udF hK k)) (udL g) (udL g')) true) =
    Option.map _ (if quiet (N.kind k) g g' = 0 then none else N.go hK k (quiet (N.kind k) g g') true)
  rw [e]
  split_ifs with h
  · rfl
  · have := go_ud hK hst k (quiet (N.kind k) g g') (quiet_lt _ _ _) true
    rwa [quiet_fix] at this

include hst in
theorem phi_ud (k : Fin N.K) (g : Fin 64) : (N.table hK).φ (udF hK k) (udL g) = -(N.table hK).φ k g := by
  show (N.phi (udF hK k) (udN g) : ℝ) / N.D = -((N.phi k g : ℝ) / N.D)
  rw [(flip_spec hK hst k g g.isLt).2]
  push_cast
  ring

include hst in
theorem psi_ud (k : Fin N.K) (g g' : Fin 64) : (N.table hK).ψ (udF hK k) (udL g) (udL g') = -(N.table hK).ψ k g g' := by
  have hκ := (state_spec (hst k k.isLt)).2.2.2.2.1
  have e : quiet (N.kind (udF hK k)) (udL g) (udL g') = quiet (N.kind k) g g' := by
    rw [kind_ud hK hst]; exact quiet_ud _ hκ _ g.isLt _ g'.isLt
  show (if quiet (N.kind (udF hK k)) (udL g) (udL g') = 0 then (0 : ℝ) else (N.phi (udF hK k) (quiet (N.kind (udF hK k)) (udL g) (udL g')) : ℝ) / N.D) =
    -(if quiet (N.kind k) g g' = 0 then (0 : ℝ) else (N.phi k (quiet (N.kind k) g g') : ℝ) / N.D)
  rw [e]
  split_ifs with h
  · simp
  · have := (flip_spec hK hst k (quiet (N.kind k) g g') (quiet_lt _ _ _)).2
    rw [quiet_fix] at this
    rw [this]
    push_cast
    ring

include hst in
theorem last_ud (k : Fin N.K) : N.lastT (udF hK k) = udT (N.lastT k) := by
  have h := (state_spec (hst k k.isLt)).2.2.2.1
  rw [← udF_val hK hst] at h
  have a := udN_lt (N.last k % 64); have b := udN_lt (N.last k / 64 % 64); have c := udN_lt (N.last k / 4096 % 64)
  unfold udLast at h
  unfold lastT udT udL
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> dsimp only <;> rw [h] <;> omega

end MNum

end StripRegular
