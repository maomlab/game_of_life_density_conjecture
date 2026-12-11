import GolDensity.StripCheck3
import GolDensity.StripAlive

/-!
# Strip certificates checked on symmetry orbits (roadmap S.6d, 2026-12-11)

The product graph of a strip certificate has two commuting involutive symmetries when the window
set is closed under them (`search/strip_sym.py`):

* `S`, generation swap: letters `d ↦ swC d`, row pairs `g ↦ swP g`, skeleton states `k ↦ sS k`;
* `V`, vertical flip: letters `d ↦ flC d`, row pairs `g ↦ flP g`, states `k ↦ sV k`, and the top
  and bottom runs exchange: a vertex `(f, a, b, k, kk)` goes to `(f, flC a, flC b, sV kk, sV k)`.

If the skeleton and the weights are equivariant (`φ (sS k) (swP g) = φ k g`,
`φ (sV k) (flP g) = -φ k g`, likewise `ψ`) and the potential is invariant, the edge inequality at a
vertex holds at every vertex of its orbit.  So the numbered table certificate (`TabCert2`) lists
only one vertex per orbit, the one with the least key, and each listed edge names the
representative `j` of its target together with the group element `t < 4` (bit 0: `S`, bit 1: `V`)
that carries the target to it (`succ` entries `(d, 4 j + t)`).  The real certificate `certS` has as
`R2` the union of the orbits, with potential the representative's.

The checks: `stateOKS` per skeleton state (the state maps are involutions, commute, and make the
skeleton, `φ` and `ψ` equivariant; the stored images of the transitions; the letter masks of
`StripCheck3`), `winSymOK` once (the window lists are closed under `swC` and `flC`), `vertOKS` per
listed vertex (key order, least key in its orbit, continuations by masks, the edges in natural
numbers, the terminal condition), `checkFirstS` for the first step.  `edges_of_sym` turns them into
`Edges` for `certS`.
-/

namespace StripRegular

/-! ### The symmetries on letters and row pairs -/

/-- Generation swap and vertical flip of a column letter (bits `0..2`: first generation, top to
bottom; bits `3..5`: second generation). -/
def swC (d : ℕ) : ℕ := Nat.lor (Nat.shiftLeft (Nat.land d 7) 3) (Nat.land (Nat.shiftRight d 3) 7)
def flC (d : ℕ) : ℕ :=
  Nat.lor (Nat.lor (Nat.land (Nat.shiftRight d 2) 9) (Nat.land d 18)) (Nat.land (Nat.shiftLeft d 2) 36)

/-- Generation swap and vertical flip of a row-pair code. -/
def swP (g : ℕ) : ℕ := Nat.lor (Nat.shiftLeft (Nat.land g 3) 2) (Nat.land (Nat.shiftRight g 2) 3)
def flP (g : ℕ) : ℕ := Nat.lor (Nat.land (Nat.shiftLeft g 1) 10) (Nat.land (Nat.shiftRight g 1) 5)

theorem swC_lt : ∀ d < 64, swC d < 64 := by decide
theorem flC_lt : ∀ d < 64, flC d < 64 := by decide
theorem swC_swC : ∀ d < 64, swC (swC d) = d := by decide
theorem flC_flC : ∀ d < 64, flC (flC d) = d := by decide
theorem swC_flC : ∀ d < 64, swC (flC d) = flC (swC d) := by decide
theorem topN_swC : ∀ d < 64, TabCert.topN (swC d) = swP (TabCert.topN d) := by decide
theorem botN_swC : ∀ d < 64, TabCert.botN (swC d) = swP (TabCert.botN d) := by decide
theorem topN_flC : ∀ d < 64, TabCert.topN (flC d) = flP (TabCert.botN d) := by decide
theorem botN_flC : ∀ d < 64, TabCert.botN (flC d) = flP (TabCert.topN d) := by decide
theorem chiN_swC : ∀ d < 64, TabCert.chiN (swC d) = TabCert.chiN d := by decide
theorem chiN_flC : ∀ d < 64, TabCert.chiN (flC d) = TabCert.chiN d := by decide

/-- The vertex key with the flag as a number (`vkeyB_eq`). -/
def vkeyB (fb a b k kk : ℕ) : ℕ :=
  Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul fb 64) a) 64) b) 16777216) k)
    16777216) kk

theorem vkeyB_eq (f : Bool) (a b k kk : ℕ) : vkeyB (if f then 1 else 0) a b k kk = vkey f a b k kk := by
  simp only [vkeyB, vkey]
  norm_num

theorem vkey_shift (f : Bool) {a b k kk : ℕ} (ha : a < 64) (hb : b < 64) (hk : k < 2 ^ 24)
    (hkk : kk < 2 ^ 24) : Nat.shiftRight (vkey f a b k kk) 60 = if f then 1 else 0 := by
  show vkey f a b k kk >>> 60 = _
  rw [Nat.shiftRight_eq_div_pow]
  unfold vkey
  norm_num at hk hkk ⊢
  cases f <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- The data of a symmetric certificate beyond its `TabCert2`: the state maps (`sSV = sS ∘ sV`),
the stored images `nS k g = sS n` etc. of the transitions `step k g = some n`, the masks of
`StripCheck3`, and the potentials and weights biased to natural numbers (`hv i = hN i - Bh`,
`phi k g = pN k g - Bp`). -/
structure SymData where
  K : ℕ
  sS : ℕ → ℕ
  sV : ℕ → ℕ
  sSV : ℕ → ℕ
  nS : ℕ → ℕ → ℕ
  nV : ℕ → ℕ → ℕ
  nSV : ℕ → ℕ → ℕ
  vm : ℕ → ℕ → ℕ
  tm : ℕ → ℕ
  bm : ℕ → ℕ
  hN : ℕ → ℕ
  pN : ℕ → ℕ → ℕ
  Bp : ℕ

/-- Vertex data `(flag, a, b, k, kk)`. -/
abbrev VData := Bool × ℕ × ℕ × ℕ × ℕ

namespace SymData

variable (S : SymData)

/-- The two generators on vertex data. -/
def actS (w : VData) : VData := (w.1, swC w.2.1, swC w.2.2.1, S.sS w.2.2.2.1, S.sS w.2.2.2.2)
def actV (w : VData) : VData := (w.1, flC w.2.1, flC w.2.2.1, S.sV w.2.2.2.2, S.sV w.2.2.2.1)

/-- The group element `t < 4`: `V` if bit 1, then `S` if bit 0. -/
def act (t : ℕ) (w : VData) : VData :=
  if t % 2 = 1 then (if t / 2 % 2 = 1 then S.actS (S.actV w) else S.actS w)
  else (if t / 2 % 2 = 1 then S.actV w else w)

theorem act0 (w : VData) : S.act 0 w = w := rfl
theorem act1 (w : VData) : S.act 1 w = S.actS w := rfl
theorem act2 (w : VData) : S.act 2 w = S.actV w := rfl
theorem act3 (w : VData) : S.act 3 w = S.actS (S.actV w) := rfl

/-- The letter part of the action. -/
def actL (t d : ℕ) : ℕ := (if t % 2 = 1 then swC else id) ((if t / 2 % 2 = 1 then flC else id) d)

/-- Letters below 64, states below `K`. -/
def Good (w : VData) : Prop := w.2.1 < 64 ∧ w.2.2.1 < 64 ∧ w.2.2.2.1 < S.K ∧ w.2.2.2.2 < S.K

/-- The state maps: involutions on `[0, K)`, commuting. -/
def MapsOK : Prop :=
  ∀ k < S.K, S.sS k < S.K ∧ S.sV k < S.K ∧ S.sS (S.sS k) = k ∧ S.sV (S.sV k) = k ∧
    S.sS (S.sV k) = S.sSV k ∧ S.sV (S.sS k) = S.sSV k

variable {S}

theorem good_actS (hm : S.MapsOK) {w : VData} (hw : S.Good w) : S.Good (S.actS w) :=
  ⟨swC_lt _ hw.1, swC_lt _ hw.2.1, (hm _ hw.2.2.1).1, (hm _ hw.2.2.2).1⟩

theorem good_actV (hm : S.MapsOK) {w : VData} (hw : S.Good w) : S.Good (S.actV w) :=
  ⟨flC_lt _ hw.1, flC_lt _ hw.2.1, (hm _ hw.2.2.2).2.1, (hm _ hw.2.2.1).2.1⟩

theorem actS_actS (hm : S.MapsOK) {w : VData} (hw : S.Good w) : S.actS (S.actS w) = w := by
  obtain ⟨f, a, b, k, kk⟩ := w
  simp only [actS, swC_swC _ hw.1, swC_swC _ hw.2.1, (hm _ hw.2.2.1).2.2.1, (hm _ hw.2.2.2).2.2.1]

theorem actV_actV (hm : S.MapsOK) {w : VData} (hw : S.Good w) : S.actV (S.actV w) = w := by
  obtain ⟨f, a, b, k, kk⟩ := w
  simp only [actV, flC_flC _ hw.1, flC_flC _ hw.2.1, (hm _ hw.2.2.1).2.2.2.1, (hm _ hw.2.2.2).2.2.2.1]

theorem actV_actS (hm : S.MapsOK) {w : VData} (hw : S.Good w) : S.actV (S.actS w) = S.actS (S.actV w) := by
  obtain ⟨f, a, b, k, kk⟩ := w
  simp only [actS, actV, swC_flC _ hw.1, swC_flC _ hw.2.1, (hm _ hw.2.2.1).2.2.2.2.1,
    (hm _ hw.2.2.1).2.2.2.2.2, (hm _ hw.2.2.2).2.2.2.2.1, (hm _ hw.2.2.2).2.2.2.2.2]

theorem good_act (hm : S.MapsOK) {w : VData} (hw : S.Good w) {t : ℕ} (ht : t < 4) :
    S.Good (S.act t w) := by
  interval_cases t
  · exact hw
  · exact good_actS hm hw
  · exact good_actV hm hw
  · exact good_actS hm (good_actV hm hw)

/-- The group law: `t` after `u` is `t xor u`. -/
theorem act_act (hm : S.MapsOK) {w : VData} (hw : S.Good w) {t u : ℕ} (ht : t < 4) (hu : u < 4) :
    S.act t (S.act u w) = S.act (t ^^^ u) w := by
  have gV : ∀ {w}, S.Good w → S.Good (S.actV w) := good_actV hm
  have SS : ∀ {w}, S.Good w → S.actS (S.actS w) = w := actS_actS hm
  have VV : ∀ {w}, S.Good w → S.actV (S.actV w) = w := actV_actV hm
  have VS : ∀ {w}, S.Good w → S.actV (S.actS w) = S.actS (S.actV w) := actV_actS hm
  interval_cases t <;> interval_cases u <;> simp only [Nat.reduceXor, act0, act1, act2, act3]
  all_goals simp only [SS, VV, VS, gV, hw]

/-- The letters of the action: `act t` moves the letters `a, b` to `actL t a, actL t b`. -/
theorem act_letters (t : ℕ) (w : VData) :
    (S.act t w).2.1 = actL t w.2.1 ∧ (S.act t w).2.2.1 = actL t w.2.2.1 ∧ (S.act t w).1 = w.1 := by
  unfold act actL actS actV
  split_ifs <;> simp

end SymData

namespace TabCert2

variable (T : TabCert2) (S : SymData)

/-- The transitions of state `k` under `g`: equivariant weights, and the stored images. -/
def transOK (k g : ℕ) : Bool :=
  Nat.beq (S.pN (S.sS k) (swP g)) (S.pN k g) &&
  Nat.beq (Nat.add (S.pN (S.sV k) (flP g)) (S.pN k g)) (Nat.add S.Bp S.Bp) &&
  match T.step k g with
  | none => (T.step (S.sS k) (swP g)).isNone && (T.step (S.sV k) (flP g)).isNone &&
      Nat.beq (Nat.land (S.tm k) (topSet g)) 0 && Nat.beq (Nat.land (S.bm k) (botSet g)) 0
  | some n => Nat.beq (Nat.land (S.tm k) (topSet g)) (topSet g) &&
      Nat.beq (Nat.land (S.bm k) (botSet g)) (botSet g) &&
      Nat.blt n S.K && Nat.beq (S.nS k g) (S.sS n) && Nat.beq (S.nV k g) (S.sV n) &&
      Nat.beq (S.nSV k g) (S.sSV n) && (T.step (S.sS k) (swP g) == some (S.nS k g)) &&
      (T.step (S.sV k) (flP g) == some (S.nV k g))

/-- The test at skeleton state `k`. -/
def stateOKS (k : ℕ) : Bool :=
  (Nat.blt (S.tm k) 18446744073709551616 && Nat.blt (S.bm k) 18446744073709551616) &&
  (Nat.blt (S.sS k) S.K && Nat.blt (S.sV k) S.K && Nat.beq (S.sS (S.sS k)) k && Nat.beq (S.sV (S.sV k)) k &&
    Nat.beq (S.sS (S.sV k)) (S.sSV k) && Nat.beq (S.sV (S.sS k)) (S.sSV k)) &&
  (decide (T.psi (S.sS k) = T.psi k) && decide (T.psi (S.sV k) = -T.psi k)) &&
  (List.range 16).all (T.transOK S k)

/-- The window lists are closed under the letter symmetries. -/
def winSymOK : Bool :=
  (List.range 64).all fun a => (List.range 64).all fun b => (T.vlist a b).all fun d =>
    (T.vlist (swC a) (swC b)).contains (swC d) && (T.vlist (flC a) (flC b)).contains (flC d)

variable {T S}

theorem maps_of_state (hst : UpTo (T.stateOKS S) S.K) : S.MapsOK := by
  intro k hk
  have h := hst k hk
  simp only [stateOKS, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨_, ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩⟩, _⟩, _⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem trans_of_state (hst : UpTo (T.stateOKS S) S.K) {k : ℕ} (hk : k < S.K) {g : ℕ} (hg : g < 16) :
    T.transOK S k g = true := by
  have h := hst k hk
  simp only [stateOKS, Bool.and_eq_true] at h
  exact (List.all_eq_true.mp h.2) g (List.mem_range.mpr hg)

/-- The letter masks of a state, from the per-transition tests. -/
theorem masks_of_state (hst : UpTo (T.stateOKS S) S.K) {k : ℕ} (hk : k < S.K) :
    (∀ d, (S.tm k).testBit d = true ↔ d < 64 ∧ (T.step k (TabCert.topN d)).isSome) ∧
    (∀ d, (S.bm k).testBit d = true ↔ d < 64 ∧ (T.step k (TabCert.botN d)).isSome) := by
  have h := hst k hk
  simp only [stateOKS, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨htl, hbl⟩ := h.1.1.1
  have hg : ∀ g < 16, ((T.step k g).isSome → S.tm k &&& topSet g = topSet g ∧ S.bm k &&& botSet g = botSet g) ∧
      ((T.step k g).isSome = false → S.tm k &&& topSet g = 0 ∧ S.bm k &&& botSet g = 0) := by
    intro g hg
    have h := trans_of_state hst hk hg
    unfold transOK at h
    simp only [Bool.and_eq_true] at h
    have h3 := h.2
    rcases hs : T.step k g with _ | n
    · rw [hs] at h3
      simp only [Bool.and_eq_true, Nat.beq_eq] at h3
      exact ⟨fun h => absurd h (by simp), fun _ => ⟨h3.1.2, h3.2⟩⟩
    · rw [hs] at h3
      simp only [Bool.and_eq_true, Nat.beq_eq] at h3
      exact ⟨fun _ => ⟨h3.1.1.1.1.1.1.1, h3.1.1.1.1.1.1.2⟩, fun h => absurd h (by simp)⟩
  have spec : ∀ (m : ℕ) (St : ℕ → ℕ) (N : ℕ → ℕ), m < 2 ^ 64 → (∀ d, N d < 16) →
      (∀ g d, (St g).testBit d = true ↔ d < 64 ∧ N d = g) →
      (∀ g < 16, ((T.step k g).isSome → m &&& St g = St g) ∧ ((T.step k g).isSome = false → m &&& St g = 0)) →
      ∀ d, m.testBit d = true ↔ d < 64 ∧ (T.step k (N d)).isSome := by
    intro m St N hm hN hSt hmg d
    by_cases hd : d < 64
    · have hdS : (St (N d)).testBit d = true := (hSt _ _).mpr ⟨hd, rfl⟩
      rcases hsm : (T.step k (N d)).isSome
      · have e := (hmg _ (hN d)).2 hsm
        have := congrArg (fun x => x.testBit d) e
        simp only [Nat.testBit_and, hdS, Bool.and_true, Nat.zero_testBit] at this
        simp [this]
      · have e := (hmg _ (hN d)).1 hsm
        have := congrArg (fun x => x.testBit d) e
        simp only [Nat.testBit_and, hdS, Bool.and_true] at this
        simp [this, hd]
    · have : m.testBit d = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp [this, hd]
  refine ⟨spec _ topSet TabCert.topN (by norm_num at htl ⊢; exact htl) topN_lt testBit_topSet
      (fun g hg' => ⟨fun h => ((hg g hg').1 h).1, fun h => ((hg g hg').2 h).1⟩),
    spec _ botSet TabCert.botN (by norm_num at hbl ⊢; exact hbl) botN_lt testBit_botSet
      (fun g hg' => ⟨fun h => ((hg g hg').1 h).2, fun h => ((hg g hg').2 h).2⟩)⟩

theorem psi_of_state (hst : UpTo (T.stateOKS S) S.K) {k : ℕ} (hk : k < S.K) :
    T.psi (S.sS k) = T.psi k ∧ T.psi (S.sV k) = -T.psi k := by
  have h := hst k hk
  simp only [stateOKS, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

/-- What the transition test gives. -/
theorem trans_spec (hst : UpTo (T.stateOKS S) S.K) {k : ℕ} (hk : k < S.K) {g : ℕ} (hg : g < 16) :
    S.pN (S.sS k) (swP g) = S.pN k g ∧ S.pN (S.sV k) (flP g) + S.pN k g = S.Bp + S.Bp ∧
    T.step (S.sS k) (swP g) = (T.step k g).map S.sS ∧ T.step (S.sV k) (flP g) = (T.step k g).map S.sV ∧
    ∀ n, T.step k g = some n → n < S.K ∧ S.nS k g = S.sS n ∧ S.nV k g = S.sV n ∧ S.nSV k g = S.sSV n := by
  have h := trans_of_state hst hk hg
  unfold transOK at h
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.add_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  rcases hs : T.step k g with _ | n
  · rw [hs] at h3
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h3
    simp only [Option.map_none]
    refine ⟨h3.1.1.1, h3.1.1.2, fun _ h => absurd h (by simp)⟩
  · rw [hs] at h3
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, beq_iff_eq] at h3
    obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, hn⟩, hnS⟩, hnV⟩, hnSV⟩, hsS⟩, hsV⟩ := h3
    simp only [Option.map_some]
    refine ⟨by rw [hsS, hnS], by rw [hsV, hnV], fun n' hn' => ?_⟩
    cases hn'
    exact ⟨hn, hnS, hnV, hnSV⟩

/-! ### Edges and the action -/

/-- The weight of the step by letter `d` from vertex data `w` (without `η - D χ`). -/
def wt (T : TabCert2) (w : VData) (d : ℕ) : ℤ := T.phi w.2.2.2.2 (TabCert.botN d) - T.phi w.2.2.2.1 (TabCert.topN d)

/-- The step by letter `d` from `w` reaches the states `k2, kk2`. -/
def Edge (T : TabCert2) (w : VData) (d k2 kk2 : ℕ) : Prop :=
  T.step w.2.2.2.1 (TabCert.topN d) = some k2 ∧ T.step w.2.2.2.2 (TabCert.botN d) = some kk2

theorem edge_S (hst : UpTo (T.stateOKS S) S.K) (hp : ∀ k g, T.phi k g = (S.pN k g : ℤ) - S.Bp)
    {w : VData} (hw : S.Good w) {d k2 kk2 : ℕ} (hd : d < 64) (he : T.Edge w d k2 kk2) :
    T.Edge (S.actS w) (swC d) (S.sS k2) (S.sS kk2) ∧ T.wt (S.actS w) (swC d) = T.wt w d := by
  obtain ⟨f, a, b, k, kk⟩ := w
  obtain ⟨-, -, hk, hkk⟩ := hw
  obtain ⟨he1, he2⟩ := he
  dsimp only at hk hkk he1 he2
  have t1 := trans_spec hst hk (topN_lt d)
  have t2 := trans_spec hst hkk (botN_lt d)
  simp only [Edge, wt, SymData.actS, topN_swC d hd, botN_swC d hd] at he1 he2 ⊢
  refine ⟨⟨by rw [t1.2.2.1, he1]; rfl, by rw [t2.2.2.1, he2]; rfl⟩, ?_⟩
  rw [hp, hp, hp, hp, t1.1, t2.1]

theorem edge_V (hst : UpTo (T.stateOKS S) S.K) (hp : ∀ k g, T.phi k g = (S.pN k g : ℤ) - S.Bp)
    {w : VData} (hw : S.Good w) {d k2 kk2 : ℕ} (hd : d < 64) (he : T.Edge w d k2 kk2) :
    T.Edge (S.actV w) (flC d) (S.sV kk2) (S.sV k2) ∧ T.wt (S.actV w) (flC d) = T.wt w d := by
  obtain ⟨f, a, b, k, kk⟩ := w
  obtain ⟨-, -, hk, hkk⟩ := hw
  obtain ⟨he1, he2⟩ := he
  dsimp only at hk hkk he1 he2
  have t1 := trans_spec hst hk (topN_lt d)
  have t2 := trans_spec hst hkk (botN_lt d)
  simp only [Edge, wt, SymData.actV, topN_flC d hd, botN_flC d hd] at he1 he2 ⊢
  refine ⟨⟨by rw [t2.2.2.2.1, he2]; rfl, by rw [t1.2.2.2.1, he1]; rfl⟩, ?_⟩
  have e1 : (S.pN (S.sV k) (flP (TabCert.topN d)) : ℤ) = S.Bp + S.Bp - S.pN k (TabCert.topN d) := by
    have := t1.2.1; omega
  have e2 : (S.pN (S.sV kk) (flP (TabCert.botN d)) : ℤ) = S.Bp + S.Bp - S.pN kk (TabCert.botN d) := by
    have := t2.2.1; omega
  rw [hp, hp, hp, hp, e1, e2]
  ring

/-- The successor of `w` by `d`, moved by `t`, is the successor of `act t w` by `actL t d`, with the
same weight. -/
theorem edge_act (hst : UpTo (T.stateOKS S) S.K) (hp : ∀ k g, T.phi k g = (S.pN k g : ℤ) - S.Bp)
    {w : VData} (hw : S.Good w) {d k2 kk2 : ℕ} (hd : d < 64) (he : T.Edge w d k2 kk2) (fo : Bool)
    {t : ℕ} (ht : t < 4) :
    T.Edge (S.act t w) (SymData.actL t d) (S.act t (fo, w.2.2.1, d, k2, kk2)).2.2.2.1
      (S.act t (fo, w.2.2.1, d, k2, kk2)).2.2.2.2 ∧ T.wt (S.act t w) (SymData.actL t d) = T.wt w d := by
  have hm := maps_of_state hst
  interval_cases t
  · exact ⟨he, rfl⟩
  · exact edge_S hst hp hw hd he
  · exact edge_V hst hp hw hd he
  · have h1 := edge_V hst hp hw hd he
    have h2 := edge_S hst hp (SymData.good_actV hm hw) (flC_lt d hd) h1.1
    exact ⟨h2.1, h2.2.trans h1.2⟩

theorem valid_act (hws : T.winSymOK = true) {a b d : ℕ} (ha : a < 64) (hb : b < 64)
    (hv : T.valid a b d = true) {t : ℕ} (ht : t < 4) :
    T.valid (SymData.actL t a) (SymData.actL t b) (SymData.actL t d) = true := by
  have hS : ∀ {a b d}, a < 64 → b < 64 → T.valid a b d = true → T.valid (swC a) (swC b) (swC d) = true ∧
      T.valid (flC a) (flC b) (flC d) = true := by
    intro a b d ha hb hv
    have h := List.all_eq_true.mp ((List.all_eq_true.mp ((List.all_eq_true.mp hws) a
      (List.mem_range.mpr ha))) b (List.mem_range.mpr hb)) d (by simpa [valid] using hv)
    simp only [Bool.and_eq_true] at h
    exact ⟨h.1, h.2⟩
  interval_cases t
  · exact hv
  · exact (hS ha hb hv).1
  · exact (hS ha hb hv).2
  · exact (hS (flC_lt a ha) (flC_lt b hb) (hS ha hb hv).2).1

/-! ### The vertex test -/

/-- The key of the target `act t (flag, b, d, k2, kk2)` of an edge from states `k, kk` by letter `d`
(`gt, gb` its top and bottom row pairs), from the stored transition images. -/
def _root_.StripRegular.SymData.tkey (S : SymData) (fb t b d k kk gt gb k2 kk2 : ℕ) : ℕ :=
  if t = 0 then vkeyB fb b d k2 kk2
  else if t = 1 then vkeyB fb (swC b) (swC d) (S.nS k gt) (S.nS kk gb)
  else if t = 2 then vkeyB fb (flC b) (flC d) (S.nV kk gb) (S.nV k gt)
  else vkeyB fb (swC (flC b)) (swC (flC d)) (S.nSV kk gb) (S.nSV k gt)

variable (T S)

/-- One edge of a listed vertex: the target's representative `j = c / 4`, carried by `t = c % 4`. -/
def stepS (b k kk Hi cP cN : ℕ) (dc : ℕ × ℕ) : Bool :=
  match T.step k (topR dc.1), T.step kk (botR dc.1) with
  | some k2, some kk2 => Nat.blt (Nat.div dc.2 4) T.nv &&
      Nat.beq (T.key (Nat.div dc.2 4)) (S.tkey 1 (Nat.mod dc.2 4) b dc.1 k kk (topR dc.1) (botR dc.1) k2 kk2) &&
      Nat.ble (Nat.add (Nat.add (S.hN (Nat.div dc.2 4)) (S.pN k (topR dc.1))) cP)
        (Nat.add (Nat.add Hi (S.pN kk (botR dc.1))) cN)
  | _, _ => false

/-- Vertex `i` has the least key in its orbit. -/
def minOK (i : ℕ) : Bool :=
  Nat.ble (T.key i) (vkeyB (Nat.shiftRight (T.key i) 60) (swC (T.ka i)) (swC (T.kb i)) (S.sS (T.kk1 i))
    (S.sS (T.kk2 i))) &&
  Nat.ble (T.key i) (vkeyB (Nat.shiftRight (T.key i) 60) (flC (T.ka i)) (flC (T.kb i)) (S.sV (T.kk2 i))
    (S.sV (T.kk1 i))) &&
  Nat.ble (T.key i) (vkeyB (Nat.shiftRight (T.key i) 60) (swC (flC (T.ka i))) (swC (flC (T.kb i)))
    (S.sSV (T.kk2 i)) (S.sSV (T.kk1 i)))

/-- The test at a listed vertex `i`. -/
def vertOKS (i : ℕ) : Bool :=
  (decide (T.nv ≤ i + 1) || decide (T.key i < T.key (i + 1))) &&
  (Nat.blt (T.kk1 i) S.K && Nat.blt (T.kk2 i) S.K && T.minOK S i) &&
  (incr ((T.succ i).map Prod.fst) &&
    Nat.beq (lmask ((T.succ i).map Prod.fst)) (Nat.land (Nat.land (S.vm (T.ka i) (T.kb i)) (S.tm (T.kk1 i)))
      (S.bm (T.kk2 i)))) &&
  (T.succ i).all (T.stepS S (T.kb i) (T.kk1 i) (T.kk2 i) (S.hN i)
      (Int.toNat (-(T.eta - (T.D : ℤ) * TabCert.chiN (T.kb i))))
      (Int.toNat (T.eta - (T.D : ℤ) * TabCert.chiN (T.kb i)))) &&
  (!T.kf i || decide (-T.C ≤ T.hv i + T.psi (T.kk2 i) - T.psi (T.kk1 i)))

/-- One first-step edge, from the entry `(d0, k, kk)` of `R1` with potential `h`. -/
def stepF (d0 k kk : ℕ) (h : ℤ) (dc : ℕ × ℕ) : Bool :=
  match T.step k (TabCert.topN dc.1), T.step kk (TabCert.botN dc.1) with
  | some k2, some kk2 => decide (dc.2 / 4 < T.nv) &&
      (T.key (dc.2 / 4) == S.tkey 0 (dc.2 % 4) d0 dc.1 k kk (TabCert.topN dc.1) (TabCert.botN dc.1) k2 kk2) &&
      decide (T.hv (dc.2 / 4) ≤ h + T.phi kk (TabCert.botN dc.1) - T.phi k (TabCert.topN dc.1))
  | _, _ => false

def checkFirstS : Bool :=
  (List.range T.R1.length).all fun n =>
    match T.R1[n]? with
    | some (d0, k, kk) => Nat.blt k S.K && Nat.blt kk S.K &&
        ((T.first n).map Prod.fst == T.firsts d0 k kk) && (T.first n).all (T.stepF S d0 k kk (T.h1 d0 k kk))
    | none => true

/-- Vertex `i` carries the data `w`. -/
def MatchesW (i : ℕ) (w : VData) : Prop := T.Matches i w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2

open Classical in
/-- The real certificate: `R2` is the union of the orbits of the listed vertices. -/
noncomputable def certS : Cert (Fin 64) (Fin 16) (Option ℕ) :=
  { T.cert with
    R2 := fun f a b s ss => ∃ k kk t i, s = some k ∧ ss = some kk ∧ k < S.K ∧ kk < S.K ∧ t < 4 ∧
      T.MatchesW i (S.act t (f, a, b, k, kk))
    h2 := fun f a b s ss => match s, ss with
      | some k, some kk => if h : ∃ i, ∃ t < 4, T.MatchesW i (S.act t (f, a, b, k, kk)) then
          (T.hv (Nat.find h) : ℝ) / T.D else 0
      | _, _ => 0 }

variable {T S}

theorem tkey_spec (hst : UpTo (T.stateOKS S) S.K) {k kk : ℕ} (hk : k < S.K) (hkk : kk < S.K) {d k2 kk2 : ℕ}
    (he1 : T.step k (TabCert.topN d) = some k2) (he2 : T.step kk (TabCert.botN d) = some kk2)
    (fo : Bool) (b : ℕ) {t : ℕ} (ht : t < 4) :
    S.tkey (if fo then 1 else 0) t b d k kk (TabCert.topN d) (TabCert.botN d) k2 kk2 =
      vkey (S.act t (fo, b, d, k2, kk2)).1 (S.act t (fo, b, d, k2, kk2)).2.1
        (S.act t (fo, b, d, k2, kk2)).2.2.1 (S.act t (fo, b, d, k2, kk2)).2.2.2.1
        (S.act t (fo, b, d, k2, kk2)).2.2.2.2 := by
  have hm := maps_of_state hst
  obtain ⟨hk2, h1S, h1V, h1SV⟩ := (trans_spec hst hk (topN_lt d)).2.2.2.2 k2 he1
  obtain ⟨hkk2, h2S, h2V, h2SV⟩ := (trans_spec hst hkk (botN_lt d)).2.2.2.2 kk2 he2
  interval_cases t <;>
    simp only [SymData.tkey, SymData.act0, SymData.act1, SymData.act2, SymData.act3, SymData.actS,
      SymData.actV, vkeyB_eq, h1S, h2S, h1V, h2V, h1SV, h2SV, ↓reduceIte, OfNat.ofNat_ne_zero,
      OfNat.ofNat_ne_one, one_ne_zero, Nat.succ_ne_self]
  · rw [(hm _ hkk2).2.2.2.2.1, (hm _ hk2).2.2.2.2.1]

theorem xor_lt : ∀ a < 4, ∀ b < 4, a ^^^ b < 4 := by decide

theorem decodeW {i : ℕ} {w : VData} (h : T.MatchesW i w) :
    T.kf i = w.1 ∧ T.ka i = w.2.1 ∧ T.kb i = w.2.2.1 ∧ T.kk1 i = w.2.2.2.1 ∧ T.kk2 i = w.2.2.2.2 :=
  T.decode h

theorem matchesW_of (hK : S.K ≤ 2 ^ 24) {i : ℕ} {w : VData} (hw : S.Good w) (hi : i < T.nv)
    (hkey : T.key i = vkey w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2) : T.MatchesW i w :=
  ⟨hi, hkey, hw.1, hw.2.1, by have := hw.2.2.1; omega, by have := hw.2.2.2; omega⟩

theorem keys_strictS (hv : UpTo (T.vertOKS S) T.nv) : ∀ i j, i < j → j < T.nv → T.key i < T.key j := by
  have step : ∀ i, i + 1 < T.nv → T.key i < T.key (i + 1) := by
    intro i hi
    have h := hv i (by omega)
    simp only [vertOKS, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h.1.1.1.1 with h' | h'
    · omega
    · exact h'
  intro i j hij hj
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | h
    · exact lt_trans (ih h (by omega)) (step j hj)
    · subst h; exact step i hj

/-- A listed vertex has the least key of its orbit. -/
theorem min_spec (hst : UpTo (T.stateOKS S) S.K) (hv : UpTo (T.vertOKS S) T.nv) {i : ℕ} {u : VData}
    (hu : T.MatchesW i u) (hg : S.Good u) {t : ℕ} (ht : t < 4) :
    T.key i ≤ vkey (S.act t u).1 (S.act t u).2.1 (S.act t u).2.2.1 (S.act t u).2.2.2.1 (S.act t u).2.2.2.2 := by
  have hm := maps_of_state hst
  have h := hv i hu.1
  simp only [vertOKS, minOK, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨m1, m2, m3⟩ := h.1.1.1.2.2 |> fun h => (⟨h.1.1, h.1.2, h.2⟩ : _ ∧ _ ∧ _)
  obtain ⟨hf, ha, hb, hk, hkk⟩ := decodeW hu
  obtain ⟨f, a, b, k, kk⟩ := u
  obtain ⟨ha', hb', hk', hkk'⟩ := hg
  dsimp only at hf ha hb hk hkk ha' hb' hk' hkk'
  have hsh : Nat.shiftRight (T.key i) 60 = if f then 1 else 0 := by
    rw [hu.2.1]; exact vkey_shift f ha' hb' hu.2.2.2.2.1 hu.2.2.2.2.2
  rw [hsh, ha, hb, hk, hkk, vkeyB_eq] at m1 m2 m3
  interval_cases t
  · exact le_of_eq hu.2.1
  · exact m1
  · exact m2
  · simp only [SymData.act3, SymData.actS, SymData.actV]
    rw [(hm _ hkk').2.2.2.2.1, (hm _ hk').2.2.2.2.1]
    exact m3

/-- **One listed vertex per orbit.** -/
theorem uniq (hst : UpTo (T.stateOKS S) S.K) (hv : UpTo (T.vertOKS S) T.nv) {w : VData} (hw : S.Good w)
    {i1 i2 t1 t2 : ℕ} (ht1 : t1 < 4) (ht2 : t2 < 4) (h1 : T.MatchesW i1 (S.act t1 w))
    (h2 : T.MatchesW i2 (S.act t2 w)) : i1 = i2 := by
  have hm := maps_of_state hst
  have le : ∀ {i1 i2 t1 t2}, t1 < 4 → t2 < 4 → T.MatchesW i1 (S.act t1 w) → T.MatchesW i2 (S.act t2 w) →
      T.key i1 ≤ T.key i2 := by
    intro i1 i2 t1 t2 ht1 ht2 h1 h2
    have := min_spec hst hv h1 (SymData.good_act hm hw ht1) (xor_lt t2 ht2 t1 ht1)
    rw [SymData.act_act hm hw (xor_lt t2 ht2 t1 ht1) ht1, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at this
    rw [h2.2.1]
    exact this
  have e := le_antisymm (le ht1 ht2 h1 h2) (le ht2 ht1 h2 h1)
  rcases lt_trichotomy i1 i2 with h | h | h
  · exact absurd e (ne_of_lt (keys_strictS hv i1 i2 h h2.1))
  · exact h
  · exact absurd e.symm (ne_of_lt (keys_strictS hv i2 i1 h h1.1))

open Classical in
theorem h2_eq (hst : UpTo (T.stateOKS S) S.K) (hv : UpTo (T.vertOKS S) T.nv) {f : Bool} {a b : Fin 64}
    {k kk : ℕ} (hk : k < S.K) (hkk : kk < S.K) {t i : ℕ} (ht : t < 4)
    (hi : T.MatchesW i (S.act t (f, a, b, k, kk))) :
    (T.certS S).h2 f a b (some k) (some kk) = (T.hv i : ℝ) / T.D := by
  have hw : S.Good (f, (a : ℕ), (b : ℕ), k, kk) := ⟨a.isLt, b.isLt, hk, hkk⟩
  have hex : ∃ i, ∃ t < 4, T.MatchesW i (S.act t (f, (a : ℕ), (b : ℕ), k, kk)) := ⟨i, t, ht, hi⟩
  show (if h : ∃ i, ∃ t < 4, T.MatchesW i (S.act t (f, (a : ℕ), (b : ℕ), k, kk)) then
    (T.hv (Nat.find h) : ℝ) / T.D else 0) = _
  split_ifs
  obtain ⟨t', ht', hm'⟩ := Nat.find_spec hex
  have e := uniq hst hv hw ht' ht hm' hi
  congr 3
  convert e

theorem psi_act (hst : UpTo (T.stateOKS S) S.K) {w : VData} (hw : S.Good w) {t : ℕ} (ht : t < 4) :
    T.psi (S.act t w).2.2.2.2 - T.psi (S.act t w).2.2.2.1 = T.psi w.2.2.2.2 - T.psi w.2.2.2.1 := by
  have hm := maps_of_state hst
  have hS : ∀ {w : VData}, S.Good w →
      T.psi (S.actS w).2.2.2.2 - T.psi (S.actS w).2.2.2.1 = T.psi w.2.2.2.2 - T.psi w.2.2.2.1 := by
    intro w hw
    simp only [SymData.actS, (psi_of_state hst hw.2.2.1).1, (psi_of_state hst hw.2.2.2).1]
  have hV : ∀ {w : VData}, S.Good w →
      T.psi (S.actV w).2.2.2.2 - T.psi (S.actV w).2.2.2.1 = T.psi w.2.2.2.2 - T.psi w.2.2.2.1 := by
    intro w hw
    simp only [SymData.actV, (psi_of_state hst hw.2.2.1).2, (psi_of_state hst hw.2.2.2).2]
    ring
  interval_cases t
  · rfl
  · exact hS hw
  · exact hV hw
  · exact (hS (SymData.good_actV hm hw)).trans (hV hw)

theorem chiN_act {b : ℕ} (hb : b < 64) {t : ℕ} (ht : t < 4) : TabCert.chiN (SymData.actL t b) = TabCert.chiN b := by
  interval_cases t
  · rfl
  · exact chiN_swC b hb
  · exact chiN_flC b hb
  · show TabCert.chiN (swC (flC b)) = _
    rw [chiN_swC _ (flC_lt b hb), chiN_flC b hb]

theorem actL_lt {d : ℕ} (hd : d < 64) {t : ℕ} (ht : t < 4) : SymData.actL t d < 64 := by
  interval_cases t
  · exact hd
  · exact swC_lt d hd
  · exact flC_lt d hd
  · exact swC_lt _ (flC_lt d hd)

/-- The integer edge inequality from the natural-number one. -/
theorem int_of_nat {hN : ℕ → ℕ} {Bh : ℤ} (hh : ∀ i, T.hv i = (hN i : ℤ) - Bh) {pN : ℕ → ℕ → ℕ} {Bp : ℤ}
    (hp : ∀ k g, T.phi k g = (pN k g : ℤ) - Bp) {i j k kk gt gb : ℕ} {x : ℤ}
    (h : hN j + pN k gt + Int.toNat (-x) ≤ hN i + pN kk gb + Int.toNat x) :
    T.hv j ≤ T.hv i + T.phi kk gb - T.phi k gt + x := by
  rw [hh, hh, hp, hp]
  have e : ((Int.toNat x : ℕ) : ℤ) - ((Int.toNat (-x) : ℕ) : ℤ) = x := Int.toNat_sub_toNat_neg x
  have h' : ((hN j + pN k gt + Int.toNat (-x) : ℕ) : ℤ) ≤ ((hN i + pN kk gb + Int.toNat x : ℕ) : ℤ) := by
    exact_mod_cast h
  push_cast at h'
  linarith

theorem act_tuple (t : ℕ) (fo : Bool) (b d k2 kk2 : ℕ) :
    S.act t (fo, b, d, k2, kk2) = (fo, SymData.actL t b, SymData.actL t d,
      (S.act t (fo, b, d, k2, kk2)).2.2.2.1, (S.act t (fo, b, d, k2, kk2)).2.2.2.2) := by
  obtain ⟨h1, h2, h3⟩ := SymData.act_letters (S := S) t (fo, b, d, k2, kk2)
  ext <;> simp only [h1, h2, h3]

open Classical in
/-- **Soundness of the orbit checker.** -/
theorem edges_of_sym {Bh : ℤ} (hD : 0 < T.D) (hK : S.K ≤ 2 ^ 24) (hs : T.checkStart = true)
    (hf : T.checkFirstS S = true) (hh : ∀ i, T.hv i = (S.hN i : ℤ) - Bh)
    (hp : ∀ k g, T.phi k g = (S.pN k g : ℤ) - S.Bp) (hvl : T.vlistOK S.vm = true)
    (hws : T.winSymOK = true) (hst : UpTo (T.stateOKS S) S.K) (hv : UpTo (T.vertOKS S) T.nv) :
    Edges (T.certS S) := by
  have hm := maps_of_state hst
  have klt : ∀ {k g n}, k < S.K → g < 16 → T.step k g = some n → n < S.K :=
    fun hk hg hn => ((trans_spec hst hk hg).2.2.2.2 _ hn).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d0 ha hb
    simp only [certS, cert, Option.bind_some] at ha hb ⊢
    obtain ⟨k, hk'⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨kk, hkk⟩ := Option.isSome_iff_exists.mp hb
    have hs' := (List.all_eq_true.mp hs) d0 (List.mem_range.mpr d0.isLt)
    rw [TabCert.topN_eq, TabCert.botN_eq, hk', hkk] at hs'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs'
    rw [hk', hkk]
    refine ⟨⟨k, kk, rfl, rfl, hs'.1⟩, ?_⟩
    have := TabCert.div_le_div_D hD hs'.2
    push_cast at this ⊢
    rw [sub_div] at this
    exact this
  · intro d0 d1 r s ss hR hval ha hb
    obtain ⟨k, kk, rfl, rfl, hmem⟩ := hR
    simp only [certS, cert, Option.bind_some] at ha hb hval ⊢
    obtain ⟨k2, hk2⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨kk2, hkk2⟩ := Option.isSome_iff_exists.mp hb
    obtain ⟨n, hn1, hn2⟩ := List.getElem_of_mem hmem
    have hf' := (List.all_eq_true.mp hf) n (List.mem_range.mpr hn1)
    rw [List.getElem?_eq_getElem hn1, hn2] at hf'
    simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hf'
    obtain ⟨⟨⟨hkK, hkkK⟩, hlist⟩, hall⟩ := hf'
    have hd1 : (d1 : ℕ) ∈ T.firsts d0 k kk :=
      T.mem_firsts d1.isLt hval (by rw [TabCert.topN_eq, hk2]; rfl) (by rw [TabCert.botN_eq, hkk2]; rfl)
    rw [← hlist] at hd1
    obtain ⟨⟨d1', c⟩, hdc, hd1'⟩ := List.mem_map.mp hd1
    simp only at hd1'
    subst hd1'
    have hok := (List.all_eq_true.mp hall) (d1, c) hdc
    have hk2' : T.step k (TabCert.topN d1) = some k2 := by rw [TabCert.topN_eq]; exact hk2
    have hkk2' : T.step kk (TabCert.botN d1) = some kk2 := by rw [TabCert.botN_eq]; exact hkk2
    unfold stepF at hok
    rw [hk2', hkk2'] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    obtain ⟨⟨hj, hkey⟩, hineq⟩ := hok
    have hk2K := klt hkK (topN_lt _) hk2'
    have hkk2K := klt hkkK (botN_lt _) hkk2'
    have hw' : S.Good (false, (d0 : ℕ), (d1 : ℕ), k2, kk2) := ⟨d0.isLt, d1.isLt, hk2K, hkk2K⟩
    have ht := Nat.mod_lt c (by norm_num : 4 > 0)
    have hkey' := tkey_spec hst hkK hkkK hk2' hkk2' false d0 ht
    simp only [Bool.false_eq_true, ↓reduceIte] at hkey'
    rw [hkey'] at hkey
    have hmj := matchesW_of hK (SymData.good_act hm hw' ht) hj hkey
    rw [hk2, hkk2]
    refine ⟨⟨k2, kk2, c % 4, c / 4, rfl, rfl, hk2K, hkk2K, ht, hmj⟩, ?_⟩
    show (T.certS S).h2 false d0 d1 (some k2) (some kk2) ≤ _
    rw [h2_eq hst hv hk2K hkk2K ht hmj]
    have := TabCert.div_le_div_D hD hineq
    rw [TabCert.topN_eq, TabCert.botN_eq] at this
    push_cast at this ⊢
    rw [sub_div, add_div] at this
    exact this
  · intro f a b d s ss hR hval ha hb
    obtain ⟨k, kk, t, i, rfl, rfl, hk, hkk, ht, hmi⟩ := hR
    simp only [certS, cert, Option.bind_some] at ha hb hval ⊢
    obtain ⟨k2, hk2⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨kk2, hkk2⟩ := Option.isSome_iff_exists.mp hb
    have hk2' : T.step k (TabCert.topN d) = some k2 := by rw [TabCert.topN_eq]; exact hk2
    have hkk2' : T.step kk (TabCert.botN d) = some kk2 := by rw [TabCert.botN_eq]; exact hkk2
    have hk2K := klt hk (topN_lt _) hk2'
    have hkk2K := klt hkk (botN_lt _) hkk2'
    have hw : S.Good (f, (a : ℕ), (b : ℕ), k, kk) := ⟨a.isLt, b.isLt, hk, hkk⟩
    have hw' : S.Good (true, (b : ℕ), (d : ℕ), k2, kk2) := ⟨b.isLt, d.isLt, hk2K, hkk2K⟩
    obtain ⟨⟨he1, he2⟩, hwt⟩ := edge_act hst hp hw d.isLt ⟨hk2', hkk2'⟩ true ht
    obtain ⟨hf_, ha_, hb_, hk_, hkk_⟩ := decodeW hmi
    obtain ⟨hla, hlb, -⟩ := SymData.act_letters (S := S) t (f, (a : ℕ), (b : ℕ), k, kk)
    have hvi := hv i hmi.1
    simp only [vertOKS, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hvi
    obtain ⟨⟨⟨⟨_, ⟨⟨hkK, hkkK⟩, _⟩⟩, ⟨hinc, hmask⟩⟩, hall⟩, _⟩ := hvi
    have hl := conts_of_mask' (a := T.ka i) (b := T.kb i) hvl (Nat.mod_lt _ (by norm_num))
      (Nat.mod_lt _ (by norm_num)) (masks_of_state hst hkK).1 (masks_of_state hst hkkK).2 hinc hmask
    have hd' := actL_lt d.isLt ht
    have hval' : T.valid (T.ka i) (T.kb i) (SymData.actL t d) = true := by
      rw [ha_, hb_, hla, hlb]; exact valid_act hws a.isLt b.isLt hval ht
    have hmem : SymData.actL t d ∈ T.conts (T.ka i) (T.kb i) (T.kk1 i) (T.kk2 i) :=
      T.mem_conts hval' (by rw [hk_, he1]; rfl) (by rw [hkk_, he2]; rfl)
    rw [← hl] at hmem
    obtain ⟨⟨d', c⟩, hdc, hd'eq⟩ := List.mem_map.mp hmem
    simp only at hd'eq
    subst hd'eq
    have hok := (List.all_eq_true.mp hall) (_, c) hdc
    unfold stepS at hok
    simp only at hok
    rw [topR_eq _ hd', botR_eq _ hd', hk_, hkk_, he1, he2] at hok
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.ble_eq, Nat.add_eq] at hok
    obtain ⟨⟨hj, hkey⟩, hineq⟩ := hok
    have e1 : Nat.div c 4 = c / 4 := rfl
    have e2 : Nat.mod c 4 = c % 4 := rfl
    rw [e1] at hj hineq hkey
    rw [e2] at hkey
    have htc := Nat.mod_lt c (by norm_num : 4 > 0)
    have hkey' := tkey_spec hst (hk_ ▸ hkK) (hkk_ ▸ hkkK) he1 he2 true (S.act t (f, (a : ℕ), (b : ℕ), k, kk)).2.2.1 htc
    simp only [↓reduceIte] at hkey'
    rw [hb_] at hkey
    rw [hkey', hlb, ← act_tuple, SymData.act_act hm hw' htc ht] at hkey
    have hg := SymData.good_act hm hw' (xor_lt _ htc _ ht)
    have hmj := matchesW_of hK hg hj hkey
    rw [hk2, hkk2]
    refine ⟨⟨k2, kk2, (c % 4) ^^^ t, c / 4, rfl, rfl, hk2K, hkk2K, xor_lt _ htc _ ht, hmj⟩, ?_⟩
    show (T.certS S).h2 true b d (some k2) (some kk2) ≤ (T.certS S).h2 f a b (some k) (some kk) + _ - _ + _ - _
    rw [h2_eq hst hv hk2K hkk2K (xor_lt _ htc _ ht) hmj, h2_eq hst hv hk hkk ht hmi]
    have hI := int_of_nat hh hp hineq
    have hw2 : T.wt (S.act t (f, (a : ℕ), (b : ℕ), k, kk)) (SymData.actL t d) = T.wt (f, (a : ℕ), (b : ℕ), k, kk) d :=
      hwt
    simp only [wt] at hw2
    rw [hb_, hlb, chiN_act b.isLt ht] at hI
    have hI' : T.hv (c / 4) ≤ T.hv i + (T.phi kk (TabCert.botN d) - T.phi k (TabCert.topN d)) +
        (T.eta - T.D * TabCert.chiN b) := by
      rw [← hw2]; linarith
    have := TabCert.div_le_div_D hD hI'
    rw [TabCert.topN_eq, TabCert.botN_eq, TabCert.chiN_eq] at this
    push_cast at this ⊢
    have e : ((T.hv i : ℝ) + (T.phi kk (bot64 d) - T.phi k (top64 d)) + (T.eta - T.D * chi64 b)) / T.D =
        (T.hv i : ℝ) / T.D + T.phi kk (bot64 d) / T.D - T.phi k (top64 d) / T.D + T.eta / T.D - chi64 b := by
      have : (T.D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
      field_simp
      ring
    rw [e] at this
    exact this
  · intro a b s ss hR
    obtain ⟨k, kk, t, i, rfl, rfl, hk, hkk, ht, hmi⟩ := hR
    have hw : S.Good (true, (a : ℕ), (b : ℕ), k, kk) := ⟨a.isLt, b.isLt, hk, hkk⟩
    obtain ⟨hf_, -, -, hk_, hkk_⟩ := decodeW hmi
    obtain ⟨-, -, hfl⟩ := SymData.act_letters (S := S) t (true, (a : ℕ), (b : ℕ), k, kk)
    have hvi := hv i hmi.1
    simp only [vertOKS, Bool.and_eq_true] at hvi
    have ht' := hvi.2
    rw [hf_, hfl, hk_, hkk_] at ht'
    simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at ht'
    have hp' := psi_act hst hw ht
    show -((T.C : ℝ) / T.D) ≤ (T.certS S).h2 true a b (some k) (some kk) + (T.psi kk : ℝ) / T.D -
      (T.psi k : ℝ) / T.D
    rw [h2_eq hst hv hk hkk ht hmi]
    have : -T.C ≤ T.hv i + (T.psi kk - T.psi k) := by linarith
    have := TabCert.div_le_div_D hD this
    push_cast at this ⊢
    rw [add_div, sub_div, neg_div] at this
    linarith

end TabCert2

namespace TabCert2

/-- **The strip bound for an orbit-checked certificate with a sound skeleton** (as
`TabCert2.density_of_sound`): every configuration whose
windows lie in the window set has, for every width `w + 1`, phase-averaged density eventually at most
`1/2 + (C + η (w + 1)) / (2 (w + 1)) + ε` (values over `D`). -/
theorem density_of_sound_sym (T : TabCert2) (S : SymData) (hD : 0 < T.D) (hE : Edges (T.certS S))
    (hS : Sound T.vlist T.step) (B : ℝ) (hφ : ∀ k g, |(T.phi k g : ℝ)| ≤ B) (hψ : ∀ k, |(T.psi k : ℝ)| ≤ B)
    (hC : 0 ≤ T.C) (hη : 0 ≤ T.eta) (x : Config) (hx : WinOK T.vlist x) (w : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x 2 v n ≤ 1 / 2 + ((T.C : ℝ) / T.D + (T.eta : ℝ) / T.D * (w + 1)) /
        (2 * (w + 1 : ℕ)) + ε := by
  have hD' : (1 : ℝ) ≤ T.D := by exact_mod_cast hD
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hφ 0 0)
  have hdiv : ∀ z : ℤ, |(z : ℝ)| ≤ B → |(z : ℝ) / T.D| ≤ B := by
    intro z hz
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < T.D)]
    calc |(z : ℝ)| / T.D ≤ |(z : ℝ)| := div_le_self (abs_nonneg _) hD'
      _ ≤ B := hz
  have hBφ : ∀ (s : Option ℕ) (a : Fin 16), |(T.certS S).φ s a| ≤ B := by
    intro s a
    cases s with
    | none => show |(0 : ℝ)| ≤ B; simpa using hB0
    | some k => exact hdiv _ (hφ k a)
  have hBψ : ∀ s : Option ℕ, |(T.certS S).ψ s| ≤ B := by
    intro s
    cases s with
    | none => show |(0 : ℝ)| ≤ B; simpa using hB0
    | some k => exact hdiv _ (hψ k)
  have hC' : 0 ≤ (T.certS S).C := by
    show (0 : ℝ) ≤ (T.C : ℝ) / T.D
    exact div_nonneg (by exact_mod_cast hC) (by linarith)
  have hη' : 0 ≤ (T.certS S).η := by
    show (0 : ℝ) ≤ (T.eta : ℝ) / T.D
    exact div_nonneg (by exact_mod_cast hη) (by linarith)
  have hv : ∀ j i : ℤ, (T.certS S).valid (colCode x (j - 1) i) (colCode x j i) (colCode x (j + 1) i) :=
    fun j i => hx j i
  exact period2_density_of_code_cert (T.certS S) hE rfl rfl (fun _ => rfl) hC' hη' B hBφ hBψ x hv w
    (fun a i n _ => T.alive_of_sound hS x hx a i n)

/-- **Density at most one half** from an orbit-checked certificate with `η = 0` and a sound skeleton. -/
theorem density_half_of_sound_sym (T : TabCert2) (S : SymData) (hD : 0 < T.D) (hE : Edges (T.certS S))
    (hS : Sound T.vlist T.step) (B : ℝ) (hφ : ∀ k g, |(T.phi k g : ℝ)| ≤ B) (hψ : ∀ k, |(T.psi k : ℝ)| ≤ B)
    (hC : 0 ≤ T.C) (hη : T.eta = 0) (x : Config) (hx : WinOK T.vlist x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ, phaseAvgDensity x 2 v n ≤ 1 / 2 + ε := by
  intro ε hε
  have hD' : (0 : ℝ) < T.D := by exact_mod_cast hD
  set c : ℝ := (T.C : ℝ) / T.D with hc
  have hc0 : 0 ≤ c := div_nonneg (by exact_mod_cast hC) hD'.le
  obtain ⟨w, hw⟩ := exists_nat_gt (c / ε)
  obtain ⟨N, hN⟩ := density_of_sound_sym T S hD hE hS B hφ hψ hC (by rw [hη]) x hx w (ε / 2) (by linarith)
  refine ⟨N, fun n hn v => ?_⟩
  have h := hN n hn v
  rw [hη] at h
  have hw1 : (0 : ℝ) < (w + 1 : ℕ) := by positivity
  have key : c / (2 * (w + 1 : ℕ)) ≤ ε / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : c < ε * w := by rwa [div_lt_iff₀ hε, mul_comm] at hw
    push_cast at this ⊢
    nlinarith
  have e : ((T.C : ℝ) / T.D + ((0 : ℤ) : ℝ) / T.D * (w + 1)) / (2 * (w + 1 : ℕ)) = c / (2 * (w + 1 : ℕ)) := by
    simp [hc]
  rw [e] at h
  linarith

end TabCert2

end StripRegular
