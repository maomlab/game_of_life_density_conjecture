import GolDensity.StripCheck

/-!
# A scalable checker for strip certificates ((L3), second part)

`TabCert` (`StripCheck`) looks vertices up in lists, which is linear.  Here the reachable product
vertices are numbered `0 … nv - 1`; `key i` packs `(flag, a, b, k, kk)` into one natural number and
the keys are strictly increasing, so a vertex is determined by its number; `hv i` is its potential.
Every vertex lists its successors as numbers (`succ i : List (ℕ × ℕ)`, pairs `(d, j)`): the checker
verifies that the listed letters are exactly the window continuations `d` with live successor states,
that vertex `j` has the expected key, and the potential inequality.  So a check costs a few table
reads per edge.  The start vertices (`R1`) are few and stay in a list.

`TabCert2.edges_of_check` turns a successful check into `Edges` for the associated real certificate.
-/

namespace StripRegular

/-- Pack a product vertex `(flag, a, b, k, kk)` (with `a, b < 64`, `k, kk < 2^24`) into a number. -/
def vkey (f : Bool) (a b k kk : ℕ) : ℕ := ((((if f then 1 else 0) * 64 + a) * 64 + b) * 2 ^ 24 + k) * 2 ^ 24 + kk

theorem vkey_inj {f f' : Bool} {a b k kk a' b' k' kk' : ℕ} (ha : a < 64) (hb : b < 64) (hk : k < 2 ^ 24)
    (hkk : kk < 2 ^ 24) (ha' : a' < 64) (hb' : b' < 64) (hk' : k' < 2 ^ 24) (hkk' : kk' < 2 ^ 24)
    (h : vkey f a b k kk = vkey f' a' b' k' kk') : f = f' ∧ a = a' ∧ b = b' ∧ k = k' ∧ kk = kk' := by
  unfold vkey at h
  have hf : (if f then 1 else 0) ≤ 1 := by split <;> omega
  have hf' : (if f' then 1 else 0) ≤ 1 := by split <;> omega
  have e1 : kk = kk' := by omega
  have e2 : k = k' := by omega
  have e3 : b = b' := by omega
  have e4 : a = a' := by omega
  have e5 : (if f then 1 else 0) = (if f' then 1 else 0) := by omega
  refine ⟨?_, e4, e3, e2, e1⟩
  cases f <;> cases f' <;> simp_all

/-- A strip certificate with numbered vertices. -/
structure TabCert2 where
  D : ℕ
  step : ℕ → ℕ → Option ℕ
  phi : ℕ → ℕ → ℤ
  psi : ℕ → ℤ
  eta : ℤ
  C : ℤ
  valid : ℕ → ℕ → ℕ → Bool
  h1 : ℕ → ℕ → ℕ → ℤ
  R1 : List (ℕ × ℕ × ℕ)
  nv : ℕ
  vflag : ℕ → Bool
  va : ℕ → ℕ
  vb : ℕ → ℕ
  vk : ℕ → ℕ
  vkk : ℕ → ℕ
  hv : ℕ → ℤ
  succ : ℕ → List (ℕ × ℕ)
  first : ℕ → List (ℕ × ℕ)            -- for the i-th entry of R1: (d1, j)

namespace TabCert2

variable (T : TabCert2)

def keyOf (i : ℕ) : ℕ := vkey (T.vflag i) (T.va i) (T.vb i) (T.vk i) (T.vkk i)

/-- The live continuations from a vertex with last letters `a, b` and states `k, kk`: the letters `d`
with a valid window and both successor states defined, in increasing order. -/
def conts (a b k kk : ℕ) : List ℕ :=
  (List.range 64).filter fun d => T.valid a b d && (T.step k (TabCert.topN d)).isSome &&
    (T.step kk (TabCert.botN d)).isSome

/-- The successors of a start vertex `(d0, k, kk)`: second letters `d1` that begin a valid window
(some `r`), with both successor states defined. -/
def firsts (d0 k kk : ℕ) : List ℕ :=
  (List.range 64).filter fun d1 => ((List.range 64).any fun r => T.valid d0 d1 r) &&
    (T.step k (TabCert.topN d1)).isSome && (T.step kk (TabCert.botN d1)).isSome

def checkKeys : Bool :=
  ((List.range T.nv).all fun i => decide (T.va i < 64) && decide (T.vb i < 64) &&
      decide (T.vk i < 2 ^ 24) && decide (T.vkk i < 2 ^ 24)) &&
  ((List.range (T.nv - 1)).all fun i => decide (T.keyOf i < T.keyOf (i + 1)))

def checkStart : Bool :=
  (List.range 64).all fun d0 =>
    match T.step 0 (TabCert.topN d0), T.step 0 (TabCert.botN d0) with
    | some k, some kk => decide ((d0, k, kk) ∈ T.R1) &&
        decide (T.h1 d0 k kk ≤ T.phi 0 (TabCert.botN d0) - T.phi 0 (TabCert.topN d0))
    | _, _ => true

/-- One step from vertex data `(·, b, k, kk, h)` to the listed successor `(d, j)`: vertex `j` must be
`(flagOut, b, d, step k (top d), step kk (bot d))` with a small enough potential. -/
def stepOK (b k kk : ℕ) (h : ℤ) (flagOut : Bool) (extra : ℤ) (dj : ℕ × ℕ) : Bool :=
  let d := dj.1
  let j := dj.2
  match T.step k (TabCert.topN d), T.step kk (TabCert.botN d) with
  | some k2, some kk2 => decide (j < T.nv) && (T.vflag j == flagOut) && (T.va j == b) && (T.vb j == d) &&
      (T.vk j == k2) && (T.vkk j == kk2) &&
      decide (T.hv j ≤ h + T.phi kk (TabCert.botN d) - T.phi k (TabCert.topN d) + extra)
  | _, _ => false

def checkFirst : Bool :=
  (List.range T.R1.length).all fun n =>
    match T.R1[n]? with
    | some (d0, k, kk) => ((T.first n).map Prod.fst == T.firsts d0 k kk) &&
        (T.first n).all (T.stepOK d0 k kk (T.h1 d0 k kk) false 0)
    | none => true

def checkNext : Bool :=
  (List.range T.nv).all fun i =>
    ((T.succ i).map Prod.fst == T.conts (T.va i) (T.vb i) (T.vk i) (T.vkk i)) &&
    (T.succ i).all (T.stepOK (T.vb i) (T.vk i) (T.vkk i) (T.hv i) true
      (T.eta - (T.D : ℤ) * TabCert.chiN (T.vb i)))

def checkTerm : Bool :=
  (List.range T.nv).all fun i => !T.vflag i || decide (-T.C ≤ T.hv i + T.psi (T.vkk i) - T.psi (T.vk i))

def check : Bool := T.checkKeys && T.checkStart && T.checkFirst && T.checkNext && T.checkTerm

/-- Vertex `i` carries the data `(f, a, b, k, kk)`. -/
def Matches (i : ℕ) (f : Bool) (a b k kk : ℕ) : Prop :=
  i < T.nv ∧ T.vflag i = f ∧ T.va i = a ∧ T.vb i = b ∧ T.vk i = k ∧ T.vkk i = kk

instance (i : ℕ) (f : Bool) (a b k kk : ℕ) : Decidable (T.Matches i f a b k kk) := by
  unfold Matches; infer_instance

open Classical in
/-- The real-valued certificate of a numbered table certificate. -/
noncomputable def cert : Cert (Fin 64) (Fin 16) (Option ℕ) where
  top := top64
  bot := bot64
  chi := fun d => (chi64 d : ℝ)
  valid := fun a b d => T.valid a b d = true
  step := fun s g => s.bind fun k => T.step k g
  s0 := some 0
  φ := fun s g => match s with | some k => (T.phi k g : ℝ) / T.D | none => 0
  ψ := fun s => match s with | some k => (T.psi k : ℝ) / T.D | none => 0
  η := (T.eta : ℝ) / T.D
  C := (T.C : ℝ) / T.D
  R1 := fun d0 s ss => ∃ k kk, s = some k ∧ ss = some kk ∧ ((d0 : ℕ), k, kk) ∈ T.R1
  h1 := fun d0 s ss => match s, ss with | some k, some kk => (T.h1 d0 k kk : ℝ) / T.D | _, _ => 0
  R2 := fun f a b s ss => ∃ k kk i, s = some k ∧ ss = some kk ∧ T.Matches i f a b k kk
  h2 := fun f a b s ss => match s, ss with
    | some k, some kk => if h : ∃ i, T.Matches i f a b k kk then (T.hv (Nat.find h) : ℝ) / T.D else 0
    | _, _ => 0
  alive := fun s => s.isSome

theorem keys_strict (hk : T.checkKeys = true) : ∀ i j, i < j → j < T.nv → T.keyOf i < T.keyOf j := by
  simp only [checkKeys, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hk
  intro i j hij hj
  induction j with
  | zero => omega
  | succ j ih =>
    have step := hk.2 j (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | h
    · exact lt_trans (ih h (by omega)) step
    · subst h; exact step

theorem matches_unique (hk : T.checkKeys = true) {i j : ℕ} {f : Bool} {a b k kk : ℕ}
    (hi : T.Matches i f a b k kk) (hj : T.Matches j f a b k kk) : i = j := by
  have key_eq : T.keyOf i = T.keyOf j := by
    unfold keyOf
    rw [hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2,
      hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2]
  rcases lt_trichotomy i j with h | h | h
  · exact absurd key_eq (ne_of_lt (T.keys_strict hk i j h hj.1))
  · exact h
  · exact absurd key_eq.symm (ne_of_lt (T.keys_strict hk j i h hi.1))

open Classical in
theorem h2_eq (hk : T.checkKeys = true) {i : ℕ} {f : Bool} {a b : Fin 64} {k kk : ℕ}
    (hi : T.Matches i f a b k kk) : T.cert.h2 f a b (some k) (some kk) = (T.hv i : ℝ) / T.D := by
  have hex : ∃ i, T.Matches i f a b k kk := ⟨i, hi⟩
  show (if h : ∃ i, T.Matches i f a b k kk then (T.hv (Nat.find h) : ℝ) / T.D else 0) = _
  rw [dif_pos hex]
  rw [T.matches_unique hk (Nat.find_spec hex) hi]

open Classical in
theorem dite_eq (hk : T.checkKeys = true) {i : ℕ} {f : Bool} {a b k kk : ℕ}
    (hi : T.Matches i f a b k kk) :
    (if h : ∃ i, T.Matches i f a b k kk then (T.hv (Nat.find h) : ℝ) / T.D else 0) = (T.hv i : ℝ) / T.D := by
  have hex : ∃ i, T.Matches i f a b k kk := ⟨i, hi⟩
  rw [dif_pos hex, T.matches_unique hk (Nat.find_spec hex) hi]

theorem stepOK_spec {b k kk : ℕ} {h : ℤ} {fo : Bool} {extra : ℤ} {d j : ℕ}
    (hok : T.stepOK b k kk h fo extra (d, j) = true) {k2 kk2 : ℕ}
    (hk2 : T.step k (TabCert.topN d) = some k2) (hkk2 : T.step kk (TabCert.botN d) = some kk2) :
    T.Matches j fo b d k2 kk2 ∧ T.hv j ≤ h + T.phi kk (TabCert.botN d) - T.phi k (TabCert.topN d) + extra := by
  simp only [stepOK, hk2, hkk2, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hj, hf⟩, ha⟩, hb⟩, hk⟩, hkk⟩, hineq⟩ := hok
  exact ⟨⟨hj, hf, ha, hb, hk, hkk⟩, hineq⟩

theorem mem_conts {a b k kk d : ℕ} (hd : d < 64) (hv : T.valid a b d = true)
    (h1 : (T.step k (TabCert.topN d)).isSome) (h2 : (T.step kk (TabCert.botN d)).isSome) :
    d ∈ T.conts a b k kk := by
  simp only [conts, List.mem_filter, List.mem_range, Bool.and_eq_true]
  exact ⟨hd, ⟨hv, h1⟩, h2⟩

theorem mem_firsts {d0 d1 r k kk : ℕ} (hd1 : d1 < 64) (hr : r < 64) (hv : T.valid d0 d1 r = true)
    (h1 : (T.step k (TabCert.topN d1)).isSome) (h2 : (T.step kk (TabCert.botN d1)).isSome) :
    d1 ∈ T.firsts d0 k kk := by
  simp only [firsts, List.mem_filter, List.mem_range, Bool.and_eq_true, List.any_eq_true]
  exact ⟨hd1, ⟨⟨r, hr, hv⟩, h1⟩, h2⟩

/-- **Soundness of the numbered checker.** -/
theorem edges_of_check (hD : 0 < T.D) (h : T.check = true) : Edges T.cert := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hk, hs⟩, hf⟩, hn⟩, ht⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d0 ha hb
    simp only [cert, Option.bind_some] at ha hb ⊢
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
  · intro d0 d1 r s ss hR hv ha hb
    obtain ⟨k, kk, rfl, rfl, hmem⟩ := hR
    simp only [cert, Option.bind_some] at ha hb hv ⊢
    obtain ⟨k2, hk2⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨kk2, hkk2⟩ := Option.isSome_iff_exists.mp hb
    obtain ⟨n, hn1, hn2⟩ := List.getElem_of_mem hmem
    have hf' := (List.all_eq_true.mp hf) n (List.mem_range.mpr hn1)
    rw [List.getElem?_eq_getElem hn1, hn2] at hf'
    simp only [Bool.and_eq_true, beq_iff_eq] at hf'
    obtain ⟨hlist, hall⟩ := hf'
    have hd1 : (d1 : ℕ) ∈ T.firsts d0 k kk :=
      T.mem_firsts d1.isLt r.isLt hv (by rw [TabCert.topN_eq, hk2]; rfl) (by rw [TabCert.botN_eq, hkk2]; rfl)
    rw [← hlist] at hd1
    obtain ⟨⟨d1', j⟩, hdj, hd1'⟩ := List.mem_map.mp hd1
    simp only at hd1'
    subst hd1'
    have hok := (List.all_eq_true.mp hall) (d1, j) hdj
    obtain ⟨hm, hineq⟩ := T.stepOK_spec hok (by rw [TabCert.topN_eq]; exact hk2) (by rw [TabCert.botN_eq]; exact hkk2)
    rw [hk2, hkk2]
    refine ⟨⟨k2, kk2, j, rfl, rfl, hm⟩, ?_⟩
    dsimp only
    rw [T.dite_eq hk hm]
    have := TabCert.div_le_div_D hD hineq
    rw [TabCert.topN_eq, TabCert.botN_eq] at this
    push_cast at this ⊢
    rw [add_zero, sub_div, add_div] at this
    exact this
  · intro f a b d s ss hR hv ha hb
    obtain ⟨k, kk, i, rfl, rfl, hm⟩ := hR
    simp only [cert, Option.bind_some] at ha hb hv ⊢
    obtain ⟨k2, hk2⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨kk2, hkk2⟩ := Option.isSome_iff_exists.mp hb
    have hn' := (List.all_eq_true.mp hn) i (List.mem_range.mpr hm.1)
    simp only [Bool.and_eq_true, beq_iff_eq] at hn'
    obtain ⟨hlist, hall⟩ := hn'
    obtain ⟨_, hf, ha', hb', hk', hkk'⟩ := hm
    have hd : (d : ℕ) ∈ T.conts (T.va i) (T.vb i) (T.vk i) (T.vkk i) := by
      rw [ha', hb', hk', hkk']
      exact T.mem_conts d.isLt hv (by rw [TabCert.topN_eq, hk2]; rfl) (by rw [TabCert.botN_eq, hkk2]; rfl)
    rw [← hlist] at hd
    obtain ⟨⟨d', j⟩, hdj, hd'⟩ := List.mem_map.mp hd
    simp only at hd'
    subst hd'
    have hok := (List.all_eq_true.mp hall) (d, j) hdj
    rw [hb', hk', hkk'] at hok
    obtain ⟨hmj, hineq⟩ := T.stepOK_spec hok (by rw [TabCert.topN_eq]; exact hk2) (by rw [TabCert.botN_eq]; exact hkk2)
    rw [hk2, hkk2]
    refine ⟨⟨k2, kk2, j, rfl, rfl, hmj⟩, ?_⟩
    have hmi : T.Matches i f a b k kk := ⟨by assumption, hf, ha', hb', hk', hkk'⟩
    dsimp only
    rw [T.dite_eq hk hmj, T.dite_eq hk hmi]
    have := TabCert.div_le_div_D hD hineq
    rw [TabCert.topN_eq, TabCert.botN_eq, TabCert.chiN_eq] at this
    push_cast at this ⊢
    have e : ((T.hv i : ℝ) + T.phi kk (bot64 d) - T.phi k (top64 d) + (T.eta - T.D * chi64 b)) / T.D =
        (T.hv i : ℝ) / T.D + T.phi kk (bot64 d) / T.D - T.phi k (top64 d) / T.D + T.eta / T.D - chi64 b := by
      have : (T.D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
      field_simp
      ring
    rw [e] at this
    exact this
  · intro a b s ss hR
    obtain ⟨k, kk, i, rfl, rfl, hm⟩ := hR
    have ht' := (List.all_eq_true.mp ht) i (List.mem_range.mpr hm.1)
    obtain ⟨_, hf, _, _, hk', hkk'⟩ := hm
    rw [hf, hk', hkk'] at ht'
    simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at ht'
    have hmi : T.Matches i true a b k kk := ⟨by assumption, hf, by assumption, by assumption, hk', hkk'⟩
    show -((T.C : ℝ) / T.D) ≤ T.cert.h2 true a b (some k) (some kk) + (T.psi kk : ℝ) / T.D - (T.psi k : ℝ) / T.D
    rw [T.h2_eq hk hmi]
    have := TabCert.div_le_div_D hD ht'
    push_cast at this ⊢
    rw [sub_div, add_div, neg_div] at this
    exact this

end TabCert2

end StripRegular
