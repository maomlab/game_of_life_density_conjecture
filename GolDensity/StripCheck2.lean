import GolDensity.StripCheck

/-!
# A scalable checker for strip certificates ((L3), second part)

`TabCert` (`StripCheck`) looks vertices up in lists, which is linear.  Here the product vertices after
the first two letters are numbered `0 … nv - 1`, and vertex `i` carries one natural number `key i`
packing `(flag, a, b, k, kk)` (`vkey`).  The keys are strictly increasing, so a vertex is determined
by its number; `hv i` is its potential.  Every vertex lists its successors by number (`succ i`, pairs
`(d, j)`): the checker verifies that the listed letters are exactly the live continuations `d`, that
vertex `j` has the expected key, and the potential inequality.  The window set is given by the lists
`vlist a b` of letters `d` with `(a, b, d)` valid, so a vertex costs a few table reads per edge.

The per-vertex test `vertOK i` covers the key order, the successors and the terminal condition; the
soundness theorem `TabCert2.edges_of_vert` takes it for every `i < nv`, so a large certificate can be
checked in blocks of vertices (`UpTo`, `upTo_block`), each block a separate kernel computation.
-/

namespace StripRegular

/-- Pack a product vertex `(flag, a, b, k, kk)` (with `a, b < 64`, `k, kk < 2^24`) into a number. -/
def vkey (f : Bool) (a b k kk : ℕ) : ℕ := ((((if f then 1 else 0) * 64 + a) * 64 + b) * 2 ^ 24 + k) * 2 ^ 24 + kk

theorem vkey_decode (f : Bool) {a b k kk : ℕ} (ha : a < 64) (hb : b < 64) (hk : k < 2 ^ 24)
    (hkk : kk < 2 ^ 24) :
    (vkey f a b k kk / 2 ^ 60 == 1) = f ∧ vkey f a b k kk / 2 ^ 54 % 64 = a ∧
      vkey f a b k kk / 2 ^ 48 % 64 = b ∧ vkey f a b k kk / 2 ^ 24 % 2 ^ 24 = k ∧
      vkey f a b k kk % 2 ^ 24 = kk := by
  unfold vkey
  norm_num at hk hkk ⊢
  cases f <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    first | omega | (simp only [beq_iff_eq]; omega) | (simp only [beq_eq_false_iff_ne]; omega)

/-- A strip certificate with numbered vertices. -/
structure TabCert2 where
  D : ℕ
  step : ℕ → ℕ → Option ℕ
  phi : ℕ → ℕ → ℤ
  psi : ℕ → ℤ
  eta : ℤ
  C : ℤ
  vlist : ℕ → ℕ → List ℕ               -- the letters d with (a, b, d) a valid window
  h1 : ℕ → ℕ → ℕ → ℤ
  R1 : List (ℕ × ℕ × ℕ)
  nv : ℕ
  key : ℕ → ℕ
  hv : ℕ → ℤ
  succ : ℕ → List (ℕ × ℕ)
  first : ℕ → List (ℕ × ℕ)            -- for the n-th entry of R1: (d1, j)

namespace TabCert2

variable (T : TabCert2)

def valid (a b d : ℕ) : Bool := (T.vlist a b).contains d

def kf (i : ℕ) : Bool := T.key i / 2 ^ 60 == 1
def ka (i : ℕ) : ℕ := T.key i / 2 ^ 54 % 64
def kb (i : ℕ) : ℕ := T.key i / 2 ^ 48 % 64
def kk1 (i : ℕ) : ℕ := T.key i / 2 ^ 24 % 2 ^ 24
def kk2 (i : ℕ) : ℕ := T.key i % 2 ^ 24

/-- The live continuations from last letters `a, b` and states `k, kk`, in the order of `vlist`. -/
def conts (a b k kk : ℕ) : List ℕ :=
  (T.vlist a b).filter fun d => (T.step k (TabCert.topN d)).isSome && (T.step kk (TabCert.botN d)).isSome

/-- The successors of a start vertex `(d0, k, kk)`: second letters `d1` that begin a valid window,
with both successor states defined. -/
def firsts (d0 k kk : ℕ) : List ℕ :=
  (List.range 64).filter fun d1 => !(T.vlist d0 d1).isEmpty &&
    (T.step k (TabCert.topN d1)).isSome && (T.step kk (TabCert.botN d1)).isSome

def checkStart : Bool :=
  (List.range 64).all fun d0 =>
    match T.step 0 (TabCert.topN d0), T.step 0 (TabCert.botN d0) with
    | some k, some kk => decide ((d0, k, kk) ∈ T.R1) &&
        decide (T.h1 d0 k kk ≤ T.phi 0 (TabCert.botN d0) - T.phi 0 (TabCert.topN d0))
    | _, _ => true

/-- One step from vertex data `(·, b, k, kk, h)` to the listed successor `(d, j)`: vertex `j` must have
the key of `(flagOut, b, d, step k (top d), step kk (bot d))` and a small enough potential. -/
def stepOK (b k kk : ℕ) (h : ℤ) (flagOut : Bool) (extra : ℤ) (dj : ℕ × ℕ) : Bool :=
  match T.step k (TabCert.topN dj.1), T.step kk (TabCert.botN dj.1) with
  | some k2, some kk2 => decide (dj.2 < T.nv) && decide (k2 < 2 ^ 24) && decide (kk2 < 2 ^ 24) &&
      (T.key dj.2 == vkey flagOut b dj.1 k2 kk2) &&
      decide (T.hv dj.2 ≤ h + T.phi kk (TabCert.botN dj.1) - T.phi k (TabCert.topN dj.1) + extra)
  | _, _ => false

def checkFirst : Bool :=
  (List.range T.R1.length).all fun n =>
    match T.R1[n]? with
    | some (d0, k, kk) => decide (k < 2 ^ 24) && decide (kk < 2 ^ 24) &&
        ((T.first n).map Prod.fst == T.firsts d0 k kk) &&
        (T.first n).all (T.stepOK d0 k kk (T.h1 d0 k kk) false 0)
    | none => true

/-- The test at vertex `i`: key order, successors, terminal condition. -/
def vertOK (i : ℕ) : Bool :=
  (decide (T.nv ≤ i + 1) || decide (T.key i < T.key (i + 1))) &&
  ((T.succ i).map Prod.fst == T.conts (T.ka i) (T.kb i) (T.kk1 i) (T.kk2 i)) &&
  (T.succ i).all (T.stepOK (T.kb i) (T.kk1 i) (T.kk2 i) (T.hv i) true
      (T.eta - (T.D : ℤ) * TabCert.chiN (T.kb i))) &&
  (!T.kf i || decide (-T.C ≤ T.hv i + T.psi (T.kk2 i) - T.psi (T.kk1 i)))

/-- The whole check in one computation (for small certificates). -/
def check : Bool := T.checkStart && T.checkFirst && (List.range T.nv).all T.vertOK

/-- `p` holds below `n`. -/
def UpTo (p : ℕ → Bool) (n : ℕ) : Prop := ∀ i < n, p i = true

theorem upTo_zero (p : ℕ → Bool) : UpTo p 0 := fun _ h => absurd h (Nat.not_lt_zero _)

theorem upTo_block {p : ℕ → Bool} {a : ℕ} (h : UpTo p a) {B : ℕ} (hb : (List.range' a B).all p = true) :
    UpTo p (a + B) := by
  intro i hi
  by_cases hia : i < a
  · exact h i hia
  · exact (List.all_eq_true.mp hb) i (List.mem_range'_1.mpr ⟨by omega, hi⟩)

theorem upTo_mono {p : ℕ → Bool} {a b : ℕ} (h : UpTo p a) (hab : b ≤ a) : UpTo p b :=
  fun i hi => h i (by omega)

/-- Vertex `i` carries the data `(f, a, b, k, kk)`. -/
def Matches (i : ℕ) (f : Bool) (a b k kk : ℕ) : Prop :=
  i < T.nv ∧ T.key i = vkey f a b k kk ∧ a < 64 ∧ b < 64 ∧ k < 2 ^ 24 ∧ kk < 2 ^ 24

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

theorem keys_strict (hv : UpTo T.vertOK T.nv) : ∀ i j, i < j → j < T.nv → T.key i < T.key j := by
  have step : ∀ i, i + 1 < T.nv → T.key i < T.key (i + 1) := by
    intro i hi
    have h := hv i (by omega)
    simp only [vertOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h.1.1.1 with h' | h'
    · omega
    · exact h'
  intro i j hij hj
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | h
    · exact lt_trans (ih h (by omega)) (step j hj)
    · subst h; exact step i hj

theorem matches_unique (hv : UpTo T.vertOK T.nv) {i j : ℕ} {f : Bool} {a b k kk : ℕ}
    (hi : T.Matches i f a b k kk) (hj : T.Matches j f a b k kk) : i = j := by
  have key_eq : T.key i = T.key j := by rw [hi.2.1, hj.2.1]
  rcases lt_trichotomy i j with h | h | h
  · exact absurd key_eq (ne_of_lt (T.keys_strict hv i j h hj.1))
  · exact h
  · exact absurd key_eq.symm (ne_of_lt (T.keys_strict hv j i h hi.1))

theorem decode {i : ℕ} {f : Bool} {a b k kk : ℕ} (hi : T.Matches i f a b k kk) :
    T.kf i = f ∧ T.ka i = a ∧ T.kb i = b ∧ T.kk1 i = k ∧ T.kk2 i = kk := by
  obtain ⟨_, hkey, ha, hb, hk, hkk⟩ := hi
  unfold kf ka kb kk1 kk2
  rw [hkey]
  exact vkey_decode f ha hb hk hkk

open Classical in
theorem dite_eq (hv : UpTo T.vertOK T.nv) {i : ℕ} {f : Bool} {a b k kk : ℕ}
    (hi : T.Matches i f a b k kk) :
    (if h : ∃ i, T.Matches i f a b k kk then (T.hv (Nat.find h) : ℝ) / T.D else 0) = (T.hv i : ℝ) / T.D := by
  have hex : ∃ i, T.Matches i f a b k kk := ⟨i, hi⟩
  rw [dif_pos hex, T.matches_unique hv (Nat.find_spec hex) hi]

theorem stepOK_spec {b k kk : ℕ} {h : ℤ} {fo : Bool} {extra : ℤ} {d j : ℕ} (hb : b < 64) (hd : d < 64)
    (hok : T.stepOK b k kk h fo extra (d, j) = true) {k2 kk2 : ℕ}
    (hk2 : T.step k (TabCert.topN d) = some k2) (hkk2 : T.step kk (TabCert.botN d) = some kk2) :
    T.Matches j fo b d k2 kk2 ∧ T.hv j ≤ h + T.phi kk (TabCert.botN d) - T.phi k (TabCert.topN d) + extra := by
  simp only [stepOK, hk2, hkk2, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hj, hk2'⟩, hkk2'⟩, hkey⟩, hineq⟩ := hok
  exact ⟨⟨hj, hkey, hb, hd, hk2', hkk2'⟩, hineq⟩

theorem mem_conts {a b k kk d : ℕ} (hv : T.valid a b d = true)
    (h1 : (T.step k (TabCert.topN d)).isSome) (h2 : (T.step kk (TabCert.botN d)).isSome) :
    d ∈ T.conts a b k kk := by
  simp only [valid, List.contains_iff_mem] at hv
  simp only [conts, List.mem_filter, Bool.and_eq_true]
  exact ⟨hv, h1, h2⟩

theorem mem_firsts {d0 d1 r k kk : ℕ} (hd1 : d1 < 64) (hv : T.valid d0 d1 r = true)
    (h1 : (T.step k (TabCert.topN d1)).isSome) (h2 : (T.step kk (TabCert.botN d1)).isSome) :
    d1 ∈ T.firsts d0 k kk := by
  simp only [valid, List.contains_iff_mem] at hv
  simp only [firsts, List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff]
  exact ⟨hd1, ⟨List.ne_nil_of_mem hv, h1⟩, h2⟩

open Classical in
/-- **Soundness of the numbered checker**, with the vertex test given for every vertex. -/
theorem edges_of_vert (hD : 0 < T.D) (hs : T.checkStart = true) (hf : T.checkFirst = true)
    (hv : UpTo T.vertOK T.nv) : Edges T.cert := by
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
  · intro d0 d1 r s ss hR hval ha hb
    obtain ⟨k, kk, rfl, rfl, hmem⟩ := hR
    simp only [cert, Option.bind_some] at ha hb hval ⊢
    obtain ⟨k2, hk2⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨kk2, hkk2⟩ := Option.isSome_iff_exists.mp hb
    obtain ⟨n, hn1, hn2⟩ := List.getElem_of_mem hmem
    have hf' := (List.all_eq_true.mp hf) n (List.mem_range.mpr hn1)
    rw [List.getElem?_eq_getElem hn1, hn2] at hf'
    simp only [Bool.and_eq_true, beq_iff_eq] at hf'
    obtain ⟨⟨_, hlist⟩, hall⟩ := hf'
    have hd1 : (d1 : ℕ) ∈ T.firsts d0 k kk :=
      T.mem_firsts d1.isLt hval (by rw [TabCert.topN_eq, hk2]; rfl) (by rw [TabCert.botN_eq, hkk2]; rfl)
    rw [← hlist] at hd1
    obtain ⟨⟨d1', j⟩, hdj, hd1'⟩ := List.mem_map.mp hd1
    simp only at hd1'
    subst hd1'
    have hok := (List.all_eq_true.mp hall) (d1, j) hdj
    obtain ⟨hm, hineq⟩ := T.stepOK_spec d0.isLt d1.isLt hok (by rw [TabCert.topN_eq]; exact hk2)
      (by rw [TabCert.botN_eq]; exact hkk2)
    rw [hk2, hkk2]
    refine ⟨⟨k2, kk2, j, rfl, rfl, hm⟩, ?_⟩
    dsimp only
    rw [T.dite_eq hv hm]
    have := TabCert.div_le_div_D hD hineq
    rw [TabCert.topN_eq, TabCert.botN_eq] at this
    push_cast at this ⊢
    rw [add_zero, sub_div, add_div] at this
    exact this
  · intro f a b d s ss hR hval ha hb
    obtain ⟨k, kk, i, rfl, rfl, hm⟩ := hR
    simp only [cert, Option.bind_some] at ha hb hval ⊢
    obtain ⟨k2, hk2⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨kk2, hkk2⟩ := Option.isSome_iff_exists.mp hb
    have hvi := hv i hm.1
    obtain ⟨hf', ha', hb', hk', hkk'⟩ := T.decode hm
    simp only [vertOK, Bool.and_eq_true, beq_iff_eq] at hvi
    obtain ⟨⟨⟨_, hlist⟩, hall⟩, _⟩ := hvi
    rw [ha', hb', hk', hkk'] at hlist
    rw [hb', hk', hkk'] at hall
    have hd : (d : ℕ) ∈ T.conts a b k kk :=
      T.mem_conts hval (by rw [TabCert.topN_eq, hk2]; rfl) (by rw [TabCert.botN_eq, hkk2]; rfl)
    rw [← hlist] at hd
    obtain ⟨⟨d', j⟩, hdj, hd'⟩ := List.mem_map.mp hd
    simp only at hd'
    subst hd'
    have hok := (List.all_eq_true.mp hall) (d, j) hdj
    obtain ⟨hmj, hineq⟩ := T.stepOK_spec b.isLt d.isLt hok (by rw [TabCert.topN_eq]; exact hk2)
      (by rw [TabCert.botN_eq]; exact hkk2)
    rw [hk2, hkk2]
    refine ⟨⟨k2, kk2, j, rfl, rfl, hmj⟩, ?_⟩
    dsimp only
    rw [T.dite_eq hv hmj, T.dite_eq hv hm]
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
    have hvi := hv i hm.1
    obtain ⟨hf', _, _, hk', hkk'⟩ := T.decode hm
    simp only [vertOK, Bool.and_eq_true] at hvi
    have ht' := hvi.2
    rw [hf', hk', hkk'] at ht'
    simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at ht'
    show -((T.C : ℝ) / T.D) ≤ T.cert.h2 true a b (some k) (some kk) + (T.psi kk : ℝ) / T.D - (T.psi k : ℝ) / T.D
    show _ ≤ (if h : ∃ i, T.Matches i true a b k kk then (T.hv (Nat.find h) : ℝ) / T.D else 0) + _ - _
    rw [T.dite_eq hv hm]
    have := TabCert.div_le_div_D hD ht'
    push_cast at this ⊢
    rw [sub_div, add_div, neg_div] at this
    exact this

theorem upTo_of_check (h : T.check = true) : UpTo T.vertOK T.nv := by
  intro i hi
  simp only [check, Bool.and_eq_true] at h
  exact (List.all_eq_true.mp h.2) i (List.mem_range.mpr hi)

/-- **Soundness of the numbered checker** (whole check). -/
theorem edges_of_check (hD : 0 < T.D) (h : T.check = true) : Edges T.cert := by
  have hv := T.upTo_of_check h
  simp only [check, Bool.and_eq_true] at h
  exact T.edges_of_vert hD h.1.1 h.1.2 hv

end TabCert2

end StripRegular
