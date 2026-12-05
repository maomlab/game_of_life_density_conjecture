import GolDensity.StripCode

/-!
# A Boolean checker for strip certificates over letter codes ((L3), first part)

A *table certificate* gives, as computable functions on natural numbers, the skeleton transitions
(`none` = reject), integer weights `φ`, `ψ`, slack `η` and level `C` (all in units of `1/D`), a window
test, and the product-graph potentials `h1`, `h2` on explicit lists of vertices (`R1`, `R2`).  The
checker `TabCert.check` verifies the four conditions of `StripRegular.Edges` in integer arithmetic:
the start vertices, the first and the later steps from every listed vertex (each successor must be
listed, with a small enough potential), and the terminal condition.  `TabCert.edges_of_check` turns a
successful check into `Edges` for the associated real certificate `TabCert.cert`, so
`period2_density_of_code_cert` applies.

The functions are arbitrary; efficient data structures for large certificates (balanced lookup trees,
data split across modules) are a separate concern.
-/

namespace StripRegular

/-- A strip certificate given by tables over codes. -/
structure TabCert where
  D : ℕ
  step : ℕ → ℕ → Option ℕ          -- skeleton state, row-pair code → next state (none: reject)
  phi : ℕ → ℕ → ℤ
  psi : ℕ → ℤ
  eta : ℤ
  C : ℤ
  valid : ℕ → ℕ → ℕ → Bool          -- window test on column-letter codes
  h1 : ℕ → ℕ → ℕ → ℤ               -- (d0, k, kk)
  h2 : Bool → ℕ → ℕ → ℕ → ℕ → ℤ    -- (flag, a, b, k, kk)
  R1 : List (ℕ × ℕ × ℕ)
  R2 : List (Bool × ℕ × ℕ × ℕ × ℕ)

namespace TabCert

variable (T : TabCert)

/-- Excess of the middle cell of a column-letter code, as an integer function on `ℕ`. -/
def chiN (d : ℕ) : ℤ :=
  if bitk d 1 = 1 ∧ bitk d 4 = 1 then 1 else if bitk d 1 = 0 ∧ bitk d 4 = 0 then -1 else 0

def topN (d : ℕ) : ℕ := bitk d 0 + 2 * bitk d 1 + 4 * bitk d 3 + 8 * bitk d 4
def botN (d : ℕ) : ℕ := bitk d 1 + 2 * bitk d 2 + 4 * bitk d 4 + 8 * bitk d 5

def checkStart : Bool :=
  (List.range 64).all fun d0 =>
    match T.step 0 (topN d0), T.step 0 (botN d0) with
    | some k, some kk => decide ((d0, k, kk) ∈ T.R1) &&
        decide (T.h1 d0 k kk ≤ T.phi 0 (botN d0) - T.phi 0 (topN d0))
    | _, _ => true

def checkFirst : Bool :=
  T.R1.all fun ⟨d0, k, kk⟩ =>
    (List.range 64).all fun d1 =>
      (List.range 64).all fun r =>
        if T.valid d0 d1 r then
          match T.step k (topN d1), T.step kk (botN d1) with
          | some k2, some kk2 => decide ((false, d0, d1, k2, kk2) ∈ T.R2) &&
              decide (T.h2 false d0 d1 k2 kk2 ≤ T.h1 d0 k kk + T.phi kk (botN d1) - T.phi k (topN d1))
          | _, _ => true
        else true

def checkNext : Bool :=
  T.R2.all fun ⟨f, a, b, k, kk⟩ =>
    (List.range 64).all fun d =>
      if T.valid a b d then
        match T.step k (topN d), T.step kk (botN d) with
        | some k2, some kk2 => decide ((true, b, d, k2, kk2) ∈ T.R2) &&
            decide (T.h2 true b d k2 kk2 ≤
              T.h2 f a b k kk + T.phi kk (botN d) - T.phi k (topN d) + T.eta - (T.D : ℤ) * chiN b)
        | _, _ => true
      else true

def checkTerm : Bool :=
  T.R2.all fun ⟨f, a, b, k, kk⟩ =>
    !f || decide (-T.C ≤ T.h2 true a b k kk + T.psi kk - T.psi k)

/-- The checker. -/
def check : Bool := T.checkStart && T.checkFirst && T.checkNext && T.checkTerm

/-- The real-valued certificate of a table certificate: skeleton states `Option ℕ` (`none` = reject,
start `some 0`), letters as `Fin 64` / `Fin 16` codes, values divided by `D`. -/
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
  R2 := fun f a b s ss => ∃ k kk, s = some k ∧ ss = some kk ∧ (f, (a : ℕ), (b : ℕ), k, kk) ∈ T.R2
  h2 := fun f a b s ss => match s, ss with | some k, some kk => (T.h2 f a b k kk : ℝ) / T.D | _, _ => 0
  alive := fun s => s.isSome

theorem topN_eq (d : Fin 64) : topN d = (top64 d : ℕ) := rfl
theorem botN_eq (d : Fin 64) : botN d = (bot64 d : ℕ) := rfl
theorem chiN_eq (d : Fin 64) : chiN d = chi64 d := rfl

theorem div_le_div_D {D : ℕ} (hD : 0 < D) {a b : ℤ} (h : a ≤ b) : (a : ℝ) / D ≤ (b : ℝ) / D := by
  have : (0 : ℝ) < D := by exact_mod_cast hD
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) this.le

/-- **Soundness of the checker**: a successful check gives the edge conditions of the real
certificate. -/
theorem edges_of_check (hD : 0 < T.D) (h : T.check = true) : Edges T.cert := by
  have hD' : (0 : ℝ) < T.D := by exact_mod_cast hD
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hs, hf⟩, hn⟩, ht⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d0 ha hb
    simp only [cert, Option.bind_some] at ha hb ⊢
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨kk, hkk⟩ := Option.isSome_iff_exists.mp hb
    have hs' := (List.all_eq_true.mp hs) d0 (List.mem_range.mpr d0.isLt)
    rw [topN_eq, botN_eq, hk, hkk] at hs'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs'
    rw [hk, hkk]
    refine ⟨⟨k, kk, rfl, rfl, hs'.1⟩, ?_⟩
    have := div_le_div_D hD hs'.2
    push_cast at this ⊢
    rw [sub_div] at this
    exact this
  · intro d0 d1 r s ss hR hv ha hb
    obtain ⟨k, kk, rfl, rfl, hmem⟩ := hR
    simp only [cert, Option.bind_some] at ha hb hv ⊢
    obtain ⟨k2, hk2⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨kk2, hkk2⟩ := Option.isSome_iff_exists.mp hb
    have hf' := (List.all_eq_true.mp hf) (d0, k, kk) hmem
    simp only at hf'
    have h1' := (List.all_eq_true.mp hf') d1 (List.mem_range.mpr d1.isLt)
    have h2' := (List.all_eq_true.mp h1') r (List.mem_range.mpr r.isLt)
    simp only [hv, ↓reduceIte] at h2'
    rw [topN_eq, botN_eq, hk2, hkk2] at h2'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2'
    rw [hk2, hkk2]
    refine ⟨⟨k2, kk2, rfl, rfl, h2'.1⟩, ?_⟩
    have := div_le_div_D hD h2'.2
    push_cast at this ⊢
    rw [sub_div, add_div] at this
    exact this
  · intro f a b d s ss hR hv ha hb
    obtain ⟨k, kk, rfl, rfl, hmem⟩ := hR
    simp only [cert, Option.bind_some] at ha hb hv ⊢
    obtain ⟨k2, hk2⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨kk2, hkk2⟩ := Option.isSome_iff_exists.mp hb
    have hn' := (List.all_eq_true.mp hn) (f, a, b, k, kk) hmem
    simp only at hn'
    have h1' := (List.all_eq_true.mp hn') d (List.mem_range.mpr d.isLt)
    simp only [hv, ↓reduceIte] at h1'
    rw [topN_eq, botN_eq, hk2, hkk2] at h1'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1'
    rw [hk2, hkk2]
    refine ⟨⟨k2, kk2, rfl, rfl, h1'.1⟩, ?_⟩
    have := div_le_div_D hD h1'.2
    rw [chiN_eq] at this
    push_cast at this ⊢
    have e : ((T.h2 f a b k kk : ℝ) + T.phi kk (bot64 d) - T.phi k (top64 d) + T.eta - T.D * chi64 b) / T.D =
        (T.h2 f a b k kk : ℝ) / T.D + T.phi kk (bot64 d) / T.D - T.phi k (top64 d) / T.D + T.eta / T.D -
          chi64 b := by
      field_simp
    rw [e] at this
    exact this
  · intro a b s ss hR
    obtain ⟨k, kk, rfl, rfl, hmem⟩ := hR
    have ht' := (List.all_eq_true.mp ht) (true, a, b, k, kk) hmem
    simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at ht'
    simp only [cert]
    have := div_le_div_D hD ht'
    push_cast at this ⊢
    rw [sub_div, add_div, neg_div] at this
    exact this

end TabCert

end StripRegular
