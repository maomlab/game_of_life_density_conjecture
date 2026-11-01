import GolDensity.SpaceTimeSharp
import GolDensity.Certs.CertST1x1x1w44Data
import GolDensity.Certs.CertST1x1x1w44Bnb0
import GolDensity.Certs.CertST1xm1x1w44Data
import GolDensity.Certs.CertST1xm1x1w44Bnb0
import GolDensity.Certs.CertSTm1x1x1w44Data
import GolDensity.Certs.CertSTm1x1x1w44Bnb0
import GolDensity.Certs.CertSTm1xm1x1w44Data
import GolDensity.Certs.CertSTm1xm1x1w44Bnb0

/-!
# Diagonal motion at the speed of light: the maximal density is exactly `1/3`

An oscillator `x` with `life x` equal to `x` moved by `(±1, ±1)` moves diagonally by one cell per
generation, the speed of light.  The space-time certificates on a `4 × 4` window
(`search/st_export.py a b 1 4 4 ... 1/3`) give density at most `1/3`.  The bound is attained by a
still life found by SAT on the `6 × 6` torus: two of every six diagonals are live
(`i - j ≡ 1, 3 mod 6`).  It is invariant under `(1, 1)`, so `life x = x` is `x` moved by `(1, 1)`:
the densest diagonal light-speed patterns need not move at all.  (The proofs below treat it as an
oscillator of period `6`, which it is trivially.)  Together with `st_period_density_sup` this settles the maximal density for
every vector `(a, b, 1)`, `|a|, |b| ≤ 1`: `1/2`, except `1/3` for the diagonal ones.
-/

open Finset

set_option maxRecDepth 100000

/-- Translation of a doubly periodic configuration onto another one, from one tile. -/
theorem perConfig_shift2 (m₁ m₂ s t : ℕ) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (d : ℤ × ℤ)
    (h : ∀ a ∈ range m₁, ∀ c ∈ range m₂,
      perConfig m₁ m₂ s ((a : ℤ) + d.1, (c : ℤ) + d.2) = perConfig m₁ m₂ t ((a : ℤ), (c : ℤ))) :
    ∀ w, perConfig m₁ m₂ s (w + d) = perConfig m₁ m₂ t w := by
  intro w
  have h1 : perConfig m₁ m₂ s (w + d) =
      perConfig m₁ m₂ s ((w.1 % m₁) + d.1, (w.2 % m₂) + d.2) := by
    rw [perConfig_add]; rfl
  have h2 := perConfig_mod m₁ m₂ t w
  have e₁ : 0 ≤ w.1 % (m₁ : ℤ) := Int.emod_nonneg _ (by omega)
  have e₂ : 0 ≤ w.2 % (m₂ : ℤ) := Int.emod_nonneg _ (by omega)
  have l₁ : w.1 % (m₁ : ℤ) < m₁ := Int.emod_lt_of_pos _ (by omega)
  have l₂ : w.2 % (m₂ : ℤ) < m₂ := Int.emod_lt_of_pos _ (by omega)
  have := h (w.1 % (m₁ : ℤ)).toNat (by simp; omega) (w.2 % (m₂ : ℤ)).toNat (by simp; omega)
  rw [Int.toNat_of_nonneg e₁, Int.toNat_of_nonneg e₂] at this
  rw [h1, h2, this]

/-! ### `(1, 1)` -/

theorem certST1x1x1w44_static : certST1x1x1w44.checkStatic = true := by decide +kernel

theorem certST1x1x1w44_bnb : bdfs certST1x1x1w44.base.c certST1x1x1w44.base.W.length 0 certST1x1x1w44.mfactors = true := by
  show bdfs certST1x1x1w44.base.c (10 + 6) 0 certST1x1x1w44.mfactors = true
  refine bdfs_of_prefixes _ 10 6 0 _ (fun l hl => ?_)
  rcases l with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5
  exacts [certST1x1x1w44_p0, certST1x1x1w44_p1, certST1x1x1w44_p2, certST1x1x1w44_p3, certST1x1x1w44_p4, certST1x1x1w44_p5, certST1x1x1w44_p6, certST1x1x1w44_p7, certST1x1x1w44_p8, certST1x1x1w44_p9, certST1x1x1w44_p10, certST1x1x1w44_p11, certST1x1x1w44_p12, certST1x1x1w44_p13, certST1x1x1w44_p14, certST1x1x1w44_p15, certST1x1x1w44_p16, certST1x1x1w44_p17, certST1x1x1w44_p18, certST1x1x1w44_p19, certST1x1x1w44_p20, certST1x1x1w44_p21, certST1x1x1w44_p22, certST1x1x1w44_p23, certST1x1x1w44_p24, certST1x1x1w44_p25, certST1x1x1w44_p26, certST1x1x1w44_p27, certST1x1x1w44_p28, certST1x1x1w44_p29, certST1x1x1w44_p30, certST1x1x1w44_p31, certST1x1x1w44_p32, certST1x1x1w44_p33, certST1x1x1w44_p34, certST1x1x1w44_p35, certST1x1x1w44_p36, certST1x1x1w44_p37, certST1x1x1w44_p38, certST1x1x1w44_p39, certST1x1x1w44_p40, certST1x1x1w44_p41, certST1x1x1w44_p42, certST1x1x1w44_p43, certST1x1x1w44_p44, certST1x1x1w44_p45, certST1x1x1w44_p46, certST1x1x1w44_p47, certST1x1x1w44_p48, certST1x1x1w44_p49, certST1x1x1w44_p50, certST1x1x1w44_p51, certST1x1x1w44_p52, certST1x1x1w44_p53, certST1x1x1w44_p54, certST1x1x1w44_p55, certST1x1x1w44_p56, certST1x1x1w44_p57, certST1x1x1w44_p58, certST1x1x1w44_p59, certST1x1x1w44_p60, certST1x1x1w44_p61, certST1x1x1w44_p62, certST1x1x1w44_p63]

theorem certST1x1x1w44_sound : certST1x1x1w44.Sound := certST1x1x1w44.sound certST1x1x1w44_static certST1x1x1w44_bnb

theorem certST1x1x1w44_valid : certST1x1x1w44.base.validT certST1x1x1w44.S = true := by
  have h := certST1x1x1w44_static
  simp only [SCert.checkStatic, Bool.and_eq_true] at h
  exact h.1.1

theorem certST1x1x1w44_life : certST1x1x1w44.base.cons.all (fun K => K.kind == .life) = true := by decide +kernel

theorem stBound_1x1 : STBound (1, 1) 1 (1 / 3) := by
  intro p hp x hx hsx
  have h := SCert.oscillator_density_le certST1x1x1w44 certST1x1x1w44_valid certST1x1x1w44_sound certST1x1x1w44_life
    p hp x hx (1, 1) 1 rfl hsx
  have hc : (certST1x1x1w44.base.c : ℝ) / certST1x1x1w44.base.den = 1 / 3 := by
    norm_num [certST1x1x1w44, certST1x1x1w44Base]
  simpa only [hc] using h

def dsTiles_1x1 : List ℕ := [5943756042, 5943756042, 5943756042, 5943756042, 5943756042, 5943756042, 5943756042]

def dsX_1x1 (k : ℕ) : Config := perConfig 6 6 (dsTiles_1x1.getD k 0)

set_option maxHeartbeats 0 in
theorem ds_steps_1x1 : ∀ k ∈ range 6, ∀ a ∈ range 6, ∀ c ∈ range 6,
    life (dsX_1x1 k) ((a : ℤ), (c : ℤ)) = dsX_1x1 (k + 1) ((a : ℤ), (c : ℤ)) := by
  decide +kernel

theorem life_dsX_1x1 (k : ℕ) (hk : k < 6) : life (dsX_1x1 k) = dsX_1x1 (k + 1) :=
  life_perConfig_eq 6 6 _ _ (by norm_num) (by norm_num) (ds_steps_1x1 k (Finset.mem_range.mpr hk))

theorem iterate_dsX_1x1 : ∀ k ≤ 6, life^[k] (dsX_1x1 0) = dsX_1x1 k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [Function.iterate_succ_apply', ih (by omega), life_dsX_1x1 k (by omega)]

theorem dsX_period_1x1 : life^[6] (dsX_1x1 0) = dsX_1x1 0 := by
  rw [iterate_dsX_1x1 6 le_rfl]; rfl

set_option maxHeartbeats 0 in
theorem dsX_move_1x1 : ∀ w, (life^[1] (dsX_1x1 0)) (w + (1, 1)) = dsX_1x1 0 w := by
  rw [iterate_dsX_1x1 1 (by norm_num)]
  exact perConfig_shift2 6 6 _ _ (by norm_num) (by norm_num) _ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem liveCount_dsX_1x1 (k : ℕ) (hk : k < 6) (n : ℕ) :
    (liveCount (dsX_1x1 k) (box (0, 0) (6 * n)) : ℝ) = 12 * n ^ 2 := by
  have h : ∀ k < 6, ∑ i ∈ range 6, ∑ j ∈ range 6,
      (if dsX_1x1 k ((i : ℤ), (j : ℤ)) then (1 : ℕ) else 0) = 12 := by
    decide +kernel
  have := liveCount_perConfig 6 6 (dsTiles_1x1.getD k 0) 6 _ dvd_rfl dvd_rfl (h k hk) n
  rw [dsX_1x1, this]
  push_cast; ring

theorem density_dsX_1x1 (n : ℕ) (hn : 1 ≤ n) :
    phaseAvgDensity (dsX_1x1 0) 6 (0, 0) (6 * n) = 1 / 3 := by
  unfold phaseAvgDensity
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [iterate_dsX_1x1 0 (by norm_num), iterate_dsX_1x1 1 (by norm_num),
    iterate_dsX_1x1 2 (by norm_num), iterate_dsX_1x1 3 (by norm_num),
    iterate_dsX_1x1 4 (by norm_num), iterate_dsX_1x1 5 (by norm_num),
    liveCount_dsX_1x1 0 (by norm_num), liveCount_dsX_1x1 1 (by norm_num),
    liveCount_dsX_1x1 2 (by norm_num), liveCount_dsX_1x1 3 (by norm_num),
    liveCount_dsX_1x1 4 (by norm_num), liveCount_dsX_1x1 5 (by norm_num)]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  push_cast
  field_simp
  ring

theorem not_stBound_1x1 (c : ℝ) (hc : c < 1 / 3) : ¬ STBound (1, 1) 1 c := by
  intro h
  obtain ⟨N, hN⟩ := h 6 (by norm_num) (dsX_1x1 0) dsX_period_1x1 dsX_move_1x1
    ((1 / 3 - c) / 2) (by linarith)
  have h1 := hN (6 * (N + 1)) (by omega) (0, 0)
  rw [density_dsX_1x1 (N + 1) (by omega)] at h1
  linarith

/-! ### `(1, -1)` -/

theorem certST1xm1x1w44_static : certST1xm1x1w44.checkStatic = true := by decide +kernel

theorem certST1xm1x1w44_bnb : bdfs certST1xm1x1w44.base.c certST1xm1x1w44.base.W.length 0 certST1xm1x1w44.mfactors = true := by
  show bdfs certST1xm1x1w44.base.c (10 + 6) 0 certST1xm1x1w44.mfactors = true
  refine bdfs_of_prefixes _ 10 6 0 _ (fun l hl => ?_)
  rcases l with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5
  exacts [certST1xm1x1w44_p0, certST1xm1x1w44_p1, certST1xm1x1w44_p2, certST1xm1x1w44_p3, certST1xm1x1w44_p4, certST1xm1x1w44_p5, certST1xm1x1w44_p6, certST1xm1x1w44_p7, certST1xm1x1w44_p8, certST1xm1x1w44_p9, certST1xm1x1w44_p10, certST1xm1x1w44_p11, certST1xm1x1w44_p12, certST1xm1x1w44_p13, certST1xm1x1w44_p14, certST1xm1x1w44_p15, certST1xm1x1w44_p16, certST1xm1x1w44_p17, certST1xm1x1w44_p18, certST1xm1x1w44_p19, certST1xm1x1w44_p20, certST1xm1x1w44_p21, certST1xm1x1w44_p22, certST1xm1x1w44_p23, certST1xm1x1w44_p24, certST1xm1x1w44_p25, certST1xm1x1w44_p26, certST1xm1x1w44_p27, certST1xm1x1w44_p28, certST1xm1x1w44_p29, certST1xm1x1w44_p30, certST1xm1x1w44_p31, certST1xm1x1w44_p32, certST1xm1x1w44_p33, certST1xm1x1w44_p34, certST1xm1x1w44_p35, certST1xm1x1w44_p36, certST1xm1x1w44_p37, certST1xm1x1w44_p38, certST1xm1x1w44_p39, certST1xm1x1w44_p40, certST1xm1x1w44_p41, certST1xm1x1w44_p42, certST1xm1x1w44_p43, certST1xm1x1w44_p44, certST1xm1x1w44_p45, certST1xm1x1w44_p46, certST1xm1x1w44_p47, certST1xm1x1w44_p48, certST1xm1x1w44_p49, certST1xm1x1w44_p50, certST1xm1x1w44_p51, certST1xm1x1w44_p52, certST1xm1x1w44_p53, certST1xm1x1w44_p54, certST1xm1x1w44_p55, certST1xm1x1w44_p56, certST1xm1x1w44_p57, certST1xm1x1w44_p58, certST1xm1x1w44_p59, certST1xm1x1w44_p60, certST1xm1x1w44_p61, certST1xm1x1w44_p62, certST1xm1x1w44_p63]

theorem certST1xm1x1w44_sound : certST1xm1x1w44.Sound := certST1xm1x1w44.sound certST1xm1x1w44_static certST1xm1x1w44_bnb

theorem certST1xm1x1w44_valid : certST1xm1x1w44.base.validT certST1xm1x1w44.S = true := by
  have h := certST1xm1x1w44_static
  simp only [SCert.checkStatic, Bool.and_eq_true] at h
  exact h.1.1

theorem certST1xm1x1w44_life : certST1xm1x1w44.base.cons.all (fun K => K.kind == .life) = true := by decide +kernel

theorem stBound_1xm1 : STBound (1, -1) 1 (1 / 3) := by
  intro p hp x hx hsx
  have h := SCert.oscillator_density_le certST1xm1x1w44 certST1xm1x1w44_valid certST1xm1x1w44_sound certST1xm1x1w44_life
    p hp x hx (1, -1) 1 rfl hsx
  have hc : (certST1xm1x1w44.base.c : ℝ) / certST1xm1x1w44.base.den = 1 / 3 := by
    norm_num [certST1xm1x1w44, certST1xm1x1w44Base]
  simpa only [hc] using h

def dsTiles_1xm1 : List ℕ := [22150521162, 22150521162, 22150521162, 22150521162, 22150521162, 22150521162, 22150521162]

def dsX_1xm1 (k : ℕ) : Config := perConfig 6 6 (dsTiles_1xm1.getD k 0)

set_option maxHeartbeats 0 in
theorem ds_steps_1xm1 : ∀ k ∈ range 6, ∀ a ∈ range 6, ∀ c ∈ range 6,
    life (dsX_1xm1 k) ((a : ℤ), (c : ℤ)) = dsX_1xm1 (k + 1) ((a : ℤ), (c : ℤ)) := by
  decide +kernel

theorem life_dsX_1xm1 (k : ℕ) (hk : k < 6) : life (dsX_1xm1 k) = dsX_1xm1 (k + 1) :=
  life_perConfig_eq 6 6 _ _ (by norm_num) (by norm_num) (ds_steps_1xm1 k (Finset.mem_range.mpr hk))

theorem iterate_dsX_1xm1 : ∀ k ≤ 6, life^[k] (dsX_1xm1 0) = dsX_1xm1 k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [Function.iterate_succ_apply', ih (by omega), life_dsX_1xm1 k (by omega)]

theorem dsX_period_1xm1 : life^[6] (dsX_1xm1 0) = dsX_1xm1 0 := by
  rw [iterate_dsX_1xm1 6 le_rfl]; rfl

set_option maxHeartbeats 0 in
theorem dsX_move_1xm1 : ∀ w, (life^[1] (dsX_1xm1 0)) (w + (1, -1)) = dsX_1xm1 0 w := by
  rw [iterate_dsX_1xm1 1 (by norm_num)]
  exact perConfig_shift2 6 6 _ _ (by norm_num) (by norm_num) _ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem liveCount_dsX_1xm1 (k : ℕ) (hk : k < 6) (n : ℕ) :
    (liveCount (dsX_1xm1 k) (box (0, 0) (6 * n)) : ℝ) = 12 * n ^ 2 := by
  have h : ∀ k < 6, ∑ i ∈ range 6, ∑ j ∈ range 6,
      (if dsX_1xm1 k ((i : ℤ), (j : ℤ)) then (1 : ℕ) else 0) = 12 := by
    decide +kernel
  have := liveCount_perConfig 6 6 (dsTiles_1xm1.getD k 0) 6 _ dvd_rfl dvd_rfl (h k hk) n
  rw [dsX_1xm1, this]
  push_cast; ring

theorem density_dsX_1xm1 (n : ℕ) (hn : 1 ≤ n) :
    phaseAvgDensity (dsX_1xm1 0) 6 (0, 0) (6 * n) = 1 / 3 := by
  unfold phaseAvgDensity
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [iterate_dsX_1xm1 0 (by norm_num), iterate_dsX_1xm1 1 (by norm_num),
    iterate_dsX_1xm1 2 (by norm_num), iterate_dsX_1xm1 3 (by norm_num),
    iterate_dsX_1xm1 4 (by norm_num), iterate_dsX_1xm1 5 (by norm_num),
    liveCount_dsX_1xm1 0 (by norm_num), liveCount_dsX_1xm1 1 (by norm_num),
    liveCount_dsX_1xm1 2 (by norm_num), liveCount_dsX_1xm1 3 (by norm_num),
    liveCount_dsX_1xm1 4 (by norm_num), liveCount_dsX_1xm1 5 (by norm_num)]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  push_cast
  field_simp
  ring

theorem not_stBound_1xm1 (c : ℝ) (hc : c < 1 / 3) : ¬ STBound (1, -1) 1 c := by
  intro h
  obtain ⟨N, hN⟩ := h 6 (by norm_num) (dsX_1xm1 0) dsX_period_1xm1 dsX_move_1xm1
    ((1 / 3 - c) / 2) (by linarith)
  have h1 := hN (6 * (N + 1)) (by omega) (0, 0)
  rw [density_dsX_1xm1 (N + 1) (by omega)] at h1
  linarith

/-! ### `(-1, 1)` -/

theorem certSTm1x1x1w44_static : certSTm1x1x1w44.checkStatic = true := by decide +kernel

theorem certSTm1x1x1w44_bnb : bdfs certSTm1x1x1w44.base.c certSTm1x1x1w44.base.W.length 0 certSTm1x1x1w44.mfactors = true := by
  show bdfs certSTm1x1x1w44.base.c (10 + 6) 0 certSTm1x1x1w44.mfactors = true
  refine bdfs_of_prefixes _ 10 6 0 _ (fun l hl => ?_)
  rcases l with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5
  exacts [certSTm1x1x1w44_p0, certSTm1x1x1w44_p1, certSTm1x1x1w44_p2, certSTm1x1x1w44_p3, certSTm1x1x1w44_p4, certSTm1x1x1w44_p5, certSTm1x1x1w44_p6, certSTm1x1x1w44_p7, certSTm1x1x1w44_p8, certSTm1x1x1w44_p9, certSTm1x1x1w44_p10, certSTm1x1x1w44_p11, certSTm1x1x1w44_p12, certSTm1x1x1w44_p13, certSTm1x1x1w44_p14, certSTm1x1x1w44_p15, certSTm1x1x1w44_p16, certSTm1x1x1w44_p17, certSTm1x1x1w44_p18, certSTm1x1x1w44_p19, certSTm1x1x1w44_p20, certSTm1x1x1w44_p21, certSTm1x1x1w44_p22, certSTm1x1x1w44_p23, certSTm1x1x1w44_p24, certSTm1x1x1w44_p25, certSTm1x1x1w44_p26, certSTm1x1x1w44_p27, certSTm1x1x1w44_p28, certSTm1x1x1w44_p29, certSTm1x1x1w44_p30, certSTm1x1x1w44_p31, certSTm1x1x1w44_p32, certSTm1x1x1w44_p33, certSTm1x1x1w44_p34, certSTm1x1x1w44_p35, certSTm1x1x1w44_p36, certSTm1x1x1w44_p37, certSTm1x1x1w44_p38, certSTm1x1x1w44_p39, certSTm1x1x1w44_p40, certSTm1x1x1w44_p41, certSTm1x1x1w44_p42, certSTm1x1x1w44_p43, certSTm1x1x1w44_p44, certSTm1x1x1w44_p45, certSTm1x1x1w44_p46, certSTm1x1x1w44_p47, certSTm1x1x1w44_p48, certSTm1x1x1w44_p49, certSTm1x1x1w44_p50, certSTm1x1x1w44_p51, certSTm1x1x1w44_p52, certSTm1x1x1w44_p53, certSTm1x1x1w44_p54, certSTm1x1x1w44_p55, certSTm1x1x1w44_p56, certSTm1x1x1w44_p57, certSTm1x1x1w44_p58, certSTm1x1x1w44_p59, certSTm1x1x1w44_p60, certSTm1x1x1w44_p61, certSTm1x1x1w44_p62, certSTm1x1x1w44_p63]

theorem certSTm1x1x1w44_sound : certSTm1x1x1w44.Sound := certSTm1x1x1w44.sound certSTm1x1x1w44_static certSTm1x1x1w44_bnb

theorem certSTm1x1x1w44_valid : certSTm1x1x1w44.base.validT certSTm1x1x1w44.S = true := by
  have h := certSTm1x1x1w44_static
  simp only [SCert.checkStatic, Bool.and_eq_true] at h
  exact h.1.1

theorem certSTm1x1x1w44_life : certSTm1x1x1w44.base.cons.all (fun K => K.kind == .life) = true := by decide +kernel

theorem stBound_m1x1 : STBound (-1, 1) 1 (1 / 3) := by
  intro p hp x hx hsx
  have h := SCert.oscillator_density_le certSTm1x1x1w44 certSTm1x1x1w44_valid certSTm1x1x1w44_sound certSTm1x1x1w44_life
    p hp x hx (-1, 1) 1 rfl hsx
  have hc : (certSTm1x1x1w44.base.c : ℝ) / certSTm1x1x1w44.base.den = 1 / 3 := by
    norm_num [certSTm1x1x1w44, certSTm1x1x1w44Base]
  simpa only [hc] using h

def dsTiles_m1x1 : List ℕ := [18825389352, 18825389352, 18825389352, 18825389352, 18825389352, 18825389352, 18825389352]

def dsX_m1x1 (k : ℕ) : Config := perConfig 6 6 (dsTiles_m1x1.getD k 0)

set_option maxHeartbeats 0 in
theorem ds_steps_m1x1 : ∀ k ∈ range 6, ∀ a ∈ range 6, ∀ c ∈ range 6,
    life (dsX_m1x1 k) ((a : ℤ), (c : ℤ)) = dsX_m1x1 (k + 1) ((a : ℤ), (c : ℤ)) := by
  decide +kernel

theorem life_dsX_m1x1 (k : ℕ) (hk : k < 6) : life (dsX_m1x1 k) = dsX_m1x1 (k + 1) :=
  life_perConfig_eq 6 6 _ _ (by norm_num) (by norm_num) (ds_steps_m1x1 k (Finset.mem_range.mpr hk))

theorem iterate_dsX_m1x1 : ∀ k ≤ 6, life^[k] (dsX_m1x1 0) = dsX_m1x1 k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [Function.iterate_succ_apply', ih (by omega), life_dsX_m1x1 k (by omega)]

theorem dsX_period_m1x1 : life^[6] (dsX_m1x1 0) = dsX_m1x1 0 := by
  rw [iterate_dsX_m1x1 6 le_rfl]; rfl

set_option maxHeartbeats 0 in
theorem dsX_move_m1x1 : ∀ w, (life^[1] (dsX_m1x1 0)) (w + (-1, 1)) = dsX_m1x1 0 w := by
  rw [iterate_dsX_m1x1 1 (by norm_num)]
  exact perConfig_shift2 6 6 _ _ (by norm_num) (by norm_num) _ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem liveCount_dsX_m1x1 (k : ℕ) (hk : k < 6) (n : ℕ) :
    (liveCount (dsX_m1x1 k) (box (0, 0) (6 * n)) : ℝ) = 12 * n ^ 2 := by
  have h : ∀ k < 6, ∑ i ∈ range 6, ∑ j ∈ range 6,
      (if dsX_m1x1 k ((i : ℤ), (j : ℤ)) then (1 : ℕ) else 0) = 12 := by
    decide +kernel
  have := liveCount_perConfig 6 6 (dsTiles_m1x1.getD k 0) 6 _ dvd_rfl dvd_rfl (h k hk) n
  rw [dsX_m1x1, this]
  push_cast; ring

theorem density_dsX_m1x1 (n : ℕ) (hn : 1 ≤ n) :
    phaseAvgDensity (dsX_m1x1 0) 6 (0, 0) (6 * n) = 1 / 3 := by
  unfold phaseAvgDensity
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [iterate_dsX_m1x1 0 (by norm_num), iterate_dsX_m1x1 1 (by norm_num),
    iterate_dsX_m1x1 2 (by norm_num), iterate_dsX_m1x1 3 (by norm_num),
    iterate_dsX_m1x1 4 (by norm_num), iterate_dsX_m1x1 5 (by norm_num),
    liveCount_dsX_m1x1 0 (by norm_num), liveCount_dsX_m1x1 1 (by norm_num),
    liveCount_dsX_m1x1 2 (by norm_num), liveCount_dsX_m1x1 3 (by norm_num),
    liveCount_dsX_m1x1 4 (by norm_num), liveCount_dsX_m1x1 5 (by norm_num)]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  push_cast
  field_simp
  ring

theorem not_stBound_m1x1 (c : ℝ) (hc : c < 1 / 3) : ¬ STBound (-1, 1) 1 c := by
  intro h
  obtain ⟨N, hN⟩ := h 6 (by norm_num) (dsX_m1x1 0) dsX_period_m1x1 dsX_move_m1x1
    ((1 / 3 - c) / 2) (by linarith)
  have h1 := hN (6 * (N + 1)) (by omega) (0, 0)
  rw [density_dsX_m1x1 (N + 1) (by omega)] at h1
  linarith

/-! ### `(-1, -1)` -/

theorem certSTm1xm1x1w44_static : certSTm1xm1x1w44.checkStatic = true := by decide +kernel

theorem certSTm1xm1x1w44_bnb : bdfs certSTm1xm1x1w44.base.c certSTm1xm1x1w44.base.W.length 0 certSTm1xm1x1w44.mfactors = true := by
  show bdfs certSTm1xm1x1w44.base.c (10 + 6) 0 certSTm1xm1x1w44.mfactors = true
  refine bdfs_of_prefixes _ 10 6 0 _ (fun l hl => ?_)
  rcases l with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5
  exacts [certSTm1xm1x1w44_p0, certSTm1xm1x1w44_p1, certSTm1xm1x1w44_p2, certSTm1xm1x1w44_p3, certSTm1xm1x1w44_p4, certSTm1xm1x1w44_p5, certSTm1xm1x1w44_p6, certSTm1xm1x1w44_p7, certSTm1xm1x1w44_p8, certSTm1xm1x1w44_p9, certSTm1xm1x1w44_p10, certSTm1xm1x1w44_p11, certSTm1xm1x1w44_p12, certSTm1xm1x1w44_p13, certSTm1xm1x1w44_p14, certSTm1xm1x1w44_p15, certSTm1xm1x1w44_p16, certSTm1xm1x1w44_p17, certSTm1xm1x1w44_p18, certSTm1xm1x1w44_p19, certSTm1xm1x1w44_p20, certSTm1xm1x1w44_p21, certSTm1xm1x1w44_p22, certSTm1xm1x1w44_p23, certSTm1xm1x1w44_p24, certSTm1xm1x1w44_p25, certSTm1xm1x1w44_p26, certSTm1xm1x1w44_p27, certSTm1xm1x1w44_p28, certSTm1xm1x1w44_p29, certSTm1xm1x1w44_p30, certSTm1xm1x1w44_p31, certSTm1xm1x1w44_p32, certSTm1xm1x1w44_p33, certSTm1xm1x1w44_p34, certSTm1xm1x1w44_p35, certSTm1xm1x1w44_p36, certSTm1xm1x1w44_p37, certSTm1xm1x1w44_p38, certSTm1xm1x1w44_p39, certSTm1xm1x1w44_p40, certSTm1xm1x1w44_p41, certSTm1xm1x1w44_p42, certSTm1xm1x1w44_p43, certSTm1xm1x1w44_p44, certSTm1xm1x1w44_p45, certSTm1xm1x1w44_p46, certSTm1xm1x1w44_p47, certSTm1xm1x1w44_p48, certSTm1xm1x1w44_p49, certSTm1xm1x1w44_p50, certSTm1xm1x1w44_p51, certSTm1xm1x1w44_p52, certSTm1xm1x1w44_p53, certSTm1xm1x1w44_p54, certSTm1xm1x1w44_p55, certSTm1xm1x1w44_p56, certSTm1xm1x1w44_p57, certSTm1xm1x1w44_p58, certSTm1xm1x1w44_p59, certSTm1xm1x1w44_p60, certSTm1xm1x1w44_p61, certSTm1xm1x1w44_p62, certSTm1xm1x1w44_p63]

theorem certSTm1xm1x1w44_sound : certSTm1xm1x1w44.Sound := certSTm1xm1x1w44.sound certSTm1xm1x1w44_static certSTm1xm1x1w44_bnb

theorem certSTm1xm1x1w44_valid : certSTm1xm1x1w44.base.validT certSTm1xm1x1w44.S = true := by
  have h := certSTm1xm1x1w44_static
  simp only [SCert.checkStatic, Bool.and_eq_true] at h
  exact h.1.1

theorem certSTm1xm1x1w44_life : certSTm1xm1x1w44.base.cons.all (fun K => K.kind == .life) = true := by decide +kernel

theorem stBound_m1xm1 : STBound (-1, -1) 1 (1 / 3) := by
  intro p hp x hx hsx
  have h := SCert.oscillator_density_le certSTm1xm1x1w44 certSTm1xm1x1w44_valid certSTm1xm1x1w44_sound certSTm1xm1x1w44_life
    p hp x hx (-1, -1) 1 rfl hsx
  have hc : (certSTm1xm1x1w44.base.c : ℝ) / certSTm1xm1x1w44.base.den = 1 / 3 := by
    norm_num [certSTm1xm1x1w44, certSTm1xm1x1w44Base]
  simpa only [hc] using h

def dsTiles_m1xm1 : List ℕ := [21644059752, 21644059752, 21644059752, 21644059752, 21644059752, 21644059752, 21644059752]

def dsX_m1xm1 (k : ℕ) : Config := perConfig 6 6 (dsTiles_m1xm1.getD k 0)

set_option maxHeartbeats 0 in
theorem ds_steps_m1xm1 : ∀ k ∈ range 6, ∀ a ∈ range 6, ∀ c ∈ range 6,
    life (dsX_m1xm1 k) ((a : ℤ), (c : ℤ)) = dsX_m1xm1 (k + 1) ((a : ℤ), (c : ℤ)) := by
  decide +kernel

theorem life_dsX_m1xm1 (k : ℕ) (hk : k < 6) : life (dsX_m1xm1 k) = dsX_m1xm1 (k + 1) :=
  life_perConfig_eq 6 6 _ _ (by norm_num) (by norm_num) (ds_steps_m1xm1 k (Finset.mem_range.mpr hk))

theorem iterate_dsX_m1xm1 : ∀ k ≤ 6, life^[k] (dsX_m1xm1 0) = dsX_m1xm1 k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [Function.iterate_succ_apply', ih (by omega), life_dsX_m1xm1 k (by omega)]

theorem dsX_period_m1xm1 : life^[6] (dsX_m1xm1 0) = dsX_m1xm1 0 := by
  rw [iterate_dsX_m1xm1 6 le_rfl]; rfl

set_option maxHeartbeats 0 in
theorem dsX_move_m1xm1 : ∀ w, (life^[1] (dsX_m1xm1 0)) (w + (-1, -1)) = dsX_m1xm1 0 w := by
  rw [iterate_dsX_m1xm1 1 (by norm_num)]
  exact perConfig_shift2 6 6 _ _ (by norm_num) (by norm_num) _ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem liveCount_dsX_m1xm1 (k : ℕ) (hk : k < 6) (n : ℕ) :
    (liveCount (dsX_m1xm1 k) (box (0, 0) (6 * n)) : ℝ) = 12 * n ^ 2 := by
  have h : ∀ k < 6, ∑ i ∈ range 6, ∑ j ∈ range 6,
      (if dsX_m1xm1 k ((i : ℤ), (j : ℤ)) then (1 : ℕ) else 0) = 12 := by
    decide +kernel
  have := liveCount_perConfig 6 6 (dsTiles_m1xm1.getD k 0) 6 _ dvd_rfl dvd_rfl (h k hk) n
  rw [dsX_m1xm1, this]
  push_cast; ring

theorem density_dsX_m1xm1 (n : ℕ) (hn : 1 ≤ n) :
    phaseAvgDensity (dsX_m1xm1 0) 6 (0, 0) (6 * n) = 1 / 3 := by
  unfold phaseAvgDensity
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [iterate_dsX_m1xm1 0 (by norm_num), iterate_dsX_m1xm1 1 (by norm_num),
    iterate_dsX_m1xm1 2 (by norm_num), iterate_dsX_m1xm1 3 (by norm_num),
    iterate_dsX_m1xm1 4 (by norm_num), iterate_dsX_m1xm1 5 (by norm_num),
    liveCount_dsX_m1xm1 0 (by norm_num), liveCount_dsX_m1xm1 1 (by norm_num),
    liveCount_dsX_m1xm1 2 (by norm_num), liveCount_dsX_m1xm1 3 (by norm_num),
    liveCount_dsX_m1xm1 4 (by norm_num), liveCount_dsX_m1xm1 5 (by norm_num)]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  push_cast
  field_simp
  ring

theorem not_stBound_m1xm1 (c : ℝ) (hc : c < 1 / 3) : ¬ STBound (-1, -1) 1 c := by
  intro h
  obtain ⟨N, hN⟩ := h 6 (by norm_num) (dsX_m1xm1 0) dsX_period_m1xm1 dsX_move_m1xm1
    ((1 / 3 - c) / 2) (by linarith)
  have h1 := hN (6 * (N + 1)) (by omega) (0, 0)
  rw [density_dsX_m1xm1 (N + 1) (by omega)] at h1
  linarith

/-- **Diagonal motion at the speed of light.**  If `life x` is `x` moved by `(a, b)` with
`a, b ∈ {±1}`, the density of `x` is at most `1/3`, and `1/3` is attained. -/
theorem diagonal_light_speed_density_sup (a b : ℤ) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
    STBound (a, b) 1 (1 / 3) ∧ ∀ c : ℝ, c < 1 / 3 → ¬ STBound (a, b) 1 c := by
  have ha' : a = 1 ∨ a = -1 := by
    have : (a - 1) * (a + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  have hb' : b = 1 ∨ b = -1 := by
    have : (b - 1) * (b + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
  · exact ⟨stBound_1x1, not_stBound_1x1⟩
  · exact ⟨stBound_1xm1, not_stBound_1xm1⟩
  · exact ⟨stBound_m1x1, not_stBound_m1x1⟩
  · exact ⟨stBound_m1xm1, not_stBound_m1xm1⟩
