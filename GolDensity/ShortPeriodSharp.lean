import GolDensity.ShortPeriod
import GolDensity.Sanity

/-!
# Short period vectors: the maximal density is exactly `1/2`

For every nonzero `s` with `|s|² ≤ 16` other than the diagonal vectors `(±1, ±1)`, the upper bound
`1/2` of `oscillator_density_le_half_of_short_period` is attained: a still life of density `1/2`
is invariant under `s`.  Vertical stripes serve when `s.1` is even, horizontal stripes when `s.2`
is even, and for `(±1, ±3)`, `(±3, ±1)` the stripes of the torus `ℤ² / ⟨(2, 0), (1, 3)⟩` (shifted by
one every three rows) and their reflections and transpositions.  For `(1, 1)` the maximal density
is `3/8` (`diagonal_oscillator_density_sup`).
-/

open Finset

/-- A still life of density `1/2` (on boxes of side `P m`) rules out every bound `c < 1/2` for the
translations that leave it invariant. -/
theorem not_densBound_of_still (x : Config) (s : ℤ × ℤ) (hlife : life x = x)
    (hsx : ∀ w, x (w + s) = x w) (P : ℕ) (hP : 0 < P)
    (hd : ∀ m, 1 ≤ m → phaseAvgDensity x 1 (0, 0) (P * m) = 1 / 2)
    (c : ℝ) (hc : c < 1 / 2) : ¬ DensBound s c := by
  intro h
  have hx1 : life^[1] x = x := by simpa using hlife
  obtain ⟨N, hN⟩ := h 1 (by norm_num) x hx1 hsx ((1 / 2 - c) / 2) (by linarith)
  have hle : N ≤ P * (N + 1) := by
    have := Nat.le_mul_of_pos_left (N + 1) hP
    omega
  have h1 := hN (P * (N + 1)) hle (0, 0)
  rw [hd (N + 1) (by omega)] at h1
  linarith

/-! ### Vertical and horizontal stripes -/

theorem stripes_shift (a b : ℤ) (ha : a % 2 = 0) : ∀ w, stripes (w + (a, b)) = stripes w := by
  intro w
  obtain ⟨w1, w2⟩ := w
  simp only [stripes, Prod.mk_add_mk]
  congr 1
  omega

/-- Horizontal stripes: the still life `{(i, j) : j even}`. -/
def hstripes : Config := perConfig 1 2 1

theorem life_hstripes : life hstripes = hstripes :=
  life_perConfig_eq 1 2 1 1 (by norm_num) (by norm_num) (by decide)

theorem hstripes_shift (a b : ℤ) (hb : b % 2 = 0) : ∀ w, hstripes (w + (a, b)) = hstripes w := by
  intro w
  obtain ⟨w1, w2⟩ := w
  simp only [hstripes, perConfig, Prod.mk_add_mk]
  congr 2
  · omega
  · omega

theorem density_hstripes (m : ℕ) (hm : 1 ≤ m) :
    phaseAvgDensity hstripes 1 (0, 0) (2 * m) = 1 / 2 := by
  unfold phaseAvgDensity
  rw [sum_range_one, Function.iterate_zero, id]
  rw [show hstripes = perConfig 1 2 1 from rfl,
    liveCount_perConfig 1 2 1 2 2 (by norm_num) (by norm_num) (by decide) m]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  push_cast
  field_simp

/-! ### The four witnesses for `(±1, ±3)` and `(±3, ±1)` -/

/-- A still life of density `1/2` invariant under `(1, 3)`. -/
def w13 : Config := perConfig 2 6 2709
/-- A still life of density `1/2` invariant under `(1, -3)`. -/
def w1m3 : Config := perConfig 2 6 1449
/-- A still life of density `1/2` invariant under `(3, 1)` and `(3, -1)`. -/
def w31 : Config := perConfig 6 2 3591

theorem perConfig_shift (m₁ m₂ s : ℕ) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (d : ℤ × ℤ)
    (h : ∀ a ∈ range m₁, ∀ c ∈ range m₂,
      perConfig m₁ m₂ s ((a : ℤ) + d.1, (c : ℤ) + d.2) = perConfig m₁ m₂ s ((a : ℤ), (c : ℤ))) :
    ∀ w, perConfig m₁ m₂ s (w + d) = perConfig m₁ m₂ s w := by
  intro w
  have h1 : perConfig m₁ m₂ s (w + d) =
      perConfig m₁ m₂ s ((w.1 % m₁) + d.1, (w.2 % m₂) + d.2) := by
    rw [perConfig_add]; rfl
  have h2 := perConfig_mod m₁ m₂ s w
  have e₁ : 0 ≤ w.1 % (m₁ : ℤ) := Int.emod_nonneg _ (by omega)
  have e₂ : 0 ≤ w.2 % (m₂ : ℤ) := Int.emod_nonneg _ (by omega)
  have l₁ : w.1 % (m₁ : ℤ) < m₁ := Int.emod_lt_of_pos _ (by omega)
  have l₂ : w.2 % (m₂ : ℤ) < m₂ := Int.emod_lt_of_pos _ (by omega)
  have := h (w.1 % (m₁ : ℤ)).toNat (by simp; omega) (w.2 % (m₂ : ℤ)).toNat (by simp; omega)
  rw [Int.toNat_of_nonneg e₁, Int.toNat_of_nonneg e₂] at this
  rw [h1, h2, this]

theorem life_w13 : life w13 = w13 :=
  life_perConfig_eq 2 6 2709 2709 (by norm_num) (by norm_num) (by decide)
theorem life_w1m3 : life w1m3 = w1m3 :=
  life_perConfig_eq 2 6 1449 1449 (by norm_num) (by norm_num) (by decide)
theorem life_w31 : life w31 = w31 :=
  life_perConfig_eq 6 2 3591 3591 (by norm_num) (by norm_num) (by decide)

theorem w13_shift : ∀ w, w13 (w + (1, 3)) = w13 w :=
  perConfig_shift 2 6 2709 (by norm_num) (by norm_num) _ (by decide)
theorem w1m3_shift : ∀ w, w1m3 (w + (1, -3)) = w1m3 w :=
  perConfig_shift 2 6 1449 (by norm_num) (by norm_num) _ (by decide)
theorem w31_shift : ∀ w, w31 (w + (3, 1)) = w31 w :=
  perConfig_shift 6 2 3591 (by norm_num) (by norm_num) _ (by decide)
theorem w3m1_shift : ∀ w, w31 (w + (3, -1)) = w31 w :=
  perConfig_shift 6 2 3591 (by norm_num) (by norm_num) _ (by decide)

theorem density_perConfig_six (m₁ m₂ t : ℕ) (d₁ : m₁ ∣ 6) (d₂ : m₂ ∣ 6)
    (htile : ∑ i ∈ range 6, ∑ j ∈ range 6,
      (if perConfig m₁ m₂ t ((i : ℤ), (j : ℤ)) then (1 : ℕ) else 0) = 18)
    (m : ℕ) (hm : 1 ≤ m) : phaseAvgDensity (perConfig m₁ m₂ t) 1 (0, 0) (6 * m) = 1 / 2 := by
  unfold phaseAvgDensity
  rw [sum_range_one, Function.iterate_zero, id, liveCount_perConfig m₁ m₂ t 6 18 d₁ d₂ htile m]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  push_cast
  field_simp
  ring

theorem density_w13 (m : ℕ) (hm : 1 ≤ m) : phaseAvgDensity w13 1 (0, 0) (6 * m) = 1 / 2 :=
  density_perConfig_six 2 6 2709 (by norm_num) (by norm_num) (by decide) m hm
theorem density_w1m3 (m : ℕ) (hm : 1 ≤ m) : phaseAvgDensity w1m3 1 (0, 0) (6 * m) = 1 / 2 :=
  density_perConfig_six 2 6 1449 (by norm_num) (by norm_num) (by decide) m hm
theorem density_w31 (m : ℕ) (hm : 1 ≤ m) : phaseAvgDensity w31 1 (0, 0) (6 * m) = 1 / 2 :=
  density_perConfig_six 6 2 3591 (by norm_num) (by norm_num) (by decide) m hm

/-! ### The classification -/

theorem neg_shift {x : Config} {s : ℤ × ℤ} (h : ∀ w, x (w + s) = x w) :
    ∀ w, x (w + -s) = x w := by
  intro w
  have := h (w + -s)
  rw [neg_add_cancel_right] at this
  exact this.symm

/-- The odd vectors other than the diagonal ones. -/
theorem not_densBound_odd (c : ℝ) (hc : c < 1 / 2) :
    ¬ DensBound (1, 3) c ∧ ¬ DensBound (-1, -3) c ∧ ¬ DensBound (1, -3) c ∧
      ¬ DensBound (-1, 3) c ∧ ¬ DensBound (3, 1) c ∧ ¬ DensBound (-3, -1) c ∧
      ¬ DensBound (3, -1) c ∧ ¬ DensBound (-3, 1) c :=
  ⟨not_densBound_of_still w13 _ life_w13 w13_shift 6 (by norm_num) density_w13 c hc,
   not_densBound_of_still w13 _ life_w13 (neg_shift w13_shift) 6 (by norm_num) density_w13 c hc,
   not_densBound_of_still w1m3 _ life_w1m3 w1m3_shift 6 (by norm_num) density_w1m3 c hc,
   not_densBound_of_still w1m3 _ life_w1m3 (neg_shift w1m3_shift) 6 (by norm_num) density_w1m3 c hc,
   not_densBound_of_still w31 _ life_w31 w31_shift 6 (by norm_num) density_w31 c hc,
   not_densBound_of_still w31 _ life_w31 (neg_shift w31_shift) 6 (by norm_num) density_w31 c hc,
   not_densBound_of_still w31 _ life_w31 w3m1_shift 6 (by norm_num) density_w31 c hc,
   not_densBound_of_still w31 _ life_w31 (neg_shift w3m1_shift) 6 (by norm_num) density_w31 c hc⟩

/-- **The maximal density for short period vectors.**  For every nonzero `s` with `|s|² ≤ 16`
other than `(±1, ±1)`, every oscillator invariant under `s` has density at most `1/2`, and no
smaller constant works. -/
theorem short_period_density_sup (s : ℤ × ℤ) (hs : s ≠ 0) (h16 : s.1 ^ 2 + s.2 ^ 2 ≤ 16)
    (hnd : ¬ (s.1 ^ 2 = 1 ∧ s.2 ^ 2 = 1)) :
    DensBound s (1 / 2) ∧ ∀ c : ℝ, c < 1 / 2 → ¬ DensBound s c := by
  refine ⟨oscillator_density_le_half_of_short_period s hs h16, fun c hc => ?_⟩
  obtain ⟨a, b⟩ := s
  rcases Int.emod_two_eq_zero_or_one a with ha | ha
  · exact not_densBound_of_still stripes _ life_stripes (stripes_shift a b ha) 2 (by norm_num)
      phaseAvgDensity_stripes c hc
  rcases Int.emod_two_eq_zero_or_one b with hb | hb
  · exact not_densBound_of_still hstripes _ life_hstripes (hstripes_shift a b hb) 2 (by norm_num)
      density_hstripes c hc
  simp only at h16 hnd
  have ha' : -4 ≤ a ∧ a ≤ 4 := by
    constructor <;> nlinarith [sq_nonneg b, sq_nonneg (a + 5), sq_nonneg (a - 5)]
  have hb' : -4 ≤ b ∧ b ≤ 4 := by
    constructor <;> nlinarith [sq_nonneg a, sq_nonneg (b + 5), sq_nonneg (b - 5)]
  obtain ⟨ha1, ha2⟩ := ha'
  obtain ⟨hb1, hb2⟩ := hb'
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := not_densBound_odd c hc
  interval_cases a <;> interval_cases b <;>
    first
    | (exfalso; omega)
    | (norm_num at h16; done)
    | (exfalso; apply hnd; constructor <;> norm_num; done)
    | assumption

/-! ### The anti-diagonal `(1, -1)`: the reflected diagonal stripes, density `3/8` -/

def diagYTiles : List ℕ := [653624789996487300, 1089374650005308295, 10385655350548374600,
  17357369423704243320, 653624789996487300]

/-- The period-4 oscillator of `diagonal_oscillator_density_sup`, reflected: invariant under
`(1, -1)`, with phases of density `1/4, 1/2, 1/4, 1/2`. -/
def diagY (k : ℕ) : Config := perConfig 8 8 (diagYTiles.getD k 0)

set_option maxHeartbeats 0 in
theorem diagY_steps : ∀ k ∈ range 4, ∀ a ∈ range 8, ∀ c ∈ range 8,
    life (diagY k) ((a : ℤ), (c : ℤ)) = diagY (k + 1) ((a : ℤ), (c : ℤ)) := by
  decide +kernel

theorem life_diagY (k : ℕ) (hk : k < 4) : life (diagY k) = diagY (k + 1) :=
  life_perConfig_eq 8 8 _ _ (by norm_num) (by norm_num) (diagY_steps k (Finset.mem_range.mpr hk))

theorem iterate_diagY : ∀ k ≤ 4, life^[k] (diagY 0) = diagY k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [Function.iterate_succ_apply', ih (by omega), life_diagY k (by omega)]

theorem diagY_period : life^[4] (diagY 0) = diagY 0 := by
  rw [iterate_diagY 4 le_rfl]; rfl

set_option maxHeartbeats 0 in
theorem diagY_shift : ∀ w, diagY 0 (w + (1, -1)) = diagY 0 w :=
  perConfig_shift 8 8 _ (by norm_num) (by norm_num) _ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem liveCount_diagY (k : ℕ) (hk : k < 4) (n : ℕ) :
    (liveCount (diagY k) (box (0, 0) (8 * n)) : ℝ) = (if k % 2 = 0 then 16 else 32) * n ^ 2 := by
  have h : ∀ k < 4, ∑ i ∈ range 8, ∑ j ∈ range 8,
      (if diagY k ((i : ℤ), (j : ℤ)) then (1 : ℕ) else 0) = if k % 2 = 0 then 16 else 32 := by
    decide +kernel
  have := liveCount_perConfig 8 8 (diagYTiles.getD k 0) 8 _ dvd_rfl dvd_rfl (h k hk) n
  rw [diagY, this]
  split_ifs <;> push_cast <;> ring

theorem density_diagY (n : ℕ) (hn : 1 ≤ n) :
    phaseAvgDensity (diagY 0) 4 (0, 0) (8 * n) = 3 / 8 := by
  unfold phaseAvgDensity
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [iterate_diagY 0 (by norm_num), iterate_diagY 1 (by norm_num), iterate_diagY 2 (by norm_num),
    iterate_diagY 3 (by norm_num), liveCount_diagY 0 (by norm_num), liveCount_diagY 1 (by norm_num),
    liveCount_diagY 2 (by norm_num), liveCount_diagY 3 (by norm_num)]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  norm_num
  field_simp
  ring

theorem not_densBound_antidiagonal (c : ℝ) (hc : c < 3 / 8) : ¬ DensBound (1, -1) c := by
  intro h
  obtain ⟨N, hN⟩ := h 4 (by norm_num) (diagY 0) diagY_period diagY_shift ((3 / 8 - c) / 2)
    (by linarith)
  have h1 := hN (8 * (N + 1)) (by omega) (0, 0)
  rw [density_diagY (N + 1) (by omega)] at h1
  linarith

/-- **The diagonal period vectors.**  For `s = (±1, ±1)` the maximal density of oscillators
invariant under `s` is exactly `3/8`. -/
theorem diagonal_period_density_sup (s : ℤ × ℤ) (hd : s.1 ^ 2 = 1 ∧ s.2 ^ 2 = 1) :
    DensBound s (3 / 8) ∧ ∀ c : ℝ, c < 3 / 8 → ¬ DensBound s c := by
  have up11 : DensBound (1, 1) (3 / 8) := oscillator_density_le_of_period_1x1
  have up1m1 : DensBound (1, -1) (3 / 8) := oscillator_density_le_of_period_1xm1
  have lo11 : ∀ c : ℝ, c < 3 / 8 → ¬ DensBound (1, 1) c := diagonal_oscillator_density_sup.2
  have lo1m1 : ∀ c : ℝ, c < 3 / 8 → ¬ DensBound (1, -1) c := not_densBound_antidiagonal
  obtain ⟨a, b⟩ := s
  obtain ⟨ha, hb⟩ := hd
  simp only at ha hb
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
  · exact ⟨up11, lo11⟩
  · exact ⟨up1m1, lo1m1⟩
  · exact ⟨up1m1.neg, fun c hc h => lo1m1 c hc (by simpa using h.neg)⟩
  · exact ⟨up11.neg, fun c hc h => lo11 c hc (by simpa using h.neg)⟩
