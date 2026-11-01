import GolDensity.Basic

/-!
# Dense single phases of period-2 oscillators

Elkies (1998) asked whether each phase of a period-2 oscillator has density at most `1/2`.
The answer is no.  This file gives two doubly periodic period-2 oscillators, found by
exhaustive enumeration of the cycles of Life on small tori (`search/torus/cycles.c`):

* `phaseA`, periodic under `5ℤ × 5ℤ`, with phases of density `13/25` and `12/25`;
* `denseA`, periodic under `5ℤ × 15ℤ` (it lives on the twisted torus `ℤ² / ⟨(5,0),(1,3)⟩`),
  with phases of density `8/15` and `6/15`.

The main result, `period2_phase_density_not_le`, says that no bound below `8/15` holds for the
single phases of period-2 oscillators.  Among all period-2 cycles on tori with at most `30`
cells, `8/15` is the largest phase density.

A doubly periodic configuration is encoded by a natural number `s`: the cell `v` is live iff
bit `(v.1 mod m₁) + m₁ (v.2 mod m₂)` of `s` is set.
-/

open Finset

/-- The configuration with periods `m₁` and `m₂` whose `m₁ × m₂` tile is encoded by `s`. -/
def perConfig (m₁ m₂ s : ℕ) : Config := fun v =>
  Nat.testBit s ((v.1 % (m₁ : ℤ)).toNat + m₁ * (v.2 % (m₂ : ℤ)).toNat)

theorem perConfig_add (m₁ m₂ s : ℕ) (v d : ℤ × ℤ) :
    perConfig m₁ m₂ s (v + d) = perConfig m₁ m₂ s ((v.1 % m₁, v.2 % m₂) + d) := by
  simp only [perConfig, Prod.fst_add, Prod.snd_add, Int.emod_add_emod]

theorem perConfig_mod (m₁ m₂ s : ℕ) (v : ℤ × ℤ) :
    perConfig m₁ m₂ s v = perConfig m₁ m₂ s (v.1 % m₁, v.2 % m₂) := by
  simpa using perConfig_add m₁ m₂ s v 0

theorem life_perConfig (m₁ m₂ s : ℕ) (v : ℤ × ℤ) :
    life (perConfig m₁ m₂ s) v = life (perConfig m₁ m₂ s) (v.1 % m₁, v.2 % m₂) := by
  rw [life_apply, life_apply, liveNeighbors_eq, liveNeighbors_eq, perConfig_mod m₁ m₂ s v]
  congr 2
  exact List.map_congr_left (fun d _ => by rw [perConfig_add m₁ m₂ s v d])

/-- One generation of a doubly periodic configuration is determined by one tile. -/
theorem life_perConfig_eq (m₁ m₂ s t : ℕ) (h₁ : 0 < m₁) (h₂ : 0 < m₂)
    (h : ∀ a ∈ range m₁, ∀ c ∈ range m₂,
      life (perConfig m₁ m₂ s) ((a : ℤ), (c : ℤ)) = perConfig m₁ m₂ t ((a : ℤ), (c : ℤ))) :
    life (perConfig m₁ m₂ s) = perConfig m₁ m₂ t := by
  funext v
  rw [life_perConfig, perConfig_mod m₁ m₂ t v]
  have e₁ : 0 ≤ v.1 % (m₁ : ℤ) := Int.emod_nonneg _ (by omega)
  have e₂ : 0 ≤ v.2 % (m₂ : ℤ) := Int.emod_nonneg _ (by omega)
  have l₁ : v.1 % (m₁ : ℤ) < m₁ := Int.emod_lt_of_pos _ (by omega)
  have l₂ : v.2 % (m₂ : ℤ) < m₂ := Int.emod_lt_of_pos _ (by omega)
  have := h (v.1 % (m₁ : ℤ)).toNat (by simp; omega) (v.2 % (m₂ : ℤ)).toNat (by simp; omega)
  rwa [Int.toNat_of_nonneg e₁, Int.toNat_of_nonneg e₂] at this

theorem sum_range_periodic (m : ℕ) (g : ℕ → ℝ) (hg : ∀ i, g (i + m) = g i) (n : ℕ) :
    ∑ i ∈ range (m * n), g i = n * ∑ i ∈ range m, g i := by
  have hper : ∀ k i, g (m * k + i) = g i := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => intro i; rw [show m * (k + 1) + i = (m * k + i) + m by ring, hg, ih]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show m * (n + 1) = m * n + m by ring, Finset.sum_range_add, ih]
    simp only [hper]
    push_cast; ring

/-- Live cells of a doubly periodic configuration in a box whose side is a common period. -/
theorem liveCount_perConfig (m₁ m₂ s P K : ℕ) (d₁ : m₁ ∣ P) (d₂ : m₂ ∣ P)
    (htile : ∑ i ∈ range P, ∑ j ∈ range P,
      (if perConfig m₁ m₂ s ((i : ℤ), (j : ℤ)) then (1 : ℕ) else 0) = K) (n : ℕ) :
    (liveCount (perConfig m₁ m₂ s) (box (0, 0) (P * n)) : ℝ) = K * n ^ 2 := by
  rw [liveCount_box]
  simp only [zero_add]
  set f : ℕ → ℕ → ℝ := fun i j => if perConfig m₁ m₂ s ((i : ℤ), (j : ℤ)) then 1 else 0
    with hf
  obtain ⟨q₁, hq₁⟩ := d₁
  obtain ⟨q₂, hq₂⟩ := d₂
  have pi : ∀ i j : ℕ, perConfig m₁ m₂ s (((i + P : ℕ) : ℤ), (j : ℤ))
      = perConfig m₁ m₂ s ((i : ℤ), (j : ℤ)) := by
    intro i j
    unfold perConfig
    rw [show ((i + P : ℕ) : ℤ) = (i : ℤ) + (m₁ : ℤ) * q₁ by rw [hq₁]; push_cast; ring,
      Int.add_mul_emod_self_left]
  have pj : ∀ i j : ℕ, perConfig m₁ m₂ s ((i : ℤ), ((j + P : ℕ) : ℤ))
      = perConfig m₁ m₂ s ((i : ℤ), (j : ℤ)) := by
    intro i j
    unfold perConfig
    rw [show ((j + P : ℕ) : ℤ) = (j : ℤ) + (m₂ : ℤ) * q₂ by rw [hq₂]; push_cast; ring,
      Int.add_mul_emod_self_left]
  have hi : ∀ i j, f (i + P) j = f i j := by intro i j; simp only [hf, pi]
  have hj : ∀ i j, f i (j + P) = f i j := by intro i j; simp only [hf, pj]
  change ∑ i ∈ range (P * n), ∑ j ∈ range (P * n), f i j = K * (n : ℝ) ^ 2
  have inner : ∀ i, ∑ j ∈ range (P * n), f i j = n * ∑ j ∈ range P, f i j :=
    fun i => sum_range_periodic P (f i) (hj i) n
  simp only [inner, ← Finset.mul_sum]
  rw [sum_range_periodic P (fun i => ∑ j ∈ range P, f i j) (fun i => by simp only [hi]) n]
  have tile : ∑ i ∈ range P, ∑ j ∈ range P, f i j = K := by
    have := congrArg (fun k : ℕ => (k : ℝ)) htile
    simpa [hf, Nat.cast_sum, Nat.cast_ite] using this
  rw [tile]; ring

/-! ### A `5 × 5`-periodic example: phases of density `13/25` and `12/25` -/

/-- The dense phase (13 live cells per `5 × 5` tile). -/
def phaseA : Config := perConfig 5 5 15954981

/-- The sparse phase (12 live cells per `5 × 5` tile). -/
def phaseB : Config := perConfig 5 5 26244269

theorem life_phaseA : life phaseA = phaseB :=
  life_perConfig_eq _ _ _ _ (by norm_num) (by norm_num) (by decide)

theorem life_phaseB : life phaseB = phaseA :=
  life_perConfig_eq _ _ _ _ (by norm_num) (by norm_num) (by decide)

theorem phaseA_period_two : life (life phaseA) = phaseA ∧ life phaseA ≠ phaseA := by
  refine ⟨by rw [life_phaseA, life_phaseB], ?_⟩
  rw [life_phaseA]
  intro h
  have := congrFun h (3, 0)
  revert this
  decide

theorem liveCount_phaseA (n : ℕ) :
    (liveCount phaseA (box (0, 0) (5 * n)) : ℝ) = 13 * n ^ 2 :=
  liveCount_perConfig 5 5 _ 5 13 dvd_rfl dvd_rfl (by decide) n

/-! ### The densest example: phases of density `8/15` and `6/15` -/

/-- The dense phase: 40 live cells per `5 × 15` tile. -/
def denseA : Config := perConfig 5 15 13334317126513059355226

/-- The sparse phase: 30 live cells per `5 × 15` tile. -/
def denseB : Config := perConfig 5 15 12143925523470626738762

theorem life_denseA : life denseA = denseB :=
  life_perConfig_eq _ _ _ _ (by norm_num) (by norm_num) (by decide)

theorem life_denseB : life denseB = denseA :=
  life_perConfig_eq _ _ _ _ (by norm_num) (by norm_num) (by decide)

theorem denseA_period_two : life (life denseA) = denseA ∧ life denseA ≠ denseA := by
  refine ⟨by rw [life_denseA, life_denseB], ?_⟩
  rw [life_denseA]
  intro h
  have := congrFun h (4, 0)
  revert this
  decide

theorem liveCount_denseA (n : ℕ) :
    (liveCount denseA (box (0, 0) (15 * n)) : ℝ) = 120 * n ^ 2 :=
  liveCount_perConfig 5 15 _ 15 120 (by norm_num) dvd_rfl (by decide) n

theorem density_denseA (n : ℕ) (hn : 1 ≤ n) :
    (liveCount denseA (box (0, 0) (15 * n)) : ℝ) / ((15 * n : ℕ) : ℝ) ^ 2 = 8 / 15 := by
  rw [liveCount_denseA]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  push_cast
  field_simp
  ring

/-- **Elkies' single-phase question has a negative answer, and no bound below `8/15` holds.**
For every `c < 8/15` it is false that every phase of every period-2 oscillator has upper
density at most `c`. -/
theorem period2_phase_density_not_le (c : ℝ) (hc : c < 8 / 15) :
    ¬ ∀ x : Config, life (life x) = x → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      (liveCount x (box v n) : ℝ) / (n : ℝ) ^ 2 ≤ c + ε := by
  intro h
  obtain ⟨N, hN⟩ := h denseA denseA_period_two.1 ((8 / 15 - c) / 2) (by linarith)
  have h1 := hN (15 * (N + 1)) (by omega) (0, 0)
  rw [density_denseA (N + 1) (by omega)] at h1
  linarith

/-- In particular the bound `1/2` asked about by Elkies fails. -/
theorem not_period2_phase_density_le_half :
    ¬ ∀ x : Config, life (life x) = x → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      (liveCount x (box v n) : ℝ) / (n : ℝ) ^ 2 ≤ 1 / 2 + ε :=
  period2_phase_density_not_le (1 / 2) (by norm_num)

/-! ### Single phases of oscillators of any period: density above `3/4`

Elkies also asked how dense a single phase of an oscillator can be, and whether it can exceed
`3/4` (his period-6 example reaches `3/4`).  It can.  Configurations whose rows are each entirely
live or entirely dead evolve by the elementary cellular automaton rule 22 on the sequence of rows.
The configuration `rowsDense` below has period 29 in the vertical direction and period 72 in time,
and its phase at time 0 has density `22/29 > 3/4`.  It was found by exhaustive enumeration of the
cycles on the `1 × 29` torus. -/

/-- The 73 states (bit `j` = row `j`) of a period-72 cycle; the last equals the first. -/
def rows72 : List ℕ := [328203999, 206569472, 316145664, 503578625, 17694722, 59834375, 343638024, 377503773, 12640288, 18944112, 66304136, 67896796, 236063746, 289346055, 197181192, 404848796, 74596835, 512746004, 13637431, 286798016, 463751457, 4128754, 4194319, 283115536, 420479033, 129499206, 134480105, 202244367, 34669456, 121341048, 146820740, 488698062, 32573744, 34316232, 119038012, 145002562, 499120359, 1304, 3492, 4158, 14401, 268453091, 134278932, 469827766, 33784192, 117719616, 143583200, 500176912, 1582137, 270827079, 142508520, 478200332, 62990099, 337901756, 376702339, 25562180, 38343406, 134200833, 402653443, 67109764, 234882126, 285216497, 192942090, 406861851, 81806368, 252767856, 280560008, 428311133, 105400256, 167569440, 503516272, 17076873, 328203999]

def rowsCfg (k : ℕ) : Config := perConfig 1 29 (rows72.getD k 0)

theorem rows72_steps : ∀ k ∈ range 72, ∀ a ∈ range 1, ∀ c ∈ range 29,
    life (rowsCfg k) ((a : ℤ), (c : ℤ)) = rowsCfg (k + 1) ((a : ℤ), (c : ℤ)) := by
  decide

theorem life_rowsCfg (k : ℕ) (hk : k < 72) : life (rowsCfg k) = rowsCfg (k + 1) :=
  life_perConfig_eq 1 29 _ _ (by norm_num) (by norm_num)
    (rows72_steps k (Finset.mem_range.mpr hk))

theorem iterate_rowsCfg : ∀ k ≤ 72, life^[k] (rowsCfg 0) = rowsCfg k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [Function.iterate_succ_apply', ih (by omega), life_rowsCfg k (by omega)]

/-- The dense phase: 22 of every 29 rows are live. -/
def rowsDense : Config := rowsCfg 0

theorem rowsDense_period : life^[72] rowsDense = rowsDense := by
  rw [rowsDense, iterate_rowsCfg 72 le_rfl]
  rfl

theorem liveCount_rowsDense (n : ℕ) :
    (liveCount rowsDense (box (0, 0) (29 * n)) : ℝ) = 638 * n ^ 2 :=
  liveCount_perConfig 1 29 _ 29 638 (one_dvd _) dvd_rfl (by decide) n

theorem density_rowsDense (n : ℕ) (hn : 1 ≤ n) :
    (liveCount rowsDense (box (0, 0) (29 * n)) : ℝ) / ((29 * n : ℕ) : ℝ) ^ 2 = 22 / 29 := by
  rw [liveCount_rowsDense]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  push_cast
  field_simp
  ring

/-- **A single phase of an oscillator can have density above `3/4`.**  For every `c < 22/29`
it is false that every phase of every oscillator has upper density at most `c`. -/
theorem oscillator_phase_density_not_le (c : ℝ) (hc : c < 22 / 29) :
    ¬ ∀ p : ℕ, 0 < p → ∀ x : Config, life^[p] x = x → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ, (liveCount x (box v n) : ℝ) / (n : ℝ) ^ 2 ≤ c + ε := by
  intro h
  obtain ⟨N, hN⟩ := h 72 (by norm_num) rowsDense rowsDense_period ((22 / 29 - c) / 2)
    (by linarith)
  have h1 := hN (29 * (N + 1)) (by omega) (0, 0)
  rw [density_rowsDense (N + 1) (by omega)] at h1
  linarith

theorem not_oscillator_phase_density_le_three_quarters :
    ¬ ∀ p : ℕ, 0 < p → ∀ x : Config, life^[p] x = x → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ, (liveCount x (box v n) : ℝ) / (n : ℝ) ^ 2 ≤ 3 / 4 + ε :=
  oscillator_phase_density_not_le (3 / 4) (by norm_num)
