import GolDensity.StripS69Classes
import GolDensity.PhaseCounterexample

/-!
# (L3) The sector theorem for the 69 classes is sharp

The 8×14 torus witness (`src/gol_density/data/witnesses.json`, `torus_8x14`: a period-2 oscillator
of density `1/2` with "glue" windows outside the allowed set A1, found 2026-11-04) has all its pair
windows in the 69 classes.  So `S69_sector_density_half` cannot be improved: the sector contains a
period-2 oscillator of density exactly `1/2`.
-/

open Finset

namespace StripRegular

/-- Generation 0 of the 8×14 torus witness (14 columns, 8 rows). -/
def torus814 : Config := perConfig 14 8 3435312638211964491389011704203856

theorem life_torus814 : life torus814 = perConfig 14 8 3435067280926189616944915943734236 :=
  life_perConfig_eq 14 8 3435312638211964491389011704203856 3435067280926189616944915943734236 (by norm_num) (by norm_num) (by decide)

theorem life_torus814' : life (perConfig 14 8 3435067280926189616944915943734236) = torus814 :=
  life_perConfig_eq 14 8 3435067280926189616944915943734236 3435312638211964491389011704203856 (by norm_num) (by norm_num) (by decide)

theorem torus814_period : life (life torus814) = torus814 := by
  rw [life_torus814, life_torus814']

theorem winCode_torus814 (j i : ℤ) : winCode torus814 j i = winCode torus814 (j % 14) (i % 8) := by
  obtain ⟨a, ha⟩ : ∃ a, a = j % 14 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = i % 8 := ⟨_, rfl⟩
  rw [← ha, ← hb]
  simp only [winCode]
  rw [life_torus814]
  simp only [torus814, perConfig]
  rw [show (j - 1) % (14 : ℕ) = (a - 1) % (14 : ℕ) by push_cast; omega,
    show (j + 1) % (14 : ℕ) = (a + 1) % (14 : ℕ) by push_cast; omega,
    show j % (14 : ℕ) = a % (14 : ℕ) by push_cast; omega,
    show (i - 1) % (8 : ℕ) = (b - 1) % (8 : ℕ) by push_cast; omega,
    show (i + 1) % (8 : ℕ) = (b + 1) % (8 : ℕ) by push_cast; omega,
    show i % (8 : ℕ) = b % (8 : ℕ) by push_cast; omega]

/-- Boolean form of `InS69`. -/
def inS69b (w : ℕ) : Bool := S69reps.any fun r => (List.range 16).any fun s => w == symW s r

theorem inS69_of_b {w : ℕ} (h : inS69b w = true) : InS69 w := by
  simp only [inS69b, List.any_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨r, hr, s, hs, he⟩ := h
  exact ⟨r, hr, s, hs, he⟩

set_option maxHeartbeats 0 in
theorem torus814_tileb : ∀ a : ℕ, a < 14 → ∀ b : ℕ, b < 8 → inS69b (winCode torus814 (a : ℤ) (b : ℤ)) = true := by
  decide +kernel

theorem torus814_tile (a : ℕ) (ha : a < 14) (b : ℕ) (hb : b < 8) :
    InS69 (winCode torus814 (a : ℤ) (b : ℤ)) :=
  inS69_of_b (torus814_tileb a ha b hb)

theorem torus814_inS69 (j i : ℤ) : InS69 (winCode torus814 j i) := by
  rw [winCode_torus814]
  have h1 : 0 ≤ j % 14 := Int.emod_nonneg _ (by norm_num)
  have h2 : j % 14 < 14 := Int.emod_lt_of_pos _ (by norm_num)
  have h3 : 0 ≤ i % 8 := Int.emod_nonneg _ (by norm_num)
  have h4 : i % 8 < 8 := Int.emod_lt_of_pos _ (by norm_num)
  have := torus814_tile (j % 14).toNat (by omega) (i % 8).toNat (by omega)
  rwa [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h3] at this

theorem torus814_density (m : ℕ) (hm : 1 ≤ m) :
    phaseAvgDensity torus814 2 (0, 0) (56 * m) = 1 / 2 := by
  unfold phaseAvgDensity
  rw [sum_range_succ, sum_range_one, Function.iterate_zero, id, Function.iterate_one,
    life_torus814, show torus814 = perConfig 14 8 3435312638211964491389011704203856 from rfl,
    liveCount_perConfig 14 8 3435312638211964491389011704203856 56 1568 (by norm_num) (by norm_num) (by decide) m,
    liveCount_perConfig 14 8 3435067280926189616944915943734236 56 1568 (by norm_num) (by norm_num) (by decide) m]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  push_cast
  field_simp
  ring

/-- **The sector theorem is sharp**: a period-2 oscillator of density exactly `1/2` has all its pair
windows in the 69 classes. -/
theorem S69_sector_sharp : ∃ x : Config, life (life x) = x ∧ (∀ j i : ℤ, InS69 (winCode x j i)) ∧
    ∀ m ≥ 1, phaseAvgDensity x 2 (0, 0) (56 * m) = 1 / 2 :=
  ⟨torus814, torus814_period, torus814_inS69, torus814_density⟩

end StripRegular
