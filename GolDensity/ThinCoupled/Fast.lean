import GolDensity.ThinCoupled.Defs

/-! Kernel-friendly forms of `rho` and `Fz` (explicit arithmetic instead of `Finset` sums). -/

namespace ThinCoupled

/-- `rho` as an explicit sum of 18 bit terms. -/
def rhoF (s : ℕ) : ℕ :=
    nb s 0 * 64 +
    nb s 1 * 8 +
    nb s 2 * 1 +
    nb s 3 * 128 +
    nb s 4 * 16 +
    nb s 5 * 2 +
    nb s 6 * 256 +
    nb s 7 * 32 +
    nb s 8 * 4 +
    nb s 9 * 32768 +
    nb s 10 * 4096 +
    nb s 11 * 512 +
    nb s 12 * 65536 +
    nb s 13 * 8192 +
    nb s 14 * 1024 +
    nb s 15 * 131072 +
    nb s 16 * 16384 +
    nb s 17 * 2048

theorem rho_eq (s : ℕ) : rho s = rhoF s := by
  simp only [rho, rhoF, Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-- `Fz` with `rhoF`. -/
def FzF (zq : ℕ → ℤ) (w : List ℕ) : ℤ := ((wins w).map fun s => zq s - zq (rhoF s)).sum

theorem Fz_eq (zq : ℕ → ℤ) (w : List ℕ) : Fz zq w = FzF zq w := by
  simp only [Fz, FzF, rho_eq]

end ThinCoupled

namespace ThinCoupled

theorem imp_bool_iff (b : Bool) (p : Prop) : (b = true → p) ↔ (b = false ∨ p) := by
  cases b <;> simp

end ThinCoupled
