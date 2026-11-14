import GolDensity.ThinCoupled.P6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.P6
open ThinCoupled

/-- Over the set bits of the 4096 successor masks: the third row is in the successor list and
the packed window slot is `zq s - zq (rho s)`. -/
noncomputable def okB : Bool :=
  allB 4096 fun key => allB 64 fun c =>
    !Nat.testBit (msk (key / 64) (key % 64)) c ||
      (decide (c ∈ succ (key / 64) (key % 64)) &&
        decide (zq (code3 (key / 64) (key % 64) c) - zq (rhoF (code3 (key / 64) (key % 64) c)) =
          zrS (key / 64) (key % 64) c))

theorem ok_true : okB = true := by decide +kernel

theorem ok_at (a b c : ℕ) (ha : a < 64) (hb : b < 64) (hc : c < 64) (h : Nat.testBit (msk a b) c = true) :
    c ∈ succ a b ∧ zq (code3 a b c) - zq (rhoF (code3 a b c)) = zrS a b c := by
  have h1 := (allB_iff 64 _).mp ((allB_iff 4096 _).mp ok_true (a * 64 + b) (by omega)) c hc
  have e1 : (a * 64 + b) / 64 = a := by omega
  have e2 : (a * 64 + b) % 64 = b := by omega
  simp only [e1, e2, h, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h1
  exact h1

/-- The allowed windows read through the successor masks. -/
theorem allowed_code3 (a b c : ℕ) (ha : a < 64) (hb : b < 64) (hc : c < 64) :
    Proto6.allowed (code3 a b c) = Nat.testBit (msk a b) c := by
  rw [Proto6.allowed_eq]
  unfold msk code3
  have d1 : (a % 8 + b % 8 * 8 + c % 8 * 64 + a / 8 % 8 * 512 + b / 8 % 8 * 4096 + c / 8 % 8 * 32768) % 8
      + (a % 8 + b % 8 * 8 + c % 8 * 64 + a / 8 % 8 * 512 + b / 8 % 8 * 4096 + c / 8 % 8 * 32768) / 512 % 8 * 8
      = a := by omega
  have d2 : (a % 8 + b % 8 * 8 + c % 8 * 64 + a / 8 % 8 * 512 + b / 8 % 8 * 4096 + c / 8 % 8 * 32768) / 8 % 8
      + (a % 8 + b % 8 * 8 + c % 8 * 64 + a / 8 % 8 * 512 + b / 8 % 8 * 4096 + c / 8 % 8 * 32768) / 4096 % 8 * 8
      = b := by omega
  have d3 : (a % 8 + b % 8 * 8 + c % 8 * 64 + a / 8 % 8 * 512 + b / 8 % 8 * 4096 + c / 8 % 8 * 32768) / 64 % 8
      + (a % 8 + b % 8 * 8 + c % 8 * 64 + a / 8 % 8 * 512 + b / 8 % 8 * 4096 + c / 8 % 8 * 32768) / 32768 % 8 * 8
      = c := by omega
  rw [d1, d2, d3]

end ThinCoupled.P6
