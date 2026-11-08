import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 54..62. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_54_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 54 = true :=
  VSym.of_range' (f := fun i => d.orb i 54) 0 96 (by decide +kernel)
theorem orb_54_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 54 = true :=
  VSym.of_range' (f := fun i => d.orb i 54) 96 192 (by decide +kernel)
theorem orb_54_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 54 = true :=
  VSym.of_range' (f := fun i => d.orb i 54) 192 288 (by decide +kernel)
theorem orb_54_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 54 = true :=
  VSym.of_range' (f := fun i => d.orb i 54) 288 384 (by decide +kernel)
theorem orb_54_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 54 = true :=
  VSym.of_range' (f := fun i => d.orb i 54) 384 480 (by decide +kernel)
theorem orb_54_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 54 = true :=
  VSym.of_range' (f := fun i => d.orb i 54) 480 576 (by decide +kernel)
theorem orb_54_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 54 = true :=
  VSym.of_range' (f := fun i => d.orb i 54) 576 672 (by decide +kernel)
theorem orb_54_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 54 = true :=
  VSym.of_range' (f := fun i => d.orb i 54) 672 687 (by decide +kernel)
theorem orb_55_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 55 = true :=
  VSym.of_range' (f := fun i => d.orb i 55) 0 96 (by decide +kernel)
theorem orb_55_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 55 = true :=
  VSym.of_range' (f := fun i => d.orb i 55) 96 192 (by decide +kernel)
theorem orb_55_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 55 = true :=
  VSym.of_range' (f := fun i => d.orb i 55) 192 288 (by decide +kernel)
theorem orb_55_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 55 = true :=
  VSym.of_range' (f := fun i => d.orb i 55) 288 384 (by decide +kernel)
theorem orb_55_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 55 = true :=
  VSym.of_range' (f := fun i => d.orb i 55) 384 480 (by decide +kernel)
theorem orb_55_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 55 = true :=
  VSym.of_range' (f := fun i => d.orb i 55) 480 576 (by decide +kernel)
theorem orb_55_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 55 = true :=
  VSym.of_range' (f := fun i => d.orb i 55) 576 672 (by decide +kernel)
theorem orb_55_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 55 = true :=
  VSym.of_range' (f := fun i => d.orb i 55) 672 687 (by decide +kernel)
theorem orb_56_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 56 = true :=
  VSym.of_range' (f := fun i => d.orb i 56) 0 96 (by decide +kernel)
theorem orb_56_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 56 = true :=
  VSym.of_range' (f := fun i => d.orb i 56) 96 192 (by decide +kernel)
theorem orb_56_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 56 = true :=
  VSym.of_range' (f := fun i => d.orb i 56) 192 288 (by decide +kernel)
theorem orb_56_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 56 = true :=
  VSym.of_range' (f := fun i => d.orb i 56) 288 384 (by decide +kernel)
theorem orb_56_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 56 = true :=
  VSym.of_range' (f := fun i => d.orb i 56) 384 480 (by decide +kernel)
theorem orb_56_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 56 = true :=
  VSym.of_range' (f := fun i => d.orb i 56) 480 576 (by decide +kernel)
theorem orb_56_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 56 = true :=
  VSym.of_range' (f := fun i => d.orb i 56) 576 672 (by decide +kernel)
theorem orb_56_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 56 = true :=
  VSym.of_range' (f := fun i => d.orb i 56) 672 687 (by decide +kernel)
theorem orb_57_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 57 = true :=
  VSym.of_range' (f := fun i => d.orb i 57) 0 96 (by decide +kernel)
theorem orb_57_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 57 = true :=
  VSym.of_range' (f := fun i => d.orb i 57) 96 192 (by decide +kernel)
theorem orb_57_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 57 = true :=
  VSym.of_range' (f := fun i => d.orb i 57) 192 288 (by decide +kernel)
theorem orb_57_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 57 = true :=
  VSym.of_range' (f := fun i => d.orb i 57) 288 384 (by decide +kernel)
theorem orb_57_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 57 = true :=
  VSym.of_range' (f := fun i => d.orb i 57) 384 480 (by decide +kernel)
theorem orb_57_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 57 = true :=
  VSym.of_range' (f := fun i => d.orb i 57) 480 576 (by decide +kernel)
theorem orb_57_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 57 = true :=
  VSym.of_range' (f := fun i => d.orb i 57) 576 672 (by decide +kernel)
theorem orb_57_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 57 = true :=
  VSym.of_range' (f := fun i => d.orb i 57) 672 687 (by decide +kernel)
theorem orb_58_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 58 = true :=
  VSym.of_range' (f := fun i => d.orb i 58) 0 96 (by decide +kernel)
theorem orb_58_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 58 = true :=
  VSym.of_range' (f := fun i => d.orb i 58) 96 192 (by decide +kernel)
theorem orb_58_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 58 = true :=
  VSym.of_range' (f := fun i => d.orb i 58) 192 288 (by decide +kernel)
theorem orb_58_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 58 = true :=
  VSym.of_range' (f := fun i => d.orb i 58) 288 384 (by decide +kernel)
theorem orb_58_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 58 = true :=
  VSym.of_range' (f := fun i => d.orb i 58) 384 480 (by decide +kernel)
theorem orb_58_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 58 = true :=
  VSym.of_range' (f := fun i => d.orb i 58) 480 576 (by decide +kernel)
theorem orb_58_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 58 = true :=
  VSym.of_range' (f := fun i => d.orb i 58) 576 672 (by decide +kernel)
theorem orb_58_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 58 = true :=
  VSym.of_range' (f := fun i => d.orb i 58) 672 687 (by decide +kernel)
theorem orb_59_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 59 = true :=
  VSym.of_range' (f := fun i => d.orb i 59) 0 96 (by decide +kernel)
theorem orb_59_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 59 = true :=
  VSym.of_range' (f := fun i => d.orb i 59) 96 192 (by decide +kernel)
theorem orb_59_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 59 = true :=
  VSym.of_range' (f := fun i => d.orb i 59) 192 288 (by decide +kernel)
theorem orb_59_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 59 = true :=
  VSym.of_range' (f := fun i => d.orb i 59) 288 384 (by decide +kernel)
theorem orb_59_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 59 = true :=
  VSym.of_range' (f := fun i => d.orb i 59) 384 480 (by decide +kernel)
theorem orb_59_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 59 = true :=
  VSym.of_range' (f := fun i => d.orb i 59) 480 576 (by decide +kernel)
theorem orb_59_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 59 = true :=
  VSym.of_range' (f := fun i => d.orb i 59) 576 672 (by decide +kernel)
theorem orb_59_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 59 = true :=
  VSym.of_range' (f := fun i => d.orb i 59) 672 687 (by decide +kernel)
theorem orb_60_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 60 = true :=
  VSym.of_range' (f := fun i => d.orb i 60) 0 96 (by decide +kernel)
theorem orb_60_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 60 = true :=
  VSym.of_range' (f := fun i => d.orb i 60) 96 192 (by decide +kernel)
theorem orb_60_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 60 = true :=
  VSym.of_range' (f := fun i => d.orb i 60) 192 288 (by decide +kernel)
theorem orb_60_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 60 = true :=
  VSym.of_range' (f := fun i => d.orb i 60) 288 384 (by decide +kernel)
theorem orb_60_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 60 = true :=
  VSym.of_range' (f := fun i => d.orb i 60) 384 480 (by decide +kernel)
theorem orb_60_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 60 = true :=
  VSym.of_range' (f := fun i => d.orb i 60) 480 576 (by decide +kernel)
theorem orb_60_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 60 = true :=
  VSym.of_range' (f := fun i => d.orb i 60) 576 672 (by decide +kernel)
theorem orb_60_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 60 = true :=
  VSym.of_range' (f := fun i => d.orb i 60) 672 687 (by decide +kernel)
theorem orb_61_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 61 = true :=
  VSym.of_range' (f := fun i => d.orb i 61) 0 96 (by decide +kernel)
theorem orb_61_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 61 = true :=
  VSym.of_range' (f := fun i => d.orb i 61) 96 192 (by decide +kernel)
theorem orb_61_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 61 = true :=
  VSym.of_range' (f := fun i => d.orb i 61) 192 288 (by decide +kernel)
theorem orb_61_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 61 = true :=
  VSym.of_range' (f := fun i => d.orb i 61) 288 384 (by decide +kernel)
theorem orb_61_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 61 = true :=
  VSym.of_range' (f := fun i => d.orb i 61) 384 480 (by decide +kernel)
theorem orb_61_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 61 = true :=
  VSym.of_range' (f := fun i => d.orb i 61) 480 576 (by decide +kernel)
theorem orb_61_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 61 = true :=
  VSym.of_range' (f := fun i => d.orb i 61) 576 672 (by decide +kernel)
theorem orb_61_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 61 = true :=
  VSym.of_range' (f := fun i => d.orb i 61) 672 687 (by decide +kernel)
theorem orb_62_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 62 = true :=
  VSym.of_range' (f := fun i => d.orb i 62) 0 96 (by decide +kernel)
theorem orb_62_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 62 = true :=
  VSym.of_range' (f := fun i => d.orb i 62) 96 192 (by decide +kernel)
theorem orb_62_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 62 = true :=
  VSym.of_range' (f := fun i => d.orb i 62) 192 288 (by decide +kernel)
theorem orb_62_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 62 = true :=
  VSym.of_range' (f := fun i => d.orb i 62) 288 384 (by decide +kernel)
theorem orb_62_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 62 = true :=
  VSym.of_range' (f := fun i => d.orb i 62) 384 480 (by decide +kernel)
theorem orb_62_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 62 = true :=
  VSym.of_range' (f := fun i => d.orb i 62) 480 576 (by decide +kernel)
theorem orb_62_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 62 = true :=
  VSym.of_range' (f := fun i => d.orb i 62) 576 672 (by decide +kernel)
theorem orb_62_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 62 = true :=
  VSym.of_range' (f := fun i => d.orb i 62) 672 687 (by decide +kernel)
end VSym7
