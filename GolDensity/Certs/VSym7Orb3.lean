import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 27..35. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_27_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 27 = true :=
  VSym.of_range' (f := fun i => d.orb i 27) 0 96 (by decide +kernel)
theorem orb_27_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 27 = true :=
  VSym.of_range' (f := fun i => d.orb i 27) 96 192 (by decide +kernel)
theorem orb_27_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 27 = true :=
  VSym.of_range' (f := fun i => d.orb i 27) 192 288 (by decide +kernel)
theorem orb_27_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 27 = true :=
  VSym.of_range' (f := fun i => d.orb i 27) 288 384 (by decide +kernel)
theorem orb_27_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 27 = true :=
  VSym.of_range' (f := fun i => d.orb i 27) 384 480 (by decide +kernel)
theorem orb_27_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 27 = true :=
  VSym.of_range' (f := fun i => d.orb i 27) 480 576 (by decide +kernel)
theorem orb_27_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 27 = true :=
  VSym.of_range' (f := fun i => d.orb i 27) 576 672 (by decide +kernel)
theorem orb_27_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 27 = true :=
  VSym.of_range' (f := fun i => d.orb i 27) 672 687 (by decide +kernel)
theorem orb_28_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 28 = true :=
  VSym.of_range' (f := fun i => d.orb i 28) 0 96 (by decide +kernel)
theorem orb_28_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 28 = true :=
  VSym.of_range' (f := fun i => d.orb i 28) 96 192 (by decide +kernel)
theorem orb_28_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 28 = true :=
  VSym.of_range' (f := fun i => d.orb i 28) 192 288 (by decide +kernel)
theorem orb_28_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 28 = true :=
  VSym.of_range' (f := fun i => d.orb i 28) 288 384 (by decide +kernel)
theorem orb_28_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 28 = true :=
  VSym.of_range' (f := fun i => d.orb i 28) 384 480 (by decide +kernel)
theorem orb_28_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 28 = true :=
  VSym.of_range' (f := fun i => d.orb i 28) 480 576 (by decide +kernel)
theorem orb_28_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 28 = true :=
  VSym.of_range' (f := fun i => d.orb i 28) 576 672 (by decide +kernel)
theorem orb_28_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 28 = true :=
  VSym.of_range' (f := fun i => d.orb i 28) 672 687 (by decide +kernel)
theorem orb_29_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 29 = true :=
  VSym.of_range' (f := fun i => d.orb i 29) 0 96 (by decide +kernel)
theorem orb_29_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 29 = true :=
  VSym.of_range' (f := fun i => d.orb i 29) 96 192 (by decide +kernel)
theorem orb_29_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 29 = true :=
  VSym.of_range' (f := fun i => d.orb i 29) 192 288 (by decide +kernel)
theorem orb_29_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 29 = true :=
  VSym.of_range' (f := fun i => d.orb i 29) 288 384 (by decide +kernel)
theorem orb_29_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 29 = true :=
  VSym.of_range' (f := fun i => d.orb i 29) 384 480 (by decide +kernel)
theorem orb_29_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 29 = true :=
  VSym.of_range' (f := fun i => d.orb i 29) 480 576 (by decide +kernel)
theorem orb_29_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 29 = true :=
  VSym.of_range' (f := fun i => d.orb i 29) 576 672 (by decide +kernel)
theorem orb_29_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 29 = true :=
  VSym.of_range' (f := fun i => d.orb i 29) 672 687 (by decide +kernel)
theorem orb_30_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 30 = true :=
  VSym.of_range' (f := fun i => d.orb i 30) 0 96 (by decide +kernel)
theorem orb_30_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 30 = true :=
  VSym.of_range' (f := fun i => d.orb i 30) 96 192 (by decide +kernel)
theorem orb_30_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 30 = true :=
  VSym.of_range' (f := fun i => d.orb i 30) 192 288 (by decide +kernel)
theorem orb_30_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 30 = true :=
  VSym.of_range' (f := fun i => d.orb i 30) 288 384 (by decide +kernel)
theorem orb_30_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 30 = true :=
  VSym.of_range' (f := fun i => d.orb i 30) 384 480 (by decide +kernel)
theorem orb_30_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 30 = true :=
  VSym.of_range' (f := fun i => d.orb i 30) 480 576 (by decide +kernel)
theorem orb_30_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 30 = true :=
  VSym.of_range' (f := fun i => d.orb i 30) 576 672 (by decide +kernel)
theorem orb_30_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 30 = true :=
  VSym.of_range' (f := fun i => d.orb i 30) 672 687 (by decide +kernel)
theorem orb_31_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 31 = true :=
  VSym.of_range' (f := fun i => d.orb i 31) 0 96 (by decide +kernel)
theorem orb_31_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 31 = true :=
  VSym.of_range' (f := fun i => d.orb i 31) 96 192 (by decide +kernel)
theorem orb_31_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 31 = true :=
  VSym.of_range' (f := fun i => d.orb i 31) 192 288 (by decide +kernel)
theorem orb_31_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 31 = true :=
  VSym.of_range' (f := fun i => d.orb i 31) 288 384 (by decide +kernel)
theorem orb_31_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 31 = true :=
  VSym.of_range' (f := fun i => d.orb i 31) 384 480 (by decide +kernel)
theorem orb_31_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 31 = true :=
  VSym.of_range' (f := fun i => d.orb i 31) 480 576 (by decide +kernel)
theorem orb_31_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 31 = true :=
  VSym.of_range' (f := fun i => d.orb i 31) 576 672 (by decide +kernel)
theorem orb_31_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 31 = true :=
  VSym.of_range' (f := fun i => d.orb i 31) 672 687 (by decide +kernel)
theorem orb_32_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 32 = true :=
  VSym.of_range' (f := fun i => d.orb i 32) 0 96 (by decide +kernel)
theorem orb_32_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 32 = true :=
  VSym.of_range' (f := fun i => d.orb i 32) 96 192 (by decide +kernel)
theorem orb_32_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 32 = true :=
  VSym.of_range' (f := fun i => d.orb i 32) 192 288 (by decide +kernel)
theorem orb_32_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 32 = true :=
  VSym.of_range' (f := fun i => d.orb i 32) 288 384 (by decide +kernel)
theorem orb_32_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 32 = true :=
  VSym.of_range' (f := fun i => d.orb i 32) 384 480 (by decide +kernel)
theorem orb_32_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 32 = true :=
  VSym.of_range' (f := fun i => d.orb i 32) 480 576 (by decide +kernel)
theorem orb_32_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 32 = true :=
  VSym.of_range' (f := fun i => d.orb i 32) 576 672 (by decide +kernel)
theorem orb_32_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 32 = true :=
  VSym.of_range' (f := fun i => d.orb i 32) 672 687 (by decide +kernel)
theorem orb_33_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 33 = true :=
  VSym.of_range' (f := fun i => d.orb i 33) 0 96 (by decide +kernel)
theorem orb_33_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 33 = true :=
  VSym.of_range' (f := fun i => d.orb i 33) 96 192 (by decide +kernel)
theorem orb_33_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 33 = true :=
  VSym.of_range' (f := fun i => d.orb i 33) 192 288 (by decide +kernel)
theorem orb_33_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 33 = true :=
  VSym.of_range' (f := fun i => d.orb i 33) 288 384 (by decide +kernel)
theorem orb_33_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 33 = true :=
  VSym.of_range' (f := fun i => d.orb i 33) 384 480 (by decide +kernel)
theorem orb_33_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 33 = true :=
  VSym.of_range' (f := fun i => d.orb i 33) 480 576 (by decide +kernel)
theorem orb_33_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 33 = true :=
  VSym.of_range' (f := fun i => d.orb i 33) 576 672 (by decide +kernel)
theorem orb_33_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 33 = true :=
  VSym.of_range' (f := fun i => d.orb i 33) 672 687 (by decide +kernel)
theorem orb_34_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 34 = true :=
  VSym.of_range' (f := fun i => d.orb i 34) 0 96 (by decide +kernel)
theorem orb_34_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 34 = true :=
  VSym.of_range' (f := fun i => d.orb i 34) 96 192 (by decide +kernel)
theorem orb_34_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 34 = true :=
  VSym.of_range' (f := fun i => d.orb i 34) 192 288 (by decide +kernel)
theorem orb_34_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 34 = true :=
  VSym.of_range' (f := fun i => d.orb i 34) 288 384 (by decide +kernel)
theorem orb_34_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 34 = true :=
  VSym.of_range' (f := fun i => d.orb i 34) 384 480 (by decide +kernel)
theorem orb_34_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 34 = true :=
  VSym.of_range' (f := fun i => d.orb i 34) 480 576 (by decide +kernel)
theorem orb_34_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 34 = true :=
  VSym.of_range' (f := fun i => d.orb i 34) 576 672 (by decide +kernel)
theorem orb_34_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 34 = true :=
  VSym.of_range' (f := fun i => d.orb i 34) 672 687 (by decide +kernel)
theorem orb_35_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 35 = true :=
  VSym.of_range' (f := fun i => d.orb i 35) 0 96 (by decide +kernel)
theorem orb_35_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 35 = true :=
  VSym.of_range' (f := fun i => d.orb i 35) 96 192 (by decide +kernel)
theorem orb_35_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 35 = true :=
  VSym.of_range' (f := fun i => d.orb i 35) 192 288 (by decide +kernel)
theorem orb_35_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 35 = true :=
  VSym.of_range' (f := fun i => d.orb i 35) 288 384 (by decide +kernel)
theorem orb_35_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 35 = true :=
  VSym.of_range' (f := fun i => d.orb i 35) 384 480 (by decide +kernel)
theorem orb_35_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 35 = true :=
  VSym.of_range' (f := fun i => d.orb i 35) 480 576 (by decide +kernel)
theorem orb_35_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 35 = true :=
  VSym.of_range' (f := fun i => d.orb i 35) 576 672 (by decide +kernel)
theorem orb_35_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 35 = true :=
  VSym.of_range' (f := fun i => d.orb i 35) 672 687 (by decide +kernel)
end VSym7
