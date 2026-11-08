import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 0..8. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_0_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 0 = true :=
  VSym.of_range' (f := fun i => d.orb i 0) 0 96 (by decide +kernel)
theorem orb_0_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 0 = true :=
  VSym.of_range' (f := fun i => d.orb i 0) 96 192 (by decide +kernel)
theorem orb_0_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 0 = true :=
  VSym.of_range' (f := fun i => d.orb i 0) 192 288 (by decide +kernel)
theorem orb_0_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 0 = true :=
  VSym.of_range' (f := fun i => d.orb i 0) 288 384 (by decide +kernel)
theorem orb_0_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 0 = true :=
  VSym.of_range' (f := fun i => d.orb i 0) 384 480 (by decide +kernel)
theorem orb_0_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 0 = true :=
  VSym.of_range' (f := fun i => d.orb i 0) 480 576 (by decide +kernel)
theorem orb_0_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 0 = true :=
  VSym.of_range' (f := fun i => d.orb i 0) 576 672 (by decide +kernel)
theorem orb_0_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 0 = true :=
  VSym.of_range' (f := fun i => d.orb i 0) 672 687 (by decide +kernel)
theorem orb_1_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 1 = true :=
  VSym.of_range' (f := fun i => d.orb i 1) 0 96 (by decide +kernel)
theorem orb_1_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 1 = true :=
  VSym.of_range' (f := fun i => d.orb i 1) 96 192 (by decide +kernel)
theorem orb_1_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 1 = true :=
  VSym.of_range' (f := fun i => d.orb i 1) 192 288 (by decide +kernel)
theorem orb_1_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 1 = true :=
  VSym.of_range' (f := fun i => d.orb i 1) 288 384 (by decide +kernel)
theorem orb_1_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 1 = true :=
  VSym.of_range' (f := fun i => d.orb i 1) 384 480 (by decide +kernel)
theorem orb_1_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 1 = true :=
  VSym.of_range' (f := fun i => d.orb i 1) 480 576 (by decide +kernel)
theorem orb_1_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 1 = true :=
  VSym.of_range' (f := fun i => d.orb i 1) 576 672 (by decide +kernel)
theorem orb_1_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 1 = true :=
  VSym.of_range' (f := fun i => d.orb i 1) 672 687 (by decide +kernel)
theorem orb_2_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 2 = true :=
  VSym.of_range' (f := fun i => d.orb i 2) 0 96 (by decide +kernel)
theorem orb_2_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 2 = true :=
  VSym.of_range' (f := fun i => d.orb i 2) 96 192 (by decide +kernel)
theorem orb_2_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 2 = true :=
  VSym.of_range' (f := fun i => d.orb i 2) 192 288 (by decide +kernel)
theorem orb_2_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 2 = true :=
  VSym.of_range' (f := fun i => d.orb i 2) 288 384 (by decide +kernel)
theorem orb_2_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 2 = true :=
  VSym.of_range' (f := fun i => d.orb i 2) 384 480 (by decide +kernel)
theorem orb_2_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 2 = true :=
  VSym.of_range' (f := fun i => d.orb i 2) 480 576 (by decide +kernel)
theorem orb_2_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 2 = true :=
  VSym.of_range' (f := fun i => d.orb i 2) 576 672 (by decide +kernel)
theorem orb_2_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 2 = true :=
  VSym.of_range' (f := fun i => d.orb i 2) 672 687 (by decide +kernel)
theorem orb_3_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 3 = true :=
  VSym.of_range' (f := fun i => d.orb i 3) 0 96 (by decide +kernel)
theorem orb_3_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 3 = true :=
  VSym.of_range' (f := fun i => d.orb i 3) 96 192 (by decide +kernel)
theorem orb_3_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 3 = true :=
  VSym.of_range' (f := fun i => d.orb i 3) 192 288 (by decide +kernel)
theorem orb_3_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 3 = true :=
  VSym.of_range' (f := fun i => d.orb i 3) 288 384 (by decide +kernel)
theorem orb_3_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 3 = true :=
  VSym.of_range' (f := fun i => d.orb i 3) 384 480 (by decide +kernel)
theorem orb_3_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 3 = true :=
  VSym.of_range' (f := fun i => d.orb i 3) 480 576 (by decide +kernel)
theorem orb_3_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 3 = true :=
  VSym.of_range' (f := fun i => d.orb i 3) 576 672 (by decide +kernel)
theorem orb_3_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 3 = true :=
  VSym.of_range' (f := fun i => d.orb i 3) 672 687 (by decide +kernel)
theorem orb_4_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 4 = true :=
  VSym.of_range' (f := fun i => d.orb i 4) 0 96 (by decide +kernel)
theorem orb_4_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 4 = true :=
  VSym.of_range' (f := fun i => d.orb i 4) 96 192 (by decide +kernel)
theorem orb_4_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 4 = true :=
  VSym.of_range' (f := fun i => d.orb i 4) 192 288 (by decide +kernel)
theorem orb_4_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 4 = true :=
  VSym.of_range' (f := fun i => d.orb i 4) 288 384 (by decide +kernel)
theorem orb_4_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 4 = true :=
  VSym.of_range' (f := fun i => d.orb i 4) 384 480 (by decide +kernel)
theorem orb_4_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 4 = true :=
  VSym.of_range' (f := fun i => d.orb i 4) 480 576 (by decide +kernel)
theorem orb_4_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 4 = true :=
  VSym.of_range' (f := fun i => d.orb i 4) 576 672 (by decide +kernel)
theorem orb_4_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 4 = true :=
  VSym.of_range' (f := fun i => d.orb i 4) 672 687 (by decide +kernel)
theorem orb_5_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 5 = true :=
  VSym.of_range' (f := fun i => d.orb i 5) 0 96 (by decide +kernel)
theorem orb_5_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 5 = true :=
  VSym.of_range' (f := fun i => d.orb i 5) 96 192 (by decide +kernel)
theorem orb_5_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 5 = true :=
  VSym.of_range' (f := fun i => d.orb i 5) 192 288 (by decide +kernel)
theorem orb_5_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 5 = true :=
  VSym.of_range' (f := fun i => d.orb i 5) 288 384 (by decide +kernel)
theorem orb_5_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 5 = true :=
  VSym.of_range' (f := fun i => d.orb i 5) 384 480 (by decide +kernel)
theorem orb_5_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 5 = true :=
  VSym.of_range' (f := fun i => d.orb i 5) 480 576 (by decide +kernel)
theorem orb_5_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 5 = true :=
  VSym.of_range' (f := fun i => d.orb i 5) 576 672 (by decide +kernel)
theorem orb_5_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 5 = true :=
  VSym.of_range' (f := fun i => d.orb i 5) 672 687 (by decide +kernel)
theorem orb_6_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 6 = true :=
  VSym.of_range' (f := fun i => d.orb i 6) 0 96 (by decide +kernel)
theorem orb_6_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 6 = true :=
  VSym.of_range' (f := fun i => d.orb i 6) 96 192 (by decide +kernel)
theorem orb_6_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 6 = true :=
  VSym.of_range' (f := fun i => d.orb i 6) 192 288 (by decide +kernel)
theorem orb_6_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 6 = true :=
  VSym.of_range' (f := fun i => d.orb i 6) 288 384 (by decide +kernel)
theorem orb_6_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 6 = true :=
  VSym.of_range' (f := fun i => d.orb i 6) 384 480 (by decide +kernel)
theorem orb_6_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 6 = true :=
  VSym.of_range' (f := fun i => d.orb i 6) 480 576 (by decide +kernel)
theorem orb_6_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 6 = true :=
  VSym.of_range' (f := fun i => d.orb i 6) 576 672 (by decide +kernel)
theorem orb_6_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 6 = true :=
  VSym.of_range' (f := fun i => d.orb i 6) 672 687 (by decide +kernel)
theorem orb_7_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 7 = true :=
  VSym.of_range' (f := fun i => d.orb i 7) 0 96 (by decide +kernel)
theorem orb_7_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 7 = true :=
  VSym.of_range' (f := fun i => d.orb i 7) 96 192 (by decide +kernel)
theorem orb_7_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 7 = true :=
  VSym.of_range' (f := fun i => d.orb i 7) 192 288 (by decide +kernel)
theorem orb_7_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 7 = true :=
  VSym.of_range' (f := fun i => d.orb i 7) 288 384 (by decide +kernel)
theorem orb_7_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 7 = true :=
  VSym.of_range' (f := fun i => d.orb i 7) 384 480 (by decide +kernel)
theorem orb_7_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 7 = true :=
  VSym.of_range' (f := fun i => d.orb i 7) 480 576 (by decide +kernel)
theorem orb_7_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 7 = true :=
  VSym.of_range' (f := fun i => d.orb i 7) 576 672 (by decide +kernel)
theorem orb_7_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 7 = true :=
  VSym.of_range' (f := fun i => d.orb i 7) 672 687 (by decide +kernel)
theorem orb_8_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 8 = true :=
  VSym.of_range' (f := fun i => d.orb i 8) 0 96 (by decide +kernel)
theorem orb_8_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 8 = true :=
  VSym.of_range' (f := fun i => d.orb i 8) 96 192 (by decide +kernel)
theorem orb_8_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 8 = true :=
  VSym.of_range' (f := fun i => d.orb i 8) 192 288 (by decide +kernel)
theorem orb_8_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 8 = true :=
  VSym.of_range' (f := fun i => d.orb i 8) 288 384 (by decide +kernel)
theorem orb_8_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 8 = true :=
  VSym.of_range' (f := fun i => d.orb i 8) 384 480 (by decide +kernel)
theorem orb_8_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 8 = true :=
  VSym.of_range' (f := fun i => d.orb i 8) 480 576 (by decide +kernel)
theorem orb_8_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 8 = true :=
  VSym.of_range' (f := fun i => d.orb i 8) 576 672 (by decide +kernel)
theorem orb_8_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 8 = true :=
  VSym.of_range' (f := fun i => d.orb i 8) 672 687 (by decide +kernel)
end VSym7
