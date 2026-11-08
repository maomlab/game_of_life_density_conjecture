import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 9..17. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_9_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 9 = true :=
  VSym.of_range' (f := fun i => d.orb i 9) 0 96 (by decide +kernel)
theorem orb_9_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 9 = true :=
  VSym.of_range' (f := fun i => d.orb i 9) 96 192 (by decide +kernel)
theorem orb_9_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 9 = true :=
  VSym.of_range' (f := fun i => d.orb i 9) 192 288 (by decide +kernel)
theorem orb_9_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 9 = true :=
  VSym.of_range' (f := fun i => d.orb i 9) 288 384 (by decide +kernel)
theorem orb_9_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 9 = true :=
  VSym.of_range' (f := fun i => d.orb i 9) 384 480 (by decide +kernel)
theorem orb_9_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 9 = true :=
  VSym.of_range' (f := fun i => d.orb i 9) 480 576 (by decide +kernel)
theorem orb_9_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 9 = true :=
  VSym.of_range' (f := fun i => d.orb i 9) 576 672 (by decide +kernel)
theorem orb_9_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 9 = true :=
  VSym.of_range' (f := fun i => d.orb i 9) 672 687 (by decide +kernel)
theorem orb_10_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 10 = true :=
  VSym.of_range' (f := fun i => d.orb i 10) 0 96 (by decide +kernel)
theorem orb_10_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 10 = true :=
  VSym.of_range' (f := fun i => d.orb i 10) 96 192 (by decide +kernel)
theorem orb_10_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 10 = true :=
  VSym.of_range' (f := fun i => d.orb i 10) 192 288 (by decide +kernel)
theorem orb_10_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 10 = true :=
  VSym.of_range' (f := fun i => d.orb i 10) 288 384 (by decide +kernel)
theorem orb_10_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 10 = true :=
  VSym.of_range' (f := fun i => d.orb i 10) 384 480 (by decide +kernel)
theorem orb_10_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 10 = true :=
  VSym.of_range' (f := fun i => d.orb i 10) 480 576 (by decide +kernel)
theorem orb_10_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 10 = true :=
  VSym.of_range' (f := fun i => d.orb i 10) 576 672 (by decide +kernel)
theorem orb_10_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 10 = true :=
  VSym.of_range' (f := fun i => d.orb i 10) 672 687 (by decide +kernel)
theorem orb_11_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 11 = true :=
  VSym.of_range' (f := fun i => d.orb i 11) 0 96 (by decide +kernel)
theorem orb_11_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 11 = true :=
  VSym.of_range' (f := fun i => d.orb i 11) 96 192 (by decide +kernel)
theorem orb_11_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 11 = true :=
  VSym.of_range' (f := fun i => d.orb i 11) 192 288 (by decide +kernel)
theorem orb_11_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 11 = true :=
  VSym.of_range' (f := fun i => d.orb i 11) 288 384 (by decide +kernel)
theorem orb_11_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 11 = true :=
  VSym.of_range' (f := fun i => d.orb i 11) 384 480 (by decide +kernel)
theorem orb_11_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 11 = true :=
  VSym.of_range' (f := fun i => d.orb i 11) 480 576 (by decide +kernel)
theorem orb_11_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 11 = true :=
  VSym.of_range' (f := fun i => d.orb i 11) 576 672 (by decide +kernel)
theorem orb_11_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 11 = true :=
  VSym.of_range' (f := fun i => d.orb i 11) 672 687 (by decide +kernel)
theorem orb_12_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 12 = true :=
  VSym.of_range' (f := fun i => d.orb i 12) 0 96 (by decide +kernel)
theorem orb_12_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 12 = true :=
  VSym.of_range' (f := fun i => d.orb i 12) 96 192 (by decide +kernel)
theorem orb_12_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 12 = true :=
  VSym.of_range' (f := fun i => d.orb i 12) 192 288 (by decide +kernel)
theorem orb_12_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 12 = true :=
  VSym.of_range' (f := fun i => d.orb i 12) 288 384 (by decide +kernel)
theorem orb_12_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 12 = true :=
  VSym.of_range' (f := fun i => d.orb i 12) 384 480 (by decide +kernel)
theorem orb_12_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 12 = true :=
  VSym.of_range' (f := fun i => d.orb i 12) 480 576 (by decide +kernel)
theorem orb_12_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 12 = true :=
  VSym.of_range' (f := fun i => d.orb i 12) 576 672 (by decide +kernel)
theorem orb_12_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 12 = true :=
  VSym.of_range' (f := fun i => d.orb i 12) 672 687 (by decide +kernel)
theorem orb_13_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 13 = true :=
  VSym.of_range' (f := fun i => d.orb i 13) 0 96 (by decide +kernel)
theorem orb_13_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 13 = true :=
  VSym.of_range' (f := fun i => d.orb i 13) 96 192 (by decide +kernel)
theorem orb_13_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 13 = true :=
  VSym.of_range' (f := fun i => d.orb i 13) 192 288 (by decide +kernel)
theorem orb_13_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 13 = true :=
  VSym.of_range' (f := fun i => d.orb i 13) 288 384 (by decide +kernel)
theorem orb_13_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 13 = true :=
  VSym.of_range' (f := fun i => d.orb i 13) 384 480 (by decide +kernel)
theorem orb_13_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 13 = true :=
  VSym.of_range' (f := fun i => d.orb i 13) 480 576 (by decide +kernel)
theorem orb_13_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 13 = true :=
  VSym.of_range' (f := fun i => d.orb i 13) 576 672 (by decide +kernel)
theorem orb_13_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 13 = true :=
  VSym.of_range' (f := fun i => d.orb i 13) 672 687 (by decide +kernel)
theorem orb_14_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 14 = true :=
  VSym.of_range' (f := fun i => d.orb i 14) 0 96 (by decide +kernel)
theorem orb_14_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 14 = true :=
  VSym.of_range' (f := fun i => d.orb i 14) 96 192 (by decide +kernel)
theorem orb_14_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 14 = true :=
  VSym.of_range' (f := fun i => d.orb i 14) 192 288 (by decide +kernel)
theorem orb_14_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 14 = true :=
  VSym.of_range' (f := fun i => d.orb i 14) 288 384 (by decide +kernel)
theorem orb_14_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 14 = true :=
  VSym.of_range' (f := fun i => d.orb i 14) 384 480 (by decide +kernel)
theorem orb_14_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 14 = true :=
  VSym.of_range' (f := fun i => d.orb i 14) 480 576 (by decide +kernel)
theorem orb_14_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 14 = true :=
  VSym.of_range' (f := fun i => d.orb i 14) 576 672 (by decide +kernel)
theorem orb_14_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 14 = true :=
  VSym.of_range' (f := fun i => d.orb i 14) 672 687 (by decide +kernel)
theorem orb_15_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 15 = true :=
  VSym.of_range' (f := fun i => d.orb i 15) 0 96 (by decide +kernel)
theorem orb_15_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 15 = true :=
  VSym.of_range' (f := fun i => d.orb i 15) 96 192 (by decide +kernel)
theorem orb_15_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 15 = true :=
  VSym.of_range' (f := fun i => d.orb i 15) 192 288 (by decide +kernel)
theorem orb_15_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 15 = true :=
  VSym.of_range' (f := fun i => d.orb i 15) 288 384 (by decide +kernel)
theorem orb_15_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 15 = true :=
  VSym.of_range' (f := fun i => d.orb i 15) 384 480 (by decide +kernel)
theorem orb_15_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 15 = true :=
  VSym.of_range' (f := fun i => d.orb i 15) 480 576 (by decide +kernel)
theorem orb_15_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 15 = true :=
  VSym.of_range' (f := fun i => d.orb i 15) 576 672 (by decide +kernel)
theorem orb_15_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 15 = true :=
  VSym.of_range' (f := fun i => d.orb i 15) 672 687 (by decide +kernel)
theorem orb_16_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 16 = true :=
  VSym.of_range' (f := fun i => d.orb i 16) 0 96 (by decide +kernel)
theorem orb_16_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 16 = true :=
  VSym.of_range' (f := fun i => d.orb i 16) 96 192 (by decide +kernel)
theorem orb_16_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 16 = true :=
  VSym.of_range' (f := fun i => d.orb i 16) 192 288 (by decide +kernel)
theorem orb_16_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 16 = true :=
  VSym.of_range' (f := fun i => d.orb i 16) 288 384 (by decide +kernel)
theorem orb_16_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 16 = true :=
  VSym.of_range' (f := fun i => d.orb i 16) 384 480 (by decide +kernel)
theorem orb_16_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 16 = true :=
  VSym.of_range' (f := fun i => d.orb i 16) 480 576 (by decide +kernel)
theorem orb_16_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 16 = true :=
  VSym.of_range' (f := fun i => d.orb i 16) 576 672 (by decide +kernel)
theorem orb_16_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 16 = true :=
  VSym.of_range' (f := fun i => d.orb i 16) 672 687 (by decide +kernel)
theorem orb_17_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 17 = true :=
  VSym.of_range' (f := fun i => d.orb i 17) 0 96 (by decide +kernel)
theorem orb_17_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 17 = true :=
  VSym.of_range' (f := fun i => d.orb i 17) 96 192 (by decide +kernel)
theorem orb_17_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 17 = true :=
  VSym.of_range' (f := fun i => d.orb i 17) 192 288 (by decide +kernel)
theorem orb_17_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 17 = true :=
  VSym.of_range' (f := fun i => d.orb i 17) 288 384 (by decide +kernel)
theorem orb_17_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 17 = true :=
  VSym.of_range' (f := fun i => d.orb i 17) 384 480 (by decide +kernel)
theorem orb_17_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 17 = true :=
  VSym.of_range' (f := fun i => d.orb i 17) 480 576 (by decide +kernel)
theorem orb_17_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 17 = true :=
  VSym.of_range' (f := fun i => d.orb i 17) 576 672 (by decide +kernel)
theorem orb_17_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 17 = true :=
  VSym.of_range' (f := fun i => d.orb i 17) 672 687 (by decide +kernel)
end VSym7
