import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 18..26. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_18_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 18 = true :=
  VSym.of_range' (f := fun i => d.orb i 18) 0 96 (by decide +kernel)
theorem orb_18_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 18 = true :=
  VSym.of_range' (f := fun i => d.orb i 18) 96 192 (by decide +kernel)
theorem orb_18_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 18 = true :=
  VSym.of_range' (f := fun i => d.orb i 18) 192 288 (by decide +kernel)
theorem orb_18_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 18 = true :=
  VSym.of_range' (f := fun i => d.orb i 18) 288 384 (by decide +kernel)
theorem orb_18_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 18 = true :=
  VSym.of_range' (f := fun i => d.orb i 18) 384 480 (by decide +kernel)
theorem orb_18_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 18 = true :=
  VSym.of_range' (f := fun i => d.orb i 18) 480 576 (by decide +kernel)
theorem orb_18_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 18 = true :=
  VSym.of_range' (f := fun i => d.orb i 18) 576 672 (by decide +kernel)
theorem orb_18_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 18 = true :=
  VSym.of_range' (f := fun i => d.orb i 18) 672 687 (by decide +kernel)
theorem orb_19_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 19 = true :=
  VSym.of_range' (f := fun i => d.orb i 19) 0 96 (by decide +kernel)
theorem orb_19_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 19 = true :=
  VSym.of_range' (f := fun i => d.orb i 19) 96 192 (by decide +kernel)
theorem orb_19_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 19 = true :=
  VSym.of_range' (f := fun i => d.orb i 19) 192 288 (by decide +kernel)
theorem orb_19_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 19 = true :=
  VSym.of_range' (f := fun i => d.orb i 19) 288 384 (by decide +kernel)
theorem orb_19_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 19 = true :=
  VSym.of_range' (f := fun i => d.orb i 19) 384 480 (by decide +kernel)
theorem orb_19_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 19 = true :=
  VSym.of_range' (f := fun i => d.orb i 19) 480 576 (by decide +kernel)
theorem orb_19_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 19 = true :=
  VSym.of_range' (f := fun i => d.orb i 19) 576 672 (by decide +kernel)
theorem orb_19_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 19 = true :=
  VSym.of_range' (f := fun i => d.orb i 19) 672 687 (by decide +kernel)
theorem orb_20_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 20 = true :=
  VSym.of_range' (f := fun i => d.orb i 20) 0 96 (by decide +kernel)
theorem orb_20_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 20 = true :=
  VSym.of_range' (f := fun i => d.orb i 20) 96 192 (by decide +kernel)
theorem orb_20_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 20 = true :=
  VSym.of_range' (f := fun i => d.orb i 20) 192 288 (by decide +kernel)
theorem orb_20_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 20 = true :=
  VSym.of_range' (f := fun i => d.orb i 20) 288 384 (by decide +kernel)
theorem orb_20_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 20 = true :=
  VSym.of_range' (f := fun i => d.orb i 20) 384 480 (by decide +kernel)
theorem orb_20_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 20 = true :=
  VSym.of_range' (f := fun i => d.orb i 20) 480 576 (by decide +kernel)
theorem orb_20_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 20 = true :=
  VSym.of_range' (f := fun i => d.orb i 20) 576 672 (by decide +kernel)
theorem orb_20_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 20 = true :=
  VSym.of_range' (f := fun i => d.orb i 20) 672 687 (by decide +kernel)
theorem orb_21_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 21 = true :=
  VSym.of_range' (f := fun i => d.orb i 21) 0 96 (by decide +kernel)
theorem orb_21_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 21 = true :=
  VSym.of_range' (f := fun i => d.orb i 21) 96 192 (by decide +kernel)
theorem orb_21_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 21 = true :=
  VSym.of_range' (f := fun i => d.orb i 21) 192 288 (by decide +kernel)
theorem orb_21_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 21 = true :=
  VSym.of_range' (f := fun i => d.orb i 21) 288 384 (by decide +kernel)
theorem orb_21_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 21 = true :=
  VSym.of_range' (f := fun i => d.orb i 21) 384 480 (by decide +kernel)
theorem orb_21_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 21 = true :=
  VSym.of_range' (f := fun i => d.orb i 21) 480 576 (by decide +kernel)
theorem orb_21_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 21 = true :=
  VSym.of_range' (f := fun i => d.orb i 21) 576 672 (by decide +kernel)
theorem orb_21_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 21 = true :=
  VSym.of_range' (f := fun i => d.orb i 21) 672 687 (by decide +kernel)
theorem orb_22_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 22 = true :=
  VSym.of_range' (f := fun i => d.orb i 22) 0 96 (by decide +kernel)
theorem orb_22_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 22 = true :=
  VSym.of_range' (f := fun i => d.orb i 22) 96 192 (by decide +kernel)
theorem orb_22_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 22 = true :=
  VSym.of_range' (f := fun i => d.orb i 22) 192 288 (by decide +kernel)
theorem orb_22_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 22 = true :=
  VSym.of_range' (f := fun i => d.orb i 22) 288 384 (by decide +kernel)
theorem orb_22_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 22 = true :=
  VSym.of_range' (f := fun i => d.orb i 22) 384 480 (by decide +kernel)
theorem orb_22_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 22 = true :=
  VSym.of_range' (f := fun i => d.orb i 22) 480 576 (by decide +kernel)
theorem orb_22_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 22 = true :=
  VSym.of_range' (f := fun i => d.orb i 22) 576 672 (by decide +kernel)
theorem orb_22_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 22 = true :=
  VSym.of_range' (f := fun i => d.orb i 22) 672 687 (by decide +kernel)
theorem orb_23_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 23 = true :=
  VSym.of_range' (f := fun i => d.orb i 23) 0 96 (by decide +kernel)
theorem orb_23_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 23 = true :=
  VSym.of_range' (f := fun i => d.orb i 23) 96 192 (by decide +kernel)
theorem orb_23_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 23 = true :=
  VSym.of_range' (f := fun i => d.orb i 23) 192 288 (by decide +kernel)
theorem orb_23_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 23 = true :=
  VSym.of_range' (f := fun i => d.orb i 23) 288 384 (by decide +kernel)
theorem orb_23_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 23 = true :=
  VSym.of_range' (f := fun i => d.orb i 23) 384 480 (by decide +kernel)
theorem orb_23_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 23 = true :=
  VSym.of_range' (f := fun i => d.orb i 23) 480 576 (by decide +kernel)
theorem orb_23_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 23 = true :=
  VSym.of_range' (f := fun i => d.orb i 23) 576 672 (by decide +kernel)
theorem orb_23_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 23 = true :=
  VSym.of_range' (f := fun i => d.orb i 23) 672 687 (by decide +kernel)
theorem orb_24_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 24 = true :=
  VSym.of_range' (f := fun i => d.orb i 24) 0 96 (by decide +kernel)
theorem orb_24_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 24 = true :=
  VSym.of_range' (f := fun i => d.orb i 24) 96 192 (by decide +kernel)
theorem orb_24_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 24 = true :=
  VSym.of_range' (f := fun i => d.orb i 24) 192 288 (by decide +kernel)
theorem orb_24_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 24 = true :=
  VSym.of_range' (f := fun i => d.orb i 24) 288 384 (by decide +kernel)
theorem orb_24_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 24 = true :=
  VSym.of_range' (f := fun i => d.orb i 24) 384 480 (by decide +kernel)
theorem orb_24_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 24 = true :=
  VSym.of_range' (f := fun i => d.orb i 24) 480 576 (by decide +kernel)
theorem orb_24_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 24 = true :=
  VSym.of_range' (f := fun i => d.orb i 24) 576 672 (by decide +kernel)
theorem orb_24_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 24 = true :=
  VSym.of_range' (f := fun i => d.orb i 24) 672 687 (by decide +kernel)
theorem orb_25_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 25 = true :=
  VSym.of_range' (f := fun i => d.orb i 25) 0 96 (by decide +kernel)
theorem orb_25_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 25 = true :=
  VSym.of_range' (f := fun i => d.orb i 25) 96 192 (by decide +kernel)
theorem orb_25_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 25 = true :=
  VSym.of_range' (f := fun i => d.orb i 25) 192 288 (by decide +kernel)
theorem orb_25_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 25 = true :=
  VSym.of_range' (f := fun i => d.orb i 25) 288 384 (by decide +kernel)
theorem orb_25_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 25 = true :=
  VSym.of_range' (f := fun i => d.orb i 25) 384 480 (by decide +kernel)
theorem orb_25_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 25 = true :=
  VSym.of_range' (f := fun i => d.orb i 25) 480 576 (by decide +kernel)
theorem orb_25_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 25 = true :=
  VSym.of_range' (f := fun i => d.orb i 25) 576 672 (by decide +kernel)
theorem orb_25_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 25 = true :=
  VSym.of_range' (f := fun i => d.orb i 25) 672 687 (by decide +kernel)
theorem orb_26_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 26 = true :=
  VSym.of_range' (f := fun i => d.orb i 26) 0 96 (by decide +kernel)
theorem orb_26_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 26 = true :=
  VSym.of_range' (f := fun i => d.orb i 26) 96 192 (by decide +kernel)
theorem orb_26_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 26 = true :=
  VSym.of_range' (f := fun i => d.orb i 26) 192 288 (by decide +kernel)
theorem orb_26_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 26 = true :=
  VSym.of_range' (f := fun i => d.orb i 26) 288 384 (by decide +kernel)
theorem orb_26_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 26 = true :=
  VSym.of_range' (f := fun i => d.orb i 26) 384 480 (by decide +kernel)
theorem orb_26_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 26 = true :=
  VSym.of_range' (f := fun i => d.orb i 26) 480 576 (by decide +kernel)
theorem orb_26_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 26 = true :=
  VSym.of_range' (f := fun i => d.orb i 26) 576 672 (by decide +kernel)
theorem orb_26_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 26 = true :=
  VSym.of_range' (f := fun i => d.orb i 26) 672 687 (by decide +kernel)
end VSym7
