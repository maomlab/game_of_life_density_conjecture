import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 36..44. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_36_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 36 = true :=
  VSym.of_range' (f := fun i => d.orb i 36) 0 96 (by decide +kernel)
theorem orb_36_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 36 = true :=
  VSym.of_range' (f := fun i => d.orb i 36) 96 192 (by decide +kernel)
theorem orb_36_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 36 = true :=
  VSym.of_range' (f := fun i => d.orb i 36) 192 288 (by decide +kernel)
theorem orb_36_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 36 = true :=
  VSym.of_range' (f := fun i => d.orb i 36) 288 384 (by decide +kernel)
theorem orb_36_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 36 = true :=
  VSym.of_range' (f := fun i => d.orb i 36) 384 480 (by decide +kernel)
theorem orb_36_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 36 = true :=
  VSym.of_range' (f := fun i => d.orb i 36) 480 576 (by decide +kernel)
theorem orb_36_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 36 = true :=
  VSym.of_range' (f := fun i => d.orb i 36) 576 672 (by decide +kernel)
theorem orb_36_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 36 = true :=
  VSym.of_range' (f := fun i => d.orb i 36) 672 687 (by decide +kernel)
theorem orb_37_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 37 = true :=
  VSym.of_range' (f := fun i => d.orb i 37) 0 96 (by decide +kernel)
theorem orb_37_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 37 = true :=
  VSym.of_range' (f := fun i => d.orb i 37) 96 192 (by decide +kernel)
theorem orb_37_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 37 = true :=
  VSym.of_range' (f := fun i => d.orb i 37) 192 288 (by decide +kernel)
theorem orb_37_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 37 = true :=
  VSym.of_range' (f := fun i => d.orb i 37) 288 384 (by decide +kernel)
theorem orb_37_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 37 = true :=
  VSym.of_range' (f := fun i => d.orb i 37) 384 480 (by decide +kernel)
theorem orb_37_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 37 = true :=
  VSym.of_range' (f := fun i => d.orb i 37) 480 576 (by decide +kernel)
theorem orb_37_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 37 = true :=
  VSym.of_range' (f := fun i => d.orb i 37) 576 672 (by decide +kernel)
theorem orb_37_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 37 = true :=
  VSym.of_range' (f := fun i => d.orb i 37) 672 687 (by decide +kernel)
theorem orb_38_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 38 = true :=
  VSym.of_range' (f := fun i => d.orb i 38) 0 96 (by decide +kernel)
theorem orb_38_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 38 = true :=
  VSym.of_range' (f := fun i => d.orb i 38) 96 192 (by decide +kernel)
theorem orb_38_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 38 = true :=
  VSym.of_range' (f := fun i => d.orb i 38) 192 288 (by decide +kernel)
theorem orb_38_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 38 = true :=
  VSym.of_range' (f := fun i => d.orb i 38) 288 384 (by decide +kernel)
theorem orb_38_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 38 = true :=
  VSym.of_range' (f := fun i => d.orb i 38) 384 480 (by decide +kernel)
theorem orb_38_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 38 = true :=
  VSym.of_range' (f := fun i => d.orb i 38) 480 576 (by decide +kernel)
theorem orb_38_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 38 = true :=
  VSym.of_range' (f := fun i => d.orb i 38) 576 672 (by decide +kernel)
theorem orb_38_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 38 = true :=
  VSym.of_range' (f := fun i => d.orb i 38) 672 687 (by decide +kernel)
theorem orb_39_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 39 = true :=
  VSym.of_range' (f := fun i => d.orb i 39) 0 96 (by decide +kernel)
theorem orb_39_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 39 = true :=
  VSym.of_range' (f := fun i => d.orb i 39) 96 192 (by decide +kernel)
theorem orb_39_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 39 = true :=
  VSym.of_range' (f := fun i => d.orb i 39) 192 288 (by decide +kernel)
theorem orb_39_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 39 = true :=
  VSym.of_range' (f := fun i => d.orb i 39) 288 384 (by decide +kernel)
theorem orb_39_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 39 = true :=
  VSym.of_range' (f := fun i => d.orb i 39) 384 480 (by decide +kernel)
theorem orb_39_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 39 = true :=
  VSym.of_range' (f := fun i => d.orb i 39) 480 576 (by decide +kernel)
theorem orb_39_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 39 = true :=
  VSym.of_range' (f := fun i => d.orb i 39) 576 672 (by decide +kernel)
theorem orb_39_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 39 = true :=
  VSym.of_range' (f := fun i => d.orb i 39) 672 687 (by decide +kernel)
theorem orb_40_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 40 = true :=
  VSym.of_range' (f := fun i => d.orb i 40) 0 96 (by decide +kernel)
theorem orb_40_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 40 = true :=
  VSym.of_range' (f := fun i => d.orb i 40) 96 192 (by decide +kernel)
theorem orb_40_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 40 = true :=
  VSym.of_range' (f := fun i => d.orb i 40) 192 288 (by decide +kernel)
theorem orb_40_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 40 = true :=
  VSym.of_range' (f := fun i => d.orb i 40) 288 384 (by decide +kernel)
theorem orb_40_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 40 = true :=
  VSym.of_range' (f := fun i => d.orb i 40) 384 480 (by decide +kernel)
theorem orb_40_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 40 = true :=
  VSym.of_range' (f := fun i => d.orb i 40) 480 576 (by decide +kernel)
theorem orb_40_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 40 = true :=
  VSym.of_range' (f := fun i => d.orb i 40) 576 672 (by decide +kernel)
theorem orb_40_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 40 = true :=
  VSym.of_range' (f := fun i => d.orb i 40) 672 687 (by decide +kernel)
theorem orb_41_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 41 = true :=
  VSym.of_range' (f := fun i => d.orb i 41) 0 96 (by decide +kernel)
theorem orb_41_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 41 = true :=
  VSym.of_range' (f := fun i => d.orb i 41) 96 192 (by decide +kernel)
theorem orb_41_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 41 = true :=
  VSym.of_range' (f := fun i => d.orb i 41) 192 288 (by decide +kernel)
theorem orb_41_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 41 = true :=
  VSym.of_range' (f := fun i => d.orb i 41) 288 384 (by decide +kernel)
theorem orb_41_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 41 = true :=
  VSym.of_range' (f := fun i => d.orb i 41) 384 480 (by decide +kernel)
theorem orb_41_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 41 = true :=
  VSym.of_range' (f := fun i => d.orb i 41) 480 576 (by decide +kernel)
theorem orb_41_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 41 = true :=
  VSym.of_range' (f := fun i => d.orb i 41) 576 672 (by decide +kernel)
theorem orb_41_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 41 = true :=
  VSym.of_range' (f := fun i => d.orb i 41) 672 687 (by decide +kernel)
theorem orb_42_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 42 = true :=
  VSym.of_range' (f := fun i => d.orb i 42) 0 96 (by decide +kernel)
theorem orb_42_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 42 = true :=
  VSym.of_range' (f := fun i => d.orb i 42) 96 192 (by decide +kernel)
theorem orb_42_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 42 = true :=
  VSym.of_range' (f := fun i => d.orb i 42) 192 288 (by decide +kernel)
theorem orb_42_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 42 = true :=
  VSym.of_range' (f := fun i => d.orb i 42) 288 384 (by decide +kernel)
theorem orb_42_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 42 = true :=
  VSym.of_range' (f := fun i => d.orb i 42) 384 480 (by decide +kernel)
theorem orb_42_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 42 = true :=
  VSym.of_range' (f := fun i => d.orb i 42) 480 576 (by decide +kernel)
theorem orb_42_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 42 = true :=
  VSym.of_range' (f := fun i => d.orb i 42) 576 672 (by decide +kernel)
theorem orb_42_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 42 = true :=
  VSym.of_range' (f := fun i => d.orb i 42) 672 687 (by decide +kernel)
theorem orb_43_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 43 = true :=
  VSym.of_range' (f := fun i => d.orb i 43) 0 96 (by decide +kernel)
theorem orb_43_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 43 = true :=
  VSym.of_range' (f := fun i => d.orb i 43) 96 192 (by decide +kernel)
theorem orb_43_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 43 = true :=
  VSym.of_range' (f := fun i => d.orb i 43) 192 288 (by decide +kernel)
theorem orb_43_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 43 = true :=
  VSym.of_range' (f := fun i => d.orb i 43) 288 384 (by decide +kernel)
theorem orb_43_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 43 = true :=
  VSym.of_range' (f := fun i => d.orb i 43) 384 480 (by decide +kernel)
theorem orb_43_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 43 = true :=
  VSym.of_range' (f := fun i => d.orb i 43) 480 576 (by decide +kernel)
theorem orb_43_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 43 = true :=
  VSym.of_range' (f := fun i => d.orb i 43) 576 672 (by decide +kernel)
theorem orb_43_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 43 = true :=
  VSym.of_range' (f := fun i => d.orb i 43) 672 687 (by decide +kernel)
theorem orb_44_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 44 = true :=
  VSym.of_range' (f := fun i => d.orb i 44) 0 96 (by decide +kernel)
theorem orb_44_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 44 = true :=
  VSym.of_range' (f := fun i => d.orb i 44) 96 192 (by decide +kernel)
theorem orb_44_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 44 = true :=
  VSym.of_range' (f := fun i => d.orb i 44) 192 288 (by decide +kernel)
theorem orb_44_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 44 = true :=
  VSym.of_range' (f := fun i => d.orb i 44) 288 384 (by decide +kernel)
theorem orb_44_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 44 = true :=
  VSym.of_range' (f := fun i => d.orb i 44) 384 480 (by decide +kernel)
theorem orb_44_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 44 = true :=
  VSym.of_range' (f := fun i => d.orb i 44) 480 576 (by decide +kernel)
theorem orb_44_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 44 = true :=
  VSym.of_range' (f := fun i => d.orb i 44) 576 672 (by decide +kernel)
theorem orb_44_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 44 = true :=
  VSym.of_range' (f := fun i => d.orb i 44) 672 687 (by decide +kernel)
end VSym7
