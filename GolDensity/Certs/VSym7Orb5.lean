import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 45..53. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_45_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 45 = true :=
  VSym.of_range' (f := fun i => d.orb i 45) 0 96 (by decide +kernel)
theorem orb_45_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 45 = true :=
  VSym.of_range' (f := fun i => d.orb i 45) 96 192 (by decide +kernel)
theorem orb_45_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 45 = true :=
  VSym.of_range' (f := fun i => d.orb i 45) 192 288 (by decide +kernel)
theorem orb_45_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 45 = true :=
  VSym.of_range' (f := fun i => d.orb i 45) 288 384 (by decide +kernel)
theorem orb_45_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 45 = true :=
  VSym.of_range' (f := fun i => d.orb i 45) 384 480 (by decide +kernel)
theorem orb_45_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 45 = true :=
  VSym.of_range' (f := fun i => d.orb i 45) 480 576 (by decide +kernel)
theorem orb_45_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 45 = true :=
  VSym.of_range' (f := fun i => d.orb i 45) 576 672 (by decide +kernel)
theorem orb_45_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 45 = true :=
  VSym.of_range' (f := fun i => d.orb i 45) 672 687 (by decide +kernel)
theorem orb_46_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 46 = true :=
  VSym.of_range' (f := fun i => d.orb i 46) 0 96 (by decide +kernel)
theorem orb_46_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 46 = true :=
  VSym.of_range' (f := fun i => d.orb i 46) 96 192 (by decide +kernel)
theorem orb_46_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 46 = true :=
  VSym.of_range' (f := fun i => d.orb i 46) 192 288 (by decide +kernel)
theorem orb_46_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 46 = true :=
  VSym.of_range' (f := fun i => d.orb i 46) 288 384 (by decide +kernel)
theorem orb_46_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 46 = true :=
  VSym.of_range' (f := fun i => d.orb i 46) 384 480 (by decide +kernel)
theorem orb_46_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 46 = true :=
  VSym.of_range' (f := fun i => d.orb i 46) 480 576 (by decide +kernel)
theorem orb_46_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 46 = true :=
  VSym.of_range' (f := fun i => d.orb i 46) 576 672 (by decide +kernel)
theorem orb_46_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 46 = true :=
  VSym.of_range' (f := fun i => d.orb i 46) 672 687 (by decide +kernel)
theorem orb_47_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 47 = true :=
  VSym.of_range' (f := fun i => d.orb i 47) 0 96 (by decide +kernel)
theorem orb_47_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 47 = true :=
  VSym.of_range' (f := fun i => d.orb i 47) 96 192 (by decide +kernel)
theorem orb_47_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 47 = true :=
  VSym.of_range' (f := fun i => d.orb i 47) 192 288 (by decide +kernel)
theorem orb_47_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 47 = true :=
  VSym.of_range' (f := fun i => d.orb i 47) 288 384 (by decide +kernel)
theorem orb_47_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 47 = true :=
  VSym.of_range' (f := fun i => d.orb i 47) 384 480 (by decide +kernel)
theorem orb_47_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 47 = true :=
  VSym.of_range' (f := fun i => d.orb i 47) 480 576 (by decide +kernel)
theorem orb_47_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 47 = true :=
  VSym.of_range' (f := fun i => d.orb i 47) 576 672 (by decide +kernel)
theorem orb_47_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 47 = true :=
  VSym.of_range' (f := fun i => d.orb i 47) 672 687 (by decide +kernel)
theorem orb_48_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 48 = true :=
  VSym.of_range' (f := fun i => d.orb i 48) 0 96 (by decide +kernel)
theorem orb_48_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 48 = true :=
  VSym.of_range' (f := fun i => d.orb i 48) 96 192 (by decide +kernel)
theorem orb_48_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 48 = true :=
  VSym.of_range' (f := fun i => d.orb i 48) 192 288 (by decide +kernel)
theorem orb_48_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 48 = true :=
  VSym.of_range' (f := fun i => d.orb i 48) 288 384 (by decide +kernel)
theorem orb_48_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 48 = true :=
  VSym.of_range' (f := fun i => d.orb i 48) 384 480 (by decide +kernel)
theorem orb_48_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 48 = true :=
  VSym.of_range' (f := fun i => d.orb i 48) 480 576 (by decide +kernel)
theorem orb_48_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 48 = true :=
  VSym.of_range' (f := fun i => d.orb i 48) 576 672 (by decide +kernel)
theorem orb_48_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 48 = true :=
  VSym.of_range' (f := fun i => d.orb i 48) 672 687 (by decide +kernel)
theorem orb_49_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 49 = true :=
  VSym.of_range' (f := fun i => d.orb i 49) 0 96 (by decide +kernel)
theorem orb_49_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 49 = true :=
  VSym.of_range' (f := fun i => d.orb i 49) 96 192 (by decide +kernel)
theorem orb_49_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 49 = true :=
  VSym.of_range' (f := fun i => d.orb i 49) 192 288 (by decide +kernel)
theorem orb_49_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 49 = true :=
  VSym.of_range' (f := fun i => d.orb i 49) 288 384 (by decide +kernel)
theorem orb_49_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 49 = true :=
  VSym.of_range' (f := fun i => d.orb i 49) 384 480 (by decide +kernel)
theorem orb_49_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 49 = true :=
  VSym.of_range' (f := fun i => d.orb i 49) 480 576 (by decide +kernel)
theorem orb_49_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 49 = true :=
  VSym.of_range' (f := fun i => d.orb i 49) 576 672 (by decide +kernel)
theorem orb_49_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 49 = true :=
  VSym.of_range' (f := fun i => d.orb i 49) 672 687 (by decide +kernel)
theorem orb_50_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 50 = true :=
  VSym.of_range' (f := fun i => d.orb i 50) 0 96 (by decide +kernel)
theorem orb_50_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 50 = true :=
  VSym.of_range' (f := fun i => d.orb i 50) 96 192 (by decide +kernel)
theorem orb_50_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 50 = true :=
  VSym.of_range' (f := fun i => d.orb i 50) 192 288 (by decide +kernel)
theorem orb_50_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 50 = true :=
  VSym.of_range' (f := fun i => d.orb i 50) 288 384 (by decide +kernel)
theorem orb_50_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 50 = true :=
  VSym.of_range' (f := fun i => d.orb i 50) 384 480 (by decide +kernel)
theorem orb_50_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 50 = true :=
  VSym.of_range' (f := fun i => d.orb i 50) 480 576 (by decide +kernel)
theorem orb_50_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 50 = true :=
  VSym.of_range' (f := fun i => d.orb i 50) 576 672 (by decide +kernel)
theorem orb_50_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 50 = true :=
  VSym.of_range' (f := fun i => d.orb i 50) 672 687 (by decide +kernel)
theorem orb_51_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 51 = true :=
  VSym.of_range' (f := fun i => d.orb i 51) 0 96 (by decide +kernel)
theorem orb_51_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 51 = true :=
  VSym.of_range' (f := fun i => d.orb i 51) 96 192 (by decide +kernel)
theorem orb_51_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 51 = true :=
  VSym.of_range' (f := fun i => d.orb i 51) 192 288 (by decide +kernel)
theorem orb_51_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 51 = true :=
  VSym.of_range' (f := fun i => d.orb i 51) 288 384 (by decide +kernel)
theorem orb_51_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 51 = true :=
  VSym.of_range' (f := fun i => d.orb i 51) 384 480 (by decide +kernel)
theorem orb_51_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 51 = true :=
  VSym.of_range' (f := fun i => d.orb i 51) 480 576 (by decide +kernel)
theorem orb_51_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 51 = true :=
  VSym.of_range' (f := fun i => d.orb i 51) 576 672 (by decide +kernel)
theorem orb_51_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 51 = true :=
  VSym.of_range' (f := fun i => d.orb i 51) 672 687 (by decide +kernel)
theorem orb_52_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 52 = true :=
  VSym.of_range' (f := fun i => d.orb i 52) 0 96 (by decide +kernel)
theorem orb_52_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 52 = true :=
  VSym.of_range' (f := fun i => d.orb i 52) 96 192 (by decide +kernel)
theorem orb_52_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 52 = true :=
  VSym.of_range' (f := fun i => d.orb i 52) 192 288 (by decide +kernel)
theorem orb_52_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 52 = true :=
  VSym.of_range' (f := fun i => d.orb i 52) 288 384 (by decide +kernel)
theorem orb_52_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 52 = true :=
  VSym.of_range' (f := fun i => d.orb i 52) 384 480 (by decide +kernel)
theorem orb_52_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 52 = true :=
  VSym.of_range' (f := fun i => d.orb i 52) 480 576 (by decide +kernel)
theorem orb_52_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 52 = true :=
  VSym.of_range' (f := fun i => d.orb i 52) 576 672 (by decide +kernel)
theorem orb_52_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 52 = true :=
  VSym.of_range' (f := fun i => d.orb i 52) 672 687 (by decide +kernel)
theorem orb_53_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 53 = true :=
  VSym.of_range' (f := fun i => d.orb i 53) 0 96 (by decide +kernel)
theorem orb_53_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 53 = true :=
  VSym.of_range' (f := fun i => d.orb i 53) 96 192 (by decide +kernel)
theorem orb_53_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 53 = true :=
  VSym.of_range' (f := fun i => d.orb i 53) 192 288 (by decide +kernel)
theorem orb_53_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 53 = true :=
  VSym.of_range' (f := fun i => d.orb i 53) 288 384 (by decide +kernel)
theorem orb_53_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 53 = true :=
  VSym.of_range' (f := fun i => d.orb i 53) 384 480 (by decide +kernel)
theorem orb_53_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 53 = true :=
  VSym.of_range' (f := fun i => d.orb i 53) 480 576 (by decide +kernel)
theorem orb_53_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 53 = true :=
  VSym.of_range' (f := fun i => d.orb i 53) 576 672 (by decide +kernel)
theorem orb_53_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 53 = true :=
  VSym.of_range' (f := fun i => d.orb i 53) 672 687 (by decide +kernel)
end VSym7
