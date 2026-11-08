import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 63..71. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_63_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 63 = true :=
  VSym.of_range' (f := fun i => d.orb i 63) 0 96 (by decide +kernel)
theorem orb_63_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 63 = true :=
  VSym.of_range' (f := fun i => d.orb i 63) 96 192 (by decide +kernel)
theorem orb_63_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 63 = true :=
  VSym.of_range' (f := fun i => d.orb i 63) 192 288 (by decide +kernel)
theorem orb_63_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 63 = true :=
  VSym.of_range' (f := fun i => d.orb i 63) 288 384 (by decide +kernel)
theorem orb_63_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 63 = true :=
  VSym.of_range' (f := fun i => d.orb i 63) 384 480 (by decide +kernel)
theorem orb_63_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 63 = true :=
  VSym.of_range' (f := fun i => d.orb i 63) 480 576 (by decide +kernel)
theorem orb_63_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 63 = true :=
  VSym.of_range' (f := fun i => d.orb i 63) 576 672 (by decide +kernel)
theorem orb_63_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 63 = true :=
  VSym.of_range' (f := fun i => d.orb i 63) 672 687 (by decide +kernel)
theorem orb_64_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 64 = true :=
  VSym.of_range' (f := fun i => d.orb i 64) 0 96 (by decide +kernel)
theorem orb_64_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 64 = true :=
  VSym.of_range' (f := fun i => d.orb i 64) 96 192 (by decide +kernel)
theorem orb_64_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 64 = true :=
  VSym.of_range' (f := fun i => d.orb i 64) 192 288 (by decide +kernel)
theorem orb_64_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 64 = true :=
  VSym.of_range' (f := fun i => d.orb i 64) 288 384 (by decide +kernel)
theorem orb_64_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 64 = true :=
  VSym.of_range' (f := fun i => d.orb i 64) 384 480 (by decide +kernel)
theorem orb_64_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 64 = true :=
  VSym.of_range' (f := fun i => d.orb i 64) 480 576 (by decide +kernel)
theorem orb_64_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 64 = true :=
  VSym.of_range' (f := fun i => d.orb i 64) 576 672 (by decide +kernel)
theorem orb_64_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 64 = true :=
  VSym.of_range' (f := fun i => d.orb i 64) 672 687 (by decide +kernel)
theorem orb_65_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 65 = true :=
  VSym.of_range' (f := fun i => d.orb i 65) 0 96 (by decide +kernel)
theorem orb_65_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 65 = true :=
  VSym.of_range' (f := fun i => d.orb i 65) 96 192 (by decide +kernel)
theorem orb_65_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 65 = true :=
  VSym.of_range' (f := fun i => d.orb i 65) 192 288 (by decide +kernel)
theorem orb_65_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 65 = true :=
  VSym.of_range' (f := fun i => d.orb i 65) 288 384 (by decide +kernel)
theorem orb_65_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 65 = true :=
  VSym.of_range' (f := fun i => d.orb i 65) 384 480 (by decide +kernel)
theorem orb_65_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 65 = true :=
  VSym.of_range' (f := fun i => d.orb i 65) 480 576 (by decide +kernel)
theorem orb_65_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 65 = true :=
  VSym.of_range' (f := fun i => d.orb i 65) 576 672 (by decide +kernel)
theorem orb_65_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 65 = true :=
  VSym.of_range' (f := fun i => d.orb i 65) 672 687 (by decide +kernel)
theorem orb_66_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 66 = true :=
  VSym.of_range' (f := fun i => d.orb i 66) 0 96 (by decide +kernel)
theorem orb_66_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 66 = true :=
  VSym.of_range' (f := fun i => d.orb i 66) 96 192 (by decide +kernel)
theorem orb_66_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 66 = true :=
  VSym.of_range' (f := fun i => d.orb i 66) 192 288 (by decide +kernel)
theorem orb_66_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 66 = true :=
  VSym.of_range' (f := fun i => d.orb i 66) 288 384 (by decide +kernel)
theorem orb_66_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 66 = true :=
  VSym.of_range' (f := fun i => d.orb i 66) 384 480 (by decide +kernel)
theorem orb_66_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 66 = true :=
  VSym.of_range' (f := fun i => d.orb i 66) 480 576 (by decide +kernel)
theorem orb_66_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 66 = true :=
  VSym.of_range' (f := fun i => d.orb i 66) 576 672 (by decide +kernel)
theorem orb_66_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 66 = true :=
  VSym.of_range' (f := fun i => d.orb i 66) 672 687 (by decide +kernel)
theorem orb_67_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 67 = true :=
  VSym.of_range' (f := fun i => d.orb i 67) 0 96 (by decide +kernel)
theorem orb_67_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 67 = true :=
  VSym.of_range' (f := fun i => d.orb i 67) 96 192 (by decide +kernel)
theorem orb_67_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 67 = true :=
  VSym.of_range' (f := fun i => d.orb i 67) 192 288 (by decide +kernel)
theorem orb_67_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 67 = true :=
  VSym.of_range' (f := fun i => d.orb i 67) 288 384 (by decide +kernel)
theorem orb_67_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 67 = true :=
  VSym.of_range' (f := fun i => d.orb i 67) 384 480 (by decide +kernel)
theorem orb_67_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 67 = true :=
  VSym.of_range' (f := fun i => d.orb i 67) 480 576 (by decide +kernel)
theorem orb_67_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 67 = true :=
  VSym.of_range' (f := fun i => d.orb i 67) 576 672 (by decide +kernel)
theorem orb_67_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 67 = true :=
  VSym.of_range' (f := fun i => d.orb i 67) 672 687 (by decide +kernel)
theorem orb_68_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 68 = true :=
  VSym.of_range' (f := fun i => d.orb i 68) 0 96 (by decide +kernel)
theorem orb_68_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 68 = true :=
  VSym.of_range' (f := fun i => d.orb i 68) 96 192 (by decide +kernel)
theorem orb_68_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 68 = true :=
  VSym.of_range' (f := fun i => d.orb i 68) 192 288 (by decide +kernel)
theorem orb_68_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 68 = true :=
  VSym.of_range' (f := fun i => d.orb i 68) 288 384 (by decide +kernel)
theorem orb_68_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 68 = true :=
  VSym.of_range' (f := fun i => d.orb i 68) 384 480 (by decide +kernel)
theorem orb_68_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 68 = true :=
  VSym.of_range' (f := fun i => d.orb i 68) 480 576 (by decide +kernel)
theorem orb_68_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 68 = true :=
  VSym.of_range' (f := fun i => d.orb i 68) 576 672 (by decide +kernel)
theorem orb_68_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 68 = true :=
  VSym.of_range' (f := fun i => d.orb i 68) 672 687 (by decide +kernel)
theorem orb_69_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 69 = true :=
  VSym.of_range' (f := fun i => d.orb i 69) 0 96 (by decide +kernel)
theorem orb_69_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 69 = true :=
  VSym.of_range' (f := fun i => d.orb i 69) 96 192 (by decide +kernel)
theorem orb_69_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 69 = true :=
  VSym.of_range' (f := fun i => d.orb i 69) 192 288 (by decide +kernel)
theorem orb_69_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 69 = true :=
  VSym.of_range' (f := fun i => d.orb i 69) 288 384 (by decide +kernel)
theorem orb_69_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 69 = true :=
  VSym.of_range' (f := fun i => d.orb i 69) 384 480 (by decide +kernel)
theorem orb_69_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 69 = true :=
  VSym.of_range' (f := fun i => d.orb i 69) 480 576 (by decide +kernel)
theorem orb_69_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 69 = true :=
  VSym.of_range' (f := fun i => d.orb i 69) 576 672 (by decide +kernel)
theorem orb_69_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 69 = true :=
  VSym.of_range' (f := fun i => d.orb i 69) 672 687 (by decide +kernel)
theorem orb_70_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 70 = true :=
  VSym.of_range' (f := fun i => d.orb i 70) 0 96 (by decide +kernel)
theorem orb_70_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 70 = true :=
  VSym.of_range' (f := fun i => d.orb i 70) 96 192 (by decide +kernel)
theorem orb_70_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 70 = true :=
  VSym.of_range' (f := fun i => d.orb i 70) 192 288 (by decide +kernel)
theorem orb_70_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 70 = true :=
  VSym.of_range' (f := fun i => d.orb i 70) 288 384 (by decide +kernel)
theorem orb_70_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 70 = true :=
  VSym.of_range' (f := fun i => d.orb i 70) 384 480 (by decide +kernel)
theorem orb_70_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 70 = true :=
  VSym.of_range' (f := fun i => d.orb i 70) 480 576 (by decide +kernel)
theorem orb_70_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 70 = true :=
  VSym.of_range' (f := fun i => d.orb i 70) 576 672 (by decide +kernel)
theorem orb_70_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 70 = true :=
  VSym.of_range' (f := fun i => d.orb i 70) 672 687 (by decide +kernel)
theorem orb_71_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 71 = true :=
  VSym.of_range' (f := fun i => d.orb i 71) 0 96 (by decide +kernel)
theorem orb_71_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 71 = true :=
  VSym.of_range' (f := fun i => d.orb i 71) 96 192 (by decide +kernel)
theorem orb_71_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 71 = true :=
  VSym.of_range' (f := fun i => d.orb i 71) 192 288 (by decide +kernel)
theorem orb_71_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 71 = true :=
  VSym.of_range' (f := fun i => d.orb i 71) 288 384 (by decide +kernel)
theorem orb_71_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 71 = true :=
  VSym.of_range' (f := fun i => d.orb i 71) 384 480 (by decide +kernel)
theorem orb_71_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 71 = true :=
  VSym.of_range' (f := fun i => d.orb i 71) 480 576 (by decide +kernel)
theorem orb_71_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 71 = true :=
  VSym.of_range' (f := fun i => d.orb i 71) 576 672 (by decide +kernel)
theorem orb_71_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 71 = true :=
  VSym.of_range' (f := fun i => d.orb i 71) 672 687 (by decide +kernel)
end VSym7
