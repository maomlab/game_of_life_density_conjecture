import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 81..89. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_81_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 81 = true :=
  VSym.of_range' (f := fun i => d.orb i 81) 0 96 (by decide +kernel)
theorem orb_81_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 81 = true :=
  VSym.of_range' (f := fun i => d.orb i 81) 96 192 (by decide +kernel)
theorem orb_81_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 81 = true :=
  VSym.of_range' (f := fun i => d.orb i 81) 192 288 (by decide +kernel)
theorem orb_81_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 81 = true :=
  VSym.of_range' (f := fun i => d.orb i 81) 288 384 (by decide +kernel)
theorem orb_81_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 81 = true :=
  VSym.of_range' (f := fun i => d.orb i 81) 384 480 (by decide +kernel)
theorem orb_81_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 81 = true :=
  VSym.of_range' (f := fun i => d.orb i 81) 480 576 (by decide +kernel)
theorem orb_81_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 81 = true :=
  VSym.of_range' (f := fun i => d.orb i 81) 576 672 (by decide +kernel)
theorem orb_81_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 81 = true :=
  VSym.of_range' (f := fun i => d.orb i 81) 672 687 (by decide +kernel)
theorem orb_82_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 82 = true :=
  VSym.of_range' (f := fun i => d.orb i 82) 0 96 (by decide +kernel)
theorem orb_82_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 82 = true :=
  VSym.of_range' (f := fun i => d.orb i 82) 96 192 (by decide +kernel)
theorem orb_82_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 82 = true :=
  VSym.of_range' (f := fun i => d.orb i 82) 192 288 (by decide +kernel)
theorem orb_82_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 82 = true :=
  VSym.of_range' (f := fun i => d.orb i 82) 288 384 (by decide +kernel)
theorem orb_82_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 82 = true :=
  VSym.of_range' (f := fun i => d.orb i 82) 384 480 (by decide +kernel)
theorem orb_82_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 82 = true :=
  VSym.of_range' (f := fun i => d.orb i 82) 480 576 (by decide +kernel)
theorem orb_82_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 82 = true :=
  VSym.of_range' (f := fun i => d.orb i 82) 576 672 (by decide +kernel)
theorem orb_82_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 82 = true :=
  VSym.of_range' (f := fun i => d.orb i 82) 672 687 (by decide +kernel)
theorem orb_83_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 83 = true :=
  VSym.of_range' (f := fun i => d.orb i 83) 0 96 (by decide +kernel)
theorem orb_83_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 83 = true :=
  VSym.of_range' (f := fun i => d.orb i 83) 96 192 (by decide +kernel)
theorem orb_83_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 83 = true :=
  VSym.of_range' (f := fun i => d.orb i 83) 192 288 (by decide +kernel)
theorem orb_83_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 83 = true :=
  VSym.of_range' (f := fun i => d.orb i 83) 288 384 (by decide +kernel)
theorem orb_83_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 83 = true :=
  VSym.of_range' (f := fun i => d.orb i 83) 384 480 (by decide +kernel)
theorem orb_83_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 83 = true :=
  VSym.of_range' (f := fun i => d.orb i 83) 480 576 (by decide +kernel)
theorem orb_83_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 83 = true :=
  VSym.of_range' (f := fun i => d.orb i 83) 576 672 (by decide +kernel)
theorem orb_83_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 83 = true :=
  VSym.of_range' (f := fun i => d.orb i 83) 672 687 (by decide +kernel)
theorem orb_84_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 84 = true :=
  VSym.of_range' (f := fun i => d.orb i 84) 0 96 (by decide +kernel)
theorem orb_84_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 84 = true :=
  VSym.of_range' (f := fun i => d.orb i 84) 96 192 (by decide +kernel)
theorem orb_84_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 84 = true :=
  VSym.of_range' (f := fun i => d.orb i 84) 192 288 (by decide +kernel)
theorem orb_84_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 84 = true :=
  VSym.of_range' (f := fun i => d.orb i 84) 288 384 (by decide +kernel)
theorem orb_84_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 84 = true :=
  VSym.of_range' (f := fun i => d.orb i 84) 384 480 (by decide +kernel)
theorem orb_84_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 84 = true :=
  VSym.of_range' (f := fun i => d.orb i 84) 480 576 (by decide +kernel)
theorem orb_84_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 84 = true :=
  VSym.of_range' (f := fun i => d.orb i 84) 576 672 (by decide +kernel)
theorem orb_84_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 84 = true :=
  VSym.of_range' (f := fun i => d.orb i 84) 672 687 (by decide +kernel)
theorem orb_85_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 85 = true :=
  VSym.of_range' (f := fun i => d.orb i 85) 0 96 (by decide +kernel)
theorem orb_85_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 85 = true :=
  VSym.of_range' (f := fun i => d.orb i 85) 96 192 (by decide +kernel)
theorem orb_85_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 85 = true :=
  VSym.of_range' (f := fun i => d.orb i 85) 192 288 (by decide +kernel)
theorem orb_85_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 85 = true :=
  VSym.of_range' (f := fun i => d.orb i 85) 288 384 (by decide +kernel)
theorem orb_85_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 85 = true :=
  VSym.of_range' (f := fun i => d.orb i 85) 384 480 (by decide +kernel)
theorem orb_85_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 85 = true :=
  VSym.of_range' (f := fun i => d.orb i 85) 480 576 (by decide +kernel)
theorem orb_85_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 85 = true :=
  VSym.of_range' (f := fun i => d.orb i 85) 576 672 (by decide +kernel)
theorem orb_85_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 85 = true :=
  VSym.of_range' (f := fun i => d.orb i 85) 672 687 (by decide +kernel)
theorem orb_86_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 86 = true :=
  VSym.of_range' (f := fun i => d.orb i 86) 0 96 (by decide +kernel)
theorem orb_86_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 86 = true :=
  VSym.of_range' (f := fun i => d.orb i 86) 96 192 (by decide +kernel)
theorem orb_86_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 86 = true :=
  VSym.of_range' (f := fun i => d.orb i 86) 192 288 (by decide +kernel)
theorem orb_86_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 86 = true :=
  VSym.of_range' (f := fun i => d.orb i 86) 288 384 (by decide +kernel)
theorem orb_86_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 86 = true :=
  VSym.of_range' (f := fun i => d.orb i 86) 384 480 (by decide +kernel)
theorem orb_86_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 86 = true :=
  VSym.of_range' (f := fun i => d.orb i 86) 480 576 (by decide +kernel)
theorem orb_86_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 86 = true :=
  VSym.of_range' (f := fun i => d.orb i 86) 576 672 (by decide +kernel)
theorem orb_86_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 86 = true :=
  VSym.of_range' (f := fun i => d.orb i 86) 672 687 (by decide +kernel)
theorem orb_87_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 87 = true :=
  VSym.of_range' (f := fun i => d.orb i 87) 0 96 (by decide +kernel)
theorem orb_87_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 87 = true :=
  VSym.of_range' (f := fun i => d.orb i 87) 96 192 (by decide +kernel)
theorem orb_87_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 87 = true :=
  VSym.of_range' (f := fun i => d.orb i 87) 192 288 (by decide +kernel)
theorem orb_87_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 87 = true :=
  VSym.of_range' (f := fun i => d.orb i 87) 288 384 (by decide +kernel)
theorem orb_87_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 87 = true :=
  VSym.of_range' (f := fun i => d.orb i 87) 384 480 (by decide +kernel)
theorem orb_87_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 87 = true :=
  VSym.of_range' (f := fun i => d.orb i 87) 480 576 (by decide +kernel)
theorem orb_87_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 87 = true :=
  VSym.of_range' (f := fun i => d.orb i 87) 576 672 (by decide +kernel)
theorem orb_87_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 87 = true :=
  VSym.of_range' (f := fun i => d.orb i 87) 672 687 (by decide +kernel)
theorem orb_88_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 88 = true :=
  VSym.of_range' (f := fun i => d.orb i 88) 0 96 (by decide +kernel)
theorem orb_88_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 88 = true :=
  VSym.of_range' (f := fun i => d.orb i 88) 96 192 (by decide +kernel)
theorem orb_88_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 88 = true :=
  VSym.of_range' (f := fun i => d.orb i 88) 192 288 (by decide +kernel)
theorem orb_88_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 88 = true :=
  VSym.of_range' (f := fun i => d.orb i 88) 288 384 (by decide +kernel)
theorem orb_88_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 88 = true :=
  VSym.of_range' (f := fun i => d.orb i 88) 384 480 (by decide +kernel)
theorem orb_88_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 88 = true :=
  VSym.of_range' (f := fun i => d.orb i 88) 480 576 (by decide +kernel)
theorem orb_88_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 88 = true :=
  VSym.of_range' (f := fun i => d.orb i 88) 576 672 (by decide +kernel)
theorem orb_88_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 88 = true :=
  VSym.of_range' (f := fun i => d.orb i 88) 672 687 (by decide +kernel)
theorem orb_89_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 89 = true :=
  VSym.of_range' (f := fun i => d.orb i 89) 0 96 (by decide +kernel)
theorem orb_89_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 89 = true :=
  VSym.of_range' (f := fun i => d.orb i 89) 96 192 (by decide +kernel)
theorem orb_89_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 89 = true :=
  VSym.of_range' (f := fun i => d.orb i 89) 192 288 (by decide +kernel)
theorem orb_89_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 89 = true :=
  VSym.of_range' (f := fun i => d.orb i 89) 288 384 (by decide +kernel)
theorem orb_89_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 89 = true :=
  VSym.of_range' (f := fun i => d.orb i 89) 384 480 (by decide +kernel)
theorem orb_89_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 89 = true :=
  VSym.of_range' (f := fun i => d.orb i 89) 480 576 (by decide +kernel)
theorem orb_89_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 89 = true :=
  VSym.of_range' (f := fun i => d.orb i 89) 576 672 (by decide +kernel)
theorem orb_89_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 89 = true :=
  VSym.of_range' (f := fun i => d.orb i 89) 672 687 (by decide +kernel)
end VSym7
