import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 108..116. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_108_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 108 = true :=
  VSym.of_range' (f := fun i => d.orb i 108) 0 96 (by decide +kernel)
theorem orb_108_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 108 = true :=
  VSym.of_range' (f := fun i => d.orb i 108) 96 192 (by decide +kernel)
theorem orb_108_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 108 = true :=
  VSym.of_range' (f := fun i => d.orb i 108) 192 288 (by decide +kernel)
theorem orb_108_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 108 = true :=
  VSym.of_range' (f := fun i => d.orb i 108) 288 384 (by decide +kernel)
theorem orb_108_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 108 = true :=
  VSym.of_range' (f := fun i => d.orb i 108) 384 480 (by decide +kernel)
theorem orb_108_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 108 = true :=
  VSym.of_range' (f := fun i => d.orb i 108) 480 576 (by decide +kernel)
theorem orb_108_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 108 = true :=
  VSym.of_range' (f := fun i => d.orb i 108) 576 672 (by decide +kernel)
theorem orb_108_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 108 = true :=
  VSym.of_range' (f := fun i => d.orb i 108) 672 687 (by decide +kernel)
theorem orb_109_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 109 = true :=
  VSym.of_range' (f := fun i => d.orb i 109) 0 96 (by decide +kernel)
theorem orb_109_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 109 = true :=
  VSym.of_range' (f := fun i => d.orb i 109) 96 192 (by decide +kernel)
theorem orb_109_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 109 = true :=
  VSym.of_range' (f := fun i => d.orb i 109) 192 288 (by decide +kernel)
theorem orb_109_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 109 = true :=
  VSym.of_range' (f := fun i => d.orb i 109) 288 384 (by decide +kernel)
theorem orb_109_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 109 = true :=
  VSym.of_range' (f := fun i => d.orb i 109) 384 480 (by decide +kernel)
theorem orb_109_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 109 = true :=
  VSym.of_range' (f := fun i => d.orb i 109) 480 576 (by decide +kernel)
theorem orb_109_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 109 = true :=
  VSym.of_range' (f := fun i => d.orb i 109) 576 672 (by decide +kernel)
theorem orb_109_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 109 = true :=
  VSym.of_range' (f := fun i => d.orb i 109) 672 687 (by decide +kernel)
theorem orb_110_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 110 = true :=
  VSym.of_range' (f := fun i => d.orb i 110) 0 96 (by decide +kernel)
theorem orb_110_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 110 = true :=
  VSym.of_range' (f := fun i => d.orb i 110) 96 192 (by decide +kernel)
theorem orb_110_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 110 = true :=
  VSym.of_range' (f := fun i => d.orb i 110) 192 288 (by decide +kernel)
theorem orb_110_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 110 = true :=
  VSym.of_range' (f := fun i => d.orb i 110) 288 384 (by decide +kernel)
theorem orb_110_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 110 = true :=
  VSym.of_range' (f := fun i => d.orb i 110) 384 480 (by decide +kernel)
theorem orb_110_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 110 = true :=
  VSym.of_range' (f := fun i => d.orb i 110) 480 576 (by decide +kernel)
theorem orb_110_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 110 = true :=
  VSym.of_range' (f := fun i => d.orb i 110) 576 672 (by decide +kernel)
theorem orb_110_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 110 = true :=
  VSym.of_range' (f := fun i => d.orb i 110) 672 687 (by decide +kernel)
theorem orb_111_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 111 = true :=
  VSym.of_range' (f := fun i => d.orb i 111) 0 96 (by decide +kernel)
theorem orb_111_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 111 = true :=
  VSym.of_range' (f := fun i => d.orb i 111) 96 192 (by decide +kernel)
theorem orb_111_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 111 = true :=
  VSym.of_range' (f := fun i => d.orb i 111) 192 288 (by decide +kernel)
theorem orb_111_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 111 = true :=
  VSym.of_range' (f := fun i => d.orb i 111) 288 384 (by decide +kernel)
theorem orb_111_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 111 = true :=
  VSym.of_range' (f := fun i => d.orb i 111) 384 480 (by decide +kernel)
theorem orb_111_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 111 = true :=
  VSym.of_range' (f := fun i => d.orb i 111) 480 576 (by decide +kernel)
theorem orb_111_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 111 = true :=
  VSym.of_range' (f := fun i => d.orb i 111) 576 672 (by decide +kernel)
theorem orb_111_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 111 = true :=
  VSym.of_range' (f := fun i => d.orb i 111) 672 687 (by decide +kernel)
theorem orb_112_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 112 = true :=
  VSym.of_range' (f := fun i => d.orb i 112) 0 96 (by decide +kernel)
theorem orb_112_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 112 = true :=
  VSym.of_range' (f := fun i => d.orb i 112) 96 192 (by decide +kernel)
theorem orb_112_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 112 = true :=
  VSym.of_range' (f := fun i => d.orb i 112) 192 288 (by decide +kernel)
theorem orb_112_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 112 = true :=
  VSym.of_range' (f := fun i => d.orb i 112) 288 384 (by decide +kernel)
theorem orb_112_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 112 = true :=
  VSym.of_range' (f := fun i => d.orb i 112) 384 480 (by decide +kernel)
theorem orb_112_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 112 = true :=
  VSym.of_range' (f := fun i => d.orb i 112) 480 576 (by decide +kernel)
theorem orb_112_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 112 = true :=
  VSym.of_range' (f := fun i => d.orb i 112) 576 672 (by decide +kernel)
theorem orb_112_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 112 = true :=
  VSym.of_range' (f := fun i => d.orb i 112) 672 687 (by decide +kernel)
theorem orb_113_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 113 = true :=
  VSym.of_range' (f := fun i => d.orb i 113) 0 96 (by decide +kernel)
theorem orb_113_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 113 = true :=
  VSym.of_range' (f := fun i => d.orb i 113) 96 192 (by decide +kernel)
theorem orb_113_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 113 = true :=
  VSym.of_range' (f := fun i => d.orb i 113) 192 288 (by decide +kernel)
theorem orb_113_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 113 = true :=
  VSym.of_range' (f := fun i => d.orb i 113) 288 384 (by decide +kernel)
theorem orb_113_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 113 = true :=
  VSym.of_range' (f := fun i => d.orb i 113) 384 480 (by decide +kernel)
theorem orb_113_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 113 = true :=
  VSym.of_range' (f := fun i => d.orb i 113) 480 576 (by decide +kernel)
theorem orb_113_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 113 = true :=
  VSym.of_range' (f := fun i => d.orb i 113) 576 672 (by decide +kernel)
theorem orb_113_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 113 = true :=
  VSym.of_range' (f := fun i => d.orb i 113) 672 687 (by decide +kernel)
theorem orb_114_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 114 = true :=
  VSym.of_range' (f := fun i => d.orb i 114) 0 96 (by decide +kernel)
theorem orb_114_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 114 = true :=
  VSym.of_range' (f := fun i => d.orb i 114) 96 192 (by decide +kernel)
theorem orb_114_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 114 = true :=
  VSym.of_range' (f := fun i => d.orb i 114) 192 288 (by decide +kernel)
theorem orb_114_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 114 = true :=
  VSym.of_range' (f := fun i => d.orb i 114) 288 384 (by decide +kernel)
theorem orb_114_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 114 = true :=
  VSym.of_range' (f := fun i => d.orb i 114) 384 480 (by decide +kernel)
theorem orb_114_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 114 = true :=
  VSym.of_range' (f := fun i => d.orb i 114) 480 576 (by decide +kernel)
theorem orb_114_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 114 = true :=
  VSym.of_range' (f := fun i => d.orb i 114) 576 672 (by decide +kernel)
theorem orb_114_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 114 = true :=
  VSym.of_range' (f := fun i => d.orb i 114) 672 687 (by decide +kernel)
theorem orb_115_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 115 = true :=
  VSym.of_range' (f := fun i => d.orb i 115) 0 96 (by decide +kernel)
theorem orb_115_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 115 = true :=
  VSym.of_range' (f := fun i => d.orb i 115) 96 192 (by decide +kernel)
theorem orb_115_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 115 = true :=
  VSym.of_range' (f := fun i => d.orb i 115) 192 288 (by decide +kernel)
theorem orb_115_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 115 = true :=
  VSym.of_range' (f := fun i => d.orb i 115) 288 384 (by decide +kernel)
theorem orb_115_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 115 = true :=
  VSym.of_range' (f := fun i => d.orb i 115) 384 480 (by decide +kernel)
theorem orb_115_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 115 = true :=
  VSym.of_range' (f := fun i => d.orb i 115) 480 576 (by decide +kernel)
theorem orb_115_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 115 = true :=
  VSym.of_range' (f := fun i => d.orb i 115) 576 672 (by decide +kernel)
theorem orb_115_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 115 = true :=
  VSym.of_range' (f := fun i => d.orb i 115) 672 687 (by decide +kernel)
theorem orb_116_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 116 = true :=
  VSym.of_range' (f := fun i => d.orb i 116) 0 96 (by decide +kernel)
theorem orb_116_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 116 = true :=
  VSym.of_range' (f := fun i => d.orb i 116) 96 192 (by decide +kernel)
theorem orb_116_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 116 = true :=
  VSym.of_range' (f := fun i => d.orb i 116) 192 288 (by decide +kernel)
theorem orb_116_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 116 = true :=
  VSym.of_range' (f := fun i => d.orb i 116) 288 384 (by decide +kernel)
theorem orb_116_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 116 = true :=
  VSym.of_range' (f := fun i => d.orb i 116) 384 480 (by decide +kernel)
theorem orb_116_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 116 = true :=
  VSym.of_range' (f := fun i => d.orb i 116) 480 576 (by decide +kernel)
theorem orb_116_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 116 = true :=
  VSym.of_range' (f := fun i => d.orb i 116) 576 672 (by decide +kernel)
theorem orb_116_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 116 = true :=
  VSym.of_range' (f := fun i => d.orb i 116) 672 687 (by decide +kernel)
end VSym7
