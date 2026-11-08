import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 117..125. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_117_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 117 = true :=
  VSym.of_range' (f := fun i => d.orb i 117) 0 96 (by decide +kernel)
theorem orb_117_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 117 = true :=
  VSym.of_range' (f := fun i => d.orb i 117) 96 192 (by decide +kernel)
theorem orb_117_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 117 = true :=
  VSym.of_range' (f := fun i => d.orb i 117) 192 288 (by decide +kernel)
theorem orb_117_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 117 = true :=
  VSym.of_range' (f := fun i => d.orb i 117) 288 384 (by decide +kernel)
theorem orb_117_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 117 = true :=
  VSym.of_range' (f := fun i => d.orb i 117) 384 480 (by decide +kernel)
theorem orb_117_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 117 = true :=
  VSym.of_range' (f := fun i => d.orb i 117) 480 576 (by decide +kernel)
theorem orb_117_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 117 = true :=
  VSym.of_range' (f := fun i => d.orb i 117) 576 672 (by decide +kernel)
theorem orb_117_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 117 = true :=
  VSym.of_range' (f := fun i => d.orb i 117) 672 687 (by decide +kernel)
theorem orb_118_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 118 = true :=
  VSym.of_range' (f := fun i => d.orb i 118) 0 96 (by decide +kernel)
theorem orb_118_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 118 = true :=
  VSym.of_range' (f := fun i => d.orb i 118) 96 192 (by decide +kernel)
theorem orb_118_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 118 = true :=
  VSym.of_range' (f := fun i => d.orb i 118) 192 288 (by decide +kernel)
theorem orb_118_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 118 = true :=
  VSym.of_range' (f := fun i => d.orb i 118) 288 384 (by decide +kernel)
theorem orb_118_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 118 = true :=
  VSym.of_range' (f := fun i => d.orb i 118) 384 480 (by decide +kernel)
theorem orb_118_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 118 = true :=
  VSym.of_range' (f := fun i => d.orb i 118) 480 576 (by decide +kernel)
theorem orb_118_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 118 = true :=
  VSym.of_range' (f := fun i => d.orb i 118) 576 672 (by decide +kernel)
theorem orb_118_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 118 = true :=
  VSym.of_range' (f := fun i => d.orb i 118) 672 687 (by decide +kernel)
theorem orb_119_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 119 = true :=
  VSym.of_range' (f := fun i => d.orb i 119) 0 96 (by decide +kernel)
theorem orb_119_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 119 = true :=
  VSym.of_range' (f := fun i => d.orb i 119) 96 192 (by decide +kernel)
theorem orb_119_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 119 = true :=
  VSym.of_range' (f := fun i => d.orb i 119) 192 288 (by decide +kernel)
theorem orb_119_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 119 = true :=
  VSym.of_range' (f := fun i => d.orb i 119) 288 384 (by decide +kernel)
theorem orb_119_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 119 = true :=
  VSym.of_range' (f := fun i => d.orb i 119) 384 480 (by decide +kernel)
theorem orb_119_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 119 = true :=
  VSym.of_range' (f := fun i => d.orb i 119) 480 576 (by decide +kernel)
theorem orb_119_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 119 = true :=
  VSym.of_range' (f := fun i => d.orb i 119) 576 672 (by decide +kernel)
theorem orb_119_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 119 = true :=
  VSym.of_range' (f := fun i => d.orb i 119) 672 687 (by decide +kernel)
theorem orb_120_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 120 = true :=
  VSym.of_range' (f := fun i => d.orb i 120) 0 96 (by decide +kernel)
theorem orb_120_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 120 = true :=
  VSym.of_range' (f := fun i => d.orb i 120) 96 192 (by decide +kernel)
theorem orb_120_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 120 = true :=
  VSym.of_range' (f := fun i => d.orb i 120) 192 288 (by decide +kernel)
theorem orb_120_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 120 = true :=
  VSym.of_range' (f := fun i => d.orb i 120) 288 384 (by decide +kernel)
theorem orb_120_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 120 = true :=
  VSym.of_range' (f := fun i => d.orb i 120) 384 480 (by decide +kernel)
theorem orb_120_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 120 = true :=
  VSym.of_range' (f := fun i => d.orb i 120) 480 576 (by decide +kernel)
theorem orb_120_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 120 = true :=
  VSym.of_range' (f := fun i => d.orb i 120) 576 672 (by decide +kernel)
theorem orb_120_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 120 = true :=
  VSym.of_range' (f := fun i => d.orb i 120) 672 687 (by decide +kernel)
theorem orb_121_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 121 = true :=
  VSym.of_range' (f := fun i => d.orb i 121) 0 96 (by decide +kernel)
theorem orb_121_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 121 = true :=
  VSym.of_range' (f := fun i => d.orb i 121) 96 192 (by decide +kernel)
theorem orb_121_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 121 = true :=
  VSym.of_range' (f := fun i => d.orb i 121) 192 288 (by decide +kernel)
theorem orb_121_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 121 = true :=
  VSym.of_range' (f := fun i => d.orb i 121) 288 384 (by decide +kernel)
theorem orb_121_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 121 = true :=
  VSym.of_range' (f := fun i => d.orb i 121) 384 480 (by decide +kernel)
theorem orb_121_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 121 = true :=
  VSym.of_range' (f := fun i => d.orb i 121) 480 576 (by decide +kernel)
theorem orb_121_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 121 = true :=
  VSym.of_range' (f := fun i => d.orb i 121) 576 672 (by decide +kernel)
theorem orb_121_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 121 = true :=
  VSym.of_range' (f := fun i => d.orb i 121) 672 687 (by decide +kernel)
theorem orb_122_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 122 = true :=
  VSym.of_range' (f := fun i => d.orb i 122) 0 96 (by decide +kernel)
theorem orb_122_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 122 = true :=
  VSym.of_range' (f := fun i => d.orb i 122) 96 192 (by decide +kernel)
theorem orb_122_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 122 = true :=
  VSym.of_range' (f := fun i => d.orb i 122) 192 288 (by decide +kernel)
theorem orb_122_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 122 = true :=
  VSym.of_range' (f := fun i => d.orb i 122) 288 384 (by decide +kernel)
theorem orb_122_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 122 = true :=
  VSym.of_range' (f := fun i => d.orb i 122) 384 480 (by decide +kernel)
theorem orb_122_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 122 = true :=
  VSym.of_range' (f := fun i => d.orb i 122) 480 576 (by decide +kernel)
theorem orb_122_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 122 = true :=
  VSym.of_range' (f := fun i => d.orb i 122) 576 672 (by decide +kernel)
theorem orb_122_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 122 = true :=
  VSym.of_range' (f := fun i => d.orb i 122) 672 687 (by decide +kernel)
theorem orb_123_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 123 = true :=
  VSym.of_range' (f := fun i => d.orb i 123) 0 96 (by decide +kernel)
theorem orb_123_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 123 = true :=
  VSym.of_range' (f := fun i => d.orb i 123) 96 192 (by decide +kernel)
theorem orb_123_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 123 = true :=
  VSym.of_range' (f := fun i => d.orb i 123) 192 288 (by decide +kernel)
theorem orb_123_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 123 = true :=
  VSym.of_range' (f := fun i => d.orb i 123) 288 384 (by decide +kernel)
theorem orb_123_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 123 = true :=
  VSym.of_range' (f := fun i => d.orb i 123) 384 480 (by decide +kernel)
theorem orb_123_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 123 = true :=
  VSym.of_range' (f := fun i => d.orb i 123) 480 576 (by decide +kernel)
theorem orb_123_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 123 = true :=
  VSym.of_range' (f := fun i => d.orb i 123) 576 672 (by decide +kernel)
theorem orb_123_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 123 = true :=
  VSym.of_range' (f := fun i => d.orb i 123) 672 687 (by decide +kernel)
theorem orb_124_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 124 = true :=
  VSym.of_range' (f := fun i => d.orb i 124) 0 96 (by decide +kernel)
theorem orb_124_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 124 = true :=
  VSym.of_range' (f := fun i => d.orb i 124) 96 192 (by decide +kernel)
theorem orb_124_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 124 = true :=
  VSym.of_range' (f := fun i => d.orb i 124) 192 288 (by decide +kernel)
theorem orb_124_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 124 = true :=
  VSym.of_range' (f := fun i => d.orb i 124) 288 384 (by decide +kernel)
theorem orb_124_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 124 = true :=
  VSym.of_range' (f := fun i => d.orb i 124) 384 480 (by decide +kernel)
theorem orb_124_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 124 = true :=
  VSym.of_range' (f := fun i => d.orb i 124) 480 576 (by decide +kernel)
theorem orb_124_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 124 = true :=
  VSym.of_range' (f := fun i => d.orb i 124) 576 672 (by decide +kernel)
theorem orb_124_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 124 = true :=
  VSym.of_range' (f := fun i => d.orb i 124) 672 687 (by decide +kernel)
theorem orb_125_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 125 = true :=
  VSym.of_range' (f := fun i => d.orb i 125) 0 96 (by decide +kernel)
theorem orb_125_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 125 = true :=
  VSym.of_range' (f := fun i => d.orb i 125) 96 192 (by decide +kernel)
theorem orb_125_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 125 = true :=
  VSym.of_range' (f := fun i => d.orb i 125) 192 288 (by decide +kernel)
theorem orb_125_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 125 = true :=
  VSym.of_range' (f := fun i => d.orb i 125) 288 384 (by decide +kernel)
theorem orb_125_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 125 = true :=
  VSym.of_range' (f := fun i => d.orb i 125) 384 480 (by decide +kernel)
theorem orb_125_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 125 = true :=
  VSym.of_range' (f := fun i => d.orb i 125) 480 576 (by decide +kernel)
theorem orb_125_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 125 = true :=
  VSym.of_range' (f := fun i => d.orb i 125) 576 672 (by decide +kernel)
theorem orb_125_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 125 = true :=
  VSym.of_range' (f := fun i => d.orb i 125) 672 687 (by decide +kernel)
end VSym7
