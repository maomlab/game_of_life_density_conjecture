import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 126..134. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_126_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 126 = true :=
  VSym.of_range' (f := fun i => d.orb i 126) 0 96 (by decide +kernel)
theorem orb_126_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 126 = true :=
  VSym.of_range' (f := fun i => d.orb i 126) 96 192 (by decide +kernel)
theorem orb_126_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 126 = true :=
  VSym.of_range' (f := fun i => d.orb i 126) 192 288 (by decide +kernel)
theorem orb_126_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 126 = true :=
  VSym.of_range' (f := fun i => d.orb i 126) 288 384 (by decide +kernel)
theorem orb_126_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 126 = true :=
  VSym.of_range' (f := fun i => d.orb i 126) 384 480 (by decide +kernel)
theorem orb_126_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 126 = true :=
  VSym.of_range' (f := fun i => d.orb i 126) 480 576 (by decide +kernel)
theorem orb_126_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 126 = true :=
  VSym.of_range' (f := fun i => d.orb i 126) 576 672 (by decide +kernel)
theorem orb_126_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 126 = true :=
  VSym.of_range' (f := fun i => d.orb i 126) 672 687 (by decide +kernel)
theorem orb_127_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 127 = true :=
  VSym.of_range' (f := fun i => d.orb i 127) 0 96 (by decide +kernel)
theorem orb_127_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 127 = true :=
  VSym.of_range' (f := fun i => d.orb i 127) 96 192 (by decide +kernel)
theorem orb_127_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 127 = true :=
  VSym.of_range' (f := fun i => d.orb i 127) 192 288 (by decide +kernel)
theorem orb_127_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 127 = true :=
  VSym.of_range' (f := fun i => d.orb i 127) 288 384 (by decide +kernel)
theorem orb_127_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 127 = true :=
  VSym.of_range' (f := fun i => d.orb i 127) 384 480 (by decide +kernel)
theorem orb_127_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 127 = true :=
  VSym.of_range' (f := fun i => d.orb i 127) 480 576 (by decide +kernel)
theorem orb_127_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 127 = true :=
  VSym.of_range' (f := fun i => d.orb i 127) 576 672 (by decide +kernel)
theorem orb_127_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 127 = true :=
  VSym.of_range' (f := fun i => d.orb i 127) 672 687 (by decide +kernel)
theorem orb_128_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 128 = true :=
  VSym.of_range' (f := fun i => d.orb i 128) 0 96 (by decide +kernel)
theorem orb_128_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 128 = true :=
  VSym.of_range' (f := fun i => d.orb i 128) 96 192 (by decide +kernel)
theorem orb_128_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 128 = true :=
  VSym.of_range' (f := fun i => d.orb i 128) 192 288 (by decide +kernel)
theorem orb_128_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 128 = true :=
  VSym.of_range' (f := fun i => d.orb i 128) 288 384 (by decide +kernel)
theorem orb_128_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 128 = true :=
  VSym.of_range' (f := fun i => d.orb i 128) 384 480 (by decide +kernel)
theorem orb_128_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 128 = true :=
  VSym.of_range' (f := fun i => d.orb i 128) 480 576 (by decide +kernel)
theorem orb_128_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 128 = true :=
  VSym.of_range' (f := fun i => d.orb i 128) 576 672 (by decide +kernel)
theorem orb_128_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 128 = true :=
  VSym.of_range' (f := fun i => d.orb i 128) 672 687 (by decide +kernel)
theorem orb_129_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 129 = true :=
  VSym.of_range' (f := fun i => d.orb i 129) 0 96 (by decide +kernel)
theorem orb_129_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 129 = true :=
  VSym.of_range' (f := fun i => d.orb i 129) 96 192 (by decide +kernel)
theorem orb_129_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 129 = true :=
  VSym.of_range' (f := fun i => d.orb i 129) 192 288 (by decide +kernel)
theorem orb_129_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 129 = true :=
  VSym.of_range' (f := fun i => d.orb i 129) 288 384 (by decide +kernel)
theorem orb_129_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 129 = true :=
  VSym.of_range' (f := fun i => d.orb i 129) 384 480 (by decide +kernel)
theorem orb_129_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 129 = true :=
  VSym.of_range' (f := fun i => d.orb i 129) 480 576 (by decide +kernel)
theorem orb_129_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 129 = true :=
  VSym.of_range' (f := fun i => d.orb i 129) 576 672 (by decide +kernel)
theorem orb_129_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 129 = true :=
  VSym.of_range' (f := fun i => d.orb i 129) 672 687 (by decide +kernel)
theorem orb_130_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 130 = true :=
  VSym.of_range' (f := fun i => d.orb i 130) 0 96 (by decide +kernel)
theorem orb_130_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 130 = true :=
  VSym.of_range' (f := fun i => d.orb i 130) 96 192 (by decide +kernel)
theorem orb_130_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 130 = true :=
  VSym.of_range' (f := fun i => d.orb i 130) 192 288 (by decide +kernel)
theorem orb_130_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 130 = true :=
  VSym.of_range' (f := fun i => d.orb i 130) 288 384 (by decide +kernel)
theorem orb_130_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 130 = true :=
  VSym.of_range' (f := fun i => d.orb i 130) 384 480 (by decide +kernel)
theorem orb_130_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 130 = true :=
  VSym.of_range' (f := fun i => d.orb i 130) 480 576 (by decide +kernel)
theorem orb_130_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 130 = true :=
  VSym.of_range' (f := fun i => d.orb i 130) 576 672 (by decide +kernel)
theorem orb_130_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 130 = true :=
  VSym.of_range' (f := fun i => d.orb i 130) 672 687 (by decide +kernel)
theorem orb_131_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 131 = true :=
  VSym.of_range' (f := fun i => d.orb i 131) 0 96 (by decide +kernel)
theorem orb_131_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 131 = true :=
  VSym.of_range' (f := fun i => d.orb i 131) 96 192 (by decide +kernel)
theorem orb_131_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 131 = true :=
  VSym.of_range' (f := fun i => d.orb i 131) 192 288 (by decide +kernel)
theorem orb_131_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 131 = true :=
  VSym.of_range' (f := fun i => d.orb i 131) 288 384 (by decide +kernel)
theorem orb_131_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 131 = true :=
  VSym.of_range' (f := fun i => d.orb i 131) 384 480 (by decide +kernel)
theorem orb_131_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 131 = true :=
  VSym.of_range' (f := fun i => d.orb i 131) 480 576 (by decide +kernel)
theorem orb_131_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 131 = true :=
  VSym.of_range' (f := fun i => d.orb i 131) 576 672 (by decide +kernel)
theorem orb_131_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 131 = true :=
  VSym.of_range' (f := fun i => d.orb i 131) 672 687 (by decide +kernel)
theorem orb_132_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 132 = true :=
  VSym.of_range' (f := fun i => d.orb i 132) 0 96 (by decide +kernel)
theorem orb_132_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 132 = true :=
  VSym.of_range' (f := fun i => d.orb i 132) 96 192 (by decide +kernel)
theorem orb_132_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 132 = true :=
  VSym.of_range' (f := fun i => d.orb i 132) 192 288 (by decide +kernel)
theorem orb_132_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 132 = true :=
  VSym.of_range' (f := fun i => d.orb i 132) 288 384 (by decide +kernel)
theorem orb_132_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 132 = true :=
  VSym.of_range' (f := fun i => d.orb i 132) 384 480 (by decide +kernel)
theorem orb_132_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 132 = true :=
  VSym.of_range' (f := fun i => d.orb i 132) 480 576 (by decide +kernel)
theorem orb_132_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 132 = true :=
  VSym.of_range' (f := fun i => d.orb i 132) 576 672 (by decide +kernel)
theorem orb_132_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 132 = true :=
  VSym.of_range' (f := fun i => d.orb i 132) 672 687 (by decide +kernel)
theorem orb_133_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 133 = true :=
  VSym.of_range' (f := fun i => d.orb i 133) 0 96 (by decide +kernel)
theorem orb_133_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 133 = true :=
  VSym.of_range' (f := fun i => d.orb i 133) 96 192 (by decide +kernel)
theorem orb_133_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 133 = true :=
  VSym.of_range' (f := fun i => d.orb i 133) 192 288 (by decide +kernel)
theorem orb_133_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 133 = true :=
  VSym.of_range' (f := fun i => d.orb i 133) 288 384 (by decide +kernel)
theorem orb_133_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 133 = true :=
  VSym.of_range' (f := fun i => d.orb i 133) 384 480 (by decide +kernel)
theorem orb_133_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 133 = true :=
  VSym.of_range' (f := fun i => d.orb i 133) 480 576 (by decide +kernel)
theorem orb_133_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 133 = true :=
  VSym.of_range' (f := fun i => d.orb i 133) 576 672 (by decide +kernel)
theorem orb_133_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 133 = true :=
  VSym.of_range' (f := fun i => d.orb i 133) 672 687 (by decide +kernel)
theorem orb_134_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 134 = true :=
  VSym.of_range' (f := fun i => d.orb i 134) 0 96 (by decide +kernel)
theorem orb_134_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 134 = true :=
  VSym.of_range' (f := fun i => d.orb i 134) 96 192 (by decide +kernel)
theorem orb_134_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 134 = true :=
  VSym.of_range' (f := fun i => d.orb i 134) 192 288 (by decide +kernel)
theorem orb_134_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 134 = true :=
  VSym.of_range' (f := fun i => d.orb i 134) 288 384 (by decide +kernel)
theorem orb_134_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 134 = true :=
  VSym.of_range' (f := fun i => d.orb i 134) 384 480 (by decide +kernel)
theorem orb_134_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 134 = true :=
  VSym.of_range' (f := fun i => d.orb i 134) 480 576 (by decide +kernel)
theorem orb_134_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 134 = true :=
  VSym.of_range' (f := fun i => d.orb i 134) 576 672 (by decide +kernel)
theorem orb_134_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 134 = true :=
  VSym.of_range' (f := fun i => d.orb i 134) 672 687 (by decide +kernel)
end VSym7
