import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 135..143. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_135_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 135 = true :=
  VSym.of_range' (f := fun i => d.orb i 135) 0 96 (by decide +kernel)
theorem orb_135_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 135 = true :=
  VSym.of_range' (f := fun i => d.orb i 135) 96 192 (by decide +kernel)
theorem orb_135_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 135 = true :=
  VSym.of_range' (f := fun i => d.orb i 135) 192 288 (by decide +kernel)
theorem orb_135_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 135 = true :=
  VSym.of_range' (f := fun i => d.orb i 135) 288 384 (by decide +kernel)
theorem orb_135_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 135 = true :=
  VSym.of_range' (f := fun i => d.orb i 135) 384 480 (by decide +kernel)
theorem orb_135_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 135 = true :=
  VSym.of_range' (f := fun i => d.orb i 135) 480 576 (by decide +kernel)
theorem orb_135_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 135 = true :=
  VSym.of_range' (f := fun i => d.orb i 135) 576 672 (by decide +kernel)
theorem orb_135_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 135 = true :=
  VSym.of_range' (f := fun i => d.orb i 135) 672 687 (by decide +kernel)
theorem orb_136_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 136 = true :=
  VSym.of_range' (f := fun i => d.orb i 136) 0 96 (by decide +kernel)
theorem orb_136_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 136 = true :=
  VSym.of_range' (f := fun i => d.orb i 136) 96 192 (by decide +kernel)
theorem orb_136_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 136 = true :=
  VSym.of_range' (f := fun i => d.orb i 136) 192 288 (by decide +kernel)
theorem orb_136_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 136 = true :=
  VSym.of_range' (f := fun i => d.orb i 136) 288 384 (by decide +kernel)
theorem orb_136_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 136 = true :=
  VSym.of_range' (f := fun i => d.orb i 136) 384 480 (by decide +kernel)
theorem orb_136_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 136 = true :=
  VSym.of_range' (f := fun i => d.orb i 136) 480 576 (by decide +kernel)
theorem orb_136_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 136 = true :=
  VSym.of_range' (f := fun i => d.orb i 136) 576 672 (by decide +kernel)
theorem orb_136_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 136 = true :=
  VSym.of_range' (f := fun i => d.orb i 136) 672 687 (by decide +kernel)
theorem orb_137_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 137 = true :=
  VSym.of_range' (f := fun i => d.orb i 137) 0 96 (by decide +kernel)
theorem orb_137_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 137 = true :=
  VSym.of_range' (f := fun i => d.orb i 137) 96 192 (by decide +kernel)
theorem orb_137_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 137 = true :=
  VSym.of_range' (f := fun i => d.orb i 137) 192 288 (by decide +kernel)
theorem orb_137_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 137 = true :=
  VSym.of_range' (f := fun i => d.orb i 137) 288 384 (by decide +kernel)
theorem orb_137_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 137 = true :=
  VSym.of_range' (f := fun i => d.orb i 137) 384 480 (by decide +kernel)
theorem orb_137_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 137 = true :=
  VSym.of_range' (f := fun i => d.orb i 137) 480 576 (by decide +kernel)
theorem orb_137_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 137 = true :=
  VSym.of_range' (f := fun i => d.orb i 137) 576 672 (by decide +kernel)
theorem orb_137_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 137 = true :=
  VSym.of_range' (f := fun i => d.orb i 137) 672 687 (by decide +kernel)
theorem orb_138_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 138 = true :=
  VSym.of_range' (f := fun i => d.orb i 138) 0 96 (by decide +kernel)
theorem orb_138_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 138 = true :=
  VSym.of_range' (f := fun i => d.orb i 138) 96 192 (by decide +kernel)
theorem orb_138_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 138 = true :=
  VSym.of_range' (f := fun i => d.orb i 138) 192 288 (by decide +kernel)
theorem orb_138_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 138 = true :=
  VSym.of_range' (f := fun i => d.orb i 138) 288 384 (by decide +kernel)
theorem orb_138_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 138 = true :=
  VSym.of_range' (f := fun i => d.orb i 138) 384 480 (by decide +kernel)
theorem orb_138_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 138 = true :=
  VSym.of_range' (f := fun i => d.orb i 138) 480 576 (by decide +kernel)
theorem orb_138_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 138 = true :=
  VSym.of_range' (f := fun i => d.orb i 138) 576 672 (by decide +kernel)
theorem orb_138_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 138 = true :=
  VSym.of_range' (f := fun i => d.orb i 138) 672 687 (by decide +kernel)
theorem orb_139_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 139 = true :=
  VSym.of_range' (f := fun i => d.orb i 139) 0 96 (by decide +kernel)
theorem orb_139_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 139 = true :=
  VSym.of_range' (f := fun i => d.orb i 139) 96 192 (by decide +kernel)
theorem orb_139_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 139 = true :=
  VSym.of_range' (f := fun i => d.orb i 139) 192 288 (by decide +kernel)
theorem orb_139_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 139 = true :=
  VSym.of_range' (f := fun i => d.orb i 139) 288 384 (by decide +kernel)
theorem orb_139_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 139 = true :=
  VSym.of_range' (f := fun i => d.orb i 139) 384 480 (by decide +kernel)
theorem orb_139_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 139 = true :=
  VSym.of_range' (f := fun i => d.orb i 139) 480 576 (by decide +kernel)
theorem orb_139_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 139 = true :=
  VSym.of_range' (f := fun i => d.orb i 139) 576 672 (by decide +kernel)
theorem orb_139_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 139 = true :=
  VSym.of_range' (f := fun i => d.orb i 139) 672 687 (by decide +kernel)
theorem orb_140_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 140 = true :=
  VSym.of_range' (f := fun i => d.orb i 140) 0 96 (by decide +kernel)
theorem orb_140_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 140 = true :=
  VSym.of_range' (f := fun i => d.orb i 140) 96 192 (by decide +kernel)
theorem orb_140_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 140 = true :=
  VSym.of_range' (f := fun i => d.orb i 140) 192 288 (by decide +kernel)
theorem orb_140_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 140 = true :=
  VSym.of_range' (f := fun i => d.orb i 140) 288 384 (by decide +kernel)
theorem orb_140_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 140 = true :=
  VSym.of_range' (f := fun i => d.orb i 140) 384 480 (by decide +kernel)
theorem orb_140_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 140 = true :=
  VSym.of_range' (f := fun i => d.orb i 140) 480 576 (by decide +kernel)
theorem orb_140_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 140 = true :=
  VSym.of_range' (f := fun i => d.orb i 140) 576 672 (by decide +kernel)
theorem orb_140_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 140 = true :=
  VSym.of_range' (f := fun i => d.orb i 140) 672 687 (by decide +kernel)
theorem orb_141_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 141 = true :=
  VSym.of_range' (f := fun i => d.orb i 141) 0 96 (by decide +kernel)
theorem orb_141_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 141 = true :=
  VSym.of_range' (f := fun i => d.orb i 141) 96 192 (by decide +kernel)
theorem orb_141_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 141 = true :=
  VSym.of_range' (f := fun i => d.orb i 141) 192 288 (by decide +kernel)
theorem orb_141_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 141 = true :=
  VSym.of_range' (f := fun i => d.orb i 141) 288 384 (by decide +kernel)
theorem orb_141_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 141 = true :=
  VSym.of_range' (f := fun i => d.orb i 141) 384 480 (by decide +kernel)
theorem orb_141_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 141 = true :=
  VSym.of_range' (f := fun i => d.orb i 141) 480 576 (by decide +kernel)
theorem orb_141_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 141 = true :=
  VSym.of_range' (f := fun i => d.orb i 141) 576 672 (by decide +kernel)
theorem orb_141_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 141 = true :=
  VSym.of_range' (f := fun i => d.orb i 141) 672 687 (by decide +kernel)
theorem orb_142_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 142 = true :=
  VSym.of_range' (f := fun i => d.orb i 142) 0 96 (by decide +kernel)
theorem orb_142_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 142 = true :=
  VSym.of_range' (f := fun i => d.orb i 142) 96 192 (by decide +kernel)
theorem orb_142_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 142 = true :=
  VSym.of_range' (f := fun i => d.orb i 142) 192 288 (by decide +kernel)
theorem orb_142_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 142 = true :=
  VSym.of_range' (f := fun i => d.orb i 142) 288 384 (by decide +kernel)
theorem orb_142_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 142 = true :=
  VSym.of_range' (f := fun i => d.orb i 142) 384 480 (by decide +kernel)
theorem orb_142_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 142 = true :=
  VSym.of_range' (f := fun i => d.orb i 142) 480 576 (by decide +kernel)
theorem orb_142_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 142 = true :=
  VSym.of_range' (f := fun i => d.orb i 142) 576 672 (by decide +kernel)
theorem orb_142_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 142 = true :=
  VSym.of_range' (f := fun i => d.orb i 142) 672 687 (by decide +kernel)
theorem orb_143_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 143 = true :=
  VSym.of_range' (f := fun i => d.orb i 143) 0 96 (by decide +kernel)
theorem orb_143_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 143 = true :=
  VSym.of_range' (f := fun i => d.orb i 143) 96 192 (by decide +kernel)
theorem orb_143_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 143 = true :=
  VSym.of_range' (f := fun i => d.orb i 143) 192 288 (by decide +kernel)
theorem orb_143_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 143 = true :=
  VSym.of_range' (f := fun i => d.orb i 143) 288 384 (by decide +kernel)
theorem orb_143_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 143 = true :=
  VSym.of_range' (f := fun i => d.orb i 143) 384 480 (by decide +kernel)
theorem orb_143_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 143 = true :=
  VSym.of_range' (f := fun i => d.orb i 143) 480 576 (by decide +kernel)
theorem orb_143_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 143 = true :=
  VSym.of_range' (f := fun i => d.orb i 143) 576 672 (by decide +kernel)
theorem orb_143_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 143 = true :=
  VSym.of_range' (f := fun i => d.orb i 143) 672 687 (by decide +kernel)
end VSym7
