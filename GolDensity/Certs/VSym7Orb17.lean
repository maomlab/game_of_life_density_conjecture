import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 153..161. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_153_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 153 = true :=
  VSym.of_range' (f := fun i => d.orb i 153) 0 96 (by decide +kernel)
theorem orb_153_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 153 = true :=
  VSym.of_range' (f := fun i => d.orb i 153) 96 192 (by decide +kernel)
theorem orb_153_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 153 = true :=
  VSym.of_range' (f := fun i => d.orb i 153) 192 288 (by decide +kernel)
theorem orb_153_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 153 = true :=
  VSym.of_range' (f := fun i => d.orb i 153) 288 384 (by decide +kernel)
theorem orb_153_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 153 = true :=
  VSym.of_range' (f := fun i => d.orb i 153) 384 480 (by decide +kernel)
theorem orb_153_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 153 = true :=
  VSym.of_range' (f := fun i => d.orb i 153) 480 576 (by decide +kernel)
theorem orb_153_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 153 = true :=
  VSym.of_range' (f := fun i => d.orb i 153) 576 672 (by decide +kernel)
theorem orb_153_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 153 = true :=
  VSym.of_range' (f := fun i => d.orb i 153) 672 687 (by decide +kernel)
theorem orb_154_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 154 = true :=
  VSym.of_range' (f := fun i => d.orb i 154) 0 96 (by decide +kernel)
theorem orb_154_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 154 = true :=
  VSym.of_range' (f := fun i => d.orb i 154) 96 192 (by decide +kernel)
theorem orb_154_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 154 = true :=
  VSym.of_range' (f := fun i => d.orb i 154) 192 288 (by decide +kernel)
theorem orb_154_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 154 = true :=
  VSym.of_range' (f := fun i => d.orb i 154) 288 384 (by decide +kernel)
theorem orb_154_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 154 = true :=
  VSym.of_range' (f := fun i => d.orb i 154) 384 480 (by decide +kernel)
theorem orb_154_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 154 = true :=
  VSym.of_range' (f := fun i => d.orb i 154) 480 576 (by decide +kernel)
theorem orb_154_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 154 = true :=
  VSym.of_range' (f := fun i => d.orb i 154) 576 672 (by decide +kernel)
theorem orb_154_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 154 = true :=
  VSym.of_range' (f := fun i => d.orb i 154) 672 687 (by decide +kernel)
theorem orb_155_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 155 = true :=
  VSym.of_range' (f := fun i => d.orb i 155) 0 96 (by decide +kernel)
theorem orb_155_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 155 = true :=
  VSym.of_range' (f := fun i => d.orb i 155) 96 192 (by decide +kernel)
theorem orb_155_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 155 = true :=
  VSym.of_range' (f := fun i => d.orb i 155) 192 288 (by decide +kernel)
theorem orb_155_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 155 = true :=
  VSym.of_range' (f := fun i => d.orb i 155) 288 384 (by decide +kernel)
theorem orb_155_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 155 = true :=
  VSym.of_range' (f := fun i => d.orb i 155) 384 480 (by decide +kernel)
theorem orb_155_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 155 = true :=
  VSym.of_range' (f := fun i => d.orb i 155) 480 576 (by decide +kernel)
theorem orb_155_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 155 = true :=
  VSym.of_range' (f := fun i => d.orb i 155) 576 672 (by decide +kernel)
theorem orb_155_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 155 = true :=
  VSym.of_range' (f := fun i => d.orb i 155) 672 687 (by decide +kernel)
theorem orb_156_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 156 = true :=
  VSym.of_range' (f := fun i => d.orb i 156) 0 96 (by decide +kernel)
theorem orb_156_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 156 = true :=
  VSym.of_range' (f := fun i => d.orb i 156) 96 192 (by decide +kernel)
theorem orb_156_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 156 = true :=
  VSym.of_range' (f := fun i => d.orb i 156) 192 288 (by decide +kernel)
theorem orb_156_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 156 = true :=
  VSym.of_range' (f := fun i => d.orb i 156) 288 384 (by decide +kernel)
theorem orb_156_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 156 = true :=
  VSym.of_range' (f := fun i => d.orb i 156) 384 480 (by decide +kernel)
theorem orb_156_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 156 = true :=
  VSym.of_range' (f := fun i => d.orb i 156) 480 576 (by decide +kernel)
theorem orb_156_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 156 = true :=
  VSym.of_range' (f := fun i => d.orb i 156) 576 672 (by decide +kernel)
theorem orb_156_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 156 = true :=
  VSym.of_range' (f := fun i => d.orb i 156) 672 687 (by decide +kernel)
theorem orb_157_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 157 = true :=
  VSym.of_range' (f := fun i => d.orb i 157) 0 96 (by decide +kernel)
theorem orb_157_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 157 = true :=
  VSym.of_range' (f := fun i => d.orb i 157) 96 192 (by decide +kernel)
theorem orb_157_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 157 = true :=
  VSym.of_range' (f := fun i => d.orb i 157) 192 288 (by decide +kernel)
theorem orb_157_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 157 = true :=
  VSym.of_range' (f := fun i => d.orb i 157) 288 384 (by decide +kernel)
theorem orb_157_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 157 = true :=
  VSym.of_range' (f := fun i => d.orb i 157) 384 480 (by decide +kernel)
theorem orb_157_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 157 = true :=
  VSym.of_range' (f := fun i => d.orb i 157) 480 576 (by decide +kernel)
theorem orb_157_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 157 = true :=
  VSym.of_range' (f := fun i => d.orb i 157) 576 672 (by decide +kernel)
theorem orb_157_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 157 = true :=
  VSym.of_range' (f := fun i => d.orb i 157) 672 687 (by decide +kernel)
theorem orb_158_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 158 = true :=
  VSym.of_range' (f := fun i => d.orb i 158) 0 96 (by decide +kernel)
theorem orb_158_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 158 = true :=
  VSym.of_range' (f := fun i => d.orb i 158) 96 192 (by decide +kernel)
theorem orb_158_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 158 = true :=
  VSym.of_range' (f := fun i => d.orb i 158) 192 288 (by decide +kernel)
theorem orb_158_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 158 = true :=
  VSym.of_range' (f := fun i => d.orb i 158) 288 384 (by decide +kernel)
theorem orb_158_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 158 = true :=
  VSym.of_range' (f := fun i => d.orb i 158) 384 480 (by decide +kernel)
theorem orb_158_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 158 = true :=
  VSym.of_range' (f := fun i => d.orb i 158) 480 576 (by decide +kernel)
theorem orb_158_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 158 = true :=
  VSym.of_range' (f := fun i => d.orb i 158) 576 672 (by decide +kernel)
theorem orb_158_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 158 = true :=
  VSym.of_range' (f := fun i => d.orb i 158) 672 687 (by decide +kernel)
theorem orb_159_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 159 = true :=
  VSym.of_range' (f := fun i => d.orb i 159) 0 96 (by decide +kernel)
theorem orb_159_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 159 = true :=
  VSym.of_range' (f := fun i => d.orb i 159) 96 192 (by decide +kernel)
theorem orb_159_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 159 = true :=
  VSym.of_range' (f := fun i => d.orb i 159) 192 288 (by decide +kernel)
theorem orb_159_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 159 = true :=
  VSym.of_range' (f := fun i => d.orb i 159) 288 384 (by decide +kernel)
theorem orb_159_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 159 = true :=
  VSym.of_range' (f := fun i => d.orb i 159) 384 480 (by decide +kernel)
theorem orb_159_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 159 = true :=
  VSym.of_range' (f := fun i => d.orb i 159) 480 576 (by decide +kernel)
theorem orb_159_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 159 = true :=
  VSym.of_range' (f := fun i => d.orb i 159) 576 672 (by decide +kernel)
theorem orb_159_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 159 = true :=
  VSym.of_range' (f := fun i => d.orb i 159) 672 687 (by decide +kernel)
theorem orb_160_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 160 = true :=
  VSym.of_range' (f := fun i => d.orb i 160) 0 96 (by decide +kernel)
theorem orb_160_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 160 = true :=
  VSym.of_range' (f := fun i => d.orb i 160) 96 192 (by decide +kernel)
theorem orb_160_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 160 = true :=
  VSym.of_range' (f := fun i => d.orb i 160) 192 288 (by decide +kernel)
theorem orb_160_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 160 = true :=
  VSym.of_range' (f := fun i => d.orb i 160) 288 384 (by decide +kernel)
theorem orb_160_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 160 = true :=
  VSym.of_range' (f := fun i => d.orb i 160) 384 480 (by decide +kernel)
theorem orb_160_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 160 = true :=
  VSym.of_range' (f := fun i => d.orb i 160) 480 576 (by decide +kernel)
theorem orb_160_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 160 = true :=
  VSym.of_range' (f := fun i => d.orb i 160) 576 672 (by decide +kernel)
theorem orb_160_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 160 = true :=
  VSym.of_range' (f := fun i => d.orb i 160) 672 687 (by decide +kernel)
theorem orb_161_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 161 = true :=
  VSym.of_range' (f := fun i => d.orb i 161) 0 96 (by decide +kernel)
theorem orb_161_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 161 = true :=
  VSym.of_range' (f := fun i => d.orb i 161) 96 192 (by decide +kernel)
theorem orb_161_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 161 = true :=
  VSym.of_range' (f := fun i => d.orb i 161) 192 288 (by decide +kernel)
theorem orb_161_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 161 = true :=
  VSym.of_range' (f := fun i => d.orb i 161) 288 384 (by decide +kernel)
theorem orb_161_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 161 = true :=
  VSym.of_range' (f := fun i => d.orb i 161) 384 480 (by decide +kernel)
theorem orb_161_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 161 = true :=
  VSym.of_range' (f := fun i => d.orb i 161) 480 576 (by decide +kernel)
theorem orb_161_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 161 = true :=
  VSym.of_range' (f := fun i => d.orb i 161) 576 672 (by decide +kernel)
theorem orb_161_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 161 = true :=
  VSym.of_range' (f := fun i => d.orb i 161) 672 687 (by decide +kernel)
end VSym7
