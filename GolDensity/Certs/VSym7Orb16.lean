import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 144..152. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_144_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 144 = true :=
  VSym.of_range' (f := fun i => d.orb i 144) 0 96 (by decide +kernel)
theorem orb_144_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 144 = true :=
  VSym.of_range' (f := fun i => d.orb i 144) 96 192 (by decide +kernel)
theorem orb_144_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 144 = true :=
  VSym.of_range' (f := fun i => d.orb i 144) 192 288 (by decide +kernel)
theorem orb_144_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 144 = true :=
  VSym.of_range' (f := fun i => d.orb i 144) 288 384 (by decide +kernel)
theorem orb_144_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 144 = true :=
  VSym.of_range' (f := fun i => d.orb i 144) 384 480 (by decide +kernel)
theorem orb_144_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 144 = true :=
  VSym.of_range' (f := fun i => d.orb i 144) 480 576 (by decide +kernel)
theorem orb_144_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 144 = true :=
  VSym.of_range' (f := fun i => d.orb i 144) 576 672 (by decide +kernel)
theorem orb_144_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 144 = true :=
  VSym.of_range' (f := fun i => d.orb i 144) 672 687 (by decide +kernel)
theorem orb_145_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 145 = true :=
  VSym.of_range' (f := fun i => d.orb i 145) 0 96 (by decide +kernel)
theorem orb_145_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 145 = true :=
  VSym.of_range' (f := fun i => d.orb i 145) 96 192 (by decide +kernel)
theorem orb_145_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 145 = true :=
  VSym.of_range' (f := fun i => d.orb i 145) 192 288 (by decide +kernel)
theorem orb_145_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 145 = true :=
  VSym.of_range' (f := fun i => d.orb i 145) 288 384 (by decide +kernel)
theorem orb_145_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 145 = true :=
  VSym.of_range' (f := fun i => d.orb i 145) 384 480 (by decide +kernel)
theorem orb_145_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 145 = true :=
  VSym.of_range' (f := fun i => d.orb i 145) 480 576 (by decide +kernel)
theorem orb_145_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 145 = true :=
  VSym.of_range' (f := fun i => d.orb i 145) 576 672 (by decide +kernel)
theorem orb_145_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 145 = true :=
  VSym.of_range' (f := fun i => d.orb i 145) 672 687 (by decide +kernel)
theorem orb_146_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 146 = true :=
  VSym.of_range' (f := fun i => d.orb i 146) 0 96 (by decide +kernel)
theorem orb_146_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 146 = true :=
  VSym.of_range' (f := fun i => d.orb i 146) 96 192 (by decide +kernel)
theorem orb_146_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 146 = true :=
  VSym.of_range' (f := fun i => d.orb i 146) 192 288 (by decide +kernel)
theorem orb_146_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 146 = true :=
  VSym.of_range' (f := fun i => d.orb i 146) 288 384 (by decide +kernel)
theorem orb_146_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 146 = true :=
  VSym.of_range' (f := fun i => d.orb i 146) 384 480 (by decide +kernel)
theorem orb_146_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 146 = true :=
  VSym.of_range' (f := fun i => d.orb i 146) 480 576 (by decide +kernel)
theorem orb_146_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 146 = true :=
  VSym.of_range' (f := fun i => d.orb i 146) 576 672 (by decide +kernel)
theorem orb_146_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 146 = true :=
  VSym.of_range' (f := fun i => d.orb i 146) 672 687 (by decide +kernel)
theorem orb_147_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 147 = true :=
  VSym.of_range' (f := fun i => d.orb i 147) 0 96 (by decide +kernel)
theorem orb_147_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 147 = true :=
  VSym.of_range' (f := fun i => d.orb i 147) 96 192 (by decide +kernel)
theorem orb_147_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 147 = true :=
  VSym.of_range' (f := fun i => d.orb i 147) 192 288 (by decide +kernel)
theorem orb_147_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 147 = true :=
  VSym.of_range' (f := fun i => d.orb i 147) 288 384 (by decide +kernel)
theorem orb_147_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 147 = true :=
  VSym.of_range' (f := fun i => d.orb i 147) 384 480 (by decide +kernel)
theorem orb_147_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 147 = true :=
  VSym.of_range' (f := fun i => d.orb i 147) 480 576 (by decide +kernel)
theorem orb_147_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 147 = true :=
  VSym.of_range' (f := fun i => d.orb i 147) 576 672 (by decide +kernel)
theorem orb_147_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 147 = true :=
  VSym.of_range' (f := fun i => d.orb i 147) 672 687 (by decide +kernel)
theorem orb_148_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 148 = true :=
  VSym.of_range' (f := fun i => d.orb i 148) 0 96 (by decide +kernel)
theorem orb_148_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 148 = true :=
  VSym.of_range' (f := fun i => d.orb i 148) 96 192 (by decide +kernel)
theorem orb_148_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 148 = true :=
  VSym.of_range' (f := fun i => d.orb i 148) 192 288 (by decide +kernel)
theorem orb_148_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 148 = true :=
  VSym.of_range' (f := fun i => d.orb i 148) 288 384 (by decide +kernel)
theorem orb_148_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 148 = true :=
  VSym.of_range' (f := fun i => d.orb i 148) 384 480 (by decide +kernel)
theorem orb_148_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 148 = true :=
  VSym.of_range' (f := fun i => d.orb i 148) 480 576 (by decide +kernel)
theorem orb_148_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 148 = true :=
  VSym.of_range' (f := fun i => d.orb i 148) 576 672 (by decide +kernel)
theorem orb_148_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 148 = true :=
  VSym.of_range' (f := fun i => d.orb i 148) 672 687 (by decide +kernel)
theorem orb_149_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 149 = true :=
  VSym.of_range' (f := fun i => d.orb i 149) 0 96 (by decide +kernel)
theorem orb_149_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 149 = true :=
  VSym.of_range' (f := fun i => d.orb i 149) 96 192 (by decide +kernel)
theorem orb_149_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 149 = true :=
  VSym.of_range' (f := fun i => d.orb i 149) 192 288 (by decide +kernel)
theorem orb_149_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 149 = true :=
  VSym.of_range' (f := fun i => d.orb i 149) 288 384 (by decide +kernel)
theorem orb_149_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 149 = true :=
  VSym.of_range' (f := fun i => d.orb i 149) 384 480 (by decide +kernel)
theorem orb_149_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 149 = true :=
  VSym.of_range' (f := fun i => d.orb i 149) 480 576 (by decide +kernel)
theorem orb_149_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 149 = true :=
  VSym.of_range' (f := fun i => d.orb i 149) 576 672 (by decide +kernel)
theorem orb_149_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 149 = true :=
  VSym.of_range' (f := fun i => d.orb i 149) 672 687 (by decide +kernel)
theorem orb_150_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 150 = true :=
  VSym.of_range' (f := fun i => d.orb i 150) 0 96 (by decide +kernel)
theorem orb_150_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 150 = true :=
  VSym.of_range' (f := fun i => d.orb i 150) 96 192 (by decide +kernel)
theorem orb_150_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 150 = true :=
  VSym.of_range' (f := fun i => d.orb i 150) 192 288 (by decide +kernel)
theorem orb_150_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 150 = true :=
  VSym.of_range' (f := fun i => d.orb i 150) 288 384 (by decide +kernel)
theorem orb_150_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 150 = true :=
  VSym.of_range' (f := fun i => d.orb i 150) 384 480 (by decide +kernel)
theorem orb_150_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 150 = true :=
  VSym.of_range' (f := fun i => d.orb i 150) 480 576 (by decide +kernel)
theorem orb_150_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 150 = true :=
  VSym.of_range' (f := fun i => d.orb i 150) 576 672 (by decide +kernel)
theorem orb_150_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 150 = true :=
  VSym.of_range' (f := fun i => d.orb i 150) 672 687 (by decide +kernel)
theorem orb_151_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 151 = true :=
  VSym.of_range' (f := fun i => d.orb i 151) 0 96 (by decide +kernel)
theorem orb_151_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 151 = true :=
  VSym.of_range' (f := fun i => d.orb i 151) 96 192 (by decide +kernel)
theorem orb_151_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 151 = true :=
  VSym.of_range' (f := fun i => d.orb i 151) 192 288 (by decide +kernel)
theorem orb_151_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 151 = true :=
  VSym.of_range' (f := fun i => d.orb i 151) 288 384 (by decide +kernel)
theorem orb_151_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 151 = true :=
  VSym.of_range' (f := fun i => d.orb i 151) 384 480 (by decide +kernel)
theorem orb_151_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 151 = true :=
  VSym.of_range' (f := fun i => d.orb i 151) 480 576 (by decide +kernel)
theorem orb_151_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 151 = true :=
  VSym.of_range' (f := fun i => d.orb i 151) 576 672 (by decide +kernel)
theorem orb_151_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 151 = true :=
  VSym.of_range' (f := fun i => d.orb i 151) 672 687 (by decide +kernel)
theorem orb_152_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 152 = true :=
  VSym.of_range' (f := fun i => d.orb i 152) 0 96 (by decide +kernel)
theorem orb_152_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 152 = true :=
  VSym.of_range' (f := fun i => d.orb i 152) 96 192 (by decide +kernel)
theorem orb_152_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 152 = true :=
  VSym.of_range' (f := fun i => d.orb i 152) 192 288 (by decide +kernel)
theorem orb_152_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 152 = true :=
  VSym.of_range' (f := fun i => d.orb i 152) 288 384 (by decide +kernel)
theorem orb_152_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 152 = true :=
  VSym.of_range' (f := fun i => d.orb i 152) 384 480 (by decide +kernel)
theorem orb_152_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 152 = true :=
  VSym.of_range' (f := fun i => d.orb i 152) 480 576 (by decide +kernel)
theorem orb_152_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 152 = true :=
  VSym.of_range' (f := fun i => d.orb i 152) 576 672 (by decide +kernel)
theorem orb_152_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 152 = true :=
  VSym.of_range' (f := fun i => d.orb i 152) 672 687 (by decide +kernel)
end VSym7
