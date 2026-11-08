import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 171..179. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_171_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 171 = true :=
  VSym.of_range' (f := fun i => d.orb i 171) 0 96 (by decide +kernel)
theorem orb_171_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 171 = true :=
  VSym.of_range' (f := fun i => d.orb i 171) 96 192 (by decide +kernel)
theorem orb_171_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 171 = true :=
  VSym.of_range' (f := fun i => d.orb i 171) 192 288 (by decide +kernel)
theorem orb_171_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 171 = true :=
  VSym.of_range' (f := fun i => d.orb i 171) 288 384 (by decide +kernel)
theorem orb_171_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 171 = true :=
  VSym.of_range' (f := fun i => d.orb i 171) 384 480 (by decide +kernel)
theorem orb_171_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 171 = true :=
  VSym.of_range' (f := fun i => d.orb i 171) 480 576 (by decide +kernel)
theorem orb_171_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 171 = true :=
  VSym.of_range' (f := fun i => d.orb i 171) 576 672 (by decide +kernel)
theorem orb_171_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 171 = true :=
  VSym.of_range' (f := fun i => d.orb i 171) 672 687 (by decide +kernel)
theorem orb_172_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 172 = true :=
  VSym.of_range' (f := fun i => d.orb i 172) 0 96 (by decide +kernel)
theorem orb_172_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 172 = true :=
  VSym.of_range' (f := fun i => d.orb i 172) 96 192 (by decide +kernel)
theorem orb_172_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 172 = true :=
  VSym.of_range' (f := fun i => d.orb i 172) 192 288 (by decide +kernel)
theorem orb_172_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 172 = true :=
  VSym.of_range' (f := fun i => d.orb i 172) 288 384 (by decide +kernel)
theorem orb_172_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 172 = true :=
  VSym.of_range' (f := fun i => d.orb i 172) 384 480 (by decide +kernel)
theorem orb_172_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 172 = true :=
  VSym.of_range' (f := fun i => d.orb i 172) 480 576 (by decide +kernel)
theorem orb_172_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 172 = true :=
  VSym.of_range' (f := fun i => d.orb i 172) 576 672 (by decide +kernel)
theorem orb_172_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 172 = true :=
  VSym.of_range' (f := fun i => d.orb i 172) 672 687 (by decide +kernel)
theorem orb_173_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 173 = true :=
  VSym.of_range' (f := fun i => d.orb i 173) 0 96 (by decide +kernel)
theorem orb_173_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 173 = true :=
  VSym.of_range' (f := fun i => d.orb i 173) 96 192 (by decide +kernel)
theorem orb_173_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 173 = true :=
  VSym.of_range' (f := fun i => d.orb i 173) 192 288 (by decide +kernel)
theorem orb_173_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 173 = true :=
  VSym.of_range' (f := fun i => d.orb i 173) 288 384 (by decide +kernel)
theorem orb_173_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 173 = true :=
  VSym.of_range' (f := fun i => d.orb i 173) 384 480 (by decide +kernel)
theorem orb_173_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 173 = true :=
  VSym.of_range' (f := fun i => d.orb i 173) 480 576 (by decide +kernel)
theorem orb_173_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 173 = true :=
  VSym.of_range' (f := fun i => d.orb i 173) 576 672 (by decide +kernel)
theorem orb_173_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 173 = true :=
  VSym.of_range' (f := fun i => d.orb i 173) 672 687 (by decide +kernel)
theorem orb_174_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 174 = true :=
  VSym.of_range' (f := fun i => d.orb i 174) 0 96 (by decide +kernel)
theorem orb_174_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 174 = true :=
  VSym.of_range' (f := fun i => d.orb i 174) 96 192 (by decide +kernel)
theorem orb_174_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 174 = true :=
  VSym.of_range' (f := fun i => d.orb i 174) 192 288 (by decide +kernel)
theorem orb_174_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 174 = true :=
  VSym.of_range' (f := fun i => d.orb i 174) 288 384 (by decide +kernel)
theorem orb_174_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 174 = true :=
  VSym.of_range' (f := fun i => d.orb i 174) 384 480 (by decide +kernel)
theorem orb_174_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 174 = true :=
  VSym.of_range' (f := fun i => d.orb i 174) 480 576 (by decide +kernel)
theorem orb_174_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 174 = true :=
  VSym.of_range' (f := fun i => d.orb i 174) 576 672 (by decide +kernel)
theorem orb_174_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 174 = true :=
  VSym.of_range' (f := fun i => d.orb i 174) 672 687 (by decide +kernel)
theorem orb_175_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 175 = true :=
  VSym.of_range' (f := fun i => d.orb i 175) 0 96 (by decide +kernel)
theorem orb_175_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 175 = true :=
  VSym.of_range' (f := fun i => d.orb i 175) 96 192 (by decide +kernel)
theorem orb_175_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 175 = true :=
  VSym.of_range' (f := fun i => d.orb i 175) 192 288 (by decide +kernel)
theorem orb_175_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 175 = true :=
  VSym.of_range' (f := fun i => d.orb i 175) 288 384 (by decide +kernel)
theorem orb_175_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 175 = true :=
  VSym.of_range' (f := fun i => d.orb i 175) 384 480 (by decide +kernel)
theorem orb_175_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 175 = true :=
  VSym.of_range' (f := fun i => d.orb i 175) 480 576 (by decide +kernel)
theorem orb_175_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 175 = true :=
  VSym.of_range' (f := fun i => d.orb i 175) 576 672 (by decide +kernel)
theorem orb_175_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 175 = true :=
  VSym.of_range' (f := fun i => d.orb i 175) 672 687 (by decide +kernel)
theorem orb_176_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 176 = true :=
  VSym.of_range' (f := fun i => d.orb i 176) 0 96 (by decide +kernel)
theorem orb_176_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 176 = true :=
  VSym.of_range' (f := fun i => d.orb i 176) 96 192 (by decide +kernel)
theorem orb_176_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 176 = true :=
  VSym.of_range' (f := fun i => d.orb i 176) 192 288 (by decide +kernel)
theorem orb_176_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 176 = true :=
  VSym.of_range' (f := fun i => d.orb i 176) 288 384 (by decide +kernel)
theorem orb_176_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 176 = true :=
  VSym.of_range' (f := fun i => d.orb i 176) 384 480 (by decide +kernel)
theorem orb_176_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 176 = true :=
  VSym.of_range' (f := fun i => d.orb i 176) 480 576 (by decide +kernel)
theorem orb_176_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 176 = true :=
  VSym.of_range' (f := fun i => d.orb i 176) 576 672 (by decide +kernel)
theorem orb_176_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 176 = true :=
  VSym.of_range' (f := fun i => d.orb i 176) 672 687 (by decide +kernel)
theorem orb_177_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 177 = true :=
  VSym.of_range' (f := fun i => d.orb i 177) 0 96 (by decide +kernel)
theorem orb_177_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 177 = true :=
  VSym.of_range' (f := fun i => d.orb i 177) 96 192 (by decide +kernel)
theorem orb_177_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 177 = true :=
  VSym.of_range' (f := fun i => d.orb i 177) 192 288 (by decide +kernel)
theorem orb_177_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 177 = true :=
  VSym.of_range' (f := fun i => d.orb i 177) 288 384 (by decide +kernel)
theorem orb_177_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 177 = true :=
  VSym.of_range' (f := fun i => d.orb i 177) 384 480 (by decide +kernel)
theorem orb_177_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 177 = true :=
  VSym.of_range' (f := fun i => d.orb i 177) 480 576 (by decide +kernel)
theorem orb_177_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 177 = true :=
  VSym.of_range' (f := fun i => d.orb i 177) 576 672 (by decide +kernel)
theorem orb_177_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 177 = true :=
  VSym.of_range' (f := fun i => d.orb i 177) 672 687 (by decide +kernel)
theorem orb_178_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 178 = true :=
  VSym.of_range' (f := fun i => d.orb i 178) 0 96 (by decide +kernel)
theorem orb_178_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 178 = true :=
  VSym.of_range' (f := fun i => d.orb i 178) 96 192 (by decide +kernel)
theorem orb_178_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 178 = true :=
  VSym.of_range' (f := fun i => d.orb i 178) 192 288 (by decide +kernel)
theorem orb_178_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 178 = true :=
  VSym.of_range' (f := fun i => d.orb i 178) 288 384 (by decide +kernel)
theorem orb_178_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 178 = true :=
  VSym.of_range' (f := fun i => d.orb i 178) 384 480 (by decide +kernel)
theorem orb_178_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 178 = true :=
  VSym.of_range' (f := fun i => d.orb i 178) 480 576 (by decide +kernel)
theorem orb_178_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 178 = true :=
  VSym.of_range' (f := fun i => d.orb i 178) 576 672 (by decide +kernel)
theorem orb_178_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 178 = true :=
  VSym.of_range' (f := fun i => d.orb i 178) 672 687 (by decide +kernel)
theorem orb_179_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 179 = true :=
  VSym.of_range' (f := fun i => d.orb i 179) 0 96 (by decide +kernel)
theorem orb_179_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 179 = true :=
  VSym.of_range' (f := fun i => d.orb i 179) 96 192 (by decide +kernel)
theorem orb_179_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 179 = true :=
  VSym.of_range' (f := fun i => d.orb i 179) 192 288 (by decide +kernel)
theorem orb_179_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 179 = true :=
  VSym.of_range' (f := fun i => d.orb i 179) 288 384 (by decide +kernel)
theorem orb_179_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 179 = true :=
  VSym.of_range' (f := fun i => d.orb i 179) 384 480 (by decide +kernel)
theorem orb_179_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 179 = true :=
  VSym.of_range' (f := fun i => d.orb i 179) 480 576 (by decide +kernel)
theorem orb_179_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 179 = true :=
  VSym.of_range' (f := fun i => d.orb i 179) 576 672 (by decide +kernel)
theorem orb_179_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 179 = true :=
  VSym.of_range' (f := fun i => d.orb i 179) 672 687 (by decide +kernel)
end VSym7
