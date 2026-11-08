import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 180..188. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_180_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 180 = true :=
  VSym.of_range' (f := fun i => d.orb i 180) 0 96 (by decide +kernel)
theorem orb_180_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 180 = true :=
  VSym.of_range' (f := fun i => d.orb i 180) 96 192 (by decide +kernel)
theorem orb_180_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 180 = true :=
  VSym.of_range' (f := fun i => d.orb i 180) 192 288 (by decide +kernel)
theorem orb_180_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 180 = true :=
  VSym.of_range' (f := fun i => d.orb i 180) 288 384 (by decide +kernel)
theorem orb_180_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 180 = true :=
  VSym.of_range' (f := fun i => d.orb i 180) 384 480 (by decide +kernel)
theorem orb_180_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 180 = true :=
  VSym.of_range' (f := fun i => d.orb i 180) 480 576 (by decide +kernel)
theorem orb_180_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 180 = true :=
  VSym.of_range' (f := fun i => d.orb i 180) 576 672 (by decide +kernel)
theorem orb_180_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 180 = true :=
  VSym.of_range' (f := fun i => d.orb i 180) 672 687 (by decide +kernel)
theorem orb_181_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 181 = true :=
  VSym.of_range' (f := fun i => d.orb i 181) 0 96 (by decide +kernel)
theorem orb_181_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 181 = true :=
  VSym.of_range' (f := fun i => d.orb i 181) 96 192 (by decide +kernel)
theorem orb_181_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 181 = true :=
  VSym.of_range' (f := fun i => d.orb i 181) 192 288 (by decide +kernel)
theorem orb_181_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 181 = true :=
  VSym.of_range' (f := fun i => d.orb i 181) 288 384 (by decide +kernel)
theorem orb_181_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 181 = true :=
  VSym.of_range' (f := fun i => d.orb i 181) 384 480 (by decide +kernel)
theorem orb_181_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 181 = true :=
  VSym.of_range' (f := fun i => d.orb i 181) 480 576 (by decide +kernel)
theorem orb_181_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 181 = true :=
  VSym.of_range' (f := fun i => d.orb i 181) 576 672 (by decide +kernel)
theorem orb_181_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 181 = true :=
  VSym.of_range' (f := fun i => d.orb i 181) 672 687 (by decide +kernel)
theorem orb_182_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 182 = true :=
  VSym.of_range' (f := fun i => d.orb i 182) 0 96 (by decide +kernel)
theorem orb_182_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 182 = true :=
  VSym.of_range' (f := fun i => d.orb i 182) 96 192 (by decide +kernel)
theorem orb_182_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 182 = true :=
  VSym.of_range' (f := fun i => d.orb i 182) 192 288 (by decide +kernel)
theorem orb_182_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 182 = true :=
  VSym.of_range' (f := fun i => d.orb i 182) 288 384 (by decide +kernel)
theorem orb_182_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 182 = true :=
  VSym.of_range' (f := fun i => d.orb i 182) 384 480 (by decide +kernel)
theorem orb_182_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 182 = true :=
  VSym.of_range' (f := fun i => d.orb i 182) 480 576 (by decide +kernel)
theorem orb_182_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 182 = true :=
  VSym.of_range' (f := fun i => d.orb i 182) 576 672 (by decide +kernel)
theorem orb_182_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 182 = true :=
  VSym.of_range' (f := fun i => d.orb i 182) 672 687 (by decide +kernel)
theorem orb_183_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 183 = true :=
  VSym.of_range' (f := fun i => d.orb i 183) 0 96 (by decide +kernel)
theorem orb_183_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 183 = true :=
  VSym.of_range' (f := fun i => d.orb i 183) 96 192 (by decide +kernel)
theorem orb_183_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 183 = true :=
  VSym.of_range' (f := fun i => d.orb i 183) 192 288 (by decide +kernel)
theorem orb_183_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 183 = true :=
  VSym.of_range' (f := fun i => d.orb i 183) 288 384 (by decide +kernel)
theorem orb_183_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 183 = true :=
  VSym.of_range' (f := fun i => d.orb i 183) 384 480 (by decide +kernel)
theorem orb_183_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 183 = true :=
  VSym.of_range' (f := fun i => d.orb i 183) 480 576 (by decide +kernel)
theorem orb_183_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 183 = true :=
  VSym.of_range' (f := fun i => d.orb i 183) 576 672 (by decide +kernel)
theorem orb_183_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 183 = true :=
  VSym.of_range' (f := fun i => d.orb i 183) 672 687 (by decide +kernel)
theorem orb_184_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 184 = true :=
  VSym.of_range' (f := fun i => d.orb i 184) 0 96 (by decide +kernel)
theorem orb_184_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 184 = true :=
  VSym.of_range' (f := fun i => d.orb i 184) 96 192 (by decide +kernel)
theorem orb_184_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 184 = true :=
  VSym.of_range' (f := fun i => d.orb i 184) 192 288 (by decide +kernel)
theorem orb_184_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 184 = true :=
  VSym.of_range' (f := fun i => d.orb i 184) 288 384 (by decide +kernel)
theorem orb_184_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 184 = true :=
  VSym.of_range' (f := fun i => d.orb i 184) 384 480 (by decide +kernel)
theorem orb_184_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 184 = true :=
  VSym.of_range' (f := fun i => d.orb i 184) 480 576 (by decide +kernel)
theorem orb_184_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 184 = true :=
  VSym.of_range' (f := fun i => d.orb i 184) 576 672 (by decide +kernel)
theorem orb_184_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 184 = true :=
  VSym.of_range' (f := fun i => d.orb i 184) 672 687 (by decide +kernel)
theorem orb_185_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 185 = true :=
  VSym.of_range' (f := fun i => d.orb i 185) 0 96 (by decide +kernel)
theorem orb_185_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 185 = true :=
  VSym.of_range' (f := fun i => d.orb i 185) 96 192 (by decide +kernel)
theorem orb_185_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 185 = true :=
  VSym.of_range' (f := fun i => d.orb i 185) 192 288 (by decide +kernel)
theorem orb_185_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 185 = true :=
  VSym.of_range' (f := fun i => d.orb i 185) 288 384 (by decide +kernel)
theorem orb_185_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 185 = true :=
  VSym.of_range' (f := fun i => d.orb i 185) 384 480 (by decide +kernel)
theorem orb_185_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 185 = true :=
  VSym.of_range' (f := fun i => d.orb i 185) 480 576 (by decide +kernel)
theorem orb_185_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 185 = true :=
  VSym.of_range' (f := fun i => d.orb i 185) 576 672 (by decide +kernel)
theorem orb_185_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 185 = true :=
  VSym.of_range' (f := fun i => d.orb i 185) 672 687 (by decide +kernel)
theorem orb_186_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 186 = true :=
  VSym.of_range' (f := fun i => d.orb i 186) 0 96 (by decide +kernel)
theorem orb_186_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 186 = true :=
  VSym.of_range' (f := fun i => d.orb i 186) 96 192 (by decide +kernel)
theorem orb_186_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 186 = true :=
  VSym.of_range' (f := fun i => d.orb i 186) 192 288 (by decide +kernel)
theorem orb_186_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 186 = true :=
  VSym.of_range' (f := fun i => d.orb i 186) 288 384 (by decide +kernel)
theorem orb_186_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 186 = true :=
  VSym.of_range' (f := fun i => d.orb i 186) 384 480 (by decide +kernel)
theorem orb_186_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 186 = true :=
  VSym.of_range' (f := fun i => d.orb i 186) 480 576 (by decide +kernel)
theorem orb_186_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 186 = true :=
  VSym.of_range' (f := fun i => d.orb i 186) 576 672 (by decide +kernel)
theorem orb_186_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 186 = true :=
  VSym.of_range' (f := fun i => d.orb i 186) 672 687 (by decide +kernel)
theorem orb_187_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 187 = true :=
  VSym.of_range' (f := fun i => d.orb i 187) 0 96 (by decide +kernel)
theorem orb_187_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 187 = true :=
  VSym.of_range' (f := fun i => d.orb i 187) 96 192 (by decide +kernel)
theorem orb_187_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 187 = true :=
  VSym.of_range' (f := fun i => d.orb i 187) 192 288 (by decide +kernel)
theorem orb_187_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 187 = true :=
  VSym.of_range' (f := fun i => d.orb i 187) 288 384 (by decide +kernel)
theorem orb_187_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 187 = true :=
  VSym.of_range' (f := fun i => d.orb i 187) 384 480 (by decide +kernel)
theorem orb_187_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 187 = true :=
  VSym.of_range' (f := fun i => d.orb i 187) 480 576 (by decide +kernel)
theorem orb_187_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 187 = true :=
  VSym.of_range' (f := fun i => d.orb i 187) 576 672 (by decide +kernel)
theorem orb_187_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 187 = true :=
  VSym.of_range' (f := fun i => d.orb i 187) 672 687 (by decide +kernel)
theorem orb_188_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 188 = true :=
  VSym.of_range' (f := fun i => d.orb i 188) 0 96 (by decide +kernel)
theorem orb_188_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 188 = true :=
  VSym.of_range' (f := fun i => d.orb i 188) 96 192 (by decide +kernel)
theorem orb_188_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 188 = true :=
  VSym.of_range' (f := fun i => d.orb i 188) 192 288 (by decide +kernel)
theorem orb_188_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 188 = true :=
  VSym.of_range' (f := fun i => d.orb i 188) 288 384 (by decide +kernel)
theorem orb_188_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 188 = true :=
  VSym.of_range' (f := fun i => d.orb i 188) 384 480 (by decide +kernel)
theorem orb_188_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 188 = true :=
  VSym.of_range' (f := fun i => d.orb i 188) 480 576 (by decide +kernel)
theorem orb_188_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 188 = true :=
  VSym.of_range' (f := fun i => d.orb i 188) 576 672 (by decide +kernel)
theorem orb_188_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 188 = true :=
  VSym.of_range' (f := fun i => d.orb i 188) 672 687 (by decide +kernel)
end VSym7
