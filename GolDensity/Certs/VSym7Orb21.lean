import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 189..197. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_189_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 189 = true :=
  VSym.of_range' (f := fun i => d.orb i 189) 0 96 (by decide +kernel)
theorem orb_189_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 189 = true :=
  VSym.of_range' (f := fun i => d.orb i 189) 96 192 (by decide +kernel)
theorem orb_189_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 189 = true :=
  VSym.of_range' (f := fun i => d.orb i 189) 192 288 (by decide +kernel)
theorem orb_189_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 189 = true :=
  VSym.of_range' (f := fun i => d.orb i 189) 288 384 (by decide +kernel)
theorem orb_189_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 189 = true :=
  VSym.of_range' (f := fun i => d.orb i 189) 384 480 (by decide +kernel)
theorem orb_189_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 189 = true :=
  VSym.of_range' (f := fun i => d.orb i 189) 480 576 (by decide +kernel)
theorem orb_189_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 189 = true :=
  VSym.of_range' (f := fun i => d.orb i 189) 576 672 (by decide +kernel)
theorem orb_189_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 189 = true :=
  VSym.of_range' (f := fun i => d.orb i 189) 672 687 (by decide +kernel)
theorem orb_190_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 190 = true :=
  VSym.of_range' (f := fun i => d.orb i 190) 0 96 (by decide +kernel)
theorem orb_190_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 190 = true :=
  VSym.of_range' (f := fun i => d.orb i 190) 96 192 (by decide +kernel)
theorem orb_190_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 190 = true :=
  VSym.of_range' (f := fun i => d.orb i 190) 192 288 (by decide +kernel)
theorem orb_190_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 190 = true :=
  VSym.of_range' (f := fun i => d.orb i 190) 288 384 (by decide +kernel)
theorem orb_190_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 190 = true :=
  VSym.of_range' (f := fun i => d.orb i 190) 384 480 (by decide +kernel)
theorem orb_190_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 190 = true :=
  VSym.of_range' (f := fun i => d.orb i 190) 480 576 (by decide +kernel)
theorem orb_190_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 190 = true :=
  VSym.of_range' (f := fun i => d.orb i 190) 576 672 (by decide +kernel)
theorem orb_190_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 190 = true :=
  VSym.of_range' (f := fun i => d.orb i 190) 672 687 (by decide +kernel)
theorem orb_191_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 191 = true :=
  VSym.of_range' (f := fun i => d.orb i 191) 0 96 (by decide +kernel)
theorem orb_191_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 191 = true :=
  VSym.of_range' (f := fun i => d.orb i 191) 96 192 (by decide +kernel)
theorem orb_191_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 191 = true :=
  VSym.of_range' (f := fun i => d.orb i 191) 192 288 (by decide +kernel)
theorem orb_191_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 191 = true :=
  VSym.of_range' (f := fun i => d.orb i 191) 288 384 (by decide +kernel)
theorem orb_191_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 191 = true :=
  VSym.of_range' (f := fun i => d.orb i 191) 384 480 (by decide +kernel)
theorem orb_191_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 191 = true :=
  VSym.of_range' (f := fun i => d.orb i 191) 480 576 (by decide +kernel)
theorem orb_191_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 191 = true :=
  VSym.of_range' (f := fun i => d.orb i 191) 576 672 (by decide +kernel)
theorem orb_191_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 191 = true :=
  VSym.of_range' (f := fun i => d.orb i 191) 672 687 (by decide +kernel)
theorem orb_192_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 192 = true :=
  VSym.of_range' (f := fun i => d.orb i 192) 0 96 (by decide +kernel)
theorem orb_192_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 192 = true :=
  VSym.of_range' (f := fun i => d.orb i 192) 96 192 (by decide +kernel)
theorem orb_192_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 192 = true :=
  VSym.of_range' (f := fun i => d.orb i 192) 192 288 (by decide +kernel)
theorem orb_192_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 192 = true :=
  VSym.of_range' (f := fun i => d.orb i 192) 288 384 (by decide +kernel)
theorem orb_192_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 192 = true :=
  VSym.of_range' (f := fun i => d.orb i 192) 384 480 (by decide +kernel)
theorem orb_192_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 192 = true :=
  VSym.of_range' (f := fun i => d.orb i 192) 480 576 (by decide +kernel)
theorem orb_192_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 192 = true :=
  VSym.of_range' (f := fun i => d.orb i 192) 576 672 (by decide +kernel)
theorem orb_192_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 192 = true :=
  VSym.of_range' (f := fun i => d.orb i 192) 672 687 (by decide +kernel)
theorem orb_193_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 193 = true :=
  VSym.of_range' (f := fun i => d.orb i 193) 0 96 (by decide +kernel)
theorem orb_193_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 193 = true :=
  VSym.of_range' (f := fun i => d.orb i 193) 96 192 (by decide +kernel)
theorem orb_193_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 193 = true :=
  VSym.of_range' (f := fun i => d.orb i 193) 192 288 (by decide +kernel)
theorem orb_193_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 193 = true :=
  VSym.of_range' (f := fun i => d.orb i 193) 288 384 (by decide +kernel)
theorem orb_193_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 193 = true :=
  VSym.of_range' (f := fun i => d.orb i 193) 384 480 (by decide +kernel)
theorem orb_193_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 193 = true :=
  VSym.of_range' (f := fun i => d.orb i 193) 480 576 (by decide +kernel)
theorem orb_193_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 193 = true :=
  VSym.of_range' (f := fun i => d.orb i 193) 576 672 (by decide +kernel)
theorem orb_193_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 193 = true :=
  VSym.of_range' (f := fun i => d.orb i 193) 672 687 (by decide +kernel)
theorem orb_194_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 194 = true :=
  VSym.of_range' (f := fun i => d.orb i 194) 0 96 (by decide +kernel)
theorem orb_194_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 194 = true :=
  VSym.of_range' (f := fun i => d.orb i 194) 96 192 (by decide +kernel)
theorem orb_194_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 194 = true :=
  VSym.of_range' (f := fun i => d.orb i 194) 192 288 (by decide +kernel)
theorem orb_194_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 194 = true :=
  VSym.of_range' (f := fun i => d.orb i 194) 288 384 (by decide +kernel)
theorem orb_194_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 194 = true :=
  VSym.of_range' (f := fun i => d.orb i 194) 384 480 (by decide +kernel)
theorem orb_194_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 194 = true :=
  VSym.of_range' (f := fun i => d.orb i 194) 480 576 (by decide +kernel)
theorem orb_194_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 194 = true :=
  VSym.of_range' (f := fun i => d.orb i 194) 576 672 (by decide +kernel)
theorem orb_194_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 194 = true :=
  VSym.of_range' (f := fun i => d.orb i 194) 672 687 (by decide +kernel)
theorem orb_195_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 195 = true :=
  VSym.of_range' (f := fun i => d.orb i 195) 0 96 (by decide +kernel)
theorem orb_195_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 195 = true :=
  VSym.of_range' (f := fun i => d.orb i 195) 96 192 (by decide +kernel)
theorem orb_195_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 195 = true :=
  VSym.of_range' (f := fun i => d.orb i 195) 192 288 (by decide +kernel)
theorem orb_195_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 195 = true :=
  VSym.of_range' (f := fun i => d.orb i 195) 288 384 (by decide +kernel)
theorem orb_195_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 195 = true :=
  VSym.of_range' (f := fun i => d.orb i 195) 384 480 (by decide +kernel)
theorem orb_195_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 195 = true :=
  VSym.of_range' (f := fun i => d.orb i 195) 480 576 (by decide +kernel)
theorem orb_195_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 195 = true :=
  VSym.of_range' (f := fun i => d.orb i 195) 576 672 (by decide +kernel)
theorem orb_195_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 195 = true :=
  VSym.of_range' (f := fun i => d.orb i 195) 672 687 (by decide +kernel)
theorem orb_196_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 196 = true :=
  VSym.of_range' (f := fun i => d.orb i 196) 0 96 (by decide +kernel)
theorem orb_196_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 196 = true :=
  VSym.of_range' (f := fun i => d.orb i 196) 96 192 (by decide +kernel)
theorem orb_196_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 196 = true :=
  VSym.of_range' (f := fun i => d.orb i 196) 192 288 (by decide +kernel)
theorem orb_196_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 196 = true :=
  VSym.of_range' (f := fun i => d.orb i 196) 288 384 (by decide +kernel)
theorem orb_196_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 196 = true :=
  VSym.of_range' (f := fun i => d.orb i 196) 384 480 (by decide +kernel)
theorem orb_196_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 196 = true :=
  VSym.of_range' (f := fun i => d.orb i 196) 480 576 (by decide +kernel)
theorem orb_196_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 196 = true :=
  VSym.of_range' (f := fun i => d.orb i 196) 576 672 (by decide +kernel)
theorem orb_196_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 196 = true :=
  VSym.of_range' (f := fun i => d.orb i 196) 672 687 (by decide +kernel)
theorem orb_197_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 197 = true :=
  VSym.of_range' (f := fun i => d.orb i 197) 0 96 (by decide +kernel)
theorem orb_197_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 197 = true :=
  VSym.of_range' (f := fun i => d.orb i 197) 96 192 (by decide +kernel)
theorem orb_197_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 197 = true :=
  VSym.of_range' (f := fun i => d.orb i 197) 192 288 (by decide +kernel)
theorem orb_197_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 197 = true :=
  VSym.of_range' (f := fun i => d.orb i 197) 288 384 (by decide +kernel)
theorem orb_197_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 197 = true :=
  VSym.of_range' (f := fun i => d.orb i 197) 384 480 (by decide +kernel)
theorem orb_197_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 197 = true :=
  VSym.of_range' (f := fun i => d.orb i 197) 480 576 (by decide +kernel)
theorem orb_197_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 197 = true :=
  VSym.of_range' (f := fun i => d.orb i 197) 576 672 (by decide +kernel)
theorem orb_197_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 197 = true :=
  VSym.of_range' (f := fun i => d.orb i 197) 672 687 (by decide +kernel)
end VSym7
