import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 198..206. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_198_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 198 = true :=
  VSym.of_range' (f := fun i => d.orb i 198) 0 96 (by decide +kernel)
theorem orb_198_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 198 = true :=
  VSym.of_range' (f := fun i => d.orb i 198) 96 192 (by decide +kernel)
theorem orb_198_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 198 = true :=
  VSym.of_range' (f := fun i => d.orb i 198) 192 288 (by decide +kernel)
theorem orb_198_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 198 = true :=
  VSym.of_range' (f := fun i => d.orb i 198) 288 384 (by decide +kernel)
theorem orb_198_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 198 = true :=
  VSym.of_range' (f := fun i => d.orb i 198) 384 480 (by decide +kernel)
theorem orb_198_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 198 = true :=
  VSym.of_range' (f := fun i => d.orb i 198) 480 576 (by decide +kernel)
theorem orb_198_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 198 = true :=
  VSym.of_range' (f := fun i => d.orb i 198) 576 672 (by decide +kernel)
theorem orb_198_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 198 = true :=
  VSym.of_range' (f := fun i => d.orb i 198) 672 687 (by decide +kernel)
theorem orb_199_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 199 = true :=
  VSym.of_range' (f := fun i => d.orb i 199) 0 96 (by decide +kernel)
theorem orb_199_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 199 = true :=
  VSym.of_range' (f := fun i => d.orb i 199) 96 192 (by decide +kernel)
theorem orb_199_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 199 = true :=
  VSym.of_range' (f := fun i => d.orb i 199) 192 288 (by decide +kernel)
theorem orb_199_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 199 = true :=
  VSym.of_range' (f := fun i => d.orb i 199) 288 384 (by decide +kernel)
theorem orb_199_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 199 = true :=
  VSym.of_range' (f := fun i => d.orb i 199) 384 480 (by decide +kernel)
theorem orb_199_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 199 = true :=
  VSym.of_range' (f := fun i => d.orb i 199) 480 576 (by decide +kernel)
theorem orb_199_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 199 = true :=
  VSym.of_range' (f := fun i => d.orb i 199) 576 672 (by decide +kernel)
theorem orb_199_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 199 = true :=
  VSym.of_range' (f := fun i => d.orb i 199) 672 687 (by decide +kernel)
theorem orb_200_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 200 = true :=
  VSym.of_range' (f := fun i => d.orb i 200) 0 96 (by decide +kernel)
theorem orb_200_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 200 = true :=
  VSym.of_range' (f := fun i => d.orb i 200) 96 192 (by decide +kernel)
theorem orb_200_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 200 = true :=
  VSym.of_range' (f := fun i => d.orb i 200) 192 288 (by decide +kernel)
theorem orb_200_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 200 = true :=
  VSym.of_range' (f := fun i => d.orb i 200) 288 384 (by decide +kernel)
theorem orb_200_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 200 = true :=
  VSym.of_range' (f := fun i => d.orb i 200) 384 480 (by decide +kernel)
theorem orb_200_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 200 = true :=
  VSym.of_range' (f := fun i => d.orb i 200) 480 576 (by decide +kernel)
theorem orb_200_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 200 = true :=
  VSym.of_range' (f := fun i => d.orb i 200) 576 672 (by decide +kernel)
theorem orb_200_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 200 = true :=
  VSym.of_range' (f := fun i => d.orb i 200) 672 687 (by decide +kernel)
theorem orb_201_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 201 = true :=
  VSym.of_range' (f := fun i => d.orb i 201) 0 96 (by decide +kernel)
theorem orb_201_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 201 = true :=
  VSym.of_range' (f := fun i => d.orb i 201) 96 192 (by decide +kernel)
theorem orb_201_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 201 = true :=
  VSym.of_range' (f := fun i => d.orb i 201) 192 288 (by decide +kernel)
theorem orb_201_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 201 = true :=
  VSym.of_range' (f := fun i => d.orb i 201) 288 384 (by decide +kernel)
theorem orb_201_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 201 = true :=
  VSym.of_range' (f := fun i => d.orb i 201) 384 480 (by decide +kernel)
theorem orb_201_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 201 = true :=
  VSym.of_range' (f := fun i => d.orb i 201) 480 576 (by decide +kernel)
theorem orb_201_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 201 = true :=
  VSym.of_range' (f := fun i => d.orb i 201) 576 672 (by decide +kernel)
theorem orb_201_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 201 = true :=
  VSym.of_range' (f := fun i => d.orb i 201) 672 687 (by decide +kernel)
theorem orb_202_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 202 = true :=
  VSym.of_range' (f := fun i => d.orb i 202) 0 96 (by decide +kernel)
theorem orb_202_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 202 = true :=
  VSym.of_range' (f := fun i => d.orb i 202) 96 192 (by decide +kernel)
theorem orb_202_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 202 = true :=
  VSym.of_range' (f := fun i => d.orb i 202) 192 288 (by decide +kernel)
theorem orb_202_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 202 = true :=
  VSym.of_range' (f := fun i => d.orb i 202) 288 384 (by decide +kernel)
theorem orb_202_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 202 = true :=
  VSym.of_range' (f := fun i => d.orb i 202) 384 480 (by decide +kernel)
theorem orb_202_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 202 = true :=
  VSym.of_range' (f := fun i => d.orb i 202) 480 576 (by decide +kernel)
theorem orb_202_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 202 = true :=
  VSym.of_range' (f := fun i => d.orb i 202) 576 672 (by decide +kernel)
theorem orb_202_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 202 = true :=
  VSym.of_range' (f := fun i => d.orb i 202) 672 687 (by decide +kernel)
theorem orb_203_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 203 = true :=
  VSym.of_range' (f := fun i => d.orb i 203) 0 96 (by decide +kernel)
theorem orb_203_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 203 = true :=
  VSym.of_range' (f := fun i => d.orb i 203) 96 192 (by decide +kernel)
theorem orb_203_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 203 = true :=
  VSym.of_range' (f := fun i => d.orb i 203) 192 288 (by decide +kernel)
theorem orb_203_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 203 = true :=
  VSym.of_range' (f := fun i => d.orb i 203) 288 384 (by decide +kernel)
theorem orb_203_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 203 = true :=
  VSym.of_range' (f := fun i => d.orb i 203) 384 480 (by decide +kernel)
theorem orb_203_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 203 = true :=
  VSym.of_range' (f := fun i => d.orb i 203) 480 576 (by decide +kernel)
theorem orb_203_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 203 = true :=
  VSym.of_range' (f := fun i => d.orb i 203) 576 672 (by decide +kernel)
theorem orb_203_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 203 = true :=
  VSym.of_range' (f := fun i => d.orb i 203) 672 687 (by decide +kernel)
theorem orb_204_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 204 = true :=
  VSym.of_range' (f := fun i => d.orb i 204) 0 96 (by decide +kernel)
theorem orb_204_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 204 = true :=
  VSym.of_range' (f := fun i => d.orb i 204) 96 192 (by decide +kernel)
theorem orb_204_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 204 = true :=
  VSym.of_range' (f := fun i => d.orb i 204) 192 288 (by decide +kernel)
theorem orb_204_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 204 = true :=
  VSym.of_range' (f := fun i => d.orb i 204) 288 384 (by decide +kernel)
theorem orb_204_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 204 = true :=
  VSym.of_range' (f := fun i => d.orb i 204) 384 480 (by decide +kernel)
theorem orb_204_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 204 = true :=
  VSym.of_range' (f := fun i => d.orb i 204) 480 576 (by decide +kernel)
theorem orb_204_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 204 = true :=
  VSym.of_range' (f := fun i => d.orb i 204) 576 672 (by decide +kernel)
theorem orb_204_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 204 = true :=
  VSym.of_range' (f := fun i => d.orb i 204) 672 687 (by decide +kernel)
theorem orb_205_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 205 = true :=
  VSym.of_range' (f := fun i => d.orb i 205) 0 96 (by decide +kernel)
theorem orb_205_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 205 = true :=
  VSym.of_range' (f := fun i => d.orb i 205) 96 192 (by decide +kernel)
theorem orb_205_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 205 = true :=
  VSym.of_range' (f := fun i => d.orb i 205) 192 288 (by decide +kernel)
theorem orb_205_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 205 = true :=
  VSym.of_range' (f := fun i => d.orb i 205) 288 384 (by decide +kernel)
theorem orb_205_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 205 = true :=
  VSym.of_range' (f := fun i => d.orb i 205) 384 480 (by decide +kernel)
theorem orb_205_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 205 = true :=
  VSym.of_range' (f := fun i => d.orb i 205) 480 576 (by decide +kernel)
theorem orb_205_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 205 = true :=
  VSym.of_range' (f := fun i => d.orb i 205) 576 672 (by decide +kernel)
theorem orb_205_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 205 = true :=
  VSym.of_range' (f := fun i => d.orb i 205) 672 687 (by decide +kernel)
theorem orb_206_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 206 = true :=
  VSym.of_range' (f := fun i => d.orb i 206) 0 96 (by decide +kernel)
theorem orb_206_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 206 = true :=
  VSym.of_range' (f := fun i => d.orb i 206) 96 192 (by decide +kernel)
theorem orb_206_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 206 = true :=
  VSym.of_range' (f := fun i => d.orb i 206) 192 288 (by decide +kernel)
theorem orb_206_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 206 = true :=
  VSym.of_range' (f := fun i => d.orb i 206) 288 384 (by decide +kernel)
theorem orb_206_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 206 = true :=
  VSym.of_range' (f := fun i => d.orb i 206) 384 480 (by decide +kernel)
theorem orb_206_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 206 = true :=
  VSym.of_range' (f := fun i => d.orb i 206) 480 576 (by decide +kernel)
theorem orb_206_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 206 = true :=
  VSym.of_range' (f := fun i => d.orb i 206) 576 672 (by decide +kernel)
theorem orb_206_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 206 = true :=
  VSym.of_range' (f := fun i => d.orb i 206) 672 687 (by decide +kernel)
end VSym7
