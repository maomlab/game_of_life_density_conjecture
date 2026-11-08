import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 216..224. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_216_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 216 = true :=
  VSym.of_range' (f := fun i => d.orb i 216) 0 96 (by decide +kernel)
theorem orb_216_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 216 = true :=
  VSym.of_range' (f := fun i => d.orb i 216) 96 192 (by decide +kernel)
theorem orb_216_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 216 = true :=
  VSym.of_range' (f := fun i => d.orb i 216) 192 288 (by decide +kernel)
theorem orb_216_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 216 = true :=
  VSym.of_range' (f := fun i => d.orb i 216) 288 384 (by decide +kernel)
theorem orb_216_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 216 = true :=
  VSym.of_range' (f := fun i => d.orb i 216) 384 480 (by decide +kernel)
theorem orb_216_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 216 = true :=
  VSym.of_range' (f := fun i => d.orb i 216) 480 576 (by decide +kernel)
theorem orb_216_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 216 = true :=
  VSym.of_range' (f := fun i => d.orb i 216) 576 672 (by decide +kernel)
theorem orb_216_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 216 = true :=
  VSym.of_range' (f := fun i => d.orb i 216) 672 687 (by decide +kernel)
theorem orb_217_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 217 = true :=
  VSym.of_range' (f := fun i => d.orb i 217) 0 96 (by decide +kernel)
theorem orb_217_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 217 = true :=
  VSym.of_range' (f := fun i => d.orb i 217) 96 192 (by decide +kernel)
theorem orb_217_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 217 = true :=
  VSym.of_range' (f := fun i => d.orb i 217) 192 288 (by decide +kernel)
theorem orb_217_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 217 = true :=
  VSym.of_range' (f := fun i => d.orb i 217) 288 384 (by decide +kernel)
theorem orb_217_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 217 = true :=
  VSym.of_range' (f := fun i => d.orb i 217) 384 480 (by decide +kernel)
theorem orb_217_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 217 = true :=
  VSym.of_range' (f := fun i => d.orb i 217) 480 576 (by decide +kernel)
theorem orb_217_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 217 = true :=
  VSym.of_range' (f := fun i => d.orb i 217) 576 672 (by decide +kernel)
theorem orb_217_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 217 = true :=
  VSym.of_range' (f := fun i => d.orb i 217) 672 687 (by decide +kernel)
theorem orb_218_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 218 = true :=
  VSym.of_range' (f := fun i => d.orb i 218) 0 96 (by decide +kernel)
theorem orb_218_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 218 = true :=
  VSym.of_range' (f := fun i => d.orb i 218) 96 192 (by decide +kernel)
theorem orb_218_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 218 = true :=
  VSym.of_range' (f := fun i => d.orb i 218) 192 288 (by decide +kernel)
theorem orb_218_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 218 = true :=
  VSym.of_range' (f := fun i => d.orb i 218) 288 384 (by decide +kernel)
theorem orb_218_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 218 = true :=
  VSym.of_range' (f := fun i => d.orb i 218) 384 480 (by decide +kernel)
theorem orb_218_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 218 = true :=
  VSym.of_range' (f := fun i => d.orb i 218) 480 576 (by decide +kernel)
theorem orb_218_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 218 = true :=
  VSym.of_range' (f := fun i => d.orb i 218) 576 672 (by decide +kernel)
theorem orb_218_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 218 = true :=
  VSym.of_range' (f := fun i => d.orb i 218) 672 687 (by decide +kernel)
theorem orb_219_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 219 = true :=
  VSym.of_range' (f := fun i => d.orb i 219) 0 96 (by decide +kernel)
theorem orb_219_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 219 = true :=
  VSym.of_range' (f := fun i => d.orb i 219) 96 192 (by decide +kernel)
theorem orb_219_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 219 = true :=
  VSym.of_range' (f := fun i => d.orb i 219) 192 288 (by decide +kernel)
theorem orb_219_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 219 = true :=
  VSym.of_range' (f := fun i => d.orb i 219) 288 384 (by decide +kernel)
theorem orb_219_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 219 = true :=
  VSym.of_range' (f := fun i => d.orb i 219) 384 480 (by decide +kernel)
theorem orb_219_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 219 = true :=
  VSym.of_range' (f := fun i => d.orb i 219) 480 576 (by decide +kernel)
theorem orb_219_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 219 = true :=
  VSym.of_range' (f := fun i => d.orb i 219) 576 672 (by decide +kernel)
theorem orb_219_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 219 = true :=
  VSym.of_range' (f := fun i => d.orb i 219) 672 687 (by decide +kernel)
theorem orb_220_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 220 = true :=
  VSym.of_range' (f := fun i => d.orb i 220) 0 96 (by decide +kernel)
theorem orb_220_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 220 = true :=
  VSym.of_range' (f := fun i => d.orb i 220) 96 192 (by decide +kernel)
theorem orb_220_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 220 = true :=
  VSym.of_range' (f := fun i => d.orb i 220) 192 288 (by decide +kernel)
theorem orb_220_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 220 = true :=
  VSym.of_range' (f := fun i => d.orb i 220) 288 384 (by decide +kernel)
theorem orb_220_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 220 = true :=
  VSym.of_range' (f := fun i => d.orb i 220) 384 480 (by decide +kernel)
theorem orb_220_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 220 = true :=
  VSym.of_range' (f := fun i => d.orb i 220) 480 576 (by decide +kernel)
theorem orb_220_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 220 = true :=
  VSym.of_range' (f := fun i => d.orb i 220) 576 672 (by decide +kernel)
theorem orb_220_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 220 = true :=
  VSym.of_range' (f := fun i => d.orb i 220) 672 687 (by decide +kernel)
theorem orb_221_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 221 = true :=
  VSym.of_range' (f := fun i => d.orb i 221) 0 96 (by decide +kernel)
theorem orb_221_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 221 = true :=
  VSym.of_range' (f := fun i => d.orb i 221) 96 192 (by decide +kernel)
theorem orb_221_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 221 = true :=
  VSym.of_range' (f := fun i => d.orb i 221) 192 288 (by decide +kernel)
theorem orb_221_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 221 = true :=
  VSym.of_range' (f := fun i => d.orb i 221) 288 384 (by decide +kernel)
theorem orb_221_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 221 = true :=
  VSym.of_range' (f := fun i => d.orb i 221) 384 480 (by decide +kernel)
theorem orb_221_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 221 = true :=
  VSym.of_range' (f := fun i => d.orb i 221) 480 576 (by decide +kernel)
theorem orb_221_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 221 = true :=
  VSym.of_range' (f := fun i => d.orb i 221) 576 672 (by decide +kernel)
theorem orb_221_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 221 = true :=
  VSym.of_range' (f := fun i => d.orb i 221) 672 687 (by decide +kernel)
theorem orb_222_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 222 = true :=
  VSym.of_range' (f := fun i => d.orb i 222) 0 96 (by decide +kernel)
theorem orb_222_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 222 = true :=
  VSym.of_range' (f := fun i => d.orb i 222) 96 192 (by decide +kernel)
theorem orb_222_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 222 = true :=
  VSym.of_range' (f := fun i => d.orb i 222) 192 288 (by decide +kernel)
theorem orb_222_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 222 = true :=
  VSym.of_range' (f := fun i => d.orb i 222) 288 384 (by decide +kernel)
theorem orb_222_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 222 = true :=
  VSym.of_range' (f := fun i => d.orb i 222) 384 480 (by decide +kernel)
theorem orb_222_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 222 = true :=
  VSym.of_range' (f := fun i => d.orb i 222) 480 576 (by decide +kernel)
theorem orb_222_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 222 = true :=
  VSym.of_range' (f := fun i => d.orb i 222) 576 672 (by decide +kernel)
theorem orb_222_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 222 = true :=
  VSym.of_range' (f := fun i => d.orb i 222) 672 687 (by decide +kernel)
theorem orb_223_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 223 = true :=
  VSym.of_range' (f := fun i => d.orb i 223) 0 96 (by decide +kernel)
theorem orb_223_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 223 = true :=
  VSym.of_range' (f := fun i => d.orb i 223) 96 192 (by decide +kernel)
theorem orb_223_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 223 = true :=
  VSym.of_range' (f := fun i => d.orb i 223) 192 288 (by decide +kernel)
theorem orb_223_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 223 = true :=
  VSym.of_range' (f := fun i => d.orb i 223) 288 384 (by decide +kernel)
theorem orb_223_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 223 = true :=
  VSym.of_range' (f := fun i => d.orb i 223) 384 480 (by decide +kernel)
theorem orb_223_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 223 = true :=
  VSym.of_range' (f := fun i => d.orb i 223) 480 576 (by decide +kernel)
theorem orb_223_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 223 = true :=
  VSym.of_range' (f := fun i => d.orb i 223) 576 672 (by decide +kernel)
theorem orb_223_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 223 = true :=
  VSym.of_range' (f := fun i => d.orb i 223) 672 687 (by decide +kernel)
theorem orb_224_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 224 = true :=
  VSym.of_range' (f := fun i => d.orb i 224) 0 96 (by decide +kernel)
theorem orb_224_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 224 = true :=
  VSym.of_range' (f := fun i => d.orb i 224) 96 192 (by decide +kernel)
theorem orb_224_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 224 = true :=
  VSym.of_range' (f := fun i => d.orb i 224) 192 288 (by decide +kernel)
theorem orb_224_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 224 = true :=
  VSym.of_range' (f := fun i => d.orb i 224) 288 384 (by decide +kernel)
theorem orb_224_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 224 = true :=
  VSym.of_range' (f := fun i => d.orb i 224) 384 480 (by decide +kernel)
theorem orb_224_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 224 = true :=
  VSym.of_range' (f := fun i => d.orb i 224) 480 576 (by decide +kernel)
theorem orb_224_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 224 = true :=
  VSym.of_range' (f := fun i => d.orb i 224) 576 672 (by decide +kernel)
theorem orb_224_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 224 = true :=
  VSym.of_range' (f := fun i => d.orb i 224) 672 687 (by decide +kernel)
end VSym7
