import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 243..251. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_243_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 243 = true :=
  VSym.of_range' (f := fun i => d.orb i 243) 0 96 (by decide +kernel)
theorem orb_243_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 243 = true :=
  VSym.of_range' (f := fun i => d.orb i 243) 96 192 (by decide +kernel)
theorem orb_243_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 243 = true :=
  VSym.of_range' (f := fun i => d.orb i 243) 192 288 (by decide +kernel)
theorem orb_243_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 243 = true :=
  VSym.of_range' (f := fun i => d.orb i 243) 288 384 (by decide +kernel)
theorem orb_243_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 243 = true :=
  VSym.of_range' (f := fun i => d.orb i 243) 384 480 (by decide +kernel)
theorem orb_243_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 243 = true :=
  VSym.of_range' (f := fun i => d.orb i 243) 480 576 (by decide +kernel)
theorem orb_243_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 243 = true :=
  VSym.of_range' (f := fun i => d.orb i 243) 576 672 (by decide +kernel)
theorem orb_243_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 243 = true :=
  VSym.of_range' (f := fun i => d.orb i 243) 672 687 (by decide +kernel)
theorem orb_244_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 244 = true :=
  VSym.of_range' (f := fun i => d.orb i 244) 0 96 (by decide +kernel)
theorem orb_244_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 244 = true :=
  VSym.of_range' (f := fun i => d.orb i 244) 96 192 (by decide +kernel)
theorem orb_244_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 244 = true :=
  VSym.of_range' (f := fun i => d.orb i 244) 192 288 (by decide +kernel)
theorem orb_244_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 244 = true :=
  VSym.of_range' (f := fun i => d.orb i 244) 288 384 (by decide +kernel)
theorem orb_244_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 244 = true :=
  VSym.of_range' (f := fun i => d.orb i 244) 384 480 (by decide +kernel)
theorem orb_244_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 244 = true :=
  VSym.of_range' (f := fun i => d.orb i 244) 480 576 (by decide +kernel)
theorem orb_244_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 244 = true :=
  VSym.of_range' (f := fun i => d.orb i 244) 576 672 (by decide +kernel)
theorem orb_244_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 244 = true :=
  VSym.of_range' (f := fun i => d.orb i 244) 672 687 (by decide +kernel)
theorem orb_245_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 245 = true :=
  VSym.of_range' (f := fun i => d.orb i 245) 0 96 (by decide +kernel)
theorem orb_245_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 245 = true :=
  VSym.of_range' (f := fun i => d.orb i 245) 96 192 (by decide +kernel)
theorem orb_245_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 245 = true :=
  VSym.of_range' (f := fun i => d.orb i 245) 192 288 (by decide +kernel)
theorem orb_245_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 245 = true :=
  VSym.of_range' (f := fun i => d.orb i 245) 288 384 (by decide +kernel)
theorem orb_245_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 245 = true :=
  VSym.of_range' (f := fun i => d.orb i 245) 384 480 (by decide +kernel)
theorem orb_245_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 245 = true :=
  VSym.of_range' (f := fun i => d.orb i 245) 480 576 (by decide +kernel)
theorem orb_245_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 245 = true :=
  VSym.of_range' (f := fun i => d.orb i 245) 576 672 (by decide +kernel)
theorem orb_245_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 245 = true :=
  VSym.of_range' (f := fun i => d.orb i 245) 672 687 (by decide +kernel)
theorem orb_246_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 246 = true :=
  VSym.of_range' (f := fun i => d.orb i 246) 0 96 (by decide +kernel)
theorem orb_246_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 246 = true :=
  VSym.of_range' (f := fun i => d.orb i 246) 96 192 (by decide +kernel)
theorem orb_246_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 246 = true :=
  VSym.of_range' (f := fun i => d.orb i 246) 192 288 (by decide +kernel)
theorem orb_246_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 246 = true :=
  VSym.of_range' (f := fun i => d.orb i 246) 288 384 (by decide +kernel)
theorem orb_246_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 246 = true :=
  VSym.of_range' (f := fun i => d.orb i 246) 384 480 (by decide +kernel)
theorem orb_246_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 246 = true :=
  VSym.of_range' (f := fun i => d.orb i 246) 480 576 (by decide +kernel)
theorem orb_246_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 246 = true :=
  VSym.of_range' (f := fun i => d.orb i 246) 576 672 (by decide +kernel)
theorem orb_246_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 246 = true :=
  VSym.of_range' (f := fun i => d.orb i 246) 672 687 (by decide +kernel)
theorem orb_247_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 247 = true :=
  VSym.of_range' (f := fun i => d.orb i 247) 0 96 (by decide +kernel)
theorem orb_247_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 247 = true :=
  VSym.of_range' (f := fun i => d.orb i 247) 96 192 (by decide +kernel)
theorem orb_247_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 247 = true :=
  VSym.of_range' (f := fun i => d.orb i 247) 192 288 (by decide +kernel)
theorem orb_247_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 247 = true :=
  VSym.of_range' (f := fun i => d.orb i 247) 288 384 (by decide +kernel)
theorem orb_247_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 247 = true :=
  VSym.of_range' (f := fun i => d.orb i 247) 384 480 (by decide +kernel)
theorem orb_247_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 247 = true :=
  VSym.of_range' (f := fun i => d.orb i 247) 480 576 (by decide +kernel)
theorem orb_247_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 247 = true :=
  VSym.of_range' (f := fun i => d.orb i 247) 576 672 (by decide +kernel)
theorem orb_247_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 247 = true :=
  VSym.of_range' (f := fun i => d.orb i 247) 672 687 (by decide +kernel)
theorem orb_248_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 248 = true :=
  VSym.of_range' (f := fun i => d.orb i 248) 0 96 (by decide +kernel)
theorem orb_248_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 248 = true :=
  VSym.of_range' (f := fun i => d.orb i 248) 96 192 (by decide +kernel)
theorem orb_248_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 248 = true :=
  VSym.of_range' (f := fun i => d.orb i 248) 192 288 (by decide +kernel)
theorem orb_248_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 248 = true :=
  VSym.of_range' (f := fun i => d.orb i 248) 288 384 (by decide +kernel)
theorem orb_248_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 248 = true :=
  VSym.of_range' (f := fun i => d.orb i 248) 384 480 (by decide +kernel)
theorem orb_248_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 248 = true :=
  VSym.of_range' (f := fun i => d.orb i 248) 480 576 (by decide +kernel)
theorem orb_248_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 248 = true :=
  VSym.of_range' (f := fun i => d.orb i 248) 576 672 (by decide +kernel)
theorem orb_248_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 248 = true :=
  VSym.of_range' (f := fun i => d.orb i 248) 672 687 (by decide +kernel)
theorem orb_249_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 249 = true :=
  VSym.of_range' (f := fun i => d.orb i 249) 0 96 (by decide +kernel)
theorem orb_249_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 249 = true :=
  VSym.of_range' (f := fun i => d.orb i 249) 96 192 (by decide +kernel)
theorem orb_249_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 249 = true :=
  VSym.of_range' (f := fun i => d.orb i 249) 192 288 (by decide +kernel)
theorem orb_249_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 249 = true :=
  VSym.of_range' (f := fun i => d.orb i 249) 288 384 (by decide +kernel)
theorem orb_249_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 249 = true :=
  VSym.of_range' (f := fun i => d.orb i 249) 384 480 (by decide +kernel)
theorem orb_249_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 249 = true :=
  VSym.of_range' (f := fun i => d.orb i 249) 480 576 (by decide +kernel)
theorem orb_249_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 249 = true :=
  VSym.of_range' (f := fun i => d.orb i 249) 576 672 (by decide +kernel)
theorem orb_249_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 249 = true :=
  VSym.of_range' (f := fun i => d.orb i 249) 672 687 (by decide +kernel)
theorem orb_250_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 250 = true :=
  VSym.of_range' (f := fun i => d.orb i 250) 0 96 (by decide +kernel)
theorem orb_250_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 250 = true :=
  VSym.of_range' (f := fun i => d.orb i 250) 96 192 (by decide +kernel)
theorem orb_250_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 250 = true :=
  VSym.of_range' (f := fun i => d.orb i 250) 192 288 (by decide +kernel)
theorem orb_250_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 250 = true :=
  VSym.of_range' (f := fun i => d.orb i 250) 288 384 (by decide +kernel)
theorem orb_250_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 250 = true :=
  VSym.of_range' (f := fun i => d.orb i 250) 384 480 (by decide +kernel)
theorem orb_250_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 250 = true :=
  VSym.of_range' (f := fun i => d.orb i 250) 480 576 (by decide +kernel)
theorem orb_250_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 250 = true :=
  VSym.of_range' (f := fun i => d.orb i 250) 576 672 (by decide +kernel)
theorem orb_250_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 250 = true :=
  VSym.of_range' (f := fun i => d.orb i 250) 672 687 (by decide +kernel)
theorem orb_251_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 251 = true :=
  VSym.of_range' (f := fun i => d.orb i 251) 0 96 (by decide +kernel)
theorem orb_251_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 251 = true :=
  VSym.of_range' (f := fun i => d.orb i 251) 96 192 (by decide +kernel)
theorem orb_251_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 251 = true :=
  VSym.of_range' (f := fun i => d.orb i 251) 192 288 (by decide +kernel)
theorem orb_251_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 251 = true :=
  VSym.of_range' (f := fun i => d.orb i 251) 288 384 (by decide +kernel)
theorem orb_251_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 251 = true :=
  VSym.of_range' (f := fun i => d.orb i 251) 384 480 (by decide +kernel)
theorem orb_251_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 251 = true :=
  VSym.of_range' (f := fun i => d.orb i 251) 480 576 (by decide +kernel)
theorem orb_251_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 251 = true :=
  VSym.of_range' (f := fun i => d.orb i 251) 576 672 (by decide +kernel)
theorem orb_251_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 251 = true :=
  VSym.of_range' (f := fun i => d.orb i 251) 672 687 (by decide +kernel)
end VSym7
