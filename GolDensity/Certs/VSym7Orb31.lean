import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 279..287. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_279_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 279 = true :=
  VSym.of_range' (f := fun i => d.orb i 279) 0 96 (by decide +kernel)
theorem orb_279_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 279 = true :=
  VSym.of_range' (f := fun i => d.orb i 279) 96 192 (by decide +kernel)
theorem orb_279_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 279 = true :=
  VSym.of_range' (f := fun i => d.orb i 279) 192 288 (by decide +kernel)
theorem orb_279_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 279 = true :=
  VSym.of_range' (f := fun i => d.orb i 279) 288 384 (by decide +kernel)
theorem orb_279_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 279 = true :=
  VSym.of_range' (f := fun i => d.orb i 279) 384 480 (by decide +kernel)
theorem orb_279_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 279 = true :=
  VSym.of_range' (f := fun i => d.orb i 279) 480 576 (by decide +kernel)
theorem orb_279_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 279 = true :=
  VSym.of_range' (f := fun i => d.orb i 279) 576 672 (by decide +kernel)
theorem orb_279_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 279 = true :=
  VSym.of_range' (f := fun i => d.orb i 279) 672 687 (by decide +kernel)
theorem orb_280_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 280 = true :=
  VSym.of_range' (f := fun i => d.orb i 280) 0 96 (by decide +kernel)
theorem orb_280_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 280 = true :=
  VSym.of_range' (f := fun i => d.orb i 280) 96 192 (by decide +kernel)
theorem orb_280_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 280 = true :=
  VSym.of_range' (f := fun i => d.orb i 280) 192 288 (by decide +kernel)
theorem orb_280_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 280 = true :=
  VSym.of_range' (f := fun i => d.orb i 280) 288 384 (by decide +kernel)
theorem orb_280_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 280 = true :=
  VSym.of_range' (f := fun i => d.orb i 280) 384 480 (by decide +kernel)
theorem orb_280_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 280 = true :=
  VSym.of_range' (f := fun i => d.orb i 280) 480 576 (by decide +kernel)
theorem orb_280_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 280 = true :=
  VSym.of_range' (f := fun i => d.orb i 280) 576 672 (by decide +kernel)
theorem orb_280_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 280 = true :=
  VSym.of_range' (f := fun i => d.orb i 280) 672 687 (by decide +kernel)
theorem orb_281_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 281 = true :=
  VSym.of_range' (f := fun i => d.orb i 281) 0 96 (by decide +kernel)
theorem orb_281_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 281 = true :=
  VSym.of_range' (f := fun i => d.orb i 281) 96 192 (by decide +kernel)
theorem orb_281_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 281 = true :=
  VSym.of_range' (f := fun i => d.orb i 281) 192 288 (by decide +kernel)
theorem orb_281_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 281 = true :=
  VSym.of_range' (f := fun i => d.orb i 281) 288 384 (by decide +kernel)
theorem orb_281_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 281 = true :=
  VSym.of_range' (f := fun i => d.orb i 281) 384 480 (by decide +kernel)
theorem orb_281_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 281 = true :=
  VSym.of_range' (f := fun i => d.orb i 281) 480 576 (by decide +kernel)
theorem orb_281_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 281 = true :=
  VSym.of_range' (f := fun i => d.orb i 281) 576 672 (by decide +kernel)
theorem orb_281_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 281 = true :=
  VSym.of_range' (f := fun i => d.orb i 281) 672 687 (by decide +kernel)
theorem orb_282_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 282 = true :=
  VSym.of_range' (f := fun i => d.orb i 282) 0 96 (by decide +kernel)
theorem orb_282_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 282 = true :=
  VSym.of_range' (f := fun i => d.orb i 282) 96 192 (by decide +kernel)
theorem orb_282_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 282 = true :=
  VSym.of_range' (f := fun i => d.orb i 282) 192 288 (by decide +kernel)
theorem orb_282_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 282 = true :=
  VSym.of_range' (f := fun i => d.orb i 282) 288 384 (by decide +kernel)
theorem orb_282_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 282 = true :=
  VSym.of_range' (f := fun i => d.orb i 282) 384 480 (by decide +kernel)
theorem orb_282_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 282 = true :=
  VSym.of_range' (f := fun i => d.orb i 282) 480 576 (by decide +kernel)
theorem orb_282_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 282 = true :=
  VSym.of_range' (f := fun i => d.orb i 282) 576 672 (by decide +kernel)
theorem orb_282_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 282 = true :=
  VSym.of_range' (f := fun i => d.orb i 282) 672 687 (by decide +kernel)
theorem orb_283_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 283 = true :=
  VSym.of_range' (f := fun i => d.orb i 283) 0 96 (by decide +kernel)
theorem orb_283_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 283 = true :=
  VSym.of_range' (f := fun i => d.orb i 283) 96 192 (by decide +kernel)
theorem orb_283_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 283 = true :=
  VSym.of_range' (f := fun i => d.orb i 283) 192 288 (by decide +kernel)
theorem orb_283_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 283 = true :=
  VSym.of_range' (f := fun i => d.orb i 283) 288 384 (by decide +kernel)
theorem orb_283_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 283 = true :=
  VSym.of_range' (f := fun i => d.orb i 283) 384 480 (by decide +kernel)
theorem orb_283_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 283 = true :=
  VSym.of_range' (f := fun i => d.orb i 283) 480 576 (by decide +kernel)
theorem orb_283_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 283 = true :=
  VSym.of_range' (f := fun i => d.orb i 283) 576 672 (by decide +kernel)
theorem orb_283_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 283 = true :=
  VSym.of_range' (f := fun i => d.orb i 283) 672 687 (by decide +kernel)
theorem orb_284_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 284 = true :=
  VSym.of_range' (f := fun i => d.orb i 284) 0 96 (by decide +kernel)
theorem orb_284_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 284 = true :=
  VSym.of_range' (f := fun i => d.orb i 284) 96 192 (by decide +kernel)
theorem orb_284_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 284 = true :=
  VSym.of_range' (f := fun i => d.orb i 284) 192 288 (by decide +kernel)
theorem orb_284_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 284 = true :=
  VSym.of_range' (f := fun i => d.orb i 284) 288 384 (by decide +kernel)
theorem orb_284_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 284 = true :=
  VSym.of_range' (f := fun i => d.orb i 284) 384 480 (by decide +kernel)
theorem orb_284_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 284 = true :=
  VSym.of_range' (f := fun i => d.orb i 284) 480 576 (by decide +kernel)
theorem orb_284_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 284 = true :=
  VSym.of_range' (f := fun i => d.orb i 284) 576 672 (by decide +kernel)
theorem orb_284_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 284 = true :=
  VSym.of_range' (f := fun i => d.orb i 284) 672 687 (by decide +kernel)
theorem orb_285_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 285 = true :=
  VSym.of_range' (f := fun i => d.orb i 285) 0 96 (by decide +kernel)
theorem orb_285_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 285 = true :=
  VSym.of_range' (f := fun i => d.orb i 285) 96 192 (by decide +kernel)
theorem orb_285_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 285 = true :=
  VSym.of_range' (f := fun i => d.orb i 285) 192 288 (by decide +kernel)
theorem orb_285_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 285 = true :=
  VSym.of_range' (f := fun i => d.orb i 285) 288 384 (by decide +kernel)
theorem orb_285_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 285 = true :=
  VSym.of_range' (f := fun i => d.orb i 285) 384 480 (by decide +kernel)
theorem orb_285_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 285 = true :=
  VSym.of_range' (f := fun i => d.orb i 285) 480 576 (by decide +kernel)
theorem orb_285_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 285 = true :=
  VSym.of_range' (f := fun i => d.orb i 285) 576 672 (by decide +kernel)
theorem orb_285_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 285 = true :=
  VSym.of_range' (f := fun i => d.orb i 285) 672 687 (by decide +kernel)
theorem orb_286_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 286 = true :=
  VSym.of_range' (f := fun i => d.orb i 286) 0 96 (by decide +kernel)
theorem orb_286_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 286 = true :=
  VSym.of_range' (f := fun i => d.orb i 286) 96 192 (by decide +kernel)
theorem orb_286_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 286 = true :=
  VSym.of_range' (f := fun i => d.orb i 286) 192 288 (by decide +kernel)
theorem orb_286_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 286 = true :=
  VSym.of_range' (f := fun i => d.orb i 286) 288 384 (by decide +kernel)
theorem orb_286_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 286 = true :=
  VSym.of_range' (f := fun i => d.orb i 286) 384 480 (by decide +kernel)
theorem orb_286_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 286 = true :=
  VSym.of_range' (f := fun i => d.orb i 286) 480 576 (by decide +kernel)
theorem orb_286_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 286 = true :=
  VSym.of_range' (f := fun i => d.orb i 286) 576 672 (by decide +kernel)
theorem orb_286_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 286 = true :=
  VSym.of_range' (f := fun i => d.orb i 286) 672 687 (by decide +kernel)
theorem orb_287_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 287 = true :=
  VSym.of_range' (f := fun i => d.orb i 287) 0 96 (by decide +kernel)
theorem orb_287_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 287 = true :=
  VSym.of_range' (f := fun i => d.orb i 287) 96 192 (by decide +kernel)
theorem orb_287_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 287 = true :=
  VSym.of_range' (f := fun i => d.orb i 287) 192 288 (by decide +kernel)
theorem orb_287_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 287 = true :=
  VSym.of_range' (f := fun i => d.orb i 287) 288 384 (by decide +kernel)
theorem orb_287_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 287 = true :=
  VSym.of_range' (f := fun i => d.orb i 287) 384 480 (by decide +kernel)
theorem orb_287_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 287 = true :=
  VSym.of_range' (f := fun i => d.orb i 287) 480 576 (by decide +kernel)
theorem orb_287_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 287 = true :=
  VSym.of_range' (f := fun i => d.orb i 287) 576 672 (by decide +kernel)
theorem orb_287_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 287 = true :=
  VSym.of_range' (f := fun i => d.orb i 287) 672 687 (by decide +kernel)
end VSym7
