import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 324..332. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_324_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 324 = true :=
  VSym.of_range' (f := fun i => d.orb i 324) 0 96 (by decide +kernel)
theorem orb_324_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 324 = true :=
  VSym.of_range' (f := fun i => d.orb i 324) 96 192 (by decide +kernel)
theorem orb_324_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 324 = true :=
  VSym.of_range' (f := fun i => d.orb i 324) 192 288 (by decide +kernel)
theorem orb_324_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 324 = true :=
  VSym.of_range' (f := fun i => d.orb i 324) 288 384 (by decide +kernel)
theorem orb_324_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 324 = true :=
  VSym.of_range' (f := fun i => d.orb i 324) 384 480 (by decide +kernel)
theorem orb_324_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 324 = true :=
  VSym.of_range' (f := fun i => d.orb i 324) 480 576 (by decide +kernel)
theorem orb_324_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 324 = true :=
  VSym.of_range' (f := fun i => d.orb i 324) 576 672 (by decide +kernel)
theorem orb_324_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 324 = true :=
  VSym.of_range' (f := fun i => d.orb i 324) 672 687 (by decide +kernel)
theorem orb_325_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 325 = true :=
  VSym.of_range' (f := fun i => d.orb i 325) 0 96 (by decide +kernel)
theorem orb_325_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 325 = true :=
  VSym.of_range' (f := fun i => d.orb i 325) 96 192 (by decide +kernel)
theorem orb_325_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 325 = true :=
  VSym.of_range' (f := fun i => d.orb i 325) 192 288 (by decide +kernel)
theorem orb_325_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 325 = true :=
  VSym.of_range' (f := fun i => d.orb i 325) 288 384 (by decide +kernel)
theorem orb_325_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 325 = true :=
  VSym.of_range' (f := fun i => d.orb i 325) 384 480 (by decide +kernel)
theorem orb_325_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 325 = true :=
  VSym.of_range' (f := fun i => d.orb i 325) 480 576 (by decide +kernel)
theorem orb_325_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 325 = true :=
  VSym.of_range' (f := fun i => d.orb i 325) 576 672 (by decide +kernel)
theorem orb_325_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 325 = true :=
  VSym.of_range' (f := fun i => d.orb i 325) 672 687 (by decide +kernel)
theorem orb_326_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 326 = true :=
  VSym.of_range' (f := fun i => d.orb i 326) 0 96 (by decide +kernel)
theorem orb_326_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 326 = true :=
  VSym.of_range' (f := fun i => d.orb i 326) 96 192 (by decide +kernel)
theorem orb_326_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 326 = true :=
  VSym.of_range' (f := fun i => d.orb i 326) 192 288 (by decide +kernel)
theorem orb_326_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 326 = true :=
  VSym.of_range' (f := fun i => d.orb i 326) 288 384 (by decide +kernel)
theorem orb_326_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 326 = true :=
  VSym.of_range' (f := fun i => d.orb i 326) 384 480 (by decide +kernel)
theorem orb_326_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 326 = true :=
  VSym.of_range' (f := fun i => d.orb i 326) 480 576 (by decide +kernel)
theorem orb_326_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 326 = true :=
  VSym.of_range' (f := fun i => d.orb i 326) 576 672 (by decide +kernel)
theorem orb_326_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 326 = true :=
  VSym.of_range' (f := fun i => d.orb i 326) 672 687 (by decide +kernel)
theorem orb_327_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 327 = true :=
  VSym.of_range' (f := fun i => d.orb i 327) 0 96 (by decide +kernel)
theorem orb_327_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 327 = true :=
  VSym.of_range' (f := fun i => d.orb i 327) 96 192 (by decide +kernel)
theorem orb_327_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 327 = true :=
  VSym.of_range' (f := fun i => d.orb i 327) 192 288 (by decide +kernel)
theorem orb_327_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 327 = true :=
  VSym.of_range' (f := fun i => d.orb i 327) 288 384 (by decide +kernel)
theorem orb_327_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 327 = true :=
  VSym.of_range' (f := fun i => d.orb i 327) 384 480 (by decide +kernel)
theorem orb_327_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 327 = true :=
  VSym.of_range' (f := fun i => d.orb i 327) 480 576 (by decide +kernel)
theorem orb_327_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 327 = true :=
  VSym.of_range' (f := fun i => d.orb i 327) 576 672 (by decide +kernel)
theorem orb_327_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 327 = true :=
  VSym.of_range' (f := fun i => d.orb i 327) 672 687 (by decide +kernel)
theorem orb_328_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 328 = true :=
  VSym.of_range' (f := fun i => d.orb i 328) 0 96 (by decide +kernel)
theorem orb_328_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 328 = true :=
  VSym.of_range' (f := fun i => d.orb i 328) 96 192 (by decide +kernel)
theorem orb_328_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 328 = true :=
  VSym.of_range' (f := fun i => d.orb i 328) 192 288 (by decide +kernel)
theorem orb_328_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 328 = true :=
  VSym.of_range' (f := fun i => d.orb i 328) 288 384 (by decide +kernel)
theorem orb_328_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 328 = true :=
  VSym.of_range' (f := fun i => d.orb i 328) 384 480 (by decide +kernel)
theorem orb_328_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 328 = true :=
  VSym.of_range' (f := fun i => d.orb i 328) 480 576 (by decide +kernel)
theorem orb_328_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 328 = true :=
  VSym.of_range' (f := fun i => d.orb i 328) 576 672 (by decide +kernel)
theorem orb_328_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 328 = true :=
  VSym.of_range' (f := fun i => d.orb i 328) 672 687 (by decide +kernel)
theorem orb_329_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 329 = true :=
  VSym.of_range' (f := fun i => d.orb i 329) 0 96 (by decide +kernel)
theorem orb_329_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 329 = true :=
  VSym.of_range' (f := fun i => d.orb i 329) 96 192 (by decide +kernel)
theorem orb_329_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 329 = true :=
  VSym.of_range' (f := fun i => d.orb i 329) 192 288 (by decide +kernel)
theorem orb_329_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 329 = true :=
  VSym.of_range' (f := fun i => d.orb i 329) 288 384 (by decide +kernel)
theorem orb_329_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 329 = true :=
  VSym.of_range' (f := fun i => d.orb i 329) 384 480 (by decide +kernel)
theorem orb_329_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 329 = true :=
  VSym.of_range' (f := fun i => d.orb i 329) 480 576 (by decide +kernel)
theorem orb_329_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 329 = true :=
  VSym.of_range' (f := fun i => d.orb i 329) 576 672 (by decide +kernel)
theorem orb_329_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 329 = true :=
  VSym.of_range' (f := fun i => d.orb i 329) 672 687 (by decide +kernel)
theorem orb_330_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 330 = true :=
  VSym.of_range' (f := fun i => d.orb i 330) 0 96 (by decide +kernel)
theorem orb_330_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 330 = true :=
  VSym.of_range' (f := fun i => d.orb i 330) 96 192 (by decide +kernel)
theorem orb_330_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 330 = true :=
  VSym.of_range' (f := fun i => d.orb i 330) 192 288 (by decide +kernel)
theorem orb_330_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 330 = true :=
  VSym.of_range' (f := fun i => d.orb i 330) 288 384 (by decide +kernel)
theorem orb_330_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 330 = true :=
  VSym.of_range' (f := fun i => d.orb i 330) 384 480 (by decide +kernel)
theorem orb_330_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 330 = true :=
  VSym.of_range' (f := fun i => d.orb i 330) 480 576 (by decide +kernel)
theorem orb_330_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 330 = true :=
  VSym.of_range' (f := fun i => d.orb i 330) 576 672 (by decide +kernel)
theorem orb_330_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 330 = true :=
  VSym.of_range' (f := fun i => d.orb i 330) 672 687 (by decide +kernel)
theorem orb_331_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 331 = true :=
  VSym.of_range' (f := fun i => d.orb i 331) 0 96 (by decide +kernel)
theorem orb_331_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 331 = true :=
  VSym.of_range' (f := fun i => d.orb i 331) 96 192 (by decide +kernel)
theorem orb_331_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 331 = true :=
  VSym.of_range' (f := fun i => d.orb i 331) 192 288 (by decide +kernel)
theorem orb_331_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 331 = true :=
  VSym.of_range' (f := fun i => d.orb i 331) 288 384 (by decide +kernel)
theorem orb_331_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 331 = true :=
  VSym.of_range' (f := fun i => d.orb i 331) 384 480 (by decide +kernel)
theorem orb_331_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 331 = true :=
  VSym.of_range' (f := fun i => d.orb i 331) 480 576 (by decide +kernel)
theorem orb_331_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 331 = true :=
  VSym.of_range' (f := fun i => d.orb i 331) 576 672 (by decide +kernel)
theorem orb_331_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 331 = true :=
  VSym.of_range' (f := fun i => d.orb i 331) 672 687 (by decide +kernel)
theorem orb_332_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 332 = true :=
  VSym.of_range' (f := fun i => d.orb i 332) 0 96 (by decide +kernel)
theorem orb_332_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 332 = true :=
  VSym.of_range' (f := fun i => d.orb i 332) 96 192 (by decide +kernel)
theorem orb_332_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 332 = true :=
  VSym.of_range' (f := fun i => d.orb i 332) 192 288 (by decide +kernel)
theorem orb_332_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 332 = true :=
  VSym.of_range' (f := fun i => d.orb i 332) 288 384 (by decide +kernel)
theorem orb_332_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 332 = true :=
  VSym.of_range' (f := fun i => d.orb i 332) 384 480 (by decide +kernel)
theorem orb_332_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 332 = true :=
  VSym.of_range' (f := fun i => d.orb i 332) 480 576 (by decide +kernel)
theorem orb_332_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 332 = true :=
  VSym.of_range' (f := fun i => d.orb i 332) 576 672 (by decide +kernel)
theorem orb_332_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 332 = true :=
  VSym.of_range' (f := fun i => d.orb i 332) 672 687 (by decide +kernel)
end VSym7
