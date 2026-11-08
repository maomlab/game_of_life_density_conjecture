import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 351..359. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_351_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 351 = true :=
  VSym.of_range' (f := fun i => d.orb i 351) 0 96 (by decide +kernel)
theorem orb_351_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 351 = true :=
  VSym.of_range' (f := fun i => d.orb i 351) 96 192 (by decide +kernel)
theorem orb_351_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 351 = true :=
  VSym.of_range' (f := fun i => d.orb i 351) 192 288 (by decide +kernel)
theorem orb_351_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 351 = true :=
  VSym.of_range' (f := fun i => d.orb i 351) 288 384 (by decide +kernel)
theorem orb_351_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 351 = true :=
  VSym.of_range' (f := fun i => d.orb i 351) 384 480 (by decide +kernel)
theorem orb_351_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 351 = true :=
  VSym.of_range' (f := fun i => d.orb i 351) 480 576 (by decide +kernel)
theorem orb_351_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 351 = true :=
  VSym.of_range' (f := fun i => d.orb i 351) 576 672 (by decide +kernel)
theorem orb_351_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 351 = true :=
  VSym.of_range' (f := fun i => d.orb i 351) 672 687 (by decide +kernel)
theorem orb_352_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 352 = true :=
  VSym.of_range' (f := fun i => d.orb i 352) 0 96 (by decide +kernel)
theorem orb_352_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 352 = true :=
  VSym.of_range' (f := fun i => d.orb i 352) 96 192 (by decide +kernel)
theorem orb_352_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 352 = true :=
  VSym.of_range' (f := fun i => d.orb i 352) 192 288 (by decide +kernel)
theorem orb_352_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 352 = true :=
  VSym.of_range' (f := fun i => d.orb i 352) 288 384 (by decide +kernel)
theorem orb_352_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 352 = true :=
  VSym.of_range' (f := fun i => d.orb i 352) 384 480 (by decide +kernel)
theorem orb_352_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 352 = true :=
  VSym.of_range' (f := fun i => d.orb i 352) 480 576 (by decide +kernel)
theorem orb_352_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 352 = true :=
  VSym.of_range' (f := fun i => d.orb i 352) 576 672 (by decide +kernel)
theorem orb_352_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 352 = true :=
  VSym.of_range' (f := fun i => d.orb i 352) 672 687 (by decide +kernel)
theorem orb_353_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 353 = true :=
  VSym.of_range' (f := fun i => d.orb i 353) 0 96 (by decide +kernel)
theorem orb_353_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 353 = true :=
  VSym.of_range' (f := fun i => d.orb i 353) 96 192 (by decide +kernel)
theorem orb_353_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 353 = true :=
  VSym.of_range' (f := fun i => d.orb i 353) 192 288 (by decide +kernel)
theorem orb_353_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 353 = true :=
  VSym.of_range' (f := fun i => d.orb i 353) 288 384 (by decide +kernel)
theorem orb_353_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 353 = true :=
  VSym.of_range' (f := fun i => d.orb i 353) 384 480 (by decide +kernel)
theorem orb_353_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 353 = true :=
  VSym.of_range' (f := fun i => d.orb i 353) 480 576 (by decide +kernel)
theorem orb_353_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 353 = true :=
  VSym.of_range' (f := fun i => d.orb i 353) 576 672 (by decide +kernel)
theorem orb_353_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 353 = true :=
  VSym.of_range' (f := fun i => d.orb i 353) 672 687 (by decide +kernel)
theorem orb_354_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 354 = true :=
  VSym.of_range' (f := fun i => d.orb i 354) 0 96 (by decide +kernel)
theorem orb_354_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 354 = true :=
  VSym.of_range' (f := fun i => d.orb i 354) 96 192 (by decide +kernel)
theorem orb_354_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 354 = true :=
  VSym.of_range' (f := fun i => d.orb i 354) 192 288 (by decide +kernel)
theorem orb_354_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 354 = true :=
  VSym.of_range' (f := fun i => d.orb i 354) 288 384 (by decide +kernel)
theorem orb_354_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 354 = true :=
  VSym.of_range' (f := fun i => d.orb i 354) 384 480 (by decide +kernel)
theorem orb_354_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 354 = true :=
  VSym.of_range' (f := fun i => d.orb i 354) 480 576 (by decide +kernel)
theorem orb_354_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 354 = true :=
  VSym.of_range' (f := fun i => d.orb i 354) 576 672 (by decide +kernel)
theorem orb_354_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 354 = true :=
  VSym.of_range' (f := fun i => d.orb i 354) 672 687 (by decide +kernel)
theorem orb_355_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 355 = true :=
  VSym.of_range' (f := fun i => d.orb i 355) 0 96 (by decide +kernel)
theorem orb_355_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 355 = true :=
  VSym.of_range' (f := fun i => d.orb i 355) 96 192 (by decide +kernel)
theorem orb_355_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 355 = true :=
  VSym.of_range' (f := fun i => d.orb i 355) 192 288 (by decide +kernel)
theorem orb_355_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 355 = true :=
  VSym.of_range' (f := fun i => d.orb i 355) 288 384 (by decide +kernel)
theorem orb_355_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 355 = true :=
  VSym.of_range' (f := fun i => d.orb i 355) 384 480 (by decide +kernel)
theorem orb_355_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 355 = true :=
  VSym.of_range' (f := fun i => d.orb i 355) 480 576 (by decide +kernel)
theorem orb_355_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 355 = true :=
  VSym.of_range' (f := fun i => d.orb i 355) 576 672 (by decide +kernel)
theorem orb_355_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 355 = true :=
  VSym.of_range' (f := fun i => d.orb i 355) 672 687 (by decide +kernel)
theorem orb_356_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 356 = true :=
  VSym.of_range' (f := fun i => d.orb i 356) 0 96 (by decide +kernel)
theorem orb_356_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 356 = true :=
  VSym.of_range' (f := fun i => d.orb i 356) 96 192 (by decide +kernel)
theorem orb_356_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 356 = true :=
  VSym.of_range' (f := fun i => d.orb i 356) 192 288 (by decide +kernel)
theorem orb_356_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 356 = true :=
  VSym.of_range' (f := fun i => d.orb i 356) 288 384 (by decide +kernel)
theorem orb_356_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 356 = true :=
  VSym.of_range' (f := fun i => d.orb i 356) 384 480 (by decide +kernel)
theorem orb_356_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 356 = true :=
  VSym.of_range' (f := fun i => d.orb i 356) 480 576 (by decide +kernel)
theorem orb_356_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 356 = true :=
  VSym.of_range' (f := fun i => d.orb i 356) 576 672 (by decide +kernel)
theorem orb_356_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 356 = true :=
  VSym.of_range' (f := fun i => d.orb i 356) 672 687 (by decide +kernel)
theorem orb_357_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 357 = true :=
  VSym.of_range' (f := fun i => d.orb i 357) 0 96 (by decide +kernel)
theorem orb_357_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 357 = true :=
  VSym.of_range' (f := fun i => d.orb i 357) 96 192 (by decide +kernel)
theorem orb_357_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 357 = true :=
  VSym.of_range' (f := fun i => d.orb i 357) 192 288 (by decide +kernel)
theorem orb_357_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 357 = true :=
  VSym.of_range' (f := fun i => d.orb i 357) 288 384 (by decide +kernel)
theorem orb_357_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 357 = true :=
  VSym.of_range' (f := fun i => d.orb i 357) 384 480 (by decide +kernel)
theorem orb_357_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 357 = true :=
  VSym.of_range' (f := fun i => d.orb i 357) 480 576 (by decide +kernel)
theorem orb_357_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 357 = true :=
  VSym.of_range' (f := fun i => d.orb i 357) 576 672 (by decide +kernel)
theorem orb_357_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 357 = true :=
  VSym.of_range' (f := fun i => d.orb i 357) 672 687 (by decide +kernel)
theorem orb_358_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 358 = true :=
  VSym.of_range' (f := fun i => d.orb i 358) 0 96 (by decide +kernel)
theorem orb_358_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 358 = true :=
  VSym.of_range' (f := fun i => d.orb i 358) 96 192 (by decide +kernel)
theorem orb_358_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 358 = true :=
  VSym.of_range' (f := fun i => d.orb i 358) 192 288 (by decide +kernel)
theorem orb_358_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 358 = true :=
  VSym.of_range' (f := fun i => d.orb i 358) 288 384 (by decide +kernel)
theorem orb_358_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 358 = true :=
  VSym.of_range' (f := fun i => d.orb i 358) 384 480 (by decide +kernel)
theorem orb_358_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 358 = true :=
  VSym.of_range' (f := fun i => d.orb i 358) 480 576 (by decide +kernel)
theorem orb_358_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 358 = true :=
  VSym.of_range' (f := fun i => d.orb i 358) 576 672 (by decide +kernel)
theorem orb_358_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 358 = true :=
  VSym.of_range' (f := fun i => d.orb i 358) 672 687 (by decide +kernel)
theorem orb_359_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 359 = true :=
  VSym.of_range' (f := fun i => d.orb i 359) 0 96 (by decide +kernel)
theorem orb_359_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 359 = true :=
  VSym.of_range' (f := fun i => d.orb i 359) 96 192 (by decide +kernel)
theorem orb_359_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 359 = true :=
  VSym.of_range' (f := fun i => d.orb i 359) 192 288 (by decide +kernel)
theorem orb_359_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 359 = true :=
  VSym.of_range' (f := fun i => d.orb i 359) 288 384 (by decide +kernel)
theorem orb_359_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 359 = true :=
  VSym.of_range' (f := fun i => d.orb i 359) 384 480 (by decide +kernel)
theorem orb_359_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 359 = true :=
  VSym.of_range' (f := fun i => d.orb i 359) 480 576 (by decide +kernel)
theorem orb_359_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 359 = true :=
  VSym.of_range' (f := fun i => d.orb i 359) 576 672 (by decide +kernel)
theorem orb_359_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 359 = true :=
  VSym.of_range' (f := fun i => d.orb i 359) 672 687 (by decide +kernel)
end VSym7
