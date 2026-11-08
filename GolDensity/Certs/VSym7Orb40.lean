import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 360..368. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_360_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 360 = true :=
  VSym.of_range' (f := fun i => d.orb i 360) 0 96 (by decide +kernel)
theorem orb_360_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 360 = true :=
  VSym.of_range' (f := fun i => d.orb i 360) 96 192 (by decide +kernel)
theorem orb_360_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 360 = true :=
  VSym.of_range' (f := fun i => d.orb i 360) 192 288 (by decide +kernel)
theorem orb_360_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 360 = true :=
  VSym.of_range' (f := fun i => d.orb i 360) 288 384 (by decide +kernel)
theorem orb_360_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 360 = true :=
  VSym.of_range' (f := fun i => d.orb i 360) 384 480 (by decide +kernel)
theorem orb_360_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 360 = true :=
  VSym.of_range' (f := fun i => d.orb i 360) 480 576 (by decide +kernel)
theorem orb_360_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 360 = true :=
  VSym.of_range' (f := fun i => d.orb i 360) 576 672 (by decide +kernel)
theorem orb_360_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 360 = true :=
  VSym.of_range' (f := fun i => d.orb i 360) 672 687 (by decide +kernel)
theorem orb_361_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 361 = true :=
  VSym.of_range' (f := fun i => d.orb i 361) 0 96 (by decide +kernel)
theorem orb_361_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 361 = true :=
  VSym.of_range' (f := fun i => d.orb i 361) 96 192 (by decide +kernel)
theorem orb_361_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 361 = true :=
  VSym.of_range' (f := fun i => d.orb i 361) 192 288 (by decide +kernel)
theorem orb_361_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 361 = true :=
  VSym.of_range' (f := fun i => d.orb i 361) 288 384 (by decide +kernel)
theorem orb_361_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 361 = true :=
  VSym.of_range' (f := fun i => d.orb i 361) 384 480 (by decide +kernel)
theorem orb_361_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 361 = true :=
  VSym.of_range' (f := fun i => d.orb i 361) 480 576 (by decide +kernel)
theorem orb_361_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 361 = true :=
  VSym.of_range' (f := fun i => d.orb i 361) 576 672 (by decide +kernel)
theorem orb_361_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 361 = true :=
  VSym.of_range' (f := fun i => d.orb i 361) 672 687 (by decide +kernel)
theorem orb_362_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 362 = true :=
  VSym.of_range' (f := fun i => d.orb i 362) 0 96 (by decide +kernel)
theorem orb_362_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 362 = true :=
  VSym.of_range' (f := fun i => d.orb i 362) 96 192 (by decide +kernel)
theorem orb_362_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 362 = true :=
  VSym.of_range' (f := fun i => d.orb i 362) 192 288 (by decide +kernel)
theorem orb_362_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 362 = true :=
  VSym.of_range' (f := fun i => d.orb i 362) 288 384 (by decide +kernel)
theorem orb_362_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 362 = true :=
  VSym.of_range' (f := fun i => d.orb i 362) 384 480 (by decide +kernel)
theorem orb_362_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 362 = true :=
  VSym.of_range' (f := fun i => d.orb i 362) 480 576 (by decide +kernel)
theorem orb_362_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 362 = true :=
  VSym.of_range' (f := fun i => d.orb i 362) 576 672 (by decide +kernel)
theorem orb_362_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 362 = true :=
  VSym.of_range' (f := fun i => d.orb i 362) 672 687 (by decide +kernel)
theorem orb_363_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 363 = true :=
  VSym.of_range' (f := fun i => d.orb i 363) 0 96 (by decide +kernel)
theorem orb_363_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 363 = true :=
  VSym.of_range' (f := fun i => d.orb i 363) 96 192 (by decide +kernel)
theorem orb_363_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 363 = true :=
  VSym.of_range' (f := fun i => d.orb i 363) 192 288 (by decide +kernel)
theorem orb_363_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 363 = true :=
  VSym.of_range' (f := fun i => d.orb i 363) 288 384 (by decide +kernel)
theorem orb_363_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 363 = true :=
  VSym.of_range' (f := fun i => d.orb i 363) 384 480 (by decide +kernel)
theorem orb_363_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 363 = true :=
  VSym.of_range' (f := fun i => d.orb i 363) 480 576 (by decide +kernel)
theorem orb_363_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 363 = true :=
  VSym.of_range' (f := fun i => d.orb i 363) 576 672 (by decide +kernel)
theorem orb_363_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 363 = true :=
  VSym.of_range' (f := fun i => d.orb i 363) 672 687 (by decide +kernel)
theorem orb_364_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 364 = true :=
  VSym.of_range' (f := fun i => d.orb i 364) 0 96 (by decide +kernel)
theorem orb_364_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 364 = true :=
  VSym.of_range' (f := fun i => d.orb i 364) 96 192 (by decide +kernel)
theorem orb_364_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 364 = true :=
  VSym.of_range' (f := fun i => d.orb i 364) 192 288 (by decide +kernel)
theorem orb_364_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 364 = true :=
  VSym.of_range' (f := fun i => d.orb i 364) 288 384 (by decide +kernel)
theorem orb_364_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 364 = true :=
  VSym.of_range' (f := fun i => d.orb i 364) 384 480 (by decide +kernel)
theorem orb_364_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 364 = true :=
  VSym.of_range' (f := fun i => d.orb i 364) 480 576 (by decide +kernel)
theorem orb_364_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 364 = true :=
  VSym.of_range' (f := fun i => d.orb i 364) 576 672 (by decide +kernel)
theorem orb_364_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 364 = true :=
  VSym.of_range' (f := fun i => d.orb i 364) 672 687 (by decide +kernel)
theorem orb_365_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 365 = true :=
  VSym.of_range' (f := fun i => d.orb i 365) 0 96 (by decide +kernel)
theorem orb_365_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 365 = true :=
  VSym.of_range' (f := fun i => d.orb i 365) 96 192 (by decide +kernel)
theorem orb_365_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 365 = true :=
  VSym.of_range' (f := fun i => d.orb i 365) 192 288 (by decide +kernel)
theorem orb_365_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 365 = true :=
  VSym.of_range' (f := fun i => d.orb i 365) 288 384 (by decide +kernel)
theorem orb_365_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 365 = true :=
  VSym.of_range' (f := fun i => d.orb i 365) 384 480 (by decide +kernel)
theorem orb_365_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 365 = true :=
  VSym.of_range' (f := fun i => d.orb i 365) 480 576 (by decide +kernel)
theorem orb_365_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 365 = true :=
  VSym.of_range' (f := fun i => d.orb i 365) 576 672 (by decide +kernel)
theorem orb_365_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 365 = true :=
  VSym.of_range' (f := fun i => d.orb i 365) 672 687 (by decide +kernel)
theorem orb_366_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 366 = true :=
  VSym.of_range' (f := fun i => d.orb i 366) 0 96 (by decide +kernel)
theorem orb_366_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 366 = true :=
  VSym.of_range' (f := fun i => d.orb i 366) 96 192 (by decide +kernel)
theorem orb_366_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 366 = true :=
  VSym.of_range' (f := fun i => d.orb i 366) 192 288 (by decide +kernel)
theorem orb_366_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 366 = true :=
  VSym.of_range' (f := fun i => d.orb i 366) 288 384 (by decide +kernel)
theorem orb_366_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 366 = true :=
  VSym.of_range' (f := fun i => d.orb i 366) 384 480 (by decide +kernel)
theorem orb_366_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 366 = true :=
  VSym.of_range' (f := fun i => d.orb i 366) 480 576 (by decide +kernel)
theorem orb_366_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 366 = true :=
  VSym.of_range' (f := fun i => d.orb i 366) 576 672 (by decide +kernel)
theorem orb_366_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 366 = true :=
  VSym.of_range' (f := fun i => d.orb i 366) 672 687 (by decide +kernel)
theorem orb_367_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 367 = true :=
  VSym.of_range' (f := fun i => d.orb i 367) 0 96 (by decide +kernel)
theorem orb_367_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 367 = true :=
  VSym.of_range' (f := fun i => d.orb i 367) 96 192 (by decide +kernel)
theorem orb_367_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 367 = true :=
  VSym.of_range' (f := fun i => d.orb i 367) 192 288 (by decide +kernel)
theorem orb_367_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 367 = true :=
  VSym.of_range' (f := fun i => d.orb i 367) 288 384 (by decide +kernel)
theorem orb_367_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 367 = true :=
  VSym.of_range' (f := fun i => d.orb i 367) 384 480 (by decide +kernel)
theorem orb_367_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 367 = true :=
  VSym.of_range' (f := fun i => d.orb i 367) 480 576 (by decide +kernel)
theorem orb_367_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 367 = true :=
  VSym.of_range' (f := fun i => d.orb i 367) 576 672 (by decide +kernel)
theorem orb_367_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 367 = true :=
  VSym.of_range' (f := fun i => d.orb i 367) 672 687 (by decide +kernel)
theorem orb_368_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 368 = true :=
  VSym.of_range' (f := fun i => d.orb i 368) 0 96 (by decide +kernel)
theorem orb_368_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 368 = true :=
  VSym.of_range' (f := fun i => d.orb i 368) 96 192 (by decide +kernel)
theorem orb_368_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 368 = true :=
  VSym.of_range' (f := fun i => d.orb i 368) 192 288 (by decide +kernel)
theorem orb_368_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 368 = true :=
  VSym.of_range' (f := fun i => d.orb i 368) 288 384 (by decide +kernel)
theorem orb_368_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 368 = true :=
  VSym.of_range' (f := fun i => d.orb i 368) 384 480 (by decide +kernel)
theorem orb_368_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 368 = true :=
  VSym.of_range' (f := fun i => d.orb i 368) 480 576 (by decide +kernel)
theorem orb_368_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 368 = true :=
  VSym.of_range' (f := fun i => d.orb i 368) 576 672 (by decide +kernel)
theorem orb_368_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 368 = true :=
  VSym.of_range' (f := fun i => d.orb i 368) 672 687 (by decide +kernel)
end VSym7
