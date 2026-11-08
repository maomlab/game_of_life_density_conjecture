import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 432..440. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_432_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 432 = true :=
  VSym.of_range' (f := fun i => d.orb i 432) 0 96 (by decide +kernel)
theorem orb_432_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 432 = true :=
  VSym.of_range' (f := fun i => d.orb i 432) 96 192 (by decide +kernel)
theorem orb_432_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 432 = true :=
  VSym.of_range' (f := fun i => d.orb i 432) 192 288 (by decide +kernel)
theorem orb_432_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 432 = true :=
  VSym.of_range' (f := fun i => d.orb i 432) 288 384 (by decide +kernel)
theorem orb_432_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 432 = true :=
  VSym.of_range' (f := fun i => d.orb i 432) 384 480 (by decide +kernel)
theorem orb_432_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 432 = true :=
  VSym.of_range' (f := fun i => d.orb i 432) 480 576 (by decide +kernel)
theorem orb_432_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 432 = true :=
  VSym.of_range' (f := fun i => d.orb i 432) 576 672 (by decide +kernel)
theorem orb_432_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 432 = true :=
  VSym.of_range' (f := fun i => d.orb i 432) 672 687 (by decide +kernel)
theorem orb_433_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 433 = true :=
  VSym.of_range' (f := fun i => d.orb i 433) 0 96 (by decide +kernel)
theorem orb_433_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 433 = true :=
  VSym.of_range' (f := fun i => d.orb i 433) 96 192 (by decide +kernel)
theorem orb_433_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 433 = true :=
  VSym.of_range' (f := fun i => d.orb i 433) 192 288 (by decide +kernel)
theorem orb_433_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 433 = true :=
  VSym.of_range' (f := fun i => d.orb i 433) 288 384 (by decide +kernel)
theorem orb_433_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 433 = true :=
  VSym.of_range' (f := fun i => d.orb i 433) 384 480 (by decide +kernel)
theorem orb_433_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 433 = true :=
  VSym.of_range' (f := fun i => d.orb i 433) 480 576 (by decide +kernel)
theorem orb_433_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 433 = true :=
  VSym.of_range' (f := fun i => d.orb i 433) 576 672 (by decide +kernel)
theorem orb_433_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 433 = true :=
  VSym.of_range' (f := fun i => d.orb i 433) 672 687 (by decide +kernel)
theorem orb_434_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 434 = true :=
  VSym.of_range' (f := fun i => d.orb i 434) 0 96 (by decide +kernel)
theorem orb_434_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 434 = true :=
  VSym.of_range' (f := fun i => d.orb i 434) 96 192 (by decide +kernel)
theorem orb_434_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 434 = true :=
  VSym.of_range' (f := fun i => d.orb i 434) 192 288 (by decide +kernel)
theorem orb_434_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 434 = true :=
  VSym.of_range' (f := fun i => d.orb i 434) 288 384 (by decide +kernel)
theorem orb_434_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 434 = true :=
  VSym.of_range' (f := fun i => d.orb i 434) 384 480 (by decide +kernel)
theorem orb_434_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 434 = true :=
  VSym.of_range' (f := fun i => d.orb i 434) 480 576 (by decide +kernel)
theorem orb_434_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 434 = true :=
  VSym.of_range' (f := fun i => d.orb i 434) 576 672 (by decide +kernel)
theorem orb_434_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 434 = true :=
  VSym.of_range' (f := fun i => d.orb i 434) 672 687 (by decide +kernel)
theorem orb_435_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 435 = true :=
  VSym.of_range' (f := fun i => d.orb i 435) 0 96 (by decide +kernel)
theorem orb_435_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 435 = true :=
  VSym.of_range' (f := fun i => d.orb i 435) 96 192 (by decide +kernel)
theorem orb_435_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 435 = true :=
  VSym.of_range' (f := fun i => d.orb i 435) 192 288 (by decide +kernel)
theorem orb_435_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 435 = true :=
  VSym.of_range' (f := fun i => d.orb i 435) 288 384 (by decide +kernel)
theorem orb_435_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 435 = true :=
  VSym.of_range' (f := fun i => d.orb i 435) 384 480 (by decide +kernel)
theorem orb_435_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 435 = true :=
  VSym.of_range' (f := fun i => d.orb i 435) 480 576 (by decide +kernel)
theorem orb_435_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 435 = true :=
  VSym.of_range' (f := fun i => d.orb i 435) 576 672 (by decide +kernel)
theorem orb_435_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 435 = true :=
  VSym.of_range' (f := fun i => d.orb i 435) 672 687 (by decide +kernel)
theorem orb_436_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 436 = true :=
  VSym.of_range' (f := fun i => d.orb i 436) 0 96 (by decide +kernel)
theorem orb_436_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 436 = true :=
  VSym.of_range' (f := fun i => d.orb i 436) 96 192 (by decide +kernel)
theorem orb_436_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 436 = true :=
  VSym.of_range' (f := fun i => d.orb i 436) 192 288 (by decide +kernel)
theorem orb_436_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 436 = true :=
  VSym.of_range' (f := fun i => d.orb i 436) 288 384 (by decide +kernel)
theorem orb_436_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 436 = true :=
  VSym.of_range' (f := fun i => d.orb i 436) 384 480 (by decide +kernel)
theorem orb_436_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 436 = true :=
  VSym.of_range' (f := fun i => d.orb i 436) 480 576 (by decide +kernel)
theorem orb_436_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 436 = true :=
  VSym.of_range' (f := fun i => d.orb i 436) 576 672 (by decide +kernel)
theorem orb_436_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 436 = true :=
  VSym.of_range' (f := fun i => d.orb i 436) 672 687 (by decide +kernel)
theorem orb_437_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 437 = true :=
  VSym.of_range' (f := fun i => d.orb i 437) 0 96 (by decide +kernel)
theorem orb_437_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 437 = true :=
  VSym.of_range' (f := fun i => d.orb i 437) 96 192 (by decide +kernel)
theorem orb_437_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 437 = true :=
  VSym.of_range' (f := fun i => d.orb i 437) 192 288 (by decide +kernel)
theorem orb_437_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 437 = true :=
  VSym.of_range' (f := fun i => d.orb i 437) 288 384 (by decide +kernel)
theorem orb_437_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 437 = true :=
  VSym.of_range' (f := fun i => d.orb i 437) 384 480 (by decide +kernel)
theorem orb_437_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 437 = true :=
  VSym.of_range' (f := fun i => d.orb i 437) 480 576 (by decide +kernel)
theorem orb_437_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 437 = true :=
  VSym.of_range' (f := fun i => d.orb i 437) 576 672 (by decide +kernel)
theorem orb_437_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 437 = true :=
  VSym.of_range' (f := fun i => d.orb i 437) 672 687 (by decide +kernel)
theorem orb_438_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 438 = true :=
  VSym.of_range' (f := fun i => d.orb i 438) 0 96 (by decide +kernel)
theorem orb_438_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 438 = true :=
  VSym.of_range' (f := fun i => d.orb i 438) 96 192 (by decide +kernel)
theorem orb_438_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 438 = true :=
  VSym.of_range' (f := fun i => d.orb i 438) 192 288 (by decide +kernel)
theorem orb_438_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 438 = true :=
  VSym.of_range' (f := fun i => d.orb i 438) 288 384 (by decide +kernel)
theorem orb_438_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 438 = true :=
  VSym.of_range' (f := fun i => d.orb i 438) 384 480 (by decide +kernel)
theorem orb_438_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 438 = true :=
  VSym.of_range' (f := fun i => d.orb i 438) 480 576 (by decide +kernel)
theorem orb_438_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 438 = true :=
  VSym.of_range' (f := fun i => d.orb i 438) 576 672 (by decide +kernel)
theorem orb_438_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 438 = true :=
  VSym.of_range' (f := fun i => d.orb i 438) 672 687 (by decide +kernel)
theorem orb_439_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 439 = true :=
  VSym.of_range' (f := fun i => d.orb i 439) 0 96 (by decide +kernel)
theorem orb_439_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 439 = true :=
  VSym.of_range' (f := fun i => d.orb i 439) 96 192 (by decide +kernel)
theorem orb_439_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 439 = true :=
  VSym.of_range' (f := fun i => d.orb i 439) 192 288 (by decide +kernel)
theorem orb_439_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 439 = true :=
  VSym.of_range' (f := fun i => d.orb i 439) 288 384 (by decide +kernel)
theorem orb_439_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 439 = true :=
  VSym.of_range' (f := fun i => d.orb i 439) 384 480 (by decide +kernel)
theorem orb_439_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 439 = true :=
  VSym.of_range' (f := fun i => d.orb i 439) 480 576 (by decide +kernel)
theorem orb_439_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 439 = true :=
  VSym.of_range' (f := fun i => d.orb i 439) 576 672 (by decide +kernel)
theorem orb_439_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 439 = true :=
  VSym.of_range' (f := fun i => d.orb i 439) 672 687 (by decide +kernel)
theorem orb_440_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 440 = true :=
  VSym.of_range' (f := fun i => d.orb i 440) 0 96 (by decide +kernel)
theorem orb_440_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 440 = true :=
  VSym.of_range' (f := fun i => d.orb i 440) 96 192 (by decide +kernel)
theorem orb_440_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 440 = true :=
  VSym.of_range' (f := fun i => d.orb i 440) 192 288 (by decide +kernel)
theorem orb_440_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 440 = true :=
  VSym.of_range' (f := fun i => d.orb i 440) 288 384 (by decide +kernel)
theorem orb_440_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 440 = true :=
  VSym.of_range' (f := fun i => d.orb i 440) 384 480 (by decide +kernel)
theorem orb_440_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 440 = true :=
  VSym.of_range' (f := fun i => d.orb i 440) 480 576 (by decide +kernel)
theorem orb_440_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 440 = true :=
  VSym.of_range' (f := fun i => d.orb i 440) 576 672 (by decide +kernel)
theorem orb_440_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 440 = true :=
  VSym.of_range' (f := fun i => d.orb i 440) 672 687 (by decide +kernel)
end VSym7
