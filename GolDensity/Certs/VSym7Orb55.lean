import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 495..503. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_495_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 495 = true :=
  VSym.of_range' (f := fun i => d.orb i 495) 0 96 (by decide +kernel)
theorem orb_495_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 495 = true :=
  VSym.of_range' (f := fun i => d.orb i 495) 96 192 (by decide +kernel)
theorem orb_495_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 495 = true :=
  VSym.of_range' (f := fun i => d.orb i 495) 192 288 (by decide +kernel)
theorem orb_495_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 495 = true :=
  VSym.of_range' (f := fun i => d.orb i 495) 288 384 (by decide +kernel)
theorem orb_495_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 495 = true :=
  VSym.of_range' (f := fun i => d.orb i 495) 384 480 (by decide +kernel)
theorem orb_495_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 495 = true :=
  VSym.of_range' (f := fun i => d.orb i 495) 480 576 (by decide +kernel)
theorem orb_495_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 495 = true :=
  VSym.of_range' (f := fun i => d.orb i 495) 576 672 (by decide +kernel)
theorem orb_495_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 495 = true :=
  VSym.of_range' (f := fun i => d.orb i 495) 672 687 (by decide +kernel)
theorem orb_496_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 496 = true :=
  VSym.of_range' (f := fun i => d.orb i 496) 0 96 (by decide +kernel)
theorem orb_496_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 496 = true :=
  VSym.of_range' (f := fun i => d.orb i 496) 96 192 (by decide +kernel)
theorem orb_496_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 496 = true :=
  VSym.of_range' (f := fun i => d.orb i 496) 192 288 (by decide +kernel)
theorem orb_496_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 496 = true :=
  VSym.of_range' (f := fun i => d.orb i 496) 288 384 (by decide +kernel)
theorem orb_496_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 496 = true :=
  VSym.of_range' (f := fun i => d.orb i 496) 384 480 (by decide +kernel)
theorem orb_496_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 496 = true :=
  VSym.of_range' (f := fun i => d.orb i 496) 480 576 (by decide +kernel)
theorem orb_496_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 496 = true :=
  VSym.of_range' (f := fun i => d.orb i 496) 576 672 (by decide +kernel)
theorem orb_496_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 496 = true :=
  VSym.of_range' (f := fun i => d.orb i 496) 672 687 (by decide +kernel)
theorem orb_497_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 497 = true :=
  VSym.of_range' (f := fun i => d.orb i 497) 0 96 (by decide +kernel)
theorem orb_497_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 497 = true :=
  VSym.of_range' (f := fun i => d.orb i 497) 96 192 (by decide +kernel)
theorem orb_497_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 497 = true :=
  VSym.of_range' (f := fun i => d.orb i 497) 192 288 (by decide +kernel)
theorem orb_497_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 497 = true :=
  VSym.of_range' (f := fun i => d.orb i 497) 288 384 (by decide +kernel)
theorem orb_497_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 497 = true :=
  VSym.of_range' (f := fun i => d.orb i 497) 384 480 (by decide +kernel)
theorem orb_497_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 497 = true :=
  VSym.of_range' (f := fun i => d.orb i 497) 480 576 (by decide +kernel)
theorem orb_497_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 497 = true :=
  VSym.of_range' (f := fun i => d.orb i 497) 576 672 (by decide +kernel)
theorem orb_497_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 497 = true :=
  VSym.of_range' (f := fun i => d.orb i 497) 672 687 (by decide +kernel)
theorem orb_498_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 498 = true :=
  VSym.of_range' (f := fun i => d.orb i 498) 0 96 (by decide +kernel)
theorem orb_498_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 498 = true :=
  VSym.of_range' (f := fun i => d.orb i 498) 96 192 (by decide +kernel)
theorem orb_498_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 498 = true :=
  VSym.of_range' (f := fun i => d.orb i 498) 192 288 (by decide +kernel)
theorem orb_498_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 498 = true :=
  VSym.of_range' (f := fun i => d.orb i 498) 288 384 (by decide +kernel)
theorem orb_498_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 498 = true :=
  VSym.of_range' (f := fun i => d.orb i 498) 384 480 (by decide +kernel)
theorem orb_498_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 498 = true :=
  VSym.of_range' (f := fun i => d.orb i 498) 480 576 (by decide +kernel)
theorem orb_498_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 498 = true :=
  VSym.of_range' (f := fun i => d.orb i 498) 576 672 (by decide +kernel)
theorem orb_498_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 498 = true :=
  VSym.of_range' (f := fun i => d.orb i 498) 672 687 (by decide +kernel)
theorem orb_499_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 499 = true :=
  VSym.of_range' (f := fun i => d.orb i 499) 0 96 (by decide +kernel)
theorem orb_499_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 499 = true :=
  VSym.of_range' (f := fun i => d.orb i 499) 96 192 (by decide +kernel)
theorem orb_499_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 499 = true :=
  VSym.of_range' (f := fun i => d.orb i 499) 192 288 (by decide +kernel)
theorem orb_499_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 499 = true :=
  VSym.of_range' (f := fun i => d.orb i 499) 288 384 (by decide +kernel)
theorem orb_499_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 499 = true :=
  VSym.of_range' (f := fun i => d.orb i 499) 384 480 (by decide +kernel)
theorem orb_499_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 499 = true :=
  VSym.of_range' (f := fun i => d.orb i 499) 480 576 (by decide +kernel)
theorem orb_499_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 499 = true :=
  VSym.of_range' (f := fun i => d.orb i 499) 576 672 (by decide +kernel)
theorem orb_499_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 499 = true :=
  VSym.of_range' (f := fun i => d.orb i 499) 672 687 (by decide +kernel)
theorem orb_500_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 500 = true :=
  VSym.of_range' (f := fun i => d.orb i 500) 0 96 (by decide +kernel)
theorem orb_500_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 500 = true :=
  VSym.of_range' (f := fun i => d.orb i 500) 96 192 (by decide +kernel)
theorem orb_500_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 500 = true :=
  VSym.of_range' (f := fun i => d.orb i 500) 192 288 (by decide +kernel)
theorem orb_500_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 500 = true :=
  VSym.of_range' (f := fun i => d.orb i 500) 288 384 (by decide +kernel)
theorem orb_500_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 500 = true :=
  VSym.of_range' (f := fun i => d.orb i 500) 384 480 (by decide +kernel)
theorem orb_500_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 500 = true :=
  VSym.of_range' (f := fun i => d.orb i 500) 480 576 (by decide +kernel)
theorem orb_500_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 500 = true :=
  VSym.of_range' (f := fun i => d.orb i 500) 576 672 (by decide +kernel)
theorem orb_500_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 500 = true :=
  VSym.of_range' (f := fun i => d.orb i 500) 672 687 (by decide +kernel)
theorem orb_501_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 501 = true :=
  VSym.of_range' (f := fun i => d.orb i 501) 0 96 (by decide +kernel)
theorem orb_501_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 501 = true :=
  VSym.of_range' (f := fun i => d.orb i 501) 96 192 (by decide +kernel)
theorem orb_501_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 501 = true :=
  VSym.of_range' (f := fun i => d.orb i 501) 192 288 (by decide +kernel)
theorem orb_501_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 501 = true :=
  VSym.of_range' (f := fun i => d.orb i 501) 288 384 (by decide +kernel)
theorem orb_501_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 501 = true :=
  VSym.of_range' (f := fun i => d.orb i 501) 384 480 (by decide +kernel)
theorem orb_501_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 501 = true :=
  VSym.of_range' (f := fun i => d.orb i 501) 480 576 (by decide +kernel)
theorem orb_501_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 501 = true :=
  VSym.of_range' (f := fun i => d.orb i 501) 576 672 (by decide +kernel)
theorem orb_501_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 501 = true :=
  VSym.of_range' (f := fun i => d.orb i 501) 672 687 (by decide +kernel)
theorem orb_502_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 502 = true :=
  VSym.of_range' (f := fun i => d.orb i 502) 0 96 (by decide +kernel)
theorem orb_502_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 502 = true :=
  VSym.of_range' (f := fun i => d.orb i 502) 96 192 (by decide +kernel)
theorem orb_502_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 502 = true :=
  VSym.of_range' (f := fun i => d.orb i 502) 192 288 (by decide +kernel)
theorem orb_502_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 502 = true :=
  VSym.of_range' (f := fun i => d.orb i 502) 288 384 (by decide +kernel)
theorem orb_502_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 502 = true :=
  VSym.of_range' (f := fun i => d.orb i 502) 384 480 (by decide +kernel)
theorem orb_502_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 502 = true :=
  VSym.of_range' (f := fun i => d.orb i 502) 480 576 (by decide +kernel)
theorem orb_502_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 502 = true :=
  VSym.of_range' (f := fun i => d.orb i 502) 576 672 (by decide +kernel)
theorem orb_502_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 502 = true :=
  VSym.of_range' (f := fun i => d.orb i 502) 672 687 (by decide +kernel)
theorem orb_503_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 503 = true :=
  VSym.of_range' (f := fun i => d.orb i 503) 0 96 (by decide +kernel)
theorem orb_503_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 503 = true :=
  VSym.of_range' (f := fun i => d.orb i 503) 96 192 (by decide +kernel)
theorem orb_503_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 503 = true :=
  VSym.of_range' (f := fun i => d.orb i 503) 192 288 (by decide +kernel)
theorem orb_503_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 503 = true :=
  VSym.of_range' (f := fun i => d.orb i 503) 288 384 (by decide +kernel)
theorem orb_503_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 503 = true :=
  VSym.of_range' (f := fun i => d.orb i 503) 384 480 (by decide +kernel)
theorem orb_503_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 503 = true :=
  VSym.of_range' (f := fun i => d.orb i 503) 480 576 (by decide +kernel)
theorem orb_503_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 503 = true :=
  VSym.of_range' (f := fun i => d.orb i 503) 576 672 (by decide +kernel)
theorem orb_503_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 503 = true :=
  VSym.of_range' (f := fun i => d.orb i 503) 672 687 (by decide +kernel)
end VSym7
