import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 522..530. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_522_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 522 = true :=
  VSym.of_range' (f := fun i => d.orb i 522) 0 96 (by decide +kernel)
theorem orb_522_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 522 = true :=
  VSym.of_range' (f := fun i => d.orb i 522) 96 192 (by decide +kernel)
theorem orb_522_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 522 = true :=
  VSym.of_range' (f := fun i => d.orb i 522) 192 288 (by decide +kernel)
theorem orb_522_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 522 = true :=
  VSym.of_range' (f := fun i => d.orb i 522) 288 384 (by decide +kernel)
theorem orb_522_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 522 = true :=
  VSym.of_range' (f := fun i => d.orb i 522) 384 480 (by decide +kernel)
theorem orb_522_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 522 = true :=
  VSym.of_range' (f := fun i => d.orb i 522) 480 576 (by decide +kernel)
theorem orb_522_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 522 = true :=
  VSym.of_range' (f := fun i => d.orb i 522) 576 672 (by decide +kernel)
theorem orb_522_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 522 = true :=
  VSym.of_range' (f := fun i => d.orb i 522) 672 687 (by decide +kernel)
theorem orb_523_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 523 = true :=
  VSym.of_range' (f := fun i => d.orb i 523) 0 96 (by decide +kernel)
theorem orb_523_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 523 = true :=
  VSym.of_range' (f := fun i => d.orb i 523) 96 192 (by decide +kernel)
theorem orb_523_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 523 = true :=
  VSym.of_range' (f := fun i => d.orb i 523) 192 288 (by decide +kernel)
theorem orb_523_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 523 = true :=
  VSym.of_range' (f := fun i => d.orb i 523) 288 384 (by decide +kernel)
theorem orb_523_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 523 = true :=
  VSym.of_range' (f := fun i => d.orb i 523) 384 480 (by decide +kernel)
theorem orb_523_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 523 = true :=
  VSym.of_range' (f := fun i => d.orb i 523) 480 576 (by decide +kernel)
theorem orb_523_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 523 = true :=
  VSym.of_range' (f := fun i => d.orb i 523) 576 672 (by decide +kernel)
theorem orb_523_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 523 = true :=
  VSym.of_range' (f := fun i => d.orb i 523) 672 687 (by decide +kernel)
theorem orb_524_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 524 = true :=
  VSym.of_range' (f := fun i => d.orb i 524) 0 96 (by decide +kernel)
theorem orb_524_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 524 = true :=
  VSym.of_range' (f := fun i => d.orb i 524) 96 192 (by decide +kernel)
theorem orb_524_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 524 = true :=
  VSym.of_range' (f := fun i => d.orb i 524) 192 288 (by decide +kernel)
theorem orb_524_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 524 = true :=
  VSym.of_range' (f := fun i => d.orb i 524) 288 384 (by decide +kernel)
theorem orb_524_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 524 = true :=
  VSym.of_range' (f := fun i => d.orb i 524) 384 480 (by decide +kernel)
theorem orb_524_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 524 = true :=
  VSym.of_range' (f := fun i => d.orb i 524) 480 576 (by decide +kernel)
theorem orb_524_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 524 = true :=
  VSym.of_range' (f := fun i => d.orb i 524) 576 672 (by decide +kernel)
theorem orb_524_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 524 = true :=
  VSym.of_range' (f := fun i => d.orb i 524) 672 687 (by decide +kernel)
theorem orb_525_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 525 = true :=
  VSym.of_range' (f := fun i => d.orb i 525) 0 96 (by decide +kernel)
theorem orb_525_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 525 = true :=
  VSym.of_range' (f := fun i => d.orb i 525) 96 192 (by decide +kernel)
theorem orb_525_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 525 = true :=
  VSym.of_range' (f := fun i => d.orb i 525) 192 288 (by decide +kernel)
theorem orb_525_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 525 = true :=
  VSym.of_range' (f := fun i => d.orb i 525) 288 384 (by decide +kernel)
theorem orb_525_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 525 = true :=
  VSym.of_range' (f := fun i => d.orb i 525) 384 480 (by decide +kernel)
theorem orb_525_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 525 = true :=
  VSym.of_range' (f := fun i => d.orb i 525) 480 576 (by decide +kernel)
theorem orb_525_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 525 = true :=
  VSym.of_range' (f := fun i => d.orb i 525) 576 672 (by decide +kernel)
theorem orb_525_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 525 = true :=
  VSym.of_range' (f := fun i => d.orb i 525) 672 687 (by decide +kernel)
theorem orb_526_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 526 = true :=
  VSym.of_range' (f := fun i => d.orb i 526) 0 96 (by decide +kernel)
theorem orb_526_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 526 = true :=
  VSym.of_range' (f := fun i => d.orb i 526) 96 192 (by decide +kernel)
theorem orb_526_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 526 = true :=
  VSym.of_range' (f := fun i => d.orb i 526) 192 288 (by decide +kernel)
theorem orb_526_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 526 = true :=
  VSym.of_range' (f := fun i => d.orb i 526) 288 384 (by decide +kernel)
theorem orb_526_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 526 = true :=
  VSym.of_range' (f := fun i => d.orb i 526) 384 480 (by decide +kernel)
theorem orb_526_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 526 = true :=
  VSym.of_range' (f := fun i => d.orb i 526) 480 576 (by decide +kernel)
theorem orb_526_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 526 = true :=
  VSym.of_range' (f := fun i => d.orb i 526) 576 672 (by decide +kernel)
theorem orb_526_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 526 = true :=
  VSym.of_range' (f := fun i => d.orb i 526) 672 687 (by decide +kernel)
theorem orb_527_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 527 = true :=
  VSym.of_range' (f := fun i => d.orb i 527) 0 96 (by decide +kernel)
theorem orb_527_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 527 = true :=
  VSym.of_range' (f := fun i => d.orb i 527) 96 192 (by decide +kernel)
theorem orb_527_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 527 = true :=
  VSym.of_range' (f := fun i => d.orb i 527) 192 288 (by decide +kernel)
theorem orb_527_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 527 = true :=
  VSym.of_range' (f := fun i => d.orb i 527) 288 384 (by decide +kernel)
theorem orb_527_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 527 = true :=
  VSym.of_range' (f := fun i => d.orb i 527) 384 480 (by decide +kernel)
theorem orb_527_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 527 = true :=
  VSym.of_range' (f := fun i => d.orb i 527) 480 576 (by decide +kernel)
theorem orb_527_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 527 = true :=
  VSym.of_range' (f := fun i => d.orb i 527) 576 672 (by decide +kernel)
theorem orb_527_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 527 = true :=
  VSym.of_range' (f := fun i => d.orb i 527) 672 687 (by decide +kernel)
theorem orb_528_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 528 = true :=
  VSym.of_range' (f := fun i => d.orb i 528) 0 96 (by decide +kernel)
theorem orb_528_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 528 = true :=
  VSym.of_range' (f := fun i => d.orb i 528) 96 192 (by decide +kernel)
theorem orb_528_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 528 = true :=
  VSym.of_range' (f := fun i => d.orb i 528) 192 288 (by decide +kernel)
theorem orb_528_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 528 = true :=
  VSym.of_range' (f := fun i => d.orb i 528) 288 384 (by decide +kernel)
theorem orb_528_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 528 = true :=
  VSym.of_range' (f := fun i => d.orb i 528) 384 480 (by decide +kernel)
theorem orb_528_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 528 = true :=
  VSym.of_range' (f := fun i => d.orb i 528) 480 576 (by decide +kernel)
theorem orb_528_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 528 = true :=
  VSym.of_range' (f := fun i => d.orb i 528) 576 672 (by decide +kernel)
theorem orb_528_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 528 = true :=
  VSym.of_range' (f := fun i => d.orb i 528) 672 687 (by decide +kernel)
theorem orb_529_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 529 = true :=
  VSym.of_range' (f := fun i => d.orb i 529) 0 96 (by decide +kernel)
theorem orb_529_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 529 = true :=
  VSym.of_range' (f := fun i => d.orb i 529) 96 192 (by decide +kernel)
theorem orb_529_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 529 = true :=
  VSym.of_range' (f := fun i => d.orb i 529) 192 288 (by decide +kernel)
theorem orb_529_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 529 = true :=
  VSym.of_range' (f := fun i => d.orb i 529) 288 384 (by decide +kernel)
theorem orb_529_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 529 = true :=
  VSym.of_range' (f := fun i => d.orb i 529) 384 480 (by decide +kernel)
theorem orb_529_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 529 = true :=
  VSym.of_range' (f := fun i => d.orb i 529) 480 576 (by decide +kernel)
theorem orb_529_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 529 = true :=
  VSym.of_range' (f := fun i => d.orb i 529) 576 672 (by decide +kernel)
theorem orb_529_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 529 = true :=
  VSym.of_range' (f := fun i => d.orb i 529) 672 687 (by decide +kernel)
theorem orb_530_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 530 = true :=
  VSym.of_range' (f := fun i => d.orb i 530) 0 96 (by decide +kernel)
theorem orb_530_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 530 = true :=
  VSym.of_range' (f := fun i => d.orb i 530) 96 192 (by decide +kernel)
theorem orb_530_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 530 = true :=
  VSym.of_range' (f := fun i => d.orb i 530) 192 288 (by decide +kernel)
theorem orb_530_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 530 = true :=
  VSym.of_range' (f := fun i => d.orb i 530) 288 384 (by decide +kernel)
theorem orb_530_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 530 = true :=
  VSym.of_range' (f := fun i => d.orb i 530) 384 480 (by decide +kernel)
theorem orb_530_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 530 = true :=
  VSym.of_range' (f := fun i => d.orb i 530) 480 576 (by decide +kernel)
theorem orb_530_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 530 = true :=
  VSym.of_range' (f := fun i => d.orb i 530) 576 672 (by decide +kernel)
theorem orb_530_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 530 = true :=
  VSym.of_range' (f := fun i => d.orb i 530) 672 687 (by decide +kernel)
end VSym7
