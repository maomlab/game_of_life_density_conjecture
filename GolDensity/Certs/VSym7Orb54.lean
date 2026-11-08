import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 486..494. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_486_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 486 = true :=
  VSym.of_range' (f := fun i => d.orb i 486) 0 96 (by decide +kernel)
theorem orb_486_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 486 = true :=
  VSym.of_range' (f := fun i => d.orb i 486) 96 192 (by decide +kernel)
theorem orb_486_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 486 = true :=
  VSym.of_range' (f := fun i => d.orb i 486) 192 288 (by decide +kernel)
theorem orb_486_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 486 = true :=
  VSym.of_range' (f := fun i => d.orb i 486) 288 384 (by decide +kernel)
theorem orb_486_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 486 = true :=
  VSym.of_range' (f := fun i => d.orb i 486) 384 480 (by decide +kernel)
theorem orb_486_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 486 = true :=
  VSym.of_range' (f := fun i => d.orb i 486) 480 576 (by decide +kernel)
theorem orb_486_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 486 = true :=
  VSym.of_range' (f := fun i => d.orb i 486) 576 672 (by decide +kernel)
theorem orb_486_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 486 = true :=
  VSym.of_range' (f := fun i => d.orb i 486) 672 687 (by decide +kernel)
theorem orb_487_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 487 = true :=
  VSym.of_range' (f := fun i => d.orb i 487) 0 96 (by decide +kernel)
theorem orb_487_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 487 = true :=
  VSym.of_range' (f := fun i => d.orb i 487) 96 192 (by decide +kernel)
theorem orb_487_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 487 = true :=
  VSym.of_range' (f := fun i => d.orb i 487) 192 288 (by decide +kernel)
theorem orb_487_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 487 = true :=
  VSym.of_range' (f := fun i => d.orb i 487) 288 384 (by decide +kernel)
theorem orb_487_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 487 = true :=
  VSym.of_range' (f := fun i => d.orb i 487) 384 480 (by decide +kernel)
theorem orb_487_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 487 = true :=
  VSym.of_range' (f := fun i => d.orb i 487) 480 576 (by decide +kernel)
theorem orb_487_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 487 = true :=
  VSym.of_range' (f := fun i => d.orb i 487) 576 672 (by decide +kernel)
theorem orb_487_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 487 = true :=
  VSym.of_range' (f := fun i => d.orb i 487) 672 687 (by decide +kernel)
theorem orb_488_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 488 = true :=
  VSym.of_range' (f := fun i => d.orb i 488) 0 96 (by decide +kernel)
theorem orb_488_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 488 = true :=
  VSym.of_range' (f := fun i => d.orb i 488) 96 192 (by decide +kernel)
theorem orb_488_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 488 = true :=
  VSym.of_range' (f := fun i => d.orb i 488) 192 288 (by decide +kernel)
theorem orb_488_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 488 = true :=
  VSym.of_range' (f := fun i => d.orb i 488) 288 384 (by decide +kernel)
theorem orb_488_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 488 = true :=
  VSym.of_range' (f := fun i => d.orb i 488) 384 480 (by decide +kernel)
theorem orb_488_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 488 = true :=
  VSym.of_range' (f := fun i => d.orb i 488) 480 576 (by decide +kernel)
theorem orb_488_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 488 = true :=
  VSym.of_range' (f := fun i => d.orb i 488) 576 672 (by decide +kernel)
theorem orb_488_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 488 = true :=
  VSym.of_range' (f := fun i => d.orb i 488) 672 687 (by decide +kernel)
theorem orb_489_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 489 = true :=
  VSym.of_range' (f := fun i => d.orb i 489) 0 96 (by decide +kernel)
theorem orb_489_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 489 = true :=
  VSym.of_range' (f := fun i => d.orb i 489) 96 192 (by decide +kernel)
theorem orb_489_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 489 = true :=
  VSym.of_range' (f := fun i => d.orb i 489) 192 288 (by decide +kernel)
theorem orb_489_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 489 = true :=
  VSym.of_range' (f := fun i => d.orb i 489) 288 384 (by decide +kernel)
theorem orb_489_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 489 = true :=
  VSym.of_range' (f := fun i => d.orb i 489) 384 480 (by decide +kernel)
theorem orb_489_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 489 = true :=
  VSym.of_range' (f := fun i => d.orb i 489) 480 576 (by decide +kernel)
theorem orb_489_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 489 = true :=
  VSym.of_range' (f := fun i => d.orb i 489) 576 672 (by decide +kernel)
theorem orb_489_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 489 = true :=
  VSym.of_range' (f := fun i => d.orb i 489) 672 687 (by decide +kernel)
theorem orb_490_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 490 = true :=
  VSym.of_range' (f := fun i => d.orb i 490) 0 96 (by decide +kernel)
theorem orb_490_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 490 = true :=
  VSym.of_range' (f := fun i => d.orb i 490) 96 192 (by decide +kernel)
theorem orb_490_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 490 = true :=
  VSym.of_range' (f := fun i => d.orb i 490) 192 288 (by decide +kernel)
theorem orb_490_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 490 = true :=
  VSym.of_range' (f := fun i => d.orb i 490) 288 384 (by decide +kernel)
theorem orb_490_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 490 = true :=
  VSym.of_range' (f := fun i => d.orb i 490) 384 480 (by decide +kernel)
theorem orb_490_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 490 = true :=
  VSym.of_range' (f := fun i => d.orb i 490) 480 576 (by decide +kernel)
theorem orb_490_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 490 = true :=
  VSym.of_range' (f := fun i => d.orb i 490) 576 672 (by decide +kernel)
theorem orb_490_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 490 = true :=
  VSym.of_range' (f := fun i => d.orb i 490) 672 687 (by decide +kernel)
theorem orb_491_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 491 = true :=
  VSym.of_range' (f := fun i => d.orb i 491) 0 96 (by decide +kernel)
theorem orb_491_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 491 = true :=
  VSym.of_range' (f := fun i => d.orb i 491) 96 192 (by decide +kernel)
theorem orb_491_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 491 = true :=
  VSym.of_range' (f := fun i => d.orb i 491) 192 288 (by decide +kernel)
theorem orb_491_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 491 = true :=
  VSym.of_range' (f := fun i => d.orb i 491) 288 384 (by decide +kernel)
theorem orb_491_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 491 = true :=
  VSym.of_range' (f := fun i => d.orb i 491) 384 480 (by decide +kernel)
theorem orb_491_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 491 = true :=
  VSym.of_range' (f := fun i => d.orb i 491) 480 576 (by decide +kernel)
theorem orb_491_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 491 = true :=
  VSym.of_range' (f := fun i => d.orb i 491) 576 672 (by decide +kernel)
theorem orb_491_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 491 = true :=
  VSym.of_range' (f := fun i => d.orb i 491) 672 687 (by decide +kernel)
theorem orb_492_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 492 = true :=
  VSym.of_range' (f := fun i => d.orb i 492) 0 96 (by decide +kernel)
theorem orb_492_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 492 = true :=
  VSym.of_range' (f := fun i => d.orb i 492) 96 192 (by decide +kernel)
theorem orb_492_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 492 = true :=
  VSym.of_range' (f := fun i => d.orb i 492) 192 288 (by decide +kernel)
theorem orb_492_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 492 = true :=
  VSym.of_range' (f := fun i => d.orb i 492) 288 384 (by decide +kernel)
theorem orb_492_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 492 = true :=
  VSym.of_range' (f := fun i => d.orb i 492) 384 480 (by decide +kernel)
theorem orb_492_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 492 = true :=
  VSym.of_range' (f := fun i => d.orb i 492) 480 576 (by decide +kernel)
theorem orb_492_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 492 = true :=
  VSym.of_range' (f := fun i => d.orb i 492) 576 672 (by decide +kernel)
theorem orb_492_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 492 = true :=
  VSym.of_range' (f := fun i => d.orb i 492) 672 687 (by decide +kernel)
theorem orb_493_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 493 = true :=
  VSym.of_range' (f := fun i => d.orb i 493) 0 96 (by decide +kernel)
theorem orb_493_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 493 = true :=
  VSym.of_range' (f := fun i => d.orb i 493) 96 192 (by decide +kernel)
theorem orb_493_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 493 = true :=
  VSym.of_range' (f := fun i => d.orb i 493) 192 288 (by decide +kernel)
theorem orb_493_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 493 = true :=
  VSym.of_range' (f := fun i => d.orb i 493) 288 384 (by decide +kernel)
theorem orb_493_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 493 = true :=
  VSym.of_range' (f := fun i => d.orb i 493) 384 480 (by decide +kernel)
theorem orb_493_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 493 = true :=
  VSym.of_range' (f := fun i => d.orb i 493) 480 576 (by decide +kernel)
theorem orb_493_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 493 = true :=
  VSym.of_range' (f := fun i => d.orb i 493) 576 672 (by decide +kernel)
theorem orb_493_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 493 = true :=
  VSym.of_range' (f := fun i => d.orb i 493) 672 687 (by decide +kernel)
theorem orb_494_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 494 = true :=
  VSym.of_range' (f := fun i => d.orb i 494) 0 96 (by decide +kernel)
theorem orb_494_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 494 = true :=
  VSym.of_range' (f := fun i => d.orb i 494) 96 192 (by decide +kernel)
theorem orb_494_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 494 = true :=
  VSym.of_range' (f := fun i => d.orb i 494) 192 288 (by decide +kernel)
theorem orb_494_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 494 = true :=
  VSym.of_range' (f := fun i => d.orb i 494) 288 384 (by decide +kernel)
theorem orb_494_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 494 = true :=
  VSym.of_range' (f := fun i => d.orb i 494) 384 480 (by decide +kernel)
theorem orb_494_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 494 = true :=
  VSym.of_range' (f := fun i => d.orb i 494) 480 576 (by decide +kernel)
theorem orb_494_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 494 = true :=
  VSym.of_range' (f := fun i => d.orb i 494) 576 672 (by decide +kernel)
theorem orb_494_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 494 = true :=
  VSym.of_range' (f := fun i => d.orb i 494) 672 687 (by decide +kernel)
end VSym7
