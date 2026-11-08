import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 477..485. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_477_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 477 = true :=
  VSym.of_range' (f := fun i => d.orb i 477) 0 96 (by decide +kernel)
theorem orb_477_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 477 = true :=
  VSym.of_range' (f := fun i => d.orb i 477) 96 192 (by decide +kernel)
theorem orb_477_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 477 = true :=
  VSym.of_range' (f := fun i => d.orb i 477) 192 288 (by decide +kernel)
theorem orb_477_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 477 = true :=
  VSym.of_range' (f := fun i => d.orb i 477) 288 384 (by decide +kernel)
theorem orb_477_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 477 = true :=
  VSym.of_range' (f := fun i => d.orb i 477) 384 480 (by decide +kernel)
theorem orb_477_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 477 = true :=
  VSym.of_range' (f := fun i => d.orb i 477) 480 576 (by decide +kernel)
theorem orb_477_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 477 = true :=
  VSym.of_range' (f := fun i => d.orb i 477) 576 672 (by decide +kernel)
theorem orb_477_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 477 = true :=
  VSym.of_range' (f := fun i => d.orb i 477) 672 687 (by decide +kernel)
theorem orb_478_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 478 = true :=
  VSym.of_range' (f := fun i => d.orb i 478) 0 96 (by decide +kernel)
theorem orb_478_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 478 = true :=
  VSym.of_range' (f := fun i => d.orb i 478) 96 192 (by decide +kernel)
theorem orb_478_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 478 = true :=
  VSym.of_range' (f := fun i => d.orb i 478) 192 288 (by decide +kernel)
theorem orb_478_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 478 = true :=
  VSym.of_range' (f := fun i => d.orb i 478) 288 384 (by decide +kernel)
theorem orb_478_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 478 = true :=
  VSym.of_range' (f := fun i => d.orb i 478) 384 480 (by decide +kernel)
theorem orb_478_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 478 = true :=
  VSym.of_range' (f := fun i => d.orb i 478) 480 576 (by decide +kernel)
theorem orb_478_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 478 = true :=
  VSym.of_range' (f := fun i => d.orb i 478) 576 672 (by decide +kernel)
theorem orb_478_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 478 = true :=
  VSym.of_range' (f := fun i => d.orb i 478) 672 687 (by decide +kernel)
theorem orb_479_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 479 = true :=
  VSym.of_range' (f := fun i => d.orb i 479) 0 96 (by decide +kernel)
theorem orb_479_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 479 = true :=
  VSym.of_range' (f := fun i => d.orb i 479) 96 192 (by decide +kernel)
theorem orb_479_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 479 = true :=
  VSym.of_range' (f := fun i => d.orb i 479) 192 288 (by decide +kernel)
theorem orb_479_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 479 = true :=
  VSym.of_range' (f := fun i => d.orb i 479) 288 384 (by decide +kernel)
theorem orb_479_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 479 = true :=
  VSym.of_range' (f := fun i => d.orb i 479) 384 480 (by decide +kernel)
theorem orb_479_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 479 = true :=
  VSym.of_range' (f := fun i => d.orb i 479) 480 576 (by decide +kernel)
theorem orb_479_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 479 = true :=
  VSym.of_range' (f := fun i => d.orb i 479) 576 672 (by decide +kernel)
theorem orb_479_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 479 = true :=
  VSym.of_range' (f := fun i => d.orb i 479) 672 687 (by decide +kernel)
theorem orb_480_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 480 = true :=
  VSym.of_range' (f := fun i => d.orb i 480) 0 96 (by decide +kernel)
theorem orb_480_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 480 = true :=
  VSym.of_range' (f := fun i => d.orb i 480) 96 192 (by decide +kernel)
theorem orb_480_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 480 = true :=
  VSym.of_range' (f := fun i => d.orb i 480) 192 288 (by decide +kernel)
theorem orb_480_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 480 = true :=
  VSym.of_range' (f := fun i => d.orb i 480) 288 384 (by decide +kernel)
theorem orb_480_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 480 = true :=
  VSym.of_range' (f := fun i => d.orb i 480) 384 480 (by decide +kernel)
theorem orb_480_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 480 = true :=
  VSym.of_range' (f := fun i => d.orb i 480) 480 576 (by decide +kernel)
theorem orb_480_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 480 = true :=
  VSym.of_range' (f := fun i => d.orb i 480) 576 672 (by decide +kernel)
theorem orb_480_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 480 = true :=
  VSym.of_range' (f := fun i => d.orb i 480) 672 687 (by decide +kernel)
theorem orb_481_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 481 = true :=
  VSym.of_range' (f := fun i => d.orb i 481) 0 96 (by decide +kernel)
theorem orb_481_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 481 = true :=
  VSym.of_range' (f := fun i => d.orb i 481) 96 192 (by decide +kernel)
theorem orb_481_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 481 = true :=
  VSym.of_range' (f := fun i => d.orb i 481) 192 288 (by decide +kernel)
theorem orb_481_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 481 = true :=
  VSym.of_range' (f := fun i => d.orb i 481) 288 384 (by decide +kernel)
theorem orb_481_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 481 = true :=
  VSym.of_range' (f := fun i => d.orb i 481) 384 480 (by decide +kernel)
theorem orb_481_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 481 = true :=
  VSym.of_range' (f := fun i => d.orb i 481) 480 576 (by decide +kernel)
theorem orb_481_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 481 = true :=
  VSym.of_range' (f := fun i => d.orb i 481) 576 672 (by decide +kernel)
theorem orb_481_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 481 = true :=
  VSym.of_range' (f := fun i => d.orb i 481) 672 687 (by decide +kernel)
theorem orb_482_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 482 = true :=
  VSym.of_range' (f := fun i => d.orb i 482) 0 96 (by decide +kernel)
theorem orb_482_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 482 = true :=
  VSym.of_range' (f := fun i => d.orb i 482) 96 192 (by decide +kernel)
theorem orb_482_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 482 = true :=
  VSym.of_range' (f := fun i => d.orb i 482) 192 288 (by decide +kernel)
theorem orb_482_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 482 = true :=
  VSym.of_range' (f := fun i => d.orb i 482) 288 384 (by decide +kernel)
theorem orb_482_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 482 = true :=
  VSym.of_range' (f := fun i => d.orb i 482) 384 480 (by decide +kernel)
theorem orb_482_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 482 = true :=
  VSym.of_range' (f := fun i => d.orb i 482) 480 576 (by decide +kernel)
theorem orb_482_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 482 = true :=
  VSym.of_range' (f := fun i => d.orb i 482) 576 672 (by decide +kernel)
theorem orb_482_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 482 = true :=
  VSym.of_range' (f := fun i => d.orb i 482) 672 687 (by decide +kernel)
theorem orb_483_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 483 = true :=
  VSym.of_range' (f := fun i => d.orb i 483) 0 96 (by decide +kernel)
theorem orb_483_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 483 = true :=
  VSym.of_range' (f := fun i => d.orb i 483) 96 192 (by decide +kernel)
theorem orb_483_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 483 = true :=
  VSym.of_range' (f := fun i => d.orb i 483) 192 288 (by decide +kernel)
theorem orb_483_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 483 = true :=
  VSym.of_range' (f := fun i => d.orb i 483) 288 384 (by decide +kernel)
theorem orb_483_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 483 = true :=
  VSym.of_range' (f := fun i => d.orb i 483) 384 480 (by decide +kernel)
theorem orb_483_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 483 = true :=
  VSym.of_range' (f := fun i => d.orb i 483) 480 576 (by decide +kernel)
theorem orb_483_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 483 = true :=
  VSym.of_range' (f := fun i => d.orb i 483) 576 672 (by decide +kernel)
theorem orb_483_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 483 = true :=
  VSym.of_range' (f := fun i => d.orb i 483) 672 687 (by decide +kernel)
theorem orb_484_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 484 = true :=
  VSym.of_range' (f := fun i => d.orb i 484) 0 96 (by decide +kernel)
theorem orb_484_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 484 = true :=
  VSym.of_range' (f := fun i => d.orb i 484) 96 192 (by decide +kernel)
theorem orb_484_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 484 = true :=
  VSym.of_range' (f := fun i => d.orb i 484) 192 288 (by decide +kernel)
theorem orb_484_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 484 = true :=
  VSym.of_range' (f := fun i => d.orb i 484) 288 384 (by decide +kernel)
theorem orb_484_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 484 = true :=
  VSym.of_range' (f := fun i => d.orb i 484) 384 480 (by decide +kernel)
theorem orb_484_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 484 = true :=
  VSym.of_range' (f := fun i => d.orb i 484) 480 576 (by decide +kernel)
theorem orb_484_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 484 = true :=
  VSym.of_range' (f := fun i => d.orb i 484) 576 672 (by decide +kernel)
theorem orb_484_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 484 = true :=
  VSym.of_range' (f := fun i => d.orb i 484) 672 687 (by decide +kernel)
theorem orb_485_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 485 = true :=
  VSym.of_range' (f := fun i => d.orb i 485) 0 96 (by decide +kernel)
theorem orb_485_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 485 = true :=
  VSym.of_range' (f := fun i => d.orb i 485) 96 192 (by decide +kernel)
theorem orb_485_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 485 = true :=
  VSym.of_range' (f := fun i => d.orb i 485) 192 288 (by decide +kernel)
theorem orb_485_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 485 = true :=
  VSym.of_range' (f := fun i => d.orb i 485) 288 384 (by decide +kernel)
theorem orb_485_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 485 = true :=
  VSym.of_range' (f := fun i => d.orb i 485) 384 480 (by decide +kernel)
theorem orb_485_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 485 = true :=
  VSym.of_range' (f := fun i => d.orb i 485) 480 576 (by decide +kernel)
theorem orb_485_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 485 = true :=
  VSym.of_range' (f := fun i => d.orb i 485) 576 672 (by decide +kernel)
theorem orb_485_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 485 = true :=
  VSym.of_range' (f := fun i => d.orb i 485) 672 687 (by decide +kernel)
end VSym7
