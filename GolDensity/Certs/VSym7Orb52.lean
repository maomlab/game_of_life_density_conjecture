import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 468..476. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_468_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 468 = true :=
  VSym.of_range' (f := fun i => d.orb i 468) 0 96 (by decide +kernel)
theorem orb_468_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 468 = true :=
  VSym.of_range' (f := fun i => d.orb i 468) 96 192 (by decide +kernel)
theorem orb_468_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 468 = true :=
  VSym.of_range' (f := fun i => d.orb i 468) 192 288 (by decide +kernel)
theorem orb_468_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 468 = true :=
  VSym.of_range' (f := fun i => d.orb i 468) 288 384 (by decide +kernel)
theorem orb_468_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 468 = true :=
  VSym.of_range' (f := fun i => d.orb i 468) 384 480 (by decide +kernel)
theorem orb_468_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 468 = true :=
  VSym.of_range' (f := fun i => d.orb i 468) 480 576 (by decide +kernel)
theorem orb_468_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 468 = true :=
  VSym.of_range' (f := fun i => d.orb i 468) 576 672 (by decide +kernel)
theorem orb_468_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 468 = true :=
  VSym.of_range' (f := fun i => d.orb i 468) 672 687 (by decide +kernel)
theorem orb_469_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 469 = true :=
  VSym.of_range' (f := fun i => d.orb i 469) 0 96 (by decide +kernel)
theorem orb_469_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 469 = true :=
  VSym.of_range' (f := fun i => d.orb i 469) 96 192 (by decide +kernel)
theorem orb_469_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 469 = true :=
  VSym.of_range' (f := fun i => d.orb i 469) 192 288 (by decide +kernel)
theorem orb_469_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 469 = true :=
  VSym.of_range' (f := fun i => d.orb i 469) 288 384 (by decide +kernel)
theorem orb_469_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 469 = true :=
  VSym.of_range' (f := fun i => d.orb i 469) 384 480 (by decide +kernel)
theorem orb_469_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 469 = true :=
  VSym.of_range' (f := fun i => d.orb i 469) 480 576 (by decide +kernel)
theorem orb_469_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 469 = true :=
  VSym.of_range' (f := fun i => d.orb i 469) 576 672 (by decide +kernel)
theorem orb_469_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 469 = true :=
  VSym.of_range' (f := fun i => d.orb i 469) 672 687 (by decide +kernel)
theorem orb_470_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 470 = true :=
  VSym.of_range' (f := fun i => d.orb i 470) 0 96 (by decide +kernel)
theorem orb_470_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 470 = true :=
  VSym.of_range' (f := fun i => d.orb i 470) 96 192 (by decide +kernel)
theorem orb_470_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 470 = true :=
  VSym.of_range' (f := fun i => d.orb i 470) 192 288 (by decide +kernel)
theorem orb_470_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 470 = true :=
  VSym.of_range' (f := fun i => d.orb i 470) 288 384 (by decide +kernel)
theorem orb_470_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 470 = true :=
  VSym.of_range' (f := fun i => d.orb i 470) 384 480 (by decide +kernel)
theorem orb_470_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 470 = true :=
  VSym.of_range' (f := fun i => d.orb i 470) 480 576 (by decide +kernel)
theorem orb_470_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 470 = true :=
  VSym.of_range' (f := fun i => d.orb i 470) 576 672 (by decide +kernel)
theorem orb_470_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 470 = true :=
  VSym.of_range' (f := fun i => d.orb i 470) 672 687 (by decide +kernel)
theorem orb_471_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 471 = true :=
  VSym.of_range' (f := fun i => d.orb i 471) 0 96 (by decide +kernel)
theorem orb_471_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 471 = true :=
  VSym.of_range' (f := fun i => d.orb i 471) 96 192 (by decide +kernel)
theorem orb_471_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 471 = true :=
  VSym.of_range' (f := fun i => d.orb i 471) 192 288 (by decide +kernel)
theorem orb_471_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 471 = true :=
  VSym.of_range' (f := fun i => d.orb i 471) 288 384 (by decide +kernel)
theorem orb_471_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 471 = true :=
  VSym.of_range' (f := fun i => d.orb i 471) 384 480 (by decide +kernel)
theorem orb_471_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 471 = true :=
  VSym.of_range' (f := fun i => d.orb i 471) 480 576 (by decide +kernel)
theorem orb_471_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 471 = true :=
  VSym.of_range' (f := fun i => d.orb i 471) 576 672 (by decide +kernel)
theorem orb_471_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 471 = true :=
  VSym.of_range' (f := fun i => d.orb i 471) 672 687 (by decide +kernel)
theorem orb_472_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 472 = true :=
  VSym.of_range' (f := fun i => d.orb i 472) 0 96 (by decide +kernel)
theorem orb_472_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 472 = true :=
  VSym.of_range' (f := fun i => d.orb i 472) 96 192 (by decide +kernel)
theorem orb_472_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 472 = true :=
  VSym.of_range' (f := fun i => d.orb i 472) 192 288 (by decide +kernel)
theorem orb_472_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 472 = true :=
  VSym.of_range' (f := fun i => d.orb i 472) 288 384 (by decide +kernel)
theorem orb_472_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 472 = true :=
  VSym.of_range' (f := fun i => d.orb i 472) 384 480 (by decide +kernel)
theorem orb_472_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 472 = true :=
  VSym.of_range' (f := fun i => d.orb i 472) 480 576 (by decide +kernel)
theorem orb_472_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 472 = true :=
  VSym.of_range' (f := fun i => d.orb i 472) 576 672 (by decide +kernel)
theorem orb_472_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 472 = true :=
  VSym.of_range' (f := fun i => d.orb i 472) 672 687 (by decide +kernel)
theorem orb_473_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 473 = true :=
  VSym.of_range' (f := fun i => d.orb i 473) 0 96 (by decide +kernel)
theorem orb_473_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 473 = true :=
  VSym.of_range' (f := fun i => d.orb i 473) 96 192 (by decide +kernel)
theorem orb_473_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 473 = true :=
  VSym.of_range' (f := fun i => d.orb i 473) 192 288 (by decide +kernel)
theorem orb_473_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 473 = true :=
  VSym.of_range' (f := fun i => d.orb i 473) 288 384 (by decide +kernel)
theorem orb_473_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 473 = true :=
  VSym.of_range' (f := fun i => d.orb i 473) 384 480 (by decide +kernel)
theorem orb_473_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 473 = true :=
  VSym.of_range' (f := fun i => d.orb i 473) 480 576 (by decide +kernel)
theorem orb_473_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 473 = true :=
  VSym.of_range' (f := fun i => d.orb i 473) 576 672 (by decide +kernel)
theorem orb_473_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 473 = true :=
  VSym.of_range' (f := fun i => d.orb i 473) 672 687 (by decide +kernel)
theorem orb_474_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 474 = true :=
  VSym.of_range' (f := fun i => d.orb i 474) 0 96 (by decide +kernel)
theorem orb_474_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 474 = true :=
  VSym.of_range' (f := fun i => d.orb i 474) 96 192 (by decide +kernel)
theorem orb_474_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 474 = true :=
  VSym.of_range' (f := fun i => d.orb i 474) 192 288 (by decide +kernel)
theorem orb_474_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 474 = true :=
  VSym.of_range' (f := fun i => d.orb i 474) 288 384 (by decide +kernel)
theorem orb_474_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 474 = true :=
  VSym.of_range' (f := fun i => d.orb i 474) 384 480 (by decide +kernel)
theorem orb_474_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 474 = true :=
  VSym.of_range' (f := fun i => d.orb i 474) 480 576 (by decide +kernel)
theorem orb_474_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 474 = true :=
  VSym.of_range' (f := fun i => d.orb i 474) 576 672 (by decide +kernel)
theorem orb_474_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 474 = true :=
  VSym.of_range' (f := fun i => d.orb i 474) 672 687 (by decide +kernel)
theorem orb_475_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 475 = true :=
  VSym.of_range' (f := fun i => d.orb i 475) 0 96 (by decide +kernel)
theorem orb_475_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 475 = true :=
  VSym.of_range' (f := fun i => d.orb i 475) 96 192 (by decide +kernel)
theorem orb_475_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 475 = true :=
  VSym.of_range' (f := fun i => d.orb i 475) 192 288 (by decide +kernel)
theorem orb_475_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 475 = true :=
  VSym.of_range' (f := fun i => d.orb i 475) 288 384 (by decide +kernel)
theorem orb_475_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 475 = true :=
  VSym.of_range' (f := fun i => d.orb i 475) 384 480 (by decide +kernel)
theorem orb_475_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 475 = true :=
  VSym.of_range' (f := fun i => d.orb i 475) 480 576 (by decide +kernel)
theorem orb_475_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 475 = true :=
  VSym.of_range' (f := fun i => d.orb i 475) 576 672 (by decide +kernel)
theorem orb_475_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 475 = true :=
  VSym.of_range' (f := fun i => d.orb i 475) 672 687 (by decide +kernel)
theorem orb_476_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 476 = true :=
  VSym.of_range' (f := fun i => d.orb i 476) 0 96 (by decide +kernel)
theorem orb_476_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 476 = true :=
  VSym.of_range' (f := fun i => d.orb i 476) 96 192 (by decide +kernel)
theorem orb_476_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 476 = true :=
  VSym.of_range' (f := fun i => d.orb i 476) 192 288 (by decide +kernel)
theorem orb_476_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 476 = true :=
  VSym.of_range' (f := fun i => d.orb i 476) 288 384 (by decide +kernel)
theorem orb_476_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 476 = true :=
  VSym.of_range' (f := fun i => d.orb i 476) 384 480 (by decide +kernel)
theorem orb_476_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 476 = true :=
  VSym.of_range' (f := fun i => d.orb i 476) 480 576 (by decide +kernel)
theorem orb_476_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 476 = true :=
  VSym.of_range' (f := fun i => d.orb i 476) 576 672 (by decide +kernel)
theorem orb_476_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 476 = true :=
  VSym.of_range' (f := fun i => d.orb i 476) 672 687 (by decide +kernel)
end VSym7
