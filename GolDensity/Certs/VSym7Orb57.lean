import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 513..521. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_513_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 513 = true :=
  VSym.of_range' (f := fun i => d.orb i 513) 0 96 (by decide +kernel)
theorem orb_513_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 513 = true :=
  VSym.of_range' (f := fun i => d.orb i 513) 96 192 (by decide +kernel)
theorem orb_513_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 513 = true :=
  VSym.of_range' (f := fun i => d.orb i 513) 192 288 (by decide +kernel)
theorem orb_513_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 513 = true :=
  VSym.of_range' (f := fun i => d.orb i 513) 288 384 (by decide +kernel)
theorem orb_513_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 513 = true :=
  VSym.of_range' (f := fun i => d.orb i 513) 384 480 (by decide +kernel)
theorem orb_513_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 513 = true :=
  VSym.of_range' (f := fun i => d.orb i 513) 480 576 (by decide +kernel)
theorem orb_513_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 513 = true :=
  VSym.of_range' (f := fun i => d.orb i 513) 576 672 (by decide +kernel)
theorem orb_513_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 513 = true :=
  VSym.of_range' (f := fun i => d.orb i 513) 672 687 (by decide +kernel)
theorem orb_514_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 514 = true :=
  VSym.of_range' (f := fun i => d.orb i 514) 0 96 (by decide +kernel)
theorem orb_514_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 514 = true :=
  VSym.of_range' (f := fun i => d.orb i 514) 96 192 (by decide +kernel)
theorem orb_514_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 514 = true :=
  VSym.of_range' (f := fun i => d.orb i 514) 192 288 (by decide +kernel)
theorem orb_514_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 514 = true :=
  VSym.of_range' (f := fun i => d.orb i 514) 288 384 (by decide +kernel)
theorem orb_514_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 514 = true :=
  VSym.of_range' (f := fun i => d.orb i 514) 384 480 (by decide +kernel)
theorem orb_514_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 514 = true :=
  VSym.of_range' (f := fun i => d.orb i 514) 480 576 (by decide +kernel)
theorem orb_514_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 514 = true :=
  VSym.of_range' (f := fun i => d.orb i 514) 576 672 (by decide +kernel)
theorem orb_514_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 514 = true :=
  VSym.of_range' (f := fun i => d.orb i 514) 672 687 (by decide +kernel)
theorem orb_515_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 515 = true :=
  VSym.of_range' (f := fun i => d.orb i 515) 0 96 (by decide +kernel)
theorem orb_515_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 515 = true :=
  VSym.of_range' (f := fun i => d.orb i 515) 96 192 (by decide +kernel)
theorem orb_515_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 515 = true :=
  VSym.of_range' (f := fun i => d.orb i 515) 192 288 (by decide +kernel)
theorem orb_515_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 515 = true :=
  VSym.of_range' (f := fun i => d.orb i 515) 288 384 (by decide +kernel)
theorem orb_515_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 515 = true :=
  VSym.of_range' (f := fun i => d.orb i 515) 384 480 (by decide +kernel)
theorem orb_515_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 515 = true :=
  VSym.of_range' (f := fun i => d.orb i 515) 480 576 (by decide +kernel)
theorem orb_515_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 515 = true :=
  VSym.of_range' (f := fun i => d.orb i 515) 576 672 (by decide +kernel)
theorem orb_515_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 515 = true :=
  VSym.of_range' (f := fun i => d.orb i 515) 672 687 (by decide +kernel)
theorem orb_516_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 516 = true :=
  VSym.of_range' (f := fun i => d.orb i 516) 0 96 (by decide +kernel)
theorem orb_516_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 516 = true :=
  VSym.of_range' (f := fun i => d.orb i 516) 96 192 (by decide +kernel)
theorem orb_516_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 516 = true :=
  VSym.of_range' (f := fun i => d.orb i 516) 192 288 (by decide +kernel)
theorem orb_516_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 516 = true :=
  VSym.of_range' (f := fun i => d.orb i 516) 288 384 (by decide +kernel)
theorem orb_516_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 516 = true :=
  VSym.of_range' (f := fun i => d.orb i 516) 384 480 (by decide +kernel)
theorem orb_516_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 516 = true :=
  VSym.of_range' (f := fun i => d.orb i 516) 480 576 (by decide +kernel)
theorem orb_516_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 516 = true :=
  VSym.of_range' (f := fun i => d.orb i 516) 576 672 (by decide +kernel)
theorem orb_516_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 516 = true :=
  VSym.of_range' (f := fun i => d.orb i 516) 672 687 (by decide +kernel)
theorem orb_517_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 517 = true :=
  VSym.of_range' (f := fun i => d.orb i 517) 0 96 (by decide +kernel)
theorem orb_517_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 517 = true :=
  VSym.of_range' (f := fun i => d.orb i 517) 96 192 (by decide +kernel)
theorem orb_517_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 517 = true :=
  VSym.of_range' (f := fun i => d.orb i 517) 192 288 (by decide +kernel)
theorem orb_517_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 517 = true :=
  VSym.of_range' (f := fun i => d.orb i 517) 288 384 (by decide +kernel)
theorem orb_517_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 517 = true :=
  VSym.of_range' (f := fun i => d.orb i 517) 384 480 (by decide +kernel)
theorem orb_517_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 517 = true :=
  VSym.of_range' (f := fun i => d.orb i 517) 480 576 (by decide +kernel)
theorem orb_517_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 517 = true :=
  VSym.of_range' (f := fun i => d.orb i 517) 576 672 (by decide +kernel)
theorem orb_517_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 517 = true :=
  VSym.of_range' (f := fun i => d.orb i 517) 672 687 (by decide +kernel)
theorem orb_518_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 518 = true :=
  VSym.of_range' (f := fun i => d.orb i 518) 0 96 (by decide +kernel)
theorem orb_518_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 518 = true :=
  VSym.of_range' (f := fun i => d.orb i 518) 96 192 (by decide +kernel)
theorem orb_518_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 518 = true :=
  VSym.of_range' (f := fun i => d.orb i 518) 192 288 (by decide +kernel)
theorem orb_518_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 518 = true :=
  VSym.of_range' (f := fun i => d.orb i 518) 288 384 (by decide +kernel)
theorem orb_518_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 518 = true :=
  VSym.of_range' (f := fun i => d.orb i 518) 384 480 (by decide +kernel)
theorem orb_518_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 518 = true :=
  VSym.of_range' (f := fun i => d.orb i 518) 480 576 (by decide +kernel)
theorem orb_518_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 518 = true :=
  VSym.of_range' (f := fun i => d.orb i 518) 576 672 (by decide +kernel)
theorem orb_518_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 518 = true :=
  VSym.of_range' (f := fun i => d.orb i 518) 672 687 (by decide +kernel)
theorem orb_519_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 519 = true :=
  VSym.of_range' (f := fun i => d.orb i 519) 0 96 (by decide +kernel)
theorem orb_519_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 519 = true :=
  VSym.of_range' (f := fun i => d.orb i 519) 96 192 (by decide +kernel)
theorem orb_519_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 519 = true :=
  VSym.of_range' (f := fun i => d.orb i 519) 192 288 (by decide +kernel)
theorem orb_519_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 519 = true :=
  VSym.of_range' (f := fun i => d.orb i 519) 288 384 (by decide +kernel)
theorem orb_519_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 519 = true :=
  VSym.of_range' (f := fun i => d.orb i 519) 384 480 (by decide +kernel)
theorem orb_519_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 519 = true :=
  VSym.of_range' (f := fun i => d.orb i 519) 480 576 (by decide +kernel)
theorem orb_519_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 519 = true :=
  VSym.of_range' (f := fun i => d.orb i 519) 576 672 (by decide +kernel)
theorem orb_519_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 519 = true :=
  VSym.of_range' (f := fun i => d.orb i 519) 672 687 (by decide +kernel)
theorem orb_520_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 520 = true :=
  VSym.of_range' (f := fun i => d.orb i 520) 0 96 (by decide +kernel)
theorem orb_520_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 520 = true :=
  VSym.of_range' (f := fun i => d.orb i 520) 96 192 (by decide +kernel)
theorem orb_520_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 520 = true :=
  VSym.of_range' (f := fun i => d.orb i 520) 192 288 (by decide +kernel)
theorem orb_520_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 520 = true :=
  VSym.of_range' (f := fun i => d.orb i 520) 288 384 (by decide +kernel)
theorem orb_520_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 520 = true :=
  VSym.of_range' (f := fun i => d.orb i 520) 384 480 (by decide +kernel)
theorem orb_520_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 520 = true :=
  VSym.of_range' (f := fun i => d.orb i 520) 480 576 (by decide +kernel)
theorem orb_520_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 520 = true :=
  VSym.of_range' (f := fun i => d.orb i 520) 576 672 (by decide +kernel)
theorem orb_520_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 520 = true :=
  VSym.of_range' (f := fun i => d.orb i 520) 672 687 (by decide +kernel)
theorem orb_521_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 521 = true :=
  VSym.of_range' (f := fun i => d.orb i 521) 0 96 (by decide +kernel)
theorem orb_521_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 521 = true :=
  VSym.of_range' (f := fun i => d.orb i 521) 96 192 (by decide +kernel)
theorem orb_521_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 521 = true :=
  VSym.of_range' (f := fun i => d.orb i 521) 192 288 (by decide +kernel)
theorem orb_521_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 521 = true :=
  VSym.of_range' (f := fun i => d.orb i 521) 288 384 (by decide +kernel)
theorem orb_521_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 521 = true :=
  VSym.of_range' (f := fun i => d.orb i 521) 384 480 (by decide +kernel)
theorem orb_521_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 521 = true :=
  VSym.of_range' (f := fun i => d.orb i 521) 480 576 (by decide +kernel)
theorem orb_521_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 521 = true :=
  VSym.of_range' (f := fun i => d.orb i 521) 576 672 (by decide +kernel)
theorem orb_521_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 521 = true :=
  VSym.of_range' (f := fun i => d.orb i 521) 672 687 (by decide +kernel)
end VSym7
