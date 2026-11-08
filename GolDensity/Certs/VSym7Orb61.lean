import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 549..557. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_549_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 549 = true :=
  VSym.of_range' (f := fun i => d.orb i 549) 0 96 (by decide +kernel)
theorem orb_549_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 549 = true :=
  VSym.of_range' (f := fun i => d.orb i 549) 96 192 (by decide +kernel)
theorem orb_549_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 549 = true :=
  VSym.of_range' (f := fun i => d.orb i 549) 192 288 (by decide +kernel)
theorem orb_549_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 549 = true :=
  VSym.of_range' (f := fun i => d.orb i 549) 288 384 (by decide +kernel)
theorem orb_549_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 549 = true :=
  VSym.of_range' (f := fun i => d.orb i 549) 384 480 (by decide +kernel)
theorem orb_549_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 549 = true :=
  VSym.of_range' (f := fun i => d.orb i 549) 480 576 (by decide +kernel)
theorem orb_549_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 549 = true :=
  VSym.of_range' (f := fun i => d.orb i 549) 576 672 (by decide +kernel)
theorem orb_549_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 549 = true :=
  VSym.of_range' (f := fun i => d.orb i 549) 672 687 (by decide +kernel)
theorem orb_550_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 550 = true :=
  VSym.of_range' (f := fun i => d.orb i 550) 0 96 (by decide +kernel)
theorem orb_550_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 550 = true :=
  VSym.of_range' (f := fun i => d.orb i 550) 96 192 (by decide +kernel)
theorem orb_550_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 550 = true :=
  VSym.of_range' (f := fun i => d.orb i 550) 192 288 (by decide +kernel)
theorem orb_550_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 550 = true :=
  VSym.of_range' (f := fun i => d.orb i 550) 288 384 (by decide +kernel)
theorem orb_550_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 550 = true :=
  VSym.of_range' (f := fun i => d.orb i 550) 384 480 (by decide +kernel)
theorem orb_550_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 550 = true :=
  VSym.of_range' (f := fun i => d.orb i 550) 480 576 (by decide +kernel)
theorem orb_550_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 550 = true :=
  VSym.of_range' (f := fun i => d.orb i 550) 576 672 (by decide +kernel)
theorem orb_550_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 550 = true :=
  VSym.of_range' (f := fun i => d.orb i 550) 672 687 (by decide +kernel)
theorem orb_551_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 551 = true :=
  VSym.of_range' (f := fun i => d.orb i 551) 0 96 (by decide +kernel)
theorem orb_551_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 551 = true :=
  VSym.of_range' (f := fun i => d.orb i 551) 96 192 (by decide +kernel)
theorem orb_551_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 551 = true :=
  VSym.of_range' (f := fun i => d.orb i 551) 192 288 (by decide +kernel)
theorem orb_551_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 551 = true :=
  VSym.of_range' (f := fun i => d.orb i 551) 288 384 (by decide +kernel)
theorem orb_551_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 551 = true :=
  VSym.of_range' (f := fun i => d.orb i 551) 384 480 (by decide +kernel)
theorem orb_551_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 551 = true :=
  VSym.of_range' (f := fun i => d.orb i 551) 480 576 (by decide +kernel)
theorem orb_551_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 551 = true :=
  VSym.of_range' (f := fun i => d.orb i 551) 576 672 (by decide +kernel)
theorem orb_551_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 551 = true :=
  VSym.of_range' (f := fun i => d.orb i 551) 672 687 (by decide +kernel)
theorem orb_552_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 552 = true :=
  VSym.of_range' (f := fun i => d.orb i 552) 0 96 (by decide +kernel)
theorem orb_552_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 552 = true :=
  VSym.of_range' (f := fun i => d.orb i 552) 96 192 (by decide +kernel)
theorem orb_552_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 552 = true :=
  VSym.of_range' (f := fun i => d.orb i 552) 192 288 (by decide +kernel)
theorem orb_552_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 552 = true :=
  VSym.of_range' (f := fun i => d.orb i 552) 288 384 (by decide +kernel)
theorem orb_552_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 552 = true :=
  VSym.of_range' (f := fun i => d.orb i 552) 384 480 (by decide +kernel)
theorem orb_552_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 552 = true :=
  VSym.of_range' (f := fun i => d.orb i 552) 480 576 (by decide +kernel)
theorem orb_552_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 552 = true :=
  VSym.of_range' (f := fun i => d.orb i 552) 576 672 (by decide +kernel)
theorem orb_552_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 552 = true :=
  VSym.of_range' (f := fun i => d.orb i 552) 672 687 (by decide +kernel)
theorem orb_553_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 553 = true :=
  VSym.of_range' (f := fun i => d.orb i 553) 0 96 (by decide +kernel)
theorem orb_553_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 553 = true :=
  VSym.of_range' (f := fun i => d.orb i 553) 96 192 (by decide +kernel)
theorem orb_553_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 553 = true :=
  VSym.of_range' (f := fun i => d.orb i 553) 192 288 (by decide +kernel)
theorem orb_553_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 553 = true :=
  VSym.of_range' (f := fun i => d.orb i 553) 288 384 (by decide +kernel)
theorem orb_553_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 553 = true :=
  VSym.of_range' (f := fun i => d.orb i 553) 384 480 (by decide +kernel)
theorem orb_553_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 553 = true :=
  VSym.of_range' (f := fun i => d.orb i 553) 480 576 (by decide +kernel)
theorem orb_553_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 553 = true :=
  VSym.of_range' (f := fun i => d.orb i 553) 576 672 (by decide +kernel)
theorem orb_553_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 553 = true :=
  VSym.of_range' (f := fun i => d.orb i 553) 672 687 (by decide +kernel)
theorem orb_554_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 554 = true :=
  VSym.of_range' (f := fun i => d.orb i 554) 0 96 (by decide +kernel)
theorem orb_554_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 554 = true :=
  VSym.of_range' (f := fun i => d.orb i 554) 96 192 (by decide +kernel)
theorem orb_554_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 554 = true :=
  VSym.of_range' (f := fun i => d.orb i 554) 192 288 (by decide +kernel)
theorem orb_554_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 554 = true :=
  VSym.of_range' (f := fun i => d.orb i 554) 288 384 (by decide +kernel)
theorem orb_554_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 554 = true :=
  VSym.of_range' (f := fun i => d.orb i 554) 384 480 (by decide +kernel)
theorem orb_554_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 554 = true :=
  VSym.of_range' (f := fun i => d.orb i 554) 480 576 (by decide +kernel)
theorem orb_554_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 554 = true :=
  VSym.of_range' (f := fun i => d.orb i 554) 576 672 (by decide +kernel)
theorem orb_554_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 554 = true :=
  VSym.of_range' (f := fun i => d.orb i 554) 672 687 (by decide +kernel)
theorem orb_555_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 555 = true :=
  VSym.of_range' (f := fun i => d.orb i 555) 0 96 (by decide +kernel)
theorem orb_555_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 555 = true :=
  VSym.of_range' (f := fun i => d.orb i 555) 96 192 (by decide +kernel)
theorem orb_555_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 555 = true :=
  VSym.of_range' (f := fun i => d.orb i 555) 192 288 (by decide +kernel)
theorem orb_555_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 555 = true :=
  VSym.of_range' (f := fun i => d.orb i 555) 288 384 (by decide +kernel)
theorem orb_555_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 555 = true :=
  VSym.of_range' (f := fun i => d.orb i 555) 384 480 (by decide +kernel)
theorem orb_555_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 555 = true :=
  VSym.of_range' (f := fun i => d.orb i 555) 480 576 (by decide +kernel)
theorem orb_555_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 555 = true :=
  VSym.of_range' (f := fun i => d.orb i 555) 576 672 (by decide +kernel)
theorem orb_555_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 555 = true :=
  VSym.of_range' (f := fun i => d.orb i 555) 672 687 (by decide +kernel)
theorem orb_556_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 556 = true :=
  VSym.of_range' (f := fun i => d.orb i 556) 0 96 (by decide +kernel)
theorem orb_556_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 556 = true :=
  VSym.of_range' (f := fun i => d.orb i 556) 96 192 (by decide +kernel)
theorem orb_556_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 556 = true :=
  VSym.of_range' (f := fun i => d.orb i 556) 192 288 (by decide +kernel)
theorem orb_556_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 556 = true :=
  VSym.of_range' (f := fun i => d.orb i 556) 288 384 (by decide +kernel)
theorem orb_556_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 556 = true :=
  VSym.of_range' (f := fun i => d.orb i 556) 384 480 (by decide +kernel)
theorem orb_556_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 556 = true :=
  VSym.of_range' (f := fun i => d.orb i 556) 480 576 (by decide +kernel)
theorem orb_556_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 556 = true :=
  VSym.of_range' (f := fun i => d.orb i 556) 576 672 (by decide +kernel)
theorem orb_556_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 556 = true :=
  VSym.of_range' (f := fun i => d.orb i 556) 672 687 (by decide +kernel)
theorem orb_557_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 557 = true :=
  VSym.of_range' (f := fun i => d.orb i 557) 0 96 (by decide +kernel)
theorem orb_557_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 557 = true :=
  VSym.of_range' (f := fun i => d.orb i 557) 96 192 (by decide +kernel)
theorem orb_557_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 557 = true :=
  VSym.of_range' (f := fun i => d.orb i 557) 192 288 (by decide +kernel)
theorem orb_557_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 557 = true :=
  VSym.of_range' (f := fun i => d.orb i 557) 288 384 (by decide +kernel)
theorem orb_557_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 557 = true :=
  VSym.of_range' (f := fun i => d.orb i 557) 384 480 (by decide +kernel)
theorem orb_557_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 557 = true :=
  VSym.of_range' (f := fun i => d.orb i 557) 480 576 (by decide +kernel)
theorem orb_557_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 557 = true :=
  VSym.of_range' (f := fun i => d.orb i 557) 576 672 (by decide +kernel)
theorem orb_557_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 557 = true :=
  VSym.of_range' (f := fun i => d.orb i 557) 672 687 (by decide +kernel)
end VSym7
