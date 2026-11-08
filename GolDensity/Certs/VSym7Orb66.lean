import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 594..602. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_594_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 594 = true :=
  VSym.of_range' (f := fun i => d.orb i 594) 0 96 (by decide +kernel)
theorem orb_594_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 594 = true :=
  VSym.of_range' (f := fun i => d.orb i 594) 96 192 (by decide +kernel)
theorem orb_594_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 594 = true :=
  VSym.of_range' (f := fun i => d.orb i 594) 192 288 (by decide +kernel)
theorem orb_594_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 594 = true :=
  VSym.of_range' (f := fun i => d.orb i 594) 288 384 (by decide +kernel)
theorem orb_594_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 594 = true :=
  VSym.of_range' (f := fun i => d.orb i 594) 384 480 (by decide +kernel)
theorem orb_594_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 594 = true :=
  VSym.of_range' (f := fun i => d.orb i 594) 480 576 (by decide +kernel)
theorem orb_594_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 594 = true :=
  VSym.of_range' (f := fun i => d.orb i 594) 576 672 (by decide +kernel)
theorem orb_594_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 594 = true :=
  VSym.of_range' (f := fun i => d.orb i 594) 672 687 (by decide +kernel)
theorem orb_595_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 595 = true :=
  VSym.of_range' (f := fun i => d.orb i 595) 0 96 (by decide +kernel)
theorem orb_595_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 595 = true :=
  VSym.of_range' (f := fun i => d.orb i 595) 96 192 (by decide +kernel)
theorem orb_595_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 595 = true :=
  VSym.of_range' (f := fun i => d.orb i 595) 192 288 (by decide +kernel)
theorem orb_595_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 595 = true :=
  VSym.of_range' (f := fun i => d.orb i 595) 288 384 (by decide +kernel)
theorem orb_595_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 595 = true :=
  VSym.of_range' (f := fun i => d.orb i 595) 384 480 (by decide +kernel)
theorem orb_595_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 595 = true :=
  VSym.of_range' (f := fun i => d.orb i 595) 480 576 (by decide +kernel)
theorem orb_595_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 595 = true :=
  VSym.of_range' (f := fun i => d.orb i 595) 576 672 (by decide +kernel)
theorem orb_595_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 595 = true :=
  VSym.of_range' (f := fun i => d.orb i 595) 672 687 (by decide +kernel)
theorem orb_596_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 596 = true :=
  VSym.of_range' (f := fun i => d.orb i 596) 0 96 (by decide +kernel)
theorem orb_596_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 596 = true :=
  VSym.of_range' (f := fun i => d.orb i 596) 96 192 (by decide +kernel)
theorem orb_596_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 596 = true :=
  VSym.of_range' (f := fun i => d.orb i 596) 192 288 (by decide +kernel)
theorem orb_596_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 596 = true :=
  VSym.of_range' (f := fun i => d.orb i 596) 288 384 (by decide +kernel)
theorem orb_596_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 596 = true :=
  VSym.of_range' (f := fun i => d.orb i 596) 384 480 (by decide +kernel)
theorem orb_596_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 596 = true :=
  VSym.of_range' (f := fun i => d.orb i 596) 480 576 (by decide +kernel)
theorem orb_596_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 596 = true :=
  VSym.of_range' (f := fun i => d.orb i 596) 576 672 (by decide +kernel)
theorem orb_596_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 596 = true :=
  VSym.of_range' (f := fun i => d.orb i 596) 672 687 (by decide +kernel)
theorem orb_597_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 597 = true :=
  VSym.of_range' (f := fun i => d.orb i 597) 0 96 (by decide +kernel)
theorem orb_597_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 597 = true :=
  VSym.of_range' (f := fun i => d.orb i 597) 96 192 (by decide +kernel)
theorem orb_597_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 597 = true :=
  VSym.of_range' (f := fun i => d.orb i 597) 192 288 (by decide +kernel)
theorem orb_597_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 597 = true :=
  VSym.of_range' (f := fun i => d.orb i 597) 288 384 (by decide +kernel)
theorem orb_597_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 597 = true :=
  VSym.of_range' (f := fun i => d.orb i 597) 384 480 (by decide +kernel)
theorem orb_597_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 597 = true :=
  VSym.of_range' (f := fun i => d.orb i 597) 480 576 (by decide +kernel)
theorem orb_597_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 597 = true :=
  VSym.of_range' (f := fun i => d.orb i 597) 576 672 (by decide +kernel)
theorem orb_597_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 597 = true :=
  VSym.of_range' (f := fun i => d.orb i 597) 672 687 (by decide +kernel)
theorem orb_598_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 598 = true :=
  VSym.of_range' (f := fun i => d.orb i 598) 0 96 (by decide +kernel)
theorem orb_598_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 598 = true :=
  VSym.of_range' (f := fun i => d.orb i 598) 96 192 (by decide +kernel)
theorem orb_598_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 598 = true :=
  VSym.of_range' (f := fun i => d.orb i 598) 192 288 (by decide +kernel)
theorem orb_598_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 598 = true :=
  VSym.of_range' (f := fun i => d.orb i 598) 288 384 (by decide +kernel)
theorem orb_598_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 598 = true :=
  VSym.of_range' (f := fun i => d.orb i 598) 384 480 (by decide +kernel)
theorem orb_598_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 598 = true :=
  VSym.of_range' (f := fun i => d.orb i 598) 480 576 (by decide +kernel)
theorem orb_598_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 598 = true :=
  VSym.of_range' (f := fun i => d.orb i 598) 576 672 (by decide +kernel)
theorem orb_598_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 598 = true :=
  VSym.of_range' (f := fun i => d.orb i 598) 672 687 (by decide +kernel)
theorem orb_599_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 599 = true :=
  VSym.of_range' (f := fun i => d.orb i 599) 0 96 (by decide +kernel)
theorem orb_599_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 599 = true :=
  VSym.of_range' (f := fun i => d.orb i 599) 96 192 (by decide +kernel)
theorem orb_599_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 599 = true :=
  VSym.of_range' (f := fun i => d.orb i 599) 192 288 (by decide +kernel)
theorem orb_599_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 599 = true :=
  VSym.of_range' (f := fun i => d.orb i 599) 288 384 (by decide +kernel)
theorem orb_599_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 599 = true :=
  VSym.of_range' (f := fun i => d.orb i 599) 384 480 (by decide +kernel)
theorem orb_599_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 599 = true :=
  VSym.of_range' (f := fun i => d.orb i 599) 480 576 (by decide +kernel)
theorem orb_599_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 599 = true :=
  VSym.of_range' (f := fun i => d.orb i 599) 576 672 (by decide +kernel)
theorem orb_599_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 599 = true :=
  VSym.of_range' (f := fun i => d.orb i 599) 672 687 (by decide +kernel)
theorem orb_600_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 600 = true :=
  VSym.of_range' (f := fun i => d.orb i 600) 0 96 (by decide +kernel)
theorem orb_600_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 600 = true :=
  VSym.of_range' (f := fun i => d.orb i 600) 96 192 (by decide +kernel)
theorem orb_600_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 600 = true :=
  VSym.of_range' (f := fun i => d.orb i 600) 192 288 (by decide +kernel)
theorem orb_600_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 600 = true :=
  VSym.of_range' (f := fun i => d.orb i 600) 288 384 (by decide +kernel)
theorem orb_600_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 600 = true :=
  VSym.of_range' (f := fun i => d.orb i 600) 384 480 (by decide +kernel)
theorem orb_600_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 600 = true :=
  VSym.of_range' (f := fun i => d.orb i 600) 480 576 (by decide +kernel)
theorem orb_600_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 600 = true :=
  VSym.of_range' (f := fun i => d.orb i 600) 576 672 (by decide +kernel)
theorem orb_600_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 600 = true :=
  VSym.of_range' (f := fun i => d.orb i 600) 672 687 (by decide +kernel)
theorem orb_601_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 601 = true :=
  VSym.of_range' (f := fun i => d.orb i 601) 0 96 (by decide +kernel)
theorem orb_601_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 601 = true :=
  VSym.of_range' (f := fun i => d.orb i 601) 96 192 (by decide +kernel)
theorem orb_601_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 601 = true :=
  VSym.of_range' (f := fun i => d.orb i 601) 192 288 (by decide +kernel)
theorem orb_601_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 601 = true :=
  VSym.of_range' (f := fun i => d.orb i 601) 288 384 (by decide +kernel)
theorem orb_601_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 601 = true :=
  VSym.of_range' (f := fun i => d.orb i 601) 384 480 (by decide +kernel)
theorem orb_601_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 601 = true :=
  VSym.of_range' (f := fun i => d.orb i 601) 480 576 (by decide +kernel)
theorem orb_601_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 601 = true :=
  VSym.of_range' (f := fun i => d.orb i 601) 576 672 (by decide +kernel)
theorem orb_601_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 601 = true :=
  VSym.of_range' (f := fun i => d.orb i 601) 672 687 (by decide +kernel)
theorem orb_602_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 602 = true :=
  VSym.of_range' (f := fun i => d.orb i 602) 0 96 (by decide +kernel)
theorem orb_602_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 602 = true :=
  VSym.of_range' (f := fun i => d.orb i 602) 96 192 (by decide +kernel)
theorem orb_602_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 602 = true :=
  VSym.of_range' (f := fun i => d.orb i 602) 192 288 (by decide +kernel)
theorem orb_602_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 602 = true :=
  VSym.of_range' (f := fun i => d.orb i 602) 288 384 (by decide +kernel)
theorem orb_602_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 602 = true :=
  VSym.of_range' (f := fun i => d.orb i 602) 384 480 (by decide +kernel)
theorem orb_602_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 602 = true :=
  VSym.of_range' (f := fun i => d.orb i 602) 480 576 (by decide +kernel)
theorem orb_602_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 602 = true :=
  VSym.of_range' (f := fun i => d.orb i 602) 576 672 (by decide +kernel)
theorem orb_602_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 602 = true :=
  VSym.of_range' (f := fun i => d.orb i 602) 672 687 (by decide +kernel)
end VSym7
