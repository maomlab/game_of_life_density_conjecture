import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 657..665. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_657_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 657 = true :=
  VSym.of_range' (f := fun i => d.orb i 657) 0 96 (by decide +kernel)
theorem orb_657_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 657 = true :=
  VSym.of_range' (f := fun i => d.orb i 657) 96 192 (by decide +kernel)
theorem orb_657_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 657 = true :=
  VSym.of_range' (f := fun i => d.orb i 657) 192 288 (by decide +kernel)
theorem orb_657_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 657 = true :=
  VSym.of_range' (f := fun i => d.orb i 657) 288 384 (by decide +kernel)
theorem orb_657_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 657 = true :=
  VSym.of_range' (f := fun i => d.orb i 657) 384 480 (by decide +kernel)
theorem orb_657_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 657 = true :=
  VSym.of_range' (f := fun i => d.orb i 657) 480 576 (by decide +kernel)
theorem orb_657_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 657 = true :=
  VSym.of_range' (f := fun i => d.orb i 657) 576 672 (by decide +kernel)
theorem orb_657_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 657 = true :=
  VSym.of_range' (f := fun i => d.orb i 657) 672 687 (by decide +kernel)
theorem orb_658_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 658 = true :=
  VSym.of_range' (f := fun i => d.orb i 658) 0 96 (by decide +kernel)
theorem orb_658_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 658 = true :=
  VSym.of_range' (f := fun i => d.orb i 658) 96 192 (by decide +kernel)
theorem orb_658_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 658 = true :=
  VSym.of_range' (f := fun i => d.orb i 658) 192 288 (by decide +kernel)
theorem orb_658_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 658 = true :=
  VSym.of_range' (f := fun i => d.orb i 658) 288 384 (by decide +kernel)
theorem orb_658_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 658 = true :=
  VSym.of_range' (f := fun i => d.orb i 658) 384 480 (by decide +kernel)
theorem orb_658_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 658 = true :=
  VSym.of_range' (f := fun i => d.orb i 658) 480 576 (by decide +kernel)
theorem orb_658_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 658 = true :=
  VSym.of_range' (f := fun i => d.orb i 658) 576 672 (by decide +kernel)
theorem orb_658_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 658 = true :=
  VSym.of_range' (f := fun i => d.orb i 658) 672 687 (by decide +kernel)
theorem orb_659_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 659 = true :=
  VSym.of_range' (f := fun i => d.orb i 659) 0 96 (by decide +kernel)
theorem orb_659_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 659 = true :=
  VSym.of_range' (f := fun i => d.orb i 659) 96 192 (by decide +kernel)
theorem orb_659_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 659 = true :=
  VSym.of_range' (f := fun i => d.orb i 659) 192 288 (by decide +kernel)
theorem orb_659_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 659 = true :=
  VSym.of_range' (f := fun i => d.orb i 659) 288 384 (by decide +kernel)
theorem orb_659_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 659 = true :=
  VSym.of_range' (f := fun i => d.orb i 659) 384 480 (by decide +kernel)
theorem orb_659_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 659 = true :=
  VSym.of_range' (f := fun i => d.orb i 659) 480 576 (by decide +kernel)
theorem orb_659_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 659 = true :=
  VSym.of_range' (f := fun i => d.orb i 659) 576 672 (by decide +kernel)
theorem orb_659_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 659 = true :=
  VSym.of_range' (f := fun i => d.orb i 659) 672 687 (by decide +kernel)
theorem orb_660_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 660 = true :=
  VSym.of_range' (f := fun i => d.orb i 660) 0 96 (by decide +kernel)
theorem orb_660_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 660 = true :=
  VSym.of_range' (f := fun i => d.orb i 660) 96 192 (by decide +kernel)
theorem orb_660_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 660 = true :=
  VSym.of_range' (f := fun i => d.orb i 660) 192 288 (by decide +kernel)
theorem orb_660_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 660 = true :=
  VSym.of_range' (f := fun i => d.orb i 660) 288 384 (by decide +kernel)
theorem orb_660_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 660 = true :=
  VSym.of_range' (f := fun i => d.orb i 660) 384 480 (by decide +kernel)
theorem orb_660_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 660 = true :=
  VSym.of_range' (f := fun i => d.orb i 660) 480 576 (by decide +kernel)
theorem orb_660_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 660 = true :=
  VSym.of_range' (f := fun i => d.orb i 660) 576 672 (by decide +kernel)
theorem orb_660_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 660 = true :=
  VSym.of_range' (f := fun i => d.orb i 660) 672 687 (by decide +kernel)
theorem orb_661_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 661 = true :=
  VSym.of_range' (f := fun i => d.orb i 661) 0 96 (by decide +kernel)
theorem orb_661_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 661 = true :=
  VSym.of_range' (f := fun i => d.orb i 661) 96 192 (by decide +kernel)
theorem orb_661_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 661 = true :=
  VSym.of_range' (f := fun i => d.orb i 661) 192 288 (by decide +kernel)
theorem orb_661_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 661 = true :=
  VSym.of_range' (f := fun i => d.orb i 661) 288 384 (by decide +kernel)
theorem orb_661_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 661 = true :=
  VSym.of_range' (f := fun i => d.orb i 661) 384 480 (by decide +kernel)
theorem orb_661_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 661 = true :=
  VSym.of_range' (f := fun i => d.orb i 661) 480 576 (by decide +kernel)
theorem orb_661_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 661 = true :=
  VSym.of_range' (f := fun i => d.orb i 661) 576 672 (by decide +kernel)
theorem orb_661_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 661 = true :=
  VSym.of_range' (f := fun i => d.orb i 661) 672 687 (by decide +kernel)
theorem orb_662_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 662 = true :=
  VSym.of_range' (f := fun i => d.orb i 662) 0 96 (by decide +kernel)
theorem orb_662_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 662 = true :=
  VSym.of_range' (f := fun i => d.orb i 662) 96 192 (by decide +kernel)
theorem orb_662_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 662 = true :=
  VSym.of_range' (f := fun i => d.orb i 662) 192 288 (by decide +kernel)
theorem orb_662_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 662 = true :=
  VSym.of_range' (f := fun i => d.orb i 662) 288 384 (by decide +kernel)
theorem orb_662_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 662 = true :=
  VSym.of_range' (f := fun i => d.orb i 662) 384 480 (by decide +kernel)
theorem orb_662_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 662 = true :=
  VSym.of_range' (f := fun i => d.orb i 662) 480 576 (by decide +kernel)
theorem orb_662_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 662 = true :=
  VSym.of_range' (f := fun i => d.orb i 662) 576 672 (by decide +kernel)
theorem orb_662_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 662 = true :=
  VSym.of_range' (f := fun i => d.orb i 662) 672 687 (by decide +kernel)
theorem orb_663_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 663 = true :=
  VSym.of_range' (f := fun i => d.orb i 663) 0 96 (by decide +kernel)
theorem orb_663_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 663 = true :=
  VSym.of_range' (f := fun i => d.orb i 663) 96 192 (by decide +kernel)
theorem orb_663_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 663 = true :=
  VSym.of_range' (f := fun i => d.orb i 663) 192 288 (by decide +kernel)
theorem orb_663_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 663 = true :=
  VSym.of_range' (f := fun i => d.orb i 663) 288 384 (by decide +kernel)
theorem orb_663_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 663 = true :=
  VSym.of_range' (f := fun i => d.orb i 663) 384 480 (by decide +kernel)
theorem orb_663_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 663 = true :=
  VSym.of_range' (f := fun i => d.orb i 663) 480 576 (by decide +kernel)
theorem orb_663_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 663 = true :=
  VSym.of_range' (f := fun i => d.orb i 663) 576 672 (by decide +kernel)
theorem orb_663_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 663 = true :=
  VSym.of_range' (f := fun i => d.orb i 663) 672 687 (by decide +kernel)
theorem orb_664_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 664 = true :=
  VSym.of_range' (f := fun i => d.orb i 664) 0 96 (by decide +kernel)
theorem orb_664_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 664 = true :=
  VSym.of_range' (f := fun i => d.orb i 664) 96 192 (by decide +kernel)
theorem orb_664_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 664 = true :=
  VSym.of_range' (f := fun i => d.orb i 664) 192 288 (by decide +kernel)
theorem orb_664_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 664 = true :=
  VSym.of_range' (f := fun i => d.orb i 664) 288 384 (by decide +kernel)
theorem orb_664_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 664 = true :=
  VSym.of_range' (f := fun i => d.orb i 664) 384 480 (by decide +kernel)
theorem orb_664_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 664 = true :=
  VSym.of_range' (f := fun i => d.orb i 664) 480 576 (by decide +kernel)
theorem orb_664_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 664 = true :=
  VSym.of_range' (f := fun i => d.orb i 664) 576 672 (by decide +kernel)
theorem orb_664_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 664 = true :=
  VSym.of_range' (f := fun i => d.orb i 664) 672 687 (by decide +kernel)
theorem orb_665_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 665 = true :=
  VSym.of_range' (f := fun i => d.orb i 665) 0 96 (by decide +kernel)
theorem orb_665_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 665 = true :=
  VSym.of_range' (f := fun i => d.orb i 665) 96 192 (by decide +kernel)
theorem orb_665_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 665 = true :=
  VSym.of_range' (f := fun i => d.orb i 665) 192 288 (by decide +kernel)
theorem orb_665_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 665 = true :=
  VSym.of_range' (f := fun i => d.orb i 665) 288 384 (by decide +kernel)
theorem orb_665_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 665 = true :=
  VSym.of_range' (f := fun i => d.orb i 665) 384 480 (by decide +kernel)
theorem orb_665_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 665 = true :=
  VSym.of_range' (f := fun i => d.orb i 665) 480 576 (by decide +kernel)
theorem orb_665_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 665 = true :=
  VSym.of_range' (f := fun i => d.orb i 665) 576 672 (by decide +kernel)
theorem orb_665_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 665 = true :=
  VSym.of_range' (f := fun i => d.orb i 665) 672 687 (by decide +kernel)
end VSym7
