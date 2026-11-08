import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 603..611. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_603_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 603 = true :=
  VSym.of_range' (f := fun i => d.orb i 603) 0 96 (by decide +kernel)
theorem orb_603_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 603 = true :=
  VSym.of_range' (f := fun i => d.orb i 603) 96 192 (by decide +kernel)
theorem orb_603_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 603 = true :=
  VSym.of_range' (f := fun i => d.orb i 603) 192 288 (by decide +kernel)
theorem orb_603_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 603 = true :=
  VSym.of_range' (f := fun i => d.orb i 603) 288 384 (by decide +kernel)
theorem orb_603_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 603 = true :=
  VSym.of_range' (f := fun i => d.orb i 603) 384 480 (by decide +kernel)
theorem orb_603_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 603 = true :=
  VSym.of_range' (f := fun i => d.orb i 603) 480 576 (by decide +kernel)
theorem orb_603_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 603 = true :=
  VSym.of_range' (f := fun i => d.orb i 603) 576 672 (by decide +kernel)
theorem orb_603_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 603 = true :=
  VSym.of_range' (f := fun i => d.orb i 603) 672 687 (by decide +kernel)
theorem orb_604_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 604 = true :=
  VSym.of_range' (f := fun i => d.orb i 604) 0 96 (by decide +kernel)
theorem orb_604_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 604 = true :=
  VSym.of_range' (f := fun i => d.orb i 604) 96 192 (by decide +kernel)
theorem orb_604_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 604 = true :=
  VSym.of_range' (f := fun i => d.orb i 604) 192 288 (by decide +kernel)
theorem orb_604_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 604 = true :=
  VSym.of_range' (f := fun i => d.orb i 604) 288 384 (by decide +kernel)
theorem orb_604_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 604 = true :=
  VSym.of_range' (f := fun i => d.orb i 604) 384 480 (by decide +kernel)
theorem orb_604_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 604 = true :=
  VSym.of_range' (f := fun i => d.orb i 604) 480 576 (by decide +kernel)
theorem orb_604_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 604 = true :=
  VSym.of_range' (f := fun i => d.orb i 604) 576 672 (by decide +kernel)
theorem orb_604_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 604 = true :=
  VSym.of_range' (f := fun i => d.orb i 604) 672 687 (by decide +kernel)
theorem orb_605_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 605 = true :=
  VSym.of_range' (f := fun i => d.orb i 605) 0 96 (by decide +kernel)
theorem orb_605_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 605 = true :=
  VSym.of_range' (f := fun i => d.orb i 605) 96 192 (by decide +kernel)
theorem orb_605_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 605 = true :=
  VSym.of_range' (f := fun i => d.orb i 605) 192 288 (by decide +kernel)
theorem orb_605_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 605 = true :=
  VSym.of_range' (f := fun i => d.orb i 605) 288 384 (by decide +kernel)
theorem orb_605_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 605 = true :=
  VSym.of_range' (f := fun i => d.orb i 605) 384 480 (by decide +kernel)
theorem orb_605_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 605 = true :=
  VSym.of_range' (f := fun i => d.orb i 605) 480 576 (by decide +kernel)
theorem orb_605_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 605 = true :=
  VSym.of_range' (f := fun i => d.orb i 605) 576 672 (by decide +kernel)
theorem orb_605_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 605 = true :=
  VSym.of_range' (f := fun i => d.orb i 605) 672 687 (by decide +kernel)
theorem orb_606_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 606 = true :=
  VSym.of_range' (f := fun i => d.orb i 606) 0 96 (by decide +kernel)
theorem orb_606_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 606 = true :=
  VSym.of_range' (f := fun i => d.orb i 606) 96 192 (by decide +kernel)
theorem orb_606_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 606 = true :=
  VSym.of_range' (f := fun i => d.orb i 606) 192 288 (by decide +kernel)
theorem orb_606_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 606 = true :=
  VSym.of_range' (f := fun i => d.orb i 606) 288 384 (by decide +kernel)
theorem orb_606_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 606 = true :=
  VSym.of_range' (f := fun i => d.orb i 606) 384 480 (by decide +kernel)
theorem orb_606_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 606 = true :=
  VSym.of_range' (f := fun i => d.orb i 606) 480 576 (by decide +kernel)
theorem orb_606_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 606 = true :=
  VSym.of_range' (f := fun i => d.orb i 606) 576 672 (by decide +kernel)
theorem orb_606_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 606 = true :=
  VSym.of_range' (f := fun i => d.orb i 606) 672 687 (by decide +kernel)
theorem orb_607_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 607 = true :=
  VSym.of_range' (f := fun i => d.orb i 607) 0 96 (by decide +kernel)
theorem orb_607_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 607 = true :=
  VSym.of_range' (f := fun i => d.orb i 607) 96 192 (by decide +kernel)
theorem orb_607_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 607 = true :=
  VSym.of_range' (f := fun i => d.orb i 607) 192 288 (by decide +kernel)
theorem orb_607_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 607 = true :=
  VSym.of_range' (f := fun i => d.orb i 607) 288 384 (by decide +kernel)
theorem orb_607_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 607 = true :=
  VSym.of_range' (f := fun i => d.orb i 607) 384 480 (by decide +kernel)
theorem orb_607_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 607 = true :=
  VSym.of_range' (f := fun i => d.orb i 607) 480 576 (by decide +kernel)
theorem orb_607_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 607 = true :=
  VSym.of_range' (f := fun i => d.orb i 607) 576 672 (by decide +kernel)
theorem orb_607_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 607 = true :=
  VSym.of_range' (f := fun i => d.orb i 607) 672 687 (by decide +kernel)
theorem orb_608_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 608 = true :=
  VSym.of_range' (f := fun i => d.orb i 608) 0 96 (by decide +kernel)
theorem orb_608_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 608 = true :=
  VSym.of_range' (f := fun i => d.orb i 608) 96 192 (by decide +kernel)
theorem orb_608_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 608 = true :=
  VSym.of_range' (f := fun i => d.orb i 608) 192 288 (by decide +kernel)
theorem orb_608_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 608 = true :=
  VSym.of_range' (f := fun i => d.orb i 608) 288 384 (by decide +kernel)
theorem orb_608_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 608 = true :=
  VSym.of_range' (f := fun i => d.orb i 608) 384 480 (by decide +kernel)
theorem orb_608_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 608 = true :=
  VSym.of_range' (f := fun i => d.orb i 608) 480 576 (by decide +kernel)
theorem orb_608_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 608 = true :=
  VSym.of_range' (f := fun i => d.orb i 608) 576 672 (by decide +kernel)
theorem orb_608_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 608 = true :=
  VSym.of_range' (f := fun i => d.orb i 608) 672 687 (by decide +kernel)
theorem orb_609_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 609 = true :=
  VSym.of_range' (f := fun i => d.orb i 609) 0 96 (by decide +kernel)
theorem orb_609_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 609 = true :=
  VSym.of_range' (f := fun i => d.orb i 609) 96 192 (by decide +kernel)
theorem orb_609_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 609 = true :=
  VSym.of_range' (f := fun i => d.orb i 609) 192 288 (by decide +kernel)
theorem orb_609_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 609 = true :=
  VSym.of_range' (f := fun i => d.orb i 609) 288 384 (by decide +kernel)
theorem orb_609_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 609 = true :=
  VSym.of_range' (f := fun i => d.orb i 609) 384 480 (by decide +kernel)
theorem orb_609_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 609 = true :=
  VSym.of_range' (f := fun i => d.orb i 609) 480 576 (by decide +kernel)
theorem orb_609_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 609 = true :=
  VSym.of_range' (f := fun i => d.orb i 609) 576 672 (by decide +kernel)
theorem orb_609_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 609 = true :=
  VSym.of_range' (f := fun i => d.orb i 609) 672 687 (by decide +kernel)
theorem orb_610_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 610 = true :=
  VSym.of_range' (f := fun i => d.orb i 610) 0 96 (by decide +kernel)
theorem orb_610_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 610 = true :=
  VSym.of_range' (f := fun i => d.orb i 610) 96 192 (by decide +kernel)
theorem orb_610_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 610 = true :=
  VSym.of_range' (f := fun i => d.orb i 610) 192 288 (by decide +kernel)
theorem orb_610_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 610 = true :=
  VSym.of_range' (f := fun i => d.orb i 610) 288 384 (by decide +kernel)
theorem orb_610_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 610 = true :=
  VSym.of_range' (f := fun i => d.orb i 610) 384 480 (by decide +kernel)
theorem orb_610_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 610 = true :=
  VSym.of_range' (f := fun i => d.orb i 610) 480 576 (by decide +kernel)
theorem orb_610_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 610 = true :=
  VSym.of_range' (f := fun i => d.orb i 610) 576 672 (by decide +kernel)
theorem orb_610_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 610 = true :=
  VSym.of_range' (f := fun i => d.orb i 610) 672 687 (by decide +kernel)
theorem orb_611_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 611 = true :=
  VSym.of_range' (f := fun i => d.orb i 611) 0 96 (by decide +kernel)
theorem orb_611_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 611 = true :=
  VSym.of_range' (f := fun i => d.orb i 611) 96 192 (by decide +kernel)
theorem orb_611_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 611 = true :=
  VSym.of_range' (f := fun i => d.orb i 611) 192 288 (by decide +kernel)
theorem orb_611_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 611 = true :=
  VSym.of_range' (f := fun i => d.orb i 611) 288 384 (by decide +kernel)
theorem orb_611_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 611 = true :=
  VSym.of_range' (f := fun i => d.orb i 611) 384 480 (by decide +kernel)
theorem orb_611_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 611 = true :=
  VSym.of_range' (f := fun i => d.orb i 611) 480 576 (by decide +kernel)
theorem orb_611_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 611 = true :=
  VSym.of_range' (f := fun i => d.orb i 611) 576 672 (by decide +kernel)
theorem orb_611_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 611 = true :=
  VSym.of_range' (f := fun i => d.orb i 611) 672 687 (by decide +kernel)
end VSym7
