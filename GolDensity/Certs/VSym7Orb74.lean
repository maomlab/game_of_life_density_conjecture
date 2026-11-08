import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 666..674. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_666_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 666 = true :=
  VSym.of_range' (f := fun i => d.orb i 666) 0 96 (by decide +kernel)
theorem orb_666_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 666 = true :=
  VSym.of_range' (f := fun i => d.orb i 666) 96 192 (by decide +kernel)
theorem orb_666_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 666 = true :=
  VSym.of_range' (f := fun i => d.orb i 666) 192 288 (by decide +kernel)
theorem orb_666_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 666 = true :=
  VSym.of_range' (f := fun i => d.orb i 666) 288 384 (by decide +kernel)
theorem orb_666_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 666 = true :=
  VSym.of_range' (f := fun i => d.orb i 666) 384 480 (by decide +kernel)
theorem orb_666_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 666 = true :=
  VSym.of_range' (f := fun i => d.orb i 666) 480 576 (by decide +kernel)
theorem orb_666_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 666 = true :=
  VSym.of_range' (f := fun i => d.orb i 666) 576 672 (by decide +kernel)
theorem orb_666_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 666 = true :=
  VSym.of_range' (f := fun i => d.orb i 666) 672 687 (by decide +kernel)
theorem orb_667_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 667 = true :=
  VSym.of_range' (f := fun i => d.orb i 667) 0 96 (by decide +kernel)
theorem orb_667_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 667 = true :=
  VSym.of_range' (f := fun i => d.orb i 667) 96 192 (by decide +kernel)
theorem orb_667_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 667 = true :=
  VSym.of_range' (f := fun i => d.orb i 667) 192 288 (by decide +kernel)
theorem orb_667_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 667 = true :=
  VSym.of_range' (f := fun i => d.orb i 667) 288 384 (by decide +kernel)
theorem orb_667_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 667 = true :=
  VSym.of_range' (f := fun i => d.orb i 667) 384 480 (by decide +kernel)
theorem orb_667_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 667 = true :=
  VSym.of_range' (f := fun i => d.orb i 667) 480 576 (by decide +kernel)
theorem orb_667_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 667 = true :=
  VSym.of_range' (f := fun i => d.orb i 667) 576 672 (by decide +kernel)
theorem orb_667_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 667 = true :=
  VSym.of_range' (f := fun i => d.orb i 667) 672 687 (by decide +kernel)
theorem orb_668_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 668 = true :=
  VSym.of_range' (f := fun i => d.orb i 668) 0 96 (by decide +kernel)
theorem orb_668_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 668 = true :=
  VSym.of_range' (f := fun i => d.orb i 668) 96 192 (by decide +kernel)
theorem orb_668_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 668 = true :=
  VSym.of_range' (f := fun i => d.orb i 668) 192 288 (by decide +kernel)
theorem orb_668_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 668 = true :=
  VSym.of_range' (f := fun i => d.orb i 668) 288 384 (by decide +kernel)
theorem orb_668_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 668 = true :=
  VSym.of_range' (f := fun i => d.orb i 668) 384 480 (by decide +kernel)
theorem orb_668_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 668 = true :=
  VSym.of_range' (f := fun i => d.orb i 668) 480 576 (by decide +kernel)
theorem orb_668_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 668 = true :=
  VSym.of_range' (f := fun i => d.orb i 668) 576 672 (by decide +kernel)
theorem orb_668_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 668 = true :=
  VSym.of_range' (f := fun i => d.orb i 668) 672 687 (by decide +kernel)
theorem orb_669_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 669 = true :=
  VSym.of_range' (f := fun i => d.orb i 669) 0 96 (by decide +kernel)
theorem orb_669_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 669 = true :=
  VSym.of_range' (f := fun i => d.orb i 669) 96 192 (by decide +kernel)
theorem orb_669_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 669 = true :=
  VSym.of_range' (f := fun i => d.orb i 669) 192 288 (by decide +kernel)
theorem orb_669_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 669 = true :=
  VSym.of_range' (f := fun i => d.orb i 669) 288 384 (by decide +kernel)
theorem orb_669_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 669 = true :=
  VSym.of_range' (f := fun i => d.orb i 669) 384 480 (by decide +kernel)
theorem orb_669_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 669 = true :=
  VSym.of_range' (f := fun i => d.orb i 669) 480 576 (by decide +kernel)
theorem orb_669_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 669 = true :=
  VSym.of_range' (f := fun i => d.orb i 669) 576 672 (by decide +kernel)
theorem orb_669_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 669 = true :=
  VSym.of_range' (f := fun i => d.orb i 669) 672 687 (by decide +kernel)
theorem orb_670_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 670 = true :=
  VSym.of_range' (f := fun i => d.orb i 670) 0 96 (by decide +kernel)
theorem orb_670_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 670 = true :=
  VSym.of_range' (f := fun i => d.orb i 670) 96 192 (by decide +kernel)
theorem orb_670_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 670 = true :=
  VSym.of_range' (f := fun i => d.orb i 670) 192 288 (by decide +kernel)
theorem orb_670_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 670 = true :=
  VSym.of_range' (f := fun i => d.orb i 670) 288 384 (by decide +kernel)
theorem orb_670_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 670 = true :=
  VSym.of_range' (f := fun i => d.orb i 670) 384 480 (by decide +kernel)
theorem orb_670_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 670 = true :=
  VSym.of_range' (f := fun i => d.orb i 670) 480 576 (by decide +kernel)
theorem orb_670_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 670 = true :=
  VSym.of_range' (f := fun i => d.orb i 670) 576 672 (by decide +kernel)
theorem orb_670_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 670 = true :=
  VSym.of_range' (f := fun i => d.orb i 670) 672 687 (by decide +kernel)
theorem orb_671_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 671 = true :=
  VSym.of_range' (f := fun i => d.orb i 671) 0 96 (by decide +kernel)
theorem orb_671_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 671 = true :=
  VSym.of_range' (f := fun i => d.orb i 671) 96 192 (by decide +kernel)
theorem orb_671_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 671 = true :=
  VSym.of_range' (f := fun i => d.orb i 671) 192 288 (by decide +kernel)
theorem orb_671_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 671 = true :=
  VSym.of_range' (f := fun i => d.orb i 671) 288 384 (by decide +kernel)
theorem orb_671_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 671 = true :=
  VSym.of_range' (f := fun i => d.orb i 671) 384 480 (by decide +kernel)
theorem orb_671_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 671 = true :=
  VSym.of_range' (f := fun i => d.orb i 671) 480 576 (by decide +kernel)
theorem orb_671_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 671 = true :=
  VSym.of_range' (f := fun i => d.orb i 671) 576 672 (by decide +kernel)
theorem orb_671_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 671 = true :=
  VSym.of_range' (f := fun i => d.orb i 671) 672 687 (by decide +kernel)
theorem orb_672_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 672 = true :=
  VSym.of_range' (f := fun i => d.orb i 672) 0 96 (by decide +kernel)
theorem orb_672_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 672 = true :=
  VSym.of_range' (f := fun i => d.orb i 672) 96 192 (by decide +kernel)
theorem orb_672_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 672 = true :=
  VSym.of_range' (f := fun i => d.orb i 672) 192 288 (by decide +kernel)
theorem orb_672_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 672 = true :=
  VSym.of_range' (f := fun i => d.orb i 672) 288 384 (by decide +kernel)
theorem orb_672_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 672 = true :=
  VSym.of_range' (f := fun i => d.orb i 672) 384 480 (by decide +kernel)
theorem orb_672_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 672 = true :=
  VSym.of_range' (f := fun i => d.orb i 672) 480 576 (by decide +kernel)
theorem orb_672_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 672 = true :=
  VSym.of_range' (f := fun i => d.orb i 672) 576 672 (by decide +kernel)
theorem orb_672_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 672 = true :=
  VSym.of_range' (f := fun i => d.orb i 672) 672 687 (by decide +kernel)
theorem orb_673_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 673 = true :=
  VSym.of_range' (f := fun i => d.orb i 673) 0 96 (by decide +kernel)
theorem orb_673_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 673 = true :=
  VSym.of_range' (f := fun i => d.orb i 673) 96 192 (by decide +kernel)
theorem orb_673_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 673 = true :=
  VSym.of_range' (f := fun i => d.orb i 673) 192 288 (by decide +kernel)
theorem orb_673_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 673 = true :=
  VSym.of_range' (f := fun i => d.orb i 673) 288 384 (by decide +kernel)
theorem orb_673_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 673 = true :=
  VSym.of_range' (f := fun i => d.orb i 673) 384 480 (by decide +kernel)
theorem orb_673_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 673 = true :=
  VSym.of_range' (f := fun i => d.orb i 673) 480 576 (by decide +kernel)
theorem orb_673_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 673 = true :=
  VSym.of_range' (f := fun i => d.orb i 673) 576 672 (by decide +kernel)
theorem orb_673_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 673 = true :=
  VSym.of_range' (f := fun i => d.orb i 673) 672 687 (by decide +kernel)
theorem orb_674_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 674 = true :=
  VSym.of_range' (f := fun i => d.orb i 674) 0 96 (by decide +kernel)
theorem orb_674_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 674 = true :=
  VSym.of_range' (f := fun i => d.orb i 674) 96 192 (by decide +kernel)
theorem orb_674_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 674 = true :=
  VSym.of_range' (f := fun i => d.orb i 674) 192 288 (by decide +kernel)
theorem orb_674_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 674 = true :=
  VSym.of_range' (f := fun i => d.orb i 674) 288 384 (by decide +kernel)
theorem orb_674_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 674 = true :=
  VSym.of_range' (f := fun i => d.orb i 674) 384 480 (by decide +kernel)
theorem orb_674_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 674 = true :=
  VSym.of_range' (f := fun i => d.orb i 674) 480 576 (by decide +kernel)
theorem orb_674_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 674 = true :=
  VSym.of_range' (f := fun i => d.orb i 674) 576 672 (by decide +kernel)
theorem orb_674_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 674 = true :=
  VSym.of_range' (f := fun i => d.orb i 674) 672 687 (by decide +kernel)
end VSym7
