import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 675..683. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_675_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 675 = true :=
  VSym.of_range' (f := fun i => d.orb i 675) 0 96 (by decide +kernel)
theorem orb_675_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 675 = true :=
  VSym.of_range' (f := fun i => d.orb i 675) 96 192 (by decide +kernel)
theorem orb_675_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 675 = true :=
  VSym.of_range' (f := fun i => d.orb i 675) 192 288 (by decide +kernel)
theorem orb_675_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 675 = true :=
  VSym.of_range' (f := fun i => d.orb i 675) 288 384 (by decide +kernel)
theorem orb_675_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 675 = true :=
  VSym.of_range' (f := fun i => d.orb i 675) 384 480 (by decide +kernel)
theorem orb_675_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 675 = true :=
  VSym.of_range' (f := fun i => d.orb i 675) 480 576 (by decide +kernel)
theorem orb_675_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 675 = true :=
  VSym.of_range' (f := fun i => d.orb i 675) 576 672 (by decide +kernel)
theorem orb_675_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 675 = true :=
  VSym.of_range' (f := fun i => d.orb i 675) 672 687 (by decide +kernel)
theorem orb_676_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 676 = true :=
  VSym.of_range' (f := fun i => d.orb i 676) 0 96 (by decide +kernel)
theorem orb_676_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 676 = true :=
  VSym.of_range' (f := fun i => d.orb i 676) 96 192 (by decide +kernel)
theorem orb_676_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 676 = true :=
  VSym.of_range' (f := fun i => d.orb i 676) 192 288 (by decide +kernel)
theorem orb_676_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 676 = true :=
  VSym.of_range' (f := fun i => d.orb i 676) 288 384 (by decide +kernel)
theorem orb_676_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 676 = true :=
  VSym.of_range' (f := fun i => d.orb i 676) 384 480 (by decide +kernel)
theorem orb_676_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 676 = true :=
  VSym.of_range' (f := fun i => d.orb i 676) 480 576 (by decide +kernel)
theorem orb_676_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 676 = true :=
  VSym.of_range' (f := fun i => d.orb i 676) 576 672 (by decide +kernel)
theorem orb_676_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 676 = true :=
  VSym.of_range' (f := fun i => d.orb i 676) 672 687 (by decide +kernel)
theorem orb_677_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 677 = true :=
  VSym.of_range' (f := fun i => d.orb i 677) 0 96 (by decide +kernel)
theorem orb_677_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 677 = true :=
  VSym.of_range' (f := fun i => d.orb i 677) 96 192 (by decide +kernel)
theorem orb_677_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 677 = true :=
  VSym.of_range' (f := fun i => d.orb i 677) 192 288 (by decide +kernel)
theorem orb_677_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 677 = true :=
  VSym.of_range' (f := fun i => d.orb i 677) 288 384 (by decide +kernel)
theorem orb_677_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 677 = true :=
  VSym.of_range' (f := fun i => d.orb i 677) 384 480 (by decide +kernel)
theorem orb_677_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 677 = true :=
  VSym.of_range' (f := fun i => d.orb i 677) 480 576 (by decide +kernel)
theorem orb_677_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 677 = true :=
  VSym.of_range' (f := fun i => d.orb i 677) 576 672 (by decide +kernel)
theorem orb_677_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 677 = true :=
  VSym.of_range' (f := fun i => d.orb i 677) 672 687 (by decide +kernel)
theorem orb_678_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 678 = true :=
  VSym.of_range' (f := fun i => d.orb i 678) 0 96 (by decide +kernel)
theorem orb_678_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 678 = true :=
  VSym.of_range' (f := fun i => d.orb i 678) 96 192 (by decide +kernel)
theorem orb_678_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 678 = true :=
  VSym.of_range' (f := fun i => d.orb i 678) 192 288 (by decide +kernel)
theorem orb_678_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 678 = true :=
  VSym.of_range' (f := fun i => d.orb i 678) 288 384 (by decide +kernel)
theorem orb_678_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 678 = true :=
  VSym.of_range' (f := fun i => d.orb i 678) 384 480 (by decide +kernel)
theorem orb_678_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 678 = true :=
  VSym.of_range' (f := fun i => d.orb i 678) 480 576 (by decide +kernel)
theorem orb_678_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 678 = true :=
  VSym.of_range' (f := fun i => d.orb i 678) 576 672 (by decide +kernel)
theorem orb_678_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 678 = true :=
  VSym.of_range' (f := fun i => d.orb i 678) 672 687 (by decide +kernel)
theorem orb_679_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 679 = true :=
  VSym.of_range' (f := fun i => d.orb i 679) 0 96 (by decide +kernel)
theorem orb_679_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 679 = true :=
  VSym.of_range' (f := fun i => d.orb i 679) 96 192 (by decide +kernel)
theorem orb_679_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 679 = true :=
  VSym.of_range' (f := fun i => d.orb i 679) 192 288 (by decide +kernel)
theorem orb_679_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 679 = true :=
  VSym.of_range' (f := fun i => d.orb i 679) 288 384 (by decide +kernel)
theorem orb_679_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 679 = true :=
  VSym.of_range' (f := fun i => d.orb i 679) 384 480 (by decide +kernel)
theorem orb_679_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 679 = true :=
  VSym.of_range' (f := fun i => d.orb i 679) 480 576 (by decide +kernel)
theorem orb_679_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 679 = true :=
  VSym.of_range' (f := fun i => d.orb i 679) 576 672 (by decide +kernel)
theorem orb_679_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 679 = true :=
  VSym.of_range' (f := fun i => d.orb i 679) 672 687 (by decide +kernel)
theorem orb_680_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 680 = true :=
  VSym.of_range' (f := fun i => d.orb i 680) 0 96 (by decide +kernel)
theorem orb_680_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 680 = true :=
  VSym.of_range' (f := fun i => d.orb i 680) 96 192 (by decide +kernel)
theorem orb_680_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 680 = true :=
  VSym.of_range' (f := fun i => d.orb i 680) 192 288 (by decide +kernel)
theorem orb_680_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 680 = true :=
  VSym.of_range' (f := fun i => d.orb i 680) 288 384 (by decide +kernel)
theorem orb_680_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 680 = true :=
  VSym.of_range' (f := fun i => d.orb i 680) 384 480 (by decide +kernel)
theorem orb_680_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 680 = true :=
  VSym.of_range' (f := fun i => d.orb i 680) 480 576 (by decide +kernel)
theorem orb_680_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 680 = true :=
  VSym.of_range' (f := fun i => d.orb i 680) 576 672 (by decide +kernel)
theorem orb_680_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 680 = true :=
  VSym.of_range' (f := fun i => d.orb i 680) 672 687 (by decide +kernel)
theorem orb_681_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 681 = true :=
  VSym.of_range' (f := fun i => d.orb i 681) 0 96 (by decide +kernel)
theorem orb_681_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 681 = true :=
  VSym.of_range' (f := fun i => d.orb i 681) 96 192 (by decide +kernel)
theorem orb_681_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 681 = true :=
  VSym.of_range' (f := fun i => d.orb i 681) 192 288 (by decide +kernel)
theorem orb_681_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 681 = true :=
  VSym.of_range' (f := fun i => d.orb i 681) 288 384 (by decide +kernel)
theorem orb_681_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 681 = true :=
  VSym.of_range' (f := fun i => d.orb i 681) 384 480 (by decide +kernel)
theorem orb_681_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 681 = true :=
  VSym.of_range' (f := fun i => d.orb i 681) 480 576 (by decide +kernel)
theorem orb_681_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 681 = true :=
  VSym.of_range' (f := fun i => d.orb i 681) 576 672 (by decide +kernel)
theorem orb_681_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 681 = true :=
  VSym.of_range' (f := fun i => d.orb i 681) 672 687 (by decide +kernel)
theorem orb_682_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 682 = true :=
  VSym.of_range' (f := fun i => d.orb i 682) 0 96 (by decide +kernel)
theorem orb_682_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 682 = true :=
  VSym.of_range' (f := fun i => d.orb i 682) 96 192 (by decide +kernel)
theorem orb_682_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 682 = true :=
  VSym.of_range' (f := fun i => d.orb i 682) 192 288 (by decide +kernel)
theorem orb_682_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 682 = true :=
  VSym.of_range' (f := fun i => d.orb i 682) 288 384 (by decide +kernel)
theorem orb_682_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 682 = true :=
  VSym.of_range' (f := fun i => d.orb i 682) 384 480 (by decide +kernel)
theorem orb_682_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 682 = true :=
  VSym.of_range' (f := fun i => d.orb i 682) 480 576 (by decide +kernel)
theorem orb_682_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 682 = true :=
  VSym.of_range' (f := fun i => d.orb i 682) 576 672 (by decide +kernel)
theorem orb_682_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 682 = true :=
  VSym.of_range' (f := fun i => d.orb i 682) 672 687 (by decide +kernel)
theorem orb_683_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 683 = true :=
  VSym.of_range' (f := fun i => d.orb i 683) 0 96 (by decide +kernel)
theorem orb_683_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 683 = true :=
  VSym.of_range' (f := fun i => d.orb i 683) 96 192 (by decide +kernel)
theorem orb_683_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 683 = true :=
  VSym.of_range' (f := fun i => d.orb i 683) 192 288 (by decide +kernel)
theorem orb_683_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 683 = true :=
  VSym.of_range' (f := fun i => d.orb i 683) 288 384 (by decide +kernel)
theorem orb_683_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 683 = true :=
  VSym.of_range' (f := fun i => d.orb i 683) 384 480 (by decide +kernel)
theorem orb_683_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 683 = true :=
  VSym.of_range' (f := fun i => d.orb i 683) 480 576 (by decide +kernel)
theorem orb_683_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 683 = true :=
  VSym.of_range' (f := fun i => d.orb i 683) 576 672 (by decide +kernel)
theorem orb_683_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 683 = true :=
  VSym.of_range' (f := fun i => d.orb i 683) 672 687 (by decide +kernel)
end VSym7
