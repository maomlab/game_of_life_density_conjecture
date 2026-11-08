import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 648..656. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_648_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 648 = true :=
  VSym.of_range' (f := fun i => d.orb i 648) 0 96 (by decide +kernel)
theorem orb_648_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 648 = true :=
  VSym.of_range' (f := fun i => d.orb i 648) 96 192 (by decide +kernel)
theorem orb_648_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 648 = true :=
  VSym.of_range' (f := fun i => d.orb i 648) 192 288 (by decide +kernel)
theorem orb_648_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 648 = true :=
  VSym.of_range' (f := fun i => d.orb i 648) 288 384 (by decide +kernel)
theorem orb_648_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 648 = true :=
  VSym.of_range' (f := fun i => d.orb i 648) 384 480 (by decide +kernel)
theorem orb_648_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 648 = true :=
  VSym.of_range' (f := fun i => d.orb i 648) 480 576 (by decide +kernel)
theorem orb_648_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 648 = true :=
  VSym.of_range' (f := fun i => d.orb i 648) 576 672 (by decide +kernel)
theorem orb_648_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 648 = true :=
  VSym.of_range' (f := fun i => d.orb i 648) 672 687 (by decide +kernel)
theorem orb_649_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 649 = true :=
  VSym.of_range' (f := fun i => d.orb i 649) 0 96 (by decide +kernel)
theorem orb_649_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 649 = true :=
  VSym.of_range' (f := fun i => d.orb i 649) 96 192 (by decide +kernel)
theorem orb_649_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 649 = true :=
  VSym.of_range' (f := fun i => d.orb i 649) 192 288 (by decide +kernel)
theorem orb_649_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 649 = true :=
  VSym.of_range' (f := fun i => d.orb i 649) 288 384 (by decide +kernel)
theorem orb_649_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 649 = true :=
  VSym.of_range' (f := fun i => d.orb i 649) 384 480 (by decide +kernel)
theorem orb_649_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 649 = true :=
  VSym.of_range' (f := fun i => d.orb i 649) 480 576 (by decide +kernel)
theorem orb_649_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 649 = true :=
  VSym.of_range' (f := fun i => d.orb i 649) 576 672 (by decide +kernel)
theorem orb_649_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 649 = true :=
  VSym.of_range' (f := fun i => d.orb i 649) 672 687 (by decide +kernel)
theorem orb_650_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 650 = true :=
  VSym.of_range' (f := fun i => d.orb i 650) 0 96 (by decide +kernel)
theorem orb_650_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 650 = true :=
  VSym.of_range' (f := fun i => d.orb i 650) 96 192 (by decide +kernel)
theorem orb_650_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 650 = true :=
  VSym.of_range' (f := fun i => d.orb i 650) 192 288 (by decide +kernel)
theorem orb_650_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 650 = true :=
  VSym.of_range' (f := fun i => d.orb i 650) 288 384 (by decide +kernel)
theorem orb_650_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 650 = true :=
  VSym.of_range' (f := fun i => d.orb i 650) 384 480 (by decide +kernel)
theorem orb_650_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 650 = true :=
  VSym.of_range' (f := fun i => d.orb i 650) 480 576 (by decide +kernel)
theorem orb_650_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 650 = true :=
  VSym.of_range' (f := fun i => d.orb i 650) 576 672 (by decide +kernel)
theorem orb_650_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 650 = true :=
  VSym.of_range' (f := fun i => d.orb i 650) 672 687 (by decide +kernel)
theorem orb_651_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 651 = true :=
  VSym.of_range' (f := fun i => d.orb i 651) 0 96 (by decide +kernel)
theorem orb_651_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 651 = true :=
  VSym.of_range' (f := fun i => d.orb i 651) 96 192 (by decide +kernel)
theorem orb_651_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 651 = true :=
  VSym.of_range' (f := fun i => d.orb i 651) 192 288 (by decide +kernel)
theorem orb_651_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 651 = true :=
  VSym.of_range' (f := fun i => d.orb i 651) 288 384 (by decide +kernel)
theorem orb_651_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 651 = true :=
  VSym.of_range' (f := fun i => d.orb i 651) 384 480 (by decide +kernel)
theorem orb_651_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 651 = true :=
  VSym.of_range' (f := fun i => d.orb i 651) 480 576 (by decide +kernel)
theorem orb_651_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 651 = true :=
  VSym.of_range' (f := fun i => d.orb i 651) 576 672 (by decide +kernel)
theorem orb_651_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 651 = true :=
  VSym.of_range' (f := fun i => d.orb i 651) 672 687 (by decide +kernel)
theorem orb_652_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 652 = true :=
  VSym.of_range' (f := fun i => d.orb i 652) 0 96 (by decide +kernel)
theorem orb_652_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 652 = true :=
  VSym.of_range' (f := fun i => d.orb i 652) 96 192 (by decide +kernel)
theorem orb_652_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 652 = true :=
  VSym.of_range' (f := fun i => d.orb i 652) 192 288 (by decide +kernel)
theorem orb_652_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 652 = true :=
  VSym.of_range' (f := fun i => d.orb i 652) 288 384 (by decide +kernel)
theorem orb_652_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 652 = true :=
  VSym.of_range' (f := fun i => d.orb i 652) 384 480 (by decide +kernel)
theorem orb_652_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 652 = true :=
  VSym.of_range' (f := fun i => d.orb i 652) 480 576 (by decide +kernel)
theorem orb_652_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 652 = true :=
  VSym.of_range' (f := fun i => d.orb i 652) 576 672 (by decide +kernel)
theorem orb_652_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 652 = true :=
  VSym.of_range' (f := fun i => d.orb i 652) 672 687 (by decide +kernel)
theorem orb_653_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 653 = true :=
  VSym.of_range' (f := fun i => d.orb i 653) 0 96 (by decide +kernel)
theorem orb_653_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 653 = true :=
  VSym.of_range' (f := fun i => d.orb i 653) 96 192 (by decide +kernel)
theorem orb_653_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 653 = true :=
  VSym.of_range' (f := fun i => d.orb i 653) 192 288 (by decide +kernel)
theorem orb_653_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 653 = true :=
  VSym.of_range' (f := fun i => d.orb i 653) 288 384 (by decide +kernel)
theorem orb_653_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 653 = true :=
  VSym.of_range' (f := fun i => d.orb i 653) 384 480 (by decide +kernel)
theorem orb_653_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 653 = true :=
  VSym.of_range' (f := fun i => d.orb i 653) 480 576 (by decide +kernel)
theorem orb_653_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 653 = true :=
  VSym.of_range' (f := fun i => d.orb i 653) 576 672 (by decide +kernel)
theorem orb_653_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 653 = true :=
  VSym.of_range' (f := fun i => d.orb i 653) 672 687 (by decide +kernel)
theorem orb_654_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 654 = true :=
  VSym.of_range' (f := fun i => d.orb i 654) 0 96 (by decide +kernel)
theorem orb_654_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 654 = true :=
  VSym.of_range' (f := fun i => d.orb i 654) 96 192 (by decide +kernel)
theorem orb_654_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 654 = true :=
  VSym.of_range' (f := fun i => d.orb i 654) 192 288 (by decide +kernel)
theorem orb_654_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 654 = true :=
  VSym.of_range' (f := fun i => d.orb i 654) 288 384 (by decide +kernel)
theorem orb_654_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 654 = true :=
  VSym.of_range' (f := fun i => d.orb i 654) 384 480 (by decide +kernel)
theorem orb_654_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 654 = true :=
  VSym.of_range' (f := fun i => d.orb i 654) 480 576 (by decide +kernel)
theorem orb_654_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 654 = true :=
  VSym.of_range' (f := fun i => d.orb i 654) 576 672 (by decide +kernel)
theorem orb_654_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 654 = true :=
  VSym.of_range' (f := fun i => d.orb i 654) 672 687 (by decide +kernel)
theorem orb_655_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 655 = true :=
  VSym.of_range' (f := fun i => d.orb i 655) 0 96 (by decide +kernel)
theorem orb_655_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 655 = true :=
  VSym.of_range' (f := fun i => d.orb i 655) 96 192 (by decide +kernel)
theorem orb_655_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 655 = true :=
  VSym.of_range' (f := fun i => d.orb i 655) 192 288 (by decide +kernel)
theorem orb_655_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 655 = true :=
  VSym.of_range' (f := fun i => d.orb i 655) 288 384 (by decide +kernel)
theorem orb_655_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 655 = true :=
  VSym.of_range' (f := fun i => d.orb i 655) 384 480 (by decide +kernel)
theorem orb_655_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 655 = true :=
  VSym.of_range' (f := fun i => d.orb i 655) 480 576 (by decide +kernel)
theorem orb_655_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 655 = true :=
  VSym.of_range' (f := fun i => d.orb i 655) 576 672 (by decide +kernel)
theorem orb_655_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 655 = true :=
  VSym.of_range' (f := fun i => d.orb i 655) 672 687 (by decide +kernel)
theorem orb_656_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 656 = true :=
  VSym.of_range' (f := fun i => d.orb i 656) 0 96 (by decide +kernel)
theorem orb_656_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 656 = true :=
  VSym.of_range' (f := fun i => d.orb i 656) 96 192 (by decide +kernel)
theorem orb_656_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 656 = true :=
  VSym.of_range' (f := fun i => d.orb i 656) 192 288 (by decide +kernel)
theorem orb_656_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 656 = true :=
  VSym.of_range' (f := fun i => d.orb i 656) 288 384 (by decide +kernel)
theorem orb_656_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 656 = true :=
  VSym.of_range' (f := fun i => d.orb i 656) 384 480 (by decide +kernel)
theorem orb_656_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 656 = true :=
  VSym.of_range' (f := fun i => d.orb i 656) 480 576 (by decide +kernel)
theorem orb_656_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 656 = true :=
  VSym.of_range' (f := fun i => d.orb i 656) 576 672 (by decide +kernel)
theorem orb_656_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 656 = true :=
  VSym.of_range' (f := fun i => d.orb i 656) 672 687 (by decide +kernel)
end VSym7
