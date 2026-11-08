import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 684..686. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_684_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 684 = true :=
  VSym.of_range' (f := fun i => d.orb i 684) 0 96 (by decide +kernel)
theorem orb_684_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 684 = true :=
  VSym.of_range' (f := fun i => d.orb i 684) 96 192 (by decide +kernel)
theorem orb_684_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 684 = true :=
  VSym.of_range' (f := fun i => d.orb i 684) 192 288 (by decide +kernel)
theorem orb_684_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 684 = true :=
  VSym.of_range' (f := fun i => d.orb i 684) 288 384 (by decide +kernel)
theorem orb_684_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 684 = true :=
  VSym.of_range' (f := fun i => d.orb i 684) 384 480 (by decide +kernel)
theorem orb_684_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 684 = true :=
  VSym.of_range' (f := fun i => d.orb i 684) 480 576 (by decide +kernel)
theorem orb_684_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 684 = true :=
  VSym.of_range' (f := fun i => d.orb i 684) 576 672 (by decide +kernel)
theorem orb_684_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 684 = true :=
  VSym.of_range' (f := fun i => d.orb i 684) 672 687 (by decide +kernel)
theorem orb_685_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 685 = true :=
  VSym.of_range' (f := fun i => d.orb i 685) 0 96 (by decide +kernel)
theorem orb_685_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 685 = true :=
  VSym.of_range' (f := fun i => d.orb i 685) 96 192 (by decide +kernel)
theorem orb_685_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 685 = true :=
  VSym.of_range' (f := fun i => d.orb i 685) 192 288 (by decide +kernel)
theorem orb_685_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 685 = true :=
  VSym.of_range' (f := fun i => d.orb i 685) 288 384 (by decide +kernel)
theorem orb_685_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 685 = true :=
  VSym.of_range' (f := fun i => d.orb i 685) 384 480 (by decide +kernel)
theorem orb_685_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 685 = true :=
  VSym.of_range' (f := fun i => d.orb i 685) 480 576 (by decide +kernel)
theorem orb_685_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 685 = true :=
  VSym.of_range' (f := fun i => d.orb i 685) 576 672 (by decide +kernel)
theorem orb_685_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 685 = true :=
  VSym.of_range' (f := fun i => d.orb i 685) 672 687 (by decide +kernel)
theorem orb_686_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 686 = true :=
  VSym.of_range' (f := fun i => d.orb i 686) 0 96 (by decide +kernel)
theorem orb_686_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 686 = true :=
  VSym.of_range' (f := fun i => d.orb i 686) 96 192 (by decide +kernel)
theorem orb_686_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 686 = true :=
  VSym.of_range' (f := fun i => d.orb i 686) 192 288 (by decide +kernel)
theorem orb_686_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 686 = true :=
  VSym.of_range' (f := fun i => d.orb i 686) 288 384 (by decide +kernel)
theorem orb_686_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 686 = true :=
  VSym.of_range' (f := fun i => d.orb i 686) 384 480 (by decide +kernel)
theorem orb_686_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 686 = true :=
  VSym.of_range' (f := fun i => d.orb i 686) 480 576 (by decide +kernel)
theorem orb_686_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 686 = true :=
  VSym.of_range' (f := fun i => d.orb i 686) 576 672 (by decide +kernel)
theorem orb_686_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 686 = true :=
  VSym.of_range' (f := fun i => d.orb i 686) 672 687 (by decide +kernel)
end VSym7
