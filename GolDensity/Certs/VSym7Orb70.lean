import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 630..638. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_630_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 630 = true :=
  VSym.of_range' (f := fun i => d.orb i 630) 0 96 (by decide +kernel)
theorem orb_630_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 630 = true :=
  VSym.of_range' (f := fun i => d.orb i 630) 96 192 (by decide +kernel)
theorem orb_630_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 630 = true :=
  VSym.of_range' (f := fun i => d.orb i 630) 192 288 (by decide +kernel)
theorem orb_630_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 630 = true :=
  VSym.of_range' (f := fun i => d.orb i 630) 288 384 (by decide +kernel)
theorem orb_630_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 630 = true :=
  VSym.of_range' (f := fun i => d.orb i 630) 384 480 (by decide +kernel)
theorem orb_630_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 630 = true :=
  VSym.of_range' (f := fun i => d.orb i 630) 480 576 (by decide +kernel)
theorem orb_630_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 630 = true :=
  VSym.of_range' (f := fun i => d.orb i 630) 576 672 (by decide +kernel)
theorem orb_630_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 630 = true :=
  VSym.of_range' (f := fun i => d.orb i 630) 672 687 (by decide +kernel)
theorem orb_631_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 631 = true :=
  VSym.of_range' (f := fun i => d.orb i 631) 0 96 (by decide +kernel)
theorem orb_631_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 631 = true :=
  VSym.of_range' (f := fun i => d.orb i 631) 96 192 (by decide +kernel)
theorem orb_631_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 631 = true :=
  VSym.of_range' (f := fun i => d.orb i 631) 192 288 (by decide +kernel)
theorem orb_631_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 631 = true :=
  VSym.of_range' (f := fun i => d.orb i 631) 288 384 (by decide +kernel)
theorem orb_631_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 631 = true :=
  VSym.of_range' (f := fun i => d.orb i 631) 384 480 (by decide +kernel)
theorem orb_631_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 631 = true :=
  VSym.of_range' (f := fun i => d.orb i 631) 480 576 (by decide +kernel)
theorem orb_631_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 631 = true :=
  VSym.of_range' (f := fun i => d.orb i 631) 576 672 (by decide +kernel)
theorem orb_631_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 631 = true :=
  VSym.of_range' (f := fun i => d.orb i 631) 672 687 (by decide +kernel)
theorem orb_632_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 632 = true :=
  VSym.of_range' (f := fun i => d.orb i 632) 0 96 (by decide +kernel)
theorem orb_632_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 632 = true :=
  VSym.of_range' (f := fun i => d.orb i 632) 96 192 (by decide +kernel)
theorem orb_632_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 632 = true :=
  VSym.of_range' (f := fun i => d.orb i 632) 192 288 (by decide +kernel)
theorem orb_632_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 632 = true :=
  VSym.of_range' (f := fun i => d.orb i 632) 288 384 (by decide +kernel)
theorem orb_632_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 632 = true :=
  VSym.of_range' (f := fun i => d.orb i 632) 384 480 (by decide +kernel)
theorem orb_632_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 632 = true :=
  VSym.of_range' (f := fun i => d.orb i 632) 480 576 (by decide +kernel)
theorem orb_632_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 632 = true :=
  VSym.of_range' (f := fun i => d.orb i 632) 576 672 (by decide +kernel)
theorem orb_632_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 632 = true :=
  VSym.of_range' (f := fun i => d.orb i 632) 672 687 (by decide +kernel)
theorem orb_633_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 633 = true :=
  VSym.of_range' (f := fun i => d.orb i 633) 0 96 (by decide +kernel)
theorem orb_633_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 633 = true :=
  VSym.of_range' (f := fun i => d.orb i 633) 96 192 (by decide +kernel)
theorem orb_633_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 633 = true :=
  VSym.of_range' (f := fun i => d.orb i 633) 192 288 (by decide +kernel)
theorem orb_633_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 633 = true :=
  VSym.of_range' (f := fun i => d.orb i 633) 288 384 (by decide +kernel)
theorem orb_633_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 633 = true :=
  VSym.of_range' (f := fun i => d.orb i 633) 384 480 (by decide +kernel)
theorem orb_633_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 633 = true :=
  VSym.of_range' (f := fun i => d.orb i 633) 480 576 (by decide +kernel)
theorem orb_633_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 633 = true :=
  VSym.of_range' (f := fun i => d.orb i 633) 576 672 (by decide +kernel)
theorem orb_633_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 633 = true :=
  VSym.of_range' (f := fun i => d.orb i 633) 672 687 (by decide +kernel)
theorem orb_634_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 634 = true :=
  VSym.of_range' (f := fun i => d.orb i 634) 0 96 (by decide +kernel)
theorem orb_634_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 634 = true :=
  VSym.of_range' (f := fun i => d.orb i 634) 96 192 (by decide +kernel)
theorem orb_634_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 634 = true :=
  VSym.of_range' (f := fun i => d.orb i 634) 192 288 (by decide +kernel)
theorem orb_634_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 634 = true :=
  VSym.of_range' (f := fun i => d.orb i 634) 288 384 (by decide +kernel)
theorem orb_634_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 634 = true :=
  VSym.of_range' (f := fun i => d.orb i 634) 384 480 (by decide +kernel)
theorem orb_634_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 634 = true :=
  VSym.of_range' (f := fun i => d.orb i 634) 480 576 (by decide +kernel)
theorem orb_634_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 634 = true :=
  VSym.of_range' (f := fun i => d.orb i 634) 576 672 (by decide +kernel)
theorem orb_634_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 634 = true :=
  VSym.of_range' (f := fun i => d.orb i 634) 672 687 (by decide +kernel)
theorem orb_635_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 635 = true :=
  VSym.of_range' (f := fun i => d.orb i 635) 0 96 (by decide +kernel)
theorem orb_635_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 635 = true :=
  VSym.of_range' (f := fun i => d.orb i 635) 96 192 (by decide +kernel)
theorem orb_635_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 635 = true :=
  VSym.of_range' (f := fun i => d.orb i 635) 192 288 (by decide +kernel)
theorem orb_635_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 635 = true :=
  VSym.of_range' (f := fun i => d.orb i 635) 288 384 (by decide +kernel)
theorem orb_635_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 635 = true :=
  VSym.of_range' (f := fun i => d.orb i 635) 384 480 (by decide +kernel)
theorem orb_635_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 635 = true :=
  VSym.of_range' (f := fun i => d.orb i 635) 480 576 (by decide +kernel)
theorem orb_635_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 635 = true :=
  VSym.of_range' (f := fun i => d.orb i 635) 576 672 (by decide +kernel)
theorem orb_635_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 635 = true :=
  VSym.of_range' (f := fun i => d.orb i 635) 672 687 (by decide +kernel)
theorem orb_636_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 636 = true :=
  VSym.of_range' (f := fun i => d.orb i 636) 0 96 (by decide +kernel)
theorem orb_636_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 636 = true :=
  VSym.of_range' (f := fun i => d.orb i 636) 96 192 (by decide +kernel)
theorem orb_636_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 636 = true :=
  VSym.of_range' (f := fun i => d.orb i 636) 192 288 (by decide +kernel)
theorem orb_636_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 636 = true :=
  VSym.of_range' (f := fun i => d.orb i 636) 288 384 (by decide +kernel)
theorem orb_636_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 636 = true :=
  VSym.of_range' (f := fun i => d.orb i 636) 384 480 (by decide +kernel)
theorem orb_636_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 636 = true :=
  VSym.of_range' (f := fun i => d.orb i 636) 480 576 (by decide +kernel)
theorem orb_636_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 636 = true :=
  VSym.of_range' (f := fun i => d.orb i 636) 576 672 (by decide +kernel)
theorem orb_636_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 636 = true :=
  VSym.of_range' (f := fun i => d.orb i 636) 672 687 (by decide +kernel)
theorem orb_637_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 637 = true :=
  VSym.of_range' (f := fun i => d.orb i 637) 0 96 (by decide +kernel)
theorem orb_637_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 637 = true :=
  VSym.of_range' (f := fun i => d.orb i 637) 96 192 (by decide +kernel)
theorem orb_637_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 637 = true :=
  VSym.of_range' (f := fun i => d.orb i 637) 192 288 (by decide +kernel)
theorem orb_637_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 637 = true :=
  VSym.of_range' (f := fun i => d.orb i 637) 288 384 (by decide +kernel)
theorem orb_637_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 637 = true :=
  VSym.of_range' (f := fun i => d.orb i 637) 384 480 (by decide +kernel)
theorem orb_637_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 637 = true :=
  VSym.of_range' (f := fun i => d.orb i 637) 480 576 (by decide +kernel)
theorem orb_637_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 637 = true :=
  VSym.of_range' (f := fun i => d.orb i 637) 576 672 (by decide +kernel)
theorem orb_637_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 637 = true :=
  VSym.of_range' (f := fun i => d.orb i 637) 672 687 (by decide +kernel)
theorem orb_638_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 638 = true :=
  VSym.of_range' (f := fun i => d.orb i 638) 0 96 (by decide +kernel)
theorem orb_638_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 638 = true :=
  VSym.of_range' (f := fun i => d.orb i 638) 96 192 (by decide +kernel)
theorem orb_638_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 638 = true :=
  VSym.of_range' (f := fun i => d.orb i 638) 192 288 (by decide +kernel)
theorem orb_638_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 638 = true :=
  VSym.of_range' (f := fun i => d.orb i 638) 288 384 (by decide +kernel)
theorem orb_638_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 638 = true :=
  VSym.of_range' (f := fun i => d.orb i 638) 384 480 (by decide +kernel)
theorem orb_638_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 638 = true :=
  VSym.of_range' (f := fun i => d.orb i 638) 480 576 (by decide +kernel)
theorem orb_638_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 638 = true :=
  VSym.of_range' (f := fun i => d.orb i 638) 576 672 (by decide +kernel)
theorem orb_638_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 638 = true :=
  VSym.of_range' (f := fun i => d.orb i 638) 672 687 (by decide +kernel)
end VSym7
