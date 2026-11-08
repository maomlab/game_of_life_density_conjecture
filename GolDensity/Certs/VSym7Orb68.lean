import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 612..620. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_612_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 612 = true :=
  VSym.of_range' (f := fun i => d.orb i 612) 0 96 (by decide +kernel)
theorem orb_612_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 612 = true :=
  VSym.of_range' (f := fun i => d.orb i 612) 96 192 (by decide +kernel)
theorem orb_612_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 612 = true :=
  VSym.of_range' (f := fun i => d.orb i 612) 192 288 (by decide +kernel)
theorem orb_612_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 612 = true :=
  VSym.of_range' (f := fun i => d.orb i 612) 288 384 (by decide +kernel)
theorem orb_612_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 612 = true :=
  VSym.of_range' (f := fun i => d.orb i 612) 384 480 (by decide +kernel)
theorem orb_612_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 612 = true :=
  VSym.of_range' (f := fun i => d.orb i 612) 480 576 (by decide +kernel)
theorem orb_612_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 612 = true :=
  VSym.of_range' (f := fun i => d.orb i 612) 576 672 (by decide +kernel)
theorem orb_612_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 612 = true :=
  VSym.of_range' (f := fun i => d.orb i 612) 672 687 (by decide +kernel)
theorem orb_613_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 613 = true :=
  VSym.of_range' (f := fun i => d.orb i 613) 0 96 (by decide +kernel)
theorem orb_613_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 613 = true :=
  VSym.of_range' (f := fun i => d.orb i 613) 96 192 (by decide +kernel)
theorem orb_613_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 613 = true :=
  VSym.of_range' (f := fun i => d.orb i 613) 192 288 (by decide +kernel)
theorem orb_613_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 613 = true :=
  VSym.of_range' (f := fun i => d.orb i 613) 288 384 (by decide +kernel)
theorem orb_613_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 613 = true :=
  VSym.of_range' (f := fun i => d.orb i 613) 384 480 (by decide +kernel)
theorem orb_613_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 613 = true :=
  VSym.of_range' (f := fun i => d.orb i 613) 480 576 (by decide +kernel)
theorem orb_613_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 613 = true :=
  VSym.of_range' (f := fun i => d.orb i 613) 576 672 (by decide +kernel)
theorem orb_613_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 613 = true :=
  VSym.of_range' (f := fun i => d.orb i 613) 672 687 (by decide +kernel)
theorem orb_614_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 614 = true :=
  VSym.of_range' (f := fun i => d.orb i 614) 0 96 (by decide +kernel)
theorem orb_614_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 614 = true :=
  VSym.of_range' (f := fun i => d.orb i 614) 96 192 (by decide +kernel)
theorem orb_614_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 614 = true :=
  VSym.of_range' (f := fun i => d.orb i 614) 192 288 (by decide +kernel)
theorem orb_614_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 614 = true :=
  VSym.of_range' (f := fun i => d.orb i 614) 288 384 (by decide +kernel)
theorem orb_614_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 614 = true :=
  VSym.of_range' (f := fun i => d.orb i 614) 384 480 (by decide +kernel)
theorem orb_614_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 614 = true :=
  VSym.of_range' (f := fun i => d.orb i 614) 480 576 (by decide +kernel)
theorem orb_614_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 614 = true :=
  VSym.of_range' (f := fun i => d.orb i 614) 576 672 (by decide +kernel)
theorem orb_614_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 614 = true :=
  VSym.of_range' (f := fun i => d.orb i 614) 672 687 (by decide +kernel)
theorem orb_615_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 615 = true :=
  VSym.of_range' (f := fun i => d.orb i 615) 0 96 (by decide +kernel)
theorem orb_615_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 615 = true :=
  VSym.of_range' (f := fun i => d.orb i 615) 96 192 (by decide +kernel)
theorem orb_615_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 615 = true :=
  VSym.of_range' (f := fun i => d.orb i 615) 192 288 (by decide +kernel)
theorem orb_615_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 615 = true :=
  VSym.of_range' (f := fun i => d.orb i 615) 288 384 (by decide +kernel)
theorem orb_615_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 615 = true :=
  VSym.of_range' (f := fun i => d.orb i 615) 384 480 (by decide +kernel)
theorem orb_615_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 615 = true :=
  VSym.of_range' (f := fun i => d.orb i 615) 480 576 (by decide +kernel)
theorem orb_615_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 615 = true :=
  VSym.of_range' (f := fun i => d.orb i 615) 576 672 (by decide +kernel)
theorem orb_615_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 615 = true :=
  VSym.of_range' (f := fun i => d.orb i 615) 672 687 (by decide +kernel)
theorem orb_616_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 616 = true :=
  VSym.of_range' (f := fun i => d.orb i 616) 0 96 (by decide +kernel)
theorem orb_616_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 616 = true :=
  VSym.of_range' (f := fun i => d.orb i 616) 96 192 (by decide +kernel)
theorem orb_616_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 616 = true :=
  VSym.of_range' (f := fun i => d.orb i 616) 192 288 (by decide +kernel)
theorem orb_616_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 616 = true :=
  VSym.of_range' (f := fun i => d.orb i 616) 288 384 (by decide +kernel)
theorem orb_616_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 616 = true :=
  VSym.of_range' (f := fun i => d.orb i 616) 384 480 (by decide +kernel)
theorem orb_616_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 616 = true :=
  VSym.of_range' (f := fun i => d.orb i 616) 480 576 (by decide +kernel)
theorem orb_616_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 616 = true :=
  VSym.of_range' (f := fun i => d.orb i 616) 576 672 (by decide +kernel)
theorem orb_616_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 616 = true :=
  VSym.of_range' (f := fun i => d.orb i 616) 672 687 (by decide +kernel)
theorem orb_617_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 617 = true :=
  VSym.of_range' (f := fun i => d.orb i 617) 0 96 (by decide +kernel)
theorem orb_617_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 617 = true :=
  VSym.of_range' (f := fun i => d.orb i 617) 96 192 (by decide +kernel)
theorem orb_617_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 617 = true :=
  VSym.of_range' (f := fun i => d.orb i 617) 192 288 (by decide +kernel)
theorem orb_617_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 617 = true :=
  VSym.of_range' (f := fun i => d.orb i 617) 288 384 (by decide +kernel)
theorem orb_617_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 617 = true :=
  VSym.of_range' (f := fun i => d.orb i 617) 384 480 (by decide +kernel)
theorem orb_617_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 617 = true :=
  VSym.of_range' (f := fun i => d.orb i 617) 480 576 (by decide +kernel)
theorem orb_617_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 617 = true :=
  VSym.of_range' (f := fun i => d.orb i 617) 576 672 (by decide +kernel)
theorem orb_617_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 617 = true :=
  VSym.of_range' (f := fun i => d.orb i 617) 672 687 (by decide +kernel)
theorem orb_618_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 618 = true :=
  VSym.of_range' (f := fun i => d.orb i 618) 0 96 (by decide +kernel)
theorem orb_618_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 618 = true :=
  VSym.of_range' (f := fun i => d.orb i 618) 96 192 (by decide +kernel)
theorem orb_618_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 618 = true :=
  VSym.of_range' (f := fun i => d.orb i 618) 192 288 (by decide +kernel)
theorem orb_618_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 618 = true :=
  VSym.of_range' (f := fun i => d.orb i 618) 288 384 (by decide +kernel)
theorem orb_618_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 618 = true :=
  VSym.of_range' (f := fun i => d.orb i 618) 384 480 (by decide +kernel)
theorem orb_618_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 618 = true :=
  VSym.of_range' (f := fun i => d.orb i 618) 480 576 (by decide +kernel)
theorem orb_618_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 618 = true :=
  VSym.of_range' (f := fun i => d.orb i 618) 576 672 (by decide +kernel)
theorem orb_618_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 618 = true :=
  VSym.of_range' (f := fun i => d.orb i 618) 672 687 (by decide +kernel)
theorem orb_619_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 619 = true :=
  VSym.of_range' (f := fun i => d.orb i 619) 0 96 (by decide +kernel)
theorem orb_619_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 619 = true :=
  VSym.of_range' (f := fun i => d.orb i 619) 96 192 (by decide +kernel)
theorem orb_619_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 619 = true :=
  VSym.of_range' (f := fun i => d.orb i 619) 192 288 (by decide +kernel)
theorem orb_619_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 619 = true :=
  VSym.of_range' (f := fun i => d.orb i 619) 288 384 (by decide +kernel)
theorem orb_619_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 619 = true :=
  VSym.of_range' (f := fun i => d.orb i 619) 384 480 (by decide +kernel)
theorem orb_619_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 619 = true :=
  VSym.of_range' (f := fun i => d.orb i 619) 480 576 (by decide +kernel)
theorem orb_619_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 619 = true :=
  VSym.of_range' (f := fun i => d.orb i 619) 576 672 (by decide +kernel)
theorem orb_619_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 619 = true :=
  VSym.of_range' (f := fun i => d.orb i 619) 672 687 (by decide +kernel)
theorem orb_620_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 620 = true :=
  VSym.of_range' (f := fun i => d.orb i 620) 0 96 (by decide +kernel)
theorem orb_620_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 620 = true :=
  VSym.of_range' (f := fun i => d.orb i 620) 96 192 (by decide +kernel)
theorem orb_620_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 620 = true :=
  VSym.of_range' (f := fun i => d.orb i 620) 192 288 (by decide +kernel)
theorem orb_620_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 620 = true :=
  VSym.of_range' (f := fun i => d.orb i 620) 288 384 (by decide +kernel)
theorem orb_620_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 620 = true :=
  VSym.of_range' (f := fun i => d.orb i 620) 384 480 (by decide +kernel)
theorem orb_620_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 620 = true :=
  VSym.of_range' (f := fun i => d.orb i 620) 480 576 (by decide +kernel)
theorem orb_620_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 620 = true :=
  VSym.of_range' (f := fun i => d.orb i 620) 576 672 (by decide +kernel)
theorem orb_620_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 620 = true :=
  VSym.of_range' (f := fun i => d.orb i 620) 672 687 (by decide +kernel)
end VSym7
