import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 621..629. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_621_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 621 = true :=
  VSym.of_range' (f := fun i => d.orb i 621) 0 96 (by decide +kernel)
theorem orb_621_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 621 = true :=
  VSym.of_range' (f := fun i => d.orb i 621) 96 192 (by decide +kernel)
theorem orb_621_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 621 = true :=
  VSym.of_range' (f := fun i => d.orb i 621) 192 288 (by decide +kernel)
theorem orb_621_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 621 = true :=
  VSym.of_range' (f := fun i => d.orb i 621) 288 384 (by decide +kernel)
theorem orb_621_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 621 = true :=
  VSym.of_range' (f := fun i => d.orb i 621) 384 480 (by decide +kernel)
theorem orb_621_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 621 = true :=
  VSym.of_range' (f := fun i => d.orb i 621) 480 576 (by decide +kernel)
theorem orb_621_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 621 = true :=
  VSym.of_range' (f := fun i => d.orb i 621) 576 672 (by decide +kernel)
theorem orb_621_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 621 = true :=
  VSym.of_range' (f := fun i => d.orb i 621) 672 687 (by decide +kernel)
theorem orb_622_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 622 = true :=
  VSym.of_range' (f := fun i => d.orb i 622) 0 96 (by decide +kernel)
theorem orb_622_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 622 = true :=
  VSym.of_range' (f := fun i => d.orb i 622) 96 192 (by decide +kernel)
theorem orb_622_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 622 = true :=
  VSym.of_range' (f := fun i => d.orb i 622) 192 288 (by decide +kernel)
theorem orb_622_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 622 = true :=
  VSym.of_range' (f := fun i => d.orb i 622) 288 384 (by decide +kernel)
theorem orb_622_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 622 = true :=
  VSym.of_range' (f := fun i => d.orb i 622) 384 480 (by decide +kernel)
theorem orb_622_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 622 = true :=
  VSym.of_range' (f := fun i => d.orb i 622) 480 576 (by decide +kernel)
theorem orb_622_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 622 = true :=
  VSym.of_range' (f := fun i => d.orb i 622) 576 672 (by decide +kernel)
theorem orb_622_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 622 = true :=
  VSym.of_range' (f := fun i => d.orb i 622) 672 687 (by decide +kernel)
theorem orb_623_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 623 = true :=
  VSym.of_range' (f := fun i => d.orb i 623) 0 96 (by decide +kernel)
theorem orb_623_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 623 = true :=
  VSym.of_range' (f := fun i => d.orb i 623) 96 192 (by decide +kernel)
theorem orb_623_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 623 = true :=
  VSym.of_range' (f := fun i => d.orb i 623) 192 288 (by decide +kernel)
theorem orb_623_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 623 = true :=
  VSym.of_range' (f := fun i => d.orb i 623) 288 384 (by decide +kernel)
theorem orb_623_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 623 = true :=
  VSym.of_range' (f := fun i => d.orb i 623) 384 480 (by decide +kernel)
theorem orb_623_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 623 = true :=
  VSym.of_range' (f := fun i => d.orb i 623) 480 576 (by decide +kernel)
theorem orb_623_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 623 = true :=
  VSym.of_range' (f := fun i => d.orb i 623) 576 672 (by decide +kernel)
theorem orb_623_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 623 = true :=
  VSym.of_range' (f := fun i => d.orb i 623) 672 687 (by decide +kernel)
theorem orb_624_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 624 = true :=
  VSym.of_range' (f := fun i => d.orb i 624) 0 96 (by decide +kernel)
theorem orb_624_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 624 = true :=
  VSym.of_range' (f := fun i => d.orb i 624) 96 192 (by decide +kernel)
theorem orb_624_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 624 = true :=
  VSym.of_range' (f := fun i => d.orb i 624) 192 288 (by decide +kernel)
theorem orb_624_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 624 = true :=
  VSym.of_range' (f := fun i => d.orb i 624) 288 384 (by decide +kernel)
theorem orb_624_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 624 = true :=
  VSym.of_range' (f := fun i => d.orb i 624) 384 480 (by decide +kernel)
theorem orb_624_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 624 = true :=
  VSym.of_range' (f := fun i => d.orb i 624) 480 576 (by decide +kernel)
theorem orb_624_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 624 = true :=
  VSym.of_range' (f := fun i => d.orb i 624) 576 672 (by decide +kernel)
theorem orb_624_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 624 = true :=
  VSym.of_range' (f := fun i => d.orb i 624) 672 687 (by decide +kernel)
theorem orb_625_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 625 = true :=
  VSym.of_range' (f := fun i => d.orb i 625) 0 96 (by decide +kernel)
theorem orb_625_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 625 = true :=
  VSym.of_range' (f := fun i => d.orb i 625) 96 192 (by decide +kernel)
theorem orb_625_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 625 = true :=
  VSym.of_range' (f := fun i => d.orb i 625) 192 288 (by decide +kernel)
theorem orb_625_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 625 = true :=
  VSym.of_range' (f := fun i => d.orb i 625) 288 384 (by decide +kernel)
theorem orb_625_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 625 = true :=
  VSym.of_range' (f := fun i => d.orb i 625) 384 480 (by decide +kernel)
theorem orb_625_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 625 = true :=
  VSym.of_range' (f := fun i => d.orb i 625) 480 576 (by decide +kernel)
theorem orb_625_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 625 = true :=
  VSym.of_range' (f := fun i => d.orb i 625) 576 672 (by decide +kernel)
theorem orb_625_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 625 = true :=
  VSym.of_range' (f := fun i => d.orb i 625) 672 687 (by decide +kernel)
theorem orb_626_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 626 = true :=
  VSym.of_range' (f := fun i => d.orb i 626) 0 96 (by decide +kernel)
theorem orb_626_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 626 = true :=
  VSym.of_range' (f := fun i => d.orb i 626) 96 192 (by decide +kernel)
theorem orb_626_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 626 = true :=
  VSym.of_range' (f := fun i => d.orb i 626) 192 288 (by decide +kernel)
theorem orb_626_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 626 = true :=
  VSym.of_range' (f := fun i => d.orb i 626) 288 384 (by decide +kernel)
theorem orb_626_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 626 = true :=
  VSym.of_range' (f := fun i => d.orb i 626) 384 480 (by decide +kernel)
theorem orb_626_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 626 = true :=
  VSym.of_range' (f := fun i => d.orb i 626) 480 576 (by decide +kernel)
theorem orb_626_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 626 = true :=
  VSym.of_range' (f := fun i => d.orb i 626) 576 672 (by decide +kernel)
theorem orb_626_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 626 = true :=
  VSym.of_range' (f := fun i => d.orb i 626) 672 687 (by decide +kernel)
theorem orb_627_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 627 = true :=
  VSym.of_range' (f := fun i => d.orb i 627) 0 96 (by decide +kernel)
theorem orb_627_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 627 = true :=
  VSym.of_range' (f := fun i => d.orb i 627) 96 192 (by decide +kernel)
theorem orb_627_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 627 = true :=
  VSym.of_range' (f := fun i => d.orb i 627) 192 288 (by decide +kernel)
theorem orb_627_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 627 = true :=
  VSym.of_range' (f := fun i => d.orb i 627) 288 384 (by decide +kernel)
theorem orb_627_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 627 = true :=
  VSym.of_range' (f := fun i => d.orb i 627) 384 480 (by decide +kernel)
theorem orb_627_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 627 = true :=
  VSym.of_range' (f := fun i => d.orb i 627) 480 576 (by decide +kernel)
theorem orb_627_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 627 = true :=
  VSym.of_range' (f := fun i => d.orb i 627) 576 672 (by decide +kernel)
theorem orb_627_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 627 = true :=
  VSym.of_range' (f := fun i => d.orb i 627) 672 687 (by decide +kernel)
theorem orb_628_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 628 = true :=
  VSym.of_range' (f := fun i => d.orb i 628) 0 96 (by decide +kernel)
theorem orb_628_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 628 = true :=
  VSym.of_range' (f := fun i => d.orb i 628) 96 192 (by decide +kernel)
theorem orb_628_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 628 = true :=
  VSym.of_range' (f := fun i => d.orb i 628) 192 288 (by decide +kernel)
theorem orb_628_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 628 = true :=
  VSym.of_range' (f := fun i => d.orb i 628) 288 384 (by decide +kernel)
theorem orb_628_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 628 = true :=
  VSym.of_range' (f := fun i => d.orb i 628) 384 480 (by decide +kernel)
theorem orb_628_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 628 = true :=
  VSym.of_range' (f := fun i => d.orb i 628) 480 576 (by decide +kernel)
theorem orb_628_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 628 = true :=
  VSym.of_range' (f := fun i => d.orb i 628) 576 672 (by decide +kernel)
theorem orb_628_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 628 = true :=
  VSym.of_range' (f := fun i => d.orb i 628) 672 687 (by decide +kernel)
theorem orb_629_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 629 = true :=
  VSym.of_range' (f := fun i => d.orb i 629) 0 96 (by decide +kernel)
theorem orb_629_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 629 = true :=
  VSym.of_range' (f := fun i => d.orb i 629) 96 192 (by decide +kernel)
theorem orb_629_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 629 = true :=
  VSym.of_range' (f := fun i => d.orb i 629) 192 288 (by decide +kernel)
theorem orb_629_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 629 = true :=
  VSym.of_range' (f := fun i => d.orb i 629) 288 384 (by decide +kernel)
theorem orb_629_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 629 = true :=
  VSym.of_range' (f := fun i => d.orb i 629) 384 480 (by decide +kernel)
theorem orb_629_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 629 = true :=
  VSym.of_range' (f := fun i => d.orb i 629) 480 576 (by decide +kernel)
theorem orb_629_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 629 = true :=
  VSym.of_range' (f := fun i => d.orb i 629) 576 672 (by decide +kernel)
theorem orb_629_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 629 = true :=
  VSym.of_range' (f := fun i => d.orb i 629) 672 687 (by decide +kernel)
end VSym7
